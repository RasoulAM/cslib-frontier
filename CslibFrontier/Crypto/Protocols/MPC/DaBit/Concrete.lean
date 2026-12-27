/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.DaBit
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.Fin.NeZero
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security and small-slack attacks for `daBit` and `edaBit`

This module lifts the `daBit` and `edaBit` security, share-uniformity, and masking theorems from
`CslibFrontier/Crypto/Protocols/MPC/DaBit.lean` into concrete `Game.IndistinguishableWithin`
statements using the shared `m`-party `jointIdealGame` / `jointRealGame` interface of
`CslibFrontier/Crypto/Protocols/MPC/Advantage/Concrete.lean`.

* **`B2A` concrete privacy and input privacy:** `b2aProtocol` achieves `0`-error
  `Game.IndistinguishableWithin` against every proper static coalition `I ≠ Finset.univ` between
  `jointIdealGame` and `jointRealGame`, and `0`-error real-vs-real input privacy when coalition
  inputs and shared sum agree (`∑ i, x₀ i = ∑ i, x₁ i`).
* **Share uniformity and exact power-of-two masking:** for proper coalitions `I ≠ Finset.univ`,
  corrupted `daBit` and `edaBit` shares are `0`-indistinguishable from uniform; in `ZMod (2 ^ k)`,
  additive `BitString k` masking is `0`-indistinguishable from uniform.
* **Concrete `2⁻ˢ` statistical hiding and tight range attack:** `edaBitMaskRealGame q len x`
  and `edaBitMaskZeroGame q len` are `Game.IndistinguishableWithin` up to `(x : ℝ≥0) / 2 ^ len`
  (and `≤ (2 : ℝ≥0)⁻¹ ^ s` when `len = k + s` and `x ≤ 2 ^ k`) for all `q : ℕ` (including unreduced
  `q = 0`). Conversely, the explicit deterministic `floodRangeDistinguisher q len` achieves exact
  advantage `(x : ℝ≥0) / 2 ^ len` when `x ≤ 2 ^ len` and `x + 2 ^ len ≤ q`, and exact advantage `1`
  when `2 ^ len ≤ x` and `x + 2 ^ len ≤ q`.

## Scope

* **Ideal `daBitWorld` model and uncertified simulator (`#5293`):** the `b2aProtocol` bounds
  hold in the ideal `daBitWorld` hybrid model with unrestricted `noncomputable` `ProbComp`
  simulator `b2aSim` without a polynomial-time efficiency certificate (`#5293`).
* **Plaintext `edaBit` masking vs. multi-party `A2B`:** `edaBitMaskRealGame`,
  `edaBitMaskZeroGame`, and `edaBitMaskPowTwoRealGame` model plaintext single-value additive
  `BitString` masking over `ZMod q` (and `ZMod (2 ^ k)`) rather than a full multi-party `A2B`
  protocol execution; offline `edaBit` generation/verification and shared `A2B` remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.daBitSharesRealGame`,
  `Cslib.Crypto.Protocols.MPC.daBitSharesIdealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitSharesRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitSharesIdealGame`: proper-coalition share-uniformity games.
* `Cslib.Crypto.Protocols.MPC.edaBitMaskPowTwoRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskPowTwoIdealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskRealGame`,
  `Cslib.Crypto.Protocols.MPC.edaBitMaskZeroGame`,
  `Cslib.Crypto.Protocols.MPC.floodRangeDistinguisher`: concrete masking games and range
  distinguisher.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.inputIndistinguishableWithin_b2aProtocol`: `0`-error proper-coalition
  simulation and real-vs-real input privacy of `b2aProtocol`.
* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_daBitShares`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_edaBitShares`: `0`-error proper-coalition
  share uniformity.
* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_edaBitMaskPowTwo`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_edaBitMask_div`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_edaBitMask_inv_pow`: exact power-of-two
  masking, general `(x : ℝ≥0) / 2 ^ len` hiding, and `(2 : ℝ≥0)⁻¹ ^ s` hiding when `x ≤ 2 ^ k`
  (without `[NeZero q]`).
* `Cslib.Crypto.Protocols.MPC.advantage_floodRange_noSlack`,
  `Cslib.Crypto.Protocols.MPC.advantage_floodRange_tight`: exact `1` and `(x : ℝ≥0) / 2 ^ len`
  range-attack separations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.BitString Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### Concrete `B2A` privacy and input privacy -/

/-- Against every proper static coalition `I ≠ Finset.univ`, `b2aProtocol` achieves `0`-error
`Game.IndistinguishableWithin` in `daBitWorld` with unrestricted `ProbComp` simulator `b2aSim`
(`#5293`). -/
theorem indistinguishableWithin_b2aProtocol (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule q m) _ _ _ I → Prop)
    (x : Fin m → ZMod 2) :
    Game.IndistinguishableWithin
      (jointIdealGame (b2aFunctionality q m) I (b2aSim q m I) x)
      (jointRealGame (b2aProtocol q m) (daBitWorld q m) I x)
      Within (fun _ _ => 0) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  exact perfectSemiHonestPrivateProper_indistinguishableWithin
    (perfectSemiHonestPrivateProper_b2aProtocol q m) I hI Within x

/-- Against every proper static coalition `I ≠ Finset.univ`, real executions of `b2aProtocol` in
`daBitWorld` on inputs `x₀` and `x₁` are `0`-indistinguishable
whenever `I.restrict x₀ = I.restrict x₁` and the shared sums agree (`∑ i, x₀ i = ∑ i, x₁ i`)
(`#5293`). -/
theorem inputIndistinguishableWithin_b2aProtocol (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (b2aSchedule q m) _ _ _ I → Prop)
    {x₀ x₁ : Fin m → ZMod 2} (hres : I.restrict x₀ = I.restrict x₁)
    (hsum : ∑ i : Fin m, x₀ i = ∑ i : Fin m, x₁ i) :
    Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol q m) (daBitWorld q m) I x₀)
      (jointRealGame (b2aProtocol q m) (daBitWorld q m) I x₁)
      Within (fun _ _ => 0) := by
  have : NeZero m := Fin.neZero_of_ne_univ hI
  exact inputIndistinguishableWithin_of_perfectSemiHonestPrivateProper
    (perfectSemiHonestPrivateProper_b2aProtocol q m) I hI Within hres
    (by simp [b2aFunctionality, hsum])

/-! ### Proper-coalition `daBit` and `edaBit` share uniformity -/

/-- Corrupted-coalition `daBit` share-sampling game. -/
@[expose] noncomputable def daBitSharesRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleDaBit q m)).map
      fun d => (I.restrict d.arithShares, I.restrict d.boolShares)).bind
    fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition `daBit` share game. -/
@[expose] noncomputable def daBitSharesIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((I → ZMod q) × (I → ZMod 2))).bind fun sh => ProbComp.eval (D sh)

/-- Corrupted `daBit` shares for any proper coalition `I ≠ Finset.univ` are `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_daBitShares (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → (((I → ZMod q) × (I → ZMod 2)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (daBitSharesRealGame q m I) (daBitSharesIdealGame q m I)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    have : NeZero m := Fin.neZero_of_ne_univ hI
    rw [daBitSharesRealGame, daBitSharesIdealGame, eval_restrict_sampleDaBit I hI,
      Game.advantage_self]

/-- Corrupted-coalition `edaBit` share-sampling game. -/
@[expose] noncomputable def edaBitSharesRealGame (q k m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleEdaBit q k m)).map
      fun e => (I.restrict e.arithShares, fun j => I.restrict (e.bitShares j))).bind
    fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition `edaBit` share game. -/
@[expose] noncomputable def edaBitSharesIdealGame (q k m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((I → ZMod q) × (Fin k → (I → ZMod 2)))).bind
    fun sh => ProbComp.eval (D sh)

/-- Corrupted `edaBit` shares for any proper coalition `I ≠ Finset.univ` are `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_edaBitShares (q k m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*} (Within : ℕ → Resource →
      (((I → ZMod q) × (Fin k → (I → ZMod 2))) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitSharesRealGame q k m I) (edaBitSharesIdealGame q k m I)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    have : NeZero m := Fin.neZero_of_ne_univ hI
    rw [edaBitSharesRealGame, edaBitSharesIdealGame, eval_restrict_sampleEdaBit I hI,
      Game.advantage_self]

/-! ### Exact power-of-two masking, `2⁻ˢ` statistical hiding, and range attack -/

/-- Masked-opening experiment over `ZMod (2 ^ k)` adding a secret `x` to `bitsToZMod (2 ^ k) r`. -/
@[expose] noncomputable def edaBitMaskPowTwoRealGame (k : ℕ) (x : ZMod (2 ^ k))
    (D : ZMod (2 ^ k) → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString k)).map fun r => x + bitsToZMod (2 ^ k) r).bind
    fun c => ProbComp.eval (D c)

/-- Ideal uniform masked-opening experiment over `ZMod (2 ^ k)`. -/
@[expose] noncomputable def edaBitMaskPowTwoIdealGame (k : ℕ)
    (D : ZMod (2 ^ k) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun c => ProbComp.eval (D c)

/-- In `ZMod (2 ^ k)`, masking any secret `x` with a `k`-bit `edaBit` is `0`-indistinguishable
from uniform. -/
theorem indistinguishableWithin_edaBitMaskPowTwo (k : ℕ) (x : ZMod (2 ^ k))
    {Resource : Type*} (Within : ℕ → Resource → (ZMod (2 ^ k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskPowTwoRealGame k x) (edaBitMaskPowTwoIdealGame k)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    rw [edaBitMaskPowTwoRealGame, edaBitMaskPowTwoIdealGame, eval_map_add_bitsToZMod_pow_two k x,
      Game.advantage_self]

/-- Masked-opening experiment over `ZMod q` adding `(x : ZMod q)` to a `len`-bit mask. -/
@[expose] noncomputable def edaBitMaskRealGame (q len x : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString len)).map fun r => (x : ZMod q) + bitsToZMod q r).bind
    fun c => ProbComp.eval (D c)

/-- Zero-secret masked-opening experiment over `ZMod q` with a `len`-bit mask. -/
@[expose] noncomputable def edaBitMaskZeroGame (q len : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r).bind
    fun c => ProbComp.eval (D c)

/-- General concrete statistical hiding bound for `len`-bit `edaBit` masking over `ZMod q`: any
distinguisher has advantage at most `(x : ℝ≥0) / (2 : ℝ≥0) ^ len` (including unreduced
`q = 0`). -/
theorem indistinguishableWithin_edaBitMask_div {q len x : ℕ}
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskRealGame q len x) (edaBitMaskZeroGame q len)
      Within (fun _ _ => (x : ℝ≥0) / (2 : ℝ≥0) ^ len) := by
  let M : ℕ := x + 2 ^ len
  have : NeZero M := ⟨by positivity⟩
  let castZMod : ZMod M → ZMod q := fun y => (y.val : ZMod q)
  have hcast (a : ℕ) (ha : a < M) : castZMod (a : ZMod M) = (a : ZMod q) := by
    dsimp only [castZMod]
    rw [ZMod.val_natCast_of_lt ha]
  have hdist :
      dist ((PMF.uniformOfFintype (BitString len)).map
          fun r => (x : ZMod M) + bitsToZMod M r)
        ((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod M r) ≤
        (((x : ℝ≥0) / (2 : ℝ≥0) ^ len : ℝ≥0) : ℝ) := by
    refine (dist_add_bitsToZMod_le (q := M) (k := len) (s := 0) (x := x)).trans_eq ?_
    rw [add_zero]
    push_cast
    rfl
  have hclose : CloseTo
      ((PMF.uniformOfFintype (BitString len)).map fun r => (x : ZMod q) + bitsToZMod q r)
      ((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r)
      ((x : ℝ≥0) / (2 : ℝ≥0) ^ len : ℝ≥0) := by
    have hM := (closeTo_of_dist_le hdist).map castZMod
    have hreal :
        (((PMF.uniformOfFintype (BitString len)).map
          fun r => (x : ZMod M) + bitsToZMod M r).map castZMod) =
          (PMF.uniformOfFintype (BitString len)).map
            fun r => (x : ZMod q) + bitsToZMod q r := by
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
      dsimp only [Function.comp_def]
      rw [bitsToZMod, ← Nat.cast_add, hcast _ (by dsimp [M]; omega), Nat.cast_add]
      rfl
    have hzero :
        (((PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod M r).map castZMod) =
          (PMF.uniformOfFintype (BitString len)).map fun r => bitsToZMod q r := by
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun r => ?_)
      have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
      dsimp only [Function.comp_def]
      rw [bitsToZMod, hcast _ (by dsimp [M]; omega)]
      rfl
    simpa only [hreal, hzero] using hM
  exact fun _ _ D _ => Game.advantage_bind_le_of_closeTo hclose (fun c => ProbComp.eval (D c))

/-- Concrete `2⁻ˢ` statistical hiding bound: when `x ≤ 2 ^ k`, adding `s` flooding bits hides `x`
over `ZMod q` (for any `q : ℕ`, including `q = 0`) within advantage `(2 : ℝ≥0)⁻¹ ^ s`. -/
theorem indistinguishableWithin_edaBitMask_inv_pow {q k s x : ℕ} (hx : x ≤ 2 ^ k)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (edaBitMaskRealGame q (k + s) x) (edaBitMaskZeroGame q (k + s))
      Within (fun _ _ => (2 : ℝ≥0)⁻¹ ^ s) := by
  refine (indistinguishableWithin_edaBitMask_div Within).mono fun _ _ => ?_
  have hx' : (x : ℝ≥0) ≤ (2 : ℝ≥0) ^ k := by exact_mod_cast hx
  calc
    (x : ℝ≥0) / (2 : ℝ≥0) ^ (k + s) ≤ (2 : ℝ≥0) ^ k / ((2 : ℝ≥0) ^ k * (2 : ℝ≥0) ^ s) := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right hx' (by positivity)
    _ = (2 : ℝ≥0)⁻¹ ^ s := by
      have hk : (2 : ℝ≥0) ^ k ≠ 0 := by positivity
      rw [div_mul_eq_div_div, div_self hk, one_div, inv_pow]

/-- Deterministic range distinguisher checking whether `c.val < 2 ^ len`. -/
@[expose] def floodRangeDistinguisher (q len : ℕ) (c : ZMod q) : ProbComp Bool :=
  pure (decide (c.val < 2 ^ len))

private theorem succProbability_edaBitMaskZero_floodRange {q len : ℕ}
    (hq : 2 ^ len ≤ q) (n : ℕ) :
    Game.succProbability (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [edaBitMaskZeroGame, floodRangeDistinguisher] with ⟨_, ⟨r, rfl⟩, rfl⟩
  have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
  simp [bitsToZMod, ZMod.val_natCast_of_lt (lt_of_lt_of_le hr hq), hr]

/-- When `2 ^ len ≤ x` and `x + 2 ^ len ≤ q` (no slack or overflowing secret),
`floodRangeDistinguisher q len` distinguishes `x` from `0` with probability `1`. -/
theorem advantage_floodRange_noSlack {q len x : ℕ}
    (hle : 2 ^ len ≤ x) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.advantage (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n)
      (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [edaBitMaskRealGame, floodRangeDistinguisher] with ⟨_, ⟨r, rfl⟩, rfl⟩
    have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
    rw [decide_eq_false_iff_not, bitsToZMod, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [Game.succProbability_eq_one_iff.mp
      (succProbability_edaBitMaskZero_floodRange (by omega) n)] at hb
    exact (PMF.mem_support_pure_iff _ _).mp hb

private theorem succProbability_edaBitMaskReal_floodRange {q len x : ℕ}
    (hle : x ≤ 2 ^ len) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.succProbability (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n) =
      ((2 ^ len - x : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ len := by
  have hlaw : edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n =
      (PMF.uniformOfFintype (Fin (2 ^ len))).map
        fun i : Fin (2 ^ len) => decide ((i : ℕ) < 2 ^ len - x) := by
    simp only [edaBitMaskRealGame, PMF.bind_map, Function.comp_def]
    relabel_uniform (BitString.equivFin len) with r
    have hr : (BitString.equivFin len r : ℕ) < 2 ^ len := (BitString.equivFin len r).isLt
    have hlt : x + (BitString.equivFin len r : ℕ) < q := by omega
    simp only [floodRangeDistinguisher, ProbComp.eval_pure, bitsToZMod, ← Nat.cast_add,
      ZMod.val_natCast_of_lt hlt]
    exact congrArg PMF.pure (decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩)
  rw [hlaw, Game.succProbability_map_eq_toOuterMeasure]
  simp only [decide_eq_true_eq, PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
  have hfilt :
      (Finset.univ.filter fun i : Fin (2 ^ len) =>
          i ∈ ({j : Fin (2 ^ len) | (j : ℕ) < 2 ^ len - x} : Set (Fin (2 ^ len)))) =
        (Finset.univ : Finset (Fin (2 ^ len - x))).map
          ⟨Fin.castLE (Nat.sub_le (2 ^ len) x), Fin.castLE_injective _⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi => ⟨⟨i, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, ← div_eq_mul_inv]
  ennreal_to_nnreal [Nat.cast_sub (by omega : x ≤ 2 ^ len), Nat.cast_pow, Nat.cast_ofNat]

/-- When `x ≤ 2 ^ len` and `x + 2 ^ len ≤ q`, `floodRangeDistinguisher q len` achieves advantage
exactly `(x : ℝ≥0) / (2 : ℝ≥0) ^ len`, matching `indistinguishableWithin_edaBitMask_div` tightly. -/
theorem advantage_floodRange_tight {q len x : ℕ}
    (hle : x ≤ 2 ^ len) (hq : x + 2 ^ len ≤ q) (n : ℕ) :
    Game.advantage (edaBitMaskRealGame q len x (floodRangeDistinguisher q len) n)
      (edaBitMaskZeroGame q len (floodRangeDistinguisher q len) n) =
      (x : ℝ≥0) / (2 : ℝ≥0) ^ len := by
  have hreal := succProbability_edaBitMaskReal_floodRange hle hq n
  have hzero := succProbability_edaBitMaskZero_floodRange (q := q) (len := len) (by omega) n
  have hsum : ((2 ^ len - x : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ len + (x : ℝ≥0) / (2 : ℝ≥0) ^ len = 1 := by
    rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hle, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity)]
  rw [Game.advantage_comm,
    Game.advantage_eq_tsub_of_le (hreal.symm ▸ hzero.symm ▸ le_of_add_le_left hsum.le),
    hreal, hzero, ← hsum, add_tsub_cancel_left]

end Cslib.Crypto.Protocols.MPC
