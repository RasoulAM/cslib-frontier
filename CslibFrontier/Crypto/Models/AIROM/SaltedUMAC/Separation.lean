/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCWMAC.MAC
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC.MAC
import CslibFrontier.Crypto.Primitives.UHF.XorHash
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Separation, `eps_uhf` Separation, and Non-Vacuity for Salted UMAC

This module establishes two orthogonal separations for salted random-oracle nonce-based UMAC:

1. **Salted vs. unsalted (`AI-ROM`) separation**: a zero-RO-query, one-signing-query lookup-table
   preprocessing adversary `unsaltedUmacMacAdversary` breaks unsalted (`Salt = Unit`) UMAC whenever
   `|Tag -> Tag| <= 2 ^ S`, yielding a concrete `BitString 5` separation (`>= 1 / 2` unsalted vs
   `< 1 / 4` salted with `Salt = BitString 32`) via `umacXorAxuHash`.
2. **`eps_uhf` vs. `eps_axu` separation (`SaltedCWMAC` vs. `SaltedUMAC`)**: using `polyHash` over
   `ZMod 37` on `1`-block messages (`umacUhfHash`), which is `1 / 37`-almost-universal
   (`IsUniversalHash`) but not `eps`-Delta-universal for any `eps < 1`, `SaltedCWMAC` achieves
   pure-ROM (`S = 0, T = 0`) EUF-CMA security `< 1 / 16`, whereas `uhfOnlyUmacAdversary` breaks
   `SaltedUMAC` with probability `1` in `S = 0, T = 0, q = 1`.

It also records closed non-vacuity examples (`T = 1` in `BF-ROM`, `AI-ROM`, and `S = 0` pure-ROM,
plus an asymptotic `Negligible` instantiation over `BitString`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUMAC.unsaltedUmacMacAdversary`: zero-RO-query, one-signing-query
  preprocessing adversary against unsalted (`Salt = Unit`) UMAC.
* `Cslib.Crypto.AIROM.SaltedUMAC.umacXorAxuHash`: `1 / 2 ^ n`-AXU hash family into `BitString n`.
* `Cslib.Crypto.AIROM.SaltedUMAC.umacUhfHash`: `1 / 37`-almost-universal non-AXU hash family.
* `Cslib.Crypto.AIROM.SaltedUMAC.uhfOnlyUmacAdversary`: `(0, 0)`-`AI-ROM`, `q = 1` adversary
  breaking `SaltedUMAC` with `umacUhfHash`.

## Main results

* `Cslib.Crypto.AIROM.SaltedUMAC.isQueryBounded_unsaltedUmacMacAdversary`,
  `Cslib.Crypto.AIROM.SaltedUMAC.isQueryBounded_uhfOnlyUmacAdversary`: zero-RO-query bounds.
* `Cslib.Crypto.AIROM.SaltedUMAC.succProbability_unsaltedUmacMacAdversary_ge`: unsalted EUF-CMA
  forgery probability lower bound `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`.
* `Cslib.Crypto.AIROM.SaltedUMAC.salted_vs_unsalted_umac_separation`: concrete `BitString 5`
  unsalted-vs-salted separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
* `Cslib.Crypto.AIROM.SaltedUMAC.succProbability_uhfOnlyUmacAdversary_eq_one`,
  `Cslib.Crypto.AIROM.SaltedUMAC.salted_cwmac_vs_umac_uhf_separation`: `eps_uhf` separation
  witness (`< 1 / 16` for `SaltedCWMAC` vs `= 1` for `SaltedUMAC`).
-/

namespace Cslib.Crypto.AIROM.SaltedUMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Table-Lookup Adversary and Lower Bound -/

section UnsaltedAttack

variable {K KH M N Tag : Type}

private noncomputable def umacTable [AddGroup Tag] (h : KH → M → Tag) (m0 m1 : M) (iv0 : N)
    (H : UmacDomain Unit K N → UmacRange KH Tag) : Tag → Tag :=
  open scoped Classical in
  Function.extend (fun k : K => saltedUmacTag h H () k m0 iv0)
    (fun k => saltedUmacTag h H () k m1 iv0) fun _ => 0

/-- Zero-RO-query, one-signing-query preprocessing EUF-CMA adversary against unsalted
(`Salt = Unit`) nonce-based UMAC: requests a tag on `(m0, iv0)` and forges `(m1, iv0)` from
the precomputed lookup table. -/
public noncomputable def unsaltedUmacMacAdversary
    [Fintype Tag] [DecidableEq Tag] [AddGroup Tag]
    (h : KH → M → Tag) (m0 m1 : M) (iv0 : N) {S : ℕ}
    (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    UmacMacAdversary Unit K KH M N Tag Unit S where
  preprocess H := tableEmb hS (umacTable h m0 m1 iv0 H)
  online σ c :=
    match c.2 with
    | none => pure (Sum.inl (m0, iv0, ()))
    | some (_, some t0) =>
      pure (Sum.inr (m1, iv0, Function.invFun (tableEmb hS) σ t0))
    | some (_, none) => pure (Sum.inr (m1, iv0, 0))

/-- `unsaltedUmacMacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedUmacMacAdversary
    [Fintype Tag] [DecidableEq Tag] [AddGroup Tag]
    (h : KH → M → Tag) (m0 m1 : M) (iv0 : N) {S : ℕ}
    (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    (unsaltedUmacMacAdversary (K := K) h m0 m1 iv0 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedUmacMacAdversary]
    match c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some (_, some _) => exact OracleComp.IsCostBounded.pure _ 0
    | some (_, none) => exact OracleComp.IsCostBounded.pure _ 0

private def umacUnitEquiv [AddGroup Tag] (h : KH → M → Tag) (m0 : M) :
    (((K → KH) × (K → Tag) × (K × N → KH)) × (K × N → Tag)) ≃
      (UmacDomain Unit K N → UmacRange KH Tag) where
  toFun
    | ⟨⟨fIn, gIn, gOut⟩, fOut⟩, ((), Sum.inl k) => (fIn k, gIn k)
    | ⟨⟨fIn, _, gOut⟩, fOut⟩, ((), Sum.inr (k, iv)) =>
      (gOut (k, iv), -h (fIn k) m0 + fOut (k, iv))
  invFun H :=
    (((fun k => (H ((), Sum.inl k)).1), (fun k => (H ((), Sum.inl k)).2),
      (fun p => (H ((), Sum.inr p)).1)),
      fun p => h (H ((), Sum.inl p.1)).1 m0 + (H ((), Sum.inr p)).2)
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (funext fun ⟨_, _⟩ => add_neg_cancel_left _ _)
  right_inv H := funext fun x => by
    rcases x with ⟨⟨⟩, k | ⟨k, iv⟩⟩
    · rfl
    · exact Prod.ext rfl (neg_add_cancel_left _ _)

private theorem expected_umac_table_hits_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (m0 m1 : M) (iv0 : N) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      ∑ H : UmacDomain Unit K N → UmacRange KH Tag,
        (uniformOracle (UmacDomain Unit K N) (UmacRange KH Tag) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ k : K,
            if saltedUmacTag h H () k m1 iv0 =
                umacTable h m0 m1 iv0 H (saltedUmacTag h H () k m0 iv0)
            then (1 : ℝ) else 0) := by
  classical
  have hexp : (Fintype.card Tag : ℝ) * (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      ∑ H : UmacDomain Unit K N → UmacRange KH Tag,
        (uniformOracle (UmacDomain Unit K N) (UmacRange KH Tag) H).toReal *
          ((Finset.univ.image fun k : K => saltedUmacTag h H () k m0 iv0).card : ℝ) :=
    (AdaptivePRF.expected_image_card_of_equiv_prod (umacUnitEquiv h m0)
      (fun H k => saltedUmacTag h H () k m0 iv0) (fun _ _ => iv0)
      fun _ _ _ => by simp [umacUnitEquiv, saltedUmacTag, hashKey, tagPad]).symm
  rw [show ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ((Fintype.card Tag : ℝ) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K)) by ring, hexp, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (image_card_le_sum_extend (fun k : K => saltedUmacTag h H () k m0 iv0)
        (fun k _ => saltedUmacTag h H () k m1 iv0) (fun _ => 0))
      (by positivity)) ENNReal.toReal_nonneg

/-- **Unsalted Nonce-Based UMAC EUF-CMA Break.** Whenever `m0 != m1` and `|Tag -> Tag| <= 2 ^ S`,
the zero-RO-query, one-signing-query `unsaltedUmacMacAdversary` forges against unsalted
(`Salt = Unit`) UMAC with probability at least `(|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|)`. -/
public theorem succProbability_unsaltedUmacMacAdversary_ge
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N] [DecidableEq M]
    [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {m0 m1 : M} (hne : m0 ≠ m1) (iv0 : N)
    {S : ℕ} (hS : Fintype.card (Tag → Tag) ≤ 2 ^ S) :
    ((Fintype.card Tag : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card Tag : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability
        (saltedUmacMacGame (Salt := Unit) h 1
          (unsaltedUmacMacAdversary (K := K) h m0 m1 iv0 hS)) : ℝ) := by
  refine (expected_umac_table_hits_ge h m0 m1 iv0).trans_eq ?_
  rw [Game.coe_succProbability, saltedUmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  refine Finset.sum_congr rfl fun H _ => congrArg (_ * ·) ?_
  unfold saltedUmacMacExp
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ← Finset.mul_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
  simp only [saltedUmacMacLoop, unsaltedUmacMacAdversary, List.map_nil, List.not_mem_nil,
    ↓reduceIte, run_bind, run_umacQueryM_pure, run_pure, pure_bind]
  change (if saltedUmacTag h H () k m1 iv0 =
        umacTable h m0 m1 iv0 H (saltedUmacTag h H () k m0 iv0)
      then (1 : ℝ) else 0) =
    Pr[pure (decide ((m1, iv0) ∉ [(m0, iv0)] ∧
      saltedUmacTag h H () k m1 iv0 =
        Function.invFun (tableEmb hS) (tableEmb hS (umacTable h m0 m1 iv0 H))
          (saltedUmacTag h H () k m0 iv0)))]
  rw [Function.leftInverse_invFun (tableEmb hS).injective]
  have hpair : (m1, iv0) ≠ (m0, iv0) := fun hp => hne.symm (congrArg Prod.fst hp)
  by_cases hx : saltedUmacTag h H () k m1 iv0 =
      umacTable h m0 m1 iv0 H (saltedUmacTag h H () k m0 iv0)
  · simp [hx, hpair, ProbComp.eval_pure]
  · simp [hx, hpair, ProbComp.eval_pure]

end UnsaltedAttack

/-! ### Concrete `BitString` AXU Witness and Unsalted-vs-Salted Separation -/

/-- Position-tagged XOR hash over `Bool x Fin 1 -> BitString n` on
`{xs : List Bool // xs.length <= 1}`, wrapping `Cslib.Crypto.UHF.xorHash`. -/
public def umacXorAxuHash (n : ℕ) (k : Bool × Fin 1 → BitString n)
    (m : {xs : List Bool // xs.length ≤ 1}) : BitString n :=
  Cslib.Crypto.UHF.xorHash k m

/-- `umacXorAxuHash n` is `1 / 2 ^ n`-almost-Delta-universal (`1 / 2 ^ n`-AXU). -/
public theorem isDeltaUniversalHash_umacXorAxuHash (n : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Bool × Fin 1 → BitString n))
      (umacXorAxuHash n) ((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) := by
  have h := Cslib.Crypto.UHF.isDeltaUniversalHash_xorHash
    (X := Bool) (Y := BitString n) (ℓ := 1)
  have hfun : (Cslib.Crypto.UHF.xorHash : (Bool × Fin 1 → BitString n) →
      {xs : List Bool // xs.length ≤ 1} → BitString n) = umacXorAxuHash n := rfl
  have hcard : (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ = (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [BitString.card, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hfun, hcard] at h
  exact h

/-- **Salted vs. Unsalted Nonce-Based UMAC Separation Witness.** Instantiated over
`Tag = BitString 5` with `umacXorAxuHash 5` (`1 / 32`-AXU), `K = BitString 5`, `N = Unit`,
`S = 160`, `q = 1`, and `T = 0`: unsalted (`Salt = Unit`) UMAC is broken with EUF-CMA forgery
probability `>= 1 / 2`, whereas every `(160, 0)`-`AI-ROM` adversary against salted UMAC with
`Salt = BitString 32` achieves strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_umac_separation :
    let m0 : {xs : List Bool // xs.length ≤ 1} := ⟨[false], by decide⟩
    let m1 : {xs : List Bool // xs.length ≤ 1} := ⟨[true], by decide⟩
    (∃ (hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160),
      (unsaltedUmacMacAdversary (K := BitString 5) (umacXorAxuHash 5) m0 m1 () hS).IsQueryBounded
        0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedUmacMacGame (Salt := Unit) (umacXorAxuHash 5) 1
          (unsaltedUmacMacAdversary (K := BitString 5) (umacXorAxuHash 5) m0 m1 () hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : UmacMacAdversary (BitString 32) (BitString 5) (Bool × Fin 1 → BitString 5)
        {xs : List Bool // xs.length ≤ 1} Unit (BitString 5) State 160),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedUmacMacGame (umacXorAxuHash 5) 1 A) : ℝ) < 1 / 4) := by
  intro m0 m1
  have hne : m0 ≠ m1 := fun heq => by
    have h01 := congrArg Subtype.val heq
    exact (by decide : ([false] : List Bool) ≠ [true]) h01
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by simp [BitString]
  have hcard : Fintype.card (BitString 5) = 32 := by simp [BitString]
  have hSalt : Fintype.card (BitString 32) = 2 ^ 32 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hpow32 : ((1 - 1 / (32 : ℝ)) ^ 32 : ℝ) ≤ 2 / 5 := by
    simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 32) (by norm_num)
  refine ⟨⟨hS, isQueryBounded_unsaltedUmacMacAdversary _ _ _ _ hS, ?_⟩, ?_⟩
  · have h := succProbability_unsaltedUmacMacAdversary_ge (K := BitString 5) (umacXorAxuHash 5)
      hne () hS
    rw [hcard] at h
    linarith
  · intro State A hA
    have h := airom_saltedUmacMac_le_two (q := 1) (P := 1024) (umacXorAxuHash 5)
      (isDeltaUniversalHash_umacXorAxuHash 5) A hA (slack := 5) (by norm_num)
    simp only [Nat.cast_ofNat, mul_zero, Nat.cast_zero, zero_div, add_zero, hSalt, hcard, h2pow,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### `eps_uhf` vs. `eps_axu` Separation (`SaltedCWMAC` vs. `SaltedUMAC`) -/

/-- Boneh-Shoup `Hpoly` specialized to `1`-block messages over `ZMod 37`: `1 / 37`-almost-universal
(`IsUniversalHash`), yet not `eps`-Delta-universal for any `eps < 1`. -/
public def umacUhfHash (k : ZMod 37) (m : {xs : List (ZMod 37) // xs.length ≤ 1}) : ZMod 37 :=
  Cslib.Probability.polyHash k m.val

/-- `umacUhfHash` is `1 / 37`-almost-universal (`IsUniversalHash`). -/
public theorem isUniversalHash_umacUhfHash :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 37)) umacUhfHash (1 / 37 : ℝ≥0) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h := Cslib.Probability.isUniversalHash_polyHash (F := ZMod 37) (ℓ := 1)
  have hfun : (fun k (m : {xs : List (ZMod 37) // xs.length ≤ 1}) =>
      Cslib.Probability.polyHash k m.val) = umacUhfHash := by
    funext k m
    rfl
  have hbound : (1 / (Fintype.card (ZMod 37) : ℝ≥0∞)) = ((1 / 37 : ℝ≥0) : ℝ≥0∞) := by
    rw [ZMod.card, ENNReal.coe_div (by norm_num : (37 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat]
    simp
  intro m m' hne
  simpa only [umacUhfHash, Nat.cast_one, hbound] using h m m' hne

/-- `umacUhfHash` is not `eps`-Delta-universal for any `eps < 1`. -/
public theorem not_isDeltaUniversalHash_umacUhfHash {ε : ℝ≥0} (hε : ε < 1) :
    ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 37)) umacUhfHash ε := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h := Cslib.Probability.not_isDeltaUniversalHash_polyHash
    (PMF.uniformOfFintype (ZMod 37)) (ℓ := 1) (le_refl 1) (ENNReal.coe_lt_one_iff.mpr hε)
  intro haxu
  apply h
  intro x x' hx d
  simpa only [umacUhfHash] using haxu x x' hx d

/-- Pure-ROM (`S = 0`), zero-RO-query, one-signing-query adversary breaking `SaltedUMAC` with
`umacUhfHash`: queries `([0], nonce0)` to get `t0` and outputs forgery `([1], nonce0, t0 + 1)`. -/
public noncomputable def uhfOnlyUmacAdversary {Salt K N : Type} (nonce0 : N) :
    UmacMacAdversary Salt K (ZMod 37) {xs : List (ZMod 37) // xs.length ≤ 1}
      N (ZMod 37) Unit 0 where
  preprocess _ := fun i => Fin.elim0 i
  online _ c :=
    match c.2 with
    | none => pure (Sum.inl (⟨[0], by decide⟩, nonce0, ()))
    | some (_, some t0) => pure (Sum.inr (⟨[1], by decide⟩, nonce0, t0 + 1))
    | some (_, none) => pure (Sum.inr (⟨[1], by decide⟩, nonce0, 0))

/-- `uhfOnlyUmacAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_uhfOnlyUmacAdversary {Salt K N : Type} (nonce0 : N) :
    (uhfOnlyUmacAdversary (Salt := Salt) (K := K) nonce0).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [uhfOnlyUmacAdversary]
    match c.2 with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some (_, some _) => exact OracleComp.IsCostBounded.pure _ 0
    | some (_, none) => exact OracleComp.IsCostBounded.pure _ 0

/-- `uhfOnlyUmacAdversary` wins the `q = 1` `SaltedUMAC` EUF-CMA game with probability `1`
for every `Salt`, `K`, and `N`. -/
public theorem succProbability_uhfOnlyUmacAdversary_eq_one {Salt K N : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N] (nonce0 : N) :
    (Game.succProbability (saltedUmacMacGame umacUhfHash 1
      (uhfOnlyUmacAdversary (Salt := Salt) (K := K) nonce0)) : ℝ) = 1 := by
  have htag (H : UmacDomain Salt K N → UmacRange (ZMod 37) (ZMod 37)) (a : Salt) (k : K) :
      saltedUmacTag umacUhfHash H a k ⟨[1], by decide⟩ nonce0 =
        saltedUmacTag umacUhfHash H a k ⟨[0], by decide⟩ nonce0 + 1 := by
    simp only [saltedUmacTag, umacUhfHash, Cslib.Probability.polyHash, List.foldl_cons,
      List.foldl_nil]
    ring
  have hne : (⟨[1], by decide⟩, nonce0) ≠
      ((⟨[0], by decide⟩, nonce0) : {xs : List (ZMod 37) // xs.length ≤ 1} × N) := by
    intro h
    have h01 : (1 : ZMod 37) = 0 := congrArg (fun p => p.1.val.head!) h
    exact (by decide : (1 : ZMod 37) ≠ 0) h01
  rw [Game.coe_succProbability, saltedUmacMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hrun (H : UmacDomain Salt K N → UmacRange (ZMod 37) (ZMod 37)) :
      Pr[(saltedUmacMacExp umacUhfHash 1
        ((uhfOnlyUmacAdversary nonce0).online ((uhfOnlyUmacAdversary nonce0).preprocess H))).run
        fun x => pure (H x)] = 1 := by
    have hak (a : Salt) (k : K) :
        Pr[(saltedUmacMacLoop umacUhfHash a k
          ((uhfOnlyUmacAdversary nonce0).online ((uhfOnlyUmacAdversary nonce0).preprocess H))
          1 [] none).run fun x => pure (H x)] = 1 := by
      unfold saltedUmacMacLoop uhfOnlyUmacAdversary
      simp only [List.map_nil, List.not_mem_nil, ↓reduceIte, run_bind,
        run_umacQueryM_pure, pure_bind]
      unfold saltedUmacMacLoop
      simp [htag, ProbComp.eval_pure, (by decide : (1 : ZMod 37) ≠ 0)]
    simp only [saltedUmacMacExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, hak, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := K))), mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Salt)))]
  simp_rw [hrun, mul_one]
  exact Probability.PMF.sum_toReal _

/-- **`eps_uhf` vs. `eps_axu` Separation (`SaltedCWMAC` vs. `SaltedUMAC`).** The hash family
`umacUhfHash` (`polyHash` on `1`-block messages over `ZMod 37`) is `1 / 37`-almost-universal
(`IsUniversalHash`) but not `eps`-Delta-universal for any `eps < 1`. In pure ROM (`S = 0, T = 0`),
every `q = 1` EUF-CMA adversary against `SaltedCWMAC` with `umacUhfHash` succeeds with probability
`< 1 / 16`, whereas `uhfOnlyUmacAdversary ()` breaks `SaltedUMAC` with probability `1`. -/
public theorem salted_cwmac_vs_umac_uhf_separation :
    IsUniversalHash (PMF.uniformOfFintype (ZMod 37)) umacUhfHash (1 / 37 : ℝ≥0) ∧
    (∀ {ε : ℝ≥0}, ε < 1 →
      ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 37)) umacUhfHash ε) ∧
    (∀ {State : Type}
      (A : AIROMAdversary
        (SaltedCWMAC.CwmacDomain (BitString 10) (BitString 10) (ZMod 37))
        (SaltedCWMAC.CwmacRange (ZMod 37) (ZMod 37)) 0
        (BitString 10 × Option (State × ZMod 37))
        (({xs : List (ZMod 37) // xs.length ≤ 1} × State) ⊕
          ({xs : List (ZMod 37) // xs.length ≤ 1} × ZMod 37))),
      A.IsQueryBounded 0 →
      (Game.succProbability (SaltedCWMAC.saltedCwmacMacGame umacUhfHash 1 A) : ℝ) < 1 / 16) ∧
    ((uhfOnlyUmacAdversary (Salt := BitString 10) (K := BitString 10) ()).IsQueryBounded 0 ∧
      (Game.succProbability (saltedUmacMacGame umacUhfHash 1
        (uhfOnlyUmacAdversary (Salt := BitString 10) (K := BitString 10) ())) : ℝ) = 1) := by
  refine ⟨isUniversalHash_umacUhfHash, fun hε => not_isDeltaUniversalHash_umacUhfHash hε,
    ?_, isQueryBounded_uhfOnlyUmacAdversary _, succProbability_uhfOnlyUmacAdversary_eq_one _⟩
  intro State A hA
  have hb := SaltedCWMAC.airom_saltedCwmacMac_le_pure (q := 1) umacUhfHash
    isUniversalHash_umacUhfHash A hA
  rw [show Nat.choose 2 2 = 1 by decide] at hb
  simp only [mul_zero, Nat.cast_zero, zero_div, zero_add, Nat.cast_one, one_mul, ZMod.card,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hb
  exact lt_of_le_of_lt hb (by norm_num)

/-! ### Closed Non-Vacuity Examples (Including `T = 1`, `S = 0` Pure-ROM, and Asymptotic) -/

private example {State : Type}
    (O : BitFixingOracle (UmacDomain (BitString 10) (BitString 10) (BitString 4))
      (UmacRange (Bool × Fin 1 → BitString 10) (BitString 10)) 1024)
    (B : UmacMacOnline (BitString 10) (BitString 10) (Bool × Fin 1 → BitString 10)
      {xs : List Bool // xs.length ≤ 1} (BitString 4) (BitString 10) State)
    (hB : ∀ c, (B c).IsQueryBounded 1) :
    (Game.succProbability (bfromGame O (saltedUmacMacExp (umacXorAxuHash 10) 1) B) : ℝ) < 1 := by
  have hb := bfrom_saltedUmacMac_le (q := 1) (umacXorAxuHash 10)
    (isDeltaUniversalHash_umacXorAxuHash 10) O B hB
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  simp only [h10, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div] at hb
  exact lt_of_le_of_lt hb (by norm_num)

private example {State : Type}
    (A : UmacMacAdversary (BitString 10) (BitString 10) (Bool × Fin 1 → BitString 10)
      {xs : List Bool // xs.length ≤ 1} (BitString 4) (BitString 10) State 1)
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedUmacMacGame (umacXorAxuHash 10) 1 A) : ℝ) < 1 := by
  have hb := airom_saltedUmacMac_le (q := 1) (P := 1024) (umacXorAxuHash 10)
    (isDeltaUniversalHash_umacXorAxuHash 10) A hA (by norm_num) (slack := 4) (by norm_num)
  have hexp : Real.exp (Real.log 2 * ((1 : ℝ) + 4) * (6 : ℝ) / (1024 : ℝ)) ≤ 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((1 : ℝ) + 4) * (6 : ℝ) / (1024 : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 2 := Real.exp_log two_pos
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [h10, h2pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
    NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div] at hb
  have hmax : max (((2 : ℝ) ^ 10)⁻¹) (1024⁻¹) ≤ 1 / 1024 :=
    max_le (by norm_num) (by norm_num)
  have hle1 : 1024 / (1024 * 1024 : ℝ) + (1 + 1) * 1 / 1024 +
      max (((2 : ℝ) ^ 10)⁻¹) (1024⁻¹) ≤ 4 / 1024 := by linarith
  have hnn : 0 ≤ 1024 / (1024 * 1024 : ℝ) + (1 + 1) * 1 / 1024 +
      max (((2 : ℝ) ^ 10)⁻¹) (1024⁻¹) := by positivity
  rw [show ((1 : ℝ) + 1) * (1 + 2) = 6 by norm_num] at hb
  have hrhs : Real.exp (Real.log 2 * (1 + 4) * 6 / 1024) *
      (1024 / (1024 * 1024) + (1 + 1) * 1 / 1024 + max (((2 : ℝ) ^ 10)⁻¹) (1024⁻¹)) +
      16⁻¹ ≤ 2 * (4 / 1024) + 16⁻¹ :=
    add_le_add (mul_le_mul hexp hle1 hnn (by norm_num)) le_rfl
  exact lt_of_le_of_lt (hb.trans hrhs) (by norm_num)

private example {State : Type}
    (A : UmacMacAdversary (BitString 10) (BitString 10) (Bool × Fin 1 → BitString 10)
      {xs : List Bool // xs.length ≤ 1} (BitString 4) (BitString 10) State 1)
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedUmacMacGame (umacXorAxuHash 10) 1 A) : ℝ) < 1 := by
  have hb := airom_saltedUmacMac_le_two (q := 1) (T := 1) (P := 1024) (umacXorAxuHash 10)
    (isDeltaUniversalHash_umacXorAxuHash 10) A hA (slack := 4)
    (show (((1 : ℕ) : ℝ) + 4) * (((1 + 1) * (1 + 2) : ℕ) : ℝ) ≤ ((1024 : ℕ) : ℝ) by norm_num)
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [h10, h2pow, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat,
    one_div] at hb
  exact lt_of_le_of_lt hb (by norm_num)

private example {State : Type}
    (A : UmacMacAdversary (BitString 10) (BitString 10) (Bool × Fin 1 → BitString 10)
      {xs : List Bool // xs.length ≤ 1} (BitString 4) (BitString 10) State 0)
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedUmacMacGame (umacXorAxuHash 10) 1 A) : ℝ) < 1 := by
  have hb := airom_saltedUmacMac_le_pure (q := 1) (umacXorAxuHash 10)
    (isDeltaUniversalHash_umacXorAxuHash 10) A hA
  have h10 : Fintype.card (BitString 10) = 1024 := by simp [BitString]
  simp only [h10, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat, one_div] at hb
  exact lt_of_le_of_lt hb (by norm_num)

private example {State : ℕ → Type}
    (A : ∀ n, UmacMacAdversary (BitString n) (BitString n) (Bool × Fin 1 → BitString n)
      {xs : List Bool // xs.length ≤ 1} (BitString n) (BitString n) (State n) (2 ^ n))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedUmacMacGame (umacXorAxuHash n) n (A n))) :=
  negligible_airom_saltedUmacMac (ε := fun n => (2 ^ n : ℝ≥0)⁻¹) umacXorAxuHash .id .id
    negligible_bitString_two_pow AdaptivePRF.negligible_inv_card_bitString
    AdaptivePRF.negligible_inv_card_bitString
    (.of_forall isDeltaUniversalHash_umacXorAxuHash) (by negligible) A (.of_forall hA)

end Cslib.Crypto.AIROM.SaltedUMAC
