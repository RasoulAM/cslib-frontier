/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ThresholdRSA
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SuppCases
import Mathlib.FieldTheory.Finite.Basic

/-!
# Concrete security for practical threshold RSA signatures

This module wraps `CslibFrontier.Crypto.Protocols.ThresholdRSA` in concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` games together with exact `= 1`
threshold-exceedance and corrupted-share attacks:

* **Integer-lifted threshold sharing**: integer lift `thresholdPolyLift` of degree-`≤ t` random
  sharing polynomials over `ZMod m` with zero-evaluation (`thresholdPolyLift_eval_zero`) and
  degree bounds (`thresholdPolyLift_degree_le`).
* **Sharp `t`-party partial-signature & share privacy**: for any coalition `C` of size `≤ t` whose
  interpolation nodes `(j.val + 1)` are coprime to `m`, both Shoup `2Δ`-scaled partial signatures
  (`shoupPartialSigPrivacyGame`, `shoupPartialSigPrivacy_indistinguishableWithin`, for `2 ≤ n` and
  `x ^ (4 * m) = 1`) and single-`Δ` shares (`singleDeltaSharePrivacyGame`,
  `singleDeltaSharePrivacy_indistinguishableWithin`, for `x ^ m = 1`) have advantage `0` across
  arbitrary resource predicates `Within`. Conversely, on any coalition `S` exceeding `t`
  (`t < S.card`) whose combined group powers separate `d₀` and `d₁`, `shoupExceedDistinguisher`
  and `singleDeltaExceedDistinguisher` achieve advantage `= 1` directly on those same games
  (`advantage_shoupPartialSigPrivacyGame_exceed_eq_one`,
  `advantage_singleDeltaSharePrivacyGame_exceed_eq_one`).
* **Honest coalition-selection correctness, `(t + 1)`-forgery, and invalid-share failure**:
  honest `combineShoup` + `extractSig` reconstruction over `(ZMod N)ˣ` succeeds with failure
  probability `0` against any coalition-selecting adversary (`shoupCoalitionSelectFailGame`,
  `shoupCoalitionSelectFail_succWithin`); any coalition with `t < S.card` can forge `y ^ e = x`
  with probability `= 1` (`shoupExceedRootForgeGame`, `shoupThresholdForger`,
  `succProbability_shoupExceedRootForgeGame_eq_one`); and without share verification,
  multiplicatively corrupting a single share `i₀ ∈ S` (`corruptShareSigs`,
  `combineShoup_corruptShare_pow_e`) breaks Shoup's verification equation `w ^ e = x ^ (4 * (n!)^2)`
  with probability `= 1` (`shoupCorruptShareFailGame`, `corruptShareAttacker`,
  `succProbability_shoupCorruptShareFailGame_eq_one`).

## Scope

This module stays in the fixed-group concrete `Within` setting matching
`CslibFrontier.Crypto.Protocols.ThresholdRSA` and makes no machine-clock claims. No adaptive
signing-oracle unforgeability reduction is claimed here; `shoupCorruptShareFailGame` models the
fragility of unverified partial-signature combination when a party deviates.

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdRSA.thresholdPolyLift`: integer lift of degree-`≤ t` threshold
  sharing polynomials over `ZMod m`.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupCoalitionShares`,
  `Cslib.Crypto.Protocols.ThresholdRSA.singleDeltaCoalitionShares`: Shoup `2Δ`-scaled and
  single-`Δ` coalition share vectors.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupPartialSigPrivacyGame`,
  `Cslib.Crypto.Protocols.ThresholdRSA.singleDeltaSharePrivacyGame`: concrete privacy games.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupExceedDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdRSA.singleDeltaExceedDistinguisher`: threshold-exceedance
  combining distinguishers for `shoupPartialSigPrivacyGame` and `singleDeltaSharePrivacyGame`.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupCoalitionSelectFailGame`,
  `Cslib.Crypto.Protocols.ThresholdRSA.shoupExceedRootForgeGame`,
  `Cslib.Crypto.Protocols.ThresholdRSA.shoupThresholdForger`: Shoup reconstruction correctness and
  threshold-exceedance root-forgery games/attacker over `(ZMod N)ˣ`.
* `Cslib.Crypto.Protocols.ThresholdRSA.corruptShareSigs`,
  `Cslib.Crypto.Protocols.ThresholdRSA.corruptShareAttacker`,
  `Cslib.Crypto.Protocols.ThresholdRSA.shoupCorruptShareFailGame`: single-share corruption and
  verification-failure game over `(ZMod N)ˣ`.

## Main results

* `Cslib.Crypto.Protocols.ThresholdRSA.thresholdPolyLift_degree_le`: integer-lift degree bound.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupPartialSigPrivacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.ThresholdRSA.singleDeltaSharePrivacy_indistinguishableWithin`:
  unconditional `0`-error `t`-coalition privacy bounds.
* `Cslib.Crypto.Protocols.ThresholdRSA.advantage_shoupPartialSigPrivacyGame_exceed_eq_one`,
  `Cslib.Crypto.Protocols.ThresholdRSA.advantage_singleDeltaSharePrivacyGame_exceed_eq_one`:
  exact `= 1` threshold-exceedance privacy breaks on the same games.
* `Cslib.Crypto.Protocols.ThresholdRSA.shoupCoalitionSelectFail_succWithin`,
  `Cslib.Crypto.Protocols.ThresholdRSA.succProbability_shoupExceedRootForgeGame_eq_one`,
  `Cslib.Crypto.Protocols.ThresholdRSA.combineShoup_corruptShare_pow_e`,
  `Cslib.Crypto.Protocols.ThresholdRSA.succProbability_shoupCorruptShareFailGame_eq_one`: honest
  Shoup reconstruction correctness, exact `= 1` `(t + 1)` root forgery, and corrupted-share
  verification failure.
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdRSA

open Cslib.Probability

section PolynomialSharing

/-- Degree-`≤ t` secret-sharing polynomial over `ZMod m` with constant term `d` and random
higher-degree coefficients `a : Fin t → ZMod m`. -/
private noncomputable def thresholdPoly (m t : ℕ) (d : ZMod m) (a : Fin t → ZMod m) :
    Polynomial (ZMod m) :=
  Polynomial.C d + ∑ k : Fin t, Polynomial.C (a k) * Polynomial.X ^ (k.val + 1)

/-- Integer lift of a degree-`≤ t` threshold sharing polynomial over `ZMod m` with constant term
`(d.val : ℤ)` and degree `≤ t`; preserves evaluations modulo `m` whenever `[NeZero m]` (at
`m = 0`, `(-1 : ZMod 0).val = 1 ≠ -1`). -/
@[expose] noncomputable def thresholdPolyLift {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    Polynomial ℤ :=
  Polynomial.C (d.val : ℤ) +
    ∑ k : Fin t, Polynomial.C ((a k).val : ℤ) * Polynomial.X ^ (k.val + 1)

@[simp]
theorem thresholdPolyLift_eval_zero {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).eval 0 = (d.val : ℤ) := by
  simp [thresholdPolyLift, Polynomial.eval_finsetSum]

@[simp]
private theorem thresholdPoly_eval_zero {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPoly m t d a).eval 0 = d := by
  simp [thresholdPoly, Polynomial.eval_finsetSum]

theorem thresholdPolyLift_degree_le {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).degree ≤ t := by
  refine Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
  nat_degree [thresholdPolyLift]

private theorem thresholdPolyLift_degree_lt {m t : ℕ} {α : Type*} {S : Finset α}
    (htS : t < S.card) (d : ZMod m) (a : Fin t → ZMod m) :
    (thresholdPolyLift d a).degree < S.card :=
  (thresholdPolyLift_degree_le d a).trans_lt (Nat.cast_lt.mpr htS)

private theorem thresholdPoly_coeff_succ {m t : ℕ} (d : ZMod m) (a : Fin t → ZMod m) (k : Fin t) :
    (thresholdPoly m t d a).coeff (k.val + 1) = a k := by
  simp only [thresholdPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    split_ifs with h
    · exact absurd (Fin.ext (by omega)) hjk
    · rfl
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private theorem eval_thresholdPolyLift_zmod {m t : ℕ} [NeZero m] (d : ZMod m) (a : Fin t → ZMod m)
    (x : ℤ) :
    ((Polynomial.eval x (thresholdPolyLift d a) : ℤ) : ZMod m) =
      (thresholdPoly m t d a).eval (x : ZMod m) := by
  simp only [thresholdPolyLift, thresholdPoly, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem shoup_partialSig_congr_mod {n m : ℕ} {G : Type*} [CommGroup G] (hn : 2 ≤ n)
    {x : G} (hx : x ^ (4 * m) = 1) {s₁ s₂ : ℤ} (hmod : s₁ ≡ s₂ [ZMOD m]) :
    partialSigShoup n x s₁ = partialSigShoup n x s₂ := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (by decide : 0 < 2) hn
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  have hpow : 2 * (Nat.factorial n : ℤ) * s₁ ≡ 2 * (Nat.factorial n : ℤ) * s₂
      [ZMOD ((4 * m : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨q * k, ?_⟩
    have hqZ : (Nat.factorial n : ℤ) = 2 * q := by exact_mod_cast hq
    calc 2 * (Nat.factorial n : ℤ) * s₂ - 2 * (Nat.factorial n : ℤ) * s₁
        = 2 * (Nat.factorial n : ℤ) * (s₂ - s₁) := by ring
      _ = 2 * (2 * q) * (m * k) := by rw [hqZ, hk]
      _ = ((4 * m : ℕ) : ℤ) * (q * k) := by push_cast; ring
  exact zpow_eq_zpow_iff_modEq.mpr
    (hpow.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))

private theorem singleDelta_share_congr_mod {m : ℕ} {G : Type*} [Group G] {x : G} (hx : x ^ m = 1)
    {s₁ s₂ : ℤ} (hmod : s₁ ≡ s₂ [ZMOD m]) :
    x ^ s₁ = x ^ s₂ :=
  zpow_eq_zpow_iff_modEq.mpr
    (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))

end PolynomialSharing

section CoalitionVanishingShift

/-- Polynomial `δ * ∏ j ∈ C, (1 - inv j * X)` over `ZMod m`, vanishing at `j.val + 1` for all
`j ∈ C` and evaluating to `δ` at `0` whenever `inv j * ((j.val : ZMod m) + 1) = 1`. -/
private noncomputable def shiftPoly {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (δ : ZMod m) : Polynomial (ZMod m) :=
  Polynomial.C δ * ∏ j ∈ C, (1 - Polynomial.C (inv j) * Polynomial.X)

@[simp]
private theorem shiftPoly_eval_zero {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (δ : ZMod m) :
    (shiftPoly C inv δ).eval 0 = δ := by
  simp [shiftPoly, Polynomial.eval_prod]

private theorem shiftPoly_eval_mem {m n : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (hinv : ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1) (δ : ZMod m) {j : Fin n} (hj : j ∈ C) :
    (shiftPoly C inv δ).eval ((j.val : ZMod m) + 1) = 0 := by
  simp only [shiftPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ?_)
  simp [hinv j hj]

private theorem shiftPoly_eq_thresholdPoly {m n t : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (δ : ZMod m) (hC : C.card ≤ t) :
    shiftPoly C inv δ =
      thresholdPoly m t δ (fun k => (shiftPoly C inv δ).coeff (k.val + 1)) := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      shiftPoly_eval_zero, thresholdPoly_eval_zero]
  | succ i =>
    by_cases hi : i < t
    · rw [thresholdPoly_coeff_succ (d := δ) (a := fun k => (shiftPoly C inv δ).coeff (k.val + 1))
        ⟨i, hi⟩]
    · have hgt : (shiftPoly C inv δ).natDegree < i + 1 := by nat_degree [shiftPoly]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [thresholdPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      split_ifs with h
      · exact absurd h (fun heq => hi (by have := j.isLt; omega))
      · rfl

private theorem thresholdPoly_add_shift {m n t : ℕ} (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (d₀ d₁ : ZMod m) (a : Fin t → ZMod m) (hC : C.card ≤ t) :
    thresholdPoly m t d₁ (fun k => a k + (shiftPoly C inv (d₁ - d₀)).coeff (k.val + 1)) =
      thresholdPoly m t d₀ a + shiftPoly C inv (d₁ - d₀) := by
  conv_rhs => rw [shiftPoly_eq_thresholdPoly C inv (d₁ - d₀) hC]
  dsimp only [thresholdPoly]
  rw [add_add_add_comm, ← Polynomial.C_add, show d₀ + (d₁ - d₀) = d₁ by ring,
    ← Finset.sum_add_distrib]
  refine congrArg (Polynomial.C d₁ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [Polynomial.C_add, add_mul]

private theorem thresholdPolyLift_eval_add_shift_modEq {m n t : ℕ} [NeZero m]
    (C : Finset (Fin n)) (inv : Fin n → ZMod m)
    (hinv : ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1) (hC : C.card ≤ t)
    (d₀ d₁ : ZMod m) (a : Fin t → ZMod m) {j : Fin n} (hj : j ∈ C) :
    (thresholdPolyLift d₁ (fun k => a k + (shiftPoly C inv (d₁ - d₀)).coeff (k.val + 1))).eval
        ((j.val : ℤ) + 1) ≡
      (thresholdPolyLift d₀ a).eval ((j.val : ℤ) + 1) [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [eval_thresholdPolyLift_zmod, eval_thresholdPolyLift_zmod]
  rw [thresholdPoly_add_shift C inv d₀ d₁ a hC, Polynomial.eval_add]
  have hcast : (((j.val : ℤ) + 1 : ℤ) : ZMod m) = (j.val : ZMod m) + 1 := by push_cast; rfl
  rw [hcast, shiftPoly_eval_mem C inv hinv (d₁ - d₀) hj, add_zero]

private theorem exists_inv_of_coprime {m n : ℕ} (C : Finset (Fin n))
    (hcop : ∀ j ∈ C, Nat.Coprime (j.val + 1) m) :
    ∃ inv : Fin n → ZMod m, ∀ j ∈ C, inv j * ((j.val : ZMod m) + 1) = 1 := by
  classical
  refine ⟨fun j =>
    if hj : j ∈ C then (↑((ZMod.unitOfCoprime (j.val + 1) (hcop j hj))⁻¹) : ZMod m)
    else 0, ?_⟩
  intro j hj
  dsimp only
  split_ifs
  have hval : ((ZMod.unitOfCoprime (j.val + 1) (hcop j hj) : (ZMod m)ˣ) : ZMod m) =
      (j.val : ZMod m) + 1 := by
    simp [ZMod.coe_unitOfCoprime]
  rw [← hval, ← Units.val_mul, inv_mul_cancel, Units.val_one]

end CoalitionVanishingShift

section ConcretePrivacyAndExceedance

/-- Shoup `2Δ`-scaled partial signatures observed by coalition `C` for polynomial `(d, a)`. -/
@[expose] noncomputable def shoupCoalitionShares {m n t : ℕ} {G : Type*} [CommGroup G]
    (x : G) (d : ZMod m) (a : Fin t → ZMod m) (C : Finset (Fin n)) : (j : C) → G :=
  fun j => partialSigShoup n x ((thresholdPolyLift d a).eval ((Fin.val (Subtype.val j) : ℤ) + 1))

/-- Single-`Δ` partial shares observed by coalition `C` for polynomial `(d, a)`. -/
@[expose] noncomputable def singleDeltaCoalitionShares {m n t : ℕ} {G : Type*} [Group G]
    (x : G) (d : ZMod m) (a : Fin t → ZMod m) (C : Finset (Fin n)) : (j : C) → G :=
  fun j => x ^ (thresholdPolyLift d a).eval ((Fin.val (Subtype.val j) : ℤ) + 1)

/-- Shoup `2Δ` coalition partial-signature privacy game over uniform `(Fin t → ZMod m)`
polynomials. -/
@[expose] noncomputable def shoupPartialSigPrivacyGame
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k)))
    (d : ∀ k, ZMod (m k))
    (D : ∀ k, ((j : C k) → G k) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
    ProbComp.eval (D k (shoupCoalitionShares (x k) (d k) a (C k)))

/-- Single-`Δ` coalition share privacy game over uniform `(Fin t → ZMod m)` polynomials. -/
@[expose] noncomputable def singleDeltaSharePrivacyGame
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k)))
    (d : ∀ k, ZMod (m k))
    (D : ∀ k, ((j : C k) → G k) → ProbComp Bool) (k : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
    ProbComp.eval (D k (singleDeltaCoalitionShares (x k) (d k) a (C k)))

private theorem coalitionPrivacy_indistinguishableWithin_of_congr
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, NeZero (m k)]
    (C : ∀ k, Finset (Fin (n k))) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    (shares : ∀ k, ZMod (m k) → (Fin (t k) → ZMod (m k)) → (j : C k) → G k)
    (hcongr : ∀ k (d₀ d₁ : ZMod (m k)) (a₀ a₁ : Fin (t k) → ZMod (m k)),
      (∀ j ∈ C k,
        (thresholdPolyLift d₁ a₁).eval ((j.val : ℤ) + 1) ≡
          (thresholdPolyLift d₀ a₀).eval ((j.val : ℤ) + 1) [ZMOD m k]) →
      shares k d₀ a₀ = shares k d₁ a₁)
    (d₀ d₁ : ∀ k, ZMod (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D k => (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₀ k) a)))
      (fun D k => (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₁ k) a)))
      Within (fun _ _ => 0) := by
  intro k _ D _
  obtain ⟨inv, hinv⟩ := exists_inv_of_coprime (C k) (hcop k)
  let δ : Fin (t k) → ZMod (m k) := fun i =>
    (shiftPoly (C k) inv (d₁ k - d₀ k)).coeff (i.val + 1)
  have hdist :
      ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₀ k) a))) =
      ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
        ProbComp.eval (D k (shares k (d₁ k) a))) := by
    conv_rhs => rw [← Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight δ)]
    refine congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun a => ?_)
    have hEq : shares k (d₀ k) a = shares k (d₁ k) (a + δ) :=
      hcongr k (d₀ k) (d₁ k) a (a + δ) fun j hj =>
        thresholdPolyLift_eval_add_shift_modEq (C k) inv hinv (hC k) (d₀ k) (d₁ k) a hj
    exact congrArg (fun s => ProbComp.eval (D k s)) hEq
  dsimp only
  rw [hdist, Game.advantage_self]

/-- **Concrete `t`-party Shoup partial-signature privacy (`Game.IndistinguishableWithin`, error
`0`)**: for any resource predicate `Within`, if `2 ≤ n k`, `(x k) ^ (4 * m k) = 1`,
`(C k).card ≤ t k`, and every node `(j.val + 1)` in `C k` is coprime to `m k`, single-message
Shoup partial signatures on `x k` reveal zero information about `d`. -/
theorem shoupPartialSigPrivacy_indistinguishableWithin
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    (hn : ∀ k, 2 ≤ n k) (hx : ∀ k, (x k) ^ (4 * m k) = 1) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (shoupPartialSigPrivacyGame (t := t) x C d₀)
      (shoupPartialSigPrivacyGame (t := t) x C d₁)
      Within (fun _ _ => 0) :=
  coalitionPrivacy_indistinguishableWithin_of_congr C hC hcop
    (fun k d a => shoupCoalitionShares (x k) d a (C k))
    (fun k _ _ _ _ hmod => funext fun j =>
      shoup_partialSig_congr_mod (hn k) (hx k) (hmod j.val j.property).symm)
    d₀ d₁ Within

/-- **Concrete `t`-party single-`Δ` share privacy (`Game.IndistinguishableWithin`, error `0`)**:
when `(x k) ^ (m k) = 1`, `(C k).card ≤ t k`, and every node in `C k` is coprime to `m k`,
single-`Δ` coalition shares reveal zero information about `d` over arbitrary `Within`. -/
theorem singleDeltaSharePrivacy_indistinguishableWithin
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, Group (G k)] [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (C : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    (hx : ∀ k, (x k) ^ m k = 1) (hC : ∀ k, (C k).card ≤ t k)
    (hcop : ∀ k, ∀ j ∈ C k, Nat.Coprime (j.val + 1) (m k))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, ((j : C k) → G k) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (singleDeltaSharePrivacyGame (t := t) x C d₀)
      (singleDeltaSharePrivacyGame (t := t) x C d₁)
      Within (fun _ _ => 0) :=
  coalitionPrivacy_indistinguishableWithin_of_congr C hC hcop
    (fun k d a => singleDeltaCoalitionShares (x k) d a (C k))
    (fun k _ _ _ _ hmod => funext fun j =>
      singleDelta_share_congr_mod (hx k) (hmod j.val j.property).symm)
    d₀ d₁ Within

/-- Explicit threshold-exceedance distinguisher on `shoupPartialSigPrivacyGame` combining `t + 1`
Shoup partial signatures via `combineShoup`. -/
@[expose] def shoupExceedDistinguisher
    {m n : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    (x : ∀ k, G k) (S : ∀ k, Finset (Fin (n k))) (d₀ : ∀ k, ZMod (m k)) :
    ∀ k, ((j : S k) → G k) → ProbComp Bool :=
  fun k sigs =>
    let fullSigs : Fin (n k) → G k := fun i => if hi : i ∈ S k then sigs ⟨i, hi⟩ else 1
    pure (decide
      (combineShoup (n k) (S k) fullSigs =
        (x k) ^ (4 * (Nat.factorial (n k)) ^ 2 * (d₀ k).val)))

/-- Explicit threshold-exceedance distinguisher on `singleDeltaSharePrivacyGame` combining `t + 1`
single-`Δ` shares via `combineSingleDelta`. -/
@[expose] def singleDeltaExceedDistinguisher
    {m n : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    (x : ∀ k, G k) (S : ∀ k, Finset (Fin (n k))) (d₀ : ∀ k, ZMod (m k)) :
    ∀ k, ((j : S k) → G k) → ProbComp Bool :=
  fun k sigs =>
    let fullSigs : Fin (n k) → G k := fun i => if hi : i ∈ S k then sigs ⟨i, hi⟩ else 1
    pure (decide
      (combineSingleDelta (n k) (S k) fullSigs = (x k) ^ (Nat.factorial (n k) * (d₀ k).val)))

private theorem advantage_eq_one_of_comb
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, NeZero (m k)]
    (S : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k))
    (shares : ∀ k, ZMod (m k) → (Fin (t k) → ZMod (m k)) → (j : S k) → G k)
    (comb : ∀ k, (Fin (n k) → G k) → G k)
    (target : ∀ k, ZMod (m k) → G k)
    (k : ℕ)
    (full : ZMod (m k) → (Fin (t k) → ZMod (m k)) → Fin (n k) → G k)
    (hfull : ∀ d a (i : Fin (n k)) (hi : i ∈ S k), shares k d a ⟨i, hi⟩ = full d a i)
    (hcongr : ∀ f g : Fin (n k) → G k, (∀ i ∈ S k, f i = g i) → comb k f = comb k g)
    (heval : ∀ d a, comb k (full d a) = target k d)
    (hne : target k (d₁ k) ≠ target k (d₀ k)) :
    Game.advantage
        ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
          ProbComp.eval
            (let fullSigs : Fin (n k) → G k :=
              fun i => if hi : i ∈ S k then shares k (d₀ k) a ⟨i, hi⟩ else 1
             pure (decide (comb k fullSigs = target k (d₀ k)))))
        ((PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
          ProbComp.eval
            (let fullSigs : Fin (n k) → G k :=
              fun i => if hi : i ∈ S k then shares k (d₁ k) a ⟨i, hi⟩ else 1
             pure (decide (comb k fullSigs = target k (d₀ k))))) = 1 := by
  have hcomb (d : ZMod (m k)) (a : Fin (t k) → ZMod (m k)) :
      comb k (fun i => if hi : i ∈ S k then shares k d a ⟨i, hi⟩ else 1) = target k d :=
    (hcongr _ _ fun i hi => by simp [hi, hfull d a i hi]).trans (heval d a)
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb with ⟨a, rfl⟩
    simp [hcomb (d₀ k) a]
  · supp_cases hb with ⟨a, rfl⟩
    simp [hcomb (d₁ k) a, hne]

/-- **Exact `= 1` threshold-exceedance privacy break on `shoupPartialSigPrivacyGame`**: whenever
`t k < (S k).card` and combined group elements are distinct
(`(x k) ^ (4 * (n k)! ^ 2 * (d₀ k).val) ≠ (x k) ^ (4 * (n k)! ^ 2 * (d₁ k).val)`),
`shoupExceedDistinguisher` achieves advantage `= 1` at `k`. -/
theorem advantage_shoupPartialSigPrivacyGame_exceed_eq_one
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (S : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k)) {k : ℕ}
    (htS : t k < (S k).card)
    (hne : (x k) ^ (4 * (Nat.factorial (n k)) ^ 2 * (d₀ k).val) ≠
      (x k) ^ (4 * (Nat.factorial (n k)) ^ 2 * (d₁ k).val)) :
    Game.advantage
      (shoupPartialSigPrivacyGame (t := t) x S d₀ (shoupExceedDistinguisher x S d₀) k)
      (shoupPartialSigPrivacyGame (t := t) x S d₁ (shoupExceedDistinguisher x S d₀) k) = 1 :=
  advantage_eq_one_of_comb S d₀ d₁
    (fun k d a => shoupCoalitionShares (x k) d a (S k))
    (fun k sigs => combineShoup (n k) (S k) sigs)
    (fun k d => (x k) ^ (4 * (Nat.factorial (n k)) ^ 2 * d.val))
    k
    (fun d a i => partialSigShoup (n k) (x k) ((thresholdPolyLift d a).eval ((i.val : ℤ) + 1)))
    (fun _ _ _ _ => rfl)
    (fun _ _ h => Finset.prod_congr rfl fun i hi => by rw [h i hi])
    (fun d a => by
      rw [combineShoup_eq_zpow (x k) (thresholdPolyLift_degree_lt htS d a),
        thresholdPolyLift_eval_zero]
      norm_cast)
    hne.symm

/-- **Exact `= 1` threshold-exceedance privacy break on `singleDeltaSharePrivacyGame`**: whenever
`t k < (S k).card` and combined group elements are distinct
(`(x k) ^ ((n k)! * (d₀ k).val) ≠ (x k) ^ ((n k)! * (d₁ k).val)`),
`singleDeltaExceedDistinguisher` achieves advantage `= 1` at `k`. -/
theorem advantage_singleDeltaSharePrivacyGame_exceed_eq_one
    {m n t : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, NeZero (m k)]
    (x : ∀ k, G k) (S : ∀ k, Finset (Fin (n k))) (d₀ d₁ : ∀ k, ZMod (m k)) {k : ℕ}
    (htS : t k < (S k).card)
    (hne : (x k) ^ (Nat.factorial (n k) * (d₀ k).val) ≠
      (x k) ^ (Nat.factorial (n k) * (d₁ k).val)) :
    Game.advantage
      (singleDeltaSharePrivacyGame (t := t) x S d₀ (singleDeltaExceedDistinguisher x S d₀) k)
      (singleDeltaSharePrivacyGame (t := t) x S d₁ (singleDeltaExceedDistinguisher x S d₀) k) =
        1 :=
  advantage_eq_one_of_comb S d₀ d₁
    (fun k d a => singleDeltaCoalitionShares (x k) d a (S k))
    (fun k sigs => combineSingleDelta (n k) (S k) sigs)
    (fun k d => (x k) ^ (Nat.factorial (n k) * d.val))
    k
    (fun d a i => (x k) ^ ((thresholdPolyLift d a).eval ((i.val : ℤ) + 1)))
    (fun _ _ _ _ => rfl)
    (fun _ _ h => Finset.prod_congr rfl fun i hi => by rw [h i hi])
    (fun d a => by
      rw [combineSingleDelta_eq_zpow (x k) (thresholdPolyLift_degree_lt htS d a),
        thresholdPolyLift_eval_zero]
      norm_cast)
    hne.symm

end ConcretePrivacyAndExceedance

section HonestExtractionAndThresholdExceedance

/-- Game testing whether an adversary selecting a coalition `S` (accepted when `t k < S.card`)
causes Shoup `combineShoup` + `extractSig` over `(ZMod (N k))ˣ` to fail producing `y ^ e = x`. -/
@[expose] noncomputable def shoupCoalitionSelectFailGame
    {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → ProbComp (Finset (Fin (n k)))) (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      (ProbComp.eval (A k x)).map fun S =>
        let sigs := fun i : Fin (n k) =>
          partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))
        let w := combineShoup (n k) S sigs
        let y := extractSig (e k) (4 * (Nat.factorial (n k)) ^ 2) w x
        decide (t k < S.card ∧ y ^ e k ≠ x)

/-- **Concrete `0`-error Shoup reconstruction correctness (`Game.SuccWithin`, error `0`)**: over
`(ZMod (N k))ˣ`, every adversary selecting an authorized coalition `S` (`t k < S.card`) under
valid Shoup parameters reconstructs a valid `e`-th root with failure probability `0` over
arbitrary `Within`. -/
theorem shoupCoalitionSelectFail_succWithin
    {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (dShare : ∀ k, ZMod (m k))
    (hm : ∀ k, (N k).totient ∣ 4 * m k)
    (hed : ∀ k, e k * (dShare k).val ≡ 1 [MOD m k])
    (he : ∀ k, Nat.Coprime (e k) (4 * (Nat.factorial (n k)) ^ 2))
    {Resource : Type*}
    (Within : ℕ → Resource → (∀ k, (ZMod (N k))ˣ → ProbComp (Finset (Fin (n k)))) → Prop) :
    Game.SuccWithin (shoupCoalitionSelectFailGame (t := t) (e := e) xGen dShare)
      Within (fun _ _ => 0) := by
  intro k _ A _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [shoupCoalitionSelectFailGame] with ⟨x, _, a, S, _, rfl⟩
  exact decide_eq_false_iff_not.mpr fun ⟨htS, hne⟩ =>
    hne (thresholdRSA_shoup_zmodUnits (hm k) (hed k) (he k) x
      (thresholdPolyLift_degree_lt htS (dShare k) a) (by rw [thresholdPolyLift_eval_zero]))

/-- Threshold-exceedance root-forgery game giving `A` a challenge `x` and `t + 1` Shoup partial
signatures on `S` (`t < S.card`). -/
@[expose] noncomputable def shoupExceedRootForgeGame {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (S : ∀ k, Finset (Fin (n k))) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → ((j : S k) → (ZMod (N k))ˣ) → ProbComp (ZMod (N k))ˣ) (k : ℕ) :
    Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      (ProbComp.eval (A k x (shoupCoalitionShares x (dShare k) a (S k)))).map fun y =>
        decide (y ^ e k = x)

/-- Threshold-exceedance root-forgery attacker combining `t + 1` Shoup partial signatures via
`combineShoup` and `extractSig`. -/
@[expose] def shoupThresholdForger {n e : ℕ → ℕ} {G : ℕ → Type*} [∀ k, CommGroup (G k)]
    (S : ∀ k, Finset (Fin (n k))) :
    ∀ k, G k → ((j : S k) → G k) → ProbComp (G k) :=
  fun k x sigs =>
    let fullSigs : Fin (n k) → G k := fun i =>
      if hi : i ∈ S k then sigs ⟨i, hi⟩ else 1
    let w := combineShoup (n k) (S k) fullSigs
    pure (extractSig (e k) (4 * (Nat.factorial (n k)) ^ 2) w x)

/-- **Exact `= 1` threshold-exceedance forgery against Shoup `2Δ` threshold RSA**: when
`t k < (S k).card`, combining the `t + 1` corrupt signers' Shoup shares forges a valid `e`-th root
with probability `= 1` at `k`. -/
theorem succProbability_shoupExceedRootForgeGame_eq_one
    {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    {xGen : ∀ k, PMF (ZMod (N k))ˣ} {S : ∀ k, Finset (Fin (n k))} {dShare : ∀ k, ZMod (m k)}
    {k : ℕ}
    (htS : t k < (S k).card) (hm : (N k).totient ∣ 4 * m k)
    (hed : e k * (dShare k).val ≡ 1 [MOD m k])
    (he : Nat.Coprime (e k) (4 * (Nat.factorial (n k)) ^ 2)) :
    Game.succProbability
      (shoupExceedRootForgeGame (t := t) (e := e) xGen S dShare
        (shoupThresholdForger (e := e) S) k) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [shoupExceedRootForgeGame, shoupThresholdForger] with ⟨x, _, a, rfl⟩
  refine decide_eq_true ?_
  have hcomb :
      combineShoup (n k) (S k) (fun i =>
        if hi : i ∈ S k then shoupCoalitionShares x (dShare k) a (S k) ⟨i, hi⟩ else 1) =
      combineShoup (n k) (S k) (fun i =>
        partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi, shoupCoalitionShares]
  rw [hcomb]
  exact thresholdRSA_shoup_zmodUnits hm hed he x
    (thresholdPolyLift_degree_lt htS (dShare k) a) (by rw [thresholdPolyLift_eval_zero])

/-- Replace party `i₀`'s partial signature by `sigs i₀ * err`. -/
@[expose] def corruptShareSigs {n : ℕ} {G : Type*} [Mul G]
    (sigs : Fin n → G) (i₀ : Fin n) (err : G) : Fin n → G :=
  fun i => if i = i₀ then sigs i * err else sigs i

/-- Multiplicative corruption of a single share `i₀ ∈ S` by `err` shifts
`(combineShoup n S sigs) ^ e` by `err ^ (2 * lagrangeInt n S i₀ * e)`. -/
theorem combineShoup_corruptShare_pow_e {n e : ℕ} {G : Type*} [CommGroup G]
    {S : Finset (Fin n)} (sigs : Fin n → G) {i₀ : Fin n} (hi₀ : i₀ ∈ S) (err : G) :
    (combineShoup n S (corruptShareSigs sigs i₀ err)) ^ e =
      (combineShoup n S sigs) ^ e * err ^ (2 * lagrangeInt n S i₀ * (e : ℤ)) := by
  classical
  have hcomb :
      combineShoup n S (corruptShareSigs sigs i₀ err) =
        combineShoup n S sigs * err ^ (2 * lagrangeInt n S i₀) := by
    simp only [combineShoup, corruptShareSigs]
    rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
    simp only [↓reduceIte, mul_zpow]
    have hrest :
        (∏ i ∈ S.erase i₀, (if i = i₀ then sigs i * err else sigs i) ^ (2 * lagrangeInt n S i)) =
          ∏ i ∈ S.erase i₀, sigs i ^ (2 * lagrangeInt n S i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    ac_rfl
  rw [hcomb, mul_pow, ← zpow_natCast (err ^ (2 * lagrangeInt n S i₀)), ← zpow_mul]

/-- Malicious share combiner returning `corruptShareSigs sigs i₀ err` so Shoup's verification check
`w ^ e = x ^ (4 * (n!)^2)` fails with probability `= 1`. -/
@[expose] def corruptShareAttacker {n : ℕ → ℕ} {G : ℕ → Type*} [∀ k, Mul (G k)]
    (i₀ : ∀ k, Fin (n k)) (err : ∀ k, G k) :
    ∀ k, G k → (Fin (n k) → G k) → ProbComp (Fin (n k) → G k) :=
  fun k _ sigs => pure (corruptShareSigs sigs (i₀ k) (err k))

/-- Invalid-share attack game (modeling unverified partial-signature combination): draws
`x ← xGen k`, generates honest Shoup shares from `a`, passes them to `A`, and succeeds iff `A`'s
output fails Shoup's equation `w ^ e = x ^ (4 * (n!)^2)`. -/
@[expose] noncomputable def shoupCorruptShareFailGame {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    (xGen : ∀ k, PMF (ZMod (N k))ˣ) (S : ∀ k, Finset (Fin (n k))) (dShare : ∀ k, ZMod (m k))
    (A : ∀ k, (ZMod (N k))ˣ → (Fin (n k) → (ZMod (N k))ˣ) → ProbComp (Fin (n k) → (ZMod (N k))ˣ))
    (k : ℕ) : Game :=
  (xGen k).bind fun x =>
    (PMF.uniformOfFintype (Fin (t k) → ZMod (m k))).bind fun a =>
      let sigs := fun i : Fin (n k) =>
        partialSigShoup (n k) x ((thresholdPolyLift (dShare k) a).eval ((i.val : ℤ) + 1))
      (ProbComp.eval (A k x sigs)).map fun sigs' =>
        decide ((combineShoup (n k) (S k) sigs') ^ e k ≠ x ^ (4 * (Nat.factorial (n k)) ^ 2))

/-- **Exact `= 1` invalid-share verification failure**: corrupting a single share `i₀ ∈ S` by `err`
with `err ^ (2 * lagrangeInt n S i₀ * e) ≠ 1` breaks Shoup's `w ^ e = x ^ (4 * (n!)^2)` relation
with probability `= 1` at `k`. -/
theorem succProbability_shoupCorruptShareFailGame_eq_one
    {N m t n e : ℕ → ℕ} [∀ k, NeZero (m k)]
    {xGen : ∀ k, PMF (ZMod (N k))ˣ} {S : ∀ k, Finset (Fin (n k))} {dShare : ∀ k, ZMod (m k)}
    (i₀ : ∀ k, Fin (n k)) (err : ∀ k, (ZMod (N k))ˣ) {k : ℕ}
    (htS : t k < (S k).card) (hm : (N k).totient ∣ 4 * m k)
    (hed : e k * (dShare k).val ≡ 1 [MOD m k])
    (hi₀ : i₀ k ∈ S k)
    (herr : (err k) ^ (2 * lagrangeInt (n k) (S k) (i₀ k) * (e k : ℤ)) ≠ 1) :
    Game.succProbability
      (shoupCorruptShareFailGame (t := t) (e := e) xGen S dShare
        (corruptShareAttacker i₀ err) k) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [shoupCorruptShareFailGame, corruptShareAttacker] with ⟨x, _, a, rfl⟩
  refine decide_eq_true ?_
  rcases hm with ⟨q, hq⟩
  have hx4m : x ^ (4 * m k) = 1 := by
    rw [hq, pow_mul, ZMod.pow_totient, one_pow]
  have hed4 : (x ^ 4) ^ (e k * (dShare k).val) = x ^ 4 := by
    have hx4 : (x ^ 4) ^ m k = 1 := by rwa [← pow_mul]
    exact (pow_eq_pow_of_modEq hed hx4).trans (pow_one _)
  have hhonest := combineShoup_pow_e (G := (ZMod (N k))ˣ) hx4m hed4
    (thresholdPolyLift_degree_lt htS (dShare k) a) (by rw [thresholdPolyLift_eval_zero])
  rw [combineShoup_corruptShare_pow_e _ hi₀ (err k), hhonest]
  intro heq
  exact herr (mul_left_cancel (a := x ^ (4 * (Nat.factorial (n k)) ^ 2)) (by simpa using heq))

end HonestExtractionAndThresholdExceedance

end Cslib.Crypto.Protocols.ThresholdRSA
