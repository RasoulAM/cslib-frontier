/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Algebra.Polynomial.Degree

/-!
# Decoding generalized Reed–Solomon codes

Use the canonical parity-check matrix with arbitrary nonzero column multipliers `v`.
Multiplying symbols by these weights converts its checks to consecutive power checks
starting at zero. The error locations stay fixed, and the magnitude at position `i`
is scaled by `v i`. This reduces decoding to the existing locator and evaluator API.

The number of checks is `r = d - 1`. Euclid and the polynomial-pair Berlekamp–Massey
algorithm consume all `r` coefficients. The error word is the output of Figure 6.2.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, Chapter 6, pp. 183–204][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n r : ℕ} {loc v c e : Fin n → F}

variable [DecidableEq F]

/-- Roth's locator and evaluator. The evaluator uses errors scaled by the column multipliers. -/
@[expose] noncomputable def grsErrorPair (loc v e : Fin n → F) : RecurrencePair F :=
  ⟨bchErrorLocator loc e, bchErrorEvaluator loc 0 (e * v)⟩

private theorem scale_support (hv : ∀ i, e i ≠ 0 → v i ≠ 0) :
    (univ.filter fun i => (e * v) i ≠ 0) = univ.filter fun i => e i ≠ 0 := by
  ext i
  simpa using hv i

/-- The evaluator as a sum over the positions of the errors. -/
theorem grsErrorPair_ω (hv : ∀ i, e i ≠ 0 → v i ≠ 0) : (grsErrorPair loc v e).ω =
    bchEvaluatorOn loc 0 (e * v) (univ.filter fun i => e i ≠ 0) := by
  simp only [grsErrorPair, bchErrorEvaluator, scale_support hv]

/-- The true pair is a normalized recurrence. The evaluator has degree below the number of errors,
the pair is coprime, and for nonzero locators at the errors the degree of the locator is the number
of errors. The zero-error pair has evaluator of degree `⊥`. -/
theorem grs_key_equation (hi : Set.InjOn loc {i | e i ≠ 0}) (hv : ∀ i, e i ≠ 0 → v i ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r)) :
    let P := grsErrorPair loc v e
    P.IsRecurrence (bchSyndromePrefix loc 0 r ((c + e) * v)) r ∧
      ((∀ i, e i ≠ 0 → loc i ≠ 0) → P.σ.natDegree = cyclicWordWeight e) ∧
      P.ω.degree < ↑(cyclicWordWeight e) ∧ IsCoprime P.σ P.ω := by
  have checks : ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
    simpa only [zero_add] using mem_parityCheckCode_grsParityCheck.mp hc
  have hω := grsErrorPair_ω (loc := loc) hv
  have key := bch_key_equation_dvd_on loc 0 r (e := e * v) checks
    (univ.filter fun i => e i ≠ 0) fun i h => mem_filter.mpr ⟨mem_univ i, left_ne_zero_of_mul h⟩
  rw [← add_mul] at key
  refine ⟨⟨?_, hω ▸ key⟩, fun hn => bchLocatorOn_natDegree fun i h => hn i (mem_filter.mp h).2,
    ?_, ?_⟩
  · simp [grsErrorPair, bchErrorLocator, bchLocatorOn, coeff_zero_eq_eval_zero, eval_prod]
  · rw [hω, Cslib.ForMathlib.Polynomial.degree_lt_iff_eq_zero_or_natDegree_lt]
    exact bchEvaluatorOn_eq_zero_or_natDegree_lt loc 0 (e * v) _
  · rw [hω]
    exact isCoprime_bchLocatorOn_bchEvaluatorOn 0 (by simpa using hi) subset_rfl
      fun i h => mul_ne_zero (mem_filter.mp h).2 (hv i (mem_filter.mp h).2)

/-- The order of the true pair is the number of errors. An error at a zero locator lowers the degree
of the locator, but then the evaluator has the largest degree it can have. -/
private theorem grsErrorPair_order (hi : Set.InjOn loc {i | e i ≠ 0})
    (hv : ∀ i, e i ≠ 0 → v i ≠ 0) : (grsErrorPair loc v e).order = cyclicWordWeight e := by
  obtain ⟨-, hL, hO, -⟩ := grs_key_equation (r := 0) hi hv (Submodule.zero_mem _)
  refine le_antisymm (max_le (natDegree_bchLocatorOn_le loc _) ?_) ?_
  · by_cases h : (grsErrorPair loc v e).ω = 0
    · simp [h]
    rw [natDegree_X_mul h]
    exact (natDegree_lt_iff_degree_lt h).mpr hO
  by_cases hn : ∀ i, e i ≠ 0 → loc i ≠ 0
  · exact (hL hn).ge.trans (le_max_left _ _)
  push Not at hn
  obtain ⟨i, hei, h0⟩ := hn
  let J := univ.filter fun i => e i ≠ 0
  have hiJ : i ∈ J := mem_filter.mpr ⟨mem_univ i, hei⟩
  have hdel {E : Finset (Fin n)} (hE : i ∈ E) :
      bchLocatorOn loc (E.erase i) = bchLocatorOn loc E := by
    rw [bchLocatorOn, bchLocatorOn, ← mul_prod_erase E _ hE]
    simp [h0]
  have hL' : ∀ j ∈ J.erase i, loc j ≠ 0 := fun j hj hz => ne_of_mem_erase hj
    (hi (mem_filter.mp (mem_of_mem_erase hj)).2 hei (hz.trans h0.symm))
  have hne : bchLocatorOn loc (J.erase i) ≠ 0 := fun h => by
    simpa [bchLocatorOn, eval_prod] using congrArg (eval 0) h
  have hc : (grsErrorPair loc v e).ω.coeff (J.erase i).card ≠ 0 := by
    rw [grsErrorPair_ω hv, bchEvaluatorOn, finsetSum_coeff, sum_eq_single_of_mem i hiJ ?_]
    · rw [coeff_C_mul, ← bchLocatorOn_natDegree hL', pow_zero, mul_one]
      exact mul_ne_zero (mul_ne_zero hei (hv i hei)) (leadingCoeff_ne_zero.mpr hne)
    · intro j hj hji
      change (C _ * bchLocatorOn loc (J.erase j)).coeff _ = 0
      rw [← hdel (mem_erase.mpr ⟨hji.symm, hiJ⟩), coeff_C_mul, coeff_eq_zero_of_natDegree_lt,
        mul_zero]
      refine (natDegree_bchLocatorOn_le loc _).trans_lt ?_
      rw [erase_right_comm]
      exact card_erase_lt_of_mem (mem_erase.mpr ⟨hji, hj⟩)
  have h1 := le_natDegree_of_ne_zero hc
  have hω : (grsErrorPair loc v e).ω ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  refine le_trans ?_ (le_max_right _ _)
  rw [natDegree_X_mul hω]
  exact (card_erase_add_one hiJ).ge.trans (Nat.succ_le_succ h1)

/-- Forney's formula with general column multipliers, including the nonvanishing
of the derivative at every error location. -/
theorem grs_forney (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) {i : Fin n} (he : e i ≠ 0) :
    let P := grsErrorPair loc v e
    let x := (loc i)⁻¹
    P.σ.derivative.eval x ≠ 0 ∧
      -loc i * P.ω.eval x / (v i * P.σ.derivative.eval x) = e i := by
  obtain ⟨hd, hf⟩ := bch_forney_formula hn hi 0 (e * v)
    (E := univ.filter fun j => e j ≠ 0) (mem_filter.mpr ⟨mem_univ i, he⟩)
  rw [Pi.mul_apply, pow_zero, inv_one, mul_one, ← div_eq_mul_inv] at hf
  refine ⟨hd, ?_⟩
  dsimp only [grsErrorPair, bchErrorEvaluator, bchErrorLocator]
  rw [scale_support fun i _ => hv i, mul_comm (v i), ← div_div, ← hf,
    mul_div_cancel_right₀ _ (hv i)]

/-- The error word computed in the root search and magnitude steps of Figure 6.2. -/
@[expose] noncomputable def grsForneyErrors (loc v : Fin n → F) (P : RecurrencePair F) :
    Fin n → F := fun i =>
  let x := (loc i)⁻¹
  if P.σ.eval x = 0 then -loc i * P.ω.eval x / (v i * P.σ.derivative.eval x) else 0

/-- Scaling both polynomials preserves the root test and the quotient of evaluations. -/
theorem grsForneyErrors_scale (loc v : Fin n → F) (P : RecurrencePair F) {a : F}
    (ha : a ≠ 0) :
    grsForneyErrors loc v ⟨C a * P.σ, C a * P.ω⟩ = grsForneyErrors loc v P := by
  funext i
  simp only [grsForneyErrors, derivative_C_mul, eval_mul, eval_C, mul_eq_zero,
    ha, false_or, mul_left_comm (-loc i) a, mul_left_comm (v i) a, mul_div_mul_left _ _ ha]

/-- Forney recovery from the true pair, including error-free positions. -/
theorem grsForneyErrors_eq (hn : ∀ i, loc i ≠ 0) (hi : Function.Injective loc)
    (hv : ∀ i, v i ≠ 0) (e : Fin n → F) :
    grsForneyErrors loc v (grsErrorPair loc v e) = e := by
  funext i
  simp only [grsForneyErrors, grsErrorPair, bchErrorLocator_eval_inv_eq_zero_iff hn hi]
  split
  · next h => exact (grs_forney hn hi hv h).2
  · next h => exact (not_not.mp h).symm

/-- [Roth2006], Proposition 6.1, pp. 187–188, with the corrected (6.8). All bounded
solutions are polynomial multiples. For a nonzero locator, attaining the lower bound
on its degree is equivalent to coprimality and forces a common nonzero scalar. -/
theorem grs_key_solutions (hn : ∀ i, e i ≠ 0 → loc i ≠ 0) (hi : Set.InjOn loc {i | e i ≠ 0})
    (hv : ∀ i, e i ≠ 0 → v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (he : 2 * cyclicWordWeight e ≤ r) {lam omg : F[X]}
    (hl : lam.natDegree ≤ r / 2) (hg : omg.degree < ↑((r + 1) / 2)) :
    let P := grsErrorPair loc v e
    let S := bchSyndromePrefix loc 0 r ((c + e) * v)
    (X ^ r ∣ lam * S - omg ↔ ∃ q : F[X], lam = P.σ * q ∧ omg = P.ω * q) ∧
      (X ^ r ∣ lam * S - omg → lam ≠ 0 →
        cyclicWordWeight e ≤ lam.natDegree ∧
        (lam.natDegree = cyclicWordWeight e ↔ IsCoprime lam omg) ∧
        (lam.natDegree = cyclicWordWeight e →
          ∃ a : F, a ≠ 0 ∧ lam = C a * P.σ ∧ omg = C a * P.ω)) := by
  intro P S
  obtain ⟨hp, hL, hO, hcp⟩ := grs_key_equation hi hv hc
  replace hL := hL hn
  change P.IsRecurrence S r at hp
  change P.σ.natDegree = _ at hL
  have hnz : P.σ ≠ 0 := fun hz => (zero_ne_one : (0 : F) ≠ 1) (by simpa [hz] using hp.1)
  have iff := keyEquation_iff_mul (Λ := P.σ) hcp (by omega)
    (hO.trans_le (Nat.cast_le.mpr (by omega))) hp.2 hl hg
  refine ⟨iff, fun hk hne => ?_⟩
  obtain ⟨q, rfl, rfl⟩ := iff.mp hk
  have hq : q ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul hnz hq, hL]
  have scalar (h : cyclicWordWeight e + q.natDegree = cyclicWordWeight e) :
      ∃ a : F, a ≠ 0 ∧ q = C a := by
    have eq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
    exact ⟨_, fun hz => hq (by rw [eq, hz, map_zero]), eq⟩
  refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨a, ha, eq⟩ := scalar h
    rw [eq, isCoprime_mul_unit_right ((isUnit_iff_ne_zero.mpr ha).map C)]
    exact hcp
  · have hu := h.isUnit_of_dvd' (dvd_mul_left q _) (dvd_mul_left q _)
    rw [natDegree_eq_zero_of_isUnit hu, add_zero]
  · obtain ⟨a, ha, eq⟩ := scalar h
    exact ⟨a, ha, by rw [eq, mul_comm], by rw [eq, mul_comm]⟩

/-- [Roth2006], Corollary 6.5, p. 194 and §6.7.1, pp. 198–199. For any correctable error,
the normalized Euclidean solution and Figure 6.5's final recurrence are the true
pair. The minimal order is exactly the error weight, even when it is zero. A zero locator is
allowed. -/
theorem grs_keySolvers (hi : Set.InjOn loc {i | e i ≠ 0}) (hv : ∀ i, e i ≠ 0 → v i ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (he : 2 * cyclicWordWeight e ≤ r) :
    let P := grsErrorPair loc v e
    let S := bchSyndromePrefix loc 0 r ((c + e) * v)
    sugiyamaKeySolvePrefix r S = P ∧ (RecurrencePair.run S r).current = P ∧
      P.order = cyclicWordWeight e := by
  intro P S
  obtain ⟨hp, -, hO, hcp⟩ := grs_key_equation hi hv hc
  have ho : P.order = cyclicWordWeight e := grsErrorPair_order hi hv
  have hL : P.σ.natDegree ≤ cyclicWordWeight e := natDegree_bchLocatorOn_le loc _
  have hm := RecurrencePair.run_isMinimal S r
  refine ⟨sugiyamaKeySolvePrefix_eq (bchSyndromePrefix_degree_lt _ _ _ _) hp hcp (by omega)
    (hO.trans_le (Nat.cast_le.mpr (by omega))), ?_, ho⟩
  exact hm.1.eq_of_order_add_le hp hm.isCoprime hcp (by have := hm.2 P hp; omega)

/-- [Roth2006], Problem 6.17, p. 215, with `r = d - 1`. For a correctable error, the algorithm of
Figure 6.5 may stop at the first `i` with `⌊r / 2⌋ + order ≤ i`. The current pair is then the true
pair. The test holds at `i = r` at the latest. -/
theorem grs_earlyStopping (hi : Set.InjOn loc {i | e i ≠ 0}) (hv : ∀ i, e i ≠ 0 → v i ≠ 0)
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r)) (he : 2 * cyclicWordWeight e ≤ r) :
    let S := bchSyndromePrefix loc 0 r ((c + e) * v)
    r / 2 + (RecurrencePair.run S r).current.order ≤ r ∧
      ∀ i ≤ r, r / 2 + (RecurrencePair.run S i).current.order ≤ i →
        (RecurrencePair.run S i).current = grsErrorPair loc v e := by
  intro S
  obtain ⟨hp, -, -, hcp⟩ := grs_key_equation hi hv hc
  have ho := grsErrorPair_order hi hv
  refine ⟨?_, fun i hir h => ?_⟩
  · have := (RecurrencePair.run_isMinimal S r).2 _ hp
    omega
  have hm := RecurrencePair.run_isMinimal S i
  exact hm.1.eq_of_order_add_le ⟨hp.1, (pow_dvd_pow X hir).trans hp.2⟩ hm.isCoprime hcp
    (by omega)

end Cslib.Code
