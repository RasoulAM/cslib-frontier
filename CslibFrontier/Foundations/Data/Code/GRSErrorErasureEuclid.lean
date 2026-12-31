/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
public import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import Mathlib.Tactic.LinearCombination

/-!
# Decoding errors and erasures by Euclid's algorithm

Multiply the syndrome polynomial by the locator of the erasures and reduce it modulo `X ^ r`. The
locator of the unknown errors and the evaluator of all marked positions solve the key equation of
this modified syndrome. Euclid's algorithm finds them when it stops at half of `r` plus the number
of erasures, rounded up.

A zero locator is allowed. It contributes the factor one to the locator polynomials, so an error
there is not found as a root.

The errors-and-erasures decoder `erasureBMDecode` solves the same problem by a recurrence.

## Main results

* `Cslib.Code.grs_errorErasure_euclid`: the modified key equation and its solution by Euclid.
* `Cslib.Code.grs_modifiedSyndrome_eq_zero_iff`, `Cslib.Code.grs_evaluatorOn_eq_zero_iff`: the
  modified syndrome and the evaluator vanish only for the zero error word.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problem 6.11, pp. 207–208.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney PolynomialEuclid

variable {F : Type*} [Field F] {n r : ℕ} {loc v c e : Fin n → F}

private theorem isCoprime_X_pow_bchLocatorOn (loc : Fin n → F) (E : Finset (Fin n)) (r : ℕ) :
    IsCoprime (X ^ r) (bchLocatorOn loc E) :=
  IsCoprime.pow_left (IsCoprime.prod_right fun i _ => ⟨C (loc i), 1, by ring⟩)

/-- [Roth2006], Problem 6.11(6)–(7), p. 208, with `r = d - 1`. `K` is the set of erasures and `J`
the set of errors outside it. An erased position may carry the correct value. -/
theorem grs_errorErasure_euclid {J K : Finset (Fin n)} (hi : Set.InjOn loc ↑(K ∪ J))
    (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (hJK : Disjoint J K) (hv : ∀ i ∈ J, v i ≠ 0) (hJ : ∀ i ∈ J, e i ≠ 0)
    (cover : ∀ i, e i ≠ 0 → i ∈ K ∪ J) (budget : 2 * J.card + K.card ≤ r) :
    let S := (bchLocatorOn loc K * bchSyndromePrefix loc 0 r ((c + e) * v)) %ₘ (X ^ r)
    let k := (r + K.card + 1) / 2
    let z := row (X ^ r) S (stopIndex (X ^ r) S k + 1)
    X ^ r ∣ bchLocatorOn loc J * S - bchEvaluatorOn loc 0 (e * v) (K ∪ J) ∧
      ∃ a : F, a ≠ 0 ∧ bchLocatorOn loc J = C a * z.t ∧
        bchEvaluatorOn loc 0 (e * v) (K ∪ J) = C a * z.r := by
  intro S k z
  have hm := monic_X_pow (R := F) r
  have checks : ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
    simpa only [zero_add] using mem_parityCheckCode_grsParityCheck.mp hc
  have key := bch_key_equation_dvd_on loc 0 r (e := e * v) checks (K ∪ J)
    fun i h => cover i (left_ne_zero_of_mul h)
  rw [← add_mul, bchLocatorOn, prod_union hJK.symm, ← bchLocatorOn, ← bchLocatorOn] at key
  have hk : X ^ r ∣ bchLocatorOn loc J * S - bchEvaluatorOn loc 0 (e * v) (K ∪ J) := by
    obtain ⟨q, hq⟩ := key
    have h := modByMonic_add_div (bchLocatorOn loc K *
      bchSyndromePrefix loc 0 r ((c + e) * v)) (X ^ r : F[X])
    exact ⟨q - bchLocatorOn loc J * (bchLocatorOn loc K *
      bchSyndromePrefix loc 0 r ((c + e) * v) /ₘ X ^ r), by
        linear_combination hq + bchLocatorOn loc J * h⟩
  refine ⟨hk, ?_⟩
  have hcard : (K ∪ J).card = K.card + J.card := card_union_of_disjoint hJK.symm
  have hS : S.degree < (X ^ r : F[X]).degree := degree_modByMonic_lt _ hm
  refine approximation_at_cutoff hS
    (isCoprime_bchLocatorOn_bchEvaluatorOn 0 hi subset_union_right
      fun i h => mul_ne_zero (hJ i h) (hv i h)) hk ?_ ?_
  · have := natDegree_bchLocatorOn_le loc J
    rw [natDegree_X_pow]
    dsimp only [k]
    omega
  · rw [Cslib.ForMathlib.Polynomial.degree_lt_iff_eq_zero_or_natDegree_lt]
    refine (bchEvaluatorOn_eq_zero_or_natDegree_lt loc 0 (e * v) (K ∪ J)).imp_right fun h => ?_
    dsimp only [k]
    omega

/-- [Roth2006], Problem 6.11(3), p. 208. The evaluator of a set of marked positions that contains
all errors vanishes only for the zero error word. -/
theorem grs_evaluatorOn_eq_zero_iff (hi : Set.InjOn loc {i | e i ≠ 0})
    (hv : ∀ i, e i ≠ 0 → v i ≠ 0) {U : Finset (Fin n)} (cover : ∀ i, e i ≠ 0 → i ∈ U) :
    bchEvaluatorOn loc 0 (e * v) U = 0 ↔ e = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, bchEvaluatorOn]⟩
  classical
  have hw (j : ℕ) : ∑ i, (e * v) i * loc i ^ j = 0 := by
    have key := bch_key_equation_dvd_on loc 0 (j + 1) (c := 0) (e := e * v) (by simp) U
      fun i h => cover i (left_ne_zero_of_mul h)
    rw [h, sub_zero, zero_add] at key
    have := X_pow_dvd_iff.mp ((isCoprime_X_pow_bchLocatorOn loc U _).dvd_of_dvd_mul_left key) j
      (Nat.lt_succ_self _)
    rwa [bchSyndromePrefix_coeff _ _ _ _ (Nat.lt_succ_self _), zero_add] at this
  by_contra he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp he
  obtain ⟨j, -, hj⟩ := exists_grs_syndrome_ne_zero (w := e * v) (i := 0)
    ⟨k, mul_ne_zero hk (hv k hk), .inr rfl⟩ (hi.mono fun _ h => left_ne_zero_of_mul h)
  exact hj (hw j)

/-- [Roth2006], Problem 6.11(1), p. 208. For an error word of weight at most `r`, the syndrome
modified by any set `K` of erasures vanishes only when the word is zero. -/
theorem grs_modifiedSyndrome_eq_zero_iff [DecidableEq F] (hi : Set.InjOn loc {i | e i ≠ 0})
    (hv : ∀ i, e i ≠ 0 → v i ≠ 0) (hc : c ∈ parityCheckCode (grsParityCheck loc v r))
    (K : Finset (Fin n)) (size : hammingNorm e ≤ r) :
    (bchLocatorOn loc K * bchSyndromePrefix loc 0 r ((c + e) * v)) %ₘ (X ^ r) = 0 ↔ e = 0 := by
  have checks : ∀ j < r, ∑ i, (c * v) i * loc i ^ (0 + j) = 0 := by
    simpa only [zero_add] using mem_parityCheckCode_grsParityCheck.mp hc
  rw [modByMonic_eq_zero_iff_dvd (monic_X_pow r)]
  constructor
  · intro h
    have cover : ∀ i, e i ≠ 0 → i ∈ univ.filter fun i => e i ≠ 0 :=
      fun i h => mem_filter.mpr ⟨mem_univ i, h⟩
    have key := bch_key_equation_dvd_on loc 0 r (e := e * v) checks _
      fun i h => cover i (left_ne_zero_of_mul h)
    rw [← add_mul] at key
    have hS := (isCoprime_X_pow_bchLocatorOn loc K r).dvd_of_dvd_mul_left h
    refine (grs_evaluatorOn_eq_zero_iff hi hv cover).mp
      (eq_zero_of_dvd_of_degree_lt ((dvd_sub_right (hS.mul_left _)).mp key) ?_)
    rw [degree_X_pow, Cslib.ForMathlib.Polynomial.degree_lt_iff_eq_zero_or_natDegree_lt]
    exact (bchEvaluatorOn_eq_zero_or_natDegree_lt loc 0 (e * v) _).imp_right (·.trans_le size)
  · rintro rfl
    rw [bchSyndromePrefix, sum_eq_zero fun j hj => by
      rw [add_zero, checks j (mem_range.mp hj), map_zero], mul_zero]
    exact dvd_zero _

end Cslib.Code
