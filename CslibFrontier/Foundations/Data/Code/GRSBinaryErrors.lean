/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomon
import CslibFrontier.Foundations.Algebra.Polynomial.CharTwo

/-!
# Binary errors under narrow-sense checks

The narrow-sense code has the locators as column multipliers. For an error word with entries zero
and one the evaluator is minus the derivative of the locator. In characteristic two
two syndrome entries give the locator of two errors.

## Main results

* `Cslib.Code.grsErrorPair_binary`, `Cslib.Code.isSquare_grsErrorPair_binary`: the evaluator of a
  binary error.
* `Cslib.Code.grsErrorPair_binary_two`: the locator and evaluator of two binary errors.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Problems 6.3 and 6.4, p. 205.
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {n : ℕ} {loc e : Fin n → F}

/-- With unit errors the evaluator for first exponent one is minus the derivative of the locator. -/
private theorem bchEvaluatorOn_one (loc : Fin n → F) (J : Finset (Fin n)) (h : ∀ i ∈ J, e i = 1) :
    bchEvaluatorOn loc 1 e J = -(bchLocatorOn loc J).derivative := by
  rw [bchLocatorOn, derivative_prod_finset, bchEvaluatorOn, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [h i hi, one_mul, pow_one, bchLocatorOn, derivative_sub, derivative_one, zero_sub,
    derivative_C_mul, derivative_X, mul_one, mul_neg, neg_neg, mul_comm]

/-- [Roth2006], Problem 6.4, p. 205, over any field. The narrow-sense code has multipliers `loc`.
For an error with entries `0` and `1` the evaluator is minus the derivative of the locator. -/
theorem grsErrorPair_binary [DecidableEq F] (he : ∀ i, e i = 0 ∨ e i = 1) :
    (grsErrorPair loc loc e).ω = -derivative (grsErrorPair loc loc e).σ := by
  have hb (J : Finset (Fin n)) : bchEvaluatorOn loc 0 (e * loc) J = bchEvaluatorOn loc 1 e J := by
    simp [bchEvaluatorOn]
  have hσ : (grsErrorPair loc loc e).σ =
      bchLocatorOn loc (univ.filter fun i => (e * loc) i ≠ 0) := by
    change bchLocatorOn loc (univ.filter fun i => e i ≠ 0) = _
    unfold bchLocatorOn
    refine (prod_subset (fun i hi => ?_) fun i hi hn => ?_).symm
    · exact mem_filter.mpr ⟨mem_univ i, left_ne_zero_of_mul (mem_filter.mp hi).2⟩
    · have h0 : loc i = 0 := by simpa [(mem_filter.mp hi).2] using hn
      simp [h0]
  change bchEvaluatorOn loc 0 (e * loc) (univ.filter fun i => (e * loc) i ≠ 0) = _
  rw [hσ, hb]
  exact bchEvaluatorOn_one loc _ fun i hi =>
    (he i).resolve_left (left_ne_zero_of_mul (mem_filter.mp hi).2)

/-- [Roth2006], Problem 6.4, p. 205. Over a perfect field of characteristic two, such as a finite
field, the evaluator of a binary error is a square. -/
theorem isSquare_grsErrorPair_binary [DecidableEq F] [CharP F 2] [PerfectRing F 2]
    (he : ∀ i, e i = 0 ∨ e i = 1) :
    IsSquare (grsErrorPair loc loc e).ω := by
  rw [grsErrorPair_binary he, CharTwo.neg_eq]
  exact Cslib.ForMathlib.Polynomial.isSquare_derivative _

/-- [Roth2006], Problem 6.3(3)–(4), p. 205. Two binary errors have a constant evaluator, and
the first and third syndrome entries give both coefficients of the locator. -/
theorem grsErrorPair_binary_two [DecidableEq F] [CharP F 2]
    (hi : Set.InjOn loc {i | e i ≠ 0}) (he : ∀ i, e i = 0 ∨ e i = 1) (hw : hammingNorm e = 2) :
    let S := fun j => ∑ i, (e * loc) i * loc i ^ j
    S 0 ≠ 0 ∧ grsErrorPair loc loc e =
      ⟨1 + C (S 0) * X + C (S 2 / S 0 + S 0 ^ 2) * X ^ 2, C (S 0)⟩ := by
  intro S
  obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp hw
  have hm (l : Fin n) : l ∈ ({i, j} : Finset (Fin n)) ↔ e l ≠ 0 := by simp [← hs]
  have h1 : ∀ l ∈ ({i, j} : Finset (Fin n)), e l = 1 := fun l hl =>
    (he l).resolve_left ((hm l).mp hl)
  have hS (l : ℕ) : S l = loc i ^ (l + 1) + loc j ^ (l + 1) := by
    simp only [S]
    rw [← sum_subset (subset_univ ({i, j} : Finset (Fin n))) fun k _ hk => ?_,
      sum_pair hij, Pi.mul_apply, Pi.mul_apply, h1 i (by simp), h1 j (by simp)]
    · ring
    · simp [not_not.mp (mt (hm k).mpr hk)]
  have h0 : loc i + loc j ≠ 0 := fun h => hij
    (hi ((hm i).mp (by simp)) ((hm j).mp (by simp)) (CharTwo.add_eq_zero.mp h))
  have hσ : (grsErrorPair loc loc e).σ = 1 + C (loc i + loc j) * X + C (loc i * loc j) * X ^ 2 := by
    change ∏ l ∈ univ.filter (fun l => e l ≠ 0), (1 - C (loc l) * X) = _
    rw [hs, prod_pair hij]
    simp only [CharTwo.sub_eq_add, map_add, map_mul]
    ring
  have hc : S 2 / S 0 + S 0 ^ 2 = loc i * loc j := by
    rw [hS, hS]
    simp only [zero_add, pow_one]
    field_simp
    linear_combination (loc i ^ 3 + loc j ^ 3 + loc i ^ 2 * loc j + loc i * loc j ^ 2) *
      (CharTwo.two_eq_zero : (2 : F) = 0)
  have hS0 : S 0 = loc i + loc j := by simp [hS]
  refine ⟨hS0 ▸ h0, RecurrencePair.ext ?_ ?_⟩
  · rw [hc, hS0, hσ]
  · rw [(show (grsErrorPair loc loc e).ω = _ by
      rw [grsErrorPair_binary he, CharTwo.neg_eq]), hσ, hS0]
    simp [CharTwo.add_self_eq_zero]

end Cslib.Code
