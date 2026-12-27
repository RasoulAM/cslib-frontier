/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.CovarianceMethod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.MinimumDelay

/-!
# The modified covariance method of linear prediction

The covariance method can give a prediction error filter without minimum delay. The modified (or
stabilized) covariance method only keeps the errors of its predictors with the memories `0, 1, …`,
and the signs of the last coefficients of their prediction error filters. For a stationary process
the ratio of successive errors is `1 - κ ^ 2` for the reflection coefficient `κ`. The method takes
this as the definition of `κ`, and builds a filter from these reflection coefficients. The filter
has minimum delay as long as the error of the covariance method is not zero.

## Main definitions

* `Cslib.LinearPrediction.modifiedReflection`: the reflection coefficients of the method.

## Main results

* `Cslib.LinearPrediction.sumSqError_succ_eq`: the errors of the covariance method satisfy the
  recursion of the Levinson-Durbin algorithm with these reflection coefficients.
* `Cslib.LinearPrediction.aeval_stepUp_modifiedReflection_ne_zero`: the filter has minimum delay.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.6,
  p. 112
* [P. Kabal, *libtsp: Library of routines for signal processing*, routine
  `SPcovMXpc`][KabalLibtsp2003]
-/

public section

open Polynomial

namespace Cslib.LinearPrediction

variable {s : ℤ → ℝ} {N : Finset ℤ} {a : ∀ m, Fin m → ℝ}

/-- The reflection coefficient of the modified covariance method for the step from memory `m` to
`m + 1`, where `a m` are the coefficients of the covariance method with memory `m`. As in
`Cslib.LinearPrediction.levinson`, it is zero after an error zero. It is also zero if the error
increases, which cannot happen for optimal coefficients: the square root of a negative number is
zero by convention. -/
@[expose] noncomputable def modifiedReflection (s : ℤ → ℝ) (N : Finset ℤ) (a : ∀ m, Fin m → ℝ)
    (m : ℕ) : ℝ :=
  if sumSqError s N (a m) = 0 then 0 else
    SignType.sign (a (m + 1) (Fin.last m)) *
      √(1 - sumSqError s N (a (m + 1)) / sumSqError s N (a m))

/-- **The errors of the covariance method satisfy the recursion of the Levinson-Durbin algorithm**
with the reflection coefficients of the modified method. -/
theorem sumSqError_succ_eq {m : ℕ} (ha : ∀ b : Fin m → ℝ, sumSqError s N (a m) ≤ sumSqError s N b)
    (ha' : ∀ b : Fin (m + 1) → ℝ, sumSqError s N (a (m + 1)) ≤ sumSqError s N b) :
    sumSqError s N (a (m + 1)) =
      sumSqError s N (a m) * (1 - modifiedReflection s N a m ^ 2) := by
  have hle := sumSqError_succ_le s N ha' (a m)
  rcases (sumSqError_nonneg s N (a m)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact le_antisymm (hle.trans_eq h0.symm) (sumSqError_nonneg s N _)
  have hr : 0 ≤ 1 - sumSqError s N (a (m + 1)) / sumSqError s N (a m) :=
    sub_nonneg.2 ((div_le_one h0).2 hle)
  rw [modifiedReflection, ite_eq_right h0.ne', mul_pow, Real.sq_sqrt hr]
  rcases eq_or_ne (a (m + 1) (Fin.last m)) 0 with hl | hl
  · -- without the last coefficient the longer memory does not help
    have h : sumSqError s N (a (m + 1)) = sumSqError s N (Fin.init (a (m + 1))) := by
      have h := sumSqError_snoc_zero s N (Fin.init (a (m + 1)) : Fin m → ℝ)
      rwa [← hl, Fin.snoc_init_self] at h
    rw [hl, le_antisymm hle ((ha _).trans_eq h.symm)]
    simp
  · have hs : ((SignType.sign (a (m + 1) (Fin.last m)) : SignType) : ℝ) ^ 2 = 1 := by
      rcases hl.lt_or_gt with h | h <;> simp [h]
    rw [hs]
    field_simp
    ring

/-- The reflection coefficient has magnitude less than one if the error after the step, with memory
`m + 1`, is not zero. The coefficients `a` need not be optimal. -/
theorem abs_modifiedReflection_lt_one {m : ℕ} (h0 : sumSqError s N (a (m + 1)) ≠ 0) :
    |modifiedReflection s N a m| < 1 := by
  by_cases h : sumSqError s N (a m) = 0
  · simp [modifiedReflection, h]
  have hs : |((SignType.sign (a (m + 1) (Fin.last m)) : SignType) : ℝ)| ≤ 1 := by
    cases SignType.sign (a (m + 1) (Fin.last m)) <;> simp
  have hr : √(1 - sumSqError s N (a (m + 1)) / sumSqError s N (a m)) < 1 :=
    (Real.sqrt_lt' one_pos).2 <| by
      rw [one_pow]
      exact sub_lt_self _ (div_pos ((sumSqError_nonneg s N _).lt_of_ne' h0)
        ((sumSqError_nonneg s N _).lt_of_ne' h))
  rw [modifiedReflection, ite_eq_right h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs).trans_lt hr

/-- **The modified covariance method gives a minimum delay filter**, for each memory for which the
covariance method does not predict the signal without error. -/
theorem aeval_stepUp_modifiedReflection_ne_zero {m : ℕ}
    (ha : ∀ k ≤ m, ∀ b : Fin k → ℝ, sumSqError s N (a k) ≤ sumSqError s N b)
    (h0 : sumSqError s N (a m) ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (stepUp (modifiedReflection s N a) m) ≠ 0 := by
  have h {k : ℕ} (hk : k ≤ m) : 0 < sumSqError s N (a k) :=
    Nat.decreasingInduction (motive := fun k _ => 0 < sumSqError s N (a k))
      (fun k hk h => h.trans_le (sumSqError_succ_le s N (ha (k + 1) hk) (a k)))
      ((sumSqError_nonneg s N _).lt_of_ne' h0) hk
  exact aeval_stepUp_ne_zero (fun i hi => abs_modifiedReflection_lt_one (h hi).ne') hw

/-- For the samples `1, 2, 3` and memory one the covariance method has a positive error, and its
filter `1 - 8 / 5 w` does not have minimum delay. -/
private example : ∃ a : ∀ m, Fin m → ℝ,
    (∀ m (b : Fin m → ℝ), sumSqError (fun n => (n + 1 : ℝ)) (Finset.Icc 1 2) (a m) ≤
      sumSqError (fun n => (n + 1 : ℝ)) (Finset.Icc 1 2) b) ∧
    sumSqError (fun n => (n + 1 : ℝ)) (Finset.Icc 1 2) (a 1) ≠ 0 ∧
    ∃ w : ℂ, ‖w‖ < 1 ∧ aeval w (errorFilter (a 1)) = 0 := by
  choose a ha using exists_forall_sumSqError_le (fun n => (n + 1 : ℝ)) (Finset.Icc 1 2)
  have hs (c : Fin 1 → ℝ) : sumSqError (fun n : ℤ => (n + 1 : ℝ)) (Finset.Icc 1 2) c =
      5 * (c 0 + 8 / 5) ^ 2 + 1 / 5 := by
    rw [sumSqError, show Finset.Icc (1 : ℤ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [filter_errorFilter]
    ring
  have h := ha 1 fun _ => -8 / 5
  rw [hs, hs] at h
  have h₂ : a 1 0 = -8 / 5 := by nlinarith [sq_nonneg (a 1 0 + 8 / 5)]
  refine ⟨a, ha, by rw [hs]; positivity, 5 / 8, by norm_num, ?_⟩
  norm_num [errorFilter, aeval_monomial, h₂]

end Cslib.LinearPrediction
