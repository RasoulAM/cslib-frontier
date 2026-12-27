/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.InfiniteMemory

/-!
# Prediction of an autoregressive sequence of order one

A stationary sequence `x` with the autocorrelation `a ^ |k|` satisfies `x n = a • x (n - 1) + e n`
for the white noise `e n = x n - a • x (n - 1)` with mean square `1 - a ^ 2`. Its optimal predictor
is `a • x (n - 1)` for every memory `m ≥ 1`, and also from the infinite past. That the filter of
the recursion is optimal is `HasAutocorrelation.norm_filter_levinson_le`.

Such a sequence can only exist for `|a| ≤ 1`, as `1 - a ^ 2` is a squared norm.

## Main results

* `Cslib.LinearPrediction.levinson_pow_natAbs`: the predictors and their errors.
* `Cslib.LinearPrediction.HasAutocorrelation.hasAutocorrelation_sub_smul`: the sequence is
  autoregressive.
* `Cslib.LinearPrediction.HasAutocorrelation.innovation_eq_sub_smul`: the noise is the innovation.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992],
  Problem 4.10, p. 127, with `a = 0.9`.
-/

public section

open Polynomial
open scoped InnerProductSpace

namespace Cslib.LinearPrediction

/-- The filter `1 - a z⁻¹` solves the normal equations of all lags for the autocorrelation
`a ^ |k|`. -/
private theorem filter_pow_natAbs {K : Type*} [Field K] (a : K) (k : ℕ) :
    filter (fun k : ℤ => a ^ k.natAbs) (k + 1) (1 - C a * X) = 0 := by
  rw [filter_one_sub_C_mul_X, add_sub_cancel_right, Int.natAbs_natCast,
    show ((k : ℤ) + 1).natAbs = k + 1 by omega, pow_succ', smul_eq_mul, sub_self]

/-- **The optimal predictors for the autocorrelation `a ^ |k|`** are the same for every memory
`m + 1`. -/
theorem levinson_pow_natAbs {K : Type*} [Field K] (a : K) (m : ℕ) :
    levinson (fun k => a ^ k.natAbs) (m + 1) = ⟨1 - C a * X, 1 - a ^ 2⟩ := by
  induction m with
  | zero => rw [levinson_one]; simp
  | succ m ih =>
    have h : reflection (fun k : ℤ => a ^ k.natAbs) (m + 1) = 0 := by
      rw [reflection, Predictor.nextReflection, ih, filter_pow_natAbs, neg_zero, zero_div]
    have h₁ := poly_levinson_succ (fun k : ℤ => a ^ k.natAbs) (m + 1)
    have h₂ := error_levinson_succ (fun k : ℤ => a ^ k.natAbs) (m + 1)
    rw [h, ih] at h₁ h₂
    exact Predictor.ext (h₁.trans (by simp)) (h₂.trans (by simp))

namespace HasAutocorrelation

variable {E : Type*} {x : ℤ → E} {a : ℝ}

/-- **A sequence with the autocorrelation `a ^ |k|` is autoregressive of order one**: the
differences `x n - a • x (n - 1)` are white noise with mean square `1 - a ^ 2`. -/
theorem hasAutocorrelation_sub_smul [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : HasAutocorrelation x fun k => a ^ k.natAbs) :
    HasAutocorrelation (fun n => x n - a • x (n - 1)) (Pi.single 0 (1 - a ^ 2)) := by
  have := h.filter_of_filter_eq_zero (filter_pow_natAbs a)
  simpa [filter_one_sub_C_mul_X, coeff_one, coeff_X, ← sq] using this

/-- The best prediction of a sequence with the autocorrelation `a ^ |k|` from its infinite past is
`a • x (n - 1)`. -/
theorem innovation_eq_sub_smul [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : HasAutocorrelation x fun k => a ^ k.natAbs) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    LinearPrediction.innovation ℝ x n = x n - a • x (n - 1) := by
  refine (eq_innovation ?_ ?_).symm
  · rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (mem_past ℝ (sub_one_lt n))
  · intro m hm
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k + 1 := ⟨(n - m - 1).toNat, by omega⟩
    have := h.inner_filter (m + k + 1) (k + 1) (1 - C a * X)
    rwa [filter_pow_natAbs, filter_one_sub_C_mul_X,
      show (m + k + 1 - (k + 1) : ℤ) = m by ring, real_inner_comm] at this

/-- The bound `|a| ≤ 1` follows from the autocorrelation. -/
private example [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : HasAutocorrelation x fun k => a ^ k.natAbs) : |a| ≤ 1 := by
  have := h.error_levinson_nonneg 1
  rw [levinson_pow_natAbs] at this
  exact (sq_le_one_iff_abs_le_one a).1 (sub_nonneg.1 this)

/-- A constant sequence, for `a = 1`. -/
private example : HasAutocorrelation (fun _ => (1 : ℝ)) fun k => 1 ^ k.natAbs := fun i j => by
  simp

/-- White noise, for `a = 0`. -/
private example [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : HasAutocorrelation x (Pi.single 0 1)) : HasAutocorrelation x fun k => 0 ^ k.natAbs :=
  fun i j => by rw [h i j]; simp [Pi.single_apply, zero_pow_eq]

end HasAutocorrelation

end Cslib.LinearPrediction
