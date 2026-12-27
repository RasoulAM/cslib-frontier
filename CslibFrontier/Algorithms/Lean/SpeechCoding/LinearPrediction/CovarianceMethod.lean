/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.Analysis.InnerProductSpace.LeastSquares
import Mathlib.Algebra.Order.Star.Real

/-!
# The covariance method of linear prediction

The covariance method computes a predictor from the values of a signal, without a window. It
minimizes the sum of the squared prediction errors over a finite set `N` of times. If `N` only has
times for which all the past samples needed are observed, no value of the signal has to be made up.
The pitch predictor uses one past sample, `P` steps back.

## Main definitions

* `Cslib.LinearPrediction.sampleCovariance`, `Cslib.LinearPrediction.sampleCovarianceMatrix`.
* `Cslib.LinearPrediction.errorFilter`: the filter with given predictor coefficients.
* `Cslib.LinearPrediction.sumSqError`: the sum of the squared prediction errors.

## Main results

* `Cslib.LinearPrediction.forall_sumSqError_le_iff`: coefficients are optimal exactly if they solve
  the normal equations. `Cslib.LinearPrediction.exists_forall_sumSqError_le`: they always exist.
* `Cslib.LinearPrediction.eq_of_sumSqError_le`: they are unique if the matrix is nonsingular.
* `Cslib.LinearPrediction.exists_forall_sumSqError_le_imp_zero`: the optimal filter need not have
  minimum delay.
* `Cslib.LinearPrediction.sum_sub_mul_sq`, `Cslib.LinearPrediction.sum_sub_div_mul_sq_le`: the error
  of a pitch predictor and the optimal factor.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.6
  and Problem 4.11
-/

public section

open Polynomial
open scoped InnerProductSpace Matrix

namespace Cslib.LinearPrediction

/-- The sum over the times in `N` of the products of the signal `i` and `j` steps back. The mean is
not subtracted and the sum is not normalized. -/
@[expose] def sampleCovariance {K : Type*} [Mul K] [AddCommMonoid K] (s : ℤ → K) (N : Finset ℤ)
    (i j : ℤ) : K :=
  ∑ n ∈ N, s (n - i) * s (n - j)

/-- The matrix of the normal equations for the memory `m`. The index `i` stands for `i + 1` steps
back. -/
@[expose] def sampleCovarianceMatrix {K : Type*} [Mul K] [AddCommMonoid K] (s : ℤ → K)
    (N : Finset ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => sampleCovariance s N (i + 1) (j + 1)

/-- The prediction error filter with the coefficients `1, a 0, …, a (m - 1)`. -/
@[expose] noncomputable def errorFilter {K : Type*} [Semiring K] {m : ℕ} (a : Fin m → K) : K[X] :=
  1 + ∑ l : Fin m, monomial (l + 1) (a l)

theorem filter_errorFilter {K E : Type*} [Semiring K] [AddCommMonoid E] [Module K E] (x : ℤ → E)
    (n : ℤ) {m : ℕ} (a : Fin m → K) :
    filter x n (errorFilter a) = x n + ∑ l, a l • x (n - (l + 1)) := by
  rw [errorFilter, map_add, map_sum, ← monomial_zero_one, filter_monomial, one_smul, Nat.cast_zero,
    sub_zero]
  simp only [filter_monomial, Nat.cast_add, Nat.cast_one]

/-- The sum over the times in `N` of the squared prediction errors for the coefficients `a`. -/
@[expose] noncomputable def sumSqError {K : Type*} [Semiring K] (s : ℤ → K) (N : Finset ℤ) {m : ℕ}
    (a : Fin m → K) : K :=
  ∑ n ∈ N, filter s n (errorFilter a) ^ 2

variable (s : ℤ → ℝ) (N : Finset ℤ) {m : ℕ}

/-- The samples at the times in `N`, `i` steps back. -/
private noncomputable def past (i : ℤ) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 fun n => s (n - i)

private theorem inner_past (i j : ℤ) : ⟪past s N i, past s N j⟫_ℝ = sampleCovariance s N i j := by
  rw [past, past, EuclideanSpace.inner_toLp_toLp, sampleCovariance, ← Finset.sum_coe_sort]
  simp [dotProduct, mul_comm]

private theorem gram_past (m : ℕ) :
    Matrix.gram ℝ (fun i : Fin m => past s N (i + 1)) = sampleCovarianceMatrix s N m := by
  ext i j
  rw [Matrix.gram_apply, inner_past, sampleCovarianceMatrix, Matrix.of_apply]

private theorem norm_sq_past (a : Fin m → ℝ) :
    ‖past s N 0 - ∑ l, (-a l) • past s N (l + 1)‖ ^ 2 = sumSqError s N a := by
  rw [EuclideanSpace.norm_sq_eq, sumSqError, ← Finset.sum_coe_sort N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [filter_errorFilter]
  simp [past, sq_abs]

private theorem mulVec_neg_iff (a : Fin m → ℝ) :
    Matrix.gram ℝ (fun i : Fin m => past s N (i + 1)) *ᵥ (-a) =
        (fun i : Fin m => ⟪past s N (i + 1), past s N 0⟫_ℝ) ↔
      sampleCovarianceMatrix s N m *ᵥ a = fun i : Fin m => -sampleCovariance s N (i + 1) 0 := by
  rw [gram_past, Matrix.mulVec_neg, neg_eq_iff_eq_neg]
  simp only [inner_past]
  rfl

/-- **The covariance method**: coefficients minimize the sum of the squared prediction errors
exactly if they solve the normal equations. -/
theorem forall_sumSqError_le_iff (a : Fin m → ℝ) :
    (∀ b : Fin m → ℝ, sumSqError s N a ≤ sumSqError s N b) ↔
      sampleCovarianceMatrix s N m *ᵥ a = fun i : Fin m => -sampleCovariance s N (i + 1) 0 := by
  rw [← mulVec_neg_iff, ← ForMathlib.Matrix.forall_norm_sub_sum_le_iff]
  refine (Equiv.neg (Fin m → ℝ)).forall_congr fun b => ?_
  rw [← norm_sq_past, ← norm_sq_past, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rfl

/-- Optimal coefficients always exist, also if the matrix is singular. -/
theorem exists_forall_sumSqError_le (m : ℕ) :
    ∃ a : Fin m → ℝ, ∀ b : Fin m → ℝ, sumSqError s N a ≤ sumSqError s N b := by
  obtain ⟨a, ha⟩ := ForMathlib.Matrix.exists_gram_mulVec_eq (𝕜 := ℝ)
    (fun i : Fin m => past s N (i + 1)) (past s N 0)
  exact ⟨-a, (forall_sumSqError_le_iff s N _).2 ((mulVec_neg_iff s N _).1 (by rwa [neg_neg]))⟩

/-- The error is a sum of squares. -/
theorem sumSqError_nonneg (a : Fin m → ℝ) : 0 ≤ sumSqError s N a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A last coefficient zero does not change the error. -/
theorem sumSqError_snoc_zero (b : Fin m → ℝ) :
    sumSqError s N (Fin.snoc b 0 : Fin (m + 1) → ℝ) = sumSqError s N b := by
  simp [sumSqError, errorFilter, Fin.sum_univ_castSucc]

/-- The error of optimal coefficients does not increase with the memory. -/
theorem sumSqError_succ_le {a : Fin (m + 1) → ℝ}
    (ha : ∀ c : Fin (m + 1) → ℝ, sumSqError s N a ≤ sumSqError s N c) (b : Fin m → ℝ) :
    sumSqError s N a ≤ sumSqError s N b :=
  (ha _).trans_eq (sumSqError_snoc_zero s N b)

/-- **Optimal coefficients are unique** if the matrix is nonsingular. -/
theorem eq_of_sumSqError_le {a b : Fin m → ℝ} (hN : (sampleCovarianceMatrix s N m).det ≠ 0)
    (ha : ∀ c : Fin m → ℝ, sumSqError s N a ≤ sumSqError s N c)
    (hb : sumSqError s N b ≤ sumSqError s N a) : b = a := by
  have hb' := (forall_sumSqError_le_iff s N b).1 fun c => hb.trans (ha c)
  rw [← (forall_sumSqError_le_iff s N a).1 ha] at hb'
  exact Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hN)) hb'

/-- The matrix of the covariance method is positive semidefinite. -/
theorem posSemidef_sampleCovarianceMatrix (m : ℕ) : (sampleCovarianceMatrix s N m).PosSemidef := by
  rw [← gram_past]
  exact Matrix.posSemidef_gram ℝ _

/-- The matrix is positive definite exactly if no combination of the past samples vanishes at all
times in `N`. -/
theorem posDef_sampleCovarianceMatrix_iff (m : ℕ) : (sampleCovarianceMatrix s N m).PosDef ↔
    ∀ a : Fin m → ℝ, (∀ n ∈ N, ∑ l, a l * s (n - (l + 1)) = 0) → a = 0 := by
  rw [← gram_past, Matrix.posDef_gram_iff_linearIndependent, Fintype.linearIndependent_iff]
  refine forall_congr' fun a => ?_
  have h : ∑ l, a l • past s N (l + 1) = 0 ↔ ∀ n ∈ N, ∑ l, a l * s (n - (l + 1)) = 0 := by
    rw [PiLp.ext_iff, Subtype.forall]
    simp [past]
  rw [h, funext_iff]
  rfl

/-- **The covariance method does not always give a minimum delay filter.** For the samples `1, 2`
and memory one every optimal filter is `1 - 2 w`, with a zero inside the unit disc of the delay. -/
theorem exists_forall_sumSqError_le_imp_zero : ∃ s : ℤ → ℝ, ∀ a : Fin 1 → ℝ,
    (∀ b : Fin 1 → ℝ, sumSqError s (Finset.Icc 1 1) a ≤ sumSqError s (Finset.Icc 1 1) b) →
      ∃ w : ℂ, ‖w‖ < 1 ∧ aeval w (errorFilter a) = 0 := by
  refine ⟨fun n => n + 1, fun a ha => ⟨1 / 2, by norm_num, ?_⟩⟩
  have hs (c : Fin 1 → ℝ) :
      sumSqError (fun n : ℤ => (n + 1 : ℝ)) (Finset.Icc 1 1) c = (2 + c 0) ^ 2 := by
    norm_num [sumSqError, filter_errorFilter]
  have h := ha fun _ => -2
  rw [hs, hs] at h
  have h₂ : a 0 = -2 := by nlinarith [sq_nonneg (2 + a 0)]
  norm_num [errorFilter, aeval_monomial, h₂]

/-! ### The pitch predictor -/

section Pitch

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The pitch predictor**: the error of the prediction `β * s (n - P)`, as a square around the
optimal factor. If the signal is zero at all times `n - P`, every factor is optimal. -/
theorem sum_sub_mul_sq (s : ℤ → K) (N : Finset ℤ) (P : ℤ) (β : K) :
    ∑ n ∈ N, (s n - β * s (n - P)) ^ 2 = sampleCovariance s N 0 0 -
      sampleCovariance s N 0 P ^ 2 / sampleCovariance s N P P +
        (β - sampleCovariance s N 0 P / sampleCovariance s N P P) ^ 2 *
          sampleCovariance s N P P := by
  have h : ∑ n ∈ N, (s n - β * s (n - P)) ^ 2 = sampleCovariance s N 0 0 -
      2 * β * sampleCovariance s N 0 P + β ^ 2 * sampleCovariance s N P P := by
    simp only [sampleCovariance, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h]
  by_cases h0 : sampleCovariance s N P P = 0
  · have hz : ∀ n ∈ N, s (n - P) = 0 := fun n hn => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h0 n hn)
    have h1 : sampleCovariance s N 0 P = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hz n hn, mul_zero]
    simp [h0, h1]
  · field_simp
    ring

/-- The factor `φ(0, P) / φ(P, P)` is optimal, for the sample covariance `φ`. -/
theorem sum_sub_div_mul_sq_le (s : ℤ → K) (N : Finset ℤ) (P : ℤ) (β : K) :
    ∑ n ∈ N, (s n - sampleCovariance s N 0 P / sampleCovariance s N P P * s (n - P)) ^ 2 ≤
      ∑ n ∈ N, (s n - β * s (n - P)) ^ 2 := by
  rw [sum_sub_mul_sq, sum_sub_mul_sq, sub_self, zero_pow two_ne_zero, zero_mul, add_zero]
  exact le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

end Pitch

end Cslib.LinearPrediction
