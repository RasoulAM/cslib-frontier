/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.MultivariateGaussian
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Realification
import CslibFrontier.Probability.Divergence.Product
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Divergence of circular complex Gaussian vectors

Stack the real and imaginary components. A complex covariance matrix then becomes half
its real block representation. Each log determinant contributes twice its complex value
plus a common scale term, which cancels in the divergence.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.3, pp. 23–24.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Matrix Real InformationTheory Cslib.ForMathlib.Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def stackComplex :
    (ι → ℂ) ≃ᵐ EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i => (x i).re) (fun i => (x i).im))
  invFun y i := ⟨y (Sum.inl i), y (Sum.inr i)⟩
  left_inv _ := rfl
  right_inv y := by ext i; cases i <;> rfl
  measurable_toFun := by
    refine (MeasurableEquiv.toLp 2 (ι ⊕ ι → ℝ)).measurable.comp (f := fun x : ι → ℂ =>
      Sum.elim (fun i => (x i).re) (fun i => (x i).im)) ?_
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := ι ⊕ ι) (Sum.inl i)).measurable).prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := ι ⊕ ι) (Sum.inr i)).measurable)

/-- Circular complex Gaussian with mean `m` and complex covariance `S`. In real coordinates
the covariance has blocks `[Re S, -Im S; Im S, Re S] / 2`. -/
noncomputable def multivariateGaussianComplex (m : ι → ℂ) (S : Matrix ι ι ℂ) :
    Measure (ι → ℂ) :=
  (multivariateGaussian (stackComplex m) ((2 : ℝ)⁻¹ • realifyMatrix S)).map stackComplex.symm

/-- Real-coordinate representation of the complex Gaussian, including singular covariances. -/
theorem multivariateGaussianComplex_eq_map (m : ι → ℂ) (S : Matrix ι ι ℂ) :
    multivariateGaussianComplex m S =
      (multivariateGaussian (WithLp.toLp 2 (Sum.elim (fun i => (m i).re) (fun i => (m i).im)))
        ((2 : ℝ)⁻¹ • realifyMatrix S)).map
          (fun y i => (⟨y (Sum.inl i), y (Sum.inr i)⟩ : ℂ)) := by rfl

instance (m : ι → ℂ) (S : Matrix ι ι ℂ) :
    IsProbabilityMeasure (multivariateGaussianComplex m S) :=
  (Measure.isProbabilityMeasure_map_iff stackComplex.symm.measurable.aemeasurable).mpr inferInstance

private lemma real_det_unit {A : Matrix ι ι ℂ} (h : IsUnit A.det) :
    IsUnit (realifyMatrix A).det := by
  rw [isUnit_iff_ne_zero, det_realifyMatrix, Ne, Complex.normSq_eq_zero]
  exact h.ne_zero

private lemma log_real_det {A : Matrix ι ι ℂ} (h : IsUnit A.det) :
    log ((2 : ℝ)⁻¹ • realifyMatrix A).det =
      Fintype.card (ι ⊕ ι) * log (2 : ℝ)⁻¹ + 2 * log ‖A.det‖ := by
  rw [det_smul, log_mul (by positivity) (real_det_unit h).ne_zero, log_pow,
    det_realifyMatrix, Complex.normSq_eq_norm_sq, log_pow, Nat.cast_two]

private lemma scaled_inv {A : Matrix ι ι ℂ} (h : IsUnit A.det) :
    ((2 : ℝ)⁻¹ • realifyMatrix A)⁻¹ = (2 : ℝ) • realifyMatrix A⁻¹ := by
  let := invertibleOfNonzero (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  rw [Matrix.inv_smul _ _ (real_det_unit h), invOf_eq_inv, inv_inv, realifyMatrix_inv h]

/-- Divergence between circular complex Gaussian vectors in nats, the vector formula in
[PolyanskiyWu2025, Example 2.3]. The reference covariance is positive definite.
A singular data covariance gives infinite divergence. The logarithms of determinants
use their moduli, equal to the determinants for positive definite covariance matrices. -/
theorem klDiv_multivariateGaussianComplex (m b : ι → ℂ) {S T : Matrix ι ι ℂ}
    (hS : S.PosSemidef) (hT : T.PosDef) :
    (klDiv (multivariateGaussianComplex m S) (multivariateGaussianComplex b T) : EReal) =
      if S.det = 0 then (⊤ : EReal) else
        ((star (m - b) ⬝ᵥ T⁻¹ *ᵥ (m - b)).re + log ‖T.det‖ - log ‖S.det‖ +
          (T⁻¹ * S - 1).trace.re : ℝ) := by
  have ht := (Matrix.isUnit_iff_isUnit_det _).mp hT.isUnit
  have hr : ((2 : ℝ)⁻¹ • realifyMatrix T).PosDef := by
    apply ((posSemidef_realifyMatrix hT.posSemidef).smul (by norm_num)).posDef_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det, det_smul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (by positivity)) (real_det_unit ht)
  rw [multivariateGaussianComplex, multivariateGaussianComplex,
    klDiv_map_measurableEmbedding stackComplex.symm.measurableEmbedding,
    klDiv_multivariateGaussian _ _ ((posSemidef_realifyMatrix hS).smul (by norm_num)) hr]
  have hz : ((2 : ℝ)⁻¹ • realifyMatrix S).det = 0 ↔ S.det = 0 := by
    rw [det_smul, mul_eq_zero, or_iff_right (by positivity), det_realifyMatrix,
      Complex.normSq_eq_zero]
  simp only [hz]
  split
  · rfl
  next hs =>
    have he : (stackComplex m - stackComplex b).ofLp =
        Sum.elim (fun i => ((m - b) i).re) (fun i => ((m - b) i).im) := by
      funext i
      cases i <;> rfl
    rw [log_real_det ht, log_real_det (isUnit_iff_ne_zero.mpr hs), scaled_inv ht,
      he, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, realifyMatrix_quadratic,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      ← realifyMatrix_mul, Matrix.trace_sub, trace_realifyMatrix, Matrix.trace_one,
      Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re,
      Fintype.card_sum, Nat.cast_add]
    congr 1
    ring

end Cslib.Probability
