/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Product

/-!
# Divergence of circular complex Gaussians

Each real component has half the complex variance. Adding the two real divergences
therefore gives coefficient one on the squared mean displacement divided by the
reference variance. This corrects the factor of one half in the scalar formula (2.9)
and agrees with the one-dimensional case of the vector formula on p. 24.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Example 2.3, pp. 23–24.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped NNReal ENNReal

/-- Complex Gaussian with mean `m` and variance `v`, with independent Gaussian real and
imaginary parts of variance `v / 2`. -/
@[expose] noncomputable def gaussianComplex (m : ℂ) (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal m.re (v / 2)).prod (gaussianReal m.im (v / 2))).map
    Complex.measurableEquivRealProd.symm

instance (m : ℂ) (v : ℝ≥0) : IsProbabilityMeasure (gaussianComplex m v) :=
  (Measure.isProbabilityMeasure_map_iff
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).mpr inferInstance

/-- Density on the complex plane, normalized using the total complex variance. -/
theorem gaussianComplex_eq_withDensity (m : ℂ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianComplex m v = volume.withDensity (fun z =>
      ENNReal.ofReal ((π * v)⁻¹ * exp (-(‖z - m‖ ^ 2) / v))) := by
  have hv' : v / 2 ≠ 0 := by positivity
  rw [gaussianComplex, gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ hv',
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  ext s hs
  rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs,
    withDensity_apply _ (Complex.measurableEquivRealProd.symm.measurable hs),
    withDensity_apply _ hs, ← MeasurableEquiv.image_eq_preimage_symm,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
  refine lintegral_congr fun z => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  change ENNReal.ofReal (gaussianPDFReal m.re (v / 2) z.re *
    gaussianPDFReal m.im (v / 2) z.im) = _
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 1
  rw [show 2 * π * ((v : ℝ) / 2) = π * v by ring]
  congr 2
  ring

/-- Divergence in nats between scalar complex Gaussians of positive variance.
The mean term corrects (2.9) of [PolyanskiyWu2025], Example 2.3. -/
theorem klDiv_gaussianComplex (m₁ m₀ : ℂ) {v₁ v₀ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₀ : v₀ ≠ 0) :
    klDiv (gaussianComplex m₁ v₁) (gaussianComplex m₀ v₀) =
      ENNReal.ofReal (‖m₁ - m₀‖ ^ 2 / v₀ + log (v₀ / v₁) + v₁ / v₀ - 1) := by
  have h : ∀ x : ℝ, 0 ≤ (log ((v₀ : ℝ) / v₁) + (v₁ / 2 + x ^ 2) / (v₀ / 2) - 1) / 2 := by
    intro x
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < v₀ / v₁ by positivity)
    rw [inv_div] at ht
    rw [add_div, div_div_div_cancel_right₀ two_ne_zero]
    linarith [show 0 ≤ x ^ 2 / (v₀ / 2 : ℝ) by positivity]
  rw [gaussianComplex, gaussianComplex,
    klDiv_map_measurableEmbedding Complex.measurableEquivRealProd.symm.measurableEmbedding,
    klDiv_prod,
    klDiv_gaussianReal _ _ (by positivity) (by positivity),
    klDiv_gaussianReal _ _ (by positivity) (by positivity)]
  simp only [NNReal.coe_div, NNReal.coe_ofNat, div_div_div_cancel_right₀ (two_ne_zero (α := ℝ)),
    ← ENNReal.ofReal_add (h _) (h _), Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  congr 1
  ring

-- With unit variance and means one unit apart, (2.9) would give half a nat.
private example : klDiv (gaussianComplex 1 1) (gaussianComplex 0 1) = 1 := by
  rw [klDiv_gaussianComplex _ _ one_ne_zero one_ne_zero]
  norm_num

end Cslib.Probability
