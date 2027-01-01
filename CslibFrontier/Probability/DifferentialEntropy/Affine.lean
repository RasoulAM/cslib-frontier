/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.DifferentialEntropy
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differential entropy under affine transformations

Translating and applying an invertible linear map shifts the differential entropy
by the logarithm of the absolute determinant.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.7(b), p. 27.
-/

public section

namespace Cslib.Probability

open MeasureTheory Real Cslib.ForMathlib.Analysis
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ P : Measure E} [μ.IsAddHaarMeasure]
  [IsProbabilityMeasure P]

omit [BorelSpace E] in
private theorem diffEntropy_eq_neg_log (h : P ≪ μ) :
    diffEntropy μ (fun x => (P.rnDeriv μ x).toReal) =
      ∫ x, -log (P.rnDeriv μ x).toReal ∂P := by
  rw [diffEntropy, ← integral_toReal_rnDeriv_mul h]
  simp only [negMulLog_def, neg_mul, mul_neg]

/-- Differential entropy in nats under an invertible affine change of variables.
Setting the linear part to the identity gives translation invariance. -/
theorem diffEntropy_map_affine (h : P ≪ μ) (hi : Integrable (fun x =>
    log (P.rnDeriv μ x).toReal) P) (A : E ≃ₗ[ℝ] E) (b : E) :
    diffEntropy μ (fun y => ((P.map (fun x => A x + b)).rnDeriv μ y).toReal) =
      diffEntropy μ (fun x => (P.rnDeriv μ x).toReal) + log |LinearMap.det A.toLinearMap| := by
  let f := fun x => A x + b
  have hf : MeasurableEmbedding f :=
    (A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)).measurableEmbedding
  have hd : LinearMap.det A.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact A.det.ne_zero
  let c := ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹|
  have hc : c ≠ 0 := by unfold c; positivity
  have hm : μ.map f = c • μ := by
    change μ.map ((· + b) ∘ A.toLinearMap) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd,
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self]
  have hh : P.map f ≪ μ := by
    refine (h.map hf.measurable).trans ?_
    rw [hm]
    exact Measure.smul_absolutelyContinuous
  let : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  rw [diffEntropy_eq_neg_log hh, diffEntropy_eq_neg_log h, hf.integral_map,
    ← show (∫ _ : E, log |LinearMap.det A.toLinearMap| ∂P) =
      log |LinearMap.det A.toLinearMap| by simp,
    ← integral_add (f := fun x => -log (P.rnDeriv μ x).toReal) hi.neg (integrable_const _)]
  have he := hf.rnDeriv_map P μ
  rw [hm] at he
  have hs := Measure.rnDeriv_smul_right_of_ne_top (P.map f) μ hc ENNReal.ofReal_ne_top
  apply integral_congr_ae
  filter_upwards [h.ae_le he, ae_of_ae_map hf.measurable.aemeasurable (hh.ae_le hs),
    ae_of_ae_map hf.measurable.aemeasurable (Measure.rnDeriv_pos hh),
    ae_of_ae_map hf.measurable.aemeasurable (hh.ae_le (Measure.rnDeriv_ne_top (P.map f) μ))]
    with x hx hy hz ht
  rw [← hx, hy, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hc' : c.toReal = |LinearMap.det A.toLinearMap|⁻¹ := by
    simp [c, abs_inv]
  rw [hc', inv_inv, log_mul (abs_ne_zero.mpr hd) (ENNReal.toReal_pos hz.ne' ht).ne']
  ring

end Cslib.Probability
