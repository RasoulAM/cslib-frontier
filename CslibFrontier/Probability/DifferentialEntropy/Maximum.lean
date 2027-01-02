/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.DifferentialEntropy.Extended
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Foundations.Probability.Gaussian.WishartSpectral
import CslibFrontier.Probability.DifferentialEntropy.Affine
import CslibFrontier.Probability.DifferentialEntropy.CrossEntropy
import CslibFrontier.Probability.DifferentialEntropy.MultivariateGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Entropy bounds from Gaussian comparison

The comparison law is the image of the standard Gaussian by an invertible
affine transformation. Only the second moment in the original coordinates
of the standard Gaussian enters its expected log loss.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, Theorem 2.8, p. 28.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Module InformationTheory
open Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]

/-- Differential entropy is the expected log loss minus divergence for the law
of a Gaussian with linear part `A` and center `b`. -/
theorem extendedDiffEntropy_eq_gaussian_loss_sub_klDiv (A : E ≃ₗ[ℝ] E) (b : E)
    (hi : Integrable (fun x => ‖A.symm (x - b)‖ ^ 2) P) :
    extendedDiffEntropy P volume = some (((∫ x, ‖A.symm (x - b)‖ ^ 2 ∂P) / 2 +
        finrank ℝ E * (log (2 * π) / 2) + log |LinearMap.det A.toLinearMap| : ℝ) -
        (klDiv P ((stdGaussian E).map (fun x => A x + b)) : EReal)) := by
  by_cases hp : P ≪ volume
  · let f := fun x => A x + b
    let g := fun x => A.symm (x - b)
    have hf : Measurable f := A.toContinuousLinearEquiv.continuous.measurable.add_const b
    have hg : Measurable g :=
      A.symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_id.sub_const b)
    have hfg : Function.RightInverse g f := fun x => by simp [f, g]
    have hvol : volume ≪ stdGaussian E := by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous' (by fun_prop)
        (Filter.Eventually.of_forall fun x => by positivity)
    have hs : stdGaussian E ≪ volume := by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    have ha : P.map g ≪ stdGaussian E := by
      have hm := (logDensity_map_affine hp A.symm (-A.symm b)).1
      simp only [g, sub_eq_add_neg, map_add, map_neg]
      exact hm.trans hvol
    let Q := (stdGaussian E).map f
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    have hPQ : P ≪ Q := by
      have h := ha.map hf
      rw [Measure.map_map hf hg, show f ∘ g = id from funext hfg, Measure.map_id] at h
      exact h
    obtain ⟨hq, hl⟩ := logDensity_map_affine hs A b
    have he : (fun x => -llr Q volume x) =ᵐ[P] fun x =>
        ‖g x‖ ^ 2 / 2 + finrank ℝ E * (log (2 * π) / 2) +
          log |LinearMap.det A.toLinearMap| := by
      filter_upwards [ae_of_ae_map hg.aemeasurable (ha.ae_le hl),
        ae_of_ae_map hg.aemeasurable ((ha.trans hs).ae_le stdGaussian_log_density)] with x hx hy
      change -llr Q volume (f (g x)) = -log ((stdGaussian E).rnDeriv volume (g x)).toReal + _ at hx
      rw [hfg x] at hx
      rw [hx, show log ((stdGaussian E).rnDeriv volume (g x)).toReal = _ from hy]
      ring
    have hil : Integrable (llr Q volume) P := by
      have hi' := (((hi.div_const 2).add (integrable_const _)).add
        (integrable_const _)).congr he.symm
      simpa using hi'.neg
    rw [extendedDiffEntropy_eq_sub_klDiv hPQ hq hil, ← integral_neg, integral_congr_ae he,
      integral_add (f := fun x => ‖g x‖ ^ 2 / 2 + finrank ℝ E * (log (2 * π) / 2))
        ((hi.div_const 2).add (integrable_const _)) (integrable_const _),
      integral_add (f := fun x => ‖g x‖ ^ 2 / 2) (hi.div_const 2) (integrable_const _),
      integral_div, integral_const,
      integral_const, probReal_univ, one_smul, one_smul]
  · have hs : stdGaussian E ≪ volume := by
      rw [stdGaussian_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    rw [extendedDiffEntropy_of_not_ac hp, klDiv_of_not_ac (fun h =>
      hp (h.trans (logDensity_map_affine hs A b).1)), EReal.coe_ennreal_top, EReal.sub_top]

private theorem gaussian_loss_bound (A : E ≃ₗ[ℝ] E) (b : E)
    (hi : Integrable (fun x => ‖A.symm (x - b)‖ ^ 2) P)
    (hle : (∫ x, ‖A.symm (x - b)‖ ^ 2 ∂P) ≤ finrank ℝ E) :
    ∃ h : EReal, extendedDiffEntropy P volume = some h ∧
      h ≤ (finrank ℝ E * log (2 * π * exp 1) / 2 +
        log |LinearMap.det A.toLinearMap| : ℝ) := by
  rw [extendedDiffEntropy_eq_gaussian_loss_sub_klDiv A b hi]
  refine ⟨_, rfl, (EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top _))
    (Or.inr (EReal.coe_ne_bot _))).mpr ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
  rw [EReal.coe_le_coe_iff, log_mul (show 2 * π ≠ 0 by positivity) (exp_pos 1).ne', log_exp]
  linarith

private theorem gaussian_attainment (A : E ≃ₗ[ℝ] E) (he : P = (stdGaussian E).map A) :
    extendedDiffEntropy P volume =
      some ((finrank ℝ E * log (2 * π * exp 1) / 2 +
        log |LinearMap.det A.toLinearMap| : ℝ) : EReal) := by
  subst P
  have hm : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hi : Integrable (fun x => ‖A.symm (x - 0)‖ ^ 2) ((stdGaussian E).map A) := by
    apply hm.integrable_map_iff.mpr
    simpa [Function.comp_def] using
      (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (p := 2) (by decide)
  rw [extendedDiffEntropy_eq_gaussian_loss_sub_klDiv A 0 hi, hm.integral_map]
  simp only [sub_zero, add_zero, LinearEquiv.symm_apply_apply, integral_norm_sq_stdGaussian,
    klDiv_self, EReal.coe_ennreal_zero,
    log_mul (show 2 * π ≠ 0 by positivity) (exp_pos 1).ne', log_exp]
  congr 2
  ring

private theorem integral_centered_norm_sq (hP : MemLp id 2 P) (L : E →L[ℝ] E) :
    (∫ x, ‖L (x - ∫ y, id y ∂P)‖ ^ 2 ∂P) =
      ∑ i, covarianceBilin P (L.adjoint (stdOrthonormalBasis ℝ E i))
        (L.adjoint (stdOrthonormalBasis ℝ E i)) := by
  let B := stdOrthonormalBasis ℝ E
  simp_rw [covarianceBilin_apply hP, ContinuousLinearMap.adjoint_inner_left, ← sq]
  simp_rw [← B.sum_sq_inner_right]
  apply integral_finsetSum
  intro i _
  have hi := (innerSL ℝ (B i)).comp_memLp'
    (L.comp_memLp' (hP.sub (memLp_const (∫ y, id y ∂P))))
  simp_rw [sq]
  exact hi.integrable_mul hi

open Matrix
open scoped MatrixOrder

/-- Polyanskiy–Wu (2.19). Among laws with covariance bounded by `S` in
quadratic form order, the centered Gaussian of covariance `S` attains the
maximum differential entropy. The covariance of the Gaussian is given by
`ProbabilityTheory.covarianceBilin_multivariateGaussian`. -/
theorem gaussian_max_entropy_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    let M := log ((2 * π * exp 1) ^ Fintype.card ι * S.det) / 2
    extendedDiffEntropy (multivariateGaussian 0 S) volume = some (M : EReal) ∧
    ∀ P : Measure (EuclideanSpace ℝ ι), ∀ [IsProbabilityMeasure P], MemLp id 2 P →
      (∀ x, covarianceBilin P x x ≤ x.ofLp ⬝ᵥ S *ᵥ x.ofLp) →
      ∃ h : EReal, extendedDiffEntropy P volume = some h ∧ h ≤ M := by
  intro M
  obtain ⟨A, _, hd, he⟩ := exists_multivariateGaussian_affine 0 hS
  have hpos := hS.det_pos
  have hM : M = finrank ℝ (EuclideanSpace ℝ ι) * log (2 * π * exp 1) / 2 +
      log |LinearMap.det A.toLinearMap| := by
    unfold M
    rw [finrank_euclideanSpace, hd,
      abs_of_nonneg (sqrt_nonneg _), log_sqrt hpos.le, log_mul (by positivity) hpos.ne', log_pow]
    ring
  simp only [add_zero] at he
  rw [hM]
  constructor
  · exact gaussian_attainment A he
  intro P hprob hP hcov
  let T := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hi := (T.comp_memLp' (hP.sub (memLp_const (∫ y, id y ∂P)))).integrable_norm_pow
    (p := 2) (by decide)
  apply gaussian_loss_bound A (∫ y, id y ∂P) hi
  have hG := IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)
  refine le_trans (b := ∫ x, ‖T (x - ∫ y, id y ∂multivariateGaussian 0 S)‖ ^ 2
    ∂multivariateGaussian 0 S) ?_ ?_
  · change (∫ x, ‖T (x - ∫ y, id y ∂P)‖ ^ 2 ∂P) ≤ _
    rw [integral_centered_norm_sq hP T, integral_centered_norm_sq hG T]
    apply Finset.sum_le_sum
    intro i _
    rw [covarianceBilin_multivariateGaussian hS.posSemidef]
    exact hcov _
  · rw [integral_id_multivariateGaussian', he]
    have hm : MeasurableEmbedding A := A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [hm.integral_map]
    simp only [sub_zero, show ∀ x, T (A x) = x from A.symm_apply_apply,
      integral_norm_sq_stdGaussian, le_refl]

/-- Polyanskiy–Wu (2.20). Scaling a standard Gaussian by `√(a / d)` gives
the centered Gaussian of covariance `(a / d) I`. It uses the full second
moment budget and maximizes differential entropy. -/
theorem gaussian_max_entropy_second_moment (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 0 < finrank ℝ E) {a : ℝ} (ha : 0 < a) :
    let d : ℝ := finrank ℝ E
    let Q := (stdGaussian E).map (fun x => √(a / d) • x)
    let M := d / 2 * log (2 * π * exp 1 * a / d)
    IsProbabilityMeasure Q ∧ (∫ x, ‖x‖ ^ 2 ∂Q) = a ∧
    extendedDiffEntropy Q volume = some (M : EReal) ∧
    ∀ P : Measure E, ∀ [IsProbabilityMeasure P], Integrable (fun x => ‖x‖ ^ 2) P →
      (∫ x, ‖x‖ ^ 2 ∂P) ≤ a →
      ∃ h : EReal, extendedDiffEntropy P volume = some h ∧ h ≤ M := by
  intro d Q M
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hd' : 0 < d := by unfold d; exact_mod_cast hd
  let r := √(a / d)
  have hr : 0 < r := by unfold r; positivity
  let A : E ≃ₗ[ℝ] E := LinearEquiv.smulOfUnit (Units.mk0 r hr.ne')
  have hM : M = finrank ℝ E * log (2 * π * exp 1) / 2 + log |LinearMap.det A.toLinearMap| := by
    have hdet : A.toLinearMap = r • (LinearMap.id : E →ₗ[ℝ] E) := by ext; rfl
    rw [hdet, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (pow_pos hr _), log_pow]
    unfold M r
    rw [log_sqrt (by positivity), log_div ha.ne' hd'.ne', log_div (by positivity) hd'.ne',
      log_mul (by positivity) ha.ne']
    unfold d
    ring
  rw [hM]
  refine ⟨inferInstance, ?_, gaussian_attainment A rfl, ?_⟩
  · unfold Q
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_sqrt (show 0 ≤ a / d by positivity)]
    rw [integral_const_mul, integral_norm_sq_stdGaussian]
    exact div_mul_cancel₀ _ hd'.ne'
  intro P hP hi hle
  have hn : (fun x : E => ‖A.symm (x - 0)‖ ^ 2) = fun x => r⁻¹ ^ 2 * ‖x‖ ^ 2 := by
    ext x
    rw [sub_zero, show A.symm x = r⁻¹ • x from rfl, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  apply gaussian_loss_bound A 0
  · rw [hn]
    exact hi.const_mul _
  · rw [hn, integral_const_mul, inv_pow, show r ^ 2 = a / d from sq_sqrt (by positivity),
      inv_div, div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hle hd'.le

end Cslib.Probability
