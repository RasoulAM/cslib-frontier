/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexSmoothing
import CslibFrontier.Foundations.Probability.Gaussian.ProjectionShift
import CslibFrontier.Foundations.Probability.Gaussian.ShiftDerivative

/-!
# Gaussian comparison for translated cutoff integrals

Split the cutoff expectation into its value under a matching Gaussian law
and a residual governed by the discrepancy on convex events. The residual
is bounded uniformly in the cutoff width. The translation cost of its
centered quadratic moment is inversely proportional to the noise scale.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

section Discrepancy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {K : Set E} {δ s : ℝ}

/-- For two measures within `δ` on convex events, the centered quadratic
moment of their cutoff discrepancy has translation cost at most
`4δ‖u‖² / |s|` per unit shift at any nonzero noise scale `s`. -/
theorem abs_integral_cutoff_discrepancy_mul_centered_sq_le
    (h : ∀ U : Set E, Convex ℝ U → MeasurableSet U → |μ.real U - ν.real U| ≤ δ)
    (hK : Convex ℝ K) (ε t : ℝ) (hs : s ≠ 0) (a b u : E) :
    let f := fun z => (∫ y, convexCutoff ε K (t • y + z) ∂μ) -
      ∫ y, convexCutoff ε K (t • y + z) ∂ν
    |∫ x, (f (s • x + a) - f (s • x + b)) * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E| ≤
      4 * δ * ‖u‖ ^ 2 * (‖a - b‖ / |s|) := by
  intro f
  have hm (P : Measure E) [IsFiniteMeasure P] :
      Measurable fun z => ∫ y, convexCutoff ε K (t • y + z) ∂P := by
    have hc : Continuous (fun p : E × E => convexCutoff ε K (t • p.2 + p.1)) :=
      (lipschitzWith_convexCutoff ε K).continuous.comp (by fun_prop)
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  have hf : Measurable f := (hm μ).sub (hm ν)
  have hb (z) : ‖f z‖ ≤ δ := by
    let T (y : E) := t • y + z
    have hm : Measurable T := by unfold T; fun_prop
    have hc := (lipschitzWith_convexCutoff ε K).continuous
    have hgap (U : Set E) (hu : IsClosed U) (hv : Convex ℝ U) :
        |(μ.map T).real U - (ν.map T).real U| ≤ δ := by
      rw [map_measureReal_apply hm hu.measurableSet, map_measureReal_apply hm hu.measurableSet]
      exact h _ ((hv.translate_preimage_left z).smul_preimage t) (hu.measurableSet.preimage hm)
    have hb := abs_integral_convexCutoff_sub_le hK ε hgap
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
      integral_map hm.aemeasurable hc.aestronglyMeasurable] at hb
    exact (Real.norm_eq_abs _).trans_le hb
  let v := s⁻¹ • (a - b)
  let g (x : E) := f (s • x + b)
  have hg : Measurable g := hf.comp (by fun_prop)
  have he (x : E) : s • (x + v) + b = s • x + a := by
    rw [smul_add, show s • v = a - b from smul_inv_smul₀ hs _]
    abel
  have hv : ‖v‖ = ‖a - b‖ / |s| := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div]
  simpa only [g, he, hv] using
    abs_integral_sub_mul_centered_sq_stdGaussian_le (v := v) hg.aestronglyMeasurable
      (fun _ => hb _) u

-- Moving one percent of the mass one unit costs at most 0.08 at noise
-- scale 1/2, uniformly over all convex sets and cutoff widths.
private example {K : Set ℝ} (hK : Convex ℝ K) (ε : ℝ) :
    let μ := Measure.dirac (0 : ℝ)
    let ν := (99 / 100 : NNReal) • μ + (1 / 100 : NNReal) • Measure.dirac (1 : ℝ)
    let f := fun z : ℝ => (∫ y, convexCutoff ε K (y + z) ∂μ) -
      ∫ y, convexCutoff ε K (y + z) ∂ν
    |∫ x, (f (x / 2 + 1) - f (x / 2)) * (x ^ 2 - 1) ∂stdGaussian ℝ| ≤ 2 / 25 := by
  intro μ ν f
  have hgap (U : Set ℝ) (_ : Convex ℝ U) (_ : MeasurableSet U) :
      |μ.real U - ν.real U| ≤ 1 / 100 := by
    unfold ν
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply, abs_le]
    by_cases h₀ : (0 : ℝ) ∈ U <;> by_cases h₁ : (1 : ℝ) ∈ U <;>
      norm_num [μ, Set.indicator, h₀, h₁]
  have hb := abs_integral_cutoff_discrepancy_mul_centered_sq_le hgap hK ε 1
    (by norm_num : (1 / 2 : ℝ) ≠ 0) 1 0 1
  have he (x : ℝ) : (1 / 2 : ℝ) • x = x / 2 := by rw [smul_eq_mul]; ring
  simp only [one_smul, he, add_zero, Real.inner_apply, mul_one, one_mul, norm_one,
    sub_zero, one_pow] at hb
  exact hb.trans (by norm_num)

end Discrepancy

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {T : F →L[ℝ] E}

/-- The derivative of a cutoff smoothed by a nondegenerate Gaussian has a
Lipschitz bound independent of the width. No convexity of the set is needed. -/
theorem norm_fderiv_gaussian_convexCutoff_sub_le {r : ℝ} (hr : 0 < r)
    (hl : ∀ z, ∃ y, T y = z ∧ r * ‖y‖ ≤ ‖z‖) (K : Set E) (ε : ℝ) (a b : E) :
    let f := fun z => ∫ y, convexCutoff ε K (T y + z) ∂stdGaussian F
    ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ 2 * ‖a - b‖ / r ^ 2 := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hb (x : E) : ‖convexCutoff ε K x‖ ≤ 1 := by
    have h := convexCutoff_mem_Icc ε K x
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  simpa only [mul_one] using norm_fderiv_integral_stdGaussian_sub_le hr hl
    (lipschitzWith_convexCutoff ε K).continuous.measurable hb a b

end Gaussian

end Cslib.ForMathlib.ProbabilityTheory
