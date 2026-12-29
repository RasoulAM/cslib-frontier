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
import CslibFrontier.Foundations.Probability.Gaussian.ConvexBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Averaging the derivative of a convex cutoff

The derivative vanishes off the outer strip of a convex set. When a finite
measure is close on convex sets to a nonsingular Gaussian, this strip has
small mass even after a shift. This improves the Lipschitz estimate for the
derivative averaged against the measure. The application is the cutoff step
towards [O'Donnell, Exercise 5.33, Theorem 5.38][ODonnell2014].
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set Metric

namespace Cslib

/-- The derivative vanishes at both endpoints of the transition, even when the
set is not convex. -/
theorem fderiv_convexCutoff_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set F} {ε : ℝ} {x : F} (hx : x ∉ thickening ε K \ closure K) :
    fderiv ℝ (convexCutoff ε K) x = 0 := by
  by_cases h : x ∈ thickening ε K
  · have he : EqOn (convexCutoff ε K) (fun _ => (1 : ℝ)) K :=
      fun _ hy => convexCutoff_eq_one (thickening_nonempty_iff.mp ⟨x, h⟩).1 hy
    have hx' : x ∈ closure K := Classical.byContradiction fun hn => hx ⟨h, hn⟩
    have ht := he.closure (lipschitzWith_convexCutoff ε K).continuous continuous_const hx'
    exact IsLocalMax.fderiv_eq_zero (.of_forall fun y =>
      (convexCutoff_mem_Icc ε K y).2.trans_eq ht.symm)
  · exact IsLocalMin.fderiv_eq_zero (.of_forall fun y =>
      (convexCutoff_eq_zero h).trans_le (convexCutoff_mem_Icc ε K y).1)

namespace ForMathlib.ProbabilityTheory

section Strip

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure F} [IsFiniteMeasure μ] {A : E →L[ℝ] F} {K : Set F} {r t ε δ : ℝ}

/-- A Gaussian comparison on convex events bounds the mass of an outer strip
after scaling and translation. The Gaussian is the image of the standard
Gaussian under a linear map that lifts each displacement with norm cost at
most `1 / r`. The discrepancy enters twice, once per convex test. -/
theorem measureReal_convex_outer_strip_le (hr : 0 < r)
    (hl : ∀ z, ∃ y, A y = z ∧ r * ‖y‖ ≤ ‖z‖)
    (h : ∀ U : Set F, Convex ℝ U → MeasurableSet U →
      |μ.real U - ((stdGaussian E).map A).real U| ≤ δ)
    (hK : Convex ℝ K) (hε : 0 ≤ ε) (ht : t ≠ 0) (a : F) :
    μ.real {x | t • x + a ∈ thickening ε K \ closure K} ≤
      7 * √(√(finrank ℝ E)) * (ε / (r * |t|)) + 2 * δ := by
  let f (x : F) := t • x + a
  let g (x : E) := f (A x)
  let S := f ⁻¹' thickening ε K
  let T := f ⁻¹' closure K
  have hf : Continuous f := by unfold f; fun_prop
  have hS : Convex ℝ S := ((hK.thickening ε).translate_preimage_left a).smul_preimage t
  have hT : Convex ℝ T := (hK.closure.translate_preimage_left a).smul_preimage t
  have hm : MeasurableSet S := isOpen_thickening.measurableSet.preimage hf.measurable
  have hn : MeasurableSet T := isClosed_closure.measurableSet.preimage hf.measurable
  have hu := (abs_sub_le_iff.mp (h S hS hm)).1
  have hv := (abs_sub_le_iff.mp (h T hT hn)).2
  rw [map_measureReal_apply A.continuous.measurable hm] at hu
  rw [map_measureReal_apply A.continuous.measurable hn] at hv
  rcases hε.eq_or_lt with rfl | he
  · have hδ : 0 ≤ δ := (abs_nonneg _).trans (h T hT hn)
    simp [thickening_of_nonpos le_rfl, hδ]
  have hsub : T ⊆ S := preimage_mono (by
    rw [← thickening_closure]
    exact self_subset_thickening he _)
  have hstrip : A ⁻¹' S \ A ⁻¹' T ⊆
      cthickening (ε / (r * |t|)) (A ⁻¹' T) ∩ cthickening 0 (A ⁻¹' T)ᶜ := by
    intro x hx
    refine ⟨thickening_subset_cthickening _ _ ?_, self_subset_cthickening _ hx.2⟩
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp (show g x ∈ thickening ε K from hx.1)
    obtain ⟨y, hy, hy'⟩ := hl (z - g x)
    refine mem_thickening_iff.mpr ⟨x + t⁻¹ • y, ?_, ?_⟩
    · have heq : g (x + t⁻¹ • y) = z := by
        simp only [g, f, map_add, map_smul, smul_add, smul_inv_smul₀ ht, hy]
        abel
      exact (show g (x + t⁻¹ • y) ∈ closure K from heq.symm ▸ subset_closure hz)
    · rw [dist_comm, dist_eq_norm] at hxz
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right (hy'.trans_lt hxz) (abs_pos.mpr ht)]
  have hb := (measureReal_mono (μ := stdGaussian E) hstrip).trans
    (measureReal_stdGaussian_cthickening_inter_compl_le (hT.linear_preimage A.toLinearMap)
      (by positivity) le_rfl)
  rw [add_zero, measureReal_sdiff (preimage_mono hsub) (hn.preimage A.continuous.measurable)] at hb
  change μ.real (S \ T) ≤ _
  rw [measureReal_sdiff hsub hn]
  linarith

end Strip

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [IsFiniteMeasure μ]
  {A : E →L[ℝ] F} {K : Set F} {r t ε δ : ℝ}

/-- **Averaged variation of the cutoff derivative.** Each shift incurs the mass
of one outer strip. For an exact Gaussian the factor of `ε` in the strip term
cancels one inverse power of the width in the pointwise derivative estimate. -/
theorem integral_norm_fderiv_convexCutoff_sub_le (hr : 0 < r)
    (hl : ∀ z, ∃ y, A y = z ∧ r * ‖y‖ ≤ ‖z‖)
    (h : ∀ U : Set F, Convex ℝ U → MeasurableSet U →
      |μ.real U - ((stdGaussian E).map A).real U| ≤ δ)
    (hK : Convex ℝ K) (hε : 0 ≤ ε) (ht : t ≠ 0) (a b : F) :
    let D := fderiv ℝ (convexCutoff ε K)
    (∫ x, ‖D (t • x + a) - D (t • x + b)‖ ∂μ) ≤
      32 / ε ^ 2 * ‖a - b‖ * (7 * √(√(finrank ℝ E)) * (ε / (r * |t|)) + 2 * δ) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.of_surjective A.toLinearMap
    fun z => (hl z).imp fun _ hy => hy.1
  intro D
  let S (u : F) := {x | t • x + u ∈ thickening ε K \ closure K}
  have hb (u : F) := measureReal_convex_outer_strip_le hr hl h hK hε ht u
  have hz (x : F) (hx : x ∉ S a ∪ S b) : ‖D (t • x + a) - D (t • x + b)‖ = 0 := by
    have ha : D (t • x + a) = 0 := fderiv_convexCutoff_eq_zero fun h => hx (Or.inl h)
    have hb' : D (t • x + b) = 0 := fderiv_convexCutoff_eq_zero fun h => hx (Or.inr h)
    rw [ha, hb', sub_zero, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 16 / ε ^ 2 * ‖a - b‖)
    (measure_lt_top _ _) ?_).trans ?_
  · intro x _
    have hxy := (lipschitzWith_fderiv_convexCutoff hK ε).dist_le_mul (t • x + a) (t • x + b)
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hxy
    rw [norm_norm]
    exact hxy
  · refine (mul_le_mul_of_nonneg_left ((measureReal_union_le _ _).trans
      (add_le_add (hb a) (hb b))) (by positivity)).trans_eq ?_
    ring

section Derivative

variable [CompleteSpace F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {Y : Ω → F}

omit [MeasurableSpace F] [BorelSpace F] in
private theorem integrable_shift_deriv (hK : Convex ℝ K) (hy : AEStronglyMeasurable Y P)
    (ε : ℝ) (a : F) :
    Integrable (fun x => fderiv ℝ (convexCutoff ε K) (Y x + a)) P :=
  (integrable_const ((Real.toNNReal (2 / ε) : NNReal) : ℝ)).mono'
    ((lipschitzWith_fderiv_convexCutoff hK ε).continuous.comp_aestronglyMeasurable
      (hy.add aestronglyMeasurable_const))
    (.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_convexCutoff ε K))

omit [MeasurableSpace F] [BorelSpace F] in
/-- Differentiation in the shift commutes with averaging the cutoff. The random
vector need not have finite moments. -/
theorem hasFDerivAt_integral_convexCutoff (hK : Convex ℝ K) (hy : AEStronglyMeasurable Y P)
    (ε : ℝ) (a : F) :
    HasFDerivAt (fun z => ∫ x, convexCutoff ε K (Y x + z) ∂P)
      (∫ x, fderiv ℝ (convexCutoff ε K) (Y x + a) ∂P) a := by
  have hm (z : F) : AEStronglyMeasurable (fun x => convexCutoff ε K (Y x + z)) P :=
    (lipschitzWith_convexCutoff ε K).continuous.comp_aestronglyMeasurable
      (hy.add aestronglyMeasurable_const)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Filter.univ_mem)
    (F' := fun z x => fderiv ℝ (convexCutoff ε K) (Y x + z))
    (bound := fun _ => (Real.toNNReal (2 / ε) : ℝ)) (.of_forall hm)
    (Integrable.of_mem_Icc 0 1 (hm a).aemeasurable (.of_forall fun _ => convexCutoff_mem_Icc _ _ _))
    (integrable_shift_deriv hK hy ε a).1
    (.of_forall fun _ _ _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_convexCutoff ε K))
    (integrable_const _) (.of_forall fun x z _ => ?_)
  have hd := (differentiable_convexCutoff hK ε (Y x + z)).hasFDerivAt
  simpa [Function.comp_def] using! hd.comp z ((hasFDerivAt_id z).const_add (Y x))

end Derivative

/-- A bound on the derivative increments of the translated average under a
measure close to a Gaussian on convex sets. -/
theorem norm_fderiv_integral_convexCutoff_sub_le (hr : 0 < r)
    (hl : ∀ z, ∃ y, A y = z ∧ r * ‖y‖ ≤ ‖z‖)
    (h : ∀ U : Set F, Convex ℝ U → MeasurableSet U →
      |μ.real U - ((stdGaussian E).map A).real U| ≤ δ)
    (hK : Convex ℝ K) (hε : 0 ≤ ε) (ht : t ≠ 0) (a b : F) :
    let f := fun z => ∫ x, convexCutoff ε K (t • x + z) ∂μ
    ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤
      32 / ε ^ 2 * ‖a - b‖ * (7 * √(√(finrank ℝ E)) * (ε / (r * |t|)) + 2 * δ) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.of_surjective A.toLinearMap
    fun z => (hl z).imp fun _ hy => hy.1
  have hy : AEStronglyMeasurable (fun x : F => t • x) μ := by fun_prop
  intro f
  unfold f
  rw [(hasFDerivAt_integral_convexCutoff hK hy ε a).fderiv,
    (hasFDerivAt_integral_convexCutoff hK hy ε b).fderiv,
    ← integral_sub (integrable_shift_deriv hK hy ε a) (integrable_shift_deriv hK hy ε b)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_fderiv_convexCutoff_sub_le hr hl h hK hε ht a b)

end ForMathlib.ProbabilityTheory

end Cslib
