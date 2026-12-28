/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Distributions/Gaussian/`
-- `Isoperimetric.lean`)

public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.Probability.Gaussian.MillsRatio
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight

/-!
# The Gaussian isoperimetric function

Write `Φ = cdf (gaussianReal 0 1)` and `φ = gaussianPDFReal 0 1` for the standard Gaussian
distribution function and density. The **Gaussian isoperimetric function** is
`U = φ ∘ Φ⁻¹ : [0, 1] → [0, 1 / √(2π)]` [O'Donnell, Definition 5.26][ODonnell2014], extended by
`U 0 = U 1 = 0` and by `0` outside `[0, 1]`. Writing `α = Φ t`, it is the density at the boundary
of the halfspace `(-∞, t]` of Gaussian measure `α`, and it is symmetric about `1 / 2`.

The main result is [O'Donnell, Proposition 5.27][ODonnell2014]: `U α ∼ α √(2 ln (1 / α))` as
`α → 0⁺`. The proof follows the book. Write `α = 1 - Φ t` with `t = -Φ⁻¹ α → ∞`. Two-sided bounds
on the Mills ratio give `α ∼ φ t / t`, so taking
logarithms `2 ln (1 / α) ∼ t ^ 2`, and `U α = φ t ∼ α t ∼ α √(2 ln (1 / α))`.

## Main definitions

* `gaussianIsoperimetric`: the Gaussian isoperimetric function `U`.

## Main results

* `gaussianIsoperimetric_of_mem_Ioo`,
  `gaussianIsoperimetric_of_notMem_Ioo`,
  `gaussianIsoperimetric_zero`, `gaussianIsoperimetric_one`:
  the defining cases of `U`.
* `gaussianIsoperimetric_cdf`: `U (Φ t) = φ t`.
* `gaussianIsoperimetric_one_sub`: `U (1 - α) = U α`.
* `gaussianIsoperimetric_half`: `U (1 / 2) = φ 0 = 1 / √(2π)`.
* `gaussianIsoperimetric_pos`, `gaussianIsoperimetric_nonneg`,
  `gaussianIsoperimetric_le`: `U > 0` on `(0, 1)`, and `0 ≤ U α ≤ 1 / √(2π)`.
* `tendsto_gaussianIsoperimetric_div`,
  `isEquivalent_gaussianIsoperimetric`: `U α ∼ α √(2 ln (1 / α))` as
  `α → 0⁺`.
* `tendsto_gaussianIsoperimetric_nhdsGT_zero`: `U α → 0` as `α → 0⁺`, so the
  convention `U 0 = 0` is the continuous extension.
* `hasDerivAt_deriv_gaussianIsoperimetric`, `strictConcaveOn_gaussianIsoperimetric`:
  the differential equation and strict concavity on the unit interval
  [O'Donnell, Exercise 5.43][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

open Filter Set Asymptotics Real
open scoped Topology

open ProbabilityTheory

namespace Cslib.ForMathlib.ProbabilityTheory

/-- The **Gaussian isoperimetric function** `U = φ ∘ Φ⁻¹`
[O'Donnell, Definition 5.26][ODonnell2014]: `U α = φ (Φ⁻¹ α)` for `α ∈ (0, 1)`, where `φ` and `Φ`
are the standard Gaussian density and distribution function, and `U α = 0` otherwise, so in
particular `U 0 = U 1 = 0`. -/
@[expose] def gaussianIsoperimetric (α : ℝ) : ℝ :=
  if α ∈ Ioo 0 1 then gaussianPDFReal 0 1 (gaussianQuantile α) else 0

/-- `U α = φ (Φ⁻¹ α)` for `α ∈ (0, 1)`. -/
theorem gaussianIsoperimetric_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo 0 1) :
    gaussianIsoperimetric α = gaussianPDFReal 0 1 (gaussianQuantile α) := by
  simp [gaussianIsoperimetric, hα]

/-- `U α = 0` for `α ∉ (0, 1)`. -/
theorem gaussianIsoperimetric_of_notMem_Ioo {α : ℝ} (hα : α ∉ Ioo 0 1) :
    gaussianIsoperimetric α = 0 := by
  simp [gaussianIsoperimetric, hα]

/-- `U 0 = 0`. -/
@[simp]
theorem gaussianIsoperimetric_zero : gaussianIsoperimetric 0 = 0 :=
  gaussianIsoperimetric_of_notMem_Ioo fun h => h.1.false

/-- `U 1 = 0`. -/
@[simp]
theorem gaussianIsoperimetric_one : gaussianIsoperimetric 1 = 0 :=
  gaussianIsoperimetric_of_notMem_Ioo fun h => h.2.false

private theorem stdCDF_mem (t : ℝ) : cdf (gaussianReal 0 1) t ∈ Ioo 0 1 :=
  let h := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  ⟨cdf_pos h t, cdf_lt_one h t⟩

/-- `U (Φ t) = φ t`: the Gaussian isoperimetric function at the measure of `(-∞, t]` is the
density at `t`. -/
@[simp]
theorem gaussianIsoperimetric_cdf (t : ℝ) :
    gaussianIsoperimetric (cdf (gaussianReal 0 1) t) = gaussianPDFReal 0 1 t := by
  rw [gaussianIsoperimetric_of_mem_Ioo (stdCDF_mem t),
    gaussianQuantile_cdf]

/-- **Symmetry about `1 / 2`.** `U (1 - α) = U α`. -/
theorem gaussianIsoperimetric_one_sub (α : ℝ) :
    gaussianIsoperimetric (1 - α) = gaussianIsoperimetric α := by
  by_cases hα : α ∈ Ioo 0 1
  · rw [← cdf_gaussianQuantile hα, ← cdf_gaussianReal_neg one_ne_zero,
      gaussianIsoperimetric_cdf, gaussianIsoperimetric_cdf]
    exact gaussianPDFReal_neg _
  · rw [gaussianIsoperimetric_of_notMem_Ioo hα, gaussianIsoperimetric_of_notMem_Ioo]
    exact fun h => hα ⟨by linarith [h.2], by linarith [h.1]⟩

/-- `U (1 / 2) = 1 / √(2π)`, the peak of the standard Gaussian density. -/
theorem gaussianIsoperimetric_half : gaussianIsoperimetric 2⁻¹ = (√(2 * π))⁻¹ := by
  rw [← cdf_gaussianReal_zero_zero one_ne_zero, gaussianIsoperimetric_cdf]
  simp [gaussianPDFReal_def]

/-- `U` is positive on `(0, 1)`. -/
theorem gaussianIsoperimetric_pos {α : ℝ} (hα : α ∈ Ioo 0 1) : 0 < gaussianIsoperimetric α := by
  rw [gaussianIsoperimetric_of_mem_Ioo hα]
  exact gaussianPDFReal_pos 0 1 _ one_ne_zero

/-- `U` is nonnegative. -/
theorem gaussianIsoperimetric_nonneg (α : ℝ) : 0 ≤ gaussianIsoperimetric α := by
  by_cases hα : α ∈ Ioo 0 1
  · exact (gaussianIsoperimetric_pos hα).le
  · exact (gaussianIsoperimetric_of_notMem_Ioo hα).ge

/-- `U` is at most `1 / √(2π)`. -/
theorem gaussianIsoperimetric_le (α : ℝ) : gaussianIsoperimetric α ≤ (√(2 * π))⁻¹ := by
  by_cases hα : α ∈ Ioo 0 1
  · rw [gaussianIsoperimetric_of_mem_Ioo hα]
    simpa using gaussianPDFReal_le 0 1 (gaussianQuantile α)
  · rw [gaussianIsoperimetric_of_notMem_Ioo hα]
    positivity

/-- The standard Gaussian quantile tends to `-∞` at the lower endpoint. -/
private theorem tendsto_gaussianQuantile_nhdsGT_zero :
    Tendsto gaussianQuantile (𝓝[>] 0) atBot := by
  refine tendsto_atBot.2 fun x => ?_
  filter_upwards [Ioo_mem_nhdsGT (stdCDF_mem x).1,
    Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hx hα
  exact (strictMonoOn_gaussianQuantile.monotoneOn hα (stdCDF_mem x) hx.2.le).trans_eq
    (gaussianQuantile_cdf x)

private theorem tendsto_mul_millsRatio_atTop :
    Tendsto (fun t => t * millsRatio t) atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t ^ 2 + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_pow_atTop two_ne_zero)
  have hl := (tendsto_inv_atTop_zero.comp ht).const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall mul_millsRatio_le_one)
  filter_upwards [eventually_ge_atTop 0] with t ht
  change 1 - (t ^ 2 + 1)⁻¹ ≤ t * millsRatio t
  field_simp
  nlinarith [mul_nonneg ht (millsRatio_curvature_bounds ht).1]

/-- Taking logarithms in the Mills ratio: `2 ln (1 / (1 - Φ t)) / t ^ 2 → 1` as `t → ∞`. -/
private theorem tendsto_two_mul_log_one_div_one_sub_cdf_div_sq :
    Tendsto (fun t => 2 * log (1 / (1 - cdf (gaussianReal 0 1) t)) / t ^ 2) atTop (𝓝 1) := by
  set r := fun t => t * millsRatio t
  have hr : Tendsto r atTop (𝓝 1) := tendsto_mul_millsRatio_atTop
  have hlog : Tendsto (fun t : ℝ => log t / t ^ 2) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop two_pos).tendsto_div_nhds_zero
  have hinv : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlogr : Tendsto (fun t => log (r t)) atTop (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp hr
    rwa [log_one] at h
  have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add (hlog.const_mul 2)).add
    ((hinv.const_mul (2 * log √(2 * π))).sub ((hlogr.const_mul 2).mul hinv))
  rw [show (1 : ℝ) + 2 * 0 + (2 * log √(2 * π) * 0 - 2 * 0 * 0) = 1 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hA0 := sub_pos.2 (stdCDF_mem t).2
  have hφ := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hlogφ : log (gaussianPDFReal 0 1 t) = -log √(2 * π) - t ^ 2 / 2 := by
    rw [gaussianPDFReal_def, log_mul (by positivity) (exp_pos _).ne', log_inv, log_exp]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    ring
  have hrt : log (r t) =
      log (1 - cdf (gaussianReal 0 1) t) + log t - log (gaussianPDFReal 0 1 t) := by
    simp only [r, millsRatio]
    rw [log_mul ht.ne' (by positivity), log_div hA0.ne' hφ.ne']
    ring
  simp only [one_div, log_inv, hrt, hlogφ]
  field_simp
  ring

/-- **Gaussian isoperimetric asymptotic** [O'Donnell, Proposition 5.27][ODonnell2014]:
`U α / (α √(2 ln (1 / α))) → 1` as `α → 0⁺`. -/
theorem tendsto_gaussianIsoperimetric_div :
    Tendsto (fun α => gaussianIsoperimetric α / (α * √(2 * log (1 / α)))) (𝓝[>] 0) (𝓝 1) := by
  have hF : Tendsto (fun t => gaussianPDFReal 0 1 t / ((1 - cdf (gaussianReal 0 1) t) *
      √(2 * log (1 / (1 - cdf (gaussianReal 0 1) t))))) atTop (𝓝 1) := by
    have h := (tendsto_mul_millsRatio_atTop.inv₀ one_ne_zero).mul
      (tendsto_two_mul_log_one_div_one_sub_cdf_div_sq.sqrt.inv₀ (by simp))
    rw [inv_one, sqrt_one, inv_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hA := stdCDF_mem t
    have hA0 := sub_pos.2 hA.2
    have hL : 0 < √(2 * log (1 / (1 - cdf (gaussianReal 0 1) t))) :=
      sqrt_pos.2 (mul_pos two_pos (log_pos ((one_lt_div hA0).2 (by linarith [hA.1]))))
    have hφ := gaussianPDFReal_pos 0 1 t one_ne_zero
    rw [sqrt_div' _ (sq_nonneg t), sqrt_sq ht.le, millsRatio]
    field_simp
  have ht : Tendsto (fun α => -gaussianQuantile α) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_gaussianQuantile_nhdsGT_zero
  refine (hF.comp ht).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
  have hcdf : 1 - cdf (gaussianReal 0 1) (-gaussianQuantile α) = α := by
    rw [cdf_gaussianReal_neg one_ne_zero, sub_sub_cancel, cdf_gaussianQuantile hα]
  simp only [Function.comp_apply, hcdf, gaussianIsoperimetric_of_mem_Ioo hα,
    gaussianPDFReal_neg]

/-- **Gaussian isoperimetric asymptotic** [O'Donnell, Proposition 5.27][ODonnell2014], as an
asymptotic equivalence: `U α ∼ α √(2 ln (1 / α))` as `α → 0⁺`. -/
theorem isEquivalent_gaussianIsoperimetric :
    gaussianIsoperimetric ~[𝓝[>] 0] fun α => α * √(2 * log (1 / α)) :=
  isEquivalent_of_tendsto_one tendsto_gaussianIsoperimetric_div

/-- `U α → 0` as `α → 0⁺`: the convention `U 0 = 0` is the continuous extension. It follows from
Proposition 5.27, since `α √(2 ln (1 / α)) = √(-2 α² ln α) → 0`. -/
theorem tendsto_gaussianIsoperimetric_nhdsGT_zero :
    Tendsto gaussianIsoperimetric (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun α : ℝ => √(2 * -(log α * α ^ (2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_log_mul_rpow_nhdsGT_zero two_pos).neg).const_mul 2).sqrt
  refine isEquivalent_gaussianIsoperimetric.tendsto_nhds_iff.2 (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [one_div, log_inv, rpow_two, show 2 * -(log α * α ^ 2) = 2 * -log α * α ^ 2 by ring,
    sqrt_mul' _ (sq_nonneg α), sqrt_sq hα.le, mul_comm]

/-- The slope of the Gaussian isoperimetric function is the negative quantile. -/
theorem hasDerivAt_gaussianIsoperimetric {α : ℝ} (hα : α ∈ Ioo 0 1) :
    HasDerivAt gaussianIsoperimetric (-gaussianQuantile α) α := by
  have h := (hasDerivAt_gaussianPDFReal_std (gaussianQuantile α)).comp α
    (hasDerivAt_gaussianQuantile hα)
  rw [mul_assoc,
    mul_inv_cancel₀ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne', mul_one] at h
  exact h.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hα.1 hα.2)
    fun _ hx => gaussianIsoperimetric_of_mem_Ioo hx)

/-- **Differential equation for the Gaussian isoperimetric function**
[O'Donnell, Exercise 5.43][ODonnell2014]. On `(0, 1)`, `U'' = -1/U`. -/
theorem hasDerivAt_deriv_gaussianIsoperimetric {α : ℝ} (hα : α ∈ Ioo 0 1) :
    HasDerivAt (deriv gaussianIsoperimetric) (-(gaussianIsoperimetric α)⁻¹) α := by
  rw [gaussianIsoperimetric_of_mem_Ioo hα]
  exact (hasDerivAt_gaussianQuantile hα).neg.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hα.1 hα.2) fun _ hx =>
      (hasDerivAt_gaussianIsoperimetric hx).deriv)

/-- The profile extends continuously to both endpoints of the unit interval. -/
theorem continuousOn_gaussianIsoperimetric : ContinuousOn gaussianIsoperimetric (Icc 0 1) := by
  have h0 : ContinuousWithinAt gaussianIsoperimetric (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, gaussianIsoperimetric_zero]
    exact tendsto_gaussianIsoperimetric_nhdsGT_zero
  intro α hα
  rcases hα.1.eq_or_lt with rfl | h
  · exact h0.mono Icc_subset_Ici_self
  rcases hα.2.eq_or_lt with rfl | h'
  · have h1 : ContinuousWithinAt gaussianIsoperimetric (Ici 0) (1 - 1) := by
      rwa [sub_self]
    have hs : ContinuousWithinAt (fun x : ℝ => 1 - x) (Icc 0 1) 1 :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hc := ContinuousWithinAt.comp (f := fun x : ℝ => 1 - x) h1 hs
      (fun _ hx => sub_nonneg.mpr hx.2)
    simpa only [Function.comp_def, gaussianIsoperimetric_one_sub] using hc
  exact (hasDerivAt_gaussianIsoperimetric ⟨h, h'⟩).continuousAt.continuousWithinAt

/-- **Strict concavity of the Gaussian isoperimetric function** on the closed
unit interval, strengthening [O'Donnell, Exercise 5.43][ODonnell2014]. -/
theorem strictConcaveOn_gaussianIsoperimetric : StrictConcaveOn ℝ (Icc 0 1)
    gaussianIsoperimetric := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc ..) continuousOn_gaussianIsoperimetric ?_
  rw [interior_Icc]
  intro x hx
  change deriv (deriv gaussianIsoperimetric) x < 0
  rw [(hasDerivAt_deriv_gaussianIsoperimetric hx).deriv]
  exact neg_neg_of_pos (inv_pos.mpr (gaussianIsoperimetric_pos hx))

end Cslib.ForMathlib.ProbabilityTheory
