/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import CslibFrontier.Foundations.Probability.Gaussian.ProjectionShift
import CslibFrontier.Foundations.Probability.Gaussian.WeightedShift
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Derivatives of Gaussian averages of bounded tests

The finite translation formula expresses an increment as an integral of
linear projection weights. The linear translation estimate then controls
the first-order remainder by the square of the displacement.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {g : F → ℝ} {B : ℝ}

private theorem shift_remainder (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ B) (u : F) :
    ‖(∫ x, g (x + u) ∂stdGaussian F) - (∫ x, g x ∂stdGaussian F) -
      (∫ x, g x * ⟪u, x⟫ ∂stdGaussian F)‖ ≤
      2 * B * ‖u‖ * ‖u‖ := by
  let p (t : ℝ) (x : F) := g (x + t • u) * ⟪u, x⟫
  have hu : Integrable (fun x => ⟪u, x⟫) (stdGaussian F) := IsGaussian.integrable_id.const_inner u
  have hi (v : F) : Integrable (fun x => g (x + v)) (stdGaussian F) :=
    (integrable_const B).mono' (hg.comp (measurable_id.add_const v)).aestronglyMeasurable
      (.of_forall fun _ => hb _)
  have hj : Integrable g (stdGaussian F) :=
    (integrable_const B).mono' hg.aestronglyMeasurable (.of_forall hb)
  let m := volume.restrict (Ioc (0 : ℝ) 1)
  have hp : Integrable (Function.uncurry p) (m.prod (stdGaussian F)) := by
    exact (hu.comp_snd m).bdd_mul
      (show AEStronglyMeasurable (fun z : ℝ × F => g (z.2 + z.1 • u)) (m.prod (stdGaussian F)) from
        (hg.comp (measurable_snd.add (measurable_fst.smul measurable_const))).aestronglyMeasurable)
      (.of_forall fun _ => hb _)
  have hw (x : F) : HasLineDerivAt ℝ (fun _ => (1 : ℝ)) 0 x u := by
    exact hasDerivAt_const _ _
  have he := integral_sub_mul_stdGaussian_eq hg.aestronglyMeasurable hb hw
    (integrable_const _) (by simpa using hu)
  simp only [one_mul, mul_one, sub_zero, integral_sub (hi u) hj] at he
  have hc (c : ℝ) : (∫ _ in Ioc (0 : ℝ) 1, c) = c := by simp [Real.volume_real_Ioc]
  have hp' : IntegrableOn (fun t : ℝ => ∫ x, g (x + t • u) * ⟪u, x⟫ ∂stdGaussian F)
      (Ioc 0 1) := hp.integral_prod_left
  rw [he, ← hc (∫ x, g x * ⟪u, x⟫ ∂stdGaussian F), ← integral_sub hp'
    (integrable_const _)]
  refine (norm_integral_le_of_norm_le_const (C := 2 * B * ‖u‖ * ‖u‖) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := abs_integral_sub_mul_inner_stdGaussian_le (v := t • u)
      hg.aestronglyMeasurable hb u
    simp only [sub_mul, integral_sub (hu.bdd_mul (hi (t • u)).1 (.of_forall fun _ => hb _))
      (hu.bdd_mul hj.1 (.of_forall hb))] at h
    rw [Real.norm_eq_abs]
    have hB := (norm_nonneg _).trans (hb 0)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · simp [Real.volume_real_Ioc]

private theorem moment_apply (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ B) (u : F) :
    innerSL ℝ (∫ x, g x • x ∂stdGaussian F) u = ∫ x, g x * ⟪u, x⟫ ∂stdGaussian F := by
  have hi : Integrable (fun x => g x • x) (stdGaussian F) :=
    IsGaussian.integrable_id.bdd_smul B hg.aestronglyMeasurable (.of_forall hb)
  rw [innerSL_apply_apply, real_inner_comm, ← integral_inner hi]
  simp only [real_inner_smul_right]

/-- The derivative at zero of a Gaussian translation of a bounded measurable
test is its first vector moment. -/
theorem hasFDerivAt_integral_add_stdGaussian_zero (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ B) :
    HasFDerivAt (fun y => ∫ x, g (x + y) ∂stdGaussian F)
      (innerSL ℝ (∫ x, g x • x ∂stdGaussian F)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hB := (norm_nonneg _).trans (hb 0)
  filter_upwards [ball_mem_nhds (0 : F) (show 0 < c / (2 * B + 1) by positivity)] with u hu
  have hu' := (lt_div_iff₀ (by positivity)).mp (mem_ball_zero_iff.mp hu)
  simp only [zero_add, add_zero, moment_apply hg hb]
  exact (shift_remainder hg hb u).trans
    (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg u))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {T : F →L[ℝ] E} {h : E → ℝ}

/-- A surjective Gaussian smoothing is differentiable. In a lifted direction
its derivative is the first projection moment, independently of the lift. -/
theorem fderiv_integral_stdGaussian_apply (ht : Function.Surjective T)
    (hh : Measurable h) (hb : ∀ x, ‖h x‖ ≤ B) (a : E) :
    let f := fun z => ∫ x, h (T x + z) ∂stdGaussian F
    DifferentiableAt ℝ f a ∧ ∀ u, fderiv ℝ f a (T u) =
      ∫ x, h (T x + a) * ⟪u, x⟫ ∂stdGaussian F := by
  intro f
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective T.toLinearMap ht
  obtain ⟨S, hS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  have hTS (z) : T (S z) = z := DFunLike.congr_fun hS z
  let k (x : F) := h (T x + a)
  have hm : Measurable k := hh.comp (T.continuous.measurable.add_const a)
  have hk (x) : ‖k x‖ ≤ B := hb _
  let L := innerSL ℝ (∫ x, k x • x ∂stdGaussian F)
  have hd : HasFDerivAt (fun y => f (T y + a)) L 0 := by
    simpa only [k, f, map_add, add_assoc, L] using hasFDerivAt_integral_add_stdGaussian_zero hm hk
  have hf : HasFDerivAt f (L.comp S) a := by
    have hs : HasFDerivAt (fun z => S (z - a)) S a :=
      S.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
    have hd0 : HasFDerivAt (fun y => f (T y + a)) L (S (a - a)) := by simpa using hd
    have hc := hd0.comp a hs
    simpa only [Function.comp_def, hTS, sub_add_cancel] using hc
  refine ⟨hf.differentiableAt, fun u => ?_⟩
  have hfa : HasFDerivAt f (fderiv ℝ f a) (T 0 + a) := by
    simpa using hf.differentiableAt.hasFDerivAt
  have hT : HasFDerivAt (fun y => T y + a) T (0 : F) := T.hasFDerivAt.add_const a
  have hd' := hfa.comp 0 hT
  change (fderiv ℝ f a).comp T u = _
  rw [hd'.unique hd]
  exact moment_apply hm hk u

/-- For a map admitting lifts at cost `1/r`, the derivative of a Gaussian
average of a bounded measurable test is `2B/r²`-Lipschitz. -/
theorem norm_fderiv_integral_stdGaussian_sub_le {r : ℝ} (hr : 0 < r)
    (hl : ∀ z, ∃ y, T y = z ∧ r * ‖y‖ ≤ ‖z‖)
    (hh : Measurable h) (hb : ∀ x, ‖h x‖ ≤ B) (a b : E) :
    let f := fun z => ∫ x, h (T x + z) ∂stdGaussian F
    ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ 2 * B * ‖a - b‖ / r ^ 2 := by
  intro f
  have hB := (norm_nonneg _).trans (hb 0)
  have ht : Function.Surjective T := fun z => (hl z).imp fun _ hy => hy.1
  have hd := fun c => (fderiv_integral_stdGaussian_apply ht hh hb c).2
  obtain ⟨v, hv, hv'⟩ := hl (a - b)
  have he (x) : T (x + v) + b = T x + a := by rw [map_add, hv]; abel
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  obtain ⟨u, hu, hu'⟩ := hl z
  have hm (c : E) : Measurable (fun x => h (T x + c)) :=
    hh.comp (T.continuous.measurable.add_const c)
  have hi (c : E) :
      Integrable (fun x => h (T x + c) * ⟪u, x⟫) (stdGaussian F) :=
    (IsGaussian.integrable_id.const_inner u).bdd_mul
      (hm c).aestronglyMeasurable (.of_forall fun _ => hb _)
  have hs := abs_integral_sub_mul_inner_stdGaussian_le (v := v)
    (hm b).aestronglyMeasurable (fun _ => hb _) u
  simp only [he, sub_mul, integral_sub (hi a) (hi b)] at hs
  change ‖fderiv ℝ f a z - fderiv ℝ f b z‖ ≤ _
  unfold f
  rw [← hu, Real.norm_eq_abs, hd a, hd b]
  refine hs.trans ?_
  rw [hu, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hle := mul_le_mul hu' hv' (by positivity) (norm_nonneg _)
  convert mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * B by positivity) using 1 <;> ring

end Cslib.ForMathlib.ProbabilityTheory
