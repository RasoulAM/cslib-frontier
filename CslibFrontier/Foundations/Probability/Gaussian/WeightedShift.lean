/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Weighted translations of Gaussian integrals

Differentiate the expected translated test along a segment. A directional
integration by parts puts the derivative on the Gaussian density and the weight,
so the final estimate depends only on the uniform bound on the test. The
derivative bound on the test is used only to justify differentiation.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {v : E} {g g' w w' : E → ℝ} {B L : ℝ}

/-- Weighted directional Gaussian integration by parts. Transfer the derivative
of `g` to the Gaussian density and the weight `w`. Only the products appearing
in the integration by parts need to be integrable. -/
theorem integral_lineDeriv_mul_stdGaussian
    (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hw : ∀ x, HasLineDerivAt ℝ w (w' x) x v)
    (hi : Integrable (fun x => g x * w x) (stdGaussian E))
    (hj : Integrable (fun x => g' x * w x) (stdGaussian E))
    (hk : Integrable (fun x => g x * w' x) (stdGaussian E))
    (hl : Integrable (fun x => g x * (w x * ⟪v, x⟫)) (stdGaussian E)) :
    (∫ x, g' x * w x ∂stdGaussian E) =
      ∫ x, g x * (w x * ⟪v, x⟫ - w' x) ∂stdGaussian E := by
  have hp (x) : HasLineDerivAt ℝ (fun y => g y * w y)
      (g' x * w x + g x * w' x) x v := by
    have h : HasDerivAt (fun a : ℝ => g (x + a • v)) (g' x) 0 := hd x
    have k : HasDerivAt (fun a : ℝ => w (x + a • v)) (w' x) 0 := hw x
    simpa only [HasLineDerivAt, zero_smul, add_zero] using! h.mul k
  have hs := integral_mul_inner_stdGaussian hp hi (hj.add hk)
    (by simpa only [mul_assoc] using hl)
  simp only [mul_assoc] at hs
  rw [integral_add hj hk] at hs
  simp_rw [mul_sub]
  rw [integral_sub hl hk]
  exact (sub_eq_of_eq_add hs).symm

/-- Translate a bounded test along a single direction under a weighted standard
Gaussian integral. Only derivatives along the translation direction are needed. -/
theorem abs_integral_sub_mul_stdGaussian_le (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ B) (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hl : ∀ x, ‖g' x‖ ≤ L) (hw : ∀ x, HasLineDerivAt ℝ w (w' x) x v)
    (hi : Integrable w (stdGaussian E)) (hj : Integrable w' (stdGaussian E))
    (hk : Integrable (fun x => w x * ⟪v, x⟫) (stdGaussian E)) :
    |∫ x, (g (x + v) - g x) * w x ∂stdGaussian E| ≤
      B * (∫ x, |w x * ⟪v, x⟫ - w' x| ∂stdGaussian E) := by
  let G := stdGaussian E
  let f (t : ℝ) (x : E) := g (x + t • v)
  let d (t : ℝ) (x : E) := g' (x + t • v)
  have hc (t) : Continuous (f t) := by unfold f; fun_prop
  have he (t : ℝ) (x : E) : HasLineDerivAt ℝ (f t) (d t x) x v := by
    simpa only [HasLineDerivAt, f, d, add_right_comm x (_ • v) (t • v)] using
      hd (x + t • v)
  have hm (t) : AEStronglyMeasurable (d t) G := by
    rw [show d t = fun x => lineDeriv ℝ (f t) x v from funext fun x => (he t x).lineDeriv.symm]
    exact aestronglyMeasurable_lineDeriv (hc t) G
  have hf (t) : Integrable (fun x => f t x * w x) G :=
    hi.bdd_mul (hc t).aestronglyMeasurable (.of_forall fun _ => hb _)
  have hD (t) : Integrable (fun x => d t x * w x) G :=
    hi.bdd_mul (hm t) (.of_forall fun _ => hl _)
  have hp (x : E) (t : ℝ) : HasDerivAt (fun a => f a x) (d t x) t := by
    have h : HasDerivAt (fun a : ℝ => g (x + t • v + a • v)) (d t x) (t - t) := by
      rw [sub_self]
      exact hd _
    have h' := HasDerivAt.scomp (h := fun x : ℝ => x - t) t h ((hasDerivAt_id' t).sub_const t)
    simpa [Function.comp_def, f, add_assoc, ← add_smul] using h'
  let p (t : ℝ) := ∫ x, f t x * w x ∂G
  let p' (t : ℝ) := ∫ x, d t x * w x ∂G
  have hdr (t) : HasDerivAt p (p' t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun x => L * ‖w x‖) (F := fun t x => f t x * w x)
      (F' := fun t x => d t x * w x) univ_mem (.of_forall fun a => (hf a).1)
      (hf t) (hD t).1 (.of_forall fun x a _ => ?_) (hi.norm.const_mul _)
      (.of_forall fun x a _ => (hp x a).mul_const _)).2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hl _) (norm_nonneg _)
  have hbound (t) : ‖p' t‖ ≤ B * (∫ x, |w x * ⟪v, x⟫ - w' x| ∂G) := by
    have h₁ := hj.bdd_mul (hc t).aestronglyMeasurable (.of_forall fun _ => hb _)
    have h₂ := hk.bdd_mul (hc t).aestronglyMeasurable (.of_forall fun _ => hb _)
    unfold p'
    rw [integral_lineDeriv_mul_stdGaussian (he t) hw (hf t) (hD t) h₁ h₂, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hk.sub hj).abs.const_mul B)
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (_ - _)]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hdr t).hasDerivWithinAt) (fun t _ => hbound t)
  have h₀ := hf 0
  have h₁ := hf 1
  simp only [p, f, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at h₀ h₁ h
  simp_rw [sub_mul]
  rw [integral_sub h₁ h₀]
  exact h

end Cslib.ForMathlib.ProbabilityTheory
