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
import CslibFrontier.Foundations.Probability.Gaussian.Standard

/-!
# Weighted translations of Gaussian integrals

A change of variables shifts the weight and Gaussian density together.
The fundamental theorem of calculus along each line then gives a formula
valid even for bounded tests with discontinuities.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {v : E} {g g' w w' : E → ℝ} {B : ℝ}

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_density_deriv {H K : E → ℝ}
    (hd : ∀ x, HasLineDerivAt ℝ H (-K x) x v) (y : E) (t : ℝ) :
    HasDerivAt (fun a : ℝ => H (y - a • v)) (K (y - t • v)) t := by
  have h : HasDerivAt (fun a : ℝ => H (y - t • v + a • v)) (-K (y - t • v)) (t - t) := by
    rw [sub_self]
    exact hd _
  have he (a : ℝ) : y - t • v + (t - a) • v = y - a • v := by rw [sub_smul]; abel
  simpa [Function.comp_def, he] using
    HasDerivAt.scomp (h := fun a : ℝ => t - a) t h ((hasDerivAt_id' t).const_sub t)

private theorem integral_shift_weight (g H : E → ℝ) (u : E) :
    (∫ y, g y * H (y - u)) = ∫ x, g (x + u) * H x := by
  rw [← integral_sub_right_eq_self (fun x => g (x + u) * H x) u]
  simp only [sub_add_cancel]

/-- Integrate the derivative of a translated density along the segment.
The shear preserves product measure, hence an integrable derivative on the
space is integrable on almost every segment. -/
private theorem volume_transport {H K : E → ℝ}
    (hd : ∀ x, HasLineDerivAt ℝ H (-K x) x v) (hi : Integrable H) (hj : Integrable K)
    (hg : AEStronglyMeasurable g) (hb : ∀ x, ‖g x‖ ≤ B) :
    (∫ y, g y * H (y - v)) - (∫ y, g y * H y) =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x, g (x + t • v) * K x := by
  let m := volume.restrict (Ioc (0 : ℝ) 1)
  have hs : MeasurePreserving (fun p : ℝ × E => (p.1, p.2 - p.1 • v))
      (m.prod volume) (m.prod volume) :=
    MeasurePreserving.skew_product (g := fun t y => y - t • v) (MeasurePreserving.id m)
      (by unfold Function.uncurry; fun_prop) (.of_forall fun t => map_sub_right_eq_self _ _)
  have hK : Integrable (fun p : ℝ × E => K (p.2 - p.1 • v)) (m.prod volume) :=
    hs.integrable_comp_of_integrable (hj.comp_snd m)
  have hp : Integrable (Function.uncurry fun (t : ℝ) (y : E) => g y * K (y - t • v))
      (m.prod volume) := hK.bdd_mul hg.comp_snd (.of_forall fun p => hb p.2)
  simp_rw [← integral_shift_weight g K]
  rw [integral_integral_swap hp, ← integral_sub ((hi.comp_sub_right v).bdd_mul hg
    (.of_forall hb)) (hi.bdd_mul hg (.of_forall hb))]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_prod_iff' hK.1).mp hK |>.1] with y hy
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => shift_density_deriv hd y t)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hy)
  rw [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, sub_zero] at h
  rw [integral_const_mul, h, mul_sub]

/-- A finite Gaussian translation is the integral along the translation
segment of the weighted directional integration by parts formula. The test
only needs to be bounded and almost everywhere measurable. -/
theorem integral_sub_mul_stdGaussian_eq (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, ‖g x‖ ≤ B) (hw : ∀ x, HasLineDerivAt ℝ w (w' x) x v)
    (hi : Integrable w (stdGaussian E))
    (hk : Integrable (fun x => w x * ⟪v, x⟫ - w' x) (stdGaussian E)) :
    (∫ x, (g (x + v) - g x) * w x ∂stdGaussian E) =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x, g (x + t • v) * (w x * ⟪v, x⟫ - w' x) ∂stdGaussian E := by
  let H (x : E) := stdGaussianDensity x * w x
  let K (x : E) := stdGaussianDensity x * (w x * ⟪v, x⟫ - w' x)
  have hd (x : E) : HasLineDerivAt ℝ H (-K x) x v := by
    have h : HasDerivAt (fun a : ℝ => stdGaussianDensity (x + a • v))
        (-(stdGaussianDensity x * ⟪v, x⟫)) 0 := hasLineDerivAt_stdGaussianDensity x v
    have k : HasDerivAt (fun a : ℝ => w (x + a • v)) (w' x) 0 := hw x
    unfold HasLineDerivAt H K
    refine (h.mul k).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hg' : AEStronglyMeasurable g := hg.mono_ac (by
    rw [stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))
  have hH : Integrable H := integrable_stdGaussian_iff.mp hi
  have h := volume_transport hd hH (integrable_stdGaussian_iff.mp hk) hg' hb
  rw [integral_shift_weight] at h
  have hgv : AEStronglyMeasurable (fun x => g (x + v)) := hg'.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume v).quasiMeasurePreserving
  rw [← integral_sub (hH.bdd_mul hgv (.of_forall fun x => hb (x + v)))
    (hH.bdd_mul hg' (.of_forall hb))] at h
  simp_rw [integral_stdGaussian_eq_integral_density_mul]
  simpa only [H, K, sub_mul, mul_sub, mul_left_comm (stdGaussianDensity _)] using h

/-- A translation estimate for bounded measurable tests under a weighted
Gaussian integral. Only the weight is differentiated. -/
theorem abs_integral_sub_mul_stdGaussian_le (hg : AEStronglyMeasurable g (stdGaussian E))
    (hb : ∀ x, ‖g x‖ ≤ B) (hw : ∀ x, HasLineDerivAt ℝ w (w' x) x v)
    (hi : Integrable w (stdGaussian E))
    (hk : Integrable (fun x => w x * ⟪v, x⟫ - w' x) (stdGaussian E)) :
    |∫ x, (g (x + v) - g x) * w x ∂stdGaussian E| ≤
      B * (∫ x, |w x * ⟪v, x⟫ - w' x| ∂stdGaussian E) := by
  rw [integral_sub_mul_stdGaussian_eq hg hb hw hi hk, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B *
    ∫ x, |w x * ⟪v, x⟫ - w' x| ∂stdGaussian E) (.of_forall fun t => ?_)).trans_eq ?_
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hk.abs.const_mul B) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (_ - _)]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
  · simp [Measure.real, Real.volume_Ioc]

end Cslib.ForMathlib.ProbabilityTheory
