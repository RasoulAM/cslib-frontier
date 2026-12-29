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
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.ProjectionMoments
import CslibFrontier.Foundations.Probability.Gaussian.WeightedShift
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Translation estimates for linear and centered quadratic Gaussian weights

The first two projection weights give bounds homogeneous in the direction
and linear in the shift, independent of the size of the test derivative.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {v : E} {g g' : E → ℝ} {B L : ℝ}

private theorem centered_memLp (u : E) :
    MemLp (fun x => ⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) 2 (stdGaussian E) := by
  refine MemLp.sub ?_ (memLp_const _)
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  have hm : MemLp (fun x => ⟪u, x⟫) (↑(4 : ℕ)) (stdGaussian E) :=
    (IsGaussian.memLp_id _ _ (by simp)).const_inner _
  simpa only [← pow_mul, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4),
    show 2 * 2 = 4 by rfl] using hm.integrable_norm_pow'

private theorem centered_moment (u : E) :
    (∫ x, (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ^ 2 ∂stdGaussian E) = 2 * ‖u‖ ^ 4 := by
  let G := stdGaussian E
  have hi : Integrable (fun x => ⟪u, x⟫ ^ 2) G :=
    (IsGaussian.memLp_two_id.const_inner u).integrable_sq
  have hj : Integrable (fun x => ⟪u, x⟫ ^ 4) G := by
    have hm := (centered_memLp u).add (memLp_const (‖u‖ ^ 2))
    simpa only [Pi.add_apply, sub_add_cancel, ← pow_mul, show 2 * 2 = 4 by rfl] using
      hm.integrable_sq
  have he (x : E) : (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ^ 2 =
      ⟪u, x⟫ ^ 4 - ⟪u, x⟫ ^ 2 * (2 * ‖u‖ ^ 2) + ‖u‖ ^ 4 := by ring
  simp_rw [he]
  rw [integral_add (show Integrable (fun x => ⟪u, x⟫ ^ 4 - ⟪u, x⟫ ^ 2 * (2 * ‖u‖ ^ 2)) G from
    hj.sub (hi.mul_const _)) (integrable_const _),
    integral_sub hj (hi.mul_const _), integral_mul_const,
    integral_inner_pow_stdGaussian u _,
    integral_inner_pow_stdGaussian u _, integral_pow_four_gaussianReal, integral_sq_gaussianReal,
    integral_const, probReal_univ, one_smul]
  ring

private theorem projection_mul_bound {w : E → ℝ} (hw : MemLp w 2 (stdGaussian E))
    {M : ℝ} (hm : 0 ≤ M) (hs : (∫ x, w x ^ 2 ∂stdGaussian E) ≤ M ^ 2) (v : E) :
    (∫ x, |w x * ⟪v, x⟫| ∂stdGaussian E) ≤ M * ‖v‖ := by
  have hv : MemLp (fun x => ⟪v, x⟫) 2 (stdGaussian E) := IsGaussian.memLp_two_id.const_inner _
  have h := MeasureTheory.sq_integral_mul_le (P := stdGaussian E)
    (f := fun x => |w x|) (g := fun x => |⟪v, x⟫|)
    (by simpa only [sq_abs] using hw.integrable_sq)
    (by simpa only [sq_abs] using hv.integrable_sq)
    (by simpa only [Pi.mul_apply, abs_mul] using (hw.integrable_mul hv).abs)
  simp only [sq_abs, ← abs_mul, integral_inner_pow_stdGaussian v 2,
    integral_sq_gaussianReal, mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

private theorem weight_bound {w w' : E → ℝ} {M C : ℝ} (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ B) (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hl : ∀ x, ‖g' x‖ ≤ L) (hw : ∀ x, HasLineDerivAt ℝ w (w' x) x v)
    (hi : MemLp w 2 (stdGaussian E)) (hj : Integrable w' (stdGaussian E))
    (hm : 0 ≤ M) (hs : (∫ x, w x ^ 2 ∂stdGaussian E) ≤ M ^ 2)
    (hc : (∫ x, |w' x| ∂stdGaussian E) ≤ C) :
    |∫ x, (g (x + v) - g x) * w x ∂stdGaussian E| ≤ B * (M * ‖v‖ + C) := by
  have hk : Integrable (fun x => w x * ⟪v, x⟫) (stdGaussian E) :=
    hi.integrable_mul (IsGaussian.memLp_two_id.const_inner v)
  refine (abs_integral_sub_mul_stdGaussian_le hg hb hd hl hw (hi.integrable one_le_two)
    hj hk).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hb 0)))
  refine le_trans ?_ (add_le_add (projection_mul_bound hi hm hs v) hc)
  rw [← integral_add hk.abs hj.abs]
  exact integral_mono (hk.sub hj).abs (hk.abs.add hj.abs) fun _ => abs_sub _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem line_inner (u v x : E) :
    HasDerivAt (fun t : ℝ => ⟪u, x + t • v⟫) ⟪u, v⟫ 0 := by
  exact (innerSL ℝ u).hasFDerivAt.hasLineDerivAt v

/-- Weighted translation with a linear projection of the Gaussian. -/
theorem abs_integral_sub_mul_inner_stdGaussian_le (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ B) (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hl : ∀ x, ‖g' x‖ ≤ L) (u : E) :
    |∫ x, (g (x + v) - g x) * ⟪u, x⟫ ∂stdGaussian E| ≤ 2 * B * ‖u‖ * ‖v‖ := by
  rw [show 2 * B * ‖u‖ * ‖v‖ = B * (‖u‖ * ‖v‖ + ‖u‖ * ‖v‖) by ring]
  refine weight_bound (w := fun x => ⟪u, x⟫) (w' := fun _ => ⟪u, v⟫) hg hb hd hl
    (line_inner u v) (IsGaussian.memLp_two_id.const_inner _) (integrable_const _)
    (norm_nonneg _) ?_ ?_
  · rw [integral_inner_pow_stdGaussian u _, integral_sq_gaussianReal, mul_one]
  · simpa using abs_real_inner_le_norm u v

/-- Weighted translation with the centered square of a Gaussian projection. -/
theorem abs_integral_sub_mul_centered_sq_stdGaussian_le (hg : Continuous g)
    (hb : ∀ x, ‖g x‖ ≤ B) (hd : ∀ x, HasLineDerivAt ℝ g (g' x) x v)
    (hl : ∀ x, ‖g' x‖ ≤ L) (u : E) :
    |∫ x, (g (x + v) - g x) * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E| ≤
      4 * B * ‖u‖ ^ 2 * ‖v‖ := by
  let w' (x : E) := 2 * ⟪u, x⟫ * ⟪u, v⟫
  have hj : Integrable w' (stdGaussian E) :=
    ((IsGaussian.integrable_id.const_inner u).const_mul 2).mul_const _
  rw [show 4 * B * ‖u‖ ^ 2 * ‖v‖ =
    B * (2 * ‖u‖ ^ 2 * ‖v‖ + 2 * ‖u‖ ^ 2 * ‖v‖) by ring]
  refine weight_bound hg hb hd hl ?_ (centered_memLp u) hj (by positivity) ?_ ?_
  · intro x
    simpa [HasLineDerivAt, w'] using! ((line_inner u v x).pow 2).sub_const (‖u‖ ^ 2)
  · rw [centered_moment]
    nlinarith [show 0 ≤ ‖u‖ ^ 4 by positivity]
  · simp only [w', abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [integral_mul_const, integral_const_mul, integral_abs_inner_stdGaussian,
      show 2 * ‖u‖ ^ 2 * ‖v‖ = 2 * (‖u‖ * 1) * (‖u‖ * ‖v‖) by ring]
    gcongr
    · exact Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
    · exact abs_real_inner_le_norm _ _

-- With the cosine test and a shift of 1/10, the quadratic estimate gives
-- a bound below one without using the oscillation of the test.
private example :
    |∫ x, (cos (x + 1 / 10) - cos x) * (x ^ 2 - 1) ∂stdGaussian ℝ| ≤ 2 / 5 := by
  have hd (x : ℝ) : HasLineDerivAt ℝ cos (-sin x * (1 / 10)) x (1 / 10) := by
    simpa only [HasLineDerivAt, smul_eq_mul, zero_mul, add_zero, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (1 / 10)).const_add x).cos
  have hb (x : ℝ) : ‖-sin x * (1 / 10)‖ ≤ 1 / 10 := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact mul_le_of_le_one_left (by norm_num) (abs_sin_le_one x)
  have h := abs_integral_sub_mul_centered_sq_stdGaussian_le continuous_cos
    (fun x => (Real.norm_eq_abs _).trans_le (abs_cos_le_one x)) hd hb 1
  simp only [Real.inner_apply, mul_one, one_mul, norm_one, one_pow] at h
  exact h.trans (by norm_num)

end Cslib.ForMathlib.ProbabilityTheory
