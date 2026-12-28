/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.RademacherResampling
import CslibFrontier.Foundations.Probability.Gaussian.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Absolute first moment of a regular linear form

`BitString.abs_expect_abs_sum_signVal_mul_sub_sqrt_two_div_pi_le` proves
[O'Donnell, Theorem 5.16][ODonnell2014]. For independent uniform signs and a unit vector of
weights bounded in magnitude by `ε`, the mean absolute value of the weighted sum differs from
`√(2/π)` by at most `4ε`.

We use the normal Stein equation for the absolute value. The odd extension of
`√(2/π) R(x) - 1` on the nonnegative half-line, where `R` is Mills's ratio, has a
`2`-Lipschitz derivative. After resampling one sign, the mean value theorem evaluates the
symmetric difference at a point within twice the size of the corresponding weight.
-/

public section

namespace Cslib.BitString

open Finset Real Set ProbabilityTheory
open Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators NNReal

private noncomputable def absStein (x : ℝ) : ℝ :=
  if 0 ≤ x then √(2 / π) * millsRatio x - 1 else 1 - √(2 / π) * millsRatio (-x)

private noncomputable def absSteinDeriv (x : ℝ) : ℝ :=
  √(2 / π) * (|x| * millsRatio |x| - 1)

private theorem absStein_zero : absStein 0 = 0 := by
  rw [absStein, ite_eq_left le_rfl, millsRatio, cdf_gaussianReal_zero_zero one_ne_zero,
    gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero, div_inv_eq_mul]
  rw [mul_left_comm, ← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = 4 by
    field_simp; ring]
  norm_num [show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]

private theorem hasDerivAt_absStein (x : ℝ) : HasDerivAt absStein (absSteinDeriv x) x := by
  have hp (hx : 0 ≤ x) : HasDerivWithinAt absStein (absSteinDeriv x) (Ici 0) x := by
    rw [absSteinDeriv, abs_of_nonneg hx]
    exact (((hasDerivAt_millsRatio x).const_mul √(2 / π)).sub_const 1).hasDerivWithinAt.congr_of_mem
      (fun y hy => ite_eq_left (mem_Ici.mp hy)) hx
  have hn (hx : x ≤ 0) : HasDerivWithinAt absStein (absSteinDeriv x) (Iic 0) x := by
    have h := (hasDerivAt_millsRatio (-x)).comp x (hasDerivAt_id' x).neg
    refine (((h.const_mul √(2 / π)).const_sub 1).hasDerivWithinAt.congr_of_mem
      (f₁ := absStein) ?_ hx).congr_deriv ?_
    · intro y hy
      rcases (mem_Iic.mp hy).eq_or_lt with rfl | hneg
      · have h0 := absStein_zero
        rw [absStein, ite_eq_left le_rfl] at h0
        simp only [Function.comp_apply, neg_zero, absStein_zero]
        linarith
      · exact ite_eq_right (not_le.mpr hneg)
    · rw [absSteinDeriv, abs_of_nonpos hx]
      ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hn hx.le).hasDerivAt (Iic_mem_nhds hx)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (hn le_rfl).union (hp le_rfl)
  · exact (hp hx.le).hasDerivAt (Ici_mem_nhds hx)

private theorem absStein_eq (x : ℝ) :
    absSteinDeriv x - x * absStein x = |x| - √(2 / π) := by
  rw [absSteinDeriv, absStein]
  split
  · rw [abs_of_nonneg ‹0 ≤ x›]
    ring
  · rw [abs_of_neg (not_le.mp ‹¬0 ≤ x›)]
    ring

private theorem absSteinDeriv_lip (x y : ℝ) :
    |absSteinDeriv x - absSteinDeriv y| ≤ 2 * |x - y| := by
  let g := fun t => t * millsRatio t
  let dg := fun t => (1 + t ^ 2) * millsRatio t - t
  have hg (t : ℝ) : HasDerivAt g (dg t) t := by
    refine ((hasDerivAt_id' t).mul (hasDerivAt_millsRatio t)).congr_deriv ?_
    dsimp [dg]
    ring
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := dg) (C := 2) (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => by
      obtain ⟨h₀, h₂⟩ := millsRatio_curvature_bounds (mem_Ici.mp ht)
      rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ dg t from h₀)])
    (mem_Ici.mpr (abs_nonneg y)) (mem_Ici.mpr (abs_nonneg x))
  simp only [Real.norm_eq_abs] at h
  have hc : √(2 / π) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr <| by
    rw [div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  rw [absSteinDeriv, absSteinDeriv, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans
    (h.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y) (by norm_num)))

private theorem absStein_symmetric_difference (u a : ℝ) (b : Bool) :
    |a ^ 2 * absSteinDeriv (u + signVal b * a) -
      a / 2 * (absStein (u + a) - absStein (u - a))| ≤ a ^ 2 * (4 * |a|) := by
  have hd (t : ℝ) : HasDerivAt (fun s => absStein (u + s * a))
      (absSteinDeriv (u + t * a) * a) t := by
    have hi : HasDerivAt (fun s => u + s * a) a t := by
      simpa using ((hasDerivAt_id' t).mul_const a).const_add u
    exact (hasDerivAt_absStein _).comp t hi
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _
    (by norm_num : (-1 : ℝ) < 1)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he
  rw [show a / 2 * (absStein (u + a) - absStein (u - a)) =
      a ^ 2 * absSteinDeriv (u + t * a) by
    have h := (eq_div_iff (by norm_num : (1 : ℝ) - -1 ≠ 0)).mp he
    rw [← h]
    ring, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (absSteinDeriv_lip _ _).trans ?_
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
  have h : |signVal b - t| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_signVal]; linarith [(abs_lt.mpr ht).le])
  nlinarith [abs_nonneg a]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem absStein_resampling_bound (a : ι → ℝ) (i : ι) :
    |a i ^ 2 * (𝔼 x : ι → Bool, absSteinDeriv (∑ j, signVal (x j) * a j)) -
      𝔼 x : ι → Bool, signVal (x i) * a i * absStein (∑ j, signVal (x j) * a j)| ≤
        a i ^ 2 * (4 * |a i|) := by
  rw [expect_signVal_mul_rademacher, mul_expect, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => ?_)
  rw [← add_sum_erase univ (fun j => signVal (x j) * a j) (mem_univ i), add_comm]
  exact absStein_symmetric_difference _ _ _

/-- **Absolute first moment of a regular linear form**
[O'Donnell, Theorem 5.16][ODonnell2014]. A sum of independent uniform signs with coefficients
of squared norm one and magnitude at most `ε` has mean absolute value within `4ε` of `√(2/π)`. -/
theorem abs_expect_abs_sum_signVal_mul_sub_sqrt_two_div_pi_le {a : ι → ℝ} {ε : ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hε : ∀ i, |a i| ≤ ε) :
    |(𝔼 x : ι → Bool, |∑ i, signVal (x i) * a i|) - √(2 / π)| ≤ 4 * ε := by
  let W (x : ι → Bool) := ∑ i, signVal (x i) * a i
  have he : (𝔼 x, |W x|) - √(2 / π) =
      (𝔼 x, absSteinDeriv (W x)) - 𝔼 x, W x * absStein (W x) := by
    rw [← expect_sub_distrib]
    simp_rw [absStein_eq, expect_sub_distrib, Fintype.expect_const]
  have hw : (𝔼 x, W x * absStein (W x)) =
      ∑ i, 𝔼 x, signVal (x i) * a i * absStein (W x) := by
    simp_rw [W, sum_mul, expect_sum_comm]
  change |(𝔼 x, |W x|) - √(2 / π)| ≤ _
  rw [he, hw, ← one_mul (𝔼 x, absSteinDeriv (W x)), ← ha, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a i ^ 2 * (4 * ε) := sum_le_sum fun i _ =>
      (absStein_resampling_bound a i).trans (by gcongr; exact hε i)
    _ = 4 * ε := by rw [← sum_mul, ha, one_mul]

end Cslib.BitString
