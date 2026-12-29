/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Foundations.BooleanAnalysis.RegularLinearForm
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.MillsRatio
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regular linear forms at positive thresholds

The right derivative of the expected maximum of a random variable and a threshold
is the cumulative distribution function. Starting from the mean absolute value
at zero only requires a uniform CDF estimate up to the desired threshold.

## Main results

* `Cslib.BitString.expect_max_sum_signVal_mul_le` bounds the expected maximum of a
  regular normalized sign sum and any nonnegative threshold.
-/

public section

namespace Cslib.BitString

open MeasureTheory ProbabilityTheory Real Finset Filter Set
open Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators Topology

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

private theorem hasDerivWithinAt_expect_max {Ω : Type*} [Fintype Ω] (L : Ω → ℝ) (t : ℝ) :
    HasDerivWithinAt (fun z => 𝔼 x, max (L x) z)
      (𝔼 x, if L x ≤ t then (1 : ℝ) else 0) (Ici t) t := by
  simp only [expect_eq_sum_div_card]
  apply HasDerivWithinAt.div_const
  refine HasDerivWithinAt.fun_sum fun x _ => ?_
  split
  next h =>
    exact (hasDerivWithinAt_id _ _).congr_of_mem
      (fun y hy => max_eq_right (h.trans hy)) (show t ∈ Ici t from le_rfl)
  next h =>
    refine (hasDerivAt_const t (L x)).hasDerivWithinAt.congr_of_eventuallyEq ?_
      (max_eq_left (le_of_not_ge h))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp h))] with z hz
    exact max_eq_left (le_of_lt hz)

private theorem gaussian_max_deriv (z c : ℝ) :
    HasDerivAt (fun t => φ t + t * Φ t + (2 + 30 * t) * c) (Φ z + 30 * c) z := by
  refine (((hasDerivAt_gaussianPDFReal_std z).add
    ((hasDerivAt_id' z).mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z))).add
      ((((hasDerivAt_id' z).const_mul 30).const_add 2).mul_const c)).congr_deriv ?_
  ring

variable {n : ℕ} {a : Fin n → ℝ} {ε : ℝ}

private theorem expect_max_zero_le (ha : ∑ i, a i ^ 2 = 1) (hr : ∀ i, |a i| ≤ ε) :
    (𝔼 x : Fin n → Bool, max (∑ i, signVal (x i) * a i) 0) ≤ φ 0 + 2 * ε := by
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
  have he : (𝔼 x, |L x|) = (𝔼 x, max (L x) 0) + 𝔼 x, max (L x) 0 := by
    conv_rhs =>
      lhs
      rw [← Fintype.expect_comp_not (fun x => max (L x) 0)]
    rw [← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    rw [show L (fun i => !x i) = -L x by simp [L, sum_neg_distrib]]
    rcases le_total 0 (L x) with h | h
    · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h), max_eq_left h, zero_add]
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h), max_eq_right h, add_zero]
  have hφ : √(2 / π) = 2 * φ 0 := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero,
      neg_zero, zero_div, exp_zero]
    rw [sqrt_div (by norm_num), sqrt_mul (by norm_num)]
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h := (abs_le.mp (abs_expect_abs_sum_signVal_mul_sub_sqrt_two_div_pi_le ha hr)).2
  rw [hφ, he] at h
  change (𝔼 x, max (L x) 0) ≤ _
  linarith

/-- A regular linear form compared with the Gaussian expected maximum at a
nonnegative threshold. The constant grows linearly in the threshold. -/
theorem expect_max_sum_signVal_mul_le (ha : ∑ i, a i ^ 2 = 1) (hr : ∀ i, |a i| ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 x : Fin n → Bool, max (∑ i, signVal (x i) * a i) t) ≤
      φ t + t * Φ t + (2 + 30 * t) * ε := by
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
  refine image_le_of_deriv_right_le_deriv_boundary ?_
    (fun z _ => hasDerivWithinAt_expect_max L z) ?_ ?_
    (fun z _ => (gaussian_max_deriv z ε).hasDerivWithinAt) ?_ ⟨ht, le_rfl⟩
  · simp only [expect_eq_sum_div_card]
    fun_prop
  · simpa [L] using expect_max_zero_le ha hr
  · exact (continuous_iff_continuousAt.mpr fun z =>
      (gaussian_max_deriv z ε).continuousAt).continuousOn
  · intro z _
    exact sub_le_iff_le_add'.mp (((abs_le.mp (rademacher_berryEsseen_signed ha z)).2).trans
      (mul_le_mul_of_nonneg_left (sum_abs_cube_le_of_sum_sq_eq_one ha hr) (by norm_num)))

end Cslib.BitString
