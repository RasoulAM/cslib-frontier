/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString.Rademacher
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Probability.BitString.Rademacher.Tail
import CslibFrontier.Foundations.Probability.Gaussian.MillsRatio
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Probability.BitString.Massart
import CslibFrontier.Foundations.Probability.Gaussian.InnerProductTail
import CslibFrontier.Probability.SubGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparing first moments by integration of distribution functions

The area between distribution functions controls the difference of positive-part
expectations. Truncating the integral leaves an excess above the cutoff for each law.
For centered laws twice the positive-part mean equals the first absolute moment.
This proves [O'Donnell, Exercise 5.31][ODonnell2014] via one-sided CDFs.

## Main results

* `Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_integral_le`: a uniform Berry–Esseen
  comparison up to any cutoff `T ≥ 0` with an exponentially small remainder.
* `Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_log`: error of order
  `ε √(log (1/ε))` for a regular unit vector.
* `Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_of_nonuniform`: linear error
  assuming the nonuniform Berry–Esseen estimate supplied in part (d).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 5.31, p. 137][ODonnell2014]
-/

public section

open MeasureTheory Set Real ProbabilityTheory Finset
open Cslib.ForMathlib.ProbabilityTheory
open scoped BigOperators

namespace Cslib.BitString

private theorem integral_step_cdf {T : ℝ} (hT : 0 ≤ T) (y : ℝ) :
    (∫ t in (0 : ℝ)..T, if y ≤ t then (1 : ℝ) else 0) =
      T - max y 0 + max (y - T) 0 := by
  change (∫ t in (0 : ℝ)..T, (Ici y).indicator (fun _ => (1 : ℝ)) t) = _
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ici,
    setIntegral_congr_set (Filter.EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm),
    Ioc_inter_Ioi, setIntegral_const, volume_real_Ioc, smul_eq_mul, mul_one]
  change max (T - max 0 y) 0 = _
  grind

private theorem integral_finite_cdf {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S : Ω → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, 𝔼 x, if S x ≤ t then (1 : ℝ) else 0) =
      T - (𝔼 x, max (S x) 0) + 𝔼 x, max (S x - T) 0 := by
  have hstep (x : Ω) : Monotone (fun t : ℝ => if S x ≤ t then (1 : ℝ) else 0) := by
    intro u v huv
    grind
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun x _ => (hstep x).intervalIntegrable)]
  simp_rw [integral_step_cdf hT]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem integral_gaussian_cdf (T : ℝ) :
    (∫ t in (0 : ℝ)..T, cdf (gaussianReal 0 1) t) =
      T - gaussianPDFReal 0 1 0 + (gaussianPDFReal 0 1 T - T * (1 - cdf (gaussianReal 0 1) T)) := by
  let F := fun t => t * cdf (gaussianReal 0 1) t + gaussianPDFReal 0 1 t
  have hd (t : ℝ) : HasDerivAt F (cdf (gaussianReal 0 1) t) t := by
    refine (((hasDerivAt_id' t).mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)).add
      (hasDerivAt_gaussianPDFReal_std t)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_cdf_gaussianReal 0 one_ne_zero).intervalIntegrable _ _)]
  unfold F
  ring

private theorem monotone_finite_cdf {Ω : Type*} [Fintype Ω] (S : Ω → ℝ) :
    Monotone (fun t => 𝔼 x, if S x ≤ t then (1 : ℝ) else 0) := by
  intro u v huv
  refine expect_le_expect fun x _ => ?_
  grind

/-- The integrated CDF discrepancy on a finite interval equals the difference of
clipped positive-part expectations, for a uniform finite law and a standard Gaussian. -/
private theorem integral_cdf_sub_finite_cdf {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S : Ω → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, cdf (gaussianReal 0 1) t -
      𝔼 x, if S x ≤ t then (1 : ℝ) else 0) =
      ((𝔼 x, max (S x) 0) - gaussianPDFReal 0 1 0) -
      ((𝔼 x, max (S x - T) 0) - ∫ z, max (z - T) 0 ∂gaussianReal 0 1) := by
  rw [intervalIntegral.integral_sub
    ((continuous_cdf_gaussianReal 0 one_ne_zero).intervalIntegrable _ _)
    (monotone_finite_cdf S).intervalIntegrable,
    integral_gaussian_cdf, integral_finite_cdf S hT, integral_max_sub_gaussianReal,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  ring

private theorem expect_excess_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {T : ℝ} (hT : 1 ≤ T) :
    (𝔼 x : ι → Bool, max ((∑ i, a i * signVal (x i)) - T) 0) ≤ exp (-(T ^ 2) / 2) := by
  have hp (y : ℝ) : max (y - T) 0 ≤ exp (-(T ^ 2)) * exp (T * y) := by
    rw [← exp_add]
    refine max_le ?_ (exp_pos _).le
    rcases le_total y T with h | h
    · exact (sub_nonpos.mpr h).trans (exp_pos _).le
    nlinarith [add_one_le_exp (-(T ^ 2) + T * y)]
  refine (expect_le_expect fun x _ => hp (∑ i, a i * signVal (x i))).trans ?_
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (expect_exp_mul_sum_mul_signVal_le a T)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add, ha]
  congr 1
  ring

private theorem gaussian_excess_le_exp {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, max (z - T) 0 ∂gaussianReal 0 1) ≤ exp (-(T ^ 2) / 2) := by
  rw [integral_max_sub_gaussianReal]
  refine (sub_le_self _ (mul_nonneg hT measureReal_nonneg)).trans ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_left (exp_pos _).le
    (inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [Real.two_le_pi])))

/-- An integrated CDF comparison up to a cutoff bounds the positive-part mean
error of a normalized Rademacher sum with a single exponential remainder. -/
private theorem abs_expect_max_sum_mul_signVal_sub_density_le {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {T : ℝ} (hT : 1 ≤ T)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(𝔼 x : ι → Bool, if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0) -
        cdf (gaussianReal 0 1) t| ≤ b t) :
    |(𝔼 x : ι → Bool, max (∑ i, a i * signVal (x i)) 0) - gaussianPDFReal 0 1 0| ≤
      (∫ t in (0 : ℝ)..T, b t) + exp (-(T ^ 2) / 2) := by
  let S (x : ι → Bool) := ∑ i, a i * signVal (x i)
  have ht := zero_le_one.trans hT
  have hd := ((continuous_cdf_gaussianReal 0 one_ne_zero).intervalIntegrable
    (0 : ℝ) T (μ := volume)).sub (monotone_finite_cdf S).intervalIntegrable
  have hint := (intervalIntegral.abs_integral_le_integral_abs (f := fun t =>
    cdf (gaussianReal 0 1) t - 𝔼 x, if S x ≤ t then (1 : ℝ) else 0) ht).trans
    (intervalIntegral.integral_mono_on ht hd.abs hb fun t ht' => by
      rw [abs_sub_comm]
      exact h t ht')
  rw [integral_cdf_sub_finite_cdf S ht] at hint
  have hs : 0 ≤ 𝔼 x, max (S x - T) 0 := expect_nonneg fun _ _ => le_max_right _ _
  have hg : 0 ≤ ∫ z, max (z - T) 0 ∂gaussianReal 0 1 :=
    integral_nonneg fun _ => le_max_right _ _
  have hu := expect_excess_le_exp ha hT
  have hv := gaussian_excess_le_exp ht
  unfold S at hint hs
  rw [abs_le] at hint ⊢
  constructor <;> linarith

-- Exercise 5.31(a), including t = 0, by the existing two-sided bounds.
private example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {t : ℝ} (ht : 0 ≤ t) :
    (dens ({x : ι → Bool | t ≤ |∑ i, a i * signVal (x i)|} : Finset _) : ℝ) ≤
        2 * exp (-(t ^ 2) / 2) ∧
      (gaussianReal 0 1).real {z | t ≤ |z|} ≤ 2 * exp (-(t ^ 2) / 2) := by
  constructor
  · simpa only [mul_one] using dens_abs_sum_mul_signVal_ge_le a one_pos ha.le ht
  · simpa only [NNReal.coe_one, mul_one] using
      (hasSubgaussianMGF_id_gaussianReal_zero 1).measure_abs_ge_le ht

private theorem abs_eq_twice_max_sub (x : ℝ) : |x| = 2 * max x 0 - x := by
  rw [abs_eq_max_neg]
  grind

private theorem abs_moment_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {T : ℝ} (hT : 1 ≤ T)
    {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 T)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |(𝔼 x : ι → Bool, if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0) -
        cdf (gaussianReal 0 1) t| ≤ b t) :
    |(𝔼 x : ι → Bool, |∑ i, a i * signVal (x i)|) - ∫ z, |z| ∂gaussianReal 0 1| ≤
      2 * ((∫ t in (0 : ℝ)..T, b t) + exp (-(T ^ 2) / 2)) := by
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hg := integral_max_sub_gaussianReal 0
  simp only [sub_zero, zero_mul] at hg
  conv_lhs =>
    arg 1
    simp only [abs_eq_twice_max_sub]
  rw [expect_sub_distrib, ← mul_expect, expect_sum_mul_signVal_eq_zero, sub_zero,
    integral_sub (hid.pos_part.const_mul _) hid, integral_const_mul, hg,
    integral_id_gaussianReal, sub_zero, ← mul_sub, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left
    (abs_expect_max_sum_mul_signVal_sub_density_le ha hT hb h) two_pos.le

variable {n : ℕ} {a : Fin n → ℝ} {ε : ℝ}

/-- **Tail-integral estimate** [O'Donnell, Exercise 5.31(b)][ODonnell2014].
For `T ≥ 1`, integrate the uniform Berry–Esseen estimate on the positive half of the
truncated interval. For `0 ≤ T < 1`, the second moments suffice. -/
theorem abs_expect_abs_sum_mul_signVal_sub_integral_le (ha : ∑ i, a i ^ 2 = 1)
    (hreg : ∀ i, |a i| ≤ ε) {T : ℝ} (hT : 0 ≤ T) :
    |(𝔼 x : Fin n → Bool, |∑ i, a i * signVal (x i)|) - ∫ z, |z| ∂gaussianReal 0 1| ≤
      2 * (30 * ε * T + exp (-(T ^ 2) / 2)) := by
  have hγ := sum_abs_cube_le_of_sum_sq_eq_one ha hreg
  obtain hsmall | hlarge := lt_or_ge T 1
  · have hε : 0 ≤ ε := le_trans (sum_nonneg fun _ _ => by positivity) hγ
    have hS : (𝔼 x : Fin n → Bool, |∑ i, a i * signVal (x i)|) ≤ 1 := by
      have haux (y : ℝ) : 2 * |y| ≤ y ^ 2 + 1 := by
        nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      have h := expect_le_expect (s := univ) fun (x : Fin n → Bool) _ =>
        haux (∑ i, a i * signVal (x i))
      rw [← mul_expect, expect_add_distrib, expect_sq_sum_mul_signVal, ha] at h
      simp at h
      linarith
    have h₀ : 0 ≤ 𝔼 x : Fin n → Bool, |∑ i, a i * signVal (x i)| :=
      expect_nonneg fun _ _ => abs_nonneg _
    rw [integral_abs_gaussianReal]
    have hG : √(2 / π) ≤ 1 := sqrt_le_one.mpr ((div_le_one pi_pos).mpr two_le_pi)
    refine le_trans (b := 1) (abs_sub_le_iff.mpr ⟨by linarith [sqrt_nonneg (2 / π)],
      by linarith⟩) ?_
    nlinarith [add_one_le_exp (-(T ^ 2) / 2), mul_nonneg hε hT]
  have hb (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) T) :
      |(𝔼 x : Fin n → Bool, if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0) -
        cdf (gaussianReal 0 1) t| ≤ 30 * ε := by
    simpa only [mul_comm (a _)] using (rademacher_berryEsseen_signed ha t).trans
      (mul_le_mul_of_nonneg_left hγ (by norm_num))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T] using
    abs_moment_comparison ha hlarge (b := fun _ => 30 * ε) intervalIntegrable_const hb

private theorem rademacher_third_moment_sum_pos (ha : ∑ i, a i ^ 2 = 1) :
    0 < ∑ i, |a i| ^ 3 := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hn : a i ≠ 0 := fun h => hne (by rw [h, zero_pow two_ne_zero])
  exact sum_pos' (fun _ _ => by positivity) ⟨i, hi, pow_pos (abs_pos.mpr hn) _⟩

/-- **Logarithmic loss** [O'Donnell, Exercise 5.31(c)][ODonnell2014].
Choosing the cutoff at `√(2 log(1/ε))` makes the exponential remainder equal to `ε`. -/
theorem abs_expect_abs_sum_mul_signVal_sub_sqrt_le_log (ha : ∑ i, a i ^ 2 = 1)
    (hreg : ∀ i, |a i| ≤ ε) (hsmall : ε ≤ exp (-1)) :
    |(𝔼 x : Fin n → Bool, |∑ i, a i * signVal (x i)|) - √(2 / π)| ≤
      2 * (30 * √2 + 1) * ε * √(log (1 / ε)) := by
  have hε := (rademacher_third_moment_sum_pos ha).trans_le
    (sum_abs_cube_le_of_sum_sq_eq_one ha hreg)
  have hl : 1 ≤ log (1 / ε) := by
    rw [one_div, log_inv]
    linarith [log_le_log hε hsmall, log_exp (-1)]
  have ht : 0 ≤ √(2 * log (1 / ε)) := sqrt_nonneg _
  have h := abs_expect_abs_sum_mul_signVal_sub_integral_le ha hreg ht
  rw [integral_abs_gaussianReal, sq_sqrt (by linarith),
    show -(2 * log (1 / ε)) / 2 = log ε by rw [one_div, log_inv]; ring,
    exp_log hε, sqrt_mul (by norm_num)] at h
  nlinarith [mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hl) hε.le]

private theorem integral_envelope {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => D / (1 + t) ^ 2) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, D / (1 + t) ^ 2) ≤ D := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc 0 T) : 0 < 1 + t := by
    rw [Set.uIcc_of_le hT] at ht
    exact add_pos_of_pos_of_nonneg one_pos ht.1
  have hc : ContinuousOn (fun t => D / (1 + t) ^ 2) (Set.uIcc (0 : ℝ) T) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hi := hc.intervalIntegrable (μ := volume)
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 T) :
      HasDerivAt (fun t => -D / (1 + t)) (D / (1 + t) ^ 2) t := by
    refine ((hasDerivAt_const t (-D)).div ((hasDerivAt_id' t).const_add 1)
      (hp t ht).ne').congr_deriv ?_
    ring
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, add_zero, div_one]
  linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) (by positivity : 0 ≤ 1 + T)]

open Filter Topology in
/-- **From nonuniform Berry–Esseen to linear error**
[O'Donnell, Exercise 5.31(d)][ODonnell2014]. Assumes the stated nonuniform CDF
estimate for the weighted sum. The integrable envelope removes the logarithmic loss. -/
theorem abs_expect_abs_sum_mul_signVal_sub_sqrt_le_of_nonuniform
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) {C : ℝ}
    (hbe : ∀ t : ℝ, 0 ≤ t →
      |(𝔼 x : Fin n → Bool, if ∑ i, a i * signVal (x i) ≤ t then (1 : ℝ) else 0) -
        cdf (gaussianReal 0 1) t| ≤ C * (∑ i, |a i| ^ 3) / (1 + |t| ^ 3)) :
    |(𝔼 x : Fin n → Bool, |∑ i, a i * signVal (x i)|) - √(2 / π)| ≤ 8 * C * ε := by
  have hγ := sum_abs_cube_le_of_sum_sq_eq_one ha hreg
  have hp := rademacher_third_moment_sum_pos ha
  have hε := hp.le.trans hγ
  have hC : 0 ≤ C := by
    refine nonneg_of_mul_nonneg_left ?_ hp
    simpa using (abs_nonneg _).trans (hbe 0 le_rfl)
  have hl : Tendsto (fun T : ℝ => 2 * (4 * C * ε + exp (-(T ^ 2) / 2))) atTop (𝓝 (8 * C * ε)) := by
    have hq : Tendsto (fun T : ℝ => -(T ^ 2) / 2) atTop atBot := by
      simpa only [div_neg, neg_div] using
        (tendsto_pow_atTop two_ne_zero).atTop_div_const_of_neg (by norm_num : (-2 : ℝ) < 0)
    rw [show 8 * C * ε = 2 * (4 * C * ε + 0) by ring]
    exact ((tendsto_exp_atBot.comp hq).const_add (4 * C * ε)).const_mul 2
  refine ge_of_tendsto hl (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  obtain ⟨hi, hb⟩ := integral_envelope (D := 4 * C * ε) (by positivity) (zero_le_one.trans hT)
  rw [← integral_abs_gaussianReal]
  refine (abs_moment_comparison ha hT hi ?_).trans (by gcongr)
  intro t ht
  have ht0 := ht.1
  refine (hbe t ht0).trans ?_
  rw [abs_of_nonneg ht0]
  have he : (1 + t) ^ 2 ≤ 4 * (1 + t ^ 3) := by
    nlinarith [sq_nonneg (t - 1), mul_nonneg ht0 (sq_nonneg (t - 1))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * ε * (4 * (1 + t ^ 3)) := by gcongr
    _ = _ := by ring

-- With 256 equal weights and C = 1, the assumed CDF error is at most 1/16,
-- and the derived bound 8Cε is 1/2. This evaluates the bounds only.
private example :
    let a : Fin 256 → ℝ := fun _ => 1 / 16
    (∑ i, a i ^ 2) = 1 ∧ (∀ i, |a i| ≤ 1 / 16) ∧
      (∀ t : ℝ, 1 * (∑ i, |a i| ^ 3) / (1 + |t| ^ 3) ≤ 1 / 16) ∧
      (8 : ℝ) * 1 * (1 / 16) = 1 / 2 := by
  dsimp only
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨by norm_num, fun _ => by norm_num, ?_, by norm_num⟩
  intro t
  rw [div_le_iff₀ (by positivity)]
  norm_num

end Cslib.BitString
