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
import CslibFrontier.Foundations.Probability.Reasonable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparing a Rademacher sum to a Gaussian of prescribed variance

When noise flips a random subset of the signs, the sum over those coordinates
has a random variance. Comparing to a fixed Gaussian scale separates the
Berry–Esseen cost from the fluctuation of this variance.

## Main results

* `rademacher_cdf_prescribed_scale` controls the half-line probability error.
* `rademacher_interval_prescribed_scale` treats arbitrary intervals.

## References

* For the application, see [R. O'Donnell, *Analysis of Boolean Functions*,
  Theorem 5.17, p. 121][ODonnell2014].
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

namespace Cslib.BitString

local notation "Φ" => cdf (gaussianReal 0 1)

private theorem cdf_shrink_nonneg {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : |Φ (k * x) - Φ x| ≤ 1 - k := by
  have he (y : ℝ) : gaussianErf (y / √2) = 2 * Φ y - 1 := by
    rw [gaussianErf_eq_two_mul_cdf_sub_one, mul_div_cancel₀ _ (by positivity : √2 ≠ 0)]
  have h := concaveOn_gaussianErf.2 (show x / √2 ∈ Set.Ici (0 : ℝ) from
    div_nonneg hx (by positivity)) (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hk
    (sub_nonneg.mpr hk') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, ← mul_div_assoc, he] at h
  rw [show gaussianErf 0 = 0 by simp [gaussianErf]] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (monotone_cdf _ (mul_le_of_le_one_left hx hk')))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) x))]

private theorem cdf_shrink {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (x : ℝ) : |Φ (k * x) - Φ x| ≤ 1 - k := by
  rcases le_total 0 x with h | h
  · exact cdf_shrink_nonneg hk hk' h
  have hneg := cdf_shrink_nonneg hk hk' (neg_nonneg.mpr h)
  rw [mul_neg, cdf_gaussianReal_neg one_ne_zero, cdf_gaussianReal_neg one_ne_zero,
    sub_sub_sub_cancel_left, abs_sub_comm] at hneg
  exact hneg

private theorem cdf_scale_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (t : ℝ) :
    |Φ (t / u) - Φ (t / v)| ≤ (v - u) / v := by
  have hv := hu.trans_le huv
  have h := cdf_shrink (div_nonneg hu.le hv.le) ((div_le_one hv).mpr huv) (t / u)
  rw [show u / v * (t / u) = t / v by field_simp, abs_sub_comm] at h
  rwa [sub_div, div_self hv.ne']

private theorem cdf_variance_le {u σ : ℝ} (hu : 0 < u) (hσ : 0 < σ) (t : ℝ) :
    |Φ (t / u) - Φ (t / σ)| ≤ |u ^ 2 - σ ^ 2| / σ ^ 2 := by
  have hd : |Φ (t / u) - Φ (t / σ)| ≤ |u - σ| / σ := by
    rcases le_total u σ with h | h
    · rw [abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h)]
      exact cdf_scale_le hu h t
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (cdf_scale_le hσ h t).trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) hσ h)
  refine hd.trans ?_
  rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hu hσ), sq, div_le_div_iff₀ hσ (by positivity)]
  nlinarith [mul_nonneg (abs_nonneg (u - σ)) (mul_pos hu hσ).le]

variable {n : ℕ} {a : Fin n → ℝ} {ε σ : ℝ}

private theorem rademacher_cdf_actual_scale (hreg : ∀ i, |a i| ≤ ε)
    {u : ℝ} (hu : 0 < u) (hv : ∑ i, a i ^ 2 = u ^ 2) (t : ℝ) :
    |(𝔼 x : Fin n → Bool, if ∑ i, signVal (x i) * a i ≤ t then (1 : ℝ) else 0) -
      Φ (t / u)| ≤ 30 * (ε / u) := by
  have hunit : ∑ i, (a i / u) ^ 2 = 1 := by
    simp only [div_pow, ← sum_div, hv, div_self (pow_ne_zero 2 hu.ne')]
  have hg := sum_abs_cube_le_of_sum_sq_eq_one hunit (τ := ε / u) fun i => by
    rw [abs_div, abs_of_pos hu]
    exact div_le_div_of_nonneg_right (hreg i) hu.le
  have h := (rademacher_berryEsseen_signed hunit (t / u)).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))
  simpa only [← mul_div_assoc, ← sum_div, div_le_div_iff_of_pos_right hu] using h

/-- **Rademacher comparison at a prescribed scale**. The target standard deviation
`σ` may differ from the actual one, which can even vanish. -/
theorem rademacher_cdf_prescribed_scale (hreg : ∀ i, |a i| ≤ ε) (hε : 0 ≤ ε)
    (hσ : 0 < σ) (t : ℝ) :
    |(𝔼 x : Fin n → Bool, if ∑ i, signVal (x i) * a i ≤ t then (1 : ℝ) else 0) -
      Φ (t / σ)| ≤ 60 * ε / σ + 2 * |(∑ i, a i ^ 2) - σ ^ 2| / σ ^ 2 := by
  let u := √(∑ i, a i ^ 2)
  have hv : ∑ i, a i ^ 2 = u ^ 2 := (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  rw [hv]
  by_cases h : σ / 2 ≤ u
  · have hu := lt_of_lt_of_le (by positivity : 0 < σ / 2) h
    refine (abs_sub_le _ (Φ (t / u)) _).trans (add_le_add ?_ ?_)
    · refine (rademacher_cdf_actual_scale hreg hu hv t).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hu hσ]
      nlinarith
    · refine (cdf_variance_le hu hσ t).trans ?_
      exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (u ^ 2 - σ ^ 2)]) (sq_nonneg _)
  have hbig : 1 ≤ 2 * |u ^ 2 - σ ^ 2| / σ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [neg_le_abs (u ^ 2 - σ ^ 2), show 0 ≤ u from sqrt_nonneg _]
  refine le_trans ?_ (hbig.trans (le_add_of_nonneg_left (by positivity)))
  rw [abs_le]
  constructor
  · have hz : 0 ≤ 𝔼 x : Fin n → Bool,
        if ∑ i, signVal (x i) * a i ≤ t then (1 : ℝ) else 0 :=
      expect_nonneg fun _ _ => by split <;> simp
    linarith [cdf_le_one (gaussianReal 0 1) (t / σ)]
  · refine (sub_le_self _ (cdf_nonneg _ _)).trans ?_
    exact expect_le univ_nonempty fun _ _ => by split <;> simp

/-- Comparison on every interval, regardless of endpoint conventions.
The actual variance of the sign sum may vanish. -/
theorem rademacher_interval_prescribed_scale (hreg : ∀ i, |a i| ≤ ε) (hε : 0 ≤ ε)
    (hσ : 0 < σ) {s : Set ℝ} (hs : s.OrdConnected) :
    |(𝔼 x : Fin n → Bool, s.indicator (1 : ℝ → ℝ) (∑ i, signVal (x i) * a i)) -
      ∫ z, s.indicator (1 : ℝ → ℝ) (σ * z) ∂gaussianReal 0 1| ≤
      2 * (60 * ε / σ + 2 * |(∑ i, a i ^ 2) - σ ^ 2| / σ ^ 2) := by
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
  let μ := (uniformOn (Set.univ : Set (Fin n → Bool))).map L
  let ν := (gaussianReal 0 1).map (fun z => σ * z)
  have hL : Measurable L := measurable_of_finite _
  have hσm : Measurable (fun z => σ * z) := by fun_prop
  have hm (s : Set ℝ) (h : MeasurableSet s) :
      μ.real s = 𝔼 x, s.indicator (1 : ℝ → ℝ) (L x) := by
    rw [← integral_indicator_one h, integral_map hL.aemeasurable
      ((measurable_one.indicator h).aestronglyMeasurable), integral_uniformOn_univ]
  have hn (s : Set ℝ) (h : MeasurableSet s) :
      ν.real s = ∫ z, s.indicator (1 : ℝ → ℝ) (σ * z) ∂gaussianReal 0 1 := by
    rw [← integral_indicator_one h, integral_map hσm.aemeasurable
      ((measurable_one.indicator h).aestronglyMeasurable)]
  rw [← hm s hs.measurableSet, ← hn s hs.measurableSet]
  refine Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_le_of_ordConnected (fun t => ?_) hs
  rw [cdf_eq_real, cdf_eq_real, hm _ measurableSet_Iic,
    map_measureReal_apply hσm measurableSet_Iic,
    show (fun z => σ * z) ⁻¹' Set.Iic t = Set.Iic (t / σ) by
      ext z; simp [le_div_iff₀ hσ, mul_comm σ], ← cdf_eq_real]
  simpa only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, L] using
    rademacher_cdf_prescribed_scale hreg hε hσ t

end Cslib.BitString
