/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallWeight
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.BooleanAnalysis.NoiseAffine
import CslibFrontier.Foundations.BooleanAnalysis.Peres
import CslibFrontier.Foundations.BooleanAnalysis.RegularStability
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Real.Sqrt

/-!
# Limiting noise stability of Hamming balls

The Hamming ball in [O'Donnell, Proposition 5.25][ODonnell2014] uses a strict upper
threshold. Its limiting mass is the upper tail `1 - Φ(t)`. The Gaussian quadrant
function is defined with lower tails. The upper quadrant identity follows from
`Cslib.ForMathlib.ProbabilityTheory.gaussianQuadrant_one_sub_cdf`, including at
correlations 1 and −1.

## Main results

* `Cslib.BitString.abs_noiseStability_strictHalfspace_sub_gaussianQuadrant_le`
  bounds the error by `48 √ε` for a unit vector with entries of magnitude ≤ `ε`.
  For `1024 ε ≤ 1`, multiplying the correlation by `1 - 1024 ε` moves it away
  from the singular endpoints. Peres's theorem controls the cost on the cube
  and the pointwise limit transfers it to Gaussians.
* `Cslib.BitString.tendstoUniformlyOn_noiseStability_hammingBall` strengthens
  [O'Donnell, Exercise 5.32][ODonnell2014] to uniform convergence.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open scoped BigOperators

namespace Cslib.BitString

local notation "Φ" => cdf (gaussianReal 0 1)

private theorem strict_halfspace_comparison {n : ℕ} {a : Fin n → ℝ} {ρ ε : ℝ}
    (hρ : |ρ| < 1) (ha : ∑ i, a i ^ 2 = 1)
    (hreg : ∀ i, |a i| ≤ ε) (t : ℝ) :
    let f (x : Fin n → Bool) := if t < ∑ i, signVal (x i) * a i then (1 : ℝ) else 0
    |noiseStability ρ f - gaussianQuadrant ρ (1 - Φ t) (1 - Φ t)| ≤
      488 * ε / √(1 - ρ ^ 2) := by
  intro f
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
  let U := Set.Ioi t ×ˢ Set.Ioi t
  have h := abs_correlatedSignSum_sub_gaussian_le hρ ha hreg
    (U := U) ((convex_Ioi _).prod (convex_Ioi _)) (measurableSet_Ioi.prod measurableSet_Ioi)
  have he (x y) : U.indicator (fun _ => (1 : ℝ)) (L x, L y) = f x * f y := by
    simp only [Set.indicator_apply, U, Set.mem_prod, Set.mem_Ioi, L, f]
    split_ifs <;> simp_all only [not_true_eq_false, and_self, mul_one, mul_zero,
      and_true, and_false]
  change |(𝔼 x, noiseOp ρ (fun y => U.indicator (fun _ => (1 : ℝ)) (L x, L y)) x) -
      (correlatedGaussian ρ).real U| ≤ _ at h
  simp_rw [he, noiseOp_const_mul] at h
  rw [Cslib.ForMathlib.ProbabilityTheory.gaussianQuadrant_one_sub_cdf]
  exact h

private theorem equal_weights_unit {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, ((√(n : ℝ))⁻¹) ^ 2 = 1 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
    sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']

private theorem tendsto_inv_sqrt_nat :
    Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

private theorem noiseStability_neg_one_threshold {n : ℕ}
    (L : (Fin n → Bool) → ℝ) (hL : ∀ x, L (fun i => !x i) = -L x) (t : ℝ) :
    let f := fun x => if t < L x then (1 : ℝ) else 0
    noiseStability (-1) f = max ((𝔼 x, f x) + (𝔼 x, f x) - 1) 0 := by
  intro f
  have hf (x) : noiseOp (-1) f x = f (fun i => !x i) := by
    rw [noiseOp, show (1 - (-1 : ℝ)) / 2 = 1 - 0 by norm_num,
      bernoulliAverage_one_sub, bernoulliAverage_zero]
    congr 1
  have he : (𝔼 x, f x) + (𝔼 x, f x) - 1 = 𝔼 x, (f x + f (fun i => !x i) - 1) := by
    rw [expect_sub_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_comp_not]
  simp only [noiseStability, hf, he]
  rcases le_or_gt 0 t with ht | ht
  · have hn : (𝔼 x, (f x + f (fun i => !x i) - 1)) ≤ 0 := by
      refine expect_le univ_nonempty fun x _ => ?_
      simp only [f, hL]
      split_ifs <;> linarith
    rw [max_eq_right hn]
    have hz (x) : f x * f (fun i => !x i) = 0 := by
      simp only [f, hL]
      split_ifs <;> linarith
    simp only [hz, expect_const_zero]
  · have hn : 0 ≤ 𝔼 x, (f x + f (fun i => !x i) - 1) := by
      refine expect_nonneg fun x _ => ?_
      simp only [f, hL]
      split_ifs <;> linarith
    rw [max_eq_left hn]
    exact expect_congr rfl fun x _ => by
      simp only [f, hL]
      split_ifs <;> linarith

private theorem tendsto_noiseStability_hammingBall {ρ : ℝ} (hρ : |ρ| ≤ 1) (t : ℝ) :
    Tendsto (fun n : ℕ => noiseStability ρ fun x : Fin n → Bool =>
      if t < (√n)⁻¹ * ∑ i, signVal (x i) then (1 : ℝ) else 0)
      atTop (𝓝 (gaussianQuadrant ρ (1 - Φ t) (1 - Φ t))) := by
  have hm := tendsto_expect_hammingBall t
  have h0 := sub_nonneg.mpr (cdf_le_one (gaussianReal 0 1) t)
  have h1 := sub_le_self 1 (cdf_nonneg (gaussianReal 0 1) t)
  rcases lt_or_eq_of_le hρ with hi | he
  · have h := (tendsto_inv_sqrt_nat.const_mul 488).div_const (√(1 - ρ ^ 2))
    rw [mul_zero, zero_div] at h
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [Real.dist_eq]
    simpa only [← mul_sum, mul_comm _ (√(n : ℝ))⁻¹] using
      strict_halfspace_comparison hi (equal_weights_unit hn)
        (fun _ => (abs_of_nonneg (by positivity : 0 ≤ (√(n : ℝ))⁻¹)).le) t
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with h | h <;> subst ρ
  · rw [gaussianQuadrant_one h0 h1 h0, min_self]
    refine hm.congr fun n => ?_
    rw [noiseStability_one]
    exact expect_congr rfl fun x _ => by split <;> norm_num
  · rw [gaussianQuadrant_neg_one h0 h1 h1]
    refine (((hm.add hm).sub_const 1).max tendsto_const_nhds).congr fun n => ?_
    exact (noiseStability_neg_one_threshold
      (fun x : Fin n → Bool => (√n)⁻¹ * ∑ i, signVal (x i))
      (fun x => by simp [sum_neg_distrib]) t).symm

/-! ### A comparison uniform in threshold and correlation -/

variable {n : ℕ} {a : Fin n → ℝ} {ε ρ r : ℝ}

private theorem stability_mul_sub_le (hρ : |ρ| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    |noiseStability ρ f - noiseStability (ρ * r) f| ≤
      noiseStability 1 f - noiseStability r f := by
  simp only [noiseStability_eq_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [one_pow, one_mul, mul_pow, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr hr')))]
  exact mul_le_of_le_one_left
    (sub_nonneg.mpr (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr hr')))
    (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hρ)

private theorem strict_halfspace_isPTF (a : Fin n → ℝ) (t : ℝ) :
    IsPTF 1 (fun x : Fin n → Bool => decide (t < ∑ i, signVal (x i) * a i)) := by
  let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
  have he : ∀ᶠ u in 𝓝[>] t, ∀ x, t < L x → u < L x := by
    refine eventually_all.mpr fun x => ?_
    by_cases h : t < L x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu _ using hu
    · exact Eventually.of_forall fun _ hx => (h hx).elim
  obtain ⟨u, hu, hu'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and he).exists
  have hl : L ∈ lowDegree ℝ (Fin n) 1 := by
    simpa only [L, mul_comm] using sum_mul_signVal_mem_lowDegree_one a
  refine isPTF_iff.mpr ⟨fun x => u - L x,
    fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree (sub_mem (const_mem_lowDegree 1 u) hl) hS,
    fun x => ?_⟩
  change 0 < signVal (decide (t < L x)) * (u - L x)
  by_cases h : t < L x
  · simp [h, hu' x h]
  · simp [h, (not_lt.mp h).trans_lt (show t < u from hu)]

private theorem halfspace_modulus (hρ : |ρ| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (a : Fin n → ℝ) (t : ℝ) :
    let f (x : Fin n → Bool) := if t < ∑ i, signVal (x i) * a i then (1 : ℝ) else 0
    |noiseStability ρ f - noiseStability (ρ * r) f| ≤ √(1 - r) / 2 := by
  intro f
  let g (x : Fin n → Bool) := decide (t < ∑ i, signVal (x i) * a i)
  have he (x) : signVal (g x) = 1 + (-2) * f x := by
    by_cases h : t < ∑ i, signVal (x i) * a i <;> norm_num [f, g, h]
  have hp := (strict_halfspace_isPTF a t).noiseSensitivity_le_sqrt_three_div_two_mul
    (show 0 ≤ (1 - r) / 2 by linarith) (by linarith)
  rw [noiseSensitivity_eq_noiseStability, show 1 - 2 * ((1 - r) / 2) = r by ring] at hp
  have hs : noiseStability 1 (fun x => signVal (g x)) = 1 := by
    rw [noiseStability_one]
    simp [sq, signVal_mul_self]
  change 1 / 2 - 1 / 2 * noiseStability r (fun x => signVal (g x)) ≤ _ at hp
  simp_rw [he, noiseStability_affine] at hp hs
  rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hp
  refine (stability_mul_sub_le hρ hr hr' f).trans ?_
  linarith [sqrt_le_sqrt (show 3 / 2 * ((1 - r) / 2) ≤ 1 - r by linarith)]

private theorem quadrant_modulus (hρ : |ρ| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (t : ℝ) :
    |gaussianQuadrant ρ (1 - Φ t) (1 - Φ t) -
      gaussianQuadrant (ρ * r) (1 - Φ t) (1 - Φ t)| ≤ √(1 - r) / 2 := by
  have h : |ρ * r| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left hr hρ).trans hr'
  apply le_of_tendsto ((tendsto_noiseStability_hammingBall hρ t).sub
    (tendsto_noiseStability_hammingBall h t)).abs
  exact Eventually.of_forall fun n => by
    simpa only [mul_comm _ (√(n : ℝ))⁻¹, ← mul_sum] using
      halfspace_modulus hρ hr hr' (fun _ : Fin n => (√(n : ℝ))⁻¹) t

/-- **Uniform Gaussian comparison for regular halfspaces**. The error is independent
of the threshold and correlation, including both singular correlations. For
equal weights this gives a uniform rate of `48 / n^(1/4)` for Exercise 5.32. -/
theorem abs_noiseStability_strictHalfspace_sub_gaussianQuadrant_le (hρ : |ρ| ≤ 1)
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) (t : ℝ) :
    let f (x : Fin n → Bool) := if t < ∑ i, signVal (x i) * a i then (1 : ℝ) else 0
    |noiseStability ρ f - gaussianQuadrant ρ (1 - Φ t) (1 - Φ t)| ≤ 48 * √ε := by
  intro f
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hnz : a i ≠ 0 := fun h => hi (by rw [h]; norm_num)
  have hε := (abs_pos.mpr hnz).trans_le (hreg i)
  by_cases hs : 1024 * ε ≤ 1
  · let r := 1 - 1024 * ε
    have hr : 0 ≤ r := sub_nonneg.mpr hs
    have hr' : r < 1 := sub_lt_self _ (by positivity)
    have hmul : |ρ * r| ≤ r := by
      rw [abs_mul, abs_of_nonneg hr]
      exact mul_le_of_le_one_left hr hρ
    have hd : 32 * √ε ≤ √(1 - (ρ * r) ^ 2) := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 32), ← sqrt_mul (sq_nonneg _)]
      refine sqrt_le_sqrt ?_
      have hh := pow_le_of_le_one (abs_nonneg _) (hmul.trans hr'.le) (by decide : (2 : ℕ) ≠ 0)
      rw [sq_abs] at hh
      unfold r at hmul
      linarith
    have hb : 488 * ε / √(1 - (ρ * r) ^ 2) ≤ 16 * √ε := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
      nlinarith [sq_sqrt hε.le]
    have hx : √(1 - r) = 32 * √ε := by
      rw [show 1 - r = 32 ^ 2 * ε by unfold r; ring, sqrt_mul (sq_nonneg _),
        sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    have h₁ := halfspace_modulus hρ hr hr'.le a t
    have h₂ := quadrant_modulus hρ hr hr'.le t
    rw [hx] at h₁ h₂
    have h₃ := (strict_halfspace_comparison (hmul.trans_lt hr') ha hreg t).trans hb
    rw [abs_sub_comm] at h₂
    exact (abs_sub_le _ (noiseStability (ρ * r) f) _).trans
      ((add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₃ h₂))).trans (by linarith))
  have h1 : 1 ≤ 48 * √ε := by nlinarith [sq_sqrt hε.le, sqrt_nonneg ε]
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h1
  · have hn : 0 ≤ noiseStability ρ f := by
      have hf (x) : 0 ≤ f x := by unfold f; split <;> simp
      exact expect_nonneg fun x _ =>
        mul_nonneg (hf x) (noiseOp_nonneg (abs_le.mp hρ).1 (abs_le.mp hρ).2 hf x)
    linarith [gaussianQuadrant_le_one ρ (1 - Φ t) (1 - Φ t)]
  · refine (sub_le_self _ (gaussianQuadrant_nonneg _ _ _)).trans
      ((noiseStability_le_expect_sq hρ f).trans ?_)
    exact expect_le univ_nonempty fun x _ => by unfold f; split <;> simp

/-- **Uniform limiting noise stability of Hamming balls**
[O'Donnell, Exercise 5.32][ODonnell2014]. Convergence holds simultaneously
over all correlations in `[-1,1]` and all real thresholds. -/
theorem tendstoUniformlyOn_noiseStability_hammingBall :
    TendstoUniformlyOn (fun (n : ℕ) (p : ℝ × ℝ) =>
      noiseStability p.1 fun x : Fin n → Bool =>
        if p.2 < (√n)⁻¹ * ∑ i, signVal (x i) then (1 : ℝ) else 0)
      (fun p => gaussianQuadrant p.1 (1 - Φ p.2) (1 - Φ p.2)) atTop {p | |p.1| ≤ 1} := by
  have h := tendsto_inv_sqrt_nat.sqrt.const_mul 48
  rw [sqrt_zero, mul_zero] at h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℕ)] with n hn hp p hρ
  rw [dist_comm, Real.dist_eq]
  refine lt_of_le_of_lt ?_ hn
  simpa only [← mul_sum, mul_comm _ (√(n : ℝ))⁻¹] using
    abs_noiseStability_strictHalfspace_sub_gaussianQuadrant_le hρ (equal_weights_unit hp)
      (fun _ => (abs_of_nonneg (by positivity : 0 ≤ (√(n : ℝ))⁻¹)).le) p.2

-- An error below 1/2 simultaneously at every correlation, including ±1.
private example (hρ : |ρ| ≤ 1) (t : ℝ) :
    |(noiseStability ρ fun x : Fin (128 ^ 4) → Bool =>
      if t < ∑ i, signVal (x i) * (1 / 16384) then (1 : ℝ) else 0) -
        gaussianQuadrant ρ (1 - Φ t) (1 - Φ t)| ≤ 3 / 8 := by
  have hu : ∑ _i : Fin (128 ^ 4), ((1 : ℝ) / 16384) ^ 2 = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine (abs_noiseStability_strictHalfspace_sub_gaussianQuadrant_le hρ hu
    (ε := 1 / 16384) (fun _ => by norm_num) t).trans_eq ?_
  rw [show (1 : ℝ) / 16384 = (1 / 128) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

end Cslib.BitString
