/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.BooleanAnalysis.NoiseAffine
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Foundations.BooleanAnalysis.RademacherQuadrant
import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
import CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Fibers

/-!
# Noise stability of regular halfspaces

Condition on the Bernoulli mask of flipped coordinates. The unchanged and flipped
partial sums are independent. Their variance errors have the same magnitude, whose
mean is controlled by orthogonality under the biased product measure.

## Main results

* `Cslib.BitString.abs_correlatedSignSum_sub_gaussian_le` compares the joint law
  of the two sign sums on every measurable convex set.
* `Cslib.BitString.abs_noiseStability_halfspace_sub_gaussianQuadrant_le` compares
  the joint acceptance probability with the Gaussian quadrant at every threshold.
* `Cslib.BitString.abs_noiseStability_signRound_sub_arcsin_le` gives
  [O'Donnell, Theorem 5.17][ODonnell2014] even when the sign has nonzero mean.

## References

* For the application, see [R. O'Donnell, *Analysis of Boolean Functions*,
  Theorem 5.17, p. 121][ODonnell2014].
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

namespace Cslib.BitString

local notation "Φ" => cdf (gaussianReal 0 1)

variable {n : ℕ} {a : Fin n → ℝ} {ε p : ℝ}

private theorem biased_linear_second_moment (hp : 0 < p) (hp1 : p < 1) (c : Fin n → ℝ) :
    bernoulliAverage p (fun x : Fin n → Bool =>
      (∑ i, c i * biasedChi p {i} x) ^ 2) = ∑ i, c i ^ 2 := by
  have hm (i j : Fin n) (x : Fin n → Bool) :
      c i * biasedChi p {i} x * (c j * biasedChi p {j} x) =
      c i * c j * (biasedChi p {i} x * biasedChi p {j} x) := mul_mul_mul_comm ..
  simp only [sq, sum_mul, mul_sum, hm, bernoulliAverage_sum, bernoulliAverage_const_mul,
    bernoulliAverage_biasedChi_mul_biasedChi hp hp1, singleton_inj, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

/-- The variance of the squared mass selected by a random mask is
`p(1-p) ∑ aᵢ⁴`. The first absolute moment is at most `ε √(p(1-p))`. -/
private theorem bernoulliAverage_abs_selected_sq_sub_le (hp : 0 < p) (hp1 : p < 1)
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) (hε : 0 ≤ ε) :
    bernoulliAverage p (fun P : Fin n → Bool =>
      |(∑ i, if P i then a i ^ 2 else 0) - p|) ≤ ε * √(p * (1 - p)) := by
  let D (P : Fin n → Bool) := (∑ i, if P i then a i ^ 2 else 0) - p
  have he (P : Fin n → Bool) :
      D P = -(biasedStd p / 2) * ∑ i, a i ^ 2 * biasedChi p {i} P := by
    have h := biasedStd_ne_zero hp hp1
    unfold D
    conv_lhs => rhs; rw [← one_mul p, ← ha, sum_mul]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases hi : P i <;> simp [hi, biasedChi, biasedBasis] <;> field_simp
    ring
  have hc := bernoulliAverage_mul_sq_le hp.le hp1.le (fun P => |D P|) (fun _ => 1)
  simp only [mul_one, one_pow, bernoulliAverage_const, sq_abs] at hc
  have hv : bernoulliAverage p (fun P => D P ^ 2) ≤ (ε * √(p * (1 - p))) ^ 2 := by
    simp_rw [he, mul_pow, bernoulliAverage_const_mul, biased_linear_second_moment hp hp1]
    rw [neg_sq, div_pow, biasedStd_sq hp.le hp1.le, sq_sqrt (by nlinarith)]
    have h4 : ∑ i, (a i ^ 2) ^ 2 ≤ ε ^ 2 := by
      conv_rhs => rw [← mul_one (ε ^ 2), ← ha, mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [sq (a i ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hreg i).trans (le_abs_self _))) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ p * (1 - p) by nlinarith)]
  exact le_of_sq_le_sq (hc.trans hv) (by positivity)

private theorem split_mask (a : Fin n → ℝ) (P x y : Fin n → Bool) (F : ℝ → ℝ → ℝ) :
    let L := fun z : Fin n → Bool => ∑ i, signVal (z i) * a i
    let A := ∑ i, signVal (x i) * (if P i then 0 else a i)
    let B := ∑ i, signVal (y i) * (if P i then a i else 0)
    F (L (resample P x y)) (L (resample P x y + P)) = F (A + B) (A - B) := by
  intro L A B
  congr 1
  · unfold L A B
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases h : P i <;> simp [h]
  · unfold L A B
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change signVal (resample P x y i ^^ P i) * a i = _
    cases h : P i <;> simp [h]

/-- Comparison for two independent input sums before averaging over the mask.
The first slice costs one cdf error for a half-line or two for an interval.
The second costs two in either application. -/
private def PairComparison (n : ℕ) (u v ε c T : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : Fin n → ℝ, (∀ i, |a i| ≤ ε) → (∀ i, |b i| ≤ ε) →
    let A (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
    let B (y : Fin n → Bool) := ∑ i, signVal (y i) * b i
    |(𝔼 y, 𝔼 x, F (A x + B y) (A x - B y)) - T| ≤
      c * (60 * ε / u + 2 * |(∑ i, a i ^ 2) - u ^ 2| / u ^ 2) +
      2 * (60 * ε / v + 2 * |(∑ i, b i ^ 2) - v ^ 2| / v ^ 2)

private theorem mask_comparison {u v c T : ℝ} {F : ℝ → ℝ → ℝ}
    (huv : u ^ 2 + v ^ 2 = 1) (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε)
    (hε : 0 ≤ ε) (h : PairComparison n u v ε c T F) (P : Fin n → Bool) :
    let L := fun z : Fin n → Bool => ∑ i, signVal (z i) * a i
    |(𝔼 x, F (L x) (L (x + P))) - T| ≤
      (c * 60 * ε / u + 120 * ε / v) +
      (2 * c / u ^ 2 + 4 / v ^ 2) * |(∑ i, if P i then a i ^ 2 else 0) - v ^ 2| := by
  intro L
  rw [← expect_resample (fun x => F (L x) (L (x + P))) P, expect_comm]
  let b := fun i => if P i then a i else 0
  let d := fun i => if P i then 0 else a i
  have hb (i) : |b i| ≤ ε := by simp [b]; split <;> simp [hreg i, hε]
  have hd (i) : |d i| ≤ ε := by simp [d]; split <;> simp [hreg i, hε]
  have hvb : ∑ i, b i ^ 2 = ∑ i, if P i then a i ^ 2 else 0 :=
    sum_congr rfl fun i _ => by simp [b, ite_pow]
  have hvd : |(∑ i, d i ^ 2) - u ^ 2| = |(∑ i, b i ^ 2) - v ^ 2| := by
    have hsum : ∑ i, d i ^ 2 + ∑ i, b i ^ 2 = 1 := by
      rw [← sum_add_distrib, ← ha]
      exact sum_congr rfl fun i _ => by cases e : P i <;> simp [e, b, d]
    rw [show (∑ i, d i ^ 2) - u ^ 2 = -((∑ i, b i ^ 2) - v ^ 2) by linarith, abs_neg]
  have h' := h d b hd hb
  dsimp only at h'
  rw [hvd, hvb] at h'
  unfold L
  simp_rw [split_mask a P _ _ F]
  exact h'.trans_eq (by ring)

private theorem abs_bernoulliAverage_sub_le {F D : (Fin n → Bool) → ℝ}
    {A B L : ℝ} (hp : 0 < p) (hp1 : p < 1) (h : ∀ P, |F P - L| ≤ A + B * D P) :
    |bernoulliAverage p F - L| ≤ A + B * bernoulliAverage p D := by
  have h₁ := bernoulliAverage_mono hp.le hp1.le (f := fun P => F P - L)
    (g := fun P => A + B * D P) fun P => (abs_le.mp (h P)).2
  have h₂ := bernoulliAverage_mono hp.le hp1.le (f := fun P => L - F P)
    (g := fun P => A + B * D P) fun P => by linarith [(abs_le.mp (h P)).1]
  simp only [bernoulliAverage_sub, bernoulliAverage_const, bernoulliAverage_add,
    bernoulliAverage_const_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

private theorem stability_error_bound {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ^ 2 + v ^ 2 = 1) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hc' : c ≤ 2) :
    c * 60 * ε / u + 120 * ε / v + (2 * c / u ^ 2 + 4 / v ^ 2) * (ε * (u * v)) ≤
      (60 * c + 124) * ε / (u * v) := by
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hv1 : v ≤ 1 := by nlinarith [sq_nonneg u]
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ε * (60 * c * v + 120 * u + 2 * c * v ^ 2 + 4 * u ^ 2) := by field_simp; ring
    _ ≤ ε * (60 * c + 124) := mul_le_mul_of_nonneg_left (by
      linarith only [hu1, huv, mul_le_mul_of_nonneg_left hv1 hc,
        mul_le_mul_of_nonneg_right hc' (sq_nonneg v)]) hε
    _ = _ := mul_comm _ _

private theorem correlated_pair_comparison {u v c T : ℝ} {F : ℝ → ℝ → ℝ}
    (hu : 0 < u) (hv : 0 < v) (huv : u ^ 2 + v ^ 2 = 1) (ha : ∑ i, a i ^ 2 = 1)
    (hreg : ∀ i, |a i| ≤ ε) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hc' : c ≤ 2)
    (h : PairComparison n u v ε c T F) :
    let L := fun z : Fin n → Bool => ∑ i, signVal (z i) * a i
    |(𝔼 x, noiseOp (u ^ 2 - v ^ 2) (fun y => F (L x) (L y)) x) - T| ≤
      (60 * c + 124) * ε / (u * v) := by
  intro L
  have hp := sq_pos_of_pos hv
  have hp1 : v ^ 2 < 1 := by nlinarith
  have hs : √(v ^ 2 * (1 - v ^ 2)) = u * v := by
    rw [show 1 - v ^ 2 = u ^ 2 by linarith, sqrt_mul hp.le,
      sqrt_sq hu.le, sqrt_sq hv.le, mul_comm]
  have hd := bernoulliAverage_abs_selected_sq_sub_le hp hp1 ha hreg hε
  rw [hs] at hd
  simp only [noiseOp, show (1 - (u ^ 2 - v ^ 2)) / 2 = v ^ 2 by linarith,
    ← bernoulliAverage_expect_comm]
  refine (abs_bernoulliAverage_sub_le hp hp1
    (fun P => mask_comparison huv ha hreg hε h P)).trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity))).trans
    (stability_error_bound hu hv huv hε hc hc')

private theorem comparison_of_slices {ρ c : ℝ} {F : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    (hρ : |ρ| < 1) (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε)
    (hc : 0 ≤ c) (hc' : c ≤ 2)
    (h : ∀ {u v : ℝ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = 1 → 0 ≤ ε →
      PairComparison n u v ε c (T (u ^ 2 - v ^ 2)) F) :
    let L := fun z : Fin n → Bool => ∑ i, signVal (z i) * a i
    |(𝔼 x, noiseOp ρ (fun y => F (L x) (L y)) x) - T ρ| ≤
      (120 * c + 248) * ε / √(1 - ρ ^ 2) := by
  obtain ⟨i, _, _⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hε := (abs_nonneg _).trans (hreg i)
  have hu : 0 < (1 + ρ) / 2 := by linarith [(abs_lt.mp hρ).1]
  have hv : 0 < (1 - ρ) / 2 := by linarith [(abs_lt.mp hρ).2]
  have huv : √((1 + ρ) / 2) ^ 2 + √((1 - ρ) / 2) ^ 2 = 1 := by
    rw [sq_sqrt hu.le, sq_sqrt hv.le]; ring
  have hz := correlated_pair_comparison (sqrt_pos.mpr hu) (sqrt_pos.mpr hv)
    huv ha hreg hε hc hc' (h (sqrt_pos.mpr hu) (sqrt_pos.mpr hv) huv hε)
  rw [sq_sqrt hu.le, sq_sqrt hv.le, show (1 + ρ) / 2 - (1 - ρ) / 2 = ρ by ring,
    ← sqrt_mul hu.le, show (1 + ρ) / 2 * ((1 - ρ) / 2) = (1 - ρ ^ 2) / 2 ^ 2 by ring,
    sqrt_div' _ (by norm_num), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hz
  exact hz.trans_eq (by rw [div_div_eq_mul_div]; ring)

/-- A convex-set comparison for correlated regular sign sums, the specific
summands in [O'Donnell, Exercise 5.33][ODonnell2014]. The error uses the largest
weight and includes both signs of the correlation. -/
theorem abs_correlatedSignSum_sub_gaussian_le {ρ : ℝ} (hρ : |ρ| < 1)
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε)
    {U : Set (ℝ × ℝ)} (hc : Convex ℝ U) (hm : MeasurableSet U) :
    let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
    |(𝔼 x, noiseOp ρ (fun y => U.indicator (fun _ => (1 : ℝ)) (L x, L y)) x) -
        (correlatedGaussian ρ).real U| ≤ 488 * ε / √(1 - ρ ^ 2) := by
  refine (comparison_of_slices (F := fun x y => U.indicator 1 (x, y))
    (T := fun r => (correlatedGaussian r).real U) (c := 2)
    hρ ha hreg (by norm_num) le_rfl ?_).trans_eq (by norm_num)
  intro u v hu hv huv hε b d hb hd
  exact rademacher_convex_comparison hu hv huv hb hd hε hc hm

/-- **Regular halfspace noise stability**. The comparison with the Gaussian
quadrant is uniform in the threshold and includes all ties on the lower side. -/
theorem abs_noiseStability_halfspace_sub_gaussianQuadrant_le {ρ : ℝ} (hρ : |ρ| < 1)
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) (t : ℝ) :
    |noiseStability ρ (fun z : Fin n → Bool =>
        if ∑ i, signVal (z i) * a i ≤ t then (1 : ℝ) else 0) -
      gaussianQuadrant ρ (Φ t) (Φ t)| ≤ 368 * ε / √(1 - ρ ^ 2) := by
  let I (x : ℝ) := if x ≤ t then (1 : ℝ) else 0
  have h : ∀ {u v : ℝ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = 1 → 0 ≤ ε →
      PairComparison n u v ε 1 (gaussianQuadrant (u ^ 2 - v ^ 2) (Φ t) (Φ t))
        (fun x y => I x * I y) := by
    intro u v hu hv huv hε b d hb hd
    have he (x y : ℝ) : I (x + y) * I (x - y) = if x ≤ t - |y| then 1 else 0 := by
      simp only [I, abs_eq_max_neg]
      split_ifs <;> grind
    simp only [he, one_mul]
    exact rademacher_quadrant_comparison hu hv huv hb hd hε t
  have hb := comparison_of_slices (T := fun r => gaussianQuadrant r (Φ t) (Φ t))
    hρ ha hreg (c := 1) (by norm_num) (by norm_num) h
  simpa only [noiseStability, noiseOp, I, bernoulliAverage_const_mul,
    mul_one, show (120 : ℝ) + 248 = 368 by norm_num] using hb

/-- **Noise stability of regular origin-centered linear thresholds**
[O'Donnell, Theorem 5.17][ODonnell2014]. The sign at zero is positive. We allow ties
and do not need to assume that the threshold function has mean zero. -/
theorem abs_noiseStability_signRound_sub_arcsin_le {ρ : ℝ} (hρ : |ρ| < 1)
    (ha : ∑ i, a i ^ 2 = 1) (hreg : ∀ i, |a i| ≤ ε) :
    |noiseStability ρ (fun x : Fin n → Bool =>
        signVal (signRound (fun y => ∑ i, signVal (y i) * a i) x)) -
      2 / π * arcsin ρ| ≤ 1592 * ε / √(1 - ρ ^ 2) := by
  let b := fun i => -a i
  let f := fun x : Fin n → Bool =>
    if ∑ i, signVal (x i) * b i ≤ 0 then (1 : ℝ) else 0
  have hb : ∑ i, b i ^ 2 = 1 := by simpa only [b, neg_sq] using ha
  have hr (i) : |b i| ≤ ε := by simpa only [b, abs_neg] using hreg i
  have hm : |(𝔼 x, f x) - 1 / 2| ≤ 30 * ε := by
    simpa only [f, cdf_gaussianReal_zero_zero one_ne_zero, one_div] using
      (rademacher_berryEsseen_signed hb 0).trans
        (mul_le_mul_of_nonneg_left (sum_abs_cube_le_of_sum_sq_eq_one hb hr) (by norm_num))
  have he (x : Fin n → Bool) : signVal (signRound (fun y => ∑ i, signVal (y i) * a i) x) =
      -1 + 2 * f x := by
    simp only [signRound_apply, f, b, mul_neg, sum_neg_distrib, neg_nonpos]
    split_ifs with h
    · norm_num [not_lt.mpr h]
    · simp [not_le.mp h]
  have hs := abs_noiseStability_halfspace_sub_gaussianQuadrant_le hρ hb hr 0
  rw [cdf_gaussianReal_zero_zero one_ne_zero, ← one_div, gaussianQuadrant_half_half hρ.le,
    arccos_eq_pi_div_two_sub_arcsin] at hs
  have hid : 1 / 2 - (π / 2 - arcsin ρ) / (2 * π) =
      (1 + 2 / π * arcsin ρ) / 4 := by field_simp; ring
  rw [hid] at hs
  have hε := (abs_nonneg _).trans hm
  have hd : 0 < √(1 - ρ ^ 2) := sqrt_pos.mpr (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  have hl : 30 * ε ≤ 30 * (ε / √(1 - ρ ^ 2)) := by
    rw [← mul_div_assoc, le_div_iff₀ hd]
    exact mul_le_of_le_one_right hε (sqrt_le_one.mpr (by nlinarith))
  simp_rw [he]
  rw [noiseStability_affine]
  change |noiseStability ρ f - _| ≤ _ at hs
  rw [mul_div_assoc 368] at hs
  rw [mul_div_assoc 1592]
  rw [abs_le] at hm hs ⊢
  constructor <;> linarith

-- A nontrivial error bound at correlation 3/5. Use the constant-sum identity
-- before evaluating the cardinality, so no cube is enumerated.
private example :
    let a : Fin (2048 ^ 2) → ℝ := fun _ => 1 / 2048
    (∑ i, a i ^ 2) = 1 ∧ (∀ i, |a i| ≤ 1 / 2048) ∧
      1592 * (1 / 2048) / √(1 - (3 / 5) ^ 2) < 1 := by
  dsimp only
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 1 - ((3 : ℝ) / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  exact ⟨by norm_num, fun _ => by norm_num, by norm_num⟩

end Cslib.BitString
