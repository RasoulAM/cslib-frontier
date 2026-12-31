/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.SphericalMeasure
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Distributions.Beta
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact coordinate marginal of the uniform measure on `S^{d - 1}`

For dimension `d ≥ 2`, establishes that the pushforward of the uniform spherical probability
measure `sphereMeasure d` on `S^{d - 1} ⊂ EuclideanSpace ℝ (Fin d)` along any unit-vector
projection `x ↦ ⟪x, e⟫` has the exact Beta-type Lebesgue density

$$
f_d(t) = \frac{\Gamma(d / 2)}{\sqrt{\pi}\,\Gamma((d - 1) / 2)} (1 - t^2)^{(d - 3) / 2}
  \mathbf{1}_{(-1, 1)}(t).
$$

The proof combines:
1. Moment uniqueness on `[-1, 1]` via Weierstrass polynomial approximation
   (`measure_eq_of_moments_eq_Icc`).
2. Exact even moments of `(1 - t^2)^{(d - 3) / 2}` via Mathlib's complex Beta integral
   (`sphericalMarginal_integral_pow_even`).
3. Gaussian polar factorization and radial even moments (`stdGaussian_polar_factor` and
   `stdGaussian_integral_norm_pow_even` from
   `CslibFrontier/Foundations/Probability/SphericalMeasure.lean`), 1D Gaussian even moments
   (`gaussianReal_integral_pow_even` from
   `CslibFrontier/Foundations/Probability/Gaussian/Moments.lean`), `stdGaussian_map_inner_unit`
   (`CslibFrontier/Foundations/Probability/Gaussian/Multivariate.lean`), and an internal
   directional polar-factorization step to match all moments of `(sphereMeasure d).map (⟪·, e⟫)`.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginalNorm`: normalizing constant
  `√π * Γ((d - 1) / 2) / Γ(d / 2)`.
* `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginalDensity`: Lebesgue density on `(-1, 1)`.
* `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginal`: exact coordinate marginal probability
  measure on `ℝ`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.measure_eq_of_moments_eq_Icc`: finite Borel measures
  supported on `[-1, 1]` are uniquely determined by their moments.
* `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginal_isProbabilityMeasure`:
  `sphericalMarginal d` is a probability measure for `d ≥ 2`.
* `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginal_integral_pow_even`,
  `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginal_integral_pow_odd`,
  `Cslib.ForMathlib.ProbabilityTheory.sphericalMarginal_integral_sq`: exact moments of
  `sphericalMarginal d` (in particular, variance `1 / d`).
* `Cslib.ForMathlib.ProbabilityTheory.sphereMeasure_map_inner`: for `d ≥ 2` and `‖e‖ = 1`,
  `(sphereMeasure d).map (fun x => ⟪x, e⟫) = sphericalMarginal d`.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public noncomputable section

namespace Cslib.ForMathlib.ProbabilityTheory

/-! ### Moment uniqueness on `[-1, 1]` -/

private theorem exists_poly_approx_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, |p.eval t - f t| < ε := by
  let fc : C(Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun t => f t.val, hf.comp_continuous continuous_subtypeVal (fun t => t.property)⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 fc ε hε
  refine ⟨p, fun t ht => ?_⟩
  have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc (-1 : ℝ) 1) - fc) ⟨t, ht⟩
  simpa [fc, Real.norm_eq_abs] using lt_of_le_of_lt h1 hp

private theorem integral_eq_of_moments_eq_Icc {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t, g t ∂μ = ∫ t, g t ∂ν := by
  have hae_μ : ∀ᵐ t ∂μ, t ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    exact hμ
  have hae_ν : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    exact hν
  have hint (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1)
      (h : ℝ → ℝ) (hh : Continuous h) : Integrable h ρ := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh.continuousOn (s := Icc (-1 : ℝ) 1))
    exact Integrable.of_bound hh.aestronglyMeasurable M (hρ.mono fun t ht => hM t ht)
  have hpoly (p : Polynomial ℝ) : ∫ t, p.eval t ∂μ = ∫ t, p.eval t ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hint μ hae_μ _ p.continuous) (hint μ hae_μ _ q.continuous),
        integral_add (hint ν hae_ν _ p.continuous) (hint ν hae_ν _ q.continuous), hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, integral_const_mul, hmom n]
  refine eq_of_forall_dist_le fun ε hε => ?_
  set K : ℝ := μ.real univ + ν.real univ + 1
  have hK : 0 < K := by positivity
  obtain ⟨p, hp⟩ := exists_poly_approx_Icc hg.continuousOn (div_pos hε hK)
  have hbound (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ t ∂ρ, t ∈ Icc (-1 : ℝ) 1) :
      |∫ t, g t ∂ρ - ∫ t, p.eval t ∂ρ| ≤ (ε / K) * ρ.real univ := by
    rw [← integral_sub (hint ρ hρ _ hg) (hint ρ hρ _ p.continuous), ← Real.norm_eq_abs]
    calc ‖∫ t, (g t - p.eval t) ∂ρ‖
        ≤ ∫ t, ‖g t - p.eval t‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t, (ε / K) ∂ρ :=
          integral_mono_ae ((hint ρ hρ _ hg).sub (hint ρ hρ _ p.continuous)).norm
            (integrable_const _) (hρ.mono fun t ht => by
              dsimp only
              rw [Real.norm_eq_abs, abs_sub_comm]
              exact (hp t ht).le)
      _ = (ε / K) * ρ.real univ := by
          rw [integral_const, smul_eq_mul]
          ring
  rw [Real.dist_eq]
  have htri : |∫ t, g t ∂μ - ∫ t, g t ∂ν| ≤
      |∫ t, g t ∂μ - ∫ t, p.eval t ∂μ| + |∫ t, g t ∂ν - ∫ t, p.eval t ∂ν| := by
    rw [hpoly p]
    have := abs_sub_le (∫ t, g t ∂μ) (∫ t, p.eval t ∂ν) (∫ t, g t ∂ν)
    rwa [abs_sub_comm (∫ t, p.eval t ∂ν)] at this
  have hsum : (ε / K) * μ.real univ + (ε / K) * ν.real univ ≤ ε := by
    have hleK : μ.real univ + ν.real univ ≤ K := by
      dsimp [K]
      linarith
    calc (ε / K) * μ.real univ + (ε / K) * ν.real univ
        = (ε / K) * (μ.real univ + ν.real univ) := by ring
      _ ≤ (ε / K) * K := mul_le_mul_of_nonneg_left hleK (div_nonneg hε.le hK.le)
      _ = ε := div_mul_cancel₀ ε hK.ne'
  linarith [hbound μ hae_μ, hbound ν hae_ν]

/-- Any two finite Borel measures on `ℝ` supported on `[-1, 1]` with identical moments are equal. -/
theorem measure_eq_of_moments_eq_Icc {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Icc (-1 : ℝ) 1)ᶜ = 0) (hν : ν (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ t, t ^ n ∂μ = ∫ t, t ^ n ∂ν) :
    μ = ν :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    integral_eq_of_moments_eq_Icc hμ hν hmom f.continuous

/-! ### Beta integrals and the coordinate marginal measure -/

private theorem lintegral_real_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (u - 1) * (1 - x) ^ (v - 1)) =
      ENNReal.ofReal (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) := by
  have hb_pos : 0 < ProbabilityTheory.beta u v := ProbabilityTheory.beta_pos hu hv
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hu hv
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have hfactor :
      ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 / ProbabilityTheory.beta u v * x ^ (u - 1) * (1 - x) ^ (v - 1)) =
      ENNReal.ofReal (1 / ProbabilityTheory.beta u v) *
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (u - 1) * (1 - x) ^ (v - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr hb_pos.le), mul_assoc]
  rw [hfactor] at h1
  have hmul := congrArg (ENNReal.ofReal (ProbabilityTheory.beta u v) * ·) h1
  rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hb_pos.le,
    mul_one_div_cancel hb_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
  rw [hmul, ProbabilityTheory.beta]

private theorem lintegral_even_pow_mul_one_sub_sq_rpow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (t ^ (2 * m) * (1 - t ^ 2) ^ (a - 1)) =
      ENNReal.ofReal (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma a /
        Real.Gamma ((m : ℝ) + 1 / 2 + a)) := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (2 * m) * (1 - t ^ 2) ^ (a - 1))
  have hpos_half : 2 * ∫⁻ t in Ioo (0 : ℝ) 1, g t =
      ENNReal.ofReal (Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma a /
        Real.Gamma ((m : ℝ) + 1 / 2 + a)) := by
    rw [← lintegral_real_beta (show (0 : ℝ) < (m : ℝ) + 1 / 2 by positivity) ha]
    have himg : (fun t : ℝ => t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨√x, ⟨Real.sqrt_pos.mpr hx0,
          (Real.sqrt_lt_sqrt hx0.le hx1).trans_eq Real.sqrt_one⟩, Real.sq_sqrt hx0.le⟩
    conv_rhs => rw [← himg]
    have hg_meas : Measurable g := by
      dsimp only [g]
      fun_prop
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (f' := fun t => 2 * t)
      (fun t _ => (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring))
      (fun t₁ ht₁ t₂ ht₂ heq => by nlinarith [ht₁.1, ht₂.1]),
      ← lintegral_const_mul _ hg_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ht.1
    rw [abs_of_pos (by linarith : 0 < 2 * t), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    have hmul_exp : ((2 : ℕ) : ℝ) * ((m : ℝ) + 1 / 2 - 1) = 2 * (m : ℝ) - 1 := by
      push_cast
      ring
    have hadd_exp : (1 : ℝ) + (2 * (m : ℝ) - 1) = ((2 * m : ℕ) : ℝ) := by
      push_cast
      ring
    have hrpow : t * (t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) = t ^ (2 * m) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, hmul_exp]
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, hadd_exp, Real.rpow_natCast]
    calc 2 * (t ^ (2 * m) * (1 - t ^ 2) ^ (a - 1))
        = 2 * ((t * (t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1)) * (1 - t ^ 2) ^ (a - 1)) := by rw [hrpow]
      _ = 2 * t * ((t ^ 2) ^ ((m : ℝ) + 1 / 2 - 1) * (1 - t ^ 2) ^ (a - 1)) := by ring
  have hneg_half : ∫⁻ t in Ioo (-1 : ℝ) 0, g t = ∫⁻ t in Ioo (0 : ℝ) 1, g t := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
      ext t
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioo 0 1), hpre]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    dsimp only [g]
    have hev : (-t) ^ (2 * m) = t ^ (2 * m) := by rw [pow_mul, pow_mul, neg_sq]
    rw [hev, neg_sq]
  have hsplit : Ioo (-1 : ℝ) 1 = (Ioo (-1 : ℝ) 0 ∪ {0}) ∪ Ioo (0 : ℝ) 1 := by
    ext t
    simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj1 : Disjoint (Ioo (-1 : ℝ) 0 ∪ {0}) (Ioo (0 : ℝ) 1) := by
    rw [Set.disjoint_left]
    rintro t (⟨_, ht⟩ | rfl) ⟨ht0, _⟩ <;> linarith
  have hdisj2 : Disjoint (Ioo (-1 : ℝ) 0) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]
    rintro t ⟨_, ht⟩ rfl
    linarith
  change ∫⁻ t in Ioo (-1 : ℝ) 1, g t = _
  rw [hsplit, lintegral_union measurableSet_Ioo hdisj1,
    lintegral_union (measurableSet_singleton 0) hdisj2,
    setLIntegral_measure_zero _ _ (measure_singleton 0), add_zero, hneg_half, ← two_mul, hpos_half]

/-- Normalizing constant `√π * Γ((d - 1) / 2) / Γ(d / 2)` of the `S^{d - 1}` coordinate
marginal (`d ≥ 2`). -/
def sphericalMarginalNorm (d : ℕ) : ℝ :=
  √Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2)

/-- Defining formula for `sphericalMarginalNorm`. -/
theorem sphericalMarginalNorm_def (d : ℕ) :
    sphericalMarginalNorm d =
      √Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [sphericalMarginalNorm]

/-- For `d ≥ 2`, `sphericalMarginalNorm d > 0`. -/
theorem sphericalMarginalNorm_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sphericalMarginalNorm d := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [sphericalMarginalNorm_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- Lebesgue density of the `S^{d - 1}` coordinate marginal on `(-1, 1)` (`d ≥ 2`). -/
def sphericalMarginalDensity (d : ℕ) (t : ℝ) : ℝ :=
  (Ioo (-1 : ℝ) 1).indicator
    (fun s => (sphericalMarginalNorm d)⁻¹ * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) t

/-- Defining formula for `sphericalMarginalDensity`. -/
theorem sphericalMarginalDensity_def (d : ℕ) (t : ℝ) :
    sphericalMarginalDensity d t =
      (Ioo (-1 : ℝ) 1).indicator
        (fun s => (sphericalMarginalNorm d)⁻¹ * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) t := by
  rw [sphericalMarginalDensity]

/-- Exact one-dimensional coordinate marginal measure of `S^{d - 1}` on `ℝ` (`d ≥ 2`). -/
def sphericalMarginal (d : ℕ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (sphericalMarginalDensity d t))

/-- Defining formula for `sphericalMarginal`. -/
theorem sphericalMarginal_def (d : ℕ) :
    sphericalMarginal d =
      volume.withDensity (fun t => ENNReal.ofReal (sphericalMarginalDensity d t)) := by
  rw [sphericalMarginal]

/-- `sphericalMarginalDensity d` is measurable for all `d`. -/
theorem sphericalMarginalDensity_measurable (d : ℕ) : Measurable (sphericalMarginalDensity d) := by
  have heq : sphericalMarginalDensity d = (Ioo (-1 : ℝ) 1).indicator
      (fun s => (sphericalMarginalNorm d)⁻¹ * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
    funext fun t => sphericalMarginalDensity_def d t
  rw [heq]
  exact (by fun_prop : Measurable fun s : ℝ =>
    (sphericalMarginalNorm d)⁻¹ * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)).indicator measurableSet_Ioo

/-- `sphericalMarginalDensity d` is nonnegative everywhere. -/
theorem sphericalMarginalDensity_nonneg (d : ℕ) (t : ℝ) : 0 ≤ sphericalMarginalDensity d t := by
  rw [sphericalMarginalDensity_def]
  rcases lt_or_ge d 2 with hd | hd
  · rcases d with _ | _ | d
    · simp [sphericalMarginalNorm_def, Real.Gamma_zero]
    · simp [sphericalMarginalNorm_def, Real.Gamma_zero]
    · omega
  · by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem ht]
      exact mul_nonneg (inv_nonneg.mpr (sphericalMarginalNorm_pos hd).le)
        (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    · rw [indicator_of_notMem ht]

/-- For `d ≥ 2`, `sphericalMarginal d` is a probability measure on `ℝ`. -/
theorem sphericalMarginal_isProbabilityMeasure {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (sphericalMarginal d) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hZ : 0 < sphericalMarginalNorm d := sphericalMarginalNorm_pos hd
  refine ⟨?_⟩
  rw [sphericalMarginal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hind : (fun t : ℝ => ENNReal.ofReal (sphericalMarginalDensity d t)) =
      (Ioo (-1 : ℝ) 1).indicator (fun t => ENNReal.ofReal (sphericalMarginalNorm d)⁻¹ *
        ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
    ext t
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [sphericalMarginalDensity_def, indicator_of_mem ht]
      exact ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)
    · simp [sphericalMarginalDensity_def, indicator_of_notMem ht]
  rw [hind, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop)]
  have h := lintegral_even_pow_mul_one_sub_sq_rpow (a := ((d : ℝ) - 1) / 2) (by linarith) 0
  have hsum0 : ((0 : ℕ) : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 := by
    push_cast
    ring
  rw [show ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 by ring, hsum0] at h
  simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, Real.Gamma_one_half_eq] at h
  rw [h, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ← sphericalMarginalNorm_def,
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- `sphericalMarginal d` assigns zero measure to `(Icc (-1) 1)ᶜ`. -/
theorem sphericalMarginal_compl_Icc (d : ℕ) : sphericalMarginal d (Icc (-1 : ℝ) 1)ᶜ = 0 := by
  refine measure_mono_null (compl_subset_compl.mpr Ioo_subset_Icc_self) ?_
  rw [sphericalMarginal_def, withDensity_apply _ measurableSet_Ioo.compl]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioo.compl]
  · exact lintegral_zero
  · intro t ht
    simp [sphericalMarginalDensity_def, indicator_of_notMem ht]

/-- Bochner integral against `sphericalMarginal d` as a weighted integral on `Ioo (-1) 1`. -/
theorem sphericalMarginal_integral_eq (d : ℕ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(sphericalMarginal d) =
      (sphericalMarginalNorm d)⁻¹ *
        ∫ t in Ioo (-1 : ℝ) 1, f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  rw [sphericalMarginal_def, integral_withDensity_eq_integral_toReal_smul
    (sphericalMarginalDensity_measurable d).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ => (ENNReal.ofReal (sphericalMarginalDensity d t)).toReal • f t) =
      (Ioo (-1 : ℝ) 1).indicator
        (fun t => (sphericalMarginalNorm d)⁻¹ * (f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
    ext t
    rw [ENNReal.toReal_ofReal (sphericalMarginalDensity_nonneg d t), smul_eq_mul]
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [sphericalMarginalDensity_def, indicator_of_mem ht]
      ring
    · simp [sphericalMarginalDensity_def, indicator_of_notMem ht]
  rw [hcongr, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- Exact even moments of `sphericalMarginal d` (`d ≥ 2`). -/
theorem sphericalMarginal_integral_pow_even {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∫ t, t ^ (2 * m) ∂(sphericalMarginal d) =
      (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) *
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma ((m : ℝ) + (d : ℝ) / 2)) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [sphericalMarginal_integral_eq]
  have hmeas : Measurable (fun t : ℝ => t ^ (2 * m) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t : ℝ => t ^ (2 * m) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun t ht => by
      have hpow_nn : 0 ≤ t ^ (2 * m) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg t) m
      exact mul_nonneg hpow_nn (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
  have h := lintegral_even_pow_mul_one_sub_sq_rpow (a := ((d : ℝ) - 1) / 2) (by linarith) m
  rw [show ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 by ring,
    show (m : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2 = (m : ℝ) + (d : ℝ) / 2 by ring] at h
  rw [h, ENNReal.toReal_ofReal (div_nonneg
    (mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos (by linarith)).le)
    (Real.Gamma_pos_of_pos (by positivity)).le),
    sphericalMarginalNorm_def, ← Real.Gamma_one_half_eq]
  have hG1 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG3 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG4 : Real.Gamma ((m : ℝ) + (d : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  field_simp [hG1, hG2, hG3, hG4]

/-- All odd moments of `sphericalMarginal d` vanish. -/
theorem sphericalMarginal_integral_pow_odd (d m : ℕ) :
    ∫ t, t ^ (2 * m + 1) ∂(sphericalMarginal d) = 0 := by
  have hmap : (sphericalMarginal d).map Neg.neg = sphericalMarginal d := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, sphericalMarginal_def,
      withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs,
      ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding _ s]
    refine setLIntegral_congr_fun (hs.preimage measurable_neg) fun t _ => ?_
    congr 1
    rw [sphericalMarginalDensity_def, sphericalMarginalDensity_def]
    have hiff : -t ∈ Ioo (-1 : ℝ) 1 ↔ t ∈ Ioo (-1 : ℝ) 1 := by
      simp only [mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem (hiff.mpr ht), indicator_of_mem ht, neg_sq]
    · rw [indicator_of_notMem (mt hiff.mp ht), indicator_of_notMem ht]
  have h := (MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map (μ := sphericalMarginal d)
    (fun t : ℝ => t ^ (2 * m + 1))
  rw [show (sphericalMarginal d).map (MeasurableEquiv.neg ℝ) = sphericalMarginal d from hmap] at h
  have hodd : (fun t : ℝ => ((MeasurableEquiv.neg ℝ) t) ^ (2 * m + 1)) =
      fun t => -(t ^ (2 * m + 1)) := by
    ext t
    change (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1))
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]
    ring
  rw [hodd, integral_neg] at h
  linarith

/-- Second moment (variance) of `sphericalMarginal d` (`d ≥ 2`): `∫ t, t ^ 2 = d⁻¹`. -/
theorem sphericalMarginal_integral_sq {d : ℕ} (hd : 2 ≤ d) :
    ∫ t, t ^ 2 ∂(sphericalMarginal d) = (d : ℝ)⁻¹ := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h := sphericalMarginal_integral_pow_even hd 1
  simp only [mul_one, Nat.cast_one] at h
  rw [h, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring,
    show (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_add_one (by linarith : (d : ℝ) / 2 ≠ 0)]
  have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  field_simp [hG1, hG2, hd0]

/-! ### Exact coordinate marginal pushforward of `sphereMeasure d` -/

/-- Polar factorization of even directional moments under `stdGaussian` (`d ≥ 1`):
`∫ g, ⟪g, e⟫ ^ (2 * m) = (∫ g, ‖g‖ ^ (2 * m)) * (∫ u, ⟪u, e⟫ ^ (2 * m) ∂sphereMeasure d)`. -/
private theorem stdGaussian_integral_inner_pow_even_factor {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (e : EuclideanSpace ℝ (Fin d)) :
    ∫ g : EuclideanSpace ℝ (Fin d), ⟪g, e⟫ ^ (2 * m) ∂(stdGaussian _) =
      (∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ (2 * m) ∂(stdGaussian _)) *
        (∫ u : EuclideanSpace ℝ (Fin d), ⟪u, e⟫ ^ (2 * m) ∂(sphereMeasure d)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hfactor := (stdGaussian_polar_factor k).1
  have hae : (fun g : EuclideanSpace ℝ (Fin (k + 1)) => ⟪g, e⟫ ^ (2 * m)) =ᵐ[stdGaussian _]
      fun g => ‖g‖ ^ (2 * m) * ⟪normalizeVec g, e⟫ ^ (2 * m) := by
    filter_upwards [ae_ne_zero_stdGaussian (Nat.succ_pos k)] with g hg
    have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    simp only [normalizeVec, real_inner_smul_left, mul_pow, inv_pow]
    field_simp [hn]
  rw [integral_congr_ae hae]
  have hm : Measurable (fun g : EuclideanSpace ℝ (Fin (k + 1)) => (‖g‖, normalizeVec g)) :=
    continuous_norm.measurable.prodMk (measurable_normalizeVec (k + 1))
  have hfn : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) =>
      p.1 ^ (2 * m) * ⟪p.2, e⟫ ^ (2 * m)) := by fun_prop
  rw [← integral_map (f := fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) =>
        p.1 ^ (2 * m) * ⟪p.2, e⟫ ^ (2 * m)) hm.aemeasurable hfn.aestronglyMeasurable,
    hfactor,
    integral_prod_mul (f := fun r : ℝ => r ^ (2 * m))
      (g := fun u : EuclideanSpace ℝ (Fin (k + 1)) => ⟪u, e⟫ ^ (2 * m)),
    integral_map continuous_norm.measurable.aemeasurable (by fun_prop)]

/-- **Exact `S^{d - 1}` coordinate marginal pushforward (`d ≥ 2`):** for every unit vector
`e : EuclideanSpace ℝ (Fin d)`, pushing `sphereMeasure d` forward along `x ↦ ⟪x, e⟫` yields
`sphericalMarginal d`. -/
theorem sphereMeasure_map_inner {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    (sphereMeasure d).map (fun x => ⟪x, e⟫) = sphericalMarginal d := by
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (sphericalMarginal d) := sphericalMarginal_isProbabilityMeasure hd
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ⟪x, e⟫) :=
    (continuous_id.inner continuous_const).measurable
  have : IsProbabilityMeasure ((sphereMeasure d).map (fun x => ⟪x, e⟫)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine measure_eq_of_moments_eq_Icc ?_ (sphericalMarginal_compl_Icc d) ?_
  · rw [Measure.map_apply hm measurableSet_Icc.compl]
    have hae : ∀ᵐ x ∂sphereMeasure d, ⟪x, e⟫ ∈ Icc (-1 : ℝ) 1 := by
      filter_upwards [ae_norm_eq_one_sphereMeasure hd1] with x hx
      rw [mem_Icc, ← abs_le]
      calc |⟪x, e⟫| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
        _ = 1 := by rw [hx, he, mul_one]
    rw [ae_iff] at hae
    exact hae
  · intro n
    rw [integral_map hm.aemeasurable (continuous_pow n).aestronglyMeasurable]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [sphericalMarginal_integral_pow_even hd m]
      have hfac := stdGaussian_integral_inner_pow_even_factor hd1 m e
      have hlhs : ∫ g : EuclideanSpace ℝ (Fin d), ⟪g, e⟫ ^ (2 * m) ∂(stdGaussian _) =
          (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (1 / 2) := by
        have hcomm : (fun g : EuclideanSpace ℝ (Fin d) => ⟪g, e⟫) = fun g => ⟪e, g⟫ :=
          funext fun g => real_inner_comm e g
        rw [← integral_map hm.aemeasurable (continuous_pow (2 * m)).aestronglyMeasurable,
          hcomm, stdGaussian_map_inner_unit he, gaussianReal_integral_pow_even m]
      rw [hlhs, stdGaussian_integral_norm_pow_even hd1 m] at hfac
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have hG2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hG3 : Real.Gamma ((m : ℝ) + (d : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hrad : (2 : ℝ) ^ m * Real.Gamma ((m : ℝ) + (d : ℝ) / 2) /
          Real.Gamma ((d : ℝ) / 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hrad
      rw [← hfac]
      field_simp [h2m, hG1, hG2, hG3]
    · rw [sphericalMarginal_integral_pow_odd d m]
      have hneg := integral_map (μ := sphereMeasure d)
        (f := fun x : EuclideanSpace ℝ (Fin d) => ⟪x, e⟫ ^ (2 * m + 1))
        (LinearIsometryEquiv.neg ℝ
          (E := EuclideanSpace ℝ (Fin d))).continuous.measurable.aemeasurable
        ((continuous_id.inner continuous_const).pow (2 * m + 1)).aestronglyMeasurable
      rw [sphereMeasure_map_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)] at hneg
      have hodd : (fun x : EuclideanSpace ℝ (Fin d) =>
            ⟪(LinearIsometryEquiv.neg ℝ) x, e⟫ ^ (2 * m + 1)) =
          fun x => -(⟪x, e⟫ ^ (2 * m + 1)) := by
        ext x
        change ⟪-x, e⟫ ^ (2 * m + 1) = -(⟪x, e⟫ ^ (2 * m + 1))
        rw [inner_neg_left, pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]
        ring
      rw [hodd, integral_neg] at hneg
      linarith

/-! ### Non-vacuity witness -/

/-- Witness: on `S² ⊂ ℝ³`, a single coordinate of a uniform unit vector has variance `1 / 3`. -/
private example :
    ∫ t, t ^ 2 ∂((sphereMeasure 3).map fun x => ⟪x, EuclideanSpace.single (0 : Fin 3) 1⟫) =
      (3 : ℝ)⁻¹ := by
  rw [sphereMeasure_map_inner (by norm_num) (by simp), sphericalMarginal_integral_sq (by norm_num)]
  norm_num

end Cslib.ForMathlib.ProbabilityTheory
