/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import CslibFrontier.Foundations.Probability.Gaussian.ThresholdCut
import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantMono
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Slepian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional 0.85 Single-Edge Max-Bisection Threshold-Rounding Ratio

Formalizes the unconditional single-edge `17 / 20 = 0.85` approximation guarantee of
Raghavendra--Tan Algorithm 5.3 for Max-Bisection (Raghavendra and Tan, SODA 2012,
arXiv:1110.1064v1, Section 5.2 p. 12, Section 5.4 p. 14, and Theorem 1.1 p. 3) with zero
`native_decide`, zero `sorry`, and zero extra axioms:

For all `p₁, p₂ ∈ [0, 1]` and `ρ ∈ [-1, 1]` satisfying the Max-Bisection SDP triangle inequality
`sdpCutValue p₁ p₂ ρ ≤ min (p₁ + p₂) (2 - p₁ - p₂)`,
`quadrantCutProb p₁ p₂ ρ ≥ (17 / 20) * sdpCutValue p₁ p₂ ρ`
(and the corresponding `thresholdCutProb` and `gaussianQuantile` forms).

The proof splits into three regimes after symmetry reduction `0 ≤ |t₁| ≤ t₂`:
1. `ρ ≥ 0`: immediate from `quadrantCutProb_ge_sdp_of_nonneg` (ratio `≥ 1 ≥ 17 / 20`).
2. `ρ < 0` and tail `Φ t₂ ≥ 23 / 25` (covering `max p₁ p₂ ≥ 49 / 50`): pure algebra from
   `quadrantCutProb_ge_mul_sdpCutValue_of_tail` using `gaussianQuadrant_le_mul` and
   `sdpCutValue ≤ 2 - p₁ - p₂`.
3. `ρ < 0` and compact core `0 ≤ |t₁| ≤ t₂ ≤ 90 / 64`: write `-ρ = 2 u / (1 + u²)` with
   `u ∈ [0, 1]`, combine the closed-form Plackett--Jensen lower bound
   (`thresholdCutProb_neg_two_mul_div_one_add_sq_ge`), the parameterized fixed-point Gaussian CDF
   table checker (`gaussianCDFTableOk` / `cdf_bounds_of_gaussianCDFTableOk`), the parameterized
   Plackett--Jensen 3D box lower bound (`plackettJensenBoxLo` /
   `thresholdCutProb_ge_add_plackettJensenBoxLo`), and the parameterized adaptive 3D box ratio
   verifier (`thresholdCutRatioBoxOk`, `thresholdCutRatioRectOk` /
   `thresholdCutProb_ge_ratio_of_rectOk`), and discharge the compact core
   `[-90 / 64, 90 / 64] × [0, 90 / 64] × [0, 1]` by pure-kernel `decide +kernel` in `ℤ` arithmetic.

## Attribution

Clean-room formalization building read-only on merged `CslibFrontier` foundation modules by
Vincent Liew (`CDF`, `Quantile`, `Quadrant`), Samuel Schlesinger (`ThresholdCut`, `QuadrantMono`,
`Real`, `Slepian`), and Davide Paglieri (`Real`).

## References

* P. Raghavendra and N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*, SODA 2012, pp. 373--387 (arXiv:1110.1064v1, Theorem 1.1, Sections 5.2 and 5.4).
* R. L. Plackett (1954), *A reduction formula for normal multivariate integrals*, Biometrika 41,
  351--360.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Interval

namespace Cslib.ForMathlib.ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Single-edge Max-Bisection SDP cut value -/

/-- Single-edge SDP cut value `(1 - μ₁ μ₂ - √(1 - μ₁²) √(1 - μ₂²) ρ) / 2` parameterized by
marginal probabilities `p₁, p₂` (with biases `μᵢ = 2 pᵢ - 1`) and orthogonal correlation `ρ`. -/
noncomputable def sdpCutValue (p₁ p₂ ρ : ℝ) : ℝ :=
  (1 - (2 * p₁ - 1) * (2 * p₂ - 1) -
      √(1 - (2 * p₁ - 1) ^ 2) * √(1 - (2 * p₂ - 1) ^ 2) * ρ) / 2

@[scoped grind =] theorem sdpCutValue_def (p₁ p₂ ρ : ℝ) :
    sdpCutValue p₁ p₂ ρ = (1 - (2 * p₁ - 1) * (2 * p₂ - 1) -
      √(1 - (2 * p₁ - 1) ^ 2) * √(1 - (2 * p₂ - 1) ^ 2) * ρ) / 2 := by
  rw [sdpCutValue]

@[scoped grind =] theorem sdpCutValue_eq {p₁ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (p₂ ρ : ℝ) :
    sdpCutValue p₁ p₂ ρ =
      p₁ + p₂ - 2 * p₁ * p₂ - 2 * ρ * √(p₁ * (1 - p₁) * (p₂ * (1 - p₂))) := by
  have hsq (p : ℝ) : √(1 - (2 * p - 1) ^ 2) = 2 * √(p * (1 - p)) := by
    rw [show 1 - (2 * p - 1) ^ 2 = 2 ^ 2 * (p * (1 - p)) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  rw [sdpCutValue_def, hsq, hsq, sqrt_mul (mul_nonneg hp₁0 (sub_nonneg.2 hp₁1))]
  ring

@[scoped grind =] theorem sdpCutValue_comm (p₁ p₂ ρ : ℝ) :
    sdpCutValue p₁ p₂ ρ = sdpCutValue p₂ p₁ ρ := by
  rw [sdpCutValue_def, sdpCutValue_def]
  ring

@[scoped grind =] theorem sdpCutValue_one_sub_one_sub (p₁ p₂ ρ : ℝ) :
    sdpCutValue (1 - p₁) (1 - p₂) ρ = sdpCutValue p₁ p₂ ρ := by
  rw [sdpCutValue_def, sdpCutValue_def,
    show (2 * (1 - p₁) - 1) ^ 2 = (2 * p₁ - 1) ^ 2 by ring,
    show (2 * (1 - p₂) - 1) ^ 2 = (2 * p₂ - 1) ^ 2 by ring]
  ring

@[simp, scoped grind =] theorem sdpCutValue_zero_left (p₂ ρ : ℝ) :
    sdpCutValue 0 p₂ ρ = p₂ := by
  rw [sdpCutValue_def]
  norm_num

@[simp, scoped grind =] theorem sdpCutValue_one_left (p₂ ρ : ℝ) :
    sdpCutValue 1 p₂ ρ = 1 - p₂ := by
  rw [sdpCutValue_def]
  norm_num
  ring

@[simp, scoped grind =] theorem sdpCutValue_zero (p₁ p₂ : ℝ) :
    sdpCutValue p₁ p₂ 0 = p₁ + p₂ - 2 * p₁ * p₂ := by
  rw [sdpCutValue_def]
  ring

theorem sdpCutValue_nonneg {p₁ p₂ ρ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂)
    (hp₂1 : p₂ ≤ 1) (hρ : ρ ≤ 1) : 0 ≤ sdpCutValue p₁ p₂ ρ := by
  rw [sdpCutValue_eq hp₁0 hp₁1]
  have h1 : 0 ≤ p₁ * (1 - p₂) := mul_nonneg hp₁0 (sub_nonneg.2 hp₂1)
  have h2 : 0 ≤ p₂ * (1 - p₁) := mul_nonneg hp₂0 (sub_nonneg.2 hp₁1)
  have hprod : 2 * √(p₁ * (1 - p₁) * (p₂ * (1 - p₂))) ≤ p₁ + p₂ - 2 * p₁ * p₂ := by
    rw [show p₁ * (1 - p₁) * (p₂ * (1 - p₂)) = p₁ * (1 - p₂) * (p₂ * (1 - p₁)) by ring,
      sqrt_mul h1]
    nlinarith [sq_nonneg (√(p₁ * (1 - p₂)) - √(p₂ * (1 - p₁))), sq_sqrt h1, sq_sqrt h2]
  nlinarith [hρ, sqrt_nonneg (p₁ * (1 - p₁) * (p₂ * (1 - p₂)))]

theorem sdpCutValue_le_one {p₁ p₂ ρ : ℝ} (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂)
    (hp₂1 : p₂ ≤ 1) (hρ : -1 ≤ ρ) : sdpCutValue p₁ p₂ ρ ≤ 1 := by
  rw [sdpCutValue_eq hp₁0 hp₁1]
  have h1 : 0 ≤ p₁ * p₂ := mul_nonneg hp₁0 hp₂0
  have h2 : 0 ≤ (1 - p₁) * (1 - p₂) := mul_nonneg (sub_nonneg.2 hp₁1) (sub_nonneg.2 hp₂1)
  have hprod : 2 * √(p₁ * (1 - p₁) * (p₂ * (1 - p₂))) ≤ 1 - (p₁ + p₂ - 2 * p₁ * p₂) := by
    rw [show p₁ * (1 - p₁) * (p₂ * (1 - p₂)) = p₁ * p₂ * ((1 - p₁) * (1 - p₂)) by ring,
      sqrt_mul h1]
    nlinarith [sq_nonneg (√(p₁ * p₂) - √((1 - p₁) * (1 - p₂))), sq_sqrt h1, sq_sqrt h2]
  nlinarith [hρ, sqrt_nonneg (p₁ * (1 - p₁) * (p₂ * (1 - p₂)))]

scoped grind_pattern sdpCutValue_nonneg => sdpCutValue p₁ p₂ ρ
scoped grind_pattern sdpCutValue_le_one => sdpCutValue p₁ p₂ ρ

/-! ### Antitonicity, Plackett--Jensen lower bound, tail regime, and CDF Taylor bounds -/

/-- `ρ ↦ thresholdCutProb t₁ t₂ ρ` is antitone on `[-1, 1]`. -/
theorem thresholdCutProb_antitoneOn (t₁ t₂ : ℝ) :
    AntitoneOn (thresholdCutProb t₁ t₂) (Icc (-1) 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h12
  rw [thresholdCutProb_eq_sub_two_mul (abs_le.2 hρ₁),
    thresholdCutProb_eq_sub_two_mul (abs_le.2 hρ₂),
    gaussianQuadrant_cdf_cdf, gaussianQuadrant_cdf_cdf]
  linarith [measureReal_correlatedGaussian_le_and_le_mono hρ₁.1 h12 hρ₂.2 t₁ t₂]

/-- **Plackett's negative-correlation threshold-cut integral identity**: for `α ∈ [-π / 2, π / 2]`,
`thresholdCutProb t₁ t₂ (-sin α) = Φ t₁ + Φ t₂ - 2 Φ t₁ Φ t₂ + (1 / π) ∫₀^α plackettIntegrand`. -/
theorem thresholdCutProb_neg_sin_eq (t₁ t₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (-(π / 2)) (π / 2)) :
    thresholdCutProb t₁ t₂ (-sin α) =
      Φ t₁ + Φ t₂ - 2 * Φ t₁ * Φ t₂ +
        (1 / π) * ∫ u in (0 : ℝ)..α, plackettIntegrand t₁ t₂ (-u) := by
  have hbiv := measureReal_correlatedGaussian_sin_setOf_le_and_le t₁ t₂
    (show -α ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hα.2], by linarith [hα.1]⟩)
  rw [sin_neg] at hbiv
  have hcomp : ∫ u in (0 : ℝ)..(-α), plackettIntegrand t₁ t₂ u =
      -∫ u in (0 : ℝ)..α, plackettIntegrand t₁ t₂ (-u) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := α)
      (f := plackettIntegrand t₁ t₂)
    rw [neg_zero, intervalIntegral.integral_symm 0 (-α)] at h
    linarith
  rw [thresholdCutProb_eq_sub_two_mul (by rw [abs_neg]; exact abs_sin_le_one α),
    gaussianQuadrant_cdf_cdf, hbiv, hcomp]
  ring

private theorem two_mul_div_one_add_sq_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    2 * a / (1 + a ^ 2) ≤ 2 * b / (1 + b ^ 2) :=
  (div_le_div_iff₀ (by positivity) (by positivity)).2
    (by nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ 1 - a * b by nlinarith)])

private theorem two_mul_arctan_ge {u : ℝ} (hu : 0 ≤ u) : 6 * u / (3 + u ^ 2) ≤ 2 * arctan u := by
  have hfd (x : ℝ) : HasDerivAt (fun y => 2 * arctan y - 6 * y / (3 + y ^ 2))
      (8 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2)) x :=
    (((hasDerivAt_arctan x).const_mul 2).sub (((hasDerivAt_id' x).const_mul 6).div
      (by simpa using (hasDerivAt_pow 2 x).const_add 3) (by positivity))).congr_deriv (by
        field_simp
        ring)
  simpa [sub_nonneg] using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ => (hfd x).continuousAt.continuousWithinAt) (fun x _ => (hfd x).hasDerivWithinAt)
    (fun x _ => by positivity) le_rfl hu hu

private theorem integral_inv_add_mul_sin {u s : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hs : s ^ 2 = 1) :
    sin (2 * arctan u) = 2 * u / (1 + u ^ 2) ∧
      (∀ θ ∈ [[(0 : ℝ), 2 * arctan u]], 0 < cos θ ∧ 0 < 1 + s * sin θ) ∧
      ContinuousOn (fun θ => (1 + s * sin θ)⁻¹) [[(0 : ℝ), 2 * arctan u]] ∧
      ∫ θ in (0 : ℝ)..(2 * arctan u), (1 + s * sin θ)⁻¹ = 2 * u / (1 + s * u) := by
  have hpos (θ : ℝ) (hθ : θ ∈ [[(0 : ℝ), 2 * arctan u]]) : 0 < cos θ ∧ 0 < 1 + s * sin θ := by
    rw [uIcc_of_le (mul_pos zero_lt_two (arctan_pos.2 hu0)).le] at hθ
    have hc := cos_pos_of_mem_Ioo (x := θ)
      ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, arctan_strictMono hu1, arctan_one]⟩
    exact ⟨hc, by rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
      nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hc]⟩
  have hsin : sin (2 * arctan u) = 2 * u / (1 + u ^ 2) := by
    rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, mul_one,
      mul_self_sqrt (by positivity : 0 ≤ 1 + u ^ 2), mul_div_assoc]
  have hcont : ContinuousOn (fun θ => (1 + s * sin θ)⁻¹) [[(0 : ℝ), 2 * arctan u]] :=
    ContinuousOn.inv₀ (by fun_prop) fun θ hθ => (hpos θ hθ).2.ne'
  refine ⟨hsin, hpos, hcont, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -s * cos x / (1 + s * sin x))
    (fun θ hθ => (((hasDerivAt_cos θ).const_mul (-s)).div
      (((hasDerivAt_sin θ).const_mul s).const_add 1) (hpos θ hθ).2.ne').congr_deriv (by
        field_simp [(hpos θ hθ).2.ne']
        nlinarith [sin_sq_add_cos_sq θ, hs])) hcont.intervalIntegrable]
  have h1s : 1 + s * (2 * u / (1 + u ^ 2)) = (1 + s * u) ^ 2 / (1 + u ^ 2) := by
    field_simp
    nlinarith [hs]
  simp only [sin_zero, cos_zero, mul_zero, add_zero, mul_one, div_one, hsin, h1s, cos_two_mul,
    cos_arctan, div_pow, one_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
  field_simp [show 1 + s * u ≠ 0 by rcases sq_eq_one_iff.1 hs with rfl | rfl <;> linarith]
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;> ring

/-- Closed-form Plackett--Jensen lower bound for `-ρ = 2 u / (1 + u²)` on `[0, 2 arctan u₀]`. -/
theorem thresholdCutProb_neg_two_mul_div_one_add_sq_ge (t₁ t₂ : ℝ) {u₀ u : ℝ} (hu0 : 0 ≤ u₀)
    (hu0_lt : u₀ < 1) (h01 : u₀ ≤ u) (hu1 : u ≤ 1) :
    Φ t₁ + Φ t₂ - 2 * Φ t₁ * Φ t₂ + (1 / π) * (6 * u₀ / (3 + u₀ ^ 2)) *
      exp (-((3 + u₀ ^ 2) * ((t₁ + t₂) ^ 2 * (1 + u₀) + (t₁ - t₂) ^ 2 * (1 - u₀)) /
        (12 * (1 - u₀ ^ 2)))) ≤ thresholdCutProb t₁ t₂ (-(2 * u / (1 + u ^ 2))) := by
  have hu_nn : 0 ≤ u := hu0.trans h01
  have hs_le1 := (div_le_one (a := 2 * u) (by positivity : 0 < 1 + u ^ 2)).2
    (by nlinarith [sq_nonneg (u - 1)])
  have hs_le := two_mul_div_one_add_sq_mono hu0 h01 hu1
  refine le_trans ?_ (thresholdCutProb_antitoneOn t₁ t₂ (a := -(2 * u / (1 + u ^ 2)))
    (b := -(2 * u₀ / (1 + u₀ ^ 2)))
    ⟨by linarith, by linarith [show (0 : ℝ) ≤ 2 * u / (1 + u ^ 2) by positivity]⟩
    ⟨by linarith, by linarith [show (0 : ℝ) ≤ 2 * u₀ / (1 + u₀ ^ 2) by positivity]⟩ (by linarith))
  rcases hu0.eq_or_lt with rfl | hu0
  · simp [thresholdCutProb_eq_sub_two_mul, gaussianQuadrant_zero, cdf_nonneg, cdf_le_one, mul_assoc]
  set α := 2 * arctan u₀
  set β := 6 * u₀ / (3 + u₀ ^ 2)
  obtain ⟨hsin, hp1, hc1, hi1⟩ := integral_inv_add_mul_sin (s := -1) hu0 hu0_lt (by norm_num)
  obtain ⟨_, hp2, hc2, hi2⟩ := integral_inv_add_mul_sin (s := 1) hu0 hu0_lt (by norm_num)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hp1 hc1 hi1 hp2 hc2 hi2
  set g := fun θ => ((t₁ + t₂) ^ 2 / 4) * (1 - sin θ)⁻¹ + ((t₁ - t₂) ^ 2 / 4) * (1 + sin θ)⁻¹
  have hg : ContinuousOn g [[(0 : ℝ), α]] := (hc1.const_mul _).add (hc2.const_mul _)
  set Q := ((t₁ + t₂) ^ 2 / 4) * (2 * u₀ / (1 - u₀)) + ((t₁ - t₂) ^ 2 / 4) * (2 * u₀ / (1 + u₀))
  have hpeq : ∀ θ ∈ [[(0 : ℝ), α]], plackettIntegrand t₁ t₂ (-θ) = exp (-g θ) := fun θ hθ => by
    rw [plackettIntegrand_def, sin_neg, cos_neg]
    congr 1
    dsimp only [g]
    field_simp [(hp1 θ hθ).1.ne', (hp1 θ hθ).2.ne', (hp2 θ hθ).2.ne']
    rw [show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith [sin_sq_add_cos_sq θ] ]
    ring
  have hlo := intervalIntegral.integral_mono_on (mul_pos zero_lt_two (arctan_pos.2 hu0)).le
    (((intervalIntegrable_const (c := 1 + Q / β)).sub
      (hg.intervalIntegrable (μ := volume))).const_mul (exp (-Q / β)))
    (continuous_exp.comp_continuousOn hg.neg).intervalIntegrable fun θ _ => by
      have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (Q / β - g θ)) (exp_pos (-Q / β)).le
      rw [← exp_add, show -Q / β + (Q / β - g θ) = -g θ by ring] at h1
      simpa [Function.comp, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hg.intervalIntegrable, sub_zero, g, α,
    Function.comp, intervalIntegral.integral_add (hc1.const_mul _).intervalIntegrable
      (hc2.const_mul _).intervalIntegrable, hi1, hi2] at hlo
  rw [← hsin, thresholdCutProb_neg_sin_eq t₁ t₂
      ⟨by linarith [pi_pos, arctan_pos.2 hu0], by linarith [arctan_strictMono hu0_lt, arctan_one]⟩,
    intervalIntegral.integral_congr hpeq, mul_assoc (1 / π),
    show -((3 + u₀ ^ 2) * ((t₁ + t₂) ^ 2 * (1 + u₀) + (t₁ - t₂) ^ 2 * (1 - u₀)) /
      (12 * (1 - u₀ ^ 2))) = -Q / β by
      dsimp only [Q, β]
      field_simp [hu0.ne', (by linarith : 1 - u₀ ≠ 0), (by linarith : 1 + u₀ ≠ 0),
        (by nlinarith : 1 - u₀ ^ 2 ≠ 0)]
      ring]
  have hQ0 : 0 ≤ Q := add_nonneg (mul_nonneg (by positivity)
    (div_nonneg (by positivity) (by linarith))) (by positivity)
  gcongr
  exact ((mul_le_mul_of_nonneg_right (show β ≤ α * (1 + Q / β) - Q by
    nlinarith [mul_le_mul_of_nonneg_right (two_mul_arctan_ge hu0.le)
      (show 0 ≤ 1 + Q / β by positivity), mul_div_cancel₀ Q (by positivity : β ≠ 0)])
    (exp_pos _).le).trans_eq (mul_comm _ _)).trans hlo

/-- **Algebraic tail regime for negative correlation**: for any target ratio `γ`, `ρ ∈ [-1, 0]`,
and marginals `1 - p₂ ≤ p₁ ≤ p₂ ≤ 1` satisfying `2 * p₂ * (1 - p₂) ≤ 1 - γ` and the SDP triangle
inequality `sdpCutValue p₁ p₂ ρ ≤ 2 - p₁ - p₂`, `quadrantCutProb p₁ p₂ ρ ≥ γ * sdpCutValue`. -/
theorem quadrantCutProb_ge_mul_sdpCutValue_of_tail {γ p₁ p₂ ρ : ℝ}
    (hp₂1 : p₂ ≤ 1) (hp₁_lo : 1 - p₂ ≤ p₁) (hp₁_hi : p₁ ≤ p₂)
    (hρ_lo : -1 ≤ ρ) (hρ_hi : ρ ≤ 0) (htail : 2 * p₂ * (1 - p₂) ≤ 1 - γ)
    (htri : sdpCutValue p₁ p₂ ρ ≤ 2 - p₁ - p₂) :
    γ * sdpCutValue p₁ p₂ ρ ≤ quadrantCutProb p₁ p₂ ρ := by
  have hp₂_half : 1 / 2 ≤ p₂ := by linarith
  have hp₁0 : 0 ≤ p₁ := by linarith
  have hp₁1 : p₁ ≤ 1 := by linarith
  have hp₂0 : 0 ≤ p₂ := by linarith
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨hρ_lo, by linarith⟩
  rcases le_or_gt 0 γ with hγ0 | hγneg
  · have hq := gaussianQuadrant_le_mul hρ_lo hρ_hi hp₁0 hp₁1 hp₂0 hp₂1
    have hγp2 : γ ≤ p₂ := by nlinarith
    have hD : 0 ≤ (p₁ + p₂ - 2 * p₁ * p₂) - γ * (2 - p₁ - p₂) := by
      rcases hp₂_half.eq_or_lt with hhalf | hgt
      · nlinarith
      · have h1 : 0 ≤ (1 - γ) - 2 * p₂ * (1 - p₂) := by linarith
        have h2 : 0 ≤ 2 * (1 - p₂) * (p₂ - γ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hp₁_hi) h1, mul_nonneg (sub_nonneg.2 hp₁_lo) h2,
          show (2 * p₂ - 1) * ((p₁ + p₂ - 2 * p₁ * p₂) - γ * (2 - p₁ - p₂)) =
            (p₂ - p₁) * ((1 - γ) - 2 * p₂ * (1 - p₂)) +
              (p₁ - (1 - p₂)) * (2 * (1 - p₂) * (p₂ - γ)) by ring]
    rw [quadrantCutProb_eq_sub_two_mul hρ hp₁0 hp₁1 hp₂0 hp₂1]
    nlinarith [mul_le_mul_of_nonneg_left htri hγ0]
  · exact (mul_nonpos_of_nonpos_of_nonneg hγneg.le
      (sdpCutValue_nonneg hp₁0 hp₁1 hp₂0 hp₂1 (hρ_hi.trans zero_le_one))).trans
      (quadrantCutProb_nonneg p₁ p₂ ρ)

/-- **Alternating Taylor enclosure for the standard Gaussian CDF**: for every `n : ℕ` and `t ≥ 0`,
`Φ t` lies between the `(2 n + 2)`-term and `(2 n + 1)`-term integrated Maclaurin partial sums of
`φ`. -/
theorem cdf_gaussianReal_taylor_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 + (√(2 * π))⁻¹ * ∑ j ∈ Finset.range (2 * n + 2),
        (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 ^ j * j.factorial * (2 * j + 1)) ≤ Φ t ∧
      Φ t ≤ 1 / 2 + (√(2 * π))⁻¹ * ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 ^ j * j.factorial * (2 * j + 1)) := by
  have heven {u : ℝ} (hu : 0 ≤ u) :
      exp (-u) ≤ ∑ j ∈ Finset.range (2 * n + 1), (-u) ^ j / (j.factorial : ℝ) := by
    cases n with
    | zero => simpa using exp_le_one_iff.2 (neg_nonpos.2 hu)
    | succ k =>
      have hmono := intervalIntegral.integral_mono_on hu
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 u)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 u)
        fun x hx => sum_odd_taylor_le_exp_neg k hx.1
      rw [intervalIntegral.integral_comp_neg (f := exp), neg_zero, integral_exp, exp_zero,
        intervalIntegral.integral_finsetSum fun j _ =>
          Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _] at hmono
      have hsum : ∑ j ∈ Finset.range (2 * k + 2), ∫ x in (0 : ℝ)..u, (-x) ^ j / (j.factorial : ℝ) =
          1 - ∑ j ∈ Finset.range (2 * k + 3), (-u) ^ j / (j.factorial : ℝ) := by
        conv_rhs =>
          rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
        rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (fun x : ℝ => (-x) ^ j / (j.factorial : ℝ)) =
            fun x => ((-1 : ℝ) ^ j / j.factorial) * x ^ j from funext fun x => by
              rw [neg_eq_neg_one_mul, mul_pow, mul_div_right_comm],
          intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, neg_eq_neg_one_mul, mul_pow, pow_succ]
        push_cast
        field_simp [Nat.cast_ne_zero.2 j.factorial_ne_zero]
        ring
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega]
      linarith [hmono, hsum]
  have hftc : Φ t - 1 / 2 = (√(2 * π))⁻¹ * ∫ x in (0 : ℝ)..t, exp (-(x ^ 2 / 2)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable 0 t)
    rw [cdf_gaussianReal_zero_zero one_ne_zero, ← one_div] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by simp [gaussianPDFReal_def, neg_div]
  have hint (m : ℕ) : ∫ x in (0 : ℝ)..t, ∑ j ∈ Finset.range m, (-(x ^ 2 / 2)) ^ j / j.factorial =
      ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ j * t ^ (2 * j + 1) / (2 ^ j * j.factorial * (2 * j + 1)) := by
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun x : ℝ => (-(x ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun x => ((-1 : ℝ) ^ j / (2 ^ j * j.factorial)) * x ^ (2 * j) from funext fun x => by
      rw [← neg_div, div_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul, div_div, mul_div_right_comm],
      intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    field_simp [Nat.cast_ne_zero.2 j.factorial_ne_zero]
  have hlo := intervalIntegral.integral_mono_on ht
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
    fun x _ => sum_odd_taylor_le_exp_neg n (by positivity : 0 ≤ x ^ 2 / 2)
  have hhi := intervalIntegral.integral_mono_on ht
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
    fun x _ => heven (by positivity : 0 ≤ x ^ 2 / 2)
  rw [hint] at hlo hhi
  have hpos : 0 ≤ (√(2 * π))⁻¹ := by positivity
  exact ⟨by linarith [hftc, mul_le_mul_of_nonneg_left hlo hpos],
    by linarith [hftc, mul_le_mul_of_nonneg_left hhi hpos]⟩

/-! ### Parameterized kernel-checked Gaussian CDF table and Plackett--Jensen box verifier -/

/-- Reflected fixed-point lower lookup `S * Φ (i / G)` from a nonnegative-grid table `tbl`. -/
@[expose] def gaussianCDFTableLo (S : ℕ) (tbl : List (ℤ × ℤ)) (i : ℤ) : ℤ :=
  if i < 0 then (S : ℤ) - (tbl.getD i.natAbs (0, 0)).2 else (tbl.getD i.natAbs (0, 0)).1

/-- Reflected fixed-point upper lookup `S * Φ (i / G)` from a nonnegative-grid table `tbl`. -/
@[expose] def gaussianCDFTableHi (S : ℕ) (tbl : List (ℤ × ℤ)) (i : ℤ) : ℤ :=
  if i < 0 then (S : ℤ) - (tbl.getD i.natAbs (0, 0)).1 else (tbl.getD i.natAbs (0, 0)).2

/-- Kernel-decidable check that `tbl` is a valid scale-`S` fixed-point enclosure of `Φ (k / G)`
for every `0 ≤ k < tbl.length` using the `(2 n + 2)`-term and `(2 n + 1)`-term integrated
Maclaurin partial sums of `φ` and rational bounds `piLo ≤ (√(2 π))⁻¹ ≤ piHi`. -/
@[expose] def gaussianCDFTableOk (G S n : ℕ) (piLo piHi : ℚ) (tbl : List (ℤ × ℤ)) : Bool :=
  decide (0 < G) && decide (0 < S) &&
  (List.range tbl.length).all fun k =>
    let t : ℚ := (k : ℚ) / G
    let e := tbl.getD k (0, 0)
    let pLoQ := ∑ j ∈ Finset.range (2 * n + 2),
      (-1 : ℚ) ^ j * t ^ (2 * j + 1) / (2 ^ j * j.factorial * (2 * j + 1))
    let pHiQ := ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℚ) ^ j * t ^ (2 * j + 1) / (2 ^ j * j.factorial * (2 * j + 1))
    decide ((S : ℤ) ≤ 2 * e.1 ∧ 0 ≤ pLoQ ∧ 0 ≤ pHiQ ∧
      (e.1 : ℚ) ≤ S * (1 / 2 + piLo * pLoQ) ∧ S * (1 / 2 + piHi * pHiQ) ≤ e.2)

/-- **Soundness of `gaussianCDFTableOk`**: for any grid endpoints `a, b` with
`|a|, |b| < tbl.length` and `t ∈ [a / G, b / G]`, the reflected table entries at `a` and `b`
enclose `S * Φ t`, and `0 ≤ a → S ≤ 2 * gaussianCDFTableLo S tbl a`. -/
theorem cdf_bounds_of_gaussianCDFTableOk {G S n : ℕ} {piLo piHi : ℚ} {tbl : List (ℤ × ℤ)}
    (hok : gaussianCDFTableOk G S n piLo piHi tbl = true)
    (hpiLo : (piLo : ℝ) ≤ (√(2 * π))⁻¹) (hpiHi : (√(2 * π))⁻¹ ≤ (piHi : ℝ))
    {a b : ℤ} {t : ℝ} (ha : a.natAbs < tbl.length) (hb : b.natAbs < tbl.length)
    (hlo : (a : ℝ) / G ≤ t) (hhi : t ≤ (b : ℝ) / G) :
    (gaussianCDFTableLo S tbl a : ℝ) ≤ S * Φ t ∧ S * Φ t ≤ (gaussianCDFTableHi S tbl b : ℝ) ∧
      (0 ≤ a → (S : ℝ) ≤ 2 * gaussianCDFTableLo S tbl a) := by
  simp only [gaussianCDFTableOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hG, hS⟩, hall⟩ := hok
  have hSnn : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hpt (i : ℤ) (hi : i.natAbs < tbl.length) :
      (gaussianCDFTableLo S tbl i : ℝ) ≤ S * Φ ((i : ℝ) / G) ∧
        S * Φ ((i : ℝ) / G) ≤ (gaussianCDFTableHi S tbl i : ℝ) ∧
        (0 ≤ i → (S : ℝ) ≤ 2 * gaussianCDFTableLo S tbl i) := by
    have hk := List.all_eq_true.1 hall i.natAbs (List.mem_range.2 hi)
    simp only [decide_eq_true_eq] at hk
    obtain ⟨h0, hpLo, hpHi, h1, h2⟩ := hk
    have h1' := Rat.cast_le (K := ℝ).2 h1
    have h2' := Rat.cast_le (K := ℝ).2 h2
    have hpLo' := Rat.cast_nonneg (K := ℝ).2 hpLo
    have hpHi' := Rat.cast_nonneg (K := ℝ).2 hpHi
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat] at h1' h2' hpLo' hpHi'
    have ht := cdf_gaussianReal_taylor_bounds n (t := (i.natAbs : ℝ) / G) (by positivity)
    have hpos1 : ((tbl.getD i.natAbs (0, 0)).1 : ℝ) ≤ S * Φ ((i.natAbs : ℝ) / G) := by
      nlinarith [mul_le_mul_of_nonneg_left ht.1 hSnn,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpiLo hpLo') hSnn]
    have hpos2 : S * Φ ((i.natAbs : ℝ) / G) ≤ ((tbl.getD i.natAbs (0, 0)).2 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hSnn,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpiHi hpHi') hSnn]
    unfold gaussianCDFTableLo gaussianCDFTableHi
    split_ifs with hlt
    · have hni : (i.natAbs : ℝ) = -(i : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg]
      rw [show (i : ℝ) / G = -((i.natAbs : ℝ) / G) by rw [hni, neg_div, neg_neg],
        cdf_gaussianReal_neg one_ne_zero]
      push_cast
      exact ⟨by linarith, by linarith, fun h => absurd hlt (not_lt.2 h)⟩
    · have hni : (i.natAbs : ℝ) = (i : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.1 hlt)]
      rw [hni] at hpos1 hpos2
      exact ⟨hpos1, hpos2, fun _ => by exact_mod_cast h0⟩
  have hΦ := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  obtain ⟨ha1, _, ha3⟩ := hpt a ha
  obtain ⟨_, hb2, _⟩ := hpt b hb
  exact ⟨ha1.trans (mul_le_mul_of_nonneg_left (hΦ hlo) hSnn),
    (mul_le_mul_of_nonneg_left (hΦ hhi) hSnn).trans hb2, ha3⟩

/-- Parameterized fixed-point Plackett--Jensen lower bound on
`M * (thresholdCutProb t₁ t₂ (-(2 u / (1 + u²))) - (Φ t₁ + Φ t₂ - 2 Φ t₁ Φ t₂))` over the box
`[a1 / G, b1 / G] × [a2 / G, b2 / G]` and half-angle coordinate `u ∈ [uc / U, 1]`, given an integer
lower bound `invPiLo / M ≤ 1 / π` and using the degree-3 odd Taylor lower bound for `exp (-x)`. -/
@[expose] def plackettJensenBoxLo (G U invPiLo a1 b1 a2 b2 uc : ℤ) : ℤ :=
  let aNum := max ((a1 + a2) * (a1 + a2)) ((b1 + b2) * (b1 + b2))
  let bNum := max ((a1 - b2) * (a1 - b2)) ((b1 - a2) * (b1 - a2))
  let uD := 3 * U * U + uc * uc
  let num := uD * (aNum * (U + uc) + bNum * (U - uc))
  let den := 12 * G * G * U * (U * U - uc * uc)
  let d3 := den * den * den
  let eNum := max 0 (6 * d3 - 6 * num * (den * den) + 3 * (num * num) * den - num * num * num)
  (uc * U * invPiLo * eNum) / (d3 * uD)

private theorem sq_le_max_sq_div {G a b : ℤ} {x : ℝ} (hG : (0 : ℝ) < G)
    (h1 : (a : ℝ) / G ≤ x) (h2 : x ≤ (b : ℝ) / G) :
    x ^ 2 ≤ ((max (a * a) (b * b) : ℤ) : ℝ) / (G : ℝ) ^ 2 := by
  rw [Int.cast_max, Int.cast_mul, Int.cast_mul, le_div_iff₀ (sq_pos_of_pos hG), le_max_iff]
  have h1' : (a : ℝ) ≤ x * G := (div_le_iff₀ hG).1 h1
  have h2' : x * G ≤ b := (le_div_iff₀ hG).1 h2
  rcases le_total 0 x with hx | hx
  · exact Or.inr (by nlinarith only [h2', mul_nonneg hx hG.le])
  · exact Or.inl (by nlinarith only [h1', mul_nonpos_of_nonpos_of_nonneg hx hG.le])

private theorem odd_cubic_ratio_le_exp_neg {num den : ℤ} (hnum : (0 : ℝ) ≤ num)
    (hden : (0 : ℝ) < den) :
    ((max 0 (6 * (den * den * den) - 6 * num * (den * den) + 3 * (num * num) * den -
      num * num * num) : ℤ) : ℝ) / (6 * ((den * den * den : ℤ) : ℝ)) ≤
      exp (-((num : ℝ) / den)) := by
  rw [div_le_iff₀ (by push_cast; positivity), Int.cast_max, max_le_iff]
  refine ⟨by push_cast; positivity, ?_⟩
  have ht3 := mul_le_mul_of_nonneg_right (sum_odd_taylor_le_exp_neg 1 (div_nonneg hnum hden.le))
    (show (0 : ℝ) ≤ 6 * ((den : ℝ) * den * den) by positivity)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at ht3
  push_cast at ht3 ⊢
  refine (le_of_eq ?_).trans ht3
  field_simp [hden.ne']
  ring

/-- **Soundness of `plackettJensenBoxLo`**: for positive scales `G, M`, `invPiLo / M ≤ 1 / π`,
and `0 ≤ uc < U`, `Φ t₁ + Φ t₂ - 2 Φ t₁ Φ t₂ + plackettJensenBoxLo / M ≤ thresholdCutProb`. -/
theorem thresholdCutProb_ge_add_plackettJensenBoxLo {G U M invPiLo a1 b1 a2 b2 uc : ℤ}
    {t₁ t₂ u : ℝ} (hG : 0 < G) (hM : 0 < M) (hpi : (invPiLo : ℝ) / M ≤ 1 / π)
    (huc0 : 0 ≤ uc) (huc1 : uc < U) (hu0 : (uc : ℝ) / U ≤ u) (hu1 : u ≤ 1)
    (ht1 : (a1 : ℝ) / G ≤ t₁ ∧ t₁ ≤ (b1 : ℝ) / G) (ht2 : (a2 : ℝ) / G ≤ t₂ ∧ t₂ ≤ (b2 : ℝ) / G) :
    Φ t₁ + Φ t₂ - 2 * Φ t₁ * Φ t₂ + (plackettJensenBoxLo G U invPiLo a1 b1 a2 b2 uc : ℝ) / M ≤
      thresholdCutProb t₁ t₂ (-(2 * u / (1 + u ^ 2))) := by
  have hU : 0 < U := huc0.trans_lt huc1
  have ⟨hGr, hUr, hMr, huc0r, huc1r⟩ :
      (0 : ℝ) < G ∧ (0 : ℝ) < U ∧ (0 : ℝ) < M ∧ (0 : ℝ) ≤ uc ∧ (uc : ℝ) < U :=
    ⟨by exact_mod_cast hG, by exact_mod_cast hU, by exact_mod_cast hM,
     by exact_mod_cast huc0, by exact_mod_cast huc1⟩
  refine le_trans ?_ (thresholdCutProb_neg_two_mul_div_one_add_sq_ge t₁ t₂
    (div_nonneg huc0r hUr.le) ((div_lt_one hUr).2 huc1r) hu0 hu1)
  gcongr
  dsimp only [plackettJensenBoxLo]
  set uD := 3 * U * U + uc * uc
  set num := uD * (max ((a1 + a2) * (a1 + a2)) ((b1 + b2) * (b1 + b2)) * (U + uc) +
    max ((a1 - b2) * (a1 - b2)) ((b1 - a2) * (b1 - a2)) * (U - uc))
  set den := 12 * G * G * U * (U * U - uc * uc)
  set d3 := den * den * den
  set eNum := max 0 (6 * d3 - 6 * num * (den * den) + 3 * (num * num) * den - num * num * num)
  have hden_z : 0 < den := mul_pos (by positivity) (by nlinarith only [huc0, huc1])
  have hd3p : (0 : ℝ) < d3 := by exact_mod_cast (by positivity : 0 < d3)
  have huDp : (0 : ℝ) < uD := by exact_mod_cast (by positivity : 0 < uD)
  have hdiv : (((uc * U * invPiLo * eNum) / (d3 * uD) : ℤ) : ℝ) * ((d3 : ℝ) * uD) ≤
      uc * U * invPiLo * eNum := by
    exact_mod_cast Int.ediv_mul_le (uc * U * invPiLo * eNum) (by positivity : d3 * uD ≠ 0)
  have he_nn : (0 : ℝ) ≤ eNum := by exact_mod_cast le_max_left 0 _
  rcases le_or_gt (invPiLo : ℝ) 0 with hpi0 | hpi0
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_mul_le_mul_right (hdiv.trans (by
      simpa [zero_mul] using mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg huc0r hUr.le) hpi0) he_nn))
      (mul_pos hd3p huDp)) hMr.le).trans (by positivity)
  have hA := sq_le_max_sq_div (a := a1 + a2) (b := b1 + b2) (x := t₁ + t₂) hGr
    (by simpa only [Int.cast_add, add_div] using add_le_add ht1.1 ht2.1)
    (by simpa only [Int.cast_add, add_div] using add_le_add ht1.2 ht2.2)
  have hB := sq_le_max_sq_div (a := a1 - b2) (b := b1 - a2) (x := t₁ - t₂) hGr
    (by simpa only [Int.cast_sub, sub_div] using sub_le_sub ht1.1 ht2.2)
    (by simpa only [Int.cast_sub, sub_div] using sub_le_sub ht1.2 ht2.1)
  have hQ : (3 + ((uc : ℝ) / U) ^ 2) *
      ((t₁ + t₂) ^ 2 * (1 + (uc : ℝ) / U) + (t₁ - t₂) ^ 2 * (1 - (uc : ℝ) / U)) /
        (12 * (1 - ((uc : ℝ) / U) ^ 2)) ≤ (num : ℝ) / den := by
    have h1mu2 : 0 < 1 - ((uc : ℝ) / U) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2
      (abs_lt.2 ⟨by linarith [div_nonneg huc0r hUr.le], (div_lt_one hUr).2 huc1r⟩))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hA (by positivity)) (mul_le_mul_of_nonneg_right hB
        (sub_nonneg.2 ((div_le_one hUr).2 huc1r.le)))) (by positivity)) (by positivity)).trans_eq ?_
    dsimp only [num, den, uD]
    push_cast
    field_simp [hGr.ne', hUr.ne', h1mu2.ne',
      (by nlinarith only [huc0r, huc1r] : (U : ℝ) * U - uc * uc ≠ 0)]
  have hnum_nn : (0 : ℝ) ≤ num := by
    exact_mod_cast mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (le_trans (mul_self_nonneg _) (le_max_left _ _)) (by omega))
      (mul_nonneg (le_trans (mul_self_nonneg _) (le_max_left _ _)) (by omega)))
  have he : (eNum : ℝ) / (6 * (d3 : ℝ)) ≤ exp _ :=
    (odd_cubic_ratio_le_exp_neg hnum_nn (by exact_mod_cast hden_z)).trans
      (exp_le_exp.2 (neg_le_neg hQ))
  rw [mul_comm (1 / π), mul_assoc (6 * ((uc : ℝ) / U) / (3 + ((uc : ℝ) / U) ^ 2))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hpi he
    (div_nonneg he_nn (by positivity)) (by positivity)) (by positivity))
  refine (div_le_iff₀ hMr).2 (((le_div_iff₀ (mul_pos hd3p huDp)).2 hdiv).trans_eq ?_)
  simp only [uD, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at huDp ⊢
  field_simp [hUr.ne', hMr.ne', hd3p.ne', huDp.ne']

/-- Parameterized single-box certificate check for `(rNum / rDen) * sdpCutValue ≤ thresholdCutProb`
over `[a1 / G, b1 / G] × [a2 / G, b2 / G]` and half-angle coordinate `u ∈ [u0 / U, u1 / U]`,
given a scale-`S` Gaussian CDF table `tbl`, lower bound `invPiLo / (rDen * S²) ≤ 1 / π`, and
monotone half-angle witness cap `uc = min u0 (max 0 (U - 1 - cNum * (b1 + b2) / cDen))`. -/
@[expose] def thresholdCutRatioBoxOk (rNum rDen G U S cNum cDen : ℕ) (invPiLo : ℤ)
    (tbl : List (ℤ × ℤ)) (a1 b1 a2 b2 u0 u1 : ℤ) : Bool :=
  if b2 < a1 || b1 + b2 < 0 then true
  else
    let sZ : ℤ := S
    let uZ : ℤ := U
    let rN : ℤ := rNum
    let rD : ℤ := rDen
    let p1l := gaussianCDFTableLo S tbl a1
    let p1h := gaussianCDFTableHi S tbl b1
    let p2l := gaussianCDFTableLo S tbl a2
    let p2h := gaussianCDFTableHi S tbl b2
    let baseLo := min (p1h * sZ + p2l * sZ - 2 * p1h * p2l)
      (p1h * sZ + p2h * sZ - 2 * p1h * p2h)
    let C := 2 * rN * sZ ^ 2 + 2 * rD * p1l * p2l - (rD + rN) * sZ * (p1l + p2l)
    let uc := min u0 (max 0 (uZ - 1 - ((cNum : ℤ) * (b1 + b2)) / cDen))
    let g0 := plackettJensenBoxLo G U invPiLo a1 b1 a2 b2 uc
    if C ≤ g0 then true
    else
      let W2 := (p1h * (sZ - p1l)) * (p2l * (sZ - p2l))
      let rhs := (uZ ^ 2 + u1 ^ 2) * (g0 + (rD - rN) * baseLo)
      decide (0 ≤ rhs ∧ (4 * rN * uZ * u1) ^ 2 * W2 ≤ rhs ^ 2)

private theorem box_tri_branch {rNum rDen S : ℕ} {p1l p2l g0 : ℤ} {p₁ p₂ sdp cut : ℝ}
    (hrD : (0 : ℝ) < rDen) (hS : (0 : ℝ) < S) (hp1l : (p1l : ℝ) ≤ S * p₁)
    (hp2l : (p2l : ℝ) ≤ S * p₂) (hp12 : p₁ ≤ p₂) (hcap : 2 * (rDen : ℝ) * p₂ ≤ rDen + rNum)
    (hCg : 2 * (rNum : ℝ) * S ^ 2 + 2 * rDen * p1l * p2l - (rDen + rNum) * S * (p1l + p2l) ≤ g0)
    (hg0' : (rDen : ℝ) * S ^ 2 * (p₁ + p₂ - 2 * p₁ * p₂) + g0 ≤ (rDen : ℝ) * S ^ 2 * cut)
    (htri : sdp ≤ 2 - p₁ - p₂) : ((rNum : ℝ) / rDen) * sdp ≤ cut := by
  have h1 : 2 * (rDen : ℝ) * (S * p₂) - (rDen + rNum) * S ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hS.le (sub_nonpos.2 hcap)]
  have h2 : 2 * (rDen : ℝ) * p1l - (rDen + rNum) * S ≤ 0 := by
    nlinarith only [hp1l, mul_le_mul_of_nonneg_left hp12 hS.le, h1, hrD]
  rw [div_mul_eq_mul_div, div_le_iff₀ hrD]
  exact le_of_mul_le_mul_left (by
    nlinarith only [hCg, hg0',
      mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ rNum * S ^ 2),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp1l) h1,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hp2l) h2]) (sq_pos_of_pos hS)

/-- **Soundness of `thresholdCutRatioBoxOk`**: given valid scale-`S` table enclosures at box
endpoints, a passing box check implies `(rNum / rDen) * sdpCutValue ≤ thresholdCutProb`. -/
theorem thresholdCutProb_ge_ratio_of_boxOk {rNum rDen G U S cNum cDen : ℕ}
    {invPiLo a1 b1 a2 b2 u0 u1 : ℤ} {tbl : List (ℤ × ℤ)} {t₁ t₂ u : ℝ}
    (hG : 0 < G) (hS : 0 < S) (hrDen : 0 < rDen) (hrLe : rNum ≤ rDen) (hU : 0 < U)
    (hinvPi : (invPiLo : ℝ) / ((rDen : ℝ) * (S : ℝ) ^ 2) ≤ 1 / π)
    (hΦ1 : (gaussianCDFTableLo S tbl a1 : ℝ) ≤ S * Φ t₁ ∧
      S * Φ t₁ ≤ gaussianCDFTableHi S tbl b1)
    (hΦ2 : (gaussianCDFTableLo S tbl a2 : ℝ) ≤ S * Φ t₂ ∧
      S * Φ t₂ ≤ gaussianCDFTableHi S tbl b2 ∧ (S : ℝ) ≤ 2 * gaussianCDFTableLo S tbl a2)
    (hu0 : 0 ≤ u0) (hu1 : u1 ≤ U) (habs : |t₁| ≤ t₂) (hcap : 2 * (rDen : ℝ) * Φ t₂ ≤ rDen + rNum)
    (ht1 : (a1 : ℝ) / G ≤ t₁ ∧ t₁ ≤ (b1 : ℝ) / G) (ht2 : (a2 : ℝ) / G ≤ t₂ ∧ t₂ ≤ (b2 : ℝ) / G)
    (hu : (u0 : ℝ) / U ≤ u ∧ u ≤ (u1 : ℝ) / U)
    (htri : sdpCutValue (Φ t₁) (Φ t₂) (-(2 * u / (1 + u ^ 2))) ≤ 2 - Φ t₁ - Φ t₂)
    (hchk : thresholdCutRatioBoxOk rNum rDen G U S cNum cDen invPiLo tbl a1 b1 a2 b2 u0 u1 =
      true) :
    ((rNum : ℝ) / rDen) * sdpCutValue (Φ t₁) (Φ t₂) (-(2 * u / (1 + u ^ 2))) ≤
      thresholdCutProb t₁ t₂ (-(2 * u / (1 + u ^ 2))) := by
  have ⟨hGr, hSr, hUr, hrDr⟩ : (0 : ℝ) < G ∧ (0 : ℝ) < S ∧ (0 : ℝ) < U ∧ (0 : ℝ) < rDen :=
    ⟨by exact_mod_cast hG, by exact_mod_cast hS, by exact_mod_cast hU, by exact_mod_cast hrDen⟩
  have hne : ¬(b2 < a1 ∨ b1 + b2 < 0) := by
    exact_mod_cast not_or.2 ⟨not_lt.2 ((div_le_div_iff_of_pos_right hGr).1
      (ht1.1.trans ((abs_le.1 habs).2.trans ht2.2))), not_lt.2 (show (0 : ℝ) ≤ b1 + b2 by
        nlinarith [ht1.2, ht2.2, (abs_le.1 habs).1, div_mul_cancel₀ (b1 : ℝ) hGr.ne',
          div_mul_cancel₀ (b2 : ℝ) hGr.ne'])⟩
  simp only [thresholdCutRatioBoxOk, Bool.or_eq_true, decide_eq_true_eq, hne, ↓reduceIte] at hchk
  set p1l := gaussianCDFTableLo S tbl a1
  set p1h := gaussianCDFTableHi S tbl b1
  set p2l := gaussianCDFTableLo S tbl a2
  set p2h := gaussianCDFTableHi S tbl b2
  set uc := min u0 (max 0 ((U : ℤ) - 1 - ((cNum : ℤ) * (b1 + b2)) / cDen))
  set g0 := plackettJensenBoxLo G U invPiLo a1 b1 a2 b2 uc
  have hg0' := mul_le_mul_of_nonneg_left (thresholdCutProb_ge_add_plackettJensenBoxLo
    (M := (rDen : ℤ) * S ^ 2) (uc := uc) (by exact_mod_cast hG)
    (by positivity) (by simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hinvPi)
    (le_min hu0 (le_max_left _ _)) ((min_le_right _ _).trans_lt (max_lt (by omega) (by
      linarith [Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg cNum) (by omega : (0 : ℤ) ≤ b1 + b2))
        (Nat.cast_nonneg cDen)]))) ((div_le_div_of_nonneg_right
      (by exact_mod_cast min_le_left _ _) hUr.le).trans hu.1) (hu.2.trans ((div_le_one hUr).2
      (by exact_mod_cast hu1))) ht1 ht2) (by positivity : (0 : ℝ) ≤ rDen * S ^ 2)
  rw [mul_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast,
    mul_div_cancel₀ _ (by positivity)] at hg0'
  split_ifs at hchk with hCg
  · exact box_tri_branch hrDr hSr hΦ1.1 hΦ2.1 ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (abs_le.1 habs).2) hcap (by exact_mod_cast hCg) hg0' htri
  · set baseLo := min (p1h * (S : ℤ) + p2l * S - 2 * p1h * p2l) (p1h * S + p2h * S - 2 * p1h * p2h)
    have hbase : (baseLo : ℝ) ≤ (S : ℝ) ^ 2 * (Φ t₁ + Φ t₂ - 2 * Φ t₁ * Φ t₂) := by
      push_cast [baseLo]
      rcases le_total (S : ℝ) (2 * p1h) with h | h
      · exact (min_le_right _ _).trans (by nlinarith only [hΦ1.2, hΦ2.1, hΦ2.2.1, hΦ2.2.2, h])
      · exact (min_le_left _ _).trans (by nlinarith only [hΦ1.2, hΦ2.1, hΦ2.2.2, h])
    set r := √(Φ t₁ * (1 - Φ t₁) * (Φ t₂ * (1 - Φ t₂)))
    have hlin : 4 * (rNum : ℝ) * U * u1 * (r * (S : ℝ) ^ 2) ≤
        ((U : ℝ) ^ 2 + u1 ^ 2) * (g0 + (rDen - rNum) * baseLo) := by
      have h1 (t : ℝ) : 0 ≤ Φ t * (1 - Φ t) :=
        mul_nonneg (cdf_nonneg _ _) (sub_nonneg.2 (cdf_le_one _ _))
      have hv1 : (S : ℝ) ^ 2 * (Φ t₁ * (1 - Φ t₁)) ≤ (p1h : ℝ) * (S - p1l) := by
        nlinarith only [hΦ1.1, hΦ1.2, mul_nonneg hSr.le (cdf_nonneg (gaussianReal 0 1) t₁),
          mul_le_mul_of_nonneg_left (cdf_le_one (gaussianReal 0 1) t₁) hSr.le]
      refine le_of_sq_le_sq ?_ (by exact_mod_cast (of_decide_eq_true hchk).1)
      rw [mul_pow, mul_pow r, sq_sqrt (mul_nonneg (h1 t₁) (h1 t₂))]
      refine (mul_le_mul_of_nonneg_left (c := (p1h : ℝ) * (S - p1l) * (p2l * (S - p2l)))
        ((le_of_eq (by ring)).trans (mul_le_mul hv1 (by nlinarith only [hΦ2.1, hΦ2.2.2] :
          (S : ℝ) ^ 2 * (Φ t₂ * (1 - Φ t₂)) ≤ p2l * (S - p2l)) (mul_nonneg (sq_nonneg _) (h1 t₂))
          ((mul_nonneg (sq_nonneg _) (h1 t₁)).trans hv1))) (sq_nonneg _)).trans ?_
      exact_mod_cast (of_decide_eq_true hchk).2
    have hs1 : (2 * u / (1 + u ^ 2)) * ((U : ℝ) ^ 2 + u1 ^ 2) ≤ 2 * u1 * U :=
      (le_div_iff₀ (by positivity)).1 ((two_mul_div_one_add_sq_mono
        (le_trans (div_nonneg (by exact_mod_cast hu0) hUr.le) hu.1) hu.2
        ((div_le_one hUr).2 (by exact_mod_cast hu1))).trans_eq (by field_simp [hUr.ne']))
    have hmain : 2 * (rNum : ℝ) * (2 * u / (1 + u ^ 2)) * (r * (S : ℝ) ^ 2) ≤
        g0 + (rDen - rNum) * baseLo := le_of_mul_le_mul_left (a := (U : ℝ) ^ 2 + u1 ^ 2) (by
      nlinarith only [hlin, mul_le_mul_of_nonneg_right hs1
        (by positivity : (0 : ℝ) ≤ 2 * rNum * (r * S ^ 2))]) (by positivity)
    rw [sdpCutValue_eq (cdf_nonneg _ _) (cdf_le_one _ _), div_mul_eq_mul_div, div_le_iff₀ hrDr]
    exact le_of_mul_le_mul_left (by
      nlinarith only [hmain, hg0', mul_le_mul_of_nonneg_left hbase
        (sub_nonneg.2 (by exact_mod_cast hrLe : (rNum : ℝ) ≤ rDen))]) (sq_pos_of_pos hSr)

/-- Parameterized adaptive 3D box-subdivision verifier for
`(rNum / rDen) * sdpCutValue ≤ thresholdCutProb`. -/
@[expose] def thresholdCutRatioRectOk (rNum rDen G U S cNum cDen : ℕ) (invPiLo : ℤ)
    (tbl : List (ℤ × ℤ)) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, a1, b1, a2, b2, u0, u1 =>
    thresholdCutRatioBoxOk rNum rDen G U S cNum cDen invPiLo tbl a1 b1 a2 b2 u0 u1
  | fuel + 1, a1, b1, a2, b2, u0, u1 =>
    thresholdCutRatioBoxOk rNum rDen G U S cNum cDen invPiLo tbl a1 b1 a2 b2 u0 u1 ||
      if b1 - a1 ≤ u1 - u0 ∧ b2 - a2 ≤ u1 - u0 ∧ 2 ≤ u1 - u0 then
        let m := (u0 + u1) / 2
        thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel a1 b1 a2 b2 u0 m &&
          thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel a1 b1 a2 b2 m u1
      else if b2 - a2 ≤ b1 - a1 ∧ 2 ≤ b1 - a1 then
        let m := (a1 + b1) / 2
        thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel a1 m a2 b2 u0 u1 &&
          thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel m b1 a2 b2 u0 u1
      else if 2 ≤ b2 - a2 then
        let m := (a2 + b2) / 2
        thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel a1 b1 a2 m u0 u1 &&
          thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel a1 b1 m b2 u0 u1
      else false

/-- **Soundness of `thresholdCutRatioRectOk`**: adaptive 3D bisection lifts single-box ratio
verification to any grid rectangle `[-N / G, N / G] × [0, N / G] × [0, 1]`. -/
theorem thresholdCutProb_ge_ratio_of_rectOk {rNum rDen G U S n cNum cDen N : ℕ}
    {piLo piHi : ℚ} {invPiLo : ℤ} {tbl : List (ℤ × ℤ)} (fuel : ℕ)
    {a1 b1 a2 b2 u0 u1 : ℤ} {t₁ t₂ u : ℝ}
    (hok : gaussianCDFTableOk G S n piLo piHi tbl = true)
    (hpiLo : (piLo : ℝ) ≤ (√(2 * π))⁻¹) (hpiHi : (√(2 * π))⁻¹ ≤ (piHi : ℝ))
    (hrDen : 0 < rDen) (hrLe : rNum ≤ rDen) (hU : 0 < U)
    (hinvPi : (invPiLo : ℝ) / ((rDen : ℝ) * (S : ℝ) ^ 2) ≤ 1 / π) (hN : N < tbl.length)
    (ha1 : -(N : ℤ) ≤ a1) (hb1 : b1 ≤ N) (ha2 : 0 ≤ a2) (hb2 : b2 ≤ N)
    (hu0 : 0 ≤ u0) (hu1 : u1 ≤ U) (habs : |t₁| ≤ t₂) (hcap : 2 * (rDen : ℝ) * Φ t₂ ≤ rDen + rNum)
    (ht1 : (a1 : ℝ) / G ≤ t₁ ∧ t₁ ≤ (b1 : ℝ) / G) (ht2 : (a2 : ℝ) / G ≤ t₂ ∧ t₂ ≤ (b2 : ℝ) / G)
    (hu : (u0 : ℝ) / U ≤ u ∧ u ≤ (u1 : ℝ) / U)
    (htri : sdpCutValue (Φ t₁) (Φ t₂) (-(2 * u / (1 + u ^ 2))) ≤ 2 - Φ t₁ - Φ t₂)
    (hchk : thresholdCutRatioRectOk rNum rDen G U S cNum cDen invPiLo tbl fuel
      a1 b1 a2 b2 u0 u1 = true) :
    ((rNum : ℝ) / rDen) * sdpCutValue (Φ t₁) (Φ t₂) (-(2 * u / (1 + u ^ 2))) ≤
      thresholdCutProb t₁ t₂ (-(2 * u / (1 + u ^ 2))) := by
  have hok' := hok
  simp only [gaussianCDFTableOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨hG, hS⟩, _⟩ := hok'
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hbox {a1 b1 a2 b2 u0 u1 : ℤ} (ha1 : -(N : ℤ) ≤ a1) (hb1 : b1 ≤ N) (ha2 : 0 ≤ a2)
      (hb2 : b2 ≤ N) (hu0 : 0 ≤ u0) (hu1 : u1 ≤ U) (ht1 : (a1 : ℝ) / G ≤ t₁ ∧ t₁ ≤ (b1 : ℝ) / G)
      (ht2 : (a2 : ℝ) / G ≤ t₂ ∧ t₂ ≤ (b2 : ℝ) / G) (hu : (u0 : ℝ) / U ≤ u ∧ u ≤ (u1 : ℝ) / U)
      (hb : thresholdCutRatioBoxOk rNum rDen G U S cNum cDen invPiLo tbl
        a1 b1 a2 b2 u0 u1 = true) := by
    have ha1b1 : a1 ≤ b1 := by
      exact_mod_cast (div_le_div_iff_of_pos_right hGr).1 (ht1.1.trans ht1.2)
    have ha2b2 : a2 ≤ b2 := by
      exact_mod_cast (div_le_div_iff_of_pos_right hGr).1 (ht2.1.trans ht2.2)
    obtain ⟨h1l, h1h, _⟩ := cdf_bounds_of_gaussianCDFTableOk hok hpiLo hpiHi (by omega) (by omega)
      ht1.1 ht1.2
    obtain ⟨h2l, h2h, h2g⟩ := cdf_bounds_of_gaussianCDFTableOk hok hpiLo hpiHi (by omega) (by omega)
      ht2.1 ht2.2
    exact thresholdCutProb_ge_ratio_of_boxOk hG hS hrDen hrLe hU hinvPi ⟨h1l, h1h⟩
      ⟨h2l, h2h, h2g ha2⟩ hu0 hu1 habs hcap ht1 ht2 hu htri hb
  induction fuel generalizing a1 b1 a2 b2 u0 u1 with
  | zero => exact hbox ha1 hb1 ha2 hb2 hu0 hu1 ht1 ht2 hu hchk
  | succ fuel ih =>
    refine (Bool.or_eq_true_iff.1 hchk).elim
      (hbox ha1 hb1 ha2 hb2 hu0 hu1 ht1 ht2 hu) fun hrec => ?_
    split_ifs at hrec with _ _ _ <;> simp only [Bool.and_eq_true] at hrec
    · exact (le_total u ((((u0 + u1) / 2 : ℤ) : ℝ) / U)).elim
        (fun hm => ih ha1 hb1 ha2 hb2 hu0 (by omega) ht1 ht2 ⟨hu.1, hm⟩ hrec.1)
        (fun hm => ih ha1 hb1 ha2 hb2 (by omega) hu1 ht1 ht2 ⟨hm, hu.2⟩ hrec.2)
    · exact (le_total t₁ ((((a1 + b1) / 2 : ℤ) : ℝ) / G)).elim
        (fun hm => ih ha1 (by omega) ha2 hb2 hu0 hu1 ⟨ht1.1, hm⟩ ht2 hu hrec.1)
        (fun hm => ih (by omega) hb1 ha2 hb2 hu0 hu1 ⟨hm, ht1.2⟩ ht2 hu hrec.2)
    · exact (le_total t₂ ((((a2 + b2) / 2 : ℤ) : ℝ) / G)).elim
        (fun hm => ih ha1 hb1 ha2 (by omega) hu0 hu1 ht1 ⟨ht2.1, hm⟩ hu hrec.1)
        (fun hm => ih ha1 hb1 (by omega) hb2 hu0 hu1 ht1 ⟨hm, ht2.2⟩ hu hrec.2)

/-! ### Unconditional 0.85 single-edge approximation ratio (Raghavendra--Tan 2012) -/

private def certPhiList : List (ℤ × ℤ) := [
  (524288, 524288), (530824, 530825), (537358, 537359), (543889, 543890),
  (550416, 550417), (556936, 556937), (563448, 563449), (569950, 569951),
  (576442, 576443), (582921, 582922), (589385, 589386), (595834, 595835),
  (602266, 602267), (608678, 608679), (615071, 615072), (621441, 621442),
  (627789, 627790), (634111, 634112), (640407, 640409), (646676, 646677),
  (652916, 652917), (659125, 659126), (665303, 665304), (671447, 671449),
  (677558, 677559), (683632, 683633), (689669, 689670), (695669, 695670),
  (701629, 701630), (707548, 707549), (713425, 713426), (719260, 719261),
  (725050, 725051), (730796, 730797), (736495, 736496), (742148, 742149),
  (747752, 747753), (753307, 753308), (758812, 758813), (764267, 764268),
  (769669, 769671), (775020, 775021), (780317, 780318), (785559, 785561),
  (790748, 790749), (795880, 795882), (800957, 800958), (805977, 805978),
  (810939, 810941), (815844, 815846), (820691, 820693), (825478, 825480),
  (830207, 830209), (834876, 834878), (839484, 839487), (844033, 844036),
  (848521, 848524), (852947, 852951), (857313, 857318), (861617, 861623),
  (865860, 865866), (870041, 870048), (874160, 874168), (878217, 878227),
  (882213, 882224), (886146, 886159), (890017, 890032), (893827, 893844),
  (897574, 897595), (901260, 901284), (904885, 904912), (908447, 908479),
  (911949, 911986), (915389, 915432), (918768, 918819), (922087, 922145),
  (925346, 925412), (928544, 928621), (931683, 931771), (934762, 934863),
  (937782, 937898), (940743, 940877), (943646, 943799), (946491, 946666),
  (949279, 949477), (952009, 952235), (954683, 954940), (957301, 957592),
  (959863, 960193), (962369, 962743), (964821, 965243)]

/-- **Unconditional single-edge `0.85 = 17 / 20` Max-Bisection threshold-rounding ratio**
(Raghavendra--Tan SODA 2012, Theorem 1.1 / Section 5.2, threshold form). -/
theorem thresholdCutProb_ge_seventeen_twentieths_mul_sdpCutValue {t₁ t₂ ρ : ℝ} (hρ : |ρ| ≤ 1)
    (htri : sdpCutValue (Φ t₁) (Φ t₂) ρ ≤ min (Φ t₁ + Φ t₂) (2 - Φ t₁ - Φ t₂)) :
    (17 / 20 : ℝ) * sdpCutValue (Φ t₁) (Φ t₂) ρ ≤ thresholdCutProb t₁ t₂ ρ := by
  rcases le_or_gt 0 ρ with hρ0 | hρneg
  · linarith [quadrantCutProb_cdf_cdf t₁ t₂ ρ ▸ quadrantCutProb_ge_sdp_of_nonneg hρ0 (abs_le.1 hρ).2
        (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _),
      sdpCutValue_def (Φ t₁) (Φ t₂) ρ, sdpCutValue_nonneg (p₁ := Φ t₁) (p₂ := Φ t₂)
        (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _) (abs_le.1 hρ).2]
  wlog hle : |t₁| ≤ |t₂| generalizing t₁ t₂
  · rw [← quadrantCutProb_cdf_cdf, quadrantCutProb_comm hρ, quadrantCutProb_cdf_cdf,
      sdpCutValue_comm]
    exact this (by simpa [add_comm, sdpCutValue_comm, sub_sub] using htri) (le_of_not_ge hle)
  wlog ht₂0 : 0 ≤ t₂ generalizing t₁ t₂
  · rw [← thresholdCutProb_neg_neg hρ, ← sdpCutValue_one_sub_one_sub,
      ← cdf_gaussianReal_neg one_ne_zero t₁, ← cdf_gaussianReal_neg one_ne_zero t₂]
    refine this ?_ (by simpa using hle) (by linarith)
    simpa [cdf_gaussianReal_neg one_ne_zero, sdpCutValue_one_sub_one_sub, min_comm,
      show 2 - (1 - Φ t₁) - (1 - Φ t₂) = Φ t₁ + Φ t₂ by ring,
      show 1 - Φ t₁ + (1 - Φ t₂) = 2 - Φ t₁ - Φ t₂ by ring] using htri
  rw [abs_of_nonneg ht₂0] at hle
  have htri2 := htri.trans (min_le_right _ _)
  rcases le_or_gt (23 / 25 : ℝ) (Φ t₂) with htail | hcore
  · have hΦ := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    rw [← quadrantCutProb_cdf_cdf]
    exact quadrantCutProb_ge_mul_sdpCutValue_of_tail (cdf_le_one _ t₂)
      ((cdf_gaussianReal_neg one_ne_zero t₂).symm ▸ hΦ (abs_le.1 hle).1)
      (hΦ (abs_le.1 hle).2) (abs_le.1 hρ).1 hρneg.le
      (by nlinarith [cdf_le_one (gaussianReal 0 1) t₂]) htri2
  have hok : gaussianCDFTableOk 64 1048576 2 (1000000 / 2506629) (1000000 / 2506628)
      certPhiList = true := by decide +kernel
  have hpiLo : ((1000000 / 2506629 : ℚ) : ℝ) ≤ (√(2 * π))⁻¹ :=
    (le_inv_comm₀ (by norm_num) (sqrt_pos.2 two_pi_pos)).2
      (by nlinarith [pi_lt_d6, sq_sqrt two_pi_pos.le, sqrt_nonneg (2 * π)])
  have hpiHi : (√(2 * π))⁻¹ ≤ ((1000000 / 2506628 : ℚ) : ℝ) :=
    (inv_le_comm₀ (sqrt_pos.2 two_pi_pos) (by norm_num)).2
      (by nlinarith [pi_gt_d6, sq_sqrt two_pi_pos.le, sqrt_nonneg (2 * π)])
  have h90 := (cdf_bounds_of_gaussianCDFTableOk hok hpiLo hpiHi (a := 90) (b := 90)
    (t := ((90 : ℤ) : ℝ) / (64 : ℕ)) (by decide) (by decide) le_rfl le_rfl).1
  norm_num [gaussianCDFTableLo, certPhiList] at h90
  have ht2_le : t₂ ≤ (90 : ℝ) / 64 :=
    ((strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.1 (by linarith)).le
  set u := (-ρ) / (1 + √(1 - ρ ^ 2))
  have hu01 : 0 ≤ u ∧ u ≤ 1 := ⟨div_nonneg (neg_nonneg.2 hρneg.le) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 hρ).1, sqrt_nonneg (1 - ρ ^ 2)])⟩
  have hρ_eq : ρ = -(2 * u / (1 + u ^ 2)) := by
    dsimp only [u]
    field_simp [show 1 + √(1 - ρ ^ 2) ≠ 0 by positivity]
    nlinarith [sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by nlinarith [(abs_le.1 hρ).1, (abs_le.1 hρ).2])]
  rw [hρ_eq] at htri2 ⊢
  simpa only [Nat.cast_ofNat] using thresholdCutProb_ge_ratio_of_rectOk (rNum := 17) (rDen := 20)
    (G := 64) (U := 256) (S := 1048576) (cNum := 7) (cDen := 4) (N := 90)
    (invPiLo := 6999707650074) 24 (a1 := -90) (b1 := 90) (a2 := 0) (b2 := 90) (u0 := 0) (u1 := 256)
    hok hpiLo hpiHi (by decide) (by decide) (by decide)
    ((div_le_div_iff₀ (by norm_num) pi_pos).2 (by
      simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
        (by linarith [pi_lt_d6] : (6999707650074 : ℝ) * π ≤ 1 * (20 * 1048576 ^ 2))))
    (by decide) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hle
    (by simpa only [Nat.cast_ofNat] using (by linarith [hcore] : 2 * (20 : ℝ) * Φ t₂ ≤ 20 + 17))
    (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, neg_div] using
      abs_le.1 (hle.trans ht2_le))
    ⟨by simpa using ht₂0, by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht2_le⟩
    ⟨by simpa using hu01.1, by simpa using hu01.2⟩ htri2 (by decide +kernel)

/-- **Unconditional single-edge `0.85 = 17 / 20` Max-Bisection threshold-rounding ratio**
(`quadrantCutProb` form, total on `p₁, p₂ ∈ [0, 1]` including boundary biases `pᵢ ∈ {0, 1}`):
for all `p₁, p₂ ∈ [0, 1]`, `|ρ| ≤ 1`, and triangle-feasible `sdpCutValue p₁ p₂ ρ`,
`quadrantCutProb p₁ p₂ ρ ≥ (17 / 20) * sdpCutValue p₁ p₂ ρ`. -/
theorem quadrantCutProb_ge_seventeen_twentieths_mul_sdpCutValue {p₁ p₂ ρ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hρ : |ρ| ≤ 1)
    (htri : sdpCutValue p₁ p₂ ρ ≤ min (p₁ + p₂) (2 - p₁ - p₂)) :
    (17 / 20 : ℝ) * sdpCutValue p₁ p₂ ρ ≤ quadrantCutProb p₁ p₂ ρ := by
  rcases hp₁0.eq_or_lt with rfl | h10
  · rw [sdpCutValue_zero_left, quadrantCutProb_zero_left hρ hp₂0 hp₂1]; linarith
  rcases hp₁1.eq_or_lt with rfl | h11
  · rw [sdpCutValue_one_left, quadrantCutProb_one_left hρ hp₂0 hp₂1]; linarith
  rcases hp₂0.eq_or_lt with rfl | h20
  · rw [sdpCutValue_comm, sdpCutValue_zero_left, quadrantCutProb_comm hρ,
      quadrantCutProb_zero_left hρ h10.le h11.le]; linarith
  rcases hp₂1.eq_or_lt with rfl | h21
  · rw [sdpCutValue_comm, sdpCutValue_one_left, quadrantCutProb_comm hρ,
      quadrantCutProb_one_left hρ h10.le h11.le]; linarith
  have h := thresholdCutProb_ge_seventeen_twentieths_mul_sdpCutValue
    (t₁ := gaussianQuantile p₁) (t₂ := gaussianQuantile p₂) hρ
    (by rwa [cdf_gaussianQuantile ⟨h10, h11⟩, cdf_gaussianQuantile ⟨h20, h21⟩])
  rwa [← quadrantCutProb_cdf_cdf, cdf_gaussianQuantile ⟨h10, h11⟩,
    cdf_gaussianQuantile ⟨h20, h21⟩] at h

/-- **Unconditional single-edge `0.85 = 17 / 20` Max-Bisection threshold-rounding ratio**
(`gaussianQuantile` form for interior biases `p₁, p₂ ∈ (0, 1)`). -/
theorem thresholdCutProb_gaussianQuantile_ge_seventeen_twentieths_mul_sdpCutValue {p₁ p₂ ρ : ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1) (hp₂ : p₂ ∈ Ioo (0 : ℝ) 1) (hρ : |ρ| ≤ 1)
    (htri : sdpCutValue p₁ p₂ ρ ≤ min (p₁ + p₂) (2 - p₁ - p₂)) :
    (17 / 20 : ℝ) * sdpCutValue p₁ p₂ ρ ≤
      thresholdCutProb (gaussianQuantile p₁) (gaussianQuantile p₂) ρ := by
  have h := quadrantCutProb_ge_seventeen_twentieths_mul_sdpCutValue
    hp₁.1.le hp₁.2.le hp₂.1.le hp₂.2.le hρ htri
  rwa [← quadrantCutProb_cdf_cdf, cdf_gaussianQuantile hp₁, cdf_gaussianQuantile hp₂]

/-! ### Non-vacuous boundary and interior witnesses -/

private example : sdpCutValue (1 / 2) (1 / 2) (-1) = 1 ∧ sdpCutValue 0 (1 / 3) (-1) = 1 / 3 ∧
    sdpCutValue 1 (1 / 3) (-1) = 2 / 3 := by
  simp [sdpCutValue_def]; norm_num

private example : gaussianCDFTableOk 64 1048576 2 (1000000 / 2506629) (1000000 / 2506628)
    [(524288, 524288), (530824, 530825)] = true := by
  decide +kernel

private example : 0 < plackettJensenBoxLo 64 256 6999707650074 0 1 0 1 64 := by
  decide +kernel

private example : thresholdCutRatioBoxOk 17 20 64 256 1048576 7 4 6999707650074
    [(524288, 524288), (530824, 530825)] 0 1 0 1 0 4 = true := by
  decide +kernel

private example : (17 / 20 : ℝ) * sdpCutValue (1 / 2) (1 / 2) (-1) ≤
    quadrantCutProb (1 / 2) (1 / 2) (-1) :=
  quadrantCutProb_ge_seventeen_twentieths_mul_sdpCutValue (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [sdpCutValue_def])

private example : (17 / 20 : ℝ) * sdpCutValue 0 (3 / 4) (-1 / 2) ≤
    quadrantCutProb 0 (3 / 4) (-1 / 2) :=
  quadrantCutProb_ge_seventeen_twentieths_mul_sdpCutValue le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp; norm_num)

end Cslib.ForMathlib.ProbabilityTheory
