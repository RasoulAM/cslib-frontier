/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import CslibFrontier.Foundations.Probability.Gaussian.MillsRatio
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import CslibFrontier.Foundations.Probability.Gaussian.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Probability.Gaussian.HermiteExpansion
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.Probability.Gaussian.Polar
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantMono
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Correlated Gaussian Threshold Calculus

Threshold cut probabilities (`thresholdCutProb`, `quadrantCutProb`), continuity and Plackett's
derivative and sin-substitution identities for bivariate correlated standard Gaussian quadrants
(Plackett 1954), Gaussian HGR maximal correlation and positive-correlation SDP domination, and
Raghavendra--Tan (SODA 2012, arXiv:1110.1064v1, Appendix A, Lemmas A.1, A.4, A.5 and Lemma 5.4).

## Main definitions

In `namespace Cslib.ForMathlib.ProbabilityTheory`:

* `quadrantCutProb`: threshold cut probability parameterized by marginal probabilities `p₁, p₂` and
  correlation `ρ`.
* `thresholdCutProb`: threshold cut probability parameterized by thresholds `t₁, t₂` and
  correlation `ρ`.
* `plackettIntegrand`: nonsingular sin-substitution integrand for Plackett's bivariate Gaussian
  quadrant identity.

## Main results

* `continuousOn_measureReal_correlatedGaussian_setOf_le_and_le`,
  `hasDerivAt_measureReal_correlatedGaussian_setOf_le_and_le_rho`,
  `measureReal_correlatedGaussian_sin_setOf_le_and_le`: continuity, Plackett's derivative identity,
  and sin-substitution integral for bivariate correlated Gaussian quadrants.
* `abs_cov_correlatedGaussian_le`, `abs_gaussianQuadrant_sub_mul_le`,
  `quadrantCutProb_ge_sdp_of_nonneg`: 1D Gaussian HGR maximal correlation and positive-correlation
  SDP domination.
* `millsRatio_le_komatsu`, `one_sub_cdf_le_komatsu`, `thresholdCutProb_self_le_arccos`,
  `quadrantCutProb_self_le_sqrt_two_mul_sqrt`, `quadrantCutProb_le_of_bias_corr`: Raghavendra--Tan
  Appendix A bounds (Lemmas A.1, A.4, A.5 and Lemma 5.4).

## Attribution

Clean-room formalization building read-only on merged `CslibFrontier` Gaussian foundation modules
by Vincent Liew (`CDF`, `Quantile`, `Correlated`, `Quadrant`, `QuadrantDeriv`, `HermiteExpansion`,
`NoiseOperator`, `Stein`, `MillsRatio`, `Moments`, `Polar`), Samuel Schlesinger (`QuadrantMono`,
`Real`, `MillsRatio`, `Moments`, `Polar`), Abdulrahman Diaa (`MillsRatio`), and Davide Paglieri
(`Real`).

## References

* P. Raghavendra and N. Tan, *Approximating CSPs with Global Cardinality Constraints Using SDP
  Hierarchies*, SODA 2012, pp. 373--387 (arXiv:1110.1064v1, Section 5.2 and Appendix A).
* Y. Komatsu (1955), *Elementary inequalities for Mills' ratio*; R. L. Plackett (1954),
  *A reduction formula for normal multivariate integrals*, Biometrika 41, 351--360.
* [ODonnell2014], Chapter 11; [Sheppard1899]; [GoemansWilliamson1995].
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Interval Topology

namespace Cslib.ForMathlib.ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Bivariate Gaussian CDF and threshold cut probabilities -/

@[scoped grind =] theorem gaussianQuantile_one_sub {α : ℝ} (hα : α ∈ Ioo 0 1) :
    gaussianQuantile (1 - α) = -gaussianQuantile α := by
  rw [show 1 - α = Φ (-gaussianQuantile α) by
    rw [cdf_gaussianReal_neg one_ne_zero, cdf_gaussianQuantile hα], gaussianQuantile_cdf]

/-- Continuity of `ρ ↦ (correlatedGaussian ρ).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂}` on `[-1, 1]`,
including `ρ = ±1`. -/
theorem continuousOn_measureReal_correlatedGaussian_setOf_le_and_le (t₁ t₂ : ℝ) :
    ContinuousOn (fun ρ => (correlatedGaussian ρ).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂})
      (Icc (-1) 1) := by
  set γ := gaussianReal 0 1
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  let lin (ρ : ℝ) (g : ℝ × ℝ) : ℝ := ρ * g.1 + √(1 - ρ ^ 2) * g.2
  have hlin (ρ : ℝ) : Measurable (lin ρ) := by unfold lin; fun_prop
  have hS (ρ : ℝ) : MeasurableSet {g : ℝ × ℝ | g.1 ≤ t₁ ∧ lin ρ g ≤ t₂} :=
    (measurableSet_Iic.preimage measurable_fst).inter (measurableSet_le (hlin ρ) measurable_const)
  have hrepr (ρ : ℝ) : (correlatedGaussian ρ).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} =
      ∫ g, {g : ℝ × ℝ | g.1 ≤ t₁ ∧ lin ρ g ≤ t₂}.indicator (1 : ℝ × ℝ → ℝ) g ∂γ.prod γ := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t₁ ∧ p.2 ≤ t₂} :=
      (measurableSet_Iic.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_snd)
    rw [correlatedGaussian_def,
      map_measureReal_apply (measurable_fst.prodMk (hlin ρ)) hset, integral_indicator_one (hS ρ)]
    rfl
  intro ρ₀ hρ₀
  have hne : ∀ᵐ g ∂γ.prod γ, lin ρ₀ g ≠ t₂ := ae_of_ae_map (hlin ρ₀).aemeasurable <|
    (show (γ.prod γ).map (lin ρ₀) = γ by
      dsimp only [γ]
      conv_rhs => rw [← correlatedGaussian_map_snd (abs_le.2 hρ₀)]
      rw [correlatedGaussian_def, Measure.map_map measurable_snd (measurable_fst.prodMk (hlin ρ₀))]
      rfl).symm ▸ Measure.ae_ne γ t₂
  simp_rw [ContinuousWithinAt, hrepr]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun ρ => (measurable_one.indicator (hS ρ)).aestronglyMeasurable)
    (Eventually.of_forall fun ρ => ae_of_all _ fun g => by
      by_cases h : g.1 ≤ t₁ ∧ lin ρ g ≤ t₂ <;> simp [indicator, h])
    (integrable_const 1) (hne.mono fun g hg => ?_)
  have hc := ((by unfold lin; fun_prop : Continuous fun ρ => lin ρ g).continuousAt (x := ρ₀)
    ).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc (-1) 1))
  rcases hg.lt_or_gt with hlt | hgt
  · exact tendsto_const_nhds.congr'
      ((hc.eventually (Iio_mem_nhds hlt)).mono fun _ hρ => by simp [indicator, hlt.le, hρ.le])
  · exact tendsto_const_nhds.congr' ((hc.eventually (Ioi_mem_nhds hgt)).mono fun _ hρ => by
      simp [indicator, hgt.not_ge, hρ.not_ge])

/-- Probability-parameterized threshold cut probability, total on `p₁, p₂ ∈ [0, 1]`. -/
noncomputable def quadrantCutProb (p₁ p₂ ρ : ℝ) : ℝ :=
  (correlatedGaussian ρ).real {p | (Φ p.1 ≤ p₁) ≠ (Φ p.2 ≤ p₂)}
@[scoped grind =] theorem quadrantCutProb_def (p₁ p₂ ρ : ℝ) :
    quadrantCutProb p₁ p₂ ρ = (correlatedGaussian ρ).real {p | (Φ p.1 ≤ p₁) ≠ (Φ p.2 ≤ p₂)} := by
  rw [quadrantCutProb]
theorem quadrantCutProb_nonneg (p₁ p₂ ρ : ℝ) : 0 ≤ quadrantCutProb p₁ p₂ ρ := measureReal_nonneg
theorem quadrantCutProb_le_one (p₁ p₂ ρ : ℝ) : quadrantCutProb p₁ p₂ ρ ≤ 1 := measureReal_le_one
scoped grind_pattern quadrantCutProb_nonneg => quadrantCutProb p₁ p₂ ρ
scoped grind_pattern quadrantCutProb_le_one => quadrantCutProb p₁ p₂ ρ

@[scoped grind =] theorem quadrantCutProb_eq_sub_two_mul {ρ p₁ p₂ : ℝ} (hρ : |ρ| ≤ 1)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    quadrantCutProb p₁ p₂ ρ = p₁ + p₂ - 2 * gaussianQuadrant ρ p₁ p₂ := by
  have hm1 : MeasurableSet {x : ℝ | Φ x ≤ p₁} := measurable_cdf _ measurableSet_Iic
  have hm2 : MeasurableSet {x : ℝ | Φ x ≤ p₂} := measurable_cdf _ measurableSet_Iic
  set A : Set (ℝ × ℝ) := Prod.fst ⁻¹' {x | Φ x ≤ p₁}
  set B : Set (ℝ × ℝ) := Prod.snd ⁻¹' {x | Φ x ≤ p₂}
  have hmAB : MeasurableSet (A ∩ B) :=
    (hm1.preimage measurable_fst).inter (hm2.preimage measurable_snd)
  have hdisj : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) :=
    Set.disjoint_left.2 fun _ hA hB => hA.2 ⟨hA.1, hB.1⟩
  rw [quadrantCutProb_def, show {p : ℝ × ℝ | (Φ p.1 ≤ p₁) ≠ (Φ p.2 ≤ p₂)} =
      (A \ (A ∩ B)) ∪ (B \ (A ∩ B)) by ext p; simp only [A, B, mem_ofPred_eq, mem_union,
        Set.mem_sdiff, mem_inter_iff, mem_preimage]; tauto,
    measureReal_union hdisj ((hm2.preimage measurable_snd).diff hmAB),
    measureReal_sdiff inter_subset_left hmAB, measureReal_sdiff inter_subset_right hmAB,
    ← map_measureReal_apply measurable_fst hm1, correlatedGaussian_map_fst,
    measureReal_setOf_cdf_gaussianReal_le 0 one_ne_zero hp₁0 hp₁1,
    ← map_measureReal_apply measurable_snd hm2, correlatedGaussian_map_snd hρ,
    measureReal_setOf_cdf_gaussianReal_le 0 one_ne_zero hp₂0 hp₂1,
    show (correlatedGaussian ρ).real (A ∩ B) = gaussianQuadrant ρ p₁ p₂ by
      rw [gaussianQuadrant_def]; rfl]
  ring

@[simp, scoped grind =] theorem quadrantCutProb_zero_left {ρ p₂ : ℝ} (hρ : |ρ| ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) : quadrantCutProb 0 p₂ ρ = p₂ := by
  rw [quadrantCutProb_eq_sub_two_mul hρ le_rfl zero_le_one hp₂0 hp₂1, gaussianQuadrant_zero_left]
  ring
@[simp, scoped grind =] theorem quadrantCutProb_one_left {ρ p₂ : ℝ} (hρ : |ρ| ≤ 1)
    (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) : quadrantCutProb 1 p₂ ρ = 1 - p₂ := by
  rw [quadrantCutProb_eq_sub_two_mul hρ zero_le_one le_rfl hp₂0 hp₂1,
    gaussianQuadrant_one_left hρ hp₂0 hp₂1]
  ring
private theorem quadrantCutProb_eq_clamp (p₁ p₂ ρ : ℝ) :
    quadrantCutProb p₁ p₂ ρ =
      quadrantCutProb (max (min p₁ 1) 0) (max (min p₂ 1) 0) ρ := by
  have hclamp (x p : ℝ) : Φ x ≤ p ↔ Φ x ≤ max (min p 1) 0 := by
    simp only [le_max_iff, le_min_iff,
      not_le.2 (cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) x), or_false,
      cdf_le_one, and_true]
  rw [quadrantCutProb_def, quadrantCutProb_def]
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  rw [hclamp p.1 p₁, hclamp p.2 p₂]

@[scoped grind =] theorem quadrantCutProb_comm {ρ : ℝ} (hρ : |ρ| ≤ 1) (p₁ p₂ : ℝ) :
    quadrantCutProb p₁ p₂ ρ = quadrantCutProb p₂ p₁ ρ := by
  rw [quadrantCutProb_eq_clamp p₁ p₂, quadrantCutProb_eq_clamp p₂ p₁,
    quadrantCutProb_eq_sub_two_mul hρ (le_max_right _ _) (max_le (min_le_right _ _) zero_le_one)
      (le_max_right _ _) (max_le (min_le_right _ _) zero_le_one),
    quadrantCutProb_eq_sub_two_mul hρ (le_max_right _ _) (max_le (min_le_right _ _) zero_le_one)
      (le_max_right _ _) (max_le (min_le_right _ _) zero_le_one),
    gaussianQuadrant_comm hρ]
  ring

theorem quadrantCutProb_le_add_abs_sub {ρ : ℝ} (hρ : |ρ| ≤ 1) (p₁ p₂ : ℝ) :
    quadrantCutProb p₁ p₂ ρ ≤ quadrantCutProb p₁ p₁ ρ + |p₁ - p₂| := by
  let c (p : ℝ) : ℝ := max (min p 1) 0
  have hc (p : ℝ) : 0 ≤ c p ∧ c p ≤ 1 := ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  rw [quadrantCutProb_eq_clamp p₁ p₂, quadrantCutProb_eq_clamp p₁ p₁,
    quadrantCutProb_eq_sub_two_mul hρ (hc p₁).1 (hc p₁).2 (hc p₂).1 (hc p₂).2,
    quadrantCutProb_eq_sub_two_mul hρ (hc p₁).1 (hc p₁).2 (hc p₁).1 (hc p₁).2]
  have hL := (abs_le.1 (abs_gaussianQuadrant_sub_le_right hρ (c p₁) (c p₁) (c p₂))).2
  have hlip : |c p₁ - c p₂| ≤ |p₁ - p₂| := by
    rw [abs_le]
    dsimp only [c]
    constructor <;> grind
  rcases le_total (c p₁) (c p₂) with h | h
  · linarith [gaussianQuadrant_mono ρ (le_rfl : c p₁ ≤ c p₁) h, abs_of_nonpos (sub_nonpos.2 h)]
  · linarith [abs_of_nonneg (sub_nonneg.2 h)]

/-- Threshold disagreement probability `P_{(X, Y) ~ correlatedGaussian ρ}[(X ≤ t₁) ≠ (Y ≤ t₂)]`. -/
noncomputable def thresholdCutProb (t₁ t₂ ρ : ℝ) : ℝ :=
  (correlatedGaussian ρ).real {p | (p.1 ≤ t₁) ≠ (p.2 ≤ t₂)}
@[scoped grind =] theorem thresholdCutProb_def (t₁ t₂ ρ : ℝ) :
    thresholdCutProb t₁ t₂ ρ = (correlatedGaussian ρ).real {p | (p.1 ≤ t₁) ≠ (p.2 ≤ t₂)} := by
  rw [thresholdCutProb]
theorem thresholdCutProb_nonneg (t₁ t₂ ρ : ℝ) : 0 ≤ thresholdCutProb t₁ t₂ ρ := measureReal_nonneg
theorem thresholdCutProb_le_one (t₁ t₂ ρ : ℝ) : thresholdCutProb t₁ t₂ ρ ≤ 1 := measureReal_le_one
scoped grind_pattern thresholdCutProb_nonneg => thresholdCutProb t₁ t₂ ρ
scoped grind_pattern thresholdCutProb_le_one => thresholdCutProb t₁ t₂ ρ

@[simp, scoped grind =] theorem quadrantCutProb_cdf_cdf (t₁ t₂ ρ : ℝ) :
    quadrantCutProb (Φ t₁) (Φ t₂) ρ = thresholdCutProb t₁ t₂ ρ := by
  simp only [quadrantCutProb_def, thresholdCutProb_def,
    (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]
@[scoped grind =] theorem thresholdCutProb_eq_sub_two_mul {ρ : ℝ} (hρ : |ρ| ≤ 1) (t₁ t₂ : ℝ) :
    thresholdCutProb t₁ t₂ ρ = Φ t₁ + Φ t₂ - 2 * gaussianQuadrant ρ (Φ t₁) (Φ t₂) := by
  rw [← quadrantCutProb_cdf_cdf, quadrantCutProb_eq_sub_two_mul hρ (cdf_nonneg _ _) (cdf_le_one _ _)
    (cdf_nonneg _ _) (cdf_le_one _ _)]
@[simp, scoped grind =] theorem thresholdCutProb_zero_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    thresholdCutProb 0 0 ρ = arccos ρ / π := by
  rw [thresholdCutProb_eq_sub_two_mul hρ, cdf_gaussianReal_zero_zero one_ne_zero, ← one_div,
    gaussianQuadrant_half_half hρ]
  ring
@[scoped grind =] theorem thresholdCutProb_neg_neg {ρ : ℝ} (hρ : |ρ| ≤ 1) (t₁ t₂ : ℝ) :
    thresholdCutProb (-t₁) (-t₂) ρ = thresholdCutProb t₁ t₂ ρ := by
  rw [thresholdCutProb_eq_sub_two_mul hρ, thresholdCutProb_eq_sub_two_mul hρ,
    cdf_gaussianReal_neg one_ne_zero, cdf_gaussianReal_neg one_ne_zero,
    gaussianQuadrant_one_sub_one_sub hρ (cdf_nonneg _ _) (cdf_le_one _ _)
      (cdf_nonneg _ _) (cdf_le_one _ _)]
  ring

/-! ### Plackett's formula and sin-substitution identity -/

/-- Nonsingular Plackett sin-substitution integrand on `(-π / 2, π / 2)`.

Note: because Lean defines `x / 0 = 0`, `plackettIntegrand t₁ t₂ (±π / 2) = exp 0 = 1`, whereas the
continuous limit as `u → ±π / 2` is `0` for `t₁ ≠ ±t₂` (and `exp (-t₁² / 2)` for `t₁ = ±t₂`). This
removable discontinuity at the measure-zero endpoints does not affect
`measureReal_correlatedGaussian_sin_setOf_le_and_le`, but downstream Riemann-sum enclosures should
not assume continuity at `±π / 2`. -/
noncomputable def plackettIntegrand (t₁ t₂ u : ℝ) : ℝ :=
  exp (-(t₁ ^ 2 - 2 * sin u * t₁ * t₂ + t₂ ^ 2) / (2 * cos u ^ 2))
@[scoped grind =] theorem plackettIntegrand_def (t₁ t₂ u : ℝ) :
    plackettIntegrand t₁ t₂ u =
      exp (-(t₁ ^ 2 - 2 * sin u * t₁ * t₂ + t₂ ^ 2) / (2 * cos u ^ 2)) := by
  rw [plackettIntegrand]
theorem plackettIntegrand_pos (t₁ t₂ u : ℝ) : 0 < plackettIntegrand t₁ t₂ u := exp_pos _
theorem plackettIntegrand_le_one (t₁ t₂ u : ℝ) : plackettIntegrand t₁ t₂ u ≤ 1 := by
  rw [plackettIntegrand_def, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by
    nlinarith [sq_nonneg (t₁ - sin u * t₂), sq_nonneg (cos u * t₂), sin_sq_add_cos_sq u]))
    (by positivity)
scoped grind_pattern plackettIntegrand_pos => plackettIntegrand t₁ t₂ u
scoped grind_pattern plackettIntegrand_le_one => plackettIntegrand t₁ t₂ u

theorem intervalIntegrable_plackettIntegrand (t₁ t₂ a b : ℝ) :
    IntervalIntegrable (plackettIntegrand t₁ t₂) volume a b := by
  have hm : Measurable (plackettIntegrand t₁ t₂) := by unfold plackettIntegrand; fun_prop
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_pos (plackettIntegrand_pos t₁ t₂ u)]
  exact plackettIntegrand_le_one t₁ t₂ u

private theorem integrable_gaussianPDFReal_mul_linear (a : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => φ x * ((|a| + |x|) / s ^ 3)) volume :=
  (integrable_gaussianReal_iff_integrable_mul_gaussianPDFReal (μ := 0) (v := 1) one_ne_zero).1 <|
    integrable_of_abs_le_poly_gaussianReal 0 1 (by fun_prop) (C := (|a| + 1) / s ^ 3) (k := 1)
      fun x => by
        rw [abs_of_nonneg (by positivity), pow_one, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg a, abs_nonneg x]) (by positivity)

private theorem gaussianPDFReal_std_le_one (z : ℝ) : φ z ≤ 1 :=
  (gaussianPDFReal_le 0 1 z).trans <| by
    rw [NNReal.coe_one, mul_one]
    exact inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [pi_gt_three]))

private theorem norm_plackett_deriv_le {r s₀ : ℝ} (hr : |r| < 1) (hs₀ : 0 < s₀)
    (hs_ge : s₀ ≤ √(1 - r ^ 2)) (t₂ x : ℝ) :
    ‖φ x * (φ ((t₂ - r * x) / √(1 - r ^ 2)) * ((r * t₂ - x) / √(1 - r ^ 2) ^ 3))‖ ≤
      φ x * ((|t₂| + |x|) / s₀ ^ 3) := by
  have hs : 0 < √(1 - r ^ 2) := sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 hr))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), abs_div, abs_of_pos (pow_pos hs 3)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity)
    (gaussianPDFReal_std_le_one _)).trans (div_le_div₀ (by positivity)
      ((abs_sub _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg t₂]))
      (pow_pos hs₀ 3) (pow_le_pow_left₀ hs₀.le hs_ge 3))) (gaussianPDFReal_nonneg 0 1 x)

private theorem integral_Iic_plackett_deriv {ρ : ℝ} (hρ : |ρ| < 1) (t₁ t₂ : ℝ) :
    ∫ x in Iic t₁, φ x * (φ ((t₂ - ρ * x) / √(1 - ρ ^ 2)) * ((ρ * t₂ - x) / √(1 - ρ ^ 2) ^ 3)) =
      exp (-(t₁ ^ 2 - 2 * ρ * t₁ * t₂ + t₂ ^ 2) / (2 * (1 - ρ ^ 2))) /
        (2 * π * √(1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 h1ρ
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (f := fun z => (√(1 - ρ ^ 2))⁻¹ * (φ z * φ ((t₂ - ρ * z) / √(1 - ρ ^ 2))))
    (fun x _ => (((hasDerivAt_gaussianPDFReal_std x).mul ((hasDerivAt_gaussianPDFReal_std _).comp x
      (by simpa [mul_one, neg_div] using
        (((hasDerivAt_id' x).const_mul ρ).const_sub t₂).div_const √(1 - ρ ^ 2)))).const_mul
      _).congr_deriv (by
        simp only [Function.comp_apply]
        field_simp [hs.ne']
        rw [sq_sqrt h1ρ.le]
        ring))
    ((integrable_gaussianPDFReal_mul_linear t₂ hs).integrableOn.mono'
      (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x => norm_plackett_deriv_le hρ hs le_rfl t₂ x))
    (squeeze_zero (fun z => mul_nonneg (inv_nonneg.2 hs.le)
        (mul_nonneg (gaussianPDFReal_nonneg 0 1 z) (gaussianPDFReal_nonneg 0 1 _)))
      (fun z => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 z)
        (gaussianPDFReal_std_le_one _)) (inv_nonneg.2 hs.le))
      (by simpa using ((tendsto_gaussianPDFReal_atTop.comp tendsto_neg_atBot_atTop).congr
        fun z => gaussianPDFReal_neg z).const_mul (√(1 - ρ ^ 2))⁻¹)), sub_zero]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt two_pi_pos.le, ← exp_add,
    show -t₁ ^ 2 / 2 + -((t₂ - ρ * t₁) / √(1 - ρ ^ 2)) ^ 2 / 2 =
      -(t₁ ^ 2 - 2 * ρ * t₁ * t₂ + t₂ ^ 2) / (2 * (1 - ρ ^ 2)) by
    field_simp [hs.ne', h1ρ.ne']
    rw [sq_sqrt h1ρ.le]
    ring]
  ring

/-- **Plackett's derivative identity** (Plackett 1954) for `|ρ| < 1`. -/
theorem hasDerivAt_measureReal_correlatedGaussian_setOf_le_and_le_rho {ρ : ℝ} (hρ : |ρ| < 1)
    (t₁ t₂ : ℝ) :
    HasDerivAt (fun r => (correlatedGaussian r).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂})
      (exp (-(t₁ ^ 2 - 2 * ρ * t₁ * t₂ + t₂ ^ 2) / (2 * (1 - ρ ^ 2))) /
        (2 * π * √(1 - ρ ^ 2))) ρ := by
  set ρmax := (1 + |ρ|) / 2 with hρmax_def
  have hρmax : ρmax < 1 := by linarith
  have hball {r} (hr : r ∈ Metric.ball ρ ((1 - |ρ|) / 2)) : |r| ≤ ρmax := by
    rw [Metric.mem_ball, Real.dist_eq] at hr
    linarith [abs_sub_abs_le_abs_sub r ρ]
  have hs₀ : 0 < √(1 - ρmax ^ 2) := sqrt_pos.2 (sub_pos.2 (by nlinarith [abs_nonneg ρ]))
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  have hmem := Metric.ball_mem_nhds ρ (show 0 < (1 - |ρ|) / 2 by linarith)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => φ x * Φ ((t₂ - r * x) / √(1 - r ^ 2)))
    (F' := fun r x => φ x * (φ ((t₂ - r * x) / √(1 - r ^ 2)) * ((r * t₂ - x) / √(1 - r ^ 2) ^ 3)))
    (μ := volume.restrict (Iic t₁)) hmem
    (Eventually.of_forall fun _ => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((integrable_gaussianPDFReal 0 1).mul_bdd (by fun_prop : Continuous _).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun _ =>
        (norm_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _))).integrableOn
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun x r hr => norm_plackett_deriv_le ((hball hr).trans_lt hρmax) hs₀
      (sqrt_le_sqrt (by nlinarith [hball hr, abs_nonneg r, sq_abs r])) t₂ x)
    (integrable_gaussianPDFReal_mul_linear t₂ hs₀).integrableOn
    (ae_of_all _ fun x r hr => by
      have h1r : 0 < 1 - r ^ 2 :=
        sub_pos.2 ((sq_lt_one_iff_abs_lt_one r).2 ((hball hr).trans_lt hρmax))
      have hs : 0 < √(1 - r ^ 2) := sqrt_pos.2 h1r
      have hsqrt : HasDerivAt (fun u => √(1 - u ^ 2)) (-r / √(1 - r ^ 2)) r :=
        (((hasDerivAt_pow 2 r).const_sub 1).sqrt h1r.ne').congr_deriv (by field_simp [hs.ne']; ring)
      refine ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r
        (((by simpa using ((hasDerivAt_id' r).mul_const x).const_sub t₂ :
            HasDerivAt (fun u => t₂ - u * x) (-x) r).div hsqrt hs.ne').congr_deriv ?_)).const_mul
        (φ x)
      field_simp [hs.ne']
      rw [sq_sqrt h1r.le]
      ring)).2
  rw [integral_Iic_plackett_deriv hρ t₁ t₂] at hderiv
  exact hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun r hr =>
    measureReal_correlatedGaussian_setOf_le_and_le ((hball hr).trans_lt hρmax) t₁ t₂)

/-- **Plackett's sin-substitution identity** (Plackett 1954): for `θ ∈ [-π / 2, π / 2]`,
`(correlatedGaussian (sin θ)).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} = Φ t₁ * Φ t₂ + (1 / (2 * π)) *
∫ u in 0..θ, plackettIntegrand t₁ t₂ u`. -/
theorem measureReal_correlatedGaussian_sin_setOf_le_and_le (t₁ t₂ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    (correlatedGaussian (sin θ)).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} =
      Φ t₁ * Φ t₂ + (1 / (2 * π)) * ∫ u in (0 : ℝ)..θ, plackettIntegrand t₁ t₂ u := by
  have hopen : ∀ ψ ∈ Ioo (-(π / 2)) (π / 2),
      (correlatedGaussian (sin ψ)).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} =
        Φ t₁ * Φ t₂ + (1 / (2 * π)) * ∫ u in (0 : ℝ)..ψ, plackettIntegrand t₁ t₂ u := fun ψ hψ => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := ψ)
      (f := fun v => (correlatedGaussian (sin v)).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂})
      (f' := fun u => (1 / (2 * π)) * plackettIntegrand t₁ t₂ u) (fun u hu => by
        have hcos : 0 < cos u := cos_pos_of_mem_Ioo (by
          rcases mem_uIcc.1 hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
            exact ⟨by linarith [hψ.1, pi_pos], by linarith [hψ.2, pi_pos]⟩)
        refine ((hasDerivAt_measureReal_correlatedGaussian_setOf_le_and_le_rho
          ((sq_lt_one_iff_abs_lt_one _).1
            (by nlinarith [sin_sq_add_cos_sq u, sq_pos_of_pos hcos])) t₁ t₂).comp u
          (hasDerivAt_sin u)).congr_deriv ?_
        rw [show 1 - sin u ^ 2 = cos u ^ 2 by linarith [sin_sq_add_cos_sq u],
          sqrt_sq hcos.le, plackettIntegrand_def]
        field_simp [hcos.ne', pi_ne_zero])
      ((intervalIntegrable_plackettIntegrand t₁ t₂ 0 ψ).const_mul (1 / (2 * π)))
    rw [intervalIntegral.integral_const_mul, sin_zero, ← gaussianQuadrant_cdf_cdf 0 t₁ t₂,
      gaussianQuadrant_zero (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _)]
      at hftc
    linarith
  have hprim := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ))
    (intervalIntegrable_plackettIntegrand t₁ t₂ (-(π / 2)) (π / 2))
    (mem_uIcc.2 (Or.inl ⟨by linarith [pi_pos], by linarith [pi_pos]⟩))
  rw [uIcc_of_le (by linarith [pi_pos])] at hprim
  exact (Set.EqOn.of_subset_closure hopen
    ((continuousOn_measureReal_correlatedGaussian_setOf_le_and_le t₁ t₂).comp
      continuous_sin.continuousOn fun v _ => ⟨neg_one_le_sin v, sin_le_one v⟩)
    (continuousOn_const.add (continuousOn_const.mul hprim))
    Ioo_subset_Icc_self (by rw [closure_Ioo (by linarith [pi_pos])])) hθ

/-! ### Gaussian HGR maximal correlation and positive-correlation domination -/

private theorem hasSum_sub_zero {ι : Type*} [Zero ι] {f : ι → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun α : {α : ι // α ≠ 0} => f α.val) (a - f 0) := by
  classical
  have hdiff : HasSum (fun α => if α = 0 then 0 else f α) (a - f 0) :=
    (h.sub (hasSum_ite_eq (0 : ι) (f 0))).congr_fun fun α => by by_cases hα : α = 0 <;> simp [hα]
  exact ((hasSum_subtype_iff_of_support_subset (s := ({0} : Set ι)ᶜ) fun α hα => by
    intro h0; subst h0; simp at hα).2 hdiff).congr_fun fun α => by
      have : α.val ≠ 0 := α.property
      simp [this]

private theorem hasSum_hermiteCoeff_sq_ne_zero {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    HasSum (fun α : {α : Unit → ℕ // α ≠ 0} =>
        hermiteCoeff (f ∘ MeasurableEquiv.funUnique Unit ℝ) α.val ^ 2)
      (Var[f; gaussianReal 0 1]) := by
  have he := measurePreserving_funUnique (gaussianReal 0 1) Unit
  have hs := hasSum_sub_zero (hasSum_hermiteCoeff_sq (hf.comp_measurePreserving he))
  rwa [show ∫ z, (f ∘ MeasurableEquiv.funUnique Unit ℝ) z ^ 2
        ∂Measure.pi (fun _ : Unit => gaussianReal 0 1) = ∫ x, (f ^ 2) x ∂gaussianReal 0 1 from
      he.integral_comp' (f ^ 2),
    show hermiteCoeff (f ∘ MeasurableEquiv.funUnique Unit ℝ) 0 = ∫ x, f x ∂gaussianReal 0 1 by
      rw [hermiteCoeff_zero]; exact he.integral_comp' f,
    ← variance_eq_sub hf] at hs

/-- **Gaussian HGR maximal correlation** in 1D via Hermite Parseval:
`|Cov_{ρ}(f(X), g(Y))| ≤ |ρ| * √(Var(f) * Var(g))`. -/
theorem abs_cov_correlatedGaussian_le {ρ : ℝ} (hρ : |ρ| ≤ 1) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) :
    |∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ -
        (∫ x, f x ∂gaussianReal 0 1) * (∫ x, g x ∂gaussianReal 0 1)| ≤
      |ρ| * √(Var[f; gaussianReal 0 1] * Var[g; gaussianReal 0 1]) := by
  let e : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique Unit ℝ
  have he := measurePreserving_funUnique (gaussianReal 0 1) Unit
  have hF := hf.comp_measurePreserving he
  have hG := hg.comp_measurePreserving he
  have hsum : HasSum
      (fun α : Unit → ℕ => ρ ^ (α ()) * hermiteCoeff (f ∘ e) α * hermiteCoeff (g ∘ e) α)
      (∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ) := by
    have hmap := correlatedGaussianPi_map_eval (ι := Unit) ρ ()
    rw [show ∫ p, f p.1 * g p.2 ∂correlatedGaussian ρ =
        ∫ z, (f ∘ e) z * gaussianNoiseOp ρ (g ∘ e) z
          ∂Measure.pi (fun _ : Unit => gaussianReal 0 1) by
      rw [integral_mul_gaussianNoiseOp hρ hF hG, ← hmap, integral_map (by fun_prop) (by
        rw [hmap]
        exact ((hf.comp_measurePreserving ⟨measurable_fst, correlatedGaussian_map_fst ρ⟩
          ).integrable_mul (hg.comp_measurePreserving
            ⟨measurable_snd, correlatedGaussian_map_snd hρ⟩)).aestronglyMeasurable)]
      rfl]
    convert hasSum_hermiteCoeff_mul_hermiteCoeff hF (hG.gaussianNoiseOp hρ one_le_two)
      using 2 with α
    rw [hermiteCoeff_gaussianNoiseOp hρ hG, Fintype.sum_unique]
    ring
  have hsub := hasSum_sub_zero hsum
  simp only [Pi.zero_apply, pow_zero, one_mul, hermiteCoeff_zero, Function.comp_apply] at hsub
  rw [he.integral_comp' f, he.integral_comp' g] at hsub
  refine le_of_tendsto (continuous_abs.tendsto _ |>.comp hsub) (Eventually.of_forall fun s => ?_)
  have h1 : |∑ α ∈ s, ρ ^ (α.val ()) * hermiteCoeff (f ∘ e) α.val * hermiteCoeff (g ∘ e) α.val| ≤
      |ρ| * ∑ α ∈ s, |hermiteCoeff (f ∘ e) α.val| * |hermiteCoeff (g ∘ e) α.val| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    have hpos : 1 ≤ α.val () := Nat.one_le_iff_ne_zero.2 fun h0 => α.property (funext fun () => h0)
    rw [abs_mul, abs_mul, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (abs_nonneg ρ) hρ hpos).trans_eq (pow_one _)) (by positivity)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun α => |hermiteCoeff (f ∘ e) α.val|) (fun α => |hermiteCoeff (g ∘ e) α.val|)
  simp only [sq_abs] at h2
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg ρ))
  rw [sqrt_mul (variance_nonneg f _)]
  exact mul_le_mul
    (sqrt_le_sqrt (sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_hermiteCoeff_sq_ne_zero hf)))
    (sqrt_le_sqrt (sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_hermiteCoeff_sq_ne_zero hg)))
    (sqrt_nonneg _) (sqrt_nonneg _)

/-- **Gaussian HGR maximal correlation for threshold indicators**. -/
theorem abs_measureReal_correlatedGaussian_setOf_le_and_le_sub_mul_le {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (t₁ t₂ : ℝ) :
    |(correlatedGaussian ρ).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} - Φ t₁ * Φ t₂| ≤
      |ρ| * √(Φ t₁ * (1 - Φ t₁) * (Φ t₂ * (1 - Φ t₂))) := by
  have hm (t : ℝ) : MemLp ((Iic t).indicator (1 : ℝ → ℝ)) 2 (gaussianReal 0 1) :=
    MemLp.of_bound (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable 1
      (ae_of_all _ fun x => by by_cases hx : x ≤ t <;> simp [indicator, hx])
  have hint (t : ℝ) : ∫ x, (Iic t).indicator (1 : ℝ → ℝ) x ∂gaussianReal 0 1 = Φ t := by
    rw [integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hvar (t : ℝ) : Var[(Iic t).indicator (1 : ℝ → ℝ); gaussianReal 0 1] = Φ t * (1 - Φ t) := by
    rw [variance_eq_sub (hm t), show ((Iic t).indicator (1 : ℝ → ℝ)) ^ 2 = (Iic t).indicator 1 by
      funext x; by_cases hx : x ≤ t <;> simp [Pi.pow_apply, indicator, hx], hint t]
    ring
  have hprod : ∫ p, (Iic t₁).indicator 1 p.1 * (Iic t₂).indicator 1 p.2 ∂correlatedGaussian ρ =
      (correlatedGaussian ρ).real {p | p.1 ≤ t₁ ∧ p.2 ≤ t₂} := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t₁ ∧ p.2 ≤ t₂} :=
      (measurableSet_Iic.preimage measurable_fst).inter (measurableSet_Iic.preimage measurable_snd)
    rw [← integral_indicator_one hset]
    exact integral_congr_ae (ae_of_all _ fun p => by
      by_cases h1 : p.1 ≤ t₁ <;> by_cases h2 : p.2 ≤ t₂ <;> simp [indicator, h1, h2])
  have h := abs_cov_correlatedGaussian_le hρ (hm t₁) (hm t₂)
  rwa [hprod, hint t₁, hint t₂, hvar t₁, hvar t₂] at h

/-- **Gaussian HGR maximal correlation for `gaussianQuadrant`** on all `p₁, p₂ ∈ [0, 1]`. -/
theorem abs_gaussianQuadrant_sub_mul_le {ρ p₁ p₂ : ℝ} (hρ : |ρ| ≤ 1)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    |gaussianQuadrant ρ p₁ p₂ - p₁ * p₂| ≤ |ρ| * √(p₁ * (1 - p₁) * (p₂ * (1 - p₂))) := by
  rcases hp₁0.eq_or_lt with rfl | h10; · simp [gaussianQuadrant_zero_left]
  rcases hp₁1.eq_or_lt with rfl | h11; · simp [gaussianQuadrant_one_left hρ hp₂0 hp₂1]
  rcases hp₂0.eq_or_lt with rfl | h20; · simp [gaussianQuadrant_zero_right]
  rcases hp₂1.eq_or_lt with rfl | h21; · simp [gaussianQuadrant_one_right ρ hp₁0 hp₁1]
  have h := abs_measureReal_correlatedGaussian_setOf_le_and_le_sub_mul_le hρ
    (gaussianQuantile p₁) (gaussianQuantile p₂)
  rwa [← gaussianQuadrant_cdf_cdf, cdf_gaussianQuantile ⟨h10, h11⟩,
    cdf_gaussianQuantile ⟨h20, h21⟩] at h

/-- **Positive-correlation SDP domination** (`quadrantCutProb` form). -/
theorem quadrantCutProb_ge_sdp_of_nonneg {ρ p₁ p₂ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    (1 - (2 * p₁ - 1) * (2 * p₂ - 1) -
        √(1 - (2 * p₁ - 1) ^ 2) * √(1 - (2 * p₂ - 1) ^ 2) * ρ) / 2 ≤
      quadrantCutProb p₁ p₂ ρ := by
  have hρ : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hHGR := abs_gaussianQuadrant_sub_mul_le hρ hp₁0 hp₁1 hp₂0 hp₂1
  rw [abs_of_nonneg hρ0, sqrt_mul (mul_nonneg hp₁0 (sub_nonneg.2 hp₁1))] at hHGR
  have hsq (p : ℝ) : √(1 - (2 * p - 1) ^ 2) = 2 * √(p * (1 - p)) := by
    rw [show 1 - (2 * p - 1) ^ 2 = 2 ^ 2 * (p * (1 - p)) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  rw [quadrantCutProb_eq_sub_two_mul hρ hp₁0 hp₁1 hp₂0 hp₂1, hsq, hsq]
  linarith [(abs_le.1 hHGR).2]

/-! ### Raghavendra--Tan Appendix A: Lemmas A.1, A.4, A.5 and Lemma 5.4 -/

private theorem komatsu_deriv_sign {c x : ℝ} (hc2 : 2 < c) (hc4 : c < 4) (hx : 0 ≤ x) :
    0 ≤ x ^ 2 + c - 2 - x * √(x ^ 2 + c) ↔ x ≤ (c - 2) / √(4 - c) := by
  have hdiff : (x ^ 2 + c - 2) ^ 2 - (x * √(x ^ 2 + c)) ^ 2 = (c - 2) ^ 2 - (4 - c) * x ^ 2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  rw [le_div_iff₀ (sqrt_pos.2 (by linarith))]
  constructor <;> intro hle
  · have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ x * √(x ^ 2 + c))
      (show x * √(x ^ 2 + c) ≤ x ^ 2 + c - 2 by linarith) 2
    nlinarith [mul_nonneg hx (sqrt_nonneg (4 - c)), hdiff, h1,
      show (x * √(4 - c)) ^ 2 = (4 - c) * x ^ 2 by rw [mul_pow, sq_sqrt (by linarith)]; ring]
  · have h1 := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, sq_sqrt (by linarith)] at h1
    nlinarith [mul_nonneg hx (sqrt_nonneg (x ^ 2 + c)), hdiff, h1]

private theorem hasDerivAt_komatsu_gap {c x : ℝ} (hc0 : 0 < c) (hx : 0 ≤ x) :
    HasDerivAt (fun z => 2 * φ z / (z + √(z ^ 2 + c)) - (1 - Φ z))
      (φ x * ((x ^ 2 + c - 2 - x * √(x ^ 2 + c)) /
        (√(x ^ 2 + c) * (x + √(x ^ 2 + c))))) x := by
  have hr : 0 < √(x ^ 2 + c) := sqrt_pos.2 (by positivity)
  have hden : 0 < x + √(x ^ 2 + c) := by positivity
  have hd_r : HasDerivAt (fun z => √(z ^ 2 + c)) (x / √(x ^ 2 + c)) x :=
    (((hasDerivAt_pow 2 x).add_const c).sqrt (by positivity)).congr_deriv
      (by field_simp [hr.ne']; ring)
  have hd_den : HasDerivAt (fun z => z + √(z ^ 2 + c)) ((x + √(x ^ 2 + c)) / √(x ^ 2 + c)) x :=
    ((hasDerivAt_id' x).add hd_r).congr_deriv (by field_simp [hr.ne']; ring)
  refine (((by simpa [mul_assoc, neg_mul] using (hasDerivAt_gaussianPDFReal_std x).const_mul 2 :
      HasDerivAt (fun z => 2 * φ z) (-2 * x * φ x) x).div hd_den hden.ne').sub
    ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1)).congr_deriv ?_
  field_simp [hr.ne', hden.ne']
  rw [mul_add, mul_self_sqrt (by positivity : 0 ≤ x ^ 2 + c)]
  ring

/-- **Komatsu's Mills-ratio upper bound** (Komatsu 1955; Raghavendra--Tan 2012, Lemma A.1). -/
theorem millsRatio_le_komatsu {t : ℝ} (ht : 0 ≤ t) :
    millsRatio t ≤ 2 / (t + √(t ^ 2 + 8 / π)) := by
  set c : ℝ := 8 / π
  have hc2 : 2 < c := (lt_div_iff₀ pi_pos).2 (by linarith [pi_lt_four])
  have hc4 : c < 4 := (div_lt_iff₀ pi_pos).2 (by linarith [pi_gt_three])
  have hc0 : 0 < c := by linarith
  let h (x : ℝ) : ℝ := 2 * φ x / (x + √(x ^ 2 + c)) - (1 - Φ x)
  set tstar := (c - 2) / √(4 - c)
  have htstar : 0 ≤ tstar := div_nonneg (by linarith) (sqrt_nonneg _)
  have hnonneg : 0 ≤ h t := by
    rcases le_total t tstar with hle | hge
    · rw [← show h 0 = 0 by
        simp only [h, zero_add, zero_pow two_ne_zero, gaussianPDFReal_def, sub_zero,
          NNReal.coe_one, mul_one, neg_zero, zero_div, exp_zero,
          cdf_gaussianReal_zero_zero one_ne_zero]
        have hsq : √(2 * π) * √(8 / π) = 4 := by
          rw [← sqrt_mul two_pi_pos.le,
            show 2 * π * (8 / π) = 4 ^ 2 by field_simp [pi_ne_zero]; ring, sqrt_sq (by norm_num)]
        field_simp [sqrt_ne_zero'.2 two_pi_pos, sqrt_ne_zero'.2 hc0]
        linarith]
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
        (fun x hx => (hasDerivAt_komatsu_gap hc0 hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_komatsu_gap hc0 (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx => mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (div_nonneg
          ((komatsu_deriv_sign hc2 hc4 (interior_subset hx).1).2 (interior_subset hx).2)
          (by positivity [(interior_subset hx).1]))) ⟨le_rfl, htstar⟩ ⟨ht, hle⟩ ht
    · have hanti : AntitoneOn h (Ici tstar) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun x hx => (hasDerivAt_komatsu_gap hc0 (htstar.trans hx)).continuousAt.continuousWithinAt)
        (fun x hx => (hasDerivAt_komatsu_gap hc0
          (htstar.trans (interior_subset hx))).hasDerivWithinAt) fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg 0 1 x)
          (div_nonpos_of_nonpos_of_nonneg (not_lt.1 fun hlt =>
            (show tstar < x by simpa [interior_Ici] using hx).not_ge
              ((komatsu_deriv_sign hc2 hc4
                (htstar.trans (interior_subset hx))).1 hlt.le))
            (by positivity [htstar.trans (interior_subset hx)]))
      exact le_of_tendsto (by
        simpa using (squeeze_zero'
          ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
            div_nonneg (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 x)) (by positivity))
          ((eventually_ge_atTop (1 : ℝ)).mono fun x hx =>
            div_le_self (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 x))
              (by linarith [sqrt_nonneg (x ^ 2 + c)]))
          (by simpa using tendsto_gaussianPDFReal_atTop.const_mul 2)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (gaussianReal 0 1))))
        ((eventually_ge_atTop t).mono fun x hx => hanti hge (hge.trans hx) hx)
  rw [millsRatio, div_le_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero)]
  linarith [sub_nonneg.1 hnonneg,
    show 2 / (t + √(t ^ 2 + c)) * φ t = 2 * φ t / (t + √(t ^ 2 + c)) by ring]

/-- **Komatsu's Gaussian tail bound** (Raghavendra--Tan 2012, Lemma A.1). -/
theorem one_sub_cdf_le_komatsu {t : ℝ} (ht : 0 ≤ t) :
    1 - Φ t ≤ √(2 / π) * exp (-t ^ 2 / 2) / (t + √(t ^ 2 + 8 / π)) := by
  refine ((div_le_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero)).1
    (millsRatio_le_komatsu ht)).trans_eq ?_
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one, neg_div]
  rw [Real.sqrt_div' 2 pi_pos.le, Real.sqrt_mul zero_le_two]
  have hden : 0 < t + √(t ^ 2 + 8 / π) := by positivity
  field_simp [hden.ne']
  nlinarith [sq_sqrt zero_le_two]

private theorem exp_neg_sq_le_one_sub_bias_sq (t : ℝ) :
    exp (-t ^ 2) ≤ 1 - (2 * Φ t - 1) ^ 2 := by
  wlog ht : 0 ≤ t generalizing t
  · simpa [cdf_gaussianReal_neg one_ne_zero,
      show (2 * (1 - Φ t) - 1) ^ 2 = (2 * Φ t - 1) ^ 2 by ring] using this (-t) (by linarith)
  set γ := gaussianReal 0 1
  have hsub : Ioc (-t) t ×ˢ Ioc (-t) t ⊆ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (√2 * t) ^ 2} := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    change x ^ 2 + y ^ 2 ≤ (√2 * t) ^ 2
    rw [mul_pow, sq_sqrt zero_le_two]
    nlinarith
  have hsq : (γ.prod γ).real (Ioc (-t) t ×ˢ Ioc (-t) t) = (2 * Φ t - 1) ^ 2 := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← sq,
      show γ.real (Ioc (-t) t) = Φ t - Φ (-t) by
        rw [show Ioc (-t) t = Iic t \ Iic (-t) by ext x; simp,
          measureReal_sdiff (Iic_subset_Iic.2 (neg_le_self ht)) measurableSet_Iic,
          ← cdf_eq_real, ← cdf_eq_real],
      cdf_gaussianReal_neg one_ne_zero]
    ring
  have hdisk := measureReal_prod_gaussianReal_disk (a := √2 * t) (by positivity)
  rw [show -((√2 * t) ^ 2) / 2 = -t ^ 2 by rw [mul_pow, sq_sqrt zero_le_two]; ring] at hdisk
  linarith [hsq ▸ measureReal_mono (μ := γ.prod γ) hsub, hdisk]

private theorem thresholdCutProb_self_le_arccos_exp (t : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    thresholdCutProb t t (1 - ρ) ≤ arccos (1 - exp (-t ^ 2) * ρ) / π := by
  let f (r : ℝ) : ℝ := 2 * π * (Φ t - (correlatedGaussian r).real {p | p.1 ≤ t ∧ p.2 ≤ t})
  let g (r : ℝ) : ℝ := arccos (1 - exp (-t ^ 2) * (1 - r))
  let d (r : ℝ) : ℝ := -(exp (-t ^ 2 / 2) / √((1 - r) * (2 - exp (-t ^ 2) * (1 - r)))) -
    -(exp (-t ^ 2 / (1 + r)) / √(1 - r ^ 2))
  have hcont : ContinuousOn (fun r => g r - f r) (Icc 0 1) :=
    (continuous_arccos.comp (by fun_prop)).continuousOn.sub
      ((continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_measureReal_correlatedGaussian_setOf_le_and_le t t))).mono
        fun r hr => ⟨by linarith [hr.1], hr.2⟩)
  have hd {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => g x - f x) (d r) r ∧ d r ≤ 0 := by
    have h1r : 0 < 1 - r := sub_pos.2 hr.2
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h2m : 0 < 2 - exp (-t ^ 2) * (1 - r) := by
      nlinarith [exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg t))]
    have hea : exp (-t ^ 2 / 2) ^ 2 = exp (-t ^ 2) := by rw [sq, ← exp_add, add_halves]
    refine ⟨HasDerivAt.sub ?_ ?_, ?_⟩
    · refine ((hasDerivAt_arccos (by nlinarith [exp_pos (-t ^ 2)])
        (by nlinarith [exp_pos (-t ^ 2)])).comp r (((((hasDerivAt_id' r).const_sub 1).const_mul
          (exp (-t ^ 2))).const_sub 1).congr_deriv (by ring : _ = exp (-t ^ 2)))).congr_deriv ?_
      rw [show 1 - (1 - exp (-t ^ 2) * (1 - r)) ^ 2 =
            exp (-t ^ 2) * ((1 - r) * (2 - exp (-t ^ 2) * (1 - r))) by ring,
        ← hea, sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]
      field_simp [(exp_pos (-t ^ 2 / 2)).ne', (sqrt_pos.2 (mul_pos h1r h2m)).ne']
    · refine (((hasDerivAt_measureReal_correlatedGaussian_setOf_le_and_le_rho
          (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩) t t
        ).const_sub (Φ t)).const_mul (2 * π)).congr_deriv ?_
      rw [(div_eq_div_iff (by positivity) h1pr.ne').2 (by ring :
        -(t ^ 2 - 2 * r * t * t + t ^ 2) * (1 + r) = -t ^ 2 * (2 * (1 - r ^ 2)))]
      field_simp [pi_ne_zero, (sqrt_pos.2 h1r2).ne']
    · have hB : (1 + r + t ^ 2 * (1 - r)) * exp (-t ^ 2 * (1 - r) / (1 + r)) ≤ 1 + r := by
        rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
        have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (t ^ 2 * (1 - r) / (1 + r))) h1pr.le
        rwa [add_mul, div_mul_cancel₀ _ h1pr.ne', one_mul, add_comm (t ^ 2 * (1 - r)),
          mul_comm (exp _)] at h1
      have hsq : (exp (-t ^ 2 / (1 + r)) / √(1 - r ^ 2)) ^ 2 ≤
          (exp (-t ^ 2 / 2) / √((1 - r) * (2 - exp (-t ^ 2) * (1 - r)))) ^ 2 := by
        have h2e : 2 * (-t ^ 2 / (1 + r)) = -t ^ 2 + -t ^ 2 * (1 - r) / (1 + r) := by
          field_simp [h1pr.ne']
          ring
        rw [div_pow, div_pow, sq_sqrt h1r2.le, sq_sqrt (mul_pos h1r h2m).le,
          div_le_div_iff₀ h1r2 (mul_pos h1r h2m), hea, ← exp_natCast_mul, Nat.cast_ofNat, h2e,
          exp_add]
        have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (by nlinarith [add_one_le_exp (-t ^ 2)] :
            2 - exp (-t ^ 2) * (1 - r) ≤ 1 + r + t ^ 2 * (1 - r))
          (exp_pos _).le).trans hB) (mul_pos (exp_pos (-t ^ 2)) h1r).le
        nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
      exact sub_nonpos.2 (neg_le_neg (le_of_sq_le_sq hsq (by positivity)))
  have hres := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hcont
    (fun r hr => (hd (by simpa [interior_Icc] using hr)).1.hasDerivWithinAt)
    (fun r hr => (hd (by simpa [interior_Icc] using hr)).2)
    ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith : 1 - ρ ≤ 1)
  simp only [g, f, ← gaussianQuadrant_cdf_cdf,
    gaussianQuadrant_one (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _),
    sub_self, mul_zero, sub_zero, arccos_one, min_self, sub_sub_cancel] at hres
  rw [thresholdCutProb_eq_sub_two_mul (abs_le.2 ⟨by linarith, by linarith⟩), le_div_iff₀ pi_pos]
  linarith

/-- **Raghavendra--Tan Lemma A.4** (equal-bias comparison). -/
theorem thresholdCutProb_self_le_arccos (t : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    thresholdCutProb t t (1 - ρ) ≤ arccos (1 - (1 - (2 * Φ t - 1) ^ 2) * ρ) / π := by
  refine (thresholdCutProb_self_le_arccos_exp t hρ0 hρ1).trans
    (div_le_div_of_nonneg_right (arccos_le_arccos ?_) pi_pos.le)
  have h1 := exp_neg_sq_le_one_sub_bias_sq t
  nlinarith [mul_le_mul_of_nonneg_right h1 hρ0]

private theorem arccos_one_sub_two_mul_div_pi_le_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    arccos (1 - 2 * x) / π ≤ √x := by
  set θ := arccos (1 - 2 * x)
  have hθ0 := arccos_nonneg (1 - 2 * x)
  have hθpi := arccos_le_pi (1 - 2 * x)
  have hsin_sq : sin (θ / 2) ^ 2 = x := by
    have := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, cos_arccos (by linarith) (by linarith)] at this
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  have hjordan : 2 / π * (θ / 2) ≤ √x := by
    rw [← hsin_sq, sqrt_sq (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    exact mul_le_sin (by linarith) (by linarith)
  linarith [show 2 / π * (θ / 2) = θ / π by ring]

/-- Equal-bias case of Raghavendra--Tan Lemma A.5 / Lemma 5.4. -/
theorem quadrantCutProb_self_le_sqrt_two_mul_sqrt {μ ρ ε : ℝ}
    (hμ : |μ| ≤ 1) (hρ : |ρ| ≤ 1) (hε : (1 - μ ^ 2) * (1 - ρ) / 2 ≤ ε) :
    quadrantCutProb ((μ + 1) / 2) ((μ + 1) / 2) ρ ≤ √2 * √ε := by
  have hε0 : 0 ≤ ε := (div_nonneg (mul_nonneg
    (by nlinarith [(abs_le.1 hμ).1, (abs_le.1 hμ).2]) (by linarith [(abs_le.1 hρ).2]))
    (by norm_num)).trans hε
  set p := (μ + 1) / 2 with hp_def
  have hp0 : 0 ≤ p := by linarith [(abs_le.1 hμ).1]
  have hp1 : p ≤ 1 := by linarith [(abs_le.1 hμ).2]
  rcases hp0.eq_or_lt with h0 | hp0'
  · rw [← h0, quadrantCutProb_zero_left hρ le_rfl zero_le_one]; positivity
  rcases hp1.eq_or_lt with h1 | hp1'
  · rw [h1, quadrantCutProb_one_left hρ zero_le_one le_rfl, sub_self]; positivity
  rcases le_or_gt 0 ρ with hρ0 | hρneg
  · have hA4 := thresholdCutProb_self_le_arccos (gaussianQuantile p) (ρ := 1 - ρ)
      (by linarith [(abs_le.1 hρ).2]) (by linarith)
    rw [sub_sub_cancel, ← quadrantCutProb_cdf_cdf, cdf_gaussianQuantile ⟨hp0', hp1'⟩,
      show 2 * p - 1 = μ by dsimp only [p]; ring] at hA4
    have hJ := arccos_one_sub_two_mul_div_pi_le_sqrt (x := (1 - μ ^ 2) * (1 - ρ) / 2)
      (div_nonneg (mul_nonneg (by nlinarith [(abs_le.1 hμ).1, (abs_le.1 hμ).2])
        (by linarith [(abs_le.1 hρ).2])) (by norm_num))
      (by nlinarith [sq_nonneg μ, (abs_le.1 hρ).2])
    rw [show 1 - 2 * ((1 - μ ^ 2) * (1 - ρ) / 2) = 1 - (1 - μ ^ 2) * (1 - ρ) by ring] at hJ
    exact (hA4.trans hJ).trans <| (sqrt_le_sqrt hε).trans <|
      le_mul_of_one_le_left (sqrt_nonneg ε) (one_le_sqrt.2 (by norm_num))
  · have hcut_le : quadrantCutProb p p ρ ≤ 1 - μ ^ 2 := by
      rw [quadrantCutProb_eq_sub_two_mul hρ hp0 hp1 hp0 hp1]
      have hm := monotoneOn_gaussianQuadrant p p ⟨le_rfl, by norm_num⟩ (abs_le.1 hρ) (abs_le.1 hρ).1
      dsimp only at hm
      rw [gaussianQuadrant_neg_one hp0 hp1 hp1] at hm
      rcases le_total p (1 / 2) with hp | hp <;>
        nlinarith [show 4 * p * (1 - p) = 1 - μ ^ 2 by dsimp only [p]; ring,
          gaussianQuadrant_nonneg ρ p p, (le_max_left (p + p - 1) 0).trans hm]
    exact le_of_sq_le_sq (by
      rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt hε0]
      nlinarith [(abs_le.1 hμ).1, (abs_le.1 hμ).2, quadrantCutProb_nonneg p p ρ,
        quadrantCutProb_le_one p p ρ, hcut_le]) (by positivity)

/-- **Raghavendra--Tan Lemma A.5 / Lemma 5.4** (scalar bias-correlation form): for biases
`|μ₁|, |μ₂| ≤ 1` and correlation `|ρ| ≤ 1` with SDP cut value
`(1 - (μ₁ * μ₂ + √(1 - μ₁²) * √(1 - μ₂²) * ρ)) / 2 ≤ ε`,
`quadrantCutProb ((μ₁ + 1) / 2) ((μ₂ + 1) / 2) ρ ≤ (√2 + 1) * √ε`. -/
theorem quadrantCutProb_le_of_bias_corr {μ₁ μ₂ ρ ε : ℝ} (hμ₁ : |μ₁| ≤ 1) (hμ₂ : |μ₂| ≤ 1)
    (hρ : |ρ| ≤ 1)
    (hdist : (1 - (μ₁ * μ₂ + √(1 - μ₁ ^ 2) * √(1 - μ₂ ^ 2) * ρ)) / 2 ≤ ε) :
    quadrantCutProb ((μ₁ + 1) / 2) ((μ₂ + 1) / 2) ρ ≤ (√2 + 1) * √ε := by
  wlog hbias : |μ₂| ≤ |μ₁| generalizing μ₁ μ₂
  · rw [quadrantCutProb_comm hρ]
    exact this hμ₂ hμ₁ (by linarith) (le_of_not_ge hbias)
  set s₁ := √(1 - μ₁ ^ 2)
  set s₂ := √(1 - μ₂ ^ 2)
  have hs₁ : s₁ ^ 2 = 1 - μ₁ ^ 2 := sq_sqrt (by nlinarith [(abs_le.1 hμ₁).1, (abs_le.1 hμ₁).2])
  have hs₂ : s₂ ^ 2 = 1 - μ₂ ^ 2 := sq_sqrt (by nlinarith [(abs_le.1 hμ₂).1, (abs_le.1 hμ₂).2])
  have haux : (1 - μ₁ ^ 2) * (1 - ρ) / 2 ≤ ε := by
    have hrt : s₁ ≤ s₂ := sqrt_le_sqrt (by nlinarith [sq_abs μ₁, sq_abs μ₂, hbias, abs_nonneg μ₂])
    have hcs : μ₁ * μ₂ + s₁ * s₂ ≤ 1 := by
      nlinarith [sq_nonneg (μ₁ * s₂ - μ₂ * s₁), hs₁, hs₂, mul_pow s₁ s₂ 2]
    have hmul := mul_nonneg (sub_nonneg.2 (abs_le.1 hρ).2)
      (mul_nonneg (show 0 ≤ s₁ from sqrt_nonneg _) (sub_nonneg.2 hrt))
    linarith [hcs, hdist, hmul, show (1 - (μ₁ * μ₂ + s₁ * s₂ * ρ)) - (1 - μ₁ ^ 2) * (1 - ρ) =
      (1 - (μ₁ * μ₂ + s₁ * s₂)) + (1 - ρ) * (s₁ * (s₂ - s₁)) + (s₁ ^ 2 - (1 - μ₁ ^ 2)) * (1 - ρ)
      by ring, show (s₁ ^ 2 - (1 - μ₁ ^ 2)) * (1 - ρ) = 0 by rw [hs₁, sub_self, zero_mul] ]
  have hε0 : 0 ≤ ε := (div_nonneg (mul_nonneg
    (by nlinarith [(abs_le.1 hμ₁).1, (abs_le.1 hμ₁).2]) (by linarith [(abs_le.1 hρ).2]))
    (by norm_num)).trans haux
  have hbias_diff : |(μ₁ + 1) / 2 - (μ₂ + 1) / 2| ≤ √ε := by
    rw [show (μ₁ + 1) / 2 - (μ₂ + 1) / 2 = (μ₁ - μ₂) / 2 by ring]
    refine le_of_sq_le_sq ?_ (sqrt_nonneg ε)
    rw [sq_abs, sq_sqrt hε0]
    nlinarith [sq_nonneg (s₁ - s₂), hs₁, hs₂, mul_nonneg (sub_nonneg.2 (abs_le.1 hρ).2)
      (mul_nonneg (show 0 ≤ s₁ from sqrt_nonneg _) (show 0 ≤ s₂ from sqrt_nonneg _)), hdist]
  linarith [quadrantCutProb_le_add_abs_sub hρ ((μ₁ + 1) / 2) ((μ₂ + 1) / 2),
    quadrantCutProb_self_le_sqrt_two_mul_sqrt hμ₁ hρ haux, hbias_diff]

/-! ### Boundary and non-vacuity witnesses -/

private example : thresholdCutProb 0 0 0 = 1 / 2 ∧ thresholdCutProb 0 0 (-1) = 1 ∧
    quadrantCutProb 0 1 0 = 1 ∧ quadrantCutProb 1 1 (-1) = 0 :=
  ⟨by rw [thresholdCutProb_zero_zero (by norm_num), arccos_zero]; field_simp [pi_ne_zero],
   by rw [thresholdCutProb_zero_zero (by norm_num), arccos_neg_one, div_self pi_ne_zero],
   quadrantCutProb_zero_left (by norm_num) zero_le_one le_rfl,
   by rw [quadrantCutProb_one_left (by norm_num) zero_le_one le_rfl, sub_self]⟩

end Cslib.ForMathlib.ProbabilityTheory
