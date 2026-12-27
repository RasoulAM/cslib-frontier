/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.EventCount
import CslibFrontier.Probability.FiniteSampleInformation.Estimation
import CslibFrontier.Probability.MeanSquareEstimation

/-!
# Seeded extractor, expected event count, finite-sample estimation, and mean-square estimation tests

Consolidated tests for strong extractors and seedless failure, dependent
event-count bounds, unbiased finite-sample polynomial estimation, and
`ℝ≥0∞`-valued linear and affine mean squared error estimation (including
heavy-tailed Pareto observations and hypothesis boundary counterexamples).
-/

set_option linter.privateModule false

/-! ## Seeded extractors: concrete instances, a satisfiable entropy hypothesis and seedless
failure. -/
namespace Section_Extractor
namespace CslibFrontierTests.Extractor

open Cslib Cslib.Probability Cslib.Probability.PMF

/-- Multiplying a 4-bit source by a random `1 × 4` Boolean matrix is a strong
`(3, 1 / 4)`-extractor: `1 + 2 log₂ 2 = 3`. -/
theorem linearHash_isStrongExtractor :
    IsStrongExtractor (fun (x : BitString 4) (rows : Fin 1 → BitString 4) =>
      BitString.LinearHash.hash rows x) 3 (1 / 4) := by
  have h := BitString.LinearHash.isStrongExtractor 4 1 (δ := 1 / 2) (by norm_num) (k := 3)
    (by norm_num [Real.logb_self_eq_one])
  norm_num at h ⊢
  exact h

-- The entropy hypothesis is satisfiable: the uniform 4-bit source has min-entropy 4.
example :
    dist ((PMF.uniformOfFintype (BitString 4)).bind fun x =>
        (PMF.uniformOfFintype (Fin 1 → BitString 4)).map fun rows =>
          (rows, BitString.LinearHash.hash rows x))
      (PMF.uniformOfFintype ((Fin 1 → BitString 4) × BitString 1)) ≤ 1 / 4 := by
  refine linearHash_isStrongExtractor _ ?_
  rw [minEntropy_uniformOfFintype, BitString.logb_card]
  norm_num

-- Strong extractors are extractors.
example :
    IsExtractor (fun (x : BitString 4) (rows : Fin 1 → BitString 4) =>
      BitString.LinearHash.hash rows x) 3 (1 / 4) :=
  linearHash_isStrongExtractor.isExtractor

-- Without a seed, reading the first bit of a 3-bit source fails for 2-sources.
example : ¬ IsExtractor (fun (x : BitString 3) (_ : Unit) => x 0) 2 (1 / 4) := by
  have h := not_isExtractor_bool_of_subsingleton (Input := BitString 3) (Seed := Unit)
    (fun x _ => x 0) (ε := 1 / 4) (by norm_num)
  rw [BitString.logb_card] at h
  norm_num at h
  exact h

end CslibFrontierTests.Extractor
end Section_Extractor

/-! ## Expected event counts -/
namespace Section_EventCount
namespace CslibFrontierTests.EventCount

open Cslib.Probability MeasureTheory
open scoped ENNReal

-- The PMF interface does not introduce a finite or measurable sample-space requirement.
example (μ : PMF ℕ) :
    ∑' ω, μ ω * ((([] : List ℕ).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) ≤ 0 := by
  have h := PMF.tsum_mul_countP_le μ (fun ω x => ω = x) 0 [] (by simp)
  simpa only [List.length_nil, Nat.cast_zero, zero_mul] using h

-- Both list entries describe the same event, so they are completely dependent.
example :
    ∑' ω : Bool, PMF.uniformOfFintype Bool ω *
      ((([false, false] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) ≤ 1 := by
  have h := PMF.tsum_mul_countP_le (PMF.uniformOfFintype Bool)
    (fun ω x : Bool => ω = x) (1 / 2) [false, false] (by
      intro x _
      change (PMF.uniformOfFintype Bool).toOuterMeasure {x} ≤ 1 / 2
      rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
        Fintype.card_bool, Nat.cast_ofNat, one_div])
  refine h.trans ?_
  change (2 : ℝ≥0∞) * (1 / 2) ≤ 1
  rw [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The upper bound above is attained; treating the list as a set would incorrectly halve it.
example :
    ∑' ω : Bool, PMF.uniformOfFintype Bool ω *
      ((([false, false] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞) = 1 := by
  rw [tsum_fintype, Fintype.sum_bool]
  norm_num [PMF.uniformOfFintype_apply]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

-- The general measure statement requires neither probability normalization nor independence.
example :
    Measurable (fun ω : Bool =>
      ((([true, true] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞)) ∧
      (∫⁻ ω : Bool,
        ((([true, true] : List Bool).countP fun x => decide (ω = x) : ℕ) : ℝ≥0∞)
          ∂(Measure.dirac true + Measure.dirac true)) ≤ 4 := by
  have h := measurable_and_lintegral_countP_le (Measure.dirac true + Measure.dirac true)
    (fun ω x : Bool => ω = x) 2 [true, true]
    (fun _ _ => MeasurableSet.of_discrete) (by
      intro x hx
      have hx' : x = true := by simpa using hx
      subst x
      simp
      norm_num)
  refine ⟨h.1, h.2.trans ?_⟩
  change (2 : ℝ≥0∞) * 2 ≤ 4
  norm_num

end CslibFrontierTests.EventCount
end Section_EventCount

/-! ## Checked examples for finite-sample unbiased estimation -/
namespace Section_FiniteSampleEstimation
noncomputable section

open Cslib.Probability.FiniteSampleInformation

/-- A statistic estimating a single outcome's squared mass. -/
def collisionAt (v : Fin 2 → Bool) : ℝ := if v 0 = false ∧ v 1 = false then 1 else 0

example (p : Bool → ℝ) : Estimation.expectation p 2 collisionAt = p false ^ 2 := by
  simp [Estimation.expectation, collisionAt, pow_two]

-- A zero-sample statistic is constant, with no probability positivity assumption.
example (p : Bool → ℝ) : Estimation.expectation p 0 (fun _ => (-3 : ℝ)) = -3 := rfl

-- The converse actually supplies a statistic with the prescribed number of tasks.
example : ∃ g : (Fin 3 → Bool) → ℝ,
    ∀ p : Convexity.StdSimplex ℝ Bool,
      Estimation.expectation p.weights 3 g = p.weights false ^ 2 - 2 * p.weights true := by
  let P : MvPolynomial Bool ℝ := MvPolynomial.X false ^ 2 -
    MvPolynomial.C 2 * MvPolynomial.X true
  obtain ⟨g, hg⟩ := Estimation.polynomial_unbiased P 3 (by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by norm_num)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by norm_num))
  refine ⟨g, fun p => ?_⟩
  simpa [P] using hg p
end
end Section_FiniteSampleEstimation

/-! ## Mean squared error estimation: heavy-tailed Pareto witness and hypothesis boundaries -/
namespace Section_MeanSquareEstimation
noncomputable section

open Cslib.Probability MeasureTheory Matrix
open scoped ENNReal

/-- Uniform probability measure on `(0, 1) ⊂ ℝ`. -/
def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Heavy-tailed Pareto observation `X₀(ω) = ω⁻¹` (`∉ L²(Uniform(0, 1))`). -/
def paretoObs : Fin 1 → ℝ → ℝ :=
  fun _ ω => ω⁻¹

/-- Zero-mean, unit-variance Rademacher noise `η(ω) = ±1` on `(0, 1)`. -/
def rademacherNoise (ω : ℝ) : ℝ :=
  if ω ≤ (1 / 2 : ℝ) then 1 else -1

/-- Target `Y₀(ω) = ω⁻¹ + η(ω)` with unique finite-MSE linear estimator `A = !![1]` and unique
optimal affine estimator `(A, b) = (!![1], 0)`. -/
def noisyTarget : Fin 1 → ℝ → ℝ :=
  fun _ ω => ω⁻¹ + rademacherNoise ω

instance isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure where
  measure_univ := by simp [uniformUnitMeasure, Real.volume_Ioo]

theorem not_integrable_inv_sq_uniformUnitMeasure :
    ¬ Integrable (fun ω : ℝ => (ω⁻¹) ^ 2) uniformUnitMeasure := by
  intro hint
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ ω, (ω⁻¹) ^ 2 ∂uniformUnitMeasure)
  let M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hε_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hsub : Set.Ioo (0 : ℝ) M⁻¹ ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (inv_le_one_of_one_le₀ hM_ge)⟩
  have hint_on : IntegrableOn (fun ω : ℝ => (ω⁻¹) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := hint
  have hupper : (∫ ω in Set.Ioo (0 : ℝ) M⁻¹, (ω⁻¹) ^ 2) ≤ ∫ ω, (ω⁻¹) ^ 2 ∂uniformUnitMeasure :=
    setIntegral_mono_set hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hconst : IntegrableOn (fun _ : ℝ => M ^ 2) (Set.Ioo (0 : ℝ) M⁻¹) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hlower : (∫ _ in Set.Ioo (0 : ℝ) M⁻¹, M ^ 2) ≤ ∫ ω in Set.Ioo (0 : ℝ) M⁻¹, (ω⁻¹) ^ 2 :=
    setIntegral_mono_on hconst (hint_on.mono_set hsub) measurableSet_Ioo fun x hx =>
      pow_le_pow_left₀ hM_pos.le ((le_inv_comm₀ hM_pos hx.1).mpr hx.2.le) 2
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hε_pos.le, smul_eq_mul, sq, inv_mul_cancel_left₀ hM_pos.ne'] at hlower
  linarith

theorem rademacherNoise_sq (ω : ℝ) : rademacherNoise ω ^ 2 = 1 := by
  dsimp [rademacherNoise]
  split_ifs <;> norm_num

theorem memLp_rademacherNoise : MemLp rademacherNoise 2 uniformUnitMeasure := by
  refine MemLp.of_bound
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp [rademacherNoise]
  split_ifs <;> norm_num

theorem integral_rademacherNoise_eq_zero : ∫ ω, rademacherNoise ω ∂uniformUnitMeasure = 0 := by
  have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 :=
    (Set.Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ => hx₁.2.not_gt hx₂.1
  have hint : IntegrableOn rademacherNoise (Set.Ioo (0 : ℝ) 1) volume :=
    memLp_rademacherNoise.integrable one_le_two
  change ∫ ω in Set.Ioo (0 : ℝ) 1, rademacherNoise ω = 0
  rw [hunion] at hint ⊢
  rw [setIntegral_union hdisj measurableSet_Ioo hint.left_of_union hint.right_of_union,
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ))
      (fun ω hω => by dsimp [rademacherNoise]; split_ifs <;> linarith [hω.2]),
    setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (-1 : ℝ))
      (fun ω hω => by dsimp [rademacherNoise]; split_ifs <;> linarith [hω.1]),
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    Real.volume_Ioc, Real.volume_Ioo]
  norm_num

theorem not_memLp_pareto_residual {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 ≠ 1)
    (d : Fin 1 → ℝ) :
    ¬ MemLp (fun ω => noisyTarget 0 ω - (∑ n : Fin 1, C 0 n * paretoObs n ω + d 0))
        2 uniformUnitMeasure := by
  intro hm
  have hδ : (1 - C 0 0) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hC.symm)
  have hηd : Integrable (fun ω => (rademacherNoise ω - d 0) ^ 2) uniformUnitMeasure :=
    (memLp_rademacherNoise.sub (memLp_const (d 0))).integrable_sq
  have hdom : Integrable (fun ω =>
      2 * (noisyTarget 0 ω - (∑ n : Fin 1, C 0 n * paretoObs n ω + d 0)) ^ 2 +
        2 * (rademacherNoise ω - d 0) ^ 2) uniformUnitMeasure :=
    (hm.integrable_sq.const_mul 2).add (hηd.const_mul 2)
  have hscaled : Integrable (fun ω : ℝ => (1 - C 0 0) ^ 2 * (ω⁻¹) ^ 2) uniformUnitMeasure := by
    refine hdom.mono' ((measurable_inv.aestronglyMeasurable.pow 2).const_mul _)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [noisyTarget, paretoObs, Fin.sum_univ_one, Fin.isValue]
    nlinarith [sq_nonneg (((1 - C 0 0) * ω⁻¹ + (rademacherNoise ω - d 0)) +
      (rademacherNoise ω - d 0))]
  have hinv := hscaled.const_mul (((1 - C 0 0) ^ 2)⁻¹)
  simp only [inv_mul_cancel_left₀ hδ] at hinv
  exact not_integrable_inv_sq_uniformUnitMeasure hinv

/-- Regression test on `Uniform(0, 1)` with heavy-tailed Pareto observation `ω⁻¹`:
`A_opt = !![1]` has `linearError = 1` and `affineError = 1`, whereas every wrong slope `C 0 0 ≠ 1`
evaluates to `⊤` (never collapsing to `0` or beating `!![1]`), and `(!![1], 0)` is globally optimal
across all linear and affine estimators. -/
theorem pareto_uniform_heavy_tail_no_zero_collapse :
    linearError uniformUnitMeasure noisyTarget paretoObs !![1] = 1 ∧
    affineError uniformUnitMeasure noisyTarget paretoObs !![1] 0 = 1 ∧
    (∀ C : Matrix (Fin 1) (Fin 1) ℝ, C 0 0 ≠ 1 →
      linearError uniformUnitMeasure noisyTarget paretoObs C = ⊤ ∧
      linearError uniformUnitMeasure noisyTarget paretoObs !![1] <
        linearError uniformUnitMeasure noisyTarget paretoObs C ∧
      ∀ d : Fin 1 → ℝ, affineError uniformUnitMeasure noisyTarget paretoObs C d = ⊤) ∧
    (∀ B : Matrix (Fin 1) (Fin 1) ℝ,
      linearError uniformUnitMeasure noisyTarget paretoObs !![1] ≤
        linearError uniformUnitMeasure noisyTarget paretoObs B) ∧
    (∀ (B : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      affineError uniformUnitMeasure noisyTarget paretoObs !![1] 0 ≤
        affineError uniformUnitMeasure noisyTarget paretoObs B b) := by
  have haff_true (b : Fin 1 → ℝ) :
      affineError uniformUnitMeasure noisyTarget paretoObs !![1] b =
        ENNReal.ofReal (1 + b 0 ^ 2) := by
    have hm : MemLp (fun ω => rademacherNoise ω - b 0) 2 uniformUnitMeasure :=
      memLp_rademacherNoise.sub (memLp_const (b 0))
    have hres : (fun ω => noisyTarget 0 ω - (∑ n : Fin 1, (!![1] : Matrix (Fin 1) (Fin 1) ℝ) 0 n *
        paretoObs n ω + b 0)) = fun ω => rademacherNoise ω - b 0 := by
      ext ω; simp [noisyTarget, paretoObs]
    have heq : ∫ ω, (rademacherNoise ω - b 0) ^ 2 ∂uniformUnitMeasure = 1 + b 0 ^ 2 := by
      have hpoint : (fun ω => (rademacherNoise ω - b 0) ^ 2) =
          fun ω => (1 + b 0 ^ 2) - 2 * b 0 * rademacherNoise ω := by
        ext ω; linear_combination rademacherNoise_sq ω
      rw [hpoint, integral_sub (integrable_const _)
        ((memLp_rademacherNoise.integrable one_le_two).const_mul _),
        integral_const_mul, integral_rademacherNoise_eq_zero]
      simp
    have hlin_aux :
        eLpNorm (fun ω => rademacherNoise ω - b 0) 2 uniformUnitMeasure ^ 2 =
          linearError uniformUnitMeasure (fun _ : Fin 1 => fun ω => rademacherNoise ω - b 0)
            (fun _ : Fin 1 => fun _ : ℝ => (0 : ℝ)) 0 := by
      simp [linearError]
    rw [affineError, Fin.sum_univ_one, hres, hlin_aux,
      linearError_eq_ofReal_integral (fun _ => hm) (fun _ => memLp_const 0)]
    simpa using congrArg ENNReal.ofReal heq
  have haff0 : affineError uniformUnitMeasure noisyTarget paretoObs !![1] 0 = 1 := by
    simpa using haff_true 0
  have hlin1 : linearError uniformUnitMeasure noisyTarget paretoObs !![1] = 1 := by
    simpa [linearError, affineError] using haff0
  have htop_aff {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 ≠ 1) (d : Fin 1 → ℝ) :
      affineError uniformUnitMeasure noisyTarget paretoObs C d = ⊤ :=
    top_unique <| not_lt.1 <| (affineError_lt_top_iff C d).not.2 <|
      not_forall.2 ⟨0, not_memLp_pareto_residual hC d⟩
  have htop_lin {C : Matrix (Fin 1) (Fin 1) ℝ} (hC : C 0 0 ≠ 1) :
      linearError uniformUnitMeasure noisyTarget paretoObs C = ⊤ := by
    simpa [linearError, affineError] using htop_aff hC 0
  refine ⟨hlin1, haff0, fun C hC => ⟨htop_lin hC, ?_, htop_aff hC⟩, fun B => ?_, fun B b => ?_⟩
  · rw [hlin1, htop_lin hC]; exact ENNReal.one_lt_top
  · by_cases hB : B 0 0 = 1
    · have hBeq : B = !![1] := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using hB
      rw [hBeq]
    · rw [htop_lin hB]; exact le_top
  · by_cases hB : B 0 0 = 1
    · have hBeq : B = !![1] := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using hB
      rw [hBeq, haff0, haff_true b, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (b 0)])
    · rw [htop_aff hB b]; exact le_top

-- Unconditional existence of best linear and affine estimates applies directly to the heavy-tailed
-- Pareto system even though neither `noisyTarget` nor `paretoObs` lies in `L²`, and
-- `linearError_eq_lintegral` / `affineError_eq_lintegral` hold on all measurable heavy tails.
example :
    (∃ A, ∀ C, linearError uniformUnitMeasure noisyTarget paretoObs A ≤
      linearError uniformUnitMeasure noisyTarget paretoObs C) ∧
    (∃ A b, ∀ C d, affineError uniformUnitMeasure noisyTarget paretoObs A b ≤
      affineError uniformUnitMeasure noisyTarget paretoObs C d) ∧
    linearError uniformUnitMeasure noisyTarget paretoObs !![0] =
      ∫⁻ ω, ENNReal.ofReal (∑ k : Fin 1, (noisyTarget k ω - 0) ^ 2) ∂uniformUnitMeasure ∧
    affineError uniformUnitMeasure noisyTarget paretoObs !![0] (fun _ => 1) =
      ∫⁻ ω, ENNReal.ofReal (∑ k : Fin 1, (noisyTarget k ω - 1) ^ 2) ∂uniformUnitMeasure := by
  have hY (k : Fin 1) : AEStronglyMeasurable (noisyTarget k) uniformUnitMeasure :=
    measurable_inv.aestronglyMeasurable.add memLp_rademacherNoise.aestronglyMeasurable
  have hX (n : Fin 1) : AEStronglyMeasurable (paretoObs n) uniformUnitMeasure :=
    measurable_inv.aestronglyMeasurable
  refine ⟨exists_forall_linearError_le, exists_forall_affineError_le, ?_, ?_⟩
  · simpa using linearError_eq_lintegral hY hX !![0]
  · simpa using affineError_eq_lintegral hY hX !![0] (fun _ => 1)

-- Checked finite-second-moment instance exercising `linearError_eq_sub_integral`,
-- `linearError_eq_trace`, `affineError_eq_trace`, and `affineError_lt_linearError_iff` in `ℝ≥0∞`:
-- for `Y₀(ω) = rademacherNoise ω + 2` and `X₀(ω) = 0` on `Uniform(0, 1)`, the best linear estimate
-- `C = 0` has nonzero mean error `2` and `linearError = 5`, while the best affine estimate
-- `(A, b) = (0, 2)` achieves `affineError = 1 < 5`.
example :
    let Y : Fin 1 → ℝ → ℝ := fun _ ω => rademacherNoise ω + 2
    let X : Fin 1 → ℝ → ℝ := 0
    linearError uniformUnitMeasure Y X 0 = 5 ∧
    affineError uniformUnitMeasure Y X 0 (fun _ => 2) = 1 ∧
    linearError uniformUnitMeasure Y X 0 =
      ENNReal.ofReal (∫ ω, ∑ k : Fin 1, Y k ω ^ 2 ∂uniformUnitMeasure -
        ∫ _ : ℝ, ∑ _ : Fin 1, (0 : ℝ) ^ 2 ∂uniformUnitMeasure) ∧
    linearError uniformUnitMeasure Y X 0 =
      ENNReal.ofReal ((momentMatrix uniformUnitMeasure Y Y).trace -
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) * momentMatrix uniformUnitMeasure X Y).trace) ∧
    affineError uniformUnitMeasure Y X 0 (fun _ => 2) =
      ENNReal.ofReal ((covarianceMatrix uniformUnitMeasure Y Y).trace -
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) * covarianceMatrix uniformUnitMeasure X Y).trace) ∧
    affineError uniformUnitMeasure Y X 0 (fun _ => 2) < linearError uniformUnitMeasure Y X 0 := by
  intro Y X
  have hY (k : Fin 1) : MemLp (Y k) 2 uniformUnitMeasure :=
    memLp_rademacherNoise.add (memLp_const 2)
  have hX (n : Fin 1) : MemLp (X n) 2 uniformUnitMeasure := MemLp.zero
  have hlin0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) * momentMatrix uniformUnitMeasure X X =
      momentMatrix uniformUnitMeasure Y X := by
    ext k n
    simp [momentMatrix, X]
  have hcov0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) * covarianceMatrix uniformUnitMeasure X X =
      covarianceMatrix uniformUnitMeasure Y X := by
    ext k n
    simp [covarianceMatrix, X]
  have hmean : ∫ ω, Y 0 ω ∂uniformUnitMeasure = 2 := by
    have hadd := integral_add (memLp_rademacherNoise.integrable one_le_two)
      (integrable_const (2 : ℝ))
    simpa [Y, integral_rademacherNoise_eq_zero, Measure.real] using hadd
  have hb (k : Fin 1) : (2 : ℝ) = ∫ ω, Y k ω ∂uniformUnitMeasure -
      ∑ n : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) k n * ∫ ω, X n ω ∂uniformUnitMeasure := by
    rw [Fin.eq_zero k, hmean]
    simp
  have hlin5 : linearError uniformUnitMeasure Y X 0 = 5 := by
    rw [linearError_eq_ofReal_integral hY hX]
    have hpt : (fun ω => ∑ k : Fin 1, (Y k ω - ∑ n : Fin 1,
        (0 : Matrix (Fin 1) (Fin 1) ℝ) k n * X n ω) ^ 2) =
        fun ω => (5 : ℝ) + 4 * rademacherNoise ω := by
      ext ω
      simp only [Y, Fin.sum_univ_one, Matrix.zero_apply, zero_mul, sub_zero]
      linear_combination rademacherNoise_sq ω
    rw [hpt, integral_add (integrable_const _)
      ((memLp_rademacherNoise.integrable one_le_two).const_mul _),
      integral_const_mul, integral_rademacherNoise_eq_zero]
    simp [Measure.real]
  have haff1 : affineError uniformUnitMeasure Y X 0 (fun _ => 2) = 1 := by
    rw [affineError_eq_ofReal_integral hY hX]
    have hpt : (fun ω => ∑ k : Fin 1, (Y k ω - (∑ n : Fin 1,
        (0 : Matrix (Fin 1) (Fin 1) ℝ) k n * X n ω + 2)) ^ 2) = fun _ => (1 : ℝ) := by
      ext ω
      simp [Y, rademacherNoise_sq]
    rw [hpt]
    simp [Measure.real]
  refine ⟨hlin5, haff1, ?_, linearError_eq_trace hY hX hlin0, affineError_eq_trace hY hX hcov0 hb,
    ?_⟩
  · simpa [X] using linearError_eq_sub_integral hY hX hlin0
  · rw [affineError_lt_linearError_iff hY hX ((forall_affineError_le_iff hY hX 0 _).2 ⟨hcov0, hb⟩)
      ((forall_linearError_le_iff hY hX 0).2 hlin0)]
    exact ⟨0, by simp [hmean]⟩

-- Boundary witness certifying `hX : ∀ n, MemLp (X n) 2 μ` is non-droppable in
-- `forall_linearError_le_iff_orthogonal`, `forall_linearError_le_iff`,
-- `linearError_eq_ofReal_integral`, `linearError_eq_sub_integral`, and `linearError_eq_trace`:
-- with `Y = 0` (`MemLp` holds) and `X = paretoObs` (`∉ L²`), `A = !![1]` satisfies the normal and
-- orthogonality equations via `integral_undef = 0`, yet `linearError = ⊤` is neither optimal nor
-- equal to `ENNReal.ofReal (...) = 0`.
example :
    let Y : Fin 1 → ℝ → ℝ := 0
    (∀ k, MemLp (Y k) 2 uniformUnitMeasure) ∧
    (∀ k n, ∫ ω, (Y k ω - ∑ i, (!![1] : Matrix (Fin 1) (Fin 1) ℝ) k i * paretoObs i ω) *
      paretoObs n ω ∂uniformUnitMeasure = 0) ∧
    (!![1] : Matrix (Fin 1) (Fin 1) ℝ) * momentMatrix uniformUnitMeasure paretoObs paretoObs =
      momentMatrix uniformUnitMeasure Y paretoObs ∧
    linearError uniformUnitMeasure Y paretoObs !![1] = ⊤ ∧
    linearError uniformUnitMeasure Y paretoObs !![1] ≠
      ENNReal.ofReal (∫ ω, ∑ k : Fin 1, (Y k ω - ∑ n : Fin 1,
        (!![1] : Matrix (Fin 1) (Fin 1) ℝ) k n * paretoObs n ω) ^ 2 ∂uniformUnitMeasure) ∧
    linearError uniformUnitMeasure Y paretoObs !![1] ≠
      ENNReal.ofReal ((momentMatrix uniformUnitMeasure Y Y).trace -
        ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) * momentMatrix uniformUnitMeasure paretoObs Y).trace) ∧
    ¬ ∀ C, linearError uniformUnitMeasure Y paretoObs !![1] ≤
        linearError uniformUnitMeasure Y paretoObs C := by
  intro Y
  have hint0 : ∫ ω : ℝ, (ω⁻¹) ^ 2 ∂uniformUnitMeasure = 0 :=
    integral_undef not_integrable_inv_sq_uniformUnitMeasure
  have hnot_mem : ¬ MemLp (fun ω : ℝ => -(ω⁻¹)) 2 uniformUnitMeasure := fun hm =>
    not_integrable_inv_sq_uniformUnitMeasure (by simpa using hm.integrable_sq)
  have htop : linearError uniformUnitMeasure Y paretoObs !![1] = ⊤ :=
    top_unique <| not_lt.1 <| (linearError_lt_top_iff !![1]).not.2 <|
      not_forall.2 ⟨0, by simpa [Y, paretoObs] using hnot_mem⟩
  have hlin0 : linearError uniformUnitMeasure Y paretoObs 0 = 0 := by simp [linearError, Y]
  refine ⟨fun _ => MemLp.zero, fun k n => ?_, ?_, htop, ?_, ?_, fun hall => ?_⟩
  · rw [Fin.eq_zero k, Fin.eq_zero n]
    simp only [Y, Pi.zero_apply, Fin.sum_univ_one, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, one_mul, zero_sub, paretoObs, neg_mul, integral_neg, ← sq, hint0, neg_zero]
  · ext k n
    rw [Fin.eq_zero k, Fin.eq_zero n]
    simpa only [momentMatrix, Y, Pi.zero_apply, zero_mul, integral_zero, of_apply,
      Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, cons_val', cons_val_fin_one, one_mul,
      paretoObs, ← sq] using hint0
  · rw [htop]
    have hzero : ∫ ω, ∑ k : Fin 1, (Y k ω - ∑ n : Fin 1,
        (!![1] : Matrix (Fin 1) (Fin 1) ℝ) k n * paretoObs n ω) ^ 2 ∂uniformUnitMeasure = 0 := by
      simpa only [Y, Pi.zero_apply, Fin.sum_univ_one, Fin.isValue, of_apply, cons_val',
        cons_val_fin_one, one_mul, zero_sub, paretoObs, neg_sq] using hint0
    rw [hzero, ENNReal.ofReal_zero]
    exact ENNReal.top_ne_zero
  · rw [htop]
    simp [momentMatrix, trace, Y]
  · have h := hall 0
    rw [htop, hlin0] at h
    exact ENNReal.top_ne_zero (le_bot_iff.mp h)

-- Boundary witness certifying `[IsProbabilityMeasure μ]` cannot be weakened to
-- `[IsFiniteMeasure μ]` in `forall_affineError_le_iff`, and `[IsFiniteMeasure μ]` cannot be
-- dropped in `affineError_eq_ofReal_integral` (while `affineError_eq_ofReal_integral` holds on
-- finite measures).
example :
    let μ₂ : Measure Unit := (2 : ℝ≥0∞) • Measure.dirac ()
    let Y : Fin 1 → Unit → ℝ := fun _ _ => 1
    let X : Fin 1 → Unit → ℝ := fun _ _ => 0
    affineError μ₂ Y X 0 0 =
      ENNReal.ofReal (∫ ω, ∑ k : Fin 1, (Y k ω - (0 + 0)) ^ 2 ∂μ₂) ∧
    (∀ C d, affineError μ₂ Y X 0 (fun _ => 1) ≤ affineError μ₂ Y X C d) ∧
    (1 : ℝ) ≠ ∫ ω, Y 0 ω ∂μ₂ - ∑ n : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 n * ∫ ω, X n ω ∂μ₂ ∧
    affineError (volume : Measure ℝ) (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 0 (fun _ => 1) ≠
      ENNReal.ofReal (∫ _ : ℝ, ∑ k : Fin 1,
        ((0 : ℝ) - (∑ n : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℝ) k n * 0 + 1)) ^ 2 ∂volume) := by
  intro μ₂ Y X
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  have h0 : affineError μ₂ Y X 0 (fun _ => 1) = 0 := by simp [affineError, Y, X]
  have hnot_int_one : ¬ Integrable (fun _ : ℝ => (1 : ℝ)) volume := fun hint => by
    have hfin := ((integrable_const_iff (c := (1 : ℝ))).mp hint).resolve_left one_ne_zero
    have hlt := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at hlt
    exact lt_irrefl _ hlt
  have hvol : affineError (volume : Measure ℝ) (0 : Fin 1 → ℝ → ℝ) (0 : Fin 1 → ℝ → ℝ) 0
      (fun _ => 1) = ⊤ :=
    top_unique <| not_lt.1 <| (affineError_lt_top_iff 0 (fun _ => 1)).not.2 <|
      not_forall.2 ⟨0, fun hm => hnot_int_one (by simpa using hm.integrable_sq)⟩
  have hvol_int : ∫ _ : ℝ, (1 : ℝ) ∂volume = 0 := integral_undef hnot_int_one
  have heq_fin : affineError μ₂ Y X 0 0 =
      ENNReal.ofReal (∫ ω, ∑ k : Fin 1, (Y k ω - (0 + 0)) ^ 2 ∂μ₂) := by
    simpa using affineError_eq_ofReal_integral (μ := μ₂) (Y := Y) (X := X)
      (fun _ => memLp_const 1) (fun _ => memLp_const 0) 0 0
  refine ⟨heq_fin, fun C d => h0 ▸ zero_le, ?_, ?_⟩
  · simp [μ₂, Y, Measure.real]
  · rw [hvol]
    simp [hvol_int]

/-- Two-point sample space equipped with the indiscrete σ-algebra `⊥`. -/
inductive IndiscreteTwo | a | b

instance : MeasurableSpace IndiscreteTwo := ⊥

-- Boundary witness on `(IndiscreteTwo, ⊥)` certifying `AEStronglyMeasurable` is non-droppable in
-- `linearError_eq_lintegral` and `affineError_eq_lintegral` (and showing that `eLpNorm`-based MSE
-- evaluates non-measurable residuals to `⊤` even when the lower Lebesgue integral collapses to
-- `0`).
example :
    let μ_bot : Measure IndiscreteTwo := Measure.dirac .a
    let Y : Fin 1 → IndiscreteTwo → ℝ := fun _ x => match x with | .a => 0 | .b => 1
    let X : Fin 1 → IndiscreteTwo → ℝ := fun _ _ => 0
    linearError μ_bot Y X 0 = ⊤ ∧
    ∫⁻ x, ENNReal.ofReal (∑ k : Fin 1, (Y k x - 0) ^ 2) ∂μ_bot = 0 ∧
    linearError μ_bot Y X 0 ≠ ∫⁻ x, ENNReal.ofReal (∑ k : Fin 1, (Y k x - 0) ^ 2) ∂μ_bot := by
  intro μ_bot Y X
  have hbot {s : Set IndiscreteTwo} (hs : MeasurableSet s) : s = ∅ ∨ s = Set.univ :=
    MeasurableSpace.measurableSet_bot_iff.mp hs
  have hmeas_sing (x : IndiscreteTwo) : μ_bot {x} = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp [μ_bot])) ?_
    rw [measure_eq_iInf]
    refine le_iInf fun s => le_iInf fun hs => le_iInf fun hms => ?_
    rcases hbot hms with rfl | rfl
    · exact False.elim (hs rfl)
    · simp [μ_bot]
  have hnot_meas : ¬ AEStronglyMeasurable (Y 0) μ_bot := by
    intro hm
    have hconst : hm.mk (Y 0) .b = hm.mk (Y 0) .a := by
      rcases hbot (hm.stronglyMeasurable_mk.measurable (measurableSet_singleton (hm.mk (Y 0) .a)))
        with hemp | huniv
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp .a rfl)
      · exact Set.eq_univ_iff_forall.mp huniv .b
    have hnull : μ_bot {x | Y 0 x ≠ hm.mk (Y 0) x} = 0 := ae_iff.mp hm.ae_eq_mk
    by_cases hc : hm.mk (Y 0) .a = 0
    · have hsub : ({.b} : Set IndiscreteTwo) ⊆ {x | Y 0 x ≠ hm.mk (Y 0) x} := by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [Y, hconst, hc]
      exact one_ne_zero (hmeas_sing .b ▸ measure_mono_null hsub hnull)
    · have hsub : ({.a} : Set IndiscreteTwo) ⊆ {x | Y 0 x ≠ hm.mk (Y 0) x} := by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; simpa [Y] using Ne.symm hc
      exact one_ne_zero (hmeas_sing .a ▸ measure_mono_null hsub hnull)
  have htop : linearError μ_bot Y X 0 = ⊤ :=
    top_unique <| not_lt.1 <| (linearError_lt_top_iff 0).not.2 <|
      not_forall.2 ⟨0, fun hm => hnot_meas (by simpa [X] using hm.aestronglyMeasurable)⟩
  have hlint : ∫⁻ x, ENNReal.ofReal (∑ k : Fin 1, (Y k x - 0) ^ 2) ∂μ_bot = 0 := by
    rw [lintegral_def]
    refine le_antisymm (iSup₂_le fun s hs => ?_) zero_le
    have hs0 : s = 0 := by
      ext x
      rcases hbot (s.measurableSet_fiber (s .a)) with h | h
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp h .a rfl)
      · have hsx : s x = s .a := Set.eq_univ_iff_forall.mp h x
        have hsa : s .a ≤ 0 := by simpa [Y] using hs .a
        exact le_bot_iff.mp (hsx ▸ hsa)
    simp [hs0]
  exact ⟨htop, hlint, by rw [htop, hlint]; exact ENNReal.top_ne_zero⟩

end
end Section_MeanSquareEstimation
