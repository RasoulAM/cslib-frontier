/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
public import CslibFrontier.MachineLearning.PACLearning.FundamentalTheorem
public import CslibFrontier.MachineLearning.PACLearning.Halfspaces
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
import Mathlib.Analysis.Real.Cardinality -- shake: keep

/-!
# Measurable permissibility and PAC bounds for halfspaces on `ℝ^d`

This module combines the Borel Carathéodory permissibility criteria (`Permissible.lean`), the VC
dimension bounds for finite-dimensional linear positivity classes and Euclidean halfspaces
(`Halfspaces.lean`), and the measurable VC upper bounds and Fundamental Theorem
(`VCUpperBound.lean`, `AgnosticVCSharp.lean`, `FundamentalTheorem.lean`).

Every finite-dimensional linear positivity class `positivityClass Φ` with measurable functionals
forms a σ-compact Carathéodory threshold class on an arbitrary `MeasurableSpace α`, and therefore
its loss class satisfies `HasMeasurableDoubleSample`. Instantiating to `homogeneousHalfspaces d`
(`vcDim = d`) and `affineHalfspaces d` (`vcDim = d + 1`) yields unconditional uniform convergence,
agnostic PAC learnability, and sharp realizable and agnostic sample complexity bounds on the
uncountable Euclidean space `Fin d → ℝ` (explicit constants in `vcSampleSize` and
`chainingSampleSize` differ from those in [ShalevShwartzBenDavid2014, Theorems 6.8 and 28.4] while
matching the asymptotic rates).

Inline witnesses confirm both:
* strict separation of `IsSigmaCompactThresholdClass` from `HasCountableWitness` on
  `homogeneousHalfspaces 2`, and
* non-vacuity of the two-sided quantitative realizable and agnostic sample-complexity bounds on
  uncountable `Fin 2 → ℝ`.

## Main results

* `isSigmaCompactThresholdClass_positivityClass`, `hasMeasurableDoubleSample_positivityClass`,
  `hasMeasurableDoubleSample_lossClass_positivityClass`: permissibility for finite-dimensional
  measurable linear positivity classes.
* `isSigmaCompactThresholdClass_homogeneousHalfspaces`,
  `isSigmaCompactThresholdClass_affineHalfspaces`,
  `hasMeasurableDoubleSample_homogeneousHalfspaces`,
  `hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces`,
  `hasMeasurableDoubleSample_affineHalfspaces`,
  `hasMeasurableDoubleSample_lossClass_affineHalfspaces`: permissibility for Euclidean halfspaces.
* `isPACLearnable_univ_positivityClass`, `sampleComplexity_univ_positivityClass_le`: agnostic PAC
  learnability and sharp chaining sample complexity for measurable linear positivity classes.
* `hasUniformConvergence_univ_homogeneousHalfspaces`, `isPACLearnable_univ_homogeneousHalfspaces`,
  `sampleComplexity_realizableDistributions_homogeneousHalfspaces_le`,
  `sampleComplexity_univ_homogeneousHalfspaces_le`: unconditional bounds for homogeneous halfspaces
  on `Fin d → ℝ`.
* `hasUniformConvergence_univ_affineHalfspaces`, `isPACLearnable_univ_affineHalfspaces`,
  `sampleComplexity_realizableDistributions_affineHalfspaces_le`,
  `sampleComplexity_univ_affineHalfspaces_le`: unconditional bounds for affine halfspaces on
  `Fin d → ℝ`.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorems 6.8, 9.2, 9.3, and 28.4
* [A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth, *Learnability and the
  Vapnik-Chervonenkis Dimension*][BlumerEhrenfeuchtHausslerWarmuth1989]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Permissibility of finite-dimensional linear families and halfspaces -/

section HalfspacePermissibility

/-- Every finite-dimensional linear positivity class `positivityClass Φ` whose functionals are
measurable is a σ-compact Carathéodory threshold class on any `MeasurableSpace α`. -/
theorem isSigmaCompactThresholdClass_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    IsSigmaCompactThresholdClass (positivityClass Φ) := by
  let b := Module.finBasis ℝ V
  let d := Module.finrank ℝ V
  refine isSigmaCompactThresholdClass_of_compact_cover (Θ := Fin d → ℝ)
    (fun n => Metric.closedBall (0 : Fin d → ℝ) (n : ℝ))
    (fun t x => Φ (b.equivFun.symm t) x)
    (fun n => isCompact_closedBall _ _)
    (fun _ x => ?_)
    (fun _ _ _ => hΦ _)
    ?_
  · have hlin : (fun t : Fin d → ℝ => Φ (b.equivFun.symm t) x) =
        fun t => ∑ k : Fin d, t k * Φ (b k) x := by
      ext t
      have hrepr : b.equivFun.symm t = ∑ k : Fin d, t k • b k := b.equivFun_symm_apply t
      rw [hrepr, map_sum]
      simp
    rw [hlin]
    exact (by fun_prop : Continuous fun t : Fin d → ℝ => ∑ k : Fin d, t k * Φ (b k) x).continuousOn
  · ext c
    simp only [mem_positivityClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (dist (b.equivFun v) 0)
      refine ⟨n, b.equivFun v, Metric.mem_closedBall.2 hn, ?_⟩
      simp
    · rintro ⟨_, t, -, rfl⟩
      exact ⟨b.equivFun.symm t, rfl⟩

/-- Every finite-dimensional linear positivity class with measurable functionals has measurable
double-sample events. -/
theorem hasMeasurableDoubleSample_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    HasMeasurableDoubleSample (positivityClass Φ) :=
  (isSigmaCompactThresholdClass_positivityClass Φ hΦ).hasMeasurableDoubleSample

/-- The loss class of a finite-dimensional linear positivity class with measurable functionals has
measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    HasMeasurableDoubleSample (lossClass (positivityClass Φ)) :=
  (isSigmaCompactThresholdClass_positivityClass Φ hΦ).lossClass.hasMeasurableDoubleSample

/-- Homogeneous halfspaces in `Fin d → ℝ` form a σ-compact Carathéodory threshold class. -/
theorem isSigmaCompactThresholdClass_homogeneousHalfspaces (d : ℕ) :
    IsSigmaCompactThresholdClass (homogeneousHalfspaces d) := by
  rw [homogeneousHalfspaces_eq_positivityClass]
  refine isSigmaCompactThresholdClass_positivityClass (homogeneousForm d) fun w => ?_
  have hcont : Continuous (fun x : Fin d → ℝ => w ⬝ᵥ x) := by
    change Continuous fun x : Fin d → ℝ => ∑ k : Fin d, w k * x k
    fun_prop
  have heq : homogeneousForm d w = fun x : Fin d → ℝ => w ⬝ᵥ x :=
    funext (homogeneousForm_apply w)
  exact heq ▸ hcont.measurable

/-- Affine halfspaces in `Fin d → ℝ` form a σ-compact Carathéodory threshold class. -/
theorem isSigmaCompactThresholdClass_affineHalfspaces (d : ℕ) :
    IsSigmaCompactThresholdClass (affineHalfspaces d) := by
  rw [affineHalfspaces_eq_positivityClass]
  refine isSigmaCompactThresholdClass_positivityClass (affineForm d) fun p => ?_
  have hcont : Continuous (fun x : Fin d → ℝ => p.1 ⬝ᵥ x + p.2) := by
    change Continuous fun x : Fin d → ℝ => (∑ k : Fin d, p.1 k * x k) + p.2
    fun_prop
  have heq : affineForm d p = fun x : Fin d → ℝ => p.1 ⬝ᵥ x + p.2 :=
    funext (affineForm_apply p)
  exact heq ▸ hcont.measurable

/-- Homogeneous halfspaces in `Fin d → ℝ` have measurable double-sample events. -/
theorem hasMeasurableDoubleSample_homogeneousHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (homogeneousHalfspaces d) :=
  (isSigmaCompactThresholdClass_homogeneousHalfspaces d).hasMeasurableDoubleSample

/-- The loss class of homogeneous halfspaces in `Fin d → ℝ` has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (lossClass (homogeneousHalfspaces d)) :=
  (isSigmaCompactThresholdClass_homogeneousHalfspaces d).lossClass.hasMeasurableDoubleSample

/-- Affine halfspaces in `Fin d → ℝ` have measurable double-sample events. -/
theorem hasMeasurableDoubleSample_affineHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (affineHalfspaces d) :=
  (isSigmaCompactThresholdClass_affineHalfspaces d).hasMeasurableDoubleSample

/-- The loss class of affine halfspaces in `Fin d → ℝ` has measurable double-sample events. -/
theorem hasMeasurableDoubleSample_lossClass_affineHalfspaces (d : ℕ) :
    HasMeasurableDoubleSample (lossClass (affineHalfspaces d)) :=
  (isSigmaCompactThresholdClass_affineHalfspaces d).lossClass.hasMeasurableDoubleSample

end HalfspacePermissibility

/-! ### Uncountable `ℝ^d` PAC learnability and sample complexity bounds -/

section HalfspacePACBounds

/-- Every finite-dimensional linear positivity class with measurable functionals is agnostically
PAC learnable on an arbitrary measurable domain. -/
theorem isPACLearnable_univ_positivityClass {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) :
    IsPACLearnable (positivityClass Φ) Set.univ :=
  isPACLearnable_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_positivityClass Φ hΦ)
    (hasFiniteVCDim_positivityClass Φ)

/-- Sharp agnostic sample complexity upper bound `⌈chainingSampleSize (finrank ℝ V) (ε / 2) δ⌉`
for a finite-dimensional measurable linear positivity class on any measurable domain. -/
theorem sampleComplexity_univ_positivityClass_le {α V : Type*} [MeasurableSpace α]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Φ : V →ₗ[ℝ] α → ℝ)
    (hΦ : ∀ v : V, Measurable (Φ v)) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (positivityClass Φ) ε δ Set.univ ≤
      ⌈chainingSampleSize (Module.finrank ℝ V) ((ε.val : ℝ) / 2) δ.val⌉₊ :=
  Nat.sInf_le (isPACLearnerFor_univ_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_positivityClass Φ hΦ)
    (fun _ hW => card_le_finrank_of_setShatters_positivityClass Φ hW) (Nat.le_ceil _))

/-- Homogeneous halfspaces on `Fin d → ℝ` have the uniform convergence property over all Borel
probability distributions. -/
theorem hasUniformConvergence_univ_homogeneousHalfspaces (d : ℕ) :
    HasUniformConvergence (homogeneousHalfspaces d) Set.univ :=
  hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d)
    (homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d))

/-- Homogeneous halfspaces on `Fin d → ℝ` are agnostically PAC learnable over all Borel
probability distributions. -/
theorem isPACLearnable_univ_homogeneousHalfspaces (d : ℕ) :
    IsPACLearnable (homogeneousHalfspaces d) Set.univ :=
  (hasUniformConvergence_univ_homogeneousHalfspaces d).isERMLearnable.isPACLearnable

/-- Realizable sample complexity of `homogeneousHalfspaces d` on `Fin d → ℝ` (`vcDim = d`,
[ShalevShwartzBenDavid2014, Theorems 9.2 and 28.4], with explicit constants from
`vcSampleSize`). -/
theorem sampleComplexity_realizableDistributions_homogeneousHalfspaces_le (d : ℕ)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (homogeneousHalfspaces d) ε δ
        (realizableDistributions (homogeneousHalfspaces d)) ≤
      ⌈vcSampleSize d ε.val δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (homogeneousHalfspaces d) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d)
  simpa only [vcDim_homogeneousHalfspaces] using
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d) hfin ε δ

/-- Sharp agnostic sample complexity `O((d + log (1 / δ)) / ε²)` of `homogeneousHalfspaces d` on
`Fin d → ℝ` (`vcDim = d`, [ShalevShwartzBenDavid2014, Theorems 6.8 and 9.2], with explicit
constants from `chainingSampleSize`). -/
theorem sampleComplexity_univ_homogeneousHalfspaces_le (d : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (homogeneousHalfspaces d) ε δ Set.univ ≤
      ⌈chainingSampleSize d ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (homogeneousHalfspaces d) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm d)
  simpa only [vcDim_homogeneousHalfspaces] using
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces d) hfin ε δ

/-- Affine halfspaces on `Fin d → ℝ` have the uniform convergence property over all Borel
probability distributions. -/
theorem hasUniformConvergence_univ_affineHalfspaces (d : ℕ) :
    HasUniformConvergence (affineHalfspaces d) Set.univ :=
  hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_affineHalfspaces d)
    (affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d))

/-- Affine halfspaces on `Fin d → ℝ` are agnostically PAC learnable over all Borel probability
distributions. -/
theorem isPACLearnable_univ_affineHalfspaces (d : ℕ) :
    IsPACLearnable (affineHalfspaces d) Set.univ :=
  (hasUniformConvergence_univ_affineHalfspaces d).isERMLearnable.isPACLearnable

/-- Realizable sample complexity of `affineHalfspaces d` on `Fin d → ℝ` (`vcDim = d + 1`,
[ShalevShwartzBenDavid2014, Theorems 9.3 and 28.4], with explicit constants from
`vcSampleSize`). -/
theorem sampleComplexity_realizableDistributions_affineHalfspaces_le (d : ℕ)
    (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (affineHalfspaces d) ε δ
        (realizableDistributions (affineHalfspaces d)) ≤
      ⌈vcSampleSize (d + 1) ε.val δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (affineHalfspaces d) :=
    affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d)
  simpa only [vcDim_affineHalfspaces] using
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_affineHalfspaces d) hfin ε δ

/-- Sharp agnostic sample complexity `O((d + 1 + log (1 / δ)) / ε²)` of `affineHalfspaces d` on
`Fin d → ℝ` (`vcDim = d + 1`, [ShalevShwartzBenDavid2014, Theorems 6.8 and 9.3], with explicit
constants from `chainingSampleSize`). -/
theorem sampleComplexity_univ_affineHalfspaces_le (d : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) :
    sampleComplexity IsPACLearnerFor (affineHalfspaces d) ε δ Set.univ ≤
      ⌈chainingSampleSize (d + 1) ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hfin : HasFiniteVCDim (affineHalfspaces d) :=
    affineHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (affineForm d)
  simpa only [vcDim_affineHalfspaces] using
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample
      (hasMeasurableDoubleSample_lossClass_affineHalfspaces d) hfin ε δ

end HalfspacePACBounds

/-! ### Inline separation and non-vacuity witnesses on uncountable `ℝ²` -/

section Witnesses

/-- Separation witness: `homogeneousHalfspaces 2` on `ℝ²` is a σ-compact Carathéodory threshold
class (hence has measurable double-sample events) yet fails `HasCountableWitness`, because every
real slope `r : ℝ` forces a distinct weight ray `(r, -1)` on the triple
`((1, r), (-1, -r), (r, -1))`. -/
private example :
    IsSigmaCompactThresholdClass (homogeneousHalfspaces 2) ∧
    ¬ HasCountableWitness (homogeneousHalfspaces 2) := by
  refine ⟨isSigmaCompactThresholdClass_homogeneousHalfspaces 2, fun hcw => ?_⟩
  obtain ⟨G₀, hG₀sub, hG₀count, hG₀res⟩ := hcw.exists_countable_restriction
  let x : ℝ → Fin 3 → Fin 2 → ℝ := fun r i =>
    match i with
    | 0 => ![1, r]
    | 1 => ![-1, -r]
    | 2 => ![r, -1]
  let pat : Fin 3 → Bool := ![false, false, true]
  have hreal (r : ℝ) : ∃ g ∈ G₀, ∀ i, g (x r i) = pat i := by
    refine mem_restriction.1 (hG₀res 3 (x r) (mem_restriction.2 ?_))
    refine ⟨_, mem_homogeneousHalfspaces.2 ⟨![r, -1], rfl⟩, fun i => ?_⟩
    fin_cases i
    · simp [x, pat, dotProduct, Fin.sum_univ_two]
    · simp [x, pat, dotProduct, Fin.sum_univ_two]
    · have hpos : (0 : ℝ) < r * r + 1 := by nlinarith
      simp [x, pat, dotProduct, Fin.sum_univ_two, hpos]
  choose f hfG₀ hfpat using hreal
  have hinj : Function.Injective f := fun r₁ r₂ heq => by
    obtain ⟨w, hw⟩ := mem_homogeneousHalfspaces.1 (hG₀sub (hfG₀ r₁))
    have h1 := hfpat r₁
    have h2 := heq ▸ hfpat r₂
    have hzero (r : ℝ) (hr : ∀ i, f r₁ (x r i) = pat i) :
        w 0 + w 1 * r = 0 ∧ w 1 < 0 := by
      have p0 : w 0 + w 1 * r ≤ 0 := by
        have h0 := hr 0
        rw [← hw] at h0
        simpa [x, pat, dotProduct, Fin.sum_univ_two, not_lt] using h0
      have p1 : -(w 0 + w 1 * r) ≤ 0 := by
        have h1 := hr 1
        rw [← hw] at h1
        have h' : w 0 * (-1) + w 1 * (-r) ≤ 0 := by
          simpa [x, pat, dotProduct, Fin.sum_univ_two, not_lt] using h1
        linarith
      have hsum : w 0 + w 1 * r = 0 := by linarith
      have p2 : 0 < w 0 * r - w 1 := by
        have h2 := hr 2
        rw [← hw] at h2
        have h' : 0 < w 0 * r + w 1 * (-1) := by
          simpa [x, pat, dotProduct, Fin.sum_univ_two] using h2
        linarith
      have hw0 : w 0 = -(w 1 * r) := by linarith
      rw [hw0] at p2
      exact ⟨hsum, by nlinarith [sq_nonneg r]⟩
    obtain ⟨hz1, hw1⟩ := hzero r₁ h1
    obtain ⟨hz2, _⟩ := hzero r₂ h2
    have hmul : w 1 * (r₁ - r₂) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hw1.ne)
  have : Countable G₀ := hG₀count.to_subtype
  exact not_countable (Function.Injective.countable (f := fun r => (⟨f r, hfG₀ r⟩ : G₀))
    fun r₁ r₂ h => hinj (congrArg Subtype.val h))

/-- Non-vacuity witness on uncountable `ℝ²`: `Fin 2 → ℝ` is uncountable, and
`homogeneousHalfspaces 2` satisfies the two-sided quantitative realizable and agnostic bounds at
concrete parameters `ε = 1 / 8`, `δ = 1 / 16`. -/
private example :
    ¬ Countable (Fin 2 → ℝ) ∧
    (let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
     let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
     ((((2 : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
          sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ
            (realizableDistributions (homogeneousHalfspaces 2)) ∧
        sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ
            (realizableDistributions (homogeneousHalfspaces 2)) ≤
          ⌈vcSampleSize 2 ε.val δ.val⌉₊) ∧
      (((2 : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
          sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ Set.univ ∧
        sampleComplexity IsPACLearnerFor (homogeneousHalfspaces 2) ε δ Set.univ ≤
          ⌈chainingSampleSize 2 ((ε.val : ℝ) / 2) δ.val⌉₊)) := by
  refine ⟨fun hc => not_countable (Function.Injective.countable
    (f := fun r : ℝ => (![r, 0] : Fin 2 → ℝ))
    fun r₁ r₂ h => by simpa using congrFun h 0), ?_⟩
  let ε : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩
  let δ : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 16, by norm_num, by norm_num⟩
  have hfin : HasFiniteVCDim (homogeneousHalfspaces 2) :=
    homogeneousHalfspaces_eq_positivityClass ▸ hasFiniteVCDim_positivityClass (homogeneousForm 2)
  have hreal := sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces 2) hfin
    (by simp [vcDim_homogeneousHalfspaces]) (ε := ε) (δ := δ)
    (by norm_num [ε]) (by norm_num [δ])
  have hagn := sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_homogeneousHalfspaces 2) hfin
    (by simp [vcDim_homogeneousHalfspaces]) (ε := ε) (δ := δ)
    (by norm_num [ε]) (by norm_num [δ])
  refine ⟨?_, ?_⟩
  · simpa only [vcDim_homogeneousHalfspaces, Nat.cast_ofNat] using hreal
  · simpa only [vcDim_homogeneousHalfspaces, Nat.cast_ofNat] using hagn

end Witnesses

end Cslib.MachineLearning.PACLearning
