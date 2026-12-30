/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
public import CslibFrontier.Probability.Divergence.Renyi
public import Mathlib.MeasureTheory.Group.Convolution
import CslibFrontier.Probability.Distinguishing.IndependentNoise

/-!
# Measure-valued differential privacy, Rényi DP, and zero-concentrated DP

This module lifts the discrete `PMF`-based privacy predicates (`DifferentiallyPrivate`,
`RenyiDifferentiallyPrivate`, `ZeroConcentratedDP`) to measure-valued randomized mechanisms
`M : D → Measure Ω` over an arbitrary measurable output space `(Ω, mΩ)` and adjacency relation
`Adj : D → D → Prop`, matching continuous mechanisms such as `Laplace` and `ContinuousGaussian`.

* `MeasureDifferentiallyPrivate`: `(ε, δ)`-differential privacy for measurable events
  `M x A ≤ exp ε · M y A + δ` [DworkRoth2014, Definition 2.4; BunSteinke2016, Definition 3.1;
  BalleWang2018, eq. (1)]. It specializes to `PairwiseClose` on total adjacency
  (`measureDifferentiallyPrivate_true_iff_pairwiseClose`), agrees with `DifferentiallyPrivate` on
  discrete `PMF` measures (`measureDifferentiallyPrivate_toMeasure_iff`), is closed under
  measurable maps, Markov kernels, and independent additive noise, and admits the exact
  Neyman–Pearson privacy-loss threshold characterization for dominated densities
  (`measure_apply_le_iff_of_withDensity`, `measure_apply_le_ofReal_iff_of_withDensity`,
  [BalleWang2018, Theorem 5, eq. (3)]).
* `MeasureRenyiDP`: `(α, ε)`-Rényi differential privacy (`1 < α`, `0 ≤ ε`,
  `measureRenyiDiv α (M x) (M y) ≤ ofReal ε`, [Mironov2017, Definition 4]), agreeing with
  `RenyiDifferentiallyPrivate` on countable `PMF`s (`measureRenyiDP_toMeasure_iff`), closed under
  measurable maps, Markov kernels (`comp_kernel`), adaptive `Measure.compProd` sequential
  composition (`compProd`, [Mironov2017, Proposition 1]), and finite products of local randomizers
  under `HammingAdjacent` (`pi`), with conversions to `MeasureDifferentiallyPrivate` via
  [CanonneKamathSteinke2020, Proposition 12] and [Mironov2017, Proposition 3].
* `MeasureZeroConcentratedDP`: 1-parameter `ρ`-zero-concentrated differential privacy (`0 ≤ ρ`,
  `measureRenyiDiv α (M x) (M y) ≤ ofReal (ρ * α)` for all `1 < α`, [BunSteinke2016,
  Definition 1.1; CanonneKamathSteinke2020, Definition 3]), agreeing with `ZeroConcentratedDP` on
  countable `PMF`s, closed under post-processing and adaptive `Measure.compProd` composition
  ([BunSteinke2016, Lemmas 1.7–1.8, 2.3]), and converting to `MeasureDifferentiallyPrivate` via
  both `zcdpDelta` ([CanonneKamathSteinke2020, Corollary 13]) and `zcdpBudgetOfApproxDP`
  ([BunSteinke2016, Proposition 1.3 and Lemma 3.5]).

## Main definitions

* `Cslib.Privacy.MeasureDifferentiallyPrivate`: `(ε, δ)`-DP for `M : D → Measure Ω`.
* `Cslib.Privacy.MeasureRenyiDP`: `(α, ε)`-RDP (`1 < α`, `0 ≤ ε`) for `M : D → Measure Ω`.
* `Cslib.Privacy.MeasureZeroConcentratedDP`: `ρ`-zCDP (`0 ≤ ρ`) for `M : D → Measure Ω`.

## Main results

* `Cslib.Privacy.measureDifferentiallyPrivate_true_iff_pairwiseClose`,
  `Cslib.Privacy.measureDifferentiallyPrivate_toMeasure_iff`: bridges to `PairwiseClose` and
  `DifferentiallyPrivate`.
* `Cslib.Privacy.measure_apply_le_iff_of_withDensity`,
  `Cslib.Privacy.measure_apply_le_ofReal_iff_of_withDensity`: exact privacy-loss threshold
  characterization [BalleWang2018, Theorem 5].
* `Cslib.Privacy.MeasureRenyiDP.comp_kernel`, `Cslib.Privacy.MeasureRenyiDP.compProd`,
  `Cslib.Privacy.MeasureRenyiDP.pi`, `Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate`,
  `Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate_sharp`,
  `Cslib.Privacy.MeasureRenyiDP.measureDifferentiallyPrivate_sharp_eps`: closure and conversions
  [Mironov2017, §III, Props. 1 & 3; CanonneKamathSteinke2020, Prop. 12].
* `Cslib.Privacy.MeasureZeroConcentratedDP.comp_kernel`,
  `Cslib.Privacy.MeasureZeroConcentratedDP.compProd`,
  `Cslib.Privacy.MeasureZeroConcentratedDP.pi`,
  `Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate_sharp`,
  `Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate`,
  `Cslib.Privacy.MeasureZeroConcentratedDP.measureDifferentiallyPrivate_of_zcdpBudgetOfApproxDP`:
  closure and approximate-DP conversions [BunSteinke2016, Prop. 1.3, Lems. 1.7–1.8, 2.3, 3.5;
  CanonneKamathSteinke2020, Cor. 13].

## References

* [B. Balle and Y.-X. Wang, *Improving the Gaussian Mechanism for Differential Privacy: Analytical
  Calibration and Optimal Denoising*][BalleWang2018]
* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
* [C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*][DworkRoth2014]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Cslib.Privacy

section MeasureDP

variable {D Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A measure-valued mechanism `M : D → Measure Ω` is `(ε, δ)`-differentially private with respect
to `Adj` when `M x A ≤ exp ε · M y A + δ` for all adjacent `x, y` and every measurable event `A`
[DworkRoth2014, Definition 2.4; BunSteinke2016, Definition 3.1; BalleWang2018, eq. (1)]. -/
@[expose] def MeasureDifferentiallyPrivate (Adj : D → D → Prop) (M : D → Measure Ω)
    (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ⦃x y⦄, Adj x y → ∀ A : Set Ω, MeasurableSet A →
    M x A ≤ ENNReal.ofReal (Real.exp ε) * M y A + δ

/-- With the total adjacency relation, `MeasureDifferentiallyPrivate` is `PairwiseClose`. -/
theorem measureDifferentiallyPrivate_true_iff_pairwiseClose {M : D → Measure Ω} {ε : ℝ}
    {δ : ℝ≥0∞} :
    MeasureDifferentiallyPrivate (fun _ _ => True) M ε δ ↔ PairwiseClose M ε δ := by
  simp only [MeasureDifferentiallyPrivate, PairwiseClose, forall_const]

/-- On a discrete measurable space, `MeasureDifferentiallyPrivate` on `PMF.toMeasure` is
equivalent to `DifferentiallyPrivate`. -/
theorem measureDifferentiallyPrivate_toMeasure_iff {R : Type*} [MeasurableSpace R]
    [DiscreteMeasurableSpace R] {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞} :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).toMeasure) ε δ ↔
      DifferentiallyPrivate Adj M ε δ := by
  simp only [MeasureDifferentiallyPrivate, DifferentiallyPrivate,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
    MeasurableSet.of_discrete, forall_const]

namespace MeasureDifferentiallyPrivate

variable {Adj : D → D → Prop} {M : D → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}

/-- Measure-valued differential privacy is monotone in both parameters. -/
theorem mono {ε' : ℝ} {δ' : ℝ≥0∞} (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (hε : ε ≤ ε') (hδ : δ ≤ δ') : MeasureDifferentiallyPrivate Adj M ε' δ' :=
  fun _ _ hxy A hA => (h hxy A hA).trans (by gcongr)

/-- Measure-valued differential privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : MeasureDifferentiallyPrivate Adj' M ε δ :=
  fun _ _ hxy => h (hAdj hxy)

/-- Precomposing with a map sending `Adj'`-adjacent datasets to `Adj`-adjacent ones preserves
measure-valued differential privacy. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    MeasureDifferentiallyPrivate Adj' (M ∘ f) ε δ :=
  fun _ _ hxy => h (hf hxy)

/-- Deterministic measurable post-processing preserves measure-valued differential privacy. -/
theorem map (h : MeasureDifferentiallyPrivate Adj M ε δ) {f : Ω → Ω'} (hf : Measurable f) :
    MeasureDifferentiallyPrivate Adj (fun x => (M x).map f) ε δ :=
  fun _ _ hxy A hA => by simpa only [Measure.map_apply hf hA] using h hxy _ (hf hA)

/-- **Randomized post-processing:** applying a Markov kernel `κ` preserves measure-valued
differential privacy. -/
theorem comp_kernel (h : MeasureDifferentiallyPrivate Adj M ε δ) (κ : Kernel Ω Ω')
    [IsMarkovKernel κ] :
    MeasureDifferentiallyPrivate Adj (fun x => κ ∘ₘ M x) ε δ :=
  fun _ _ hxy A _ => Probability.comp_apply_le_mul_add κ (h hxy) A

/-- **Added independent noise:** convolving with an independent probability measure `ρ` preserves
measure-valued differential privacy. -/
theorem conv [AddMonoid Ω] [MeasurableAdd₂ Ω] (h : MeasureDifferentiallyPrivate Adj M ε δ)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    MeasureDifferentiallyPrivate Adj (fun x => M x ∗ ρ) ε δ :=
  fun _ _ hxy A _ => Probability.conv_apply_le_mul_add ρ (h hxy) A

/-- Privacy along the composite of two adjacency relations. -/
theorem trans {Adj₁ Adj₂ : D → D → Prop} {ε₁ ε₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : MeasureDifferentiallyPrivate Adj₁ M ε₁ δ₁)
    (h₂ : MeasureDifferentiallyPrivate Adj₂ M ε₂ δ₂) :
    MeasureDifferentiallyPrivate (Relation.Comp Adj₁ Adj₂) M (ε₁ + ε₂)
      (δ₁ + ENNReal.ofReal (Real.exp ε₁) * δ₂) := by
  rintro x z ⟨y, hxy, hyz⟩ A hA
  calc M x A ≤ ENNReal.ofReal (Real.exp ε₁) * M y A + δ₁ := h₁ hxy A hA
    _ ≤ ENNReal.ofReal (Real.exp ε₁) *
          (ENNReal.ofReal (Real.exp ε₂) * M z A + δ₂) + δ₁ := by
        gcongr; exact h₂ hyz A hA
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * M z A +
          (δ₁ + ENNReal.ofReal (Real.exp ε₁) * δ₂) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring

end MeasureDifferentiallyPrivate

/-- **Neyman–Pearson / privacy-loss threshold characterization** [BalleWang2018, Theorem 5,
eq. (3)]: if `μ = ν.withDensity f` for a measurable density `f` (with finite `ν`), then
`μ A ≤ exp ε · ν A + δ` holds for all measurable sets `A` if and only if it holds on the
likelihood-ratio superlevel set `E* = {ω | exp ε ≤ f ω}`. -/
theorem measure_apply_le_iff_of_withDensity {μ ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (hμ : μ = ν.withDensity f) (ε : ℝ) (δ : ℝ≥0∞) :
    (∀ A : Set Ω, MeasurableSet A → μ A ≤ ENNReal.ofReal (Real.exp ε) * ν A + δ) ↔
      μ {ω | ENNReal.ofReal (Real.exp ε) ≤ f ω} ≤
        ENNReal.ofReal (Real.exp ε) * ν {ω | ENNReal.ofReal (Real.exp ε) ≤ f ω} + δ := by
  set c := ENNReal.ofReal (Real.exp ε)
  set E : Set Ω := {ω | c ≤ f ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hf
  refine ⟨fun h => h E hE, fun h A hA => ?_⟩
  have hpart_μ : μ A = μ (A ∩ E) + μ (A \ E) := (measure_inter_add_sdiff A hE).symm
  have hpart_ν : ν A = ν (A ∩ E) + ν (A \ E) := (measure_inter_add_sdiff A hE).symm
  have hpart_Eμ : μ E = μ (A ∩ E) + μ (E \ A) := by
    rw [Set.inter_comm A E]
    exact (measure_inter_add_sdiff E hA).symm
  have hpart_Eν : ν E = ν (A ∩ E) + ν (E \ A) := by
    rw [Set.inter_comm A E]
    exact (measure_inter_add_sdiff E hA).symm
  have hle_diff : μ (A \ E) ≤ c * ν (A \ E) := by
    rw [hμ, withDensity_apply _ (hA.diff hE)]
    calc ∫⁻ ω in A \ E, f ω ∂ν ≤ ∫⁻ _ in A \ E, c ∂ν :=
          setLIntegral_mono' (hA.diff hE) fun ω hω => le_of_not_ge hω.2
      _ = c * ν (A \ E) := by rw [setLIntegral_const]
  have hge_diff : c * ν (E \ A) ≤ μ (E \ A) := by
    rw [hμ, withDensity_apply _ (hE.diff hA)]
    calc c * ν (E \ A) = ∫⁻ _ in E \ A, c ∂ν := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ ω in E \ A, f ω ∂ν := setLIntegral_mono' (hE.diff hA) fun ω hω => hω.1
  have hAE : μ (A ∩ E) ≤ c * ν (A ∩ E) + δ := by
    have h1 : μ (A ∩ E) + c * ν (E \ A) ≤ c * ν (A ∩ E) + δ + c * ν (E \ A) := by
      calc μ (A ∩ E) + c * ν (E \ A)
          ≤ μ (A ∩ E) + μ (E \ A) := add_le_add le_rfl hge_diff
        _ = μ E := hpart_Eμ.symm
        _ ≤ c * ν E + δ := h
        _ = c * ν (A ∩ E) + δ + c * ν (E \ A) := by rw [hpart_Eν, mul_add]; ring
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _))).mp h1
  calc μ A = μ (A ∩ E) + μ (A \ E) := hpart_μ
    _ ≤ (c * ν (A ∩ E) + δ) + c * ν (A \ E) := add_le_add hAE hle_diff
    _ = c * (ν (A ∩ E) + ν (A \ E)) + δ := by ring
    _ = c * ν A + δ := by rw [hpart_ν]

/-- Real-valued difference form of [BalleWang2018, Theorem 5, eq. (3)] for finite measures `μ, ν`
with `μ = ν.withDensity f` and `0 ≤ δ`: `μ A ≤ exp ε · ν A + ofReal δ` for all measurable `A` if
and only if `μ.real {ω | exp ε ≤ f ω} - exp ε * ν.real {ω | exp ε ≤ f ω} ≤ δ`. -/
theorem measure_apply_le_ofReal_iff_of_withDensity {μ ν : Measure Ω} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : Ω → ℝ≥0∞} (hf : Measurable f) (hμ : μ = ν.withDensity f)
    (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ A : Set Ω, MeasurableSet A → μ A ≤ ENNReal.ofReal (Real.exp ε) * ν A + ENNReal.ofReal δ) ↔
      μ.real {ω | ENNReal.ofReal (Real.exp ε) ≤ f ω} -
          Real.exp ε * ν.real {ω | ENNReal.ofReal (Real.exp ε) ≤ f ω} ≤ δ := by
  rw [measure_apply_le_iff_of_withDensity hf hμ ε (ENNReal.ofReal δ)]
  set E : Set Ω := {ω | ENNReal.ofReal (Real.exp ε) ≤ f ω}
  have h1 : μ E = ENNReal.ofReal (μ.real E) := (ENNReal.ofReal_toReal (measure_ne_top μ E)).symm
  have h2 : ENNReal.ofReal (Real.exp ε) * ν E + ENNReal.ofReal δ =
      ENNReal.ofReal (Real.exp ε * ν.real E + δ) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E),
      ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le ENNReal.toReal_nonneg) hδ]
    rfl
  rw [h1, h2, ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ), sub_le_iff_le_add']

end MeasureDP

section MeasureRDP

variable {D Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A measure-valued mechanism `M : D → Measure Ω` satisfies `(α, ε)`-Rényi differential privacy
relative to `Adj` when `1 < α`, `0 ≤ ε`, and `measureRenyiDiv α (M x) (M y) ≤ ofReal ε` for all
adjacent `x, y` [Mironov2017, Definition 4]. -/
structure MeasureRenyiDP (Adj : D → D → Prop) (M : D → Measure Ω) (α ε : ℝ) : Prop where
  /-- The finite-order formula has a positive denominator. -/
  order : 1 < α
  /-- The privacy budget is nonnegative. -/
  budget : 0 ≤ ε
  /-- Every adjacent pair meets the divergence bound. -/
  bound : ∀ ⦃x y⦄, Adj x y → Probability.measureRenyiDiv α (M x) (M y) ≤ ENNReal.ofReal ε

/-- On a countable measurable space with measurable singletons, `MeasureRenyiDP` on `PMF.toMeasure`
coincides with `RenyiDifferentiallyPrivate`. -/
theorem measureRenyiDP_toMeasure_iff {R : Type*} [Countable R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} {M : D → PMF R} {α ε : ℝ} :
    MeasureRenyiDP Adj (fun x => (M x).toMeasure) α ε ↔
      RenyiDifferentiallyPrivate Adj M α ε := by
  constructor
  · intro h
    exact ⟨h.order, h.budget, fun x y hxy => by
      simpa only [Probability.measureRenyiDiv_toMeasure_eq h.order] using h.bound hxy⟩
  · intro h
    exact ⟨h.order, h.budget, fun x y hxy => by
      simpa only [Probability.measureRenyiDiv_toMeasure_eq h.order] using h.bound hxy⟩

namespace MeasureRenyiDP

variable {Adj : D → D → Prop} {M : D → Measure Ω} {α ε : ℝ}

/-- Measure-level RDP is monotone in the privacy budget `ε`. -/
theorem mono {ε' : ℝ} (h : MeasureRenyiDP Adj M α ε) (hε : ε ≤ ε') :
    MeasureRenyiDP Adj M α ε' :=
  ⟨h.order, h.budget.trans hε, fun _ _ hxy => (h.bound hxy).trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- Measure-level RDP is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : MeasureRenyiDP Adj M α ε)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : MeasureRenyiDP Adj' M α ε :=
  ⟨h.order, h.budget, fun _ _ hxy => h.bound (hAdj hxy)⟩

/-- Precomposing with a map sending `Adj'`-adjacent datasets to `Adj`-adjacent ones preserves
measure-level RDP. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : MeasureRenyiDP Adj M α ε)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    MeasureRenyiDP Adj' (M ∘ f) α ε :=
  ⟨h.order, h.budget, fun _ _ hxy => h.bound (hf hxy)⟩

/-- A constant probability mechanism satisfies `(α, 0)`-RDP for every `1 < α`. -/
theorem const (μ : Measure Ω) [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) :
    MeasureRenyiDP Adj (fun _ => μ) α 0 :=
  ⟨hα, le_rfl, fun _ _ _ => by simp⟩

/-- Deterministic measurable post-processing preserves measure-level RDP
[Mironov2017, Section III]. -/
theorem map [∀ x, IsProbabilityMeasure (M x)] (h : MeasureRenyiDP Adj M α ε)
    {f : Ω → Ω'} (hf : Measurable f) :
    MeasureRenyiDP Adj (fun x => (M x).map f) α ε :=
  ⟨h.order, h.budget, fun _ _ hxy =>
    (Probability.measureRenyiDiv_map_le h.order _ _ hf).trans (h.bound hxy)⟩

/-- **Markov kernel post-processing** [Mironov2017, Section III]: applying a Markov kernel `κ`
preserves measure-level RDP. -/
theorem comp_kernel [∀ x, IsProbabilityMeasure (M x)] (h : MeasureRenyiDP Adj M α ε)
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    MeasureRenyiDP Adj (fun x => κ ∘ₘ M x) α ε :=
  ⟨h.order, h.budget, fun _ _ hxy =>
    (Probability.measureRenyiDiv_comp_right_le h.order _ _ κ).trans (h.bound hxy)⟩

/-- **Adaptive sequential composition** [Mironov2017, Proposition 1]: running an `(α, ε₁)`-RDP
measure mechanism `M₁` followed by an adaptively chosen Markov kernel `M₂ x` that is `(α, ε₂)`-RDP
for every first-stage output produces an `(α, ε₁ + ε₂)`-RDP joint law `M₁ x ⊗ₘ M₂ x`. -/
theorem compProd [MeasurableSpace.CountableOrCountablyGenerated Ω Ω']
    {M₁ : D → Measure Ω} [∀ x, IsProbabilityMeasure (M₁ x)]
    {M₂ : D → Kernel Ω Ω'} [∀ x, IsMarkovKernel (M₂ x)] {ε₁ ε₂ : ℝ}
    (h₁ : MeasureRenyiDP Adj M₁ α ε₁) (hε₂ : 0 ≤ ε₂)
    (h₂ : ∀ r₁, MeasureRenyiDP Adj (fun x => M₂ x r₁) α ε₂) :
    MeasureRenyiDP Adj (fun x => M₁ x ⊗ₘ M₂ x) α (ε₁ + ε₂) :=
  ⟨h₁.order, add_nonneg h₁.budget hε₂, fun x y hxy => by
    rw [ENNReal.ofReal_add h₁.budget hε₂]
    exact (Probability.measureRenyiDiv_compProd_le h₁.order (M₁ x) (M₁ y)
      fun r₁ => (h₂ r₁).bound hxy).trans (add_le_add (h₁.bound hxy) le_rfl)⟩

/-- Products of local measure-valued randomizers under `HammingAdjacent`. -/
theorem pi {ι X : Type*} {Y : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (Y i)]
    {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)] {α ε : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε)
    (h : ∀ i, MeasureRenyiDP (fun _ _ => True) (M i) α ε) :
    MeasureRenyiDP HammingAdjacent (fun x => Measure.pi fun i => M i (x i)) α ε := by
  refine ⟨hα, hε, fun x y hxy => ?_⟩
  rw [Probability.measureRenyiDiv_pi hα]
  by_cases hxy_eq : x = y
  · simp [hxy_eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy_eq
  rw [Finset.sum_eq_single i
    (fun j _ hji => by rw [hxy.eq_of_ne hi hji, Probability.measureRenyiDiv_self])
    (fun hi' => absurd (Finset.mem_univ i) hi')]
  exact (h i).bound trivial

/-- **Probability preservation** [Mironov2017, Proposition 10]: if `M` is `(α, ε)`-RDP, then
`M x A ≤ (exp ε · M y A) ^ ((α - 1) / α)` for all adjacent `x, y` and every set `A`. -/
theorem measure_le_rpow [∀ x, IsProbabilityMeasure (M x)] (h : MeasureRenyiDP Adj M α ε)
    {x y : D} (hxy : Adj x y) (A : Set Ω) :
    M x A ≤ (ENNReal.ofReal (Real.exp ε) * M y A) ^ ((α - 1) / α) :=
  Probability.measure_le_rpow_of_measureRenyiDiv_le h.order h.budget (h.bound hxy) A

/-- **Sharp conversion from measure-level RDP to approximate DP** [CanonneKamathSteinke2020,
Proposition 12, eq. (12)]. -/
theorem measureDifferentiallyPrivate_sharp [∀ x, IsProbabilityMeasure (M x)] (ε' : ℝ)
    (h : MeasureRenyiDP Adj M α ε) :
    MeasureDifferentiallyPrivate Adj M ε'
      (ENNReal.ofReal (Real.exp ((α - 1) * (ε - ε')) / (α - 1) * (1 - 1 / α) ^ α)) :=
  fun _ _ hxy A _ =>
    Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp h.order h.budget ε' (h.bound hxy) A

/-- **Sharp `ε`-form conversion from measure-level RDP to approximate DP**
[CanonneKamathSteinke2020, Proposition 12, eq. (13)]. -/
theorem measureDifferentiallyPrivate_sharp_eps [∀ x, IsProbabilityMeasure (M x)]
    {δ : ℝ} (hδ : 0 < δ) (h : MeasureRenyiDP Adj M α ε) :
    MeasureDifferentiallyPrivate Adj M
      (ε + (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1))
      (ENNReal.ofReal δ) :=
  fun _ _ hxy A _ =>
    Probability.measure_le_mul_add_of_measureRenyiDiv_le_sharp_eps h.order h.budget hδ
      (h.bound hxy) A

/-- **Conversion from measure-level RDP to approximate DP** [Mironov2017, Proposition 3]:
for every `0 < δ`, `(α, ε)`-RDP implies `(ε + log (1 / δ) / (α - 1), ofReal δ)`-DP. -/
theorem measureDifferentiallyPrivate [∀ x, IsProbabilityMeasure (M x)] {δ : ℝ} (hδ : 0 < δ)
    (h : MeasureRenyiDP Adj M α ε) :
    MeasureDifferentiallyPrivate Adj M (ε + Real.log (1 / δ) / (α - 1)) (ENNReal.ofReal δ) :=
  fun _ _ hxy A _ =>
    Probability.measure_le_mul_add_of_measureRenyiDiv_le h.order h.budget hδ (h.bound hxy) A

end MeasureRenyiDP

end MeasureRDP

section MeasureZCDP

variable {D Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A measure-valued mechanism `M : D → Measure Ω` satisfies `ρ`-zero-concentrated differential
privacy (`ρ`-zCDP) relative to `Adj` when `0 ≤ ρ` and
`measureRenyiDiv α (M x) (M y) ≤ ofReal (ρ * α)` for all adjacent `x, y` and all `1 < α`
[BunSteinke2016, Definition 1.1; CanonneKamathSteinke2020, Definition 3]. -/
structure MeasureZeroConcentratedDP (Adj : D → D → Prop) (M : D → Measure Ω) (ρ : ℝ) : Prop where
  /-- The privacy parameter `ρ` is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- Every adjacent pair meets the linear-in-`α` Rényi divergence bound for all `1 < α`. -/
  bound : ∀ ⦃x y⦄, Adj x y → ∀ ⦃α : ℝ⦄, 1 < α →
    Probability.measureRenyiDiv α (M x) (M y) ≤ ENNReal.ofReal (ρ * α)

/-- On a countable measurable space with measurable singletons, `MeasureZeroConcentratedDP` on
`PMF.toMeasure` coincides with `ZeroConcentratedDP`. -/
theorem measureZeroConcentratedDP_toMeasure_iff {R : Type*} [Countable R] [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ} :
    MeasureZeroConcentratedDP Adj (fun x => (M x).toMeasure) ρ ↔
      ZeroConcentratedDP Adj M ρ := by
  constructor
  · intro h
    exact ⟨h.nonneg, fun x y hxy α hα => by
      simpa only [Probability.measureRenyiDiv_toMeasure_eq hα] using h.bound hxy hα⟩
  · intro h
    exact ⟨h.nonneg, fun x y hxy α hα => by
      simpa only [Probability.measureRenyiDiv_toMeasure_eq hα] using h.bound hxy hα⟩

namespace MeasureZeroConcentratedDP

variable {Adj : D → D → Prop} {M : D → Measure Ω} {ρ : ℝ}

/-- Specializing measure-level `ρ`-zCDP to a fixed finite order `1 < α` gives `(α, ρ * α)`-RDP. -/
theorem toRenyi (h : MeasureZeroConcentratedDP Adj M ρ) {α : ℝ} (hα : 1 < α) :
    MeasureRenyiDP Adj M α (ρ * α) :=
  ⟨hα, mul_nonneg h.nonneg (zero_lt_one.trans hα).le, fun _ _ hxy => h.bound hxy hα⟩

/-- Measure-level `ρ`-zCDP holds if and only if the mechanism is `(α, ρ * α)`-RDP for every
`1 < α`. -/
theorem iff_forall_renyi :
    MeasureZeroConcentratedDP Adj M ρ ↔
      ∀ ⦃α : ℝ⦄, 1 < α → MeasureRenyiDP Adj M α (ρ * α) := by
  refine ⟨fun h _ hα => h.toRenyi hα, fun h => ⟨?_, fun _ _ hxy _ hα => (h hα).bound hxy⟩⟩
  have h2 := (h one_lt_two).budget
  linarith

/-- `0`-zCDP forces adjacent inputs to produce identical output laws. -/
theorem eq_of_zero [∀ x, IsProbabilityMeasure (M x)] (h : MeasureZeroConcentratedDP Adj M 0)
    {x y : D} (hxy : Adj x y) : M x = M y := by
  have h0 : Probability.measureRenyiDiv 2 (M x) (M y) = 0 :=
    le_antisymm (by simpa using h.bound hxy one_lt_two) zero_le
  exact (Probability.measureRenyiDiv_eq_zero_iff one_lt_two (M x) (M y)).mp h0

/-- Measure-level zCDP is monotone in the privacy parameter `ρ`. -/
theorem mono {ρ' : ℝ} (h : MeasureZeroConcentratedDP Adj M ρ) (hρ : ρ ≤ ρ') :
    MeasureZeroConcentratedDP Adj M ρ' :=
  ⟨h.nonneg.trans hρ, fun _ _ hxy _ hα =>
    (h.bound hxy hα).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ (zero_lt_one.trans hα).le))⟩

/-- Measure-level zCDP is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : MeasureZeroConcentratedDP Adj M ρ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : MeasureZeroConcentratedDP Adj' M ρ :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hAdj hxy)⟩

/-- Precomposition preserves measure-level zCDP. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : MeasureZeroConcentratedDP Adj M ρ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    MeasureZeroConcentratedDP Adj' (M ∘ f) ρ :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hf hxy)⟩

/-- A constant probability mechanism satisfies `0`-zCDP. -/
theorem const (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasureZeroConcentratedDP Adj (fun _ => μ) 0 :=
  ⟨le_rfl, fun _ _ _ _ _ => by simp⟩

/-- Deterministic measurable post-processing preserves measure-level zCDP
[BunSteinke2016, Lemma 1.8]. -/
theorem map [∀ x, IsProbabilityMeasure (M x)] (h : MeasureZeroConcentratedDP Adj M ρ)
    {f : Ω → Ω'} (hf : Measurable f) :
    MeasureZeroConcentratedDP Adj (fun x => (M x).map f) ρ :=
  iff_forall_renyi.mpr fun _ hα => (h.toRenyi hα).map hf

/-- **Markov kernel post-processing** [BunSteinke2016, Lemma 1.8 and Lemma 2.3]: applying a Markov
kernel `κ` preserves measure-level `ρ`-zCDP. -/
theorem comp_kernel [∀ x, IsProbabilityMeasure (M x)] (h : MeasureZeroConcentratedDP Adj M ρ)
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    MeasureZeroConcentratedDP Adj (fun x => κ ∘ₘ M x) ρ :=
  iff_forall_renyi.mpr fun _ hα => (h.toRenyi hα).comp_kernel κ

/-- **Adaptive sequential composition** [BunSteinke2016, Lemma 1.7 and Lemma 2.3]: running a
`ρ₁`-zCDP measure mechanism `M₁` followed by an adaptively chosen `ρ₂`-zCDP Markov kernel `M₂ x`
produces a `(ρ₁ + ρ₂)`-zCDP joint law `M₁ x ⊗ₘ M₂ x`. -/
theorem compProd [MeasurableSpace.CountableOrCountablyGenerated Ω Ω']
    {M₁ : D → Measure Ω} [∀ x, IsProbabilityMeasure (M₁ x)]
    {M₂ : D → Kernel Ω Ω'} [∀ x, IsMarkovKernel (M₂ x)] {ρ₁ ρ₂ : ℝ}
    (h₁ : MeasureZeroConcentratedDP Adj M₁ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (h₂ : ∀ r₁, MeasureZeroConcentratedDP Adj (fun x => M₂ x r₁) ρ₂) :
    MeasureZeroConcentratedDP Adj (fun x => M₁ x ⊗ₘ M₂ x) (ρ₁ + ρ₂) :=
  iff_forall_renyi.mpr fun α hα => by
    have hcomp := (h₁.toRenyi hα).compProd (mul_nonneg hρ₂ (zero_lt_one.trans hα).le)
      fun r₁ => (h₂ r₁).toRenyi hα
    rwa [← add_mul] at hcomp

/-- Products of local measure-valued randomizers under `HammingAdjacent`. -/
theorem pi {ι X : Type*} {Y : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (Y i)]
    {M : ∀ i, X → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)] {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ∀ i, MeasureZeroConcentratedDP (fun _ _ => True) (M i) ρ) :
    MeasureZeroConcentratedDP HammingAdjacent (fun x => Measure.pi fun i => M i (x i)) ρ :=
  iff_forall_renyi.mpr fun _ hα =>
    MeasureRenyiDP.pi hα (mul_nonneg hρ (zero_lt_one.trans hα).le) fun i => (h i).toRenyi hα

/-- **Sharp conversion from measure-level zCDP to approximate DP** [CanonneKamathSteinke2020,
Corollary 13, eq. (15)]: if `M` is `ρ`-zCDP, then for every `ε : ℝ`, `M` is
`(ε, zcdpDelta ρ ε)`-differentially private. -/
theorem measureDifferentiallyPrivate_sharp [∀ x, IsProbabilityMeasure (M x)] (ε : ℝ)
    (h : MeasureZeroConcentratedDP Adj M ρ) :
    MeasureDifferentiallyPrivate Adj M ε (zcdpDelta ρ ε) := by
  intro x y hxy A hA
  have hle : ∀ α : ℝ, 1 < α →
      M x A ≤ ENNReal.ofReal (Real.exp ε) * M y A +
        ENNReal.ofReal (Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α) :=
    fun α hα => by
      simpa only [mul_comm ρ α] using
        (h.toRenyi hα).measureDifferentiallyPrivate_sharp ε hxy A hA
  have hsub : M x A - ENNReal.ofReal (Real.exp ε) * M y A ≤ zcdpDelta ρ ε :=
    le_zcdpDelta_iff.mpr fun α hα => tsub_le_iff_left.mpr (hle α hα)
  exact tsub_le_iff_left.mp hsub

/-- **Conversion from measure-level zCDP to approximate DP** [BunSteinke2016, Proposition 1.3 and
Lemma 3.5]: if `M` is `ρ`-zCDP, then for every `0 < δ`, `M` is
`(ρ + 2 * √(ρ * log (1 / δ)), ofReal δ)`-differentially private. -/
theorem measureDifferentiallyPrivate [∀ x, IsProbabilityMeasure (M x)] {δ : ℝ} (hδ : 0 < δ)
    (h : MeasureZeroConcentratedDP Adj M ρ) :
    MeasureDifferentiallyPrivate Adj M (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ)))
      (ENNReal.ofReal δ) :=
  (h.measureDifferentiallyPrivate_sharp _).mono le_rfl (zcdpDelta_add_two_sqrt_le h.nonneg hδ)

/-- **Inverse calibration from approximate DP to measure-level zCDP** [BunSteinke2016, Lemma 3.5]:
for `0 ≤ ε` and `0 < δ`, any mechanism satisfying `zcdpBudgetOfApproxDP ε δ`-zCDP is
`(ε, ofReal δ)`-differentially private. -/
theorem measureDifferentiallyPrivate_of_zcdpBudgetOfApproxDP [∀ x, IsProbabilityMeasure (M x)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : MeasureZeroConcentratedDP Adj M (zcdpBudgetOfApproxDP ε δ)) :
    MeasureDifferentiallyPrivate Adj M ε (ENNReal.ofReal δ) := by
  rcases le_total δ 1 with hδ1 | h1δ
  · simpa only [zcdpBudgetOfApproxDP_add_two_sqrt hε hδ hδ1] using
      h.measureDifferentiallyPrivate hδ
  · intro x y _ A _
    exact ((measure_mono (Set.subset_univ A)).trans_eq measure_univ).trans
      ((ENNReal.one_le_ofReal.mpr h1δ).trans le_add_self)

end MeasureZeroConcentratedDP

end MeasureZCDP

end Cslib.Privacy
