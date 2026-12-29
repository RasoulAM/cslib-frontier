/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import CslibFrontier.Probability.HypothesisTesting.GaussianTradeOff
import CslibFrontier.Privacy.DifferentialPrivacy.Hamming

/-!
# `f`-differential privacy and Gaussian differential privacy

This module formalizes the hypothesis-testing framework of **`f`-differential privacy (`f`-DP)**
and **Gaussian differential privacy (`μ`-GDP)** from [DongRothSu2022]:

* **Definitions:** a measure-valued mechanism `M : D → Measure Ω` is `f`-differentially private
  (`FDP Adj M f`) when `f α ≤ tradeOff (M x) (M y) α` for all adjacent `x, y` and `α ∈ [0, 1]`
  ([DongRothSu2022, Definition 2.3, p. 6]); it is `μ`-Gaussian differentially private
  (`GaussianDP Adj M μ`) when it is `gaussianTradeOff μ`-DP
  ([DongRothSu2022, Definition 2.6, p. 8]).
* **Post-processing & symmetrization:** deterministic measurable maps and Markov kernels preserve
  `FDP` and `GaussianDP` (`FDP.map`, `FDP.bind`, `GaussianDP.map`, `GaussianDP.bind`,
  [DongRothSu2022, Proposition 2.8, p. 10]); for symmetric adjacency, `FDP Adj M f` implies
  `FDP Adj M (max f f⁻¹)` (`FDP.symmetrize`, [DongRothSu2022, Proposition 2.4, p. 7]).
* **Equivalence with `(ε, δ)`-DP and primal–dual characterization:** for symmetric adjacency,
  `(ε, δ)`-DP is equivalent to `approxDPTradeOff ε δ`-DP at both the measure level
  (`approxDP_iff_fdp_approxDPTradeOff`) and the `PMF` level
  (`differentiallyPrivate_iff_fdp_approxDPTradeOff`, [DongRothSu2022, Proposition 2.5, p. 8]).
  Arbitrary collections of `(ε_i, δ_i)`-DP bounds correspond to the pointwise supremum trade-off
  function (`forall_approxDP_iff_fdp_iSup`, [DongRothSu2022, Proposition 2.11, p. 11]), and
  conversely `FDP Adj M f` for a symmetric trade-off function `f` is equivalent to
  `(ε, 1 + f*(-e^ε))`-DP for all `ε ≥ 0` (`fdp_iff_forall_approxDP`,
  [DongRothSu2022, Proposition 2.12, p. 11]).
* **Gaussian mechanism:** adding `𝒩(0, σ²)` noise to a query of sensitivity at most `Δ` is
  `(Δ / σ)`-GDP (`gaussianDP_gaussianMechanism`), specializing to `μ`-GDP at `σ = Δ / μ`
  (`gaussianDP_gaussianMechanism_of_mu`, [DongRothSu2022, Theorem 2.7, p. 9]), with pointwise
  tightness when `|q x - q y| = Δ` (`tradeOff_gaussianMechanism_eq_of_dist_eq`, eq. (7), p. 9).
* **Exact `μ`-GDP ↔ `(ε, δ)`-DP conversion:** for `0 < μ` and symmetric adjacency, `μ`-GDP is
  equivalent to `(ε, Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2))`-DP for all `ε ≥ 0`
  (`gaussianDP_iff_forall_approxDP`, `gaussianDP_toMeasure_iff_forall_differentiallyPrivate`,
  [DongRothSu2022, Corollary 2.13, p. 11]). At `μ = 0`, `0`-GDP means identical laws on adjacent
  datasets (`gaussianDP_zero_iff`).
* **Group privacy:** `FDP Adj M f` implies `tradeOffGroup f k`-DP for `k`-neighbors
  (`FDP.group_dist_le`), and `μ`-GDP implies `(k * μ)`-GDP for `k`-neighbors
  (`GaussianDP.group_dist_le`, [DongRothSu2022, Theorem 2.14, p. 12]).
* **Composition:** two-step adaptive composition (`GaussianDP.compProd`), `n`-step adaptive
  composition (`GaussianDP.adaptiveCompose`), and finite product composition (`GaussianDP.pi`)
  of `μ_i`-GDP mechanisms are `√(∑ μ_i²)`-GDP ([DongRothSu2022, Corollary 3.3, p. 15]).

## Main definitions

* `Cslib.Privacy.FDP`: `f`-differential privacy for measure-valued mechanisms.
* `Cslib.Privacy.GaussianDP`: `μ`-Gaussian differential privacy (`FDP` with `gaussianTradeOff μ`).
* `Cslib.Privacy.gaussianMechanism`: univariate additive Gaussian noise mechanism `q(x) + 𝒩(0, σ²)`.
* `Cslib.Privacy.AdaptiveTranscript`, `Cslib.Privacy.adaptiveCompose`: `n`-step adaptive
  composition via `Measure.compProd`.

## References

* [DongRothSu2022]
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Cslib.Privacy

open Probability

/-! ### `f`-differential privacy and Gaussian differential privacy -/

section Core

variable {D Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A measure-valued mechanism `M : D → Measure Ω` satisfies **`f`-differential privacy** with
respect to adjacency relation `Adj` if `f α ≤ T(M x, M y)(α)` for every adjacent pair `x, y` and
every `α ∈ [0, 1]` ([DongRothSu2022, Definition 2.3, p. 6]). -/
@[expose] def FDP (Adj : D → D → Prop) (M : D → Measure Ω) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y⦄, Adj x y → ∀ α ∈ Icc (0 : ℝ) 1, f α ≤ tradeOff (M x) (M y) α

/-- A measure-valued mechanism `M : D → Measure Ω` satisfies **`μ`-Gaussian differential privacy**
(`μ`-GDP) if it is `G_μ`-differentially private ([DongRothSu2022, Definition 2.6, p. 8]). -/
@[expose] def GaussianDP (Adj : D → D → Prop) (M : D → Measure Ω) (μ : ℝ) : Prop :=
  FDP Adj M (gaussianTradeOff μ)

/-- Pointwise lowering of the trade-off bound preserves `FDP`. -/
theorem FDP.mono {Adj : D → D → Prop} {M : D → Measure Ω} {f f' : ℝ → ℝ}
    (h : FDP Adj M f) (hle : ∀ α ∈ Icc (0 : ℝ) 1, f' α ≤ f α) : FDP Adj M f' :=
  fun _ _ hxy α hα => (hle α hα).trans (h hxy α hα)

/-- Raising the `μ` parameter weakens `GaussianDP`. -/
theorem GaussianDP.mono {Adj : D → D → Prop} {M : D → Measure Ω} {μ μ' : ℝ}
    (h : GaussianDP Adj M μ) (hμ : μ ≤ μ') : GaussianDP Adj M μ' :=
  FDP.mono h fun α _ => gaussianTradeOff_anti_left hμ α

/-- Strengthening the adjacency relation preserves `FDP`. -/
theorem FDP.mono_adj {Adj Adj' : D → D → Prop} {M : D → Measure Ω} {f : ℝ → ℝ}
    (h : FDP Adj M f) (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : FDP Adj' M f :=
  fun _ _ hxy => h (hAdj hxy)

/-- **Deterministic post-processing** for `f`-DP ([DongRothSu2022, Proposition 2.8, p. 10]). -/
theorem FDP.map {Adj : D → D → Prop} {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {f : ℝ → ℝ} (h : FDP Adj M f) {g : Ω → Ω'} (hg : Measurable g) :
    FDP Adj (fun x => (M x).map g) f :=
  fun x y hxy α hα => (h hxy α hα).trans (tradeOff_map_ge (M x) (M y) hg hα.1)

/-- **Randomized (Markov-kernel) post-processing** for `f`-DP
([DongRothSu2022, Proposition 2.8, p. 10]). -/
theorem FDP.bind {Adj : D → D → Prop} {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {f : ℝ → ℝ} (h : FDP Adj M f) {K : Ω → Measure Ω'} (hK : Measurable K)
    [∀ ω, IsProbabilityMeasure (K ω)] :
    FDP Adj (fun x => (M x).bind K) f :=
  fun x y hxy α hα => (h hxy α hα).trans (tradeOff_bind_ge (M x) (M y) hK hα.1)

/-- Deterministic post-processing preserves `μ`-GDP. -/
theorem GaussianDP.map {Adj : D → D → Prop} {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {μ : ℝ} (h : GaussianDP Adj M μ) {g : Ω → Ω'} (hg : Measurable g) :
    GaussianDP Adj (fun x => (M x).map g) μ :=
  FDP.map h hg

/-- Randomized post-processing preserves `μ`-GDP. -/
theorem GaussianDP.bind {Adj : D → D → Prop} {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {μ : ℝ} (h : GaussianDP Adj M μ) {K : Ω → Measure Ω'} (hK : Measurable K)
    [∀ ω, IsProbabilityMeasure (K ω)] :
    GaussianDP Adj (fun x => (M x).bind K) μ :=
  FDP.bind h hK

/-- **Symmetrization** ([DongRothSu2022, Proposition 2.4, p. 7]): for symmetric adjacency and a
trade-off function `f`, any `f`-DP mechanism is also `max f f⁻¹`-DP. -/
theorem FDP.symmetrize {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (h : FDP Adj M f) :
    FDP Adj M (fun α => max (f α) (tradeOffInv f α)) := fun _ _ hxy α hα =>
  max_le (h hxy α hα) (tradeOffInv_le_tradeOff_swap hf (h (hsym hxy)) hα)

end Core

/-! ### Equivalence with `(ε, δ)`-DP and primal–dual characterization -/

section PrimalDual

variable {D Ω : Type*} [MeasurableSpace Ω]

/-- **Equivalence of `(ε, δ)`-DP and `f_{ε,δ}`-DP** ([DongRothSu2022, Proposition 2.5, p. 8]):
for symmetric adjacency, measure-level `(ε, δ)`-differential privacy holds if and only if the
mechanism is `approxDPTradeOff ε δ`-DP. -/
theorem approxDP_iff_fdp_approxDPTradeOff {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] (ε δ : ℝ) :
    (∀ ⦃x y⦄, Adj x y → ∀ A : Set Ω, MeasurableSet A →
      (M x).real A ≤ Real.exp ε * (M y).real A + δ) ↔
      FDP Adj M (approxDPTradeOff ε δ) := by
  constructor
  · intro h x y hxy
    exact (approxClose_iff_tradeOff_ge (M x) (M y) ε δ).mp
      fun A hA => ⟨h hxy A hA, h (hsym hxy) A hA⟩
  · intro h x y hxy A hA
    exact ((approxClose_iff_tradeOff_ge (M x) (M y) ε δ).mpr (h hxy) A hA).1

private theorem pmf_toOuterMeasure_le_iff_toMeasure_real_le {R : Type*} [MeasurableSpace R]
    (p q : PMF R) {ε δ : ℝ} (hδ : 0 ≤ δ) {A : Set R} (hA : MeasurableSet A) :
    p.toOuterMeasure A ≤ ENNReal.ofReal (Real.exp ε) * q.toOuterMeasure A + ENNReal.ofReal δ ↔
      p.toMeasure.real A ≤ Real.exp ε * q.toMeasure.real A + δ := by
  have hp : p.toMeasure A = p.toOuterMeasure A := p.toMeasure_apply_eq_toOuterMeasure_apply hA
  have hq : q.toMeasure A = q.toOuterMeasure A := q.toMeasure_apply_eq_toOuterMeasure_apply hA
  rw [← hp, ← hq, ← ofReal_measureReal (μ := p.toMeasure) (s := A),
    ← ofReal_measureReal (μ := q.toMeasure) (s := A),
    ← ENNReal.ofReal_mul (Real.exp_pos ε).le,
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ,
    ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (Real.exp_pos ε).le measureReal_nonneg) hδ)]

private theorem pmf_forall_toOuterMeasure_le_iff {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] (p q : PMF R) {ε δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ A : Set R,
      p.toOuterMeasure A ≤ ENNReal.ofReal (Real.exp ε) * q.toOuterMeasure A + ENNReal.ofReal δ) ↔
      (∀ A : Set R, MeasurableSet A →
        p.toMeasure.real A ≤ Real.exp ε * q.toMeasure.real A + δ) := by
  constructor
  · intro h A hA
    exact (pmf_toOuterMeasure_le_iff_toMeasure_real_le p q hδ hA).mp (h A)
  · intro h A
    let S : Set R := p.support ∪ q.support
    let A' : Set R := A ∩ S
    have hA' : MeasurableSet A' :=
      ((p.support_countable.union q.support_countable).mono inter_subset_right).measurableSet
    have hEq : ∀ r : PMF R, r.support ⊆ S → r.toOuterMeasure A' = r.toOuterMeasure A := by
      intro r hr
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      congr 1
      funext a
      by_cases ha : a ∈ r.support
      · by_cases hA_a : a ∈ A
        · simp [A', hA_a, hr ha]
        · simp [A', hA_a]
      · have hr0 : r a = 0 := (PMF.apply_eq_zero_iff r a).mpr ha
        simp [Set.indicator, hr0]
    rw [← hEq p subset_union_left, ← hEq q subset_union_right]
    exact (pmf_toOuterMeasure_le_iff_toMeasure_real_le p q hδ hA').mpr (h A' hA')

/-- **Equivalence with canonical `PMF` `(ε, δ)`-DP** ([DongRothSu2022, Proposition 2.5, p. 8]):
for symmetric adjacency and `0 ≤ δ`, `DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ)` holds if
and only if `x ↦ (M x).toMeasure` is `approxDPTradeOff ε δ`-DP. -/
theorem differentiallyPrivate_iff_fdp_approxDPTradeOff {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {ε δ : ℝ} (hδ : 0 ≤ δ) :
    DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ) ↔
      FDP Adj (fun x => (M x).toMeasure) (approxDPTradeOff ε δ) := by
  rw [← approxDP_iff_fdp_approxDPTradeOff hsym ε δ]
  exact forall₃_congr fun x y _ => pmf_forall_toOuterMeasure_le_iff (M x) (M y) hδ

/-- **Dual to primal** ([DongRothSu2022, Proposition 2.11, p. 11]): for a nonempty index family
`{(ε i, δ i)}_{i : I}` with `0 ≤ ε i` and `0 ≤ δ i` and symmetric adjacency, `M` satisfies
`(ε i, δ i)`-DP for every `i` if and only if `M` is `(⨆ i, f_{ε i, δ i})`-DP. -/
theorem forall_approxDP_iff_fdp_iSup {ι : Type*} [Nonempty ι] {Adj : D → D → Prop}
    (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x) {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {ε δ : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hδ : ∀ i, 0 ≤ δ i) :
    (∀ i : ι, ∀ ⦃x y⦄, Adj x y → ∀ A : Set Ω, MeasurableSet A →
      (M x).real A ≤ Real.exp (ε i) * (M y).real A + δ i) ↔
      FDP Adj M (fun α => ⨆ i : ι, approxDPTradeOff (ε i) (δ i) α) := by
  have hbdd : ∀ α ∈ Icc (0 : ℝ) 1,
      BddAbove (range fun i : ι => approxDPTradeOff (ε i) (δ i) α) := by
    intro α hα
    refine ⟨1 - α, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((isSymmetricTradeOff_approxDPTradeOff (hε i) (hδ i)).1.2.2.2 α hα).2
  constructor
  · intro h x y hxy α hα
    refine ciSup_le fun i => ?_
    exact (approxDP_iff_fdp_approxDPTradeOff hsym (ε i) (δ i)).mp (h i) hxy α hα
  · intro h i
    rw [approxDP_iff_fdp_approxDPTradeOff hsym (ε i) (δ i)]
    intro x y hxy α hα
    exact (le_ciSup (hbdd α hα) i).trans (h hxy α hα)

/-- **Primal to dual** ([DongRothSu2022, Proposition 2.12, p. 11]): for symmetric adjacency and a
symmetric trade-off function `f`, `M` is `f`-DP if and only if `M` is `(ε, 1 + f*(-e^ε))`-DP for
every `ε ≥ 0`. -/
theorem fdp_iff_forall_approxDP {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    FDP Adj M f ↔
      ∀ ε ≥ (0 : ℝ), ∀ ⦃x y⦄, Adj x y → ∀ A : Set Ω, MeasurableSet A →
        (M x).real A ≤ Real.exp ε * (M y).real A + (1 + tradeOffConj f (-Real.exp ε)) := by
  constructor
  · intro h ε hε x y hxy A hA
    exact ((tradeOff_ge_iff_forall_approxClose (M x) (M y) hf).mp (h hxy) ε hε A hA).1
  · intro h x y hxy
    exact (tradeOff_ge_iff_forall_approxClose (M x) (M y) hf).mpr
      fun ε hε A hA => ⟨h ε hε hxy A hA, h ε hε (hsym hxy) A hA⟩

/-- `PMF` specialization of primal–dual equivalence ([DongRothSu2022, Proposition 2.12, p. 11]). -/
theorem fdp_toMeasure_iff_forall_differentiallyPrivate {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {f : ℝ → ℝ} (hf : IsSymmetricTradeOff f) :
    FDP Adj (fun x => (M x).toMeasure) f ↔
      ∀ ε ≥ (0 : ℝ), DifferentiallyPrivate Adj M ε
        (ENNReal.ofReal (1 + tradeOffConj f (-Real.exp ε))) := by
  rw [fdp_iff_forall_approxDP hsym hf]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  have hδ0 : 0 ≤ 1 + tradeOffConj f (-Real.exp ε) := by
    have h0 := le_tradeOffConj hf.1 (-Real.exp ε) ⟨le_rfl, zero_le_one⟩
    have hf0 : f 0 ≤ 1 := (hf.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.trans_eq (sub_zero 1)
    linarith
  exact forall₃_congr fun x y _ => (pmf_forall_toOuterMeasure_le_iff (M x) (M y) hδ0).symm

end PrimalDual

/-! ### Gaussian mechanism and exact `μ`-GDP to `(ε, δ)`-DP conversion -/

section GaussianMechanism

variable {D Ω : Type*} [MeasurableSpace Ω]

/-- The univariate **Gaussian mechanism** `M(x) = q(x) + 𝒩(0, σ²)`, formalized as
`gaussianReal (q x) (σ ^ 2).toNNReal` ([DongRothSu2022, Theorem 2.7, p. 9]). -/
@[expose] noncomputable def gaussianMechanism (q : D → ℝ) (σ : ℝ) (x : D) : Measure ℝ :=
  gaussianReal (q x) (σ ^ 2).toNNReal

instance isProbabilityMeasure_gaussianMechanism (q : D → ℝ) (σ : ℝ) (x : D) :
    IsProbabilityMeasure (gaussianMechanism q σ x) := by
  unfold gaussianMechanism
  infer_instance

/-- Exact trade-off function between two outputs of `gaussianMechanism` for `0 < σ`. -/
theorem tradeOff_gaussianMechanism (q : D → ℝ) {σ : ℝ} (hσ : 0 < σ) (x y : D)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianMechanism q σ x) (gaussianMechanism q σ y) α =
      gaussianTradeOff (|q x - q y| / σ) α := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h0
    have hcoe : ((σ ^ 2).toNNReal : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hcoe
    exact (pow_pos hσ 2).ne' hcoe
  rw [gaussianMechanism, gaussianMechanism, tradeOff_gaussianReal (q x) (q y) hv hα,
    Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ.le]

/-- **Gaussian mechanism `μ`-GDP** ([DongRothSu2022, Theorem 2.7, p. 9]): adding `𝒩(0, σ²)` noise
with `0 < σ` to a query of sensitivity at most `Δ` is `(Δ / σ)`-GDP. -/
theorem gaussianDP_gaussianMechanism {Adj : D → D → Prop} {q : D → ℝ} {Δ σ : ℝ}
    (hq : Sensitivity Adj q Δ) (hσ : 0 < σ) :
    GaussianDP Adj (gaussianMechanism q σ) (Δ / σ) := by
  intro x y hxy α hα
  rw [tradeOff_gaussianMechanism q hσ x y hα]
  exact gaussianTradeOff_anti_left (div_le_div_of_nonneg_right (hq hxy) hσ.le) α

/-- **Gaussian mechanism calibrated to `μ`-GDP** ([DongRothSu2022, Theorem 2.7, p. 9]): with noise
scale `σ = Δ / μ` (`0 < μ`), `q(x) + 𝒩(0, (Δ / μ)²)` is `μ`-GDP. -/
theorem gaussianDP_gaussianMechanism_of_mu {Adj : D → D → Prop} {q : D → ℝ} {Δ μ : ℝ}
    (hq : Sensitivity Adj q Δ) (hμ : 0 < μ) :
    GaussianDP Adj (gaussianMechanism q (Δ / μ)) μ := by
  rcases lt_trichotomy Δ 0 with hΔ | rfl | hΔ
  · intro x y hxy
    exact absurd (hq hxy) (not_le_of_gt (hΔ.trans_le (abs_nonneg _)))
  · intro x y hxy α hα
    have hqeq : q x = q y := sub_eq_zero.mp (abs_nonpos_iff.mp (hq hxy))
    rw [gaussianMechanism, gaussianMechanism, hqeq, tradeOff_self _ hα]
    exact gaussianTradeOff_le_one_sub hμ.le hα
  · have h := gaussianDP_gaussianMechanism hq (div_pos hΔ hμ)
    rwa [div_div_cancel₀ hΔ.ne'] at h

/-- **Pointwise tightness of the Gaussian mechanism** ([DongRothSu2022, eq. (7), p. 9]): any pair
`x, y` attaining `|q x - q y| = Δ` satisfies `T(M x, M y)(α) = G_{Δ / σ}(α)` on `[0, 1]`. -/
theorem tradeOff_gaussianMechanism_eq_of_dist_eq {q : D → ℝ} {Δ σ : ℝ} (hσ : 0 < σ)
    {x y : D} (hxy : |q x - q y| = Δ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeOff (gaussianMechanism q σ x) (gaussianMechanism q σ y) α =
      gaussianTradeOff (Δ / σ) α := by
  rw [tradeOff_gaussianMechanism q hσ x y hα, hxy]

/-- **Exact `μ`-GDP to `(ε, δ)`-DP equivalence** ([DongRothSu2022, Corollary 2.13, p. 11]):
for symmetric adjacency and `0 < μ`, a mechanism is `μ`-GDP if and only if it is
`(ε, Φ(-ε/μ + μ/2) - e^ε Φ(-ε/μ - μ/2))`-DP for every `ε ≥ 0`. -/
theorem gaussianDP_iff_forall_approxDP {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] {μ : ℝ} (hμ : 0 < μ) :
    GaussianDP Adj M μ ↔
      ∀ ε ≥ (0 : ℝ), ∀ ⦃x y⦄, Adj x y → ∀ A : Set Ω, MeasurableSet A →
        (M x).real A ≤ Real.exp ε * (M y).real A + gaussianDelta μ ε := by
  rw [GaussianDP, fdp_iff_forall_approxDP hsym (isSymmetricTradeOff_gaussianTradeOff hμ.le)]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [one_add_tradeOffConj_gaussianTradeOff hμ ε]

/-- `PMF` specialization of exact `μ`-GDP to `(ε, δ)`-DP equivalence
([DongRothSu2022, Corollary 2.13, p. 11]). -/
theorem gaussianDP_toMeasure_iff_forall_differentiallyPrivate {R : Type*} [MeasurableSpace R]
    [MeasurableSingletonClass R] {Adj : D → D → Prop} (hsym : ∀ ⦃x y⦄, Adj x y → Adj y x)
    {M : D → PMF R} {μ : ℝ} (hμ : 0 < μ) :
    GaussianDP Adj (fun x => (M x).toMeasure) μ ↔
      ∀ ε ≥ (0 : ℝ), DifferentiallyPrivate Adj M ε (ENNReal.ofReal (gaussianDelta μ ε)) := by
  rw [GaussianDP, fdp_toMeasure_iff_forall_differentiallyPrivate hsym
    (isSymmetricTradeOff_gaussianTradeOff hμ.le)]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [one_add_tradeOffConj_gaussianTradeOff hμ ε]

/-- At `μ = 0`, `0`-GDP means adjacent datasets induce identical output distributions. -/
theorem gaussianDP_zero_iff {Adj : D → D → Prop}
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)] :
    GaussianDP Adj M 0 ↔ ∀ ⦃x y⦄, Adj x y → M x = M y := by
  constructor
  · intro h x y hxy
    have hclose : ∀ A : Set Ω, MeasurableSet A →
        (M x).real A ≤ Real.exp 0 * (M y).real A + 0 ∧
        (M y).real A ≤ Real.exp 0 * (M x).real A + 0 := by
      rw [approxClose_iff_tradeOff_ge]
      intro α hα
      have h0 := h hxy α hα
      rw [gaussianTradeOff_zero_left hα] at h0
      have hf : approxDPTradeOff 0 0 α = 1 - α := by
        simp [approxDPTradeOff, sub_nonneg.mpr hα.2]
      rwa [hf]
    ext A hA
    obtain ⟨h1, h2⟩ := hclose A hA
    simp only [Real.exp_zero, one_mul, add_zero] at h1 h2
    have heq : (M x).real A = (M y).real A := le_antisymm h1 h2
    rw [← ofReal_measureReal (μ := M x) (s := A), ← ofReal_measureReal (μ := M y) (s := A), heq]
  · intro h x y hxy α hα
    rw [h hxy, tradeOff_self _ hα, gaussianTradeOff_zero_left hα]

end GaussianMechanism

/-! ### Group privacy for `f`-DP and `μ`-GDP -/

section GroupPrivacy

variable {D Ω : Type*} [MeasurableSpace Ω]

private theorem tradeOffGroup_mapsTo {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (k : ℕ) :
    MapsTo (tradeOffGroup f k) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  induction k with
  | zero =>
    intro α hα
    rw [tradeOffGroup_zero]
    exact ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩
  | succ k ih =>
    intro α hα
    rw [tradeOffGroup_succ, tradeOffComp]
    have hk := ih hα
    exact hf.mapsTo_Icc ⟨sub_nonneg.mpr hk.2, by linarith [hk.1]⟩

/-- **Group privacy for `f`-DP** ([DongRothSu2022, Theorem 2.14, p. 12]): for any `ℕ`-valued
distance with zero-distance equality and exact-distance one-step adjacency interpolation, an
`f`-DP mechanism (for a trade-off function `f`) is `tradeOffGroup f k`-DP for `dist x y ≤ k`. -/
theorem FDP.group_dist_le {Adj : D → D → Prop} {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y = k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {f : ℝ → ℝ} (hf : IsTradeOffFunction f) (h : FDP Adj M f) (k : ℕ) :
    FDP (fun x y => dist x y ≤ k) M (tradeOffGroup f k) := by
  induction k with
  | zero =>
    intro x y hxy α hα
    obtain rfl := h0 (Nat.le_zero.mp hxy)
    rw [tradeOffGroup_zero, tradeOff_self _ hα]
  | succ k ih =>
    intro x y hxy α hα
    rcases Nat.lt_or_eq_of_le hxy with hlt | heq
    · have hle : dist x y ≤ k := Nat.lt_succ_iff.mp hlt
      have h1 := ih hle α hα
      rw [tradeOffGroup_succ, tradeOffComp]
      have hk := tradeOffGroup_mapsTo hf k hα
      have hf_le := (hf.2.2.2 (1 - tradeOffGroup f k α) ⟨sub_nonneg.mpr hk.2, by linarith [hk.1]⟩).2
      linarith
    · obtain ⟨z, hxz, hzy⟩ := hstep heq
      rw [tradeOffGroup_succ]
      exact tradeOff_ge_comp_of_ge (ih hxz)
        (fun β hβ => (tradeOffGroup_mapsTo hf k hβ).1) (h hzy) hf.2.2.1 hα

/-- **Group privacy for `μ`-GDP** ([DongRothSu2022, Theorem 2.14, p. 12]): under the same distance
hypotheses, a `μ`-GDP mechanism (`0 ≤ μ`) is `(k * μ)`-GDP for groups of size `k`. -/
theorem GaussianDP.group_dist_le {Adj : D → D → Prop} {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y = k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    {M : D → Measure Ω} [∀ x, IsProbabilityMeasure (M x)]
    {μ : ℝ} (hμ : 0 ≤ μ) (h : GaussianDP Adj M μ) (k : ℕ) :
    GaussianDP (fun x y => dist x y ≤ k) M (k * μ) := by
  have hg := FDP.group_dist_le h0 hstep (isSymmetricTradeOff_gaussianTradeOff hμ).1 h k
  intro x y hxy α hα
  rw [← gaussianTradeOff_group μ k hα]
  exact hg hxy α hα

end GroupPrivacy

/-! ### Adaptive and product composition of `μ`-GDP mechanisms -/

section Composition

variable {D : Type*}

/-- **Two-step adaptive composition of `μ`-GDP mechanisms**
([DongRothSu2022, Corollary 3.3, p. 15]): if `M₁` is `μ₁`-GDP and the second-stage kernel
`K₂ · y` is `μ₂`-GDP for every first-stage output `y`, then the joint mechanism
`x ↦ (M₁ x).compProd (K₂ x)` is `√(μ₁² + μ₂²)`-GDP. -/
theorem GaussianDP.compProd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {Adj : D → D → Prop} {M₁ : D → Measure Ω₁} [∀ x, IsProbabilityMeasure (M₁ x)]
    {K₂ : D → Kernel Ω₁ Ω₂} [∀ x, IsMarkovKernel (K₂ x)] {μ₁ μ₂ : ℝ}
    (h₁ : GaussianDP Adj M₁ μ₁)
    (h₂ : ∀ y : Ω₁, GaussianDP Adj (fun x => K₂ x y) μ₂) :
    GaussianDP Adj (fun x => (M₁ x).compProd (K₂ x)) √(μ₁ ^ 2 + μ₂ ^ 2) :=
  fun x y hxy _ hα => tradeOff_compProd_gaussianTradeOff_ge (M₁ x) (M₁ y) (K₂ x) (K₂ y)
    (h₁ hxy) (fun z => h₂ z hxy) hα

/-- Transcript type of an `n`-step adaptive sequence of mechanisms with step outputs `Y k`. -/
@[expose] def AdaptiveTranscript (Y : ℕ → Type*) : ℕ → Type _
  | 0 => PUnit
  | k + 1 => AdaptiveTranscript Y k × Y k

instance instMeasurableSpaceAdaptiveTranscript (Y : ℕ → Type*) [∀ k, MeasurableSpace (Y k)] :
    ∀ n, MeasurableSpace (AdaptiveTranscript Y n)
  | 0 => ⊤
  | k + 1 =>
    letI := instMeasurableSpaceAdaptiveTranscript Y k
    Prod.instMeasurableSpace

/-- `n`-step **adaptive composition** of Markov-kernel mechanisms `K k : D → Kernel (T k) (Y k)`
([DongRothSu2022, §3, eq. (9), p. 13]). -/
@[expose] noncomputable def adaptiveCompose {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (K : (k : ℕ) → D → Kernel (AdaptiveTranscript Y k) (Y k)) :
    (n : ℕ) → D → Measure (AdaptiveTranscript Y n)
  | 0, _ => Measure.dirac PUnit.unit
  | k + 1, x => (adaptiveCompose K k x).compProd (K k x)

instance isProbabilityMeasure_adaptiveCompose {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (K : (k : ℕ) → D → Kernel (AdaptiveTranscript Y k) (Y k)) [∀ k x, IsMarkovKernel (K k x)]
    (x : D) : ∀ n, IsProbabilityMeasure (adaptiveCompose K n x)
  | 0 => Measure.dirac.isProbabilityMeasure
  | k + 1 => by
    have := isProbabilityMeasure_adaptiveCompose K x k
    change IsProbabilityMeasure ((adaptiveCompose K k x).compProd (K k x))
    infer_instance

/-- **`n`-step adaptive composition of `μ_k`-GDP mechanisms**
([DongRothSu2022, Corollary 3.3, p. 15]): if every round `k < n` is `μ k`-GDP for every prior
transcript, then the `n`-fold adaptive composition is `√(∑ k ∈ Finset.range n, (μ k)²)`-GDP. -/
theorem GaussianDP.adaptiveCompose {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    {Adj : D → D → Prop}
    {K : (k : ℕ) → D → Kernel (AdaptiveTranscript Y k) (Y k)} [∀ k x, IsMarkovKernel (K k x)]
    {μ : ℕ → ℝ} (n : ℕ)
    (h : ∀ k < n, ∀ t : AdaptiveTranscript Y k, GaussianDP Adj (fun x => K k x t) (μ k)) :
    GaussianDP Adj (Cslib.Privacy.adaptiveCompose K n) √(∑ k ∈ Finset.range n, μ k ^ 2) := by
  induction n with
  | zero =>
    intro x y _ α hα
    change gaussianTradeOff √(∑ k ∈ Finset.range 0, μ k ^ 2) α ≤
      tradeOff (Measure.dirac PUnit.unit) (Measure.dirac PUnit.unit) α
    rw [Finset.range_zero, Finset.sum_empty, Real.sqrt_zero, gaussianTradeOff_zero_left hα,
      tradeOff_self _ hα]
  | succ n ih =>
    have hcomp := GaussianDP.compProd (ih fun k hk => h k (Nat.lt_succ_of_lt hk))
      (h n (Nat.lt_succ_self n))
    have hsq : √(∑ k ∈ Finset.range n, μ k ^ 2) ^ 2 + μ n ^ 2 =
        ∑ k ∈ Finset.range (n + 1), μ k ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _), Finset.sum_range_succ]
    rwa [hsq] at hcomp

/-- **Finite non-adaptive product composition of `μ_i`-GDP mechanisms**
([DongRothSu2022, Corollary 3.3, p. 15]): independent mechanisms `M i` satisfying `μ i`-GDP
jointly satisfy `√(∑ i, (μ i)²)`-GDP. -/
theorem GaussianDP.pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {Adj : D → D → Prop} {M : (i : ι) → D → Measure (Y i)} [∀ i x, IsProbabilityMeasure (M i x)]
    {μ : ι → ℝ} (hM : ∀ i, GaussianDP Adj (M i) (μ i)) :
    GaussianDP Adj (fun x => Measure.pi fun i => M i x) √(∑ i : ι, μ i ^ 2) :=
  fun _ _ hxy _ hα => tradeOff_pi_gaussianTradeOff_ge (fun i => hM i hxy) hα

end Composition

/-! ### Non-vacuous positive and falsification witnesses -/

private theorem boolCount2_sensitivity :
    Sensitivity (HammingAdjacent (ι := Fin 2) (X := Bool))
      (fun x => ∑ i : Fin 2, if x i then (1 : ℝ) else 0) 1 := by
  intro x y hxy
  by_cases heq : x = y
  · subst heq
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hsub : (∑ j : Fin 2, if x j then (1 : ℝ) else 0) -
        (∑ j : Fin 2, if y j then (1 : ℝ) else 0) =
        (if x i then (1 : ℝ) else 0) - (if y i then 1 else 0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · intro j _ hji
        rw [hxy.eq_of_ne hi hji, sub_self]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    rw [hsub]
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

private theorem boolCount2_dist_zero_one :
    |(∑ i : Fin 2, if (![false, false] : Fin 2 → Bool) i then (1 : ℝ) else 0) -
      (∑ i : Fin 2, if (![true, false] : Fin 2 → Bool) i then (1 : ℝ) else 0)| = 1 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
    ↓reduceIte, add_zero]
  norm_num

/-- Non-degenerate positive witness on `Fin 2 → Bool` with `HammingAdjacent`: the counting query
has sensitivity `1`, `gaussianMechanism q 1` is `1`-GDP with exact tightness on adjacent datasets
`![false, false]` and `![true, false]`, satisfies exact `(1, gaussianDelta 1 1)`-DP with
`0 ≤ gaussianDelta 1 1 < 1`, and satisfies `2`-GDP for groups of size `2`. -/
private example :
    let q : (Fin 2 → Bool) → ℝ := fun x => ∑ i : Fin 2, if x i then 1 else 0
    GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (gaussianMechanism q 1) 1 ∧
      tradeOff (gaussianMechanism q 1 ![false, false]) (gaussianMechanism q 1 ![true, false])
        (1 / 2) = gaussianTradeOff 1 (1 / 2) ∧
      0 ≤ gaussianDelta 1 1 ∧ gaussianDelta 1 1 < 1 ∧
      GaussianDP (fun x y => hammingDist x y ≤ 2) (gaussianMechanism q 1) 2 := by
  intro q
  have hgdp : GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (gaussianMechanism q 1) 1 := by
    have h := gaussianDP_gaussianMechanism boolCount2_sensitivity one_pos
    simpa only [div_one] using h
  have htight := tradeOff_gaussianMechanism_eq_of_dist_eq (q := q) one_pos boolCount2_dist_zero_one
    (α := 1 / 2) (by norm_num)
  rw [div_one] at htight
  have h0 : ∀ ⦃x y : Fin 2 → Bool⦄, hammingDist x y = 0 → x = y := fun _ _ h =>
    hammingDist_eq_zero.mp h
  have hstep : ∀ ⦃k : ℕ⦄ ⦃x y : Fin 2 → Bool⦄, hammingDist x y = k + 1 →
      ∃ z, hammingDist x z ≤ k ∧ HammingAdjacent z y := fun _ _ _ hxy =>
    exists_hammingDist_le_and_hammingAdjacent hxy.le
  have hgrp := GaussianDP.group_dist_le h0 hstep zero_le_one hgdp 2
  norm_num at hgrp
  exact ⟨hgdp, htight, gaussianDelta_nonneg one_pos 1, gaussianDelta_lt_one 1 1, hgrp⟩

/-- Falsification witness on `Fin 2 → Bool`: the `1`-GDP counting Gaussian mechanism is strictly
NOT `(1 / 2)`-GDP, witnessing non-vacuity and sharpness of `GaussianDP`. -/
private example :
    let q : (Fin 2 → Bool) → ℝ := fun x => ∑ i : Fin 2, if x i then 1 else 0
    ¬ GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (gaussianMechanism q 1) (1 / 2) := by
  intro q hbad
  have hadj : HammingAdjacent (ι := Fin 2) (X := Bool) ![false, false] ![true, false] := by
    rw [hammingAdjacent_iff_hammingDist_le_one]
    decide
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hle := hbad hadj (1 / 2) hmem
  rw [tradeOff_gaussianMechanism_eq_of_dist_eq (q := q) one_pos boolCount2_dist_zero_one hmem,
    div_one, gaussianTradeOff_apply_of_mem_Ioo 1 hioo,
    gaussianTradeOff_apply_of_mem_Ioo (1 / 2) hioo] at hle
  have hlt : cdf (gaussianReal 0 1) (gaussianQuantile (1 - 1 / 2) - 1) <
      cdf (gaussianReal 0 1) (gaussianQuantile (1 - 1 / 2) - 1 / 2) :=
    strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  linarith

/-- Genuinely adaptive 2-round composition witness on `Fin 2 → Bool` (`HammingAdjacent`):
round 0 releases `q₀(x) + 𝒩(0, (1/3)²)` (`3`-GDP), and round 1 adaptively flips the query sign
based on whether round 0's output is positive before adding `𝒩(0, (1/4)²)` (`4`-GDP); the 2-round
`adaptiveCompose` transcript is `5`-GDP (`√(3² + 4²) = 5`), while rounds `k ≥ 2` are unguarded. -/
private example :
    let q : (Fin 2 → Bool) → ℝ := fun x => ∑ i : Fin 2, if x i then 1 else 0
    let K : (k : ℕ) → (Fin 2 → Bool) → Kernel (AdaptiveTranscript (fun _ => ℝ) k) ℝ :=
      fun k x => match k with
        | 0 => Kernel.const _ (gaussianMechanism q (1 / 3) x)
        | 1 => Kernel.piecewise
            (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd)
            (Kernel.const _ (gaussianMechanism q (1 / 4) x))
            (Kernel.const _ (gaussianMechanism (fun d => -q d) (1 / 4) x))
        | _ + 2 => Kernel.const _ (Measure.dirac (q x))
    GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (adaptiveCompose K 2) 5 := by
  intro q K
  have hsens_neg : Sensitivity (HammingAdjacent (ι := Fin 2) (X := Bool)) (fun d => -q d) 1 := by
    intro x y hxy
    have : |-q x - -q y| = |q x - q y| := by
      rw [show -q x - -q y = -(q x - q y) by ring, abs_neg]
    rw [this]
    exact boolCount2_sensitivity hxy
  have : ∀ k x, IsMarkovKernel (K k x) := fun k x => by
    match k with
    | 0 => exact inferInstanceAs (IsMarkovKernel (Kernel.const _ _))
    | 1 => exact inferInstanceAs (IsMarkovKernel (Kernel.piecewise _ _ _))
    | _ + 2 => exact inferInstanceAs (IsMarkovKernel (Kernel.const _ _))
  let μ : ℕ → ℝ := fun k => if k = 0 then 3 else 4
  have hrounds : ∀ k < 2, ∀ t : AdaptiveTranscript (fun _ => ℝ) k,
      GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (fun x => K k x t) (μ k) := by
    intro k hk t
    match k with
    | 0 =>
      simpa only [K, μ, Kernel.const_apply, ↓reduceIte, one_div_div, div_one] using
        gaussianDP_gaussianMechanism boolCount2_sensitivity (by norm_num : (0 : ℝ) < 1 / 3)
    | 1 =>
      change GaussianDP _ (fun x => if (0 : ℝ) < t.2 then gaussianMechanism q (1 / 4) x
        else gaussianMechanism (fun d => -q d) (1 / 4) x) 4
      split_ifs
      · simpa only [one_div_div, div_one] using
          gaussianDP_gaussianMechanism boolCount2_sensitivity (by norm_num : (0 : ℝ) < 1 / 4)
      · simpa only [one_div_div, div_one] using
          gaussianDP_gaussianMechanism hsens_neg (by norm_num : (0 : ℝ) < 1 / 4)
    | _ + 2 => omega
  have hcomp := GaussianDP.adaptiveCompose (K := K) (μ := μ) 2 hrounds
  have h5 : √(∑ k ∈ Finset.range 2, μ k ^ 2) = 5 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, μ,
      ↓reduceIte, one_ne_zero]
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [h5] at hcomp

/-- `μ = 0` boundary witness (`gaussianDP_zero_iff`): a constant mechanism is `0`-GDP, whereas a
non-constant query with Gaussian noise is strictly not `0`-GDP. -/
private example :
    let q : (Fin 2 → Bool) → ℝ := fun x => ∑ i : Fin 2, if x i then 1 else 0
    GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool))
        (fun _ => gaussianReal (0 : ℝ) 1) 0 ∧
      ¬ GaussianDP (HammingAdjacent (ι := Fin 2) (X := Bool)) (gaussianMechanism q 1) 0 := by
  intro q
  refine ⟨gaussianDP_zero_iff.mpr fun _ _ _ => rfl, fun h0 => ?_⟩
  have hadj : HammingAdjacent (ι := Fin 2) (X := Bool) ![false, false] ![true, false] := by
    rw [hammingAdjacent_iff_hammingDist_le_one]
    decide
  have hmeq : gaussianReal (q ![false, false]) 1 = gaussianReal (q ![true, false]) 1 := by
    simpa [gaussianMechanism] using gaussianDP_zero_iff.mp h0 hadj
  have hmean := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) hmeq
  rw [integral_id_gaussianReal, integral_id_gaussianReal] at hmean
  simp only [q, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true,
    ↓reduceIte, add_zero] at hmean
  norm_num at hmean

end Cslib.Privacy
