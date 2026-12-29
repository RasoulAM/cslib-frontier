/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
public import CslibFrontier.Probability.IID.Fintype
import Mathlib.Tactic.Linarith

/-!
# OpenDP-style combinator framework for differential privacy

This module formalizes an OpenDP-style compositional calculus of domains (`Set α`), parameterized
dataset metrics (`DataMetric`), post-processing-invariant output privacy measures
(`PrivacyMeasure` and `ComposablePrivacyMeasure`), deterministic `Transformation`s certified by a
`stabilityMap`, and randomized `Measurement`s certified by a `privacyMap`. It is a library-original
Lean formulation conceptually inspired by the OpenDP programming framework and its survey
presentation [GaboardiHayVadhan2024, §§2.1–2.2] (building on PINQ and Fuzz), constructed directly
over `Cslib.Privacy`'s existing `DifferentiallyPrivate`, `RenyiDifferentiallyPrivate`,
`ZeroConcentratedDP`, `HammingAdjacent`, and `HistogramAdjacent` abstractions without introducing
parallel privacy predicates or importing leaf mechanism modules.

## Main definitions

* `Cslib.Privacy.DataMetric`: preordered closeness relation on datasets or intermediate values,
  instantiated by `adjMetric`, `hammingMetric`, `symmetricDistanceMetric`, and `absDistMetric`.
* `Cslib.Privacy.PrivacyMeasure`, `Cslib.Privacy.ComposablePrivacyMeasure`: monotone,
  post-processing-invariant (and adaptively composable) closeness relations on `PMF` output laws,
  instantiated by `pureDPMeasure`, `approxDPMeasure`, `renyiDPMeasure`, and `zcdpMeasure`.
* `Cslib.Privacy.PrivacyMeasureMap`: sound privacy-measure conversions (`pureToApproxDP`,
  `renyiToApproxDP`, `zcdpToRenyi`, `zcdpToApproxDP`, `zcdpToApproxDPSharp`).
* `Cslib.Privacy.Transformation`: deterministic map between `(Domain, DataMetric)` spaces with a
  `stabilityMap`, including `Transformation.comp`, `rowCountTransformation`, `clampTransformation`,
  `boundedMeanTransformation`, and `mapHistogramTransformation`.
* `Cslib.Privacy.Measurement`: randomized mechanism `α → PMF β` with a `privacyMap`, including
  chaining (`Measurement.compTransformation`), post-processing (`Measurement.postProcess`,
  `Measurement.bind`), measure conversion (`Measurement.mapMeasure`, `Measurement.toZCDPOfPure`),
  sequential composition (`Measurement.bindPair`, `Measurement.prod`, `Measurement.composeFin`,
  `Measurement.adaptiveComposition`), and disjoint-partition parallel composition
  (`Measurement.parallelPartition`, `Measurement.parallelPartitionRowCount`).
* `Cslib.Privacy.filterHistogram`, `Cslib.Privacy.mapHistogram`: predicate filtering and record
  mapping on `Histogram X`.

## Main results

* `Cslib.Privacy.Measurement.differentiallyPrivate_of_pure`,
  `Cslib.Privacy.Measurement.differentiallyPrivate`,
  `Cslib.Privacy.Measurement.renyiDifferentiallyPrivate`,
  `Cslib.Privacy.Measurement.zeroConcentratedDP`: sound bridges between OpenDP `Measurement`s and
  `Cslib.Privacy`'s existing DP, RDP, and zCDP predicates.
* `Cslib.Privacy.composeFin_close`, `Cslib.Privacy.adaptiveComposition_close`,
  `Cslib.Privacy.composeBudget_eq_sum`, `Cslib.Privacy.composeBudget_approxDPMeasure`,
  `Cslib.Privacy.adaptiveBudget_eq_sum`, `Cslib.Privacy.adaptiveBudget_approxDPMeasure`:
  measure-polymorphic batch and adaptive sequential composition with additive budget reductions.
* `Cslib.Privacy.histogramL1Dist_mapHistogram_le`,
  `Cslib.Privacy.histogramL1Dist_filterHistogram_le`,
  `Cslib.Privacy.sum_histogramL1Dist_filterHistogram_eq`: `1`-stability of histogram maps/filters
  and exact `ℓ₁` partition decomposition.
* `Cslib.Privacy.parallelPartition_close`, `Cslib.Privacy.parallelPartition_rowCount_close`:
  measure-polymorphic disjoint-partition parallel composition under add/remove
  (`HistogramAdjacent`) and row-replacement (`HammingAdjacent`) adjacency, independent of partition
  size.

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
* [M. Gaboardi, M. Hay, and S. Vadhan, *Programming Frameworks for Differential
  Privacy*][GaboardiHayVadhan2024]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

open scoped ENNReal
open Cslib.Probability.PMF (monad_bind_eq_bind monad_pure_eq_pure)

public section

namespace Cslib.Privacy

universe u u₁ u₂ u₃ u₄ v

section Metrics

/-- A parameterized closeness relation on datasets or intermediate values of type `α`, indexed by a
preordered distance type `Δ`. Unlike a metric space, `Δ` need not be real-valued and `Close` need
not be symmetric or satisfy the triangle inequality [GaboardiHayVadhan2024, §2.1]. -/
structure DataMetric (α : Type u₁) (Δ : Type u₂) [Preorder Δ] where
  /-- `Close d x y` states that `x` and `y` are within input distance bound `d`. -/
  Close : Δ → α → α → Prop
  /-- Larger distance bounds admit at least as many pairs. -/
  mono : ∀ ⦃d₁ d₂ : Δ⦄, d₁ ≤ d₂ → ∀ ⦃x y : α⦄, Close d₁ x y → Close d₂ x y

/-- Embed any binary adjacency relation `Adj` as a `Unit`-indexed `DataMetric`. -/
@[expose] def adjMetric {α : Type u₁} (Adj : α → α → Prop) : DataMetric α Unit where
  Close _ x y := Adj x y
  mono _ _ _ _ _ h := h

/-- Row-replacement Hamming distance metric (`ChangeOneDistance`) on fixed-size tables `ι → X`. -/
@[expose] def hammingMetric (ι : Type u₁) (X : Type u₂) [Fintype ι] [DecidableEq X] :
    DataMetric (ι → X) ℕ where
  Close d x y := hammingDist x y ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Add/remove `ℓ₁` histogram distance metric (`SymmetricDistance`) on `Histogram X`. -/
@[expose] def symmetricDistanceMetric (X : Type u₁) [Fintype X] :
    DataMetric (Histogram X) ℕ where
  Close d h₁ h₂ := histogramL1Dist h₁ h₂ ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Absolute distance metric `|x - y| ≤ d` on `ℝ`. -/
@[expose] def absDistMetric : DataMetric ℝ ℝ where
  Close d x y := |x - y| ≤ d
  mono _ _ hle _ _ h := h.trans hle

end Metrics

section PrivacyMeasures

/-- A privacy measure on output distributions `PMF R` parameterized by a preordered budget type `Γ`.
Every privacy measure is monotone in its budget and invariant under arbitrary randomized
post-processing (`PMF.bind`). -/
structure PrivacyMeasure (Γ : Type u) [Preorder Γ] where
  /-- `Close g p q` states that output distributions `p` and `q` are `g`-close. -/
  Close : ∀ {R : Type v}, Γ → PMF R → PMF R → Prop
  /-- Increasing the privacy budget preserves closeness. -/
  mono : ∀ {R : Type v} ⦃g₁ g₂ : Γ⦄, g₁ ≤ g₂ → ∀ ⦃p q : PMF R⦄, Close g₁ p q → Close g₂ p q
  /-- Randomized post-processing preserves closeness for every Markov kernel `K`. -/
  postProcess : ∀ {R R' : Type v} ⦃g : Γ⦄ ⦃p q : PMF R⦄ (K : R → PMF R'),
    Close g p q → Close g (p.bind K) (q.bind K)

/-- Deterministic post-processing preserves closeness under any `PrivacyMeasure`. -/
theorem PrivacyMeasure.map {Γ : Type u} [Preorder Γ] (Q : PrivacyMeasure.{u, v} Γ)
    {R R' : Type v} {g : Γ} {p q : PMF R} (f : R → R') (h : Q.Close g p q) :
    Q.Close g (p.map f) (q.map f) :=
  Q.postProcess (PMF.pure ∘ f) h

/-- A privacy measure equipped with a zero-leakage budget `zero` and an adaptive sequential
composition law `comp`. -/
structure ComposablePrivacyMeasure (Γ : Type u) [Preorder Γ]
    extends PrivacyMeasure.{u, v} Γ where
  /-- Privacy budget of a data-independent (constant) distribution. -/
  zero : Γ
  /-- Every distribution is `zero`-close to itself. -/
  close_self : ∀ {R : Type v} (p : PMF R), Close zero p p
  /-- Combines budgets across two adaptively composed releases. -/
  comp : Γ → Γ → Γ
  /-- Support-conditioned adaptive sequential composition (`bind_pair`): releasing `(r₁, r₂)` with
  `r₁ ~ p₁` and `r₂ ~ K₁ r₁` (compared to `q₁` and `K₂ r₁`) incurs budget `comp g₁ g₂` whenever
  `K₁ r₁` and `K₂ r₁` are `g₂`-close for every `r₁ ∈ p₁.support`. -/
  bind_pair : ∀ {R₁ R₂ : Type v} ⦃g₁ g₂ : Γ⦄ ⦃p₁ q₁ : PMF R₁⦄ ⦃K₁ K₂ : R₁ → PMF R₂⦄,
    Close g₁ p₁ q₁ → (∀ r₁ ∈ p₁.support, Close g₂ (K₁ r₁) (K₂ r₁)) →
    Close (comp g₁ g₂)
      (p₁.bind fun r₁ => (K₁ r₁).bind fun r₂ => PMF.pure (r₁, r₂))
      (q₁.bind fun r₁ => (K₂ r₁).bind fun r₂ => PMF.pure (r₁, r₂))

/-- Non-adaptive two-mechanism product composition for any `ComposablePrivacyMeasure`. -/
theorem ComposablePrivacyMeasure.prod {Γ : Type u} [Preorder Γ]
    (Q : ComposablePrivacyMeasure.{u, v} Γ) {R₁ R₂ : Type v} {g₁ g₂ : Γ}
    {p₁ q₁ : PMF R₁} {p₂ q₂ : PMF R₂} (h₁ : Q.Close g₁ p₁ q₁) (h₂ : Q.Close g₂ p₂ q₂) :
    Q.Close (Q.comp g₁ g₂)
      (p₁.bind fun r₁ => p₂.bind fun r₂ => PMF.pure (r₁, r₂))
      (q₁.bind fun r₁ => q₂.bind fun r₂ => PMF.pure (r₁, r₂)) :=
  Q.bind_pair h₁ fun _ _ => h₂

/-- Approximate `(ε, δ)`-differential privacy (`ApproxMaxDivergence`) as a
`ComposablePrivacyMeasure` ordered coordinatewise on `ℝ × ℝ≥0∞`. -/
@[expose] def approxDPMeasure : ComposablePrivacyMeasure.{0, v} (ℝ × ℝ≥0∞) where
  Close g p q :=
    ∀ S : Set _, p.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp g.1) * q.toOuterMeasure S + g.2
  mono hle _ _ h S := (h S).trans (add_le_add (by gcongr; exact hle.1) hle.2)
  postProcess {R R' g p q} K h :=
    (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top
      (p.bind K) (q.bind K) g.2).mpr
      ((Probability.PMF.hockeyStick_bind_le _ p q K).trans
        ((Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le
          ENNReal.ofReal_ne_top p q g.2).mp h))
  zero := (0, 0)
  close_self p S := by simp
  comp g₁ g₂ := (g₁.1 + g₂.1, g₁.2 + g₂.2)
  bind_pair {R₁ R₂ g₁ g₂ p₁ q₁ K₁ K₂} h₁ h₂ := by
    have h1 := (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le
      ENNReal.ofReal_ne_top p₁ q₁ g₁.2).mp h₁
    have h2 : ∀ r₁ ∈ p₁.support,
        Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp g₂.1)) (K₁ r₁) (K₂ r₁) ≤ g₂.2 :=
      fun r₁ hr₁ => (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le
        ENNReal.ofReal_ne_top (K₁ r₁) (K₂ r₁) g₂.2).mp (h₂ r₁ hr₁)
    refine (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le
      ENNReal.ofReal_ne_top _ _ (g₁.2 + g₂.2)).mpr ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (Probability.PMF.hockeyStick_bind_pair_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      p₁ q₁ h2).trans (add_le_add h1 le_rfl)

/-- Pure `ε`-differential privacy (`MaxDivergence`) as a `ComposablePrivacyMeasure`. -/
@[expose] def pureDPMeasure : ComposablePrivacyMeasure.{0, v} ℝ where
  Close ε p q := ∀ S : Set _, p.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp ε) * q.toOuterMeasure S
  mono hle _ _ h S := (h S).trans (by gcongr)
  postProcess {R R' ε p q} K h S := by
    have h' : approxDPMeasure.Close (ε, 0) p q := fun T => by simpa only [add_zero] using h T
    simpa only [add_zero] using approxDPMeasure.postProcess K h' S
  zero := 0
  close_self p S := by simp
  comp := (· + ·)
  bind_pair {R₁ R₂ ε₁ ε₂ p₁ q₁ K₁ K₂} h₁ h₂ S := by
    have h1 : approxDPMeasure.Close (ε₁, 0) p₁ q₁ := fun T => by simpa only [add_zero] using h₁ T
    have h2 : ∀ r₁ ∈ p₁.support, approxDPMeasure.Close (ε₂, 0) (K₁ r₁) (K₂ r₁) :=
      fun r₁ hr₁ T => by simpa only [add_zero] using h₂ r₁ hr₁ T
    simpa only [approxDPMeasure, add_zero] using approxDPMeasure.bind_pair h1 h2 S

/-- Order-`α` Rényi differential privacy (`1 < α`) as a `ComposablePrivacyMeasure`. -/
@[expose] def renyiDPMeasure (α : ℝ) (hα : 1 < α) : ComposablePrivacyMeasure.{0, v} ℝ where
  Close ε p q := 0 ≤ ε ∧ Probability.PMF.renyiDiv α p q ≤ ENNReal.ofReal ε
  mono hle _ _ h := ⟨h.1.trans hle, h.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  postProcess K h := ⟨h.1, (Probability.PMF.renyiDiv_bind_le hα _ _ K).trans h.2⟩
  zero := 0
  close_self p := ⟨le_rfl, by simp⟩
  comp := (· + ·)
  bind_pair {R₁ _ ε₁ ε₂ p₁ _ _ _} h₁ h₂ := by
    obtain ⟨r₀, hr₀⟩ := p₁.support_nonempty
    have hε₂ : (0 : ℝ) ≤ ε₂ := (h₂ r₀ hr₀).1
    refine ⟨add_nonneg h₁.1 hε₂, ?_⟩
    rw [ENNReal.ofReal_add h₁.1 hε₂]
    exact (Probability.PMF.renyiDiv_bind_pair_le hα _ _ fun r₁ hr₁ => (h₂ r₁ hr₁).2).trans
      (add_le_add h₁.2 le_rfl)

/-- Zero-concentrated differential privacy (`ρ`-zCDP) as a `ComposablePrivacyMeasure`. -/
@[expose] def zcdpMeasure : ComposablePrivacyMeasure.{0, v} ℝ where
  Close ρ p q :=
    0 ≤ ρ ∧ ∀ ⦃α : ℝ⦄, 1 < α → Probability.PMF.renyiDiv α p q ≤ ENNReal.ofReal (ρ * α)
  mono hle _ _ h := ⟨h.1.trans hle, fun _ hα =>
    (h.2 hα).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hle (zero_lt_one.trans hα).le))⟩
  postProcess K h := ⟨h.1, fun _ hα => (Probability.PMF.renyiDiv_bind_le hα _ _ K).trans (h.2 hα)⟩
  zero := 0
  close_self p := ⟨le_rfl, fun _ _ => by simp⟩
  comp := (· + ·)
  bind_pair {R₁ _ ρ₁ ρ₂ p₁ _ _ _} h₁ h₂ := by
    obtain ⟨r₀, hr₀⟩ := p₁.support_nonempty
    have hρ₂ : (0 : ℝ) ≤ ρ₂ := (h₂ r₀ hr₀).1
    refine ⟨add_nonneg h₁.1 hρ₂, fun α hα => ?_⟩
    have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg h₁.1 hα0) (mul_nonneg hρ₂ hα0)]
    exact (Probability.PMF.renyiDiv_bind_pair_le hα _ _ fun r₁ hr₁ => (h₂ r₁ hr₁).2 hα).trans
      (add_le_add (h₁.2 hα) le_rfl)

end PrivacyMeasures

section MeasureMaps

/-- A sound conversion from privacy measure `Q₁` to privacy measure `Q₂`: every pair of
distributions `g`-close under `Q₁` is `toFun g`-close under `Q₂`. -/
structure PrivacyMeasureMap {Γ₁ : Type u₁} {Γ₂ : Type u₂}
    [Preorder Γ₁] [Preorder Γ₂]
    (Q₁ : PrivacyMeasure.{u₁, v} Γ₁) (Q₂ : PrivacyMeasure.{u₂, v} Γ₂) where
  /-- Maps a `Q₁`-budget to a `Q₂`-budget. -/
  toFun : Γ₁ → Γ₂
  /-- Soundness of the budget conversion for all output types `R`. -/
  map_close : ∀ {R : Type v} ⦃g : Γ₁⦄ ⦃p q : PMF R⦄, Q₁.Close g p q → Q₂.Close (toFun g) p q

/-- Identity privacy-measure conversion. -/
@[expose] def PrivacyMeasureMap.id {Γ : Type u} [Preorder Γ] (Q : PrivacyMeasure.{u, v} Γ) :
    PrivacyMeasureMap Q Q where
  toFun := _root_.id
  map_close h := h

/-- Composition of privacy-measure conversions. -/
@[expose] def PrivacyMeasureMap.comp {Γ₁ : Type u₁} {Γ₂ : Type u₂} {Γ₃ : Type u₃}
    [Preorder Γ₁] [Preorder Γ₂] [Preorder Γ₃]
    {Q₁ : PrivacyMeasure.{u₁, v} Γ₁} {Q₂ : PrivacyMeasure.{u₂, v} Γ₂}
    {Q₃ : PrivacyMeasure.{u₃, v} Γ₃}
    (ψ : PrivacyMeasureMap Q₂ Q₃) (φ : PrivacyMeasureMap Q₁ Q₂) :
    PrivacyMeasureMap Q₁ Q₃ where
  toFun := ψ.toFun ∘ φ.toFun
  map_close h := ψ.map_close (φ.map_close h)

/-- Embedding pure `ε`-DP into approximate `(ε, 0)`-DP. -/
@[expose] def pureToApproxDP :
    PrivacyMeasureMap pureDPMeasure.toPrivacyMeasure approxDPMeasure.toPrivacyMeasure where
  toFun ε := (ε, 0)
  map_close h S := by simpa only [add_zero] using h S

/-- Conversion from `(α, ε)`-RDP to approximate `(ε + log (1 / δ) / (α - 1), ofReal δ)`-DP
[Mironov2017, Proposition 3]. -/
@[expose] noncomputable def renyiToApproxDP (α : ℝ) (hα : 1 < α) {δ : ℝ} (hδ : 0 < δ) :
    PrivacyMeasureMap (renyiDPMeasure α hα).toPrivacyMeasure approxDPMeasure.toPrivacyMeasure where
  toFun ε := (ε + Real.log (1 / δ) / (α - 1), ENNReal.ofReal δ)
  map_close h :=
    (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top _ _ _).mpr
      (Probability.PMF.hockeyStick_le_of_renyiDiv_le hα h.1 hδ h.2)

/-- Specializing `ρ`-zCDP to `(α, ρ * α)`-RDP for a fixed order `1 < α`. -/
@[expose] def zcdpToRenyi (α : ℝ) (hα : 1 < α) :
    PrivacyMeasureMap zcdpMeasure.toPrivacyMeasure (renyiDPMeasure α hα).toPrivacyMeasure where
  toFun ρ := ρ * α
  map_close h := ⟨mul_nonneg h.1 (zero_lt_one.trans hα).le, h.2 hα⟩

/-- Conversion from `ρ`-zCDP to approximate `(ρ + 2 * √(ρ * log (1 / δ)), ofReal δ)`-DP
[BunSteinke2016, Proposition 1.3 and Lemma 3.5]. -/
@[expose] noncomputable def zcdpToApproxDP {δ : ℝ} (hδ : 0 < δ) :
    PrivacyMeasureMap zcdpMeasure.toPrivacyMeasure approxDPMeasure.toPrivacyMeasure where
  toFun ρ := (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ)), ENNReal.ofReal δ)
  map_close {R ρ p q} h := by
    have hz : ZeroConcentratedDP (fun b₁ b₂ : Bool => b₁ = false ∧ b₂ = true)
        (fun b => bif b then q else p) ρ := by
      refine ⟨h.1, ?_⟩
      rintro _ _ ⟨rfl, rfl⟩ α hα
      exact h.2 hα
    exact hz.differentiallyPrivate hδ ⟨rfl, rfl⟩

/-- Sharp conversion from `ρ`-zCDP to approximate `(ε, zcdpDelta ρ ε)`-DP
[CanonneKamathSteinke2020, Corollary 13, eq. (15)]. -/
@[expose] noncomputable def zcdpToApproxDPSharp (ε : ℝ) :
    PrivacyMeasureMap zcdpMeasure.toPrivacyMeasure approxDPMeasure.toPrivacyMeasure where
  toFun ρ := (ε, zcdpDelta ρ ε)
  map_close {R ρ p q} h :=
    (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top _ _ _).mpr
      (le_zcdpDelta_iff.mpr fun α hα => by
        simpa only [mul_comm ρ α] using Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp hα
          (mul_nonneg h.1 (zero_lt_one.trans hα).le) ε (h.2 hα))

end MeasureMaps

section CoreTypes

/-- A deterministic OpenDP transformation from `(inputDomain, inputMetric)` to
`(outputDomain, outputMetric)` certified by a `stabilityMap` [GaboardiHayVadhan2024, §2.1]. -/
structure Transformation {α : Type u₁} {β : Type u₂} {Δ₁ : Type u₃} {Δ₂ : Type u₄}
    [Preorder Δ₁] [Preorder Δ₂]
    (inputDomain : Set α) (outputDomain : Set β)
    (inputMetric : DataMetric α Δ₁) (outputMetric : DataMetric β Δ₂) where
  /-- The underlying deterministic data transformation. -/
  eval : α → β
  /-- Inputs in `inputDomain` map into `outputDomain`. -/
  mapsTo : Set.MapsTo eval inputDomain outputDomain
  /-- Maps an input distance bound to an output distance bound. -/
  stabilityMap : Δ₁ → Δ₂
  /-- Stability guarantee: `d`-close inputs in `inputDomain` map to `stabilityMap d`-close
  outputs. -/
  stability : ∀ ⦃d : Δ₁⦄ ⦃x y : α⦄, x ∈ inputDomain → y ∈ inputDomain →
    inputMetric.Close d x y → outputMetric.Close (stabilityMap d) (eval x) (eval y)

/-- A randomized OpenDP measurement from `(inputDomain, inputMetric)` to `outputMeasure`
certified by a `privacyMap` [GaboardiHayVadhan2024, §§2.1–2.2]. -/
structure Measurement {α : Type u₁} {β : Type v} {Δ : Type u₂} {Γ : Type u₃}
    [Preorder Δ] [Preorder Γ]
    (inputDomain : Set α) (inputMetric : DataMetric α Δ)
    (outputMeasure : PrivacyMeasure.{u₃, v} Γ) where
  /-- The underlying randomized mechanism mapping inputs to output distributions. -/
  eval : α → PMF β
  /-- Maps an input distance bound to an output privacy bound. -/
  privacyMap : Δ → Γ
  /-- Privacy guarantee: `d`-close inputs in `inputDomain` induce `privacyMap d`-close output
  distributions. -/
  privacy : ∀ ⦃d : Δ⦄ ⦃x y : α⦄, x ∈ inputDomain → y ∈ inputDomain →
    inputMetric.Close d x y → outputMeasure.Close (privacyMap d) (eval x) (eval y)

/-- Identity transformation on `(D, m)`. -/
@[expose] def Transformation.id {α : Type u₁} {Δ : Type u₂} [Preorder Δ]
    (D : Set α) (m : DataMetric α Δ) : Transformation D D m m where
  eval := _root_.id
  mapsTo _ hx := hx
  stabilityMap := _root_.id
  stability _ _ _ _ _ h := h

/-- **Transformation chaining** (Chaining Rule 2, [GaboardiHayVadhan2024, §2.1]): composing a
transformation `T₁` with `T₂` composes both their functions and their stability maps. -/
@[expose] def Transformation.comp {α β γ : Type*} {Δ₁ Δ₂ Δ₃ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] [Preorder Δ₃]
    {D₁ : Set α} {D₂ : Set β} {D₃ : Set γ}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂} {m₃ : DataMetric γ Δ₃}
    (T₂ : Transformation D₂ D₃ m₂ m₃) (T₁ : Transformation D₁ D₂ m₁ m₂) :
    Transformation D₁ D₃ m₁ m₃ where
  eval := T₂.eval ∘ T₁.eval
  mapsTo := T₂.mapsTo.comp T₁.mapsTo
  stabilityMap := T₂.stabilityMap ∘ T₁.stabilityMap
  stability _ _ _ hx hy h := T₂.stability (T₁.mapsTo hx) (T₁.mapsTo hy) (T₁.stability hx hy h)

/-- Restrict a transformation to a smaller input domain `D' ⊆ D`. -/
@[expose] def Transformation.restrictDomain {α β : Type*} {Δ₁ Δ₂ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] {D' D : Set α} {D₂ : Set β}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    (T : Transformation D D₂ m₁ m₂) (hsub : D' ⊆ D) : Transformation D' D₂ m₁ m₂ where
  eval := T.eval
  mapsTo _ hx := T.mapsTo (hsub hx)
  stabilityMap := T.stabilityMap
  stability _ _ _ hx hy h := T.stability (hsub hx) (hsub hy) h

/-- **Transformation–measurement chaining** (Chaining Rule 1, [GaboardiHayVadhan2024, §2.1]):
precomposing a measurement `M` with a transformation `T` yields a measurement with privacy map
`M.privacyMap ∘ T.stabilityMap`. -/
@[expose] def Measurement.compTransformation {α : Type u₁} {β : Type u₂} {γ : Type v}
    {Δ₁ Δ₂ Γ : Type*} [Preorder Δ₁] [Preorder Δ₂] [Preorder Γ]
    {D₁ : Set α} {D₂ : Set β} {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    {Q : PrivacyMeasure.{_, v} Γ}
    (M : Measurement (β := γ) D₂ m₂ Q) (T : Transformation D₁ D₂ m₁ m₂) :
    Measurement (β := γ) D₁ m₁ Q where
  eval := M.eval ∘ T.eval
  privacyMap := M.privacyMap ∘ T.stabilityMap
  privacy _ _ _ hx hy h := M.privacy (T.mapsTo hx) (T.mapsTo hy) (T.stability hx hy h)

/-- **Deterministic post-processing** for any `Measurement`: mapping the output through `f`
preserves the exact `privacyMap`. -/
@[expose] noncomputable def Measurement.postProcess {α : Type u₁} {β γ : Type v}
    {Δ Γ : Type*} [Preorder Δ] [Preorder Γ] {D : Set α} {m : DataMetric α Δ}
    {Q : PrivacyMeasure.{_, v} Γ} (M : Measurement (β := β) D m Q) (f : β → γ) :
    Measurement (β := γ) D m Q where
  eval x := (M.eval x).map f
  privacyMap := M.privacyMap
  privacy _ _ _ hx hy h := Q.map f (M.privacy hx hy h)

/-- **Randomized post-processing** for any `Measurement`: feeding the output into any Markov kernel
`K` preserves the exact `privacyMap`. -/
@[expose] noncomputable def Measurement.bind {α : Type u₁} {β γ : Type v}
    {Δ Γ : Type*} [Preorder Δ] [Preorder Γ] {D : Set α} {m : DataMetric α Δ}
    {Q : PrivacyMeasure.{_, v} Γ} (M : Measurement (β := β) D m Q) (K : β → PMF γ) :
    Measurement (β := γ) D m Q where
  eval x := (M.eval x).bind K
  privacyMap := M.privacyMap
  privacy _ _ _ hx hy h := Q.postProcess K (M.privacy hx hy h)

/-- Convert the output `PrivacyMeasure` of a measurement along a sound `PrivacyMeasureMap`. -/
@[expose] def Measurement.mapMeasure {α : Type u₁} {β : Type v}
    {Δ : Type u₂} {Γ₁ : Type u₃} {Γ₂ : Type u₄} [Preorder Δ] [Preorder Γ₁] [Preorder Γ₂]
    {D : Set α} {m : DataMetric α Δ}
    {Q₁ : PrivacyMeasure.{u₃, v} Γ₁} {Q₂ : PrivacyMeasure.{u₄, v} Γ₂}
    (φ : PrivacyMeasureMap Q₁ Q₂) (M : Measurement (β := β) D m Q₁) :
    Measurement (β := β) D m Q₂ where
  eval := M.eval
  privacyMap := φ.toFun ∘ M.privacyMap
  privacy _ _ _ hx hy h := φ.map_close (M.privacy hx hy h)

/-- Relax a measurement's `privacyMap` to any pointwise larger map `p'`. -/
@[expose] def Measurement.relax {α : Type u₁} {β : Type v} {Δ Γ : Type*}
    [Preorder Δ] [Preorder Γ] {D : Set α} {m : DataMetric α Δ}
    {Q : PrivacyMeasure.{_, v} Γ} (M : Measurement (β := β) D m Q)
    (p' : Δ → Γ) (hle : ∀ d, M.privacyMap d ≤ p' d) : Measurement (β := β) D m Q where
  eval := M.eval
  privacyMap := p'
  privacy _ _ _ hx hy h := Q.mono (hle _) (M.privacy hx hy h)

/-- Restrict a measurement to a smaller input domain `D' ⊆ D`. -/
@[expose] def Measurement.restrictDomain {α : Type u₁} {β : Type v} {Δ Γ : Type*}
    [Preorder Δ] [Preorder Γ] {D' D : Set α} {m : DataMetric α Δ}
    {Q : PrivacyMeasure.{_, v} Γ} (M : Measurement (β := β) D m Q) (hsub : D' ⊆ D) :
    Measurement (β := β) D' m Q where
  eval := M.eval
  privacyMap := M.privacyMap
  privacy _ _ _ hx hy h := M.privacy (hsub hx) (hsub hy) h

/-- Constant (data-independent) measurement with zero privacy loss. -/
@[expose] def Measurement.const {α : Type u₁} {β : Type v} {Δ Γ : Type*}
    [Preorder Δ] [Preorder Γ] (D : Set α) (m : DataMetric α Δ)
    (Q : ComposablePrivacyMeasure.{_, v} Γ) (p : PMF β) :
    Measurement (β := β) D m Q.toPrivacyMeasure where
  eval _ := p
  privacyMap _ := Q.zero
  privacy _ _ _ _ _ _ := Q.close_self p

end CoreTypes

section SequentialComposition

variable {α : Type u₁} {Δ : Type u₂} {Γ : Type u₃} [Preorder Δ] [Preorder Γ]
  {D : Set α} {m : DataMetric α Δ} {Q : ComposablePrivacyMeasure.{u₃, v} Γ}

/-- **Two-stage adaptive sequential composition** for any `ComposablePrivacyMeasure`: run `M₁`,
then run an adaptively chosen measurement `M₂ r₁` whose privacy map is bounded uniformly by
`privacyMap₂`, releasing `(r₁, r₂)`. -/
@[expose] noncomputable def Measurement.bindPair {β₁ β₂ : Type v}
    (M₁ : Measurement (β := β₁) D m Q.toPrivacyMeasure)
    (M₂ : β₁ → Measurement (β := β₂) D m Q.toPrivacyMeasure)
    (privacyMap₂ : Δ → Γ) (h₂ : ∀ r₁ d, (M₂ r₁).privacyMap d ≤ privacyMap₂ d) :
    Measurement (β := β₁ × β₂) D m Q.toPrivacyMeasure where
  eval x := (M₁.eval x).bind fun r₁ => ((M₂ r₁).eval x).bind fun r₂ => PMF.pure (r₁, r₂)
  privacyMap d := Q.comp (M₁.privacyMap d) (privacyMap₂ d)
  privacy _ _ _ hx hy h := Q.bind_pair (M₁.privacy hx hy h) fun r₁ _ =>
    Q.mono (h₂ r₁ _) ((M₂ r₁).privacy hx hy h)

/-- **Two-stage non-adaptive composition** for any `ComposablePrivacyMeasure`. -/
@[expose] noncomputable def Measurement.prod {β₁ β₂ : Type v}
    (M₁ : Measurement (β := β₁) D m Q.toPrivacyMeasure)
    (M₂ : Measurement (β := β₂) D m Q.toPrivacyMeasure) :
    Measurement (β := β₁ × β₂) D m Q.toPrivacyMeasure :=
  M₁.bindPair (fun _ => M₂) M₂.privacyMap fun _ _ => le_rfl

/-- Right-nested composition of a `Fin k`-indexed family of privacy budgets using `Q.comp`. -/
@[expose] def composeBudget {Γ : Type u} [Preorder Γ] (Q : ComposablePrivacyMeasure.{u, v} Γ) :
    {k : ℕ} → (Fin k → Γ) → Γ
  | 0, _ => Q.zero
  | _ + 1, g => Q.comp (g 0) (composeBudget Q fun i => g i.succ)

/-- For any additive `ComposablePrivacyMeasure` (`zero = 0`, `comp = +`), `composeBudget` equals
the finite sum `∑ i, g i`. -/
theorem composeBudget_eq_sum {Γ : Type u} [Preorder Γ] [AddCommMonoid Γ]
    (Q : ComposablePrivacyMeasure.{u, v} Γ) (hz : Q.zero = 0) (hc : Q.comp = (· + ·)) :
    ∀ {k : ℕ} (g : Fin k → Γ), composeBudget Q g = ∑ i : Fin k, g i
  | 0, _ => by simp [composeBudget, hz]
  | k + 1, g => by
    rw [composeBudget, hc, Fin.sum_univ_succ, composeBudget_eq_sum Q hz hc]

/-- `composeBudget` for `approxDPMeasure` sums `ε` and `δ` coordinatewise. -/
theorem composeBudget_approxDPMeasure {k : ℕ} (g : Fin k → ℝ × ℝ≥0∞) :
    composeBudget approxDPMeasure g = (∑ i : Fin k, (g i).1, ∑ i : Fin k, (g i).2) := by
  rw [composeBudget_eq_sum approxDPMeasure rfl rfl]
  exact Prod.ext (Prod.fst_sum) (Prod.snd_sum)

/-- **Heterogeneous `k`-fold batch composition theorem** for any `ComposablePrivacyMeasure`:
independent draws `piFin p` and `piFin q` with coordinatewise `Q.Close (g i) (p i) (q i)` satisfy
`Q.Close (composeBudget Q g)`. -/
theorem composeFin_close {k : ℕ} {β : Fin k → Type v}
    (p q : (i : Fin k) → PMF (β i)) (g : Fin k → Γ)
    (h : ∀ i, Q.Close (g i) (p i) (q i)) :
    Q.Close (composeBudget Q g) (Probability.PMF.piFin p) (Probability.PMF.piFin q) := by
  induction k with
  | zero => exact Q.close_self _
  | succ k ih =>
    have hstep := Q.prod (h 0) (ih (fun i => p i.succ) (fun i => q i.succ) (fun i => g i.succ)
      fun i => h i.succ)
    have hmap := Q.map (fun pr : β 0 × ((i : Fin k) → β i.succ) => Fin.cons pr.1 pr.2) hstep
    have heq (r : (i : Fin (k + 1)) → PMF (β i)) :
        ((r 0).bind fun a => (Probability.PMF.piFin fun i => r i.succ).bind fun rest =>
            PMF.pure (a, rest)).map (fun pr => Fin.cons pr.1 pr.2) =
          Probability.PMF.piFin r := by
      simp only [Probability.PMF.piFin, PMF.map_bind, PMF.pure_map]
      rfl
    rwa [heq p, heq q] at hmap

/-- **Heterogeneous `k`-fold batch composition** for any `ComposablePrivacyMeasure`: runs `k`
independent measurements `Ms i` with possibly distinct output types `β i` via `PMF.piFin`
[GaboardiHayVadhan2024, §2.2]. -/
@[expose] noncomputable def Measurement.composeFin {k : ℕ} {β : Fin k → Type v}
    (Ms : (i : Fin k) → Measurement (β := β i) D m Q.toPrivacyMeasure) :
    Measurement (β := (i : Fin k) → β i) D m Q.toPrivacyMeasure where
  eval x := Probability.PMF.piFin fun i => (Ms i).eval x
  privacyMap d := composeBudget Q fun i => (Ms i).privacyMap d
  privacy _ _ _ hx hy h := composeFin_close _ _ _ fun i => (Ms i).privacy hx hy h

/-- Left-nested accumulation of round budgets `g 0, …, g (k - 1)` for `k`-round adaptive
composition. -/
@[expose] def adaptiveBudget {Γ : Type u} [Preorder Γ]
    (Q : ComposablePrivacyMeasure.{u, v} Γ) (g : ℕ → Γ) : ℕ → Γ
  | 0 => Q.zero
  | k + 1 => Q.comp (adaptiveBudget Q g k) (g k)

/-- For any additive `ComposablePrivacyMeasure` (`zero = 0`, `comp = +`), `adaptiveBudget` equals
`∑ i ∈ Finset.range k, g i`. -/
theorem adaptiveBudget_eq_sum {Γ : Type u} [Preorder Γ] [AddCommMonoid Γ]
    (Q : ComposablePrivacyMeasure.{u, v} Γ) (hz : Q.zero = 0) (hc : Q.comp = (· + ·))
    (g : ℕ → Γ) : ∀ k : ℕ, adaptiveBudget Q g k = ∑ i ∈ Finset.range k, g i
  | 0 => by simp [adaptiveBudget, hz]
  | k + 1 => by
    rw [adaptiveBudget, hc, Finset.sum_range_succ, adaptiveBudget_eq_sum Q hz hc g k]

/-- `adaptiveBudget` for `approxDPMeasure` sums round budgets coordinatewise. -/
theorem adaptiveBudget_approxDPMeasure (g : ℕ → ℝ × ℝ≥0∞) (k : ℕ) :
    adaptiveBudget approxDPMeasure g k =
      (∑ i ∈ Finset.range k, (g i).1, ∑ i ∈ Finset.range k, (g i).2) := by
  rw [adaptiveBudget_eq_sum approxDPMeasure rfl rfl]
  exact Prod.ext (Prod.fst_sum) (Prod.snd_sum)

/-- **`k`-round adaptive sequential composition theorem** for any `ComposablePrivacyMeasure`:
if every round `i < k` is `bound i`-close at input distance `d` on `D`, the `k`-round transcript
`Privacy.adaptiveComposition` is `adaptiveBudget Q bound k`-close. -/
theorem adaptiveComposition_close {β : Type v}
    (M : List β → Measurement (β := β) D m Q.toPrivacyMeasure)
    (bound : ℕ → Γ) (k : ℕ) {d : Δ}
    (hbound : ∀ history : List β, history.length < k →
      (M history).privacyMap d ≤ bound history.length)
    {x y : α} (hx : x ∈ D) (hy : y ∈ D) (hxy : m.Close d x y) :
    Q.Close (adaptiveBudget Q bound k)
      (Privacy.adaptiveComposition (fun history => (M history).eval) k x)
      (Privacy.adaptiveComposition (fun history => (M history).eval) k y) := by
  induction k with
  | zero =>
    simpa only [adaptiveComposition_zero, adaptiveBudget] using Q.close_self (PMF.pure [])
  | succ k ih =>
    have ih' := ih fun h hl => hbound h (Nat.lt_succ_of_lt hl)
    have hpair := Q.bind_pair ih' fun hist hsupp => by
      have hlen := length_of_mem_support_adaptiveComposition (fun h => (M h).eval) k x hsupp
      exact Q.mono (hlen ▸ hbound hist (hlen ▸ k.lt_succ_self)) ((M hist).privacy hx hy hxy)
    have hmap := Q.map (fun p : List β × β => p.2 :: p.1) hpair
    rw [adaptiveComposition_succ_eq_map, adaptiveComposition_succ_eq_map]
    simpa only [monad_bind_eq_bind, monad_pure_eq_pure, adaptiveBudget] using hmap

/-- **`k`-round adaptive sequential composition** for any `ComposablePrivacyMeasure`: unifies
`DifferentiallyPrivate.adaptiveComposition`, `RenyiDifferentiallyPrivate.adaptiveComposition`, and
`ZeroConcentratedDP.adaptiveComposition` using `Privacy.adaptiveComposition`
[GaboardiHayVadhan2024, §2.2]. -/
@[expose] noncomputable def Measurement.adaptiveComposition {β : Type v}
    (M : List β → Measurement (β := β) D m Q.toPrivacyMeasure)
    (bound : ℕ → Δ → Γ) (k : ℕ)
    (hbound : ∀ history : List β, history.length < k → ∀ d,
      (M history).privacyMap d ≤ bound history.length d) :
    Measurement (β := List β) D m Q.toPrivacyMeasure where
  eval := Privacy.adaptiveComposition (fun history => (M history).eval) k
  privacyMap d := adaptiveBudget Q (fun i => bound i d) k
  privacy d _ _ hx hy hxy :=
    adaptiveComposition_close M (fun i => bound i d) k (fun hist hl => hbound hist hl d) hx hy hxy

end SequentialComposition

section Bridges

variable {α : Type u₁} {β : Type v} {Δ : Type u₂} [Preorder Δ]

/-- A pure-DP `Measurement` on `Set.univ` satisfies `DifferentiallyPrivate` with `δ = 0` at every
distance bound `d`. -/
theorem Measurement.differentiallyPrivate_of_pure {m : DataMetric α Δ}
    (M : Measurement (β := β) Set.univ m pureDPMeasure.toPrivacyMeasure) (d : Δ) :
    DifferentiallyPrivate (m.Close d) M.eval (M.privacyMap d) 0 := fun _ _ hxy S => by
  simpa only [add_zero] using M.privacy (Set.mem_univ _) (Set.mem_univ _) hxy S

/-- An approximate-DP `Measurement` on `Set.univ` satisfies `DifferentiallyPrivate` at every
distance bound `d`. -/
theorem Measurement.differentiallyPrivate {m : DataMetric α Δ}
    (M : Measurement (β := β) Set.univ m approxDPMeasure.toPrivacyMeasure) (d : Δ) :
    DifferentiallyPrivate (m.Close d) M.eval (M.privacyMap d).1 (M.privacyMap d).2 :=
  fun _ _ hxy => M.privacy (Set.mem_univ _) (Set.mem_univ _) hxy

/-- Lift any pure `(ε, 0)`-`DifferentiallyPrivate` mechanism into a `Measurement`. -/
@[expose] def Measurement.ofPureDP {Adj : α → α → Prop} {M : α → PMF β} {ε : ℝ}
    (h : DifferentiallyPrivate Adj M ε 0) :
    Measurement (β := β) Set.univ (adjMetric Adj) pureDPMeasure.toPrivacyMeasure where
  eval := M
  privacyMap _ := ε
  privacy _ _ _ _ _ hxy S := by simpa only [add_zero] using h hxy S

/-- Lift any `(ε, δ)`-`DifferentiallyPrivate` mechanism into a `Measurement`. -/
@[expose] def Measurement.ofDifferentiallyPrivate {Adj : α → α → Prop} {M : α → PMF β}
    {ε : ℝ} {δ : ℝ≥0∞} (h : DifferentiallyPrivate Adj M ε δ) :
    Measurement (β := β) Set.univ (adjMetric Adj) approxDPMeasure.toPrivacyMeasure where
  eval := M
  privacyMap _ := (ε, δ)
  privacy _ _ _ _ _ hxy := h hxy

/-- A Rényi-DP `Measurement` on `Set.univ` satisfies `RenyiDifferentiallyPrivate` at every distance
bound `d` with nonnegative budget `0 ≤ M.privacyMap d`. -/
theorem Measurement.renyiDifferentiallyPrivate {α₀ : ℝ} (hα : 1 < α₀) {m : DataMetric α Δ}
    (M : Measurement (β := β) Set.univ m (renyiDPMeasure α₀ hα).toPrivacyMeasure)
    (d : Δ) (hε : 0 ≤ M.privacyMap d) :
    RenyiDifferentiallyPrivate (m.Close d) M.eval α₀ (M.privacyMap d) :=
  ⟨hα, hε, fun _ _ hxy => (M.privacy (Set.mem_univ _) (Set.mem_univ _) hxy).2⟩

/-- Lift any `RenyiDifferentiallyPrivate` mechanism into a `Measurement`. -/
@[expose] def Measurement.ofRenyiDifferentiallyPrivate {Adj : α → α → Prop} {M : α → PMF β}
    {α₀ ε : ℝ} (h : RenyiDifferentiallyPrivate Adj M α₀ ε) :
    Measurement (β := β) Set.univ (adjMetric Adj) (renyiDPMeasure α₀ h.order).toPrivacyMeasure where
  eval := M
  privacyMap _ := ε
  privacy _ _ _ _ _ hxy := ⟨h.budget, h.bound hxy⟩

/-- A zCDP `Measurement` on `Set.univ` satisfies `ZeroConcentratedDP` at every distance bound `d`
with nonnegative budget `0 ≤ M.privacyMap d`. -/
theorem Measurement.zeroConcentratedDP {m : DataMetric α Δ}
    (M : Measurement (β := β) Set.univ m zcdpMeasure.toPrivacyMeasure)
    (d : Δ) (hρ : 0 ≤ M.privacyMap d) :
    ZeroConcentratedDP (m.Close d) M.eval (M.privacyMap d) :=
  ⟨hρ, fun _ _ hxy _ hα => (M.privacy (Set.mem_univ _) (Set.mem_univ _) hxy).2 hα⟩

/-- Lift any `ZeroConcentratedDP` mechanism into a `Measurement`. -/
@[expose] def Measurement.ofZeroConcentratedDP {Adj : α → α → Prop} {M : α → PMF β} {ρ : ℝ}
    (h : ZeroConcentratedDP Adj M ρ) :
    Measurement (β := β) Set.univ (adjMetric Adj) zcdpMeasure.toPrivacyMeasure where
  eval := M
  privacyMap _ := ρ
  privacy _ _ _ _ _ hxy := ⟨h.nonneg, fun _ hα => h.bound hxy hα⟩

/-- **Pure-DP to zCDP upgrade** [BunSteinke2016, Proposition 1.4 and Proposition 3.3]: any pure-DP
`Measurement` over a symmetric input metric upgrades to a `zcdpMeasure` measurement with privacy
map `d ↦ (M.privacyMap d) ^ 2 / 2`. -/
@[expose] noncomputable def Measurement.toZCDPOfPure {D : Set α} {m : DataMetric α Δ}
    (hsymm : ∀ ⦃d : Δ⦄ ⦃x y : α⦄, m.Close d x y → m.Close d y x)
    (M : Measurement (β := β) D m pureDPMeasure.toPrivacyMeasure) :
    Measurement (β := β) D m zcdpMeasure.toPrivacyMeasure where
  eval := M.eval
  privacyMap d := (M.privacyMap d) ^ 2 / 2
  privacy d x y hx hy hxy := by
    have hdp : DifferentiallyPrivate (fun b₁ b₂ : Bool => b₁ ≠ b₂)
        (fun b => bif b then M.eval y else M.eval x) (M.privacyMap d) 0 := by
      intro b₁ b₂ hne S
      cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · simpa only [Bool.cond_false, Bool.cond_true, add_zero] using M.privacy hx hy hxy S
      · simpa only [Bool.cond_false, Bool.cond_true, add_zero] using M.privacy hy hx (hsymm hxy) S
      · exact absurd rfl hne
    have hz := hdp.zeroConcentratedDP_of_pure fun _ _ hne => hne.symm
    exact ⟨hz.nonneg, fun _ hα => hz.bound Bool.false_ne_true hα⟩

end Bridges

section ParallelComposition

/-- Restrict a histogram `h : Histogram X` to elements satisfying a decidable predicate `p`. -/
@[expose] def filterHistogram {X : Type*} (p : X → Prop) [DecidablePred p]
    (h : Histogram X) : Histogram X :=
  fun a => if p a then h a else 0

/-- Push forward a histogram `h : Histogram X` along `f : X → Y` by summing multiplicities in each
fiber (`T_f` in [GaboardiHayVadhan2024, §2.1, eq. (1)]). -/
@[expose] def mapHistogram {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (h : Histogram X) : Histogram Y :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), h x

/-- Filtering a histogram by any predicate is `1`-stable in `histogramL1Dist`. -/
theorem histogramL1Dist_filterHistogram_le {X : Type*} [Fintype X]
    (p : X → Prop) [DecidablePred p] (h₁ h₂ : Histogram X) :
    histogramL1Dist (filterHistogram p h₁) (filterHistogram p h₂) ≤ histogramL1Dist h₁ h₂ :=
  Finset.sum_le_sum fun a _ => by
    simp only [filterHistogram]
    split_ifs <;> simp

/-- Mapping records in a histogram along any `f : X → Y` is `1`-stable in `histogramL1Dist`
[GaboardiHayVadhan2024, §2.1, eq. (1)]. -/
theorem histogramL1Dist_mapHistogram_le {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (h₁ h₂ : Histogram X) :
    histogramL1Dist (mapHistogram f h₁) (mapHistogram f h₂) ≤ histogramL1Dist h₁ h₂ := by
  calc histogramL1Dist (mapHistogram f h₁) (mapHistogram f h₂)
      = ∑ y : Y, Nat.dist (∑ x ∈ Finset.univ.filter (fun x => f x = y), h₁ x)
          (∑ x ∈ Finset.univ.filter (fun x => f x = y), h₂ x) := rfl
    _ ≤ ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), Nat.dist (h₁ x) (h₂ x) :=
        Finset.sum_le_sum fun y _ => Int.ofNat_le.mp <| by
          have hcast (a b : ℕ) : (Nat.dist a b : ℤ) = |(a : ℤ) - (b : ℤ)| := by
            rcases le_total a b with h | h
            · rw [Nat.dist_eq_sub_of_le h, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h)),
                neg_sub, Nat.cast_sub h]
            · rw [Nat.dist_eq_sub_of_le_right h,
                abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h)), Nat.cast_sub h]
          simpa only [hcast, Nat.cast_sum, ← Finset.sum_sub_distrib] using
            Finset.abs_sum_le_sum_abs (fun x => (h₁ x : ℤ) - (h₂ x : ℤ))
              (Finset.univ.filter fun x => f x = y)
    _ = ∑ x : X, Nat.dist (h₁ x) (h₂ x) :=
        Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x)) _

/-- Exact `ℓ₁` partition decomposition: partitioning a histogram by `key : X → κ` splits
`histogramL1Dist` additively across buckets. -/
theorem sum_histogramL1Dist_filterHistogram_eq {X κ : Type*} [Fintype X] [Fintype κ]
    [DecidableEq κ] (key : X → κ) (h₁ h₂ : Histogram X) :
    ∑ k : κ, histogramL1Dist (filterHistogram (fun a => key a = k) h₁)
        (filterHistogram (fun a => key a = k) h₂) =
      histogramL1Dist h₁ h₂ := by
  unfold histogramL1Dist filterHistogram
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (key a)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem piFintype_close_of_eq_except_one {κ R : Type v} {Γ : Type u}
    [Fintype κ] [Preorder Γ] {Q : PrivacyMeasure.{u, v} Γ} {g : Γ}
    {μ ν : κ → PMF R} (k₀ : κ) (heq : ∀ k ≠ k₀, μ k = ν k) (hk₀ : Q.Close g (μ k₀) (ν k₀)) :
    Q.Close g (Probability.PMF.piFintype μ) (Probability.PMF.piFintype ν) := by
  classical
  rw [Probability.PMF.piFintype_eq_bind_erase μ k₀, Probability.PMF.piFintype_eq_bind_erase ν k₀]
  have hrest : (fun i : {i : κ // i ≠ k₀} => μ i.val) = fun i : {i : κ // i ≠ k₀} => ν i.val :=
    funext fun i => heq i.val i.property
  rw [hrest]
  exact Q.postProcess _ hk₀

private theorem piFintype_close_of_eq_except_two {κ R : Type v} {Γ : Type u}
    [Fintype κ] [Preorder Γ] {Q : ComposablePrivacyMeasure.{u, v} Γ}
    {g₁ g₂ : Γ} {μ ν : κ → PMF R} {k₁ k₂ : κ} (hne : k₁ ≠ k₂)
    (heq : ∀ k, k ≠ k₁ → k ≠ k₂ → μ k = ν k)
    (hk₁ : Q.Close g₁ (μ k₁) (ν k₁)) (hk₂ : Q.Close g₂ (μ k₂) (ν k₂)) :
    Q.Close (Q.comp g₁ g₂) (Probability.PMF.piFintype μ) (Probability.PMF.piFintype ν) := by
  classical
  rw [Probability.PMF.piFintype_eq_bind_erase_pair μ hne,
    Probability.PMF.piFintype_eq_bind_erase_pair ν hne]
  have hrest : (fun i : {i : κ // i ≠ k₁ ∧ i ≠ k₂} => μ i.val) =
      fun i : {i : κ // i ≠ k₁ ∧ i ≠ k₂} => ν i.val :=
    funext fun i => heq i.val i.property.1 i.property.2
  rw [hrest]
  exact Q.postProcess _ (Q.prod hk₁ hk₂)

/-- **Disjoint-partition parallel composition theorem (add/remove adjacency):** for any
`PrivacyMeasure` `Q` and nonempty finite partition `key : X → κ`, running independent measurements
`M k` on the disjoint histogram slices `filterHistogram (fun a => key a = k) h` satisfies
`Q.Close g` whenever `∀ k, (M k).privacyMap 1 ≤ g`, independent of `|κ|`. -/
theorem parallelPartition_close {X : Type*} {κ R : Type v} {Γ : Type u}
    [Fintype X] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Preorder Γ]
    {Q : PrivacyMeasure.{u, v} Γ} (key : X → κ)
    (M : κ → Measurement (β := R) Set.univ (symmetricDistanceMetric X) Q)
    (g : Γ) (hg : ∀ k, (M k).privacyMap 1 ≤ g)
    {h₁ h₂ : Histogram X} (hadj : HistogramAdjacent h₁ h₂) :
    Q.Close g
      (Probability.PMF.piFintype fun k =>
        (M k).eval (filterHistogram (fun a => key a = k) h₁))
      (Probability.PMF.piFintype fun k =>
        (M k).eval (filterHistogram (fun a => key a = k) h₂)) := by
  have hsum : ∑ k : κ, histogramL1Dist (filterHistogram (fun a => key a = k) h₁)
      (filterHistogram (fun a => key a = k) h₂) ≤ 1 := by
    rwa [sum_histogramL1Dist_filterHistogram_eq]
  by_cases hall : ∀ k : κ,
      filterHistogram (fun a => key a = k) h₁ = filterHistogram (fun a => key a = k) h₂
  · obtain ⟨k₀⟩ := ‹Nonempty κ›
    refine piFintype_close_of_eq_except_one k₀ (fun k _ => by rw [hall k]) ?_
    have h0 : histogramL1Dist (filterHistogram (fun a => key a = k₀) h₁)
        (filterHistogram (fun a => key a = k₀) h₂) ≤ 1 := by
      rw [hall k₀, histogramL1Dist_self]; exact Nat.zero_le 1
    exact Q.mono (hg k₀) ((M k₀).privacy (Set.mem_univ _) (Set.mem_univ _) h0)
  · push Not at hall
    obtain ⟨k₀, hk₀_ne⟩ := hall
    have hk₀_pos : 1 ≤ histogramL1Dist (filterHistogram (fun a => key a = k₀) h₁)
        (filterHistogram (fun a => key a = k₀) h₂) :=
      Nat.one_le_iff_ne_zero.mpr (mt histogramL1Dist_eq_zero_iff.mp hk₀_ne)
    have hsplit : histogramL1Dist (filterHistogram (fun a => key a = k₀) h₁)
          (filterHistogram (fun a => key a = k₀) h₂) +
        ∑ k ∈ Finset.univ.erase k₀,
          histogramL1Dist (filterHistogram (fun a => key a = k) h₁)
            (filterHistogram (fun a => key a = k) h₂) ≤ 1 := by
      have heq := Finset.add_sum_erase Finset.univ
        (fun k => histogramL1Dist (filterHistogram (fun a => key a = k) h₁)
          (filterHistogram (fun a => key a = k) h₂)) (Finset.mem_univ k₀)
      omega
    have hother : ∀ k ≠ k₀,
        filterHistogram (fun a => key a = k) h₁ = filterHistogram (fun a => key a = k) h₂ :=
      fun k hk => histogramL1Dist_eq_zero_iff.mp (by
        have hle := Finset.single_le_sum
          (f := fun j => histogramL1Dist (filterHistogram (fun a => key a = j) h₁)
            (filterHistogram (fun a => key a = j) h₂))
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        omega)
    have hk₀_le : histogramL1Dist (filterHistogram (fun a => key a = k₀) h₁)
        (filterHistogram (fun a => key a = k₀) h₂) ≤ 1 := by omega
    refine piFintype_close_of_eq_except_one k₀ (fun k hk => by rw [hother k hk]) ?_
    exact Q.mono (hg k₀) ((M k₀).privacy (Set.mem_univ _) (Set.mem_univ _) hk₀_le)

/-- **Disjoint-partition parallel composition under add/remove adjacency** (`HistogramAdjacent`,
[GaboardiHayVadhan2024, §2.2]): packages `parallelPartition_close` as a `Measurement`. -/
@[expose] noncomputable def Measurement.parallelPartition {X : Type*} {κ R : Type v} {Γ : Type u}
    [Fintype X] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Preorder Γ]
    {Q : PrivacyMeasure.{u, v} Γ} (key : X → κ)
    (M : κ → Measurement (β := R) Set.univ (symmetricDistanceMetric X) Q)
    (g : Γ) (hg : ∀ k, (M k).privacyMap 1 ≤ g) :
    Measurement (β := κ → R) Set.univ (adjMetric (HistogramAdjacent (X := X))) Q where
  eval h := Probability.PMF.piFintype fun k => (M k).eval (filterHistogram (fun a => key a = k) h)
  privacyMap _ := g
  privacy _ _ _ _ _ hadj := parallelPartition_close key M g hg hadj

/-- **Disjoint-partition parallel composition theorem (row-replacement adjacency):** under
`HammingAdjacent`, changing one row either modifies a single bucket by `histogramL1Dist ≤ 2`
(when `key (x i) = key (y i)`, bounded by `hg₂`) or modifies two distinct buckets each by
`histogramL1Dist ≤ 1` (bounded by `hg₁` via `Q.comp`), yielding a bound `g` independent of `|κ|`
for every `ComposablePrivacyMeasure` `Q`. -/
theorem parallelPartition_rowCount_close {ι X : Type*} {κ R : Type v} {Γ : Type u}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Preorder Γ]
    {Q : ComposablePrivacyMeasure.{u, v} Γ} (key : X → κ)
    (M : κ → Measurement (β := R) Set.univ (symmetricDistanceMetric X) Q.toPrivacyMeasure)
    (g : Γ) (hg₂ : ∀ k, (M k).privacyMap 2 ≤ g)
    (hg₁ : ∀ k₁ k₂, k₁ ≠ k₂ → Q.comp ((M k₁).privacyMap 1) ((M k₂).privacyMap 1) ≤ g)
    {x y : ι → X} (hxy : HammingAdjacent x y) :
    Q.Close g
      (Probability.PMF.piFintype fun k =>
        (M k).eval (filterHistogram (fun a => key a = k) (rowCount x)))
      (Probability.PMF.piFintype fun k =>
        (M k).eval (filterHistogram (fun a => key a = k) (rowCount y))) := by
  by_cases heq : x = y
  · subst heq
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    refine piFintype_close_of_eq_except_one k₀ (fun _ _ => rfl) ?_
    have h0 : histogramL1Dist (filterHistogram (fun a => key a = k₀) (rowCount x))
        (filterHistogram (fun a => key a = k₀) (rowCount x)) ≤ 2 := by
      rw [histogramL1Dist_self]; exact Nat.zero_le 2
    exact Q.mono (hg₂ k₀) ((M k₀).privacy (Set.mem_univ _) (Set.mem_univ _) h0)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have hne_key : ∀ k, k ≠ key (x i) → k ≠ key (y i) →
        filterHistogram (fun a => key a = k) (rowCount x) =
          filterHistogram (fun a => key a = k) (rowCount y) := fun k hk1 hk2 => by
      funext a
      simp only [filterHistogram]
      split_ifs with hka
      · exact rowCount_eq_of_ne_of_hammingAdjacent hxy hi (fun h => hk1 (hka ▸ congrArg key h))
          (fun h => hk2 (hka ▸ congrArg key h))
      · rfl
    by_cases hsame : key (x i) = key (y i)
    · refine piFintype_close_of_eq_except_one (key (x i))
        (fun k hk => by rw [hne_key k hk (hsame ▸ hk)]) ?_
      have hdist : histogramL1Dist (filterHistogram (fun a => key a = key (x i)) (rowCount x))
          (filterHistogram (fun a => key a = key (x i)) (rowCount y)) ≤ 2 :=
        (histogramL1Dist_filterHistogram_le _ _ _).trans
          ((histogramL1Dist_rowCount_le_two_mul_hammingDist x y).trans (by
            have := hammingAdjacent_iff_hammingDist_le_one.mp hxy; omega))
      exact Q.mono (hg₂ (key (x i))) ((M (key (x i))).privacy (Set.mem_univ _) (Set.mem_univ _)
        hdist)
    · have hbuck : ∀ (k : κ) (c : X), key c = k → (c = x i ∧ key (y i) ≠ k ∨
          c = y i ∧ key (x i) ≠ k) →
          histogramL1Dist (filterHistogram (fun a => key a = k) (rowCount x))
            (filterHistogram (fun a => key a = k) (rowCount y)) ≤ 1 := fun k c hkc hcase => by
        unfold histogramL1Dist filterHistogram
        rw [Finset.sum_eq_single c]
        · simp only [hkc, ↓reduceIte]
          exact natDist_rowCount_le_one_of_hammingAdjacent hxy c
        · intro a _ hac
          split_ifs with hka
          · have ha1 : a ≠ x i := by
              rcases hcase with ⟨rfl, _⟩ | ⟨_, hne⟩
              · exact hac
              · intro h; exact hne (h ▸ hka)
            have ha2 : a ≠ y i := by
              rcases hcase with ⟨_, hne⟩ | ⟨rfl, _⟩
              · intro h; exact hne (h ▸ hka)
              · exact hac
            rw [rowCount_eq_of_ne_of_hammingAdjacent hxy hi ha1 ha2, Nat.dist_self]
          · simp
        · simp
      have hd1 := hbuck (key (x i)) (x i) rfl (Or.inl ⟨rfl, Ne.symm hsame⟩)
      have hd2 := hbuck (key (y i)) (y i) rfl (Or.inr ⟨rfl, hsame⟩)
      exact Q.mono (hg₁ (key (x i)) (key (y i)) hsame)
        (piFintype_close_of_eq_except_two hsame
          (fun k hk1 hk2 => by rw [hne_key k hk1 hk2])
          ((M (key (x i))).privacy (Set.mem_univ _) (Set.mem_univ _) hd1)
          ((M (key (y i))).privacy (Set.mem_univ _) (Set.mem_univ _) hd2))

/-- **Disjoint-partition parallel composition under row-replacement adjacency** (`HammingAdjacent`,
[GaboardiHayVadhan2024, §2.1 footnote 3]): packages `parallelPartition_rowCount_close` as a
`Measurement`. -/
@[expose] noncomputable def Measurement.parallelPartitionRowCount
    {ι X : Type*} {κ R : Type v} {Γ : Type u}
    [Fintype ι] [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] [Nonempty κ] [Preorder Γ]
    {Q : ComposablePrivacyMeasure.{u, v} Γ} (key : X → κ)
    (M : κ → Measurement (β := R) Set.univ (symmetricDistanceMetric X) Q.toPrivacyMeasure)
    (g : Γ) (hg₂ : ∀ k, (M k).privacyMap 2 ≤ g)
    (hg₁ : ∀ k₁ k₂, k₁ ≠ k₂ → Q.comp ((M k₁).privacyMap 1) ((M k₂).privacyMap 1) ≤ g) :
    Measurement (β := κ → R) Set.univ (adjMetric (HammingAdjacent (ι := ι) (X := X)))
      Q.toPrivacyMeasure where
  eval x := Probability.PMF.piFintype fun k =>
    (M k).eval (filterHistogram (fun a => key a = k) (rowCount x))
  privacyMap _ := g
  privacy _ _ _ _ _ hxy := parallelPartition_rowCount_close key M g hg₂ hg₁ hxy

end ParallelComposition

section Primitives

/-- Metric-cast transformation mapping a table `x : ι → X` to its histogram `rowCount x`, with
`stabilityMap d := 2 * d` from `hammingMetric` (`ChangeOneDistance`) to `symmetricDistanceMetric`
(`SymmetricDistance`). -/
@[expose] def rowCountTransformation (ι X : Type*) [Fintype ι] [Fintype X] [DecidableEq X] :
    Transformation Set.univ Set.univ (hammingMetric ι X) (symmetricDistanceMetric X) where
  eval := rowCount
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := 2 * d
  stability _ x y _ _ hxy :=
    (histogramL1Dist_rowCount_le_two_mul_hammingDist x y).trans (Nat.mul_le_mul_left 2 hxy)

/-- Domain-narrowing clamp transformation `x i ↦ max a (min b (x i))` mapping `Set.univ` into the
bounded-range domain `{x | ∀ i, a ≤ x i ∧ x i ≤ b}`, `1`-stable under `hammingMetric`. -/
@[expose] def clampTransformation (ι : Type*) {α : Type*} [Fintype ι] [LinearOrder α]
    (a b : α) (hab : a ≤ b) :
    Transformation Set.univ {x : ι → α | ∀ i, a ≤ x i ∧ x i ≤ b}
      (hammingMetric ι α) (hammingMetric ι α) where
  eval x i := max a (min b (x i))
  mapsTo x _ i := ⟨le_max_left a _, max_le hab (min_le_left b (x i))⟩
  stabilityMap d := d
  stability _ _ _ _ _ hxy :=
    (hammingDist_comp_le_hammingDist (fun _ r => max a (min b r))).trans hxy

/-- Bounded empirical mean transformation on the clamped domain `{x | ∀ i, a ≤ x i ∧ x i ≤ b}`
(`a ≤ b`): maps `hammingMetric ι ℝ` distance `d` to `absDistMetric` with stability
`d * (b - a) / |ι|`, composing directly with `clampTransformation`. -/
@[expose] noncomputable def boundedMeanTransformation (ι : Type*) [Fintype ι] [Nonempty ι]
    (a b : ℝ) (hab : a ≤ b) :
    Transformation {x : ι → ℝ | ∀ i, a ≤ x i ∧ x i ≤ b} Set.univ
      (hammingMetric ι ℝ) absDistMetric where
  eval x := (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := (d : ℝ) * (b - a) / Fintype.card ι
  stability d x y hx hy hxy := by
    classical
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hsub : ∑ i, (x i - y i) = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (x i - y i) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, sub_self]).symm
    have hsum_abs : |∑ i, (x i - y i)| ≤ (d : ℝ) * (b - a) := by
      rw [hsub]
      calc |∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (x i - y i)|
          ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), |x i - y i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => x i ≠ y i), (b - a) :=
              Finset.sum_le_sum fun i _ => abs_sub_le_iff.mpr
                ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
        _ = (hammingDist x y : ℝ) * (b - a) := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ ≤ (d : ℝ) * (b - a) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxy) hba
    change |((Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) - ((Fintype.card ι : ℝ)⁻¹ * ∑ j, y j)| ≤ _
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hcard_pos,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_abs hcard_pos.le

/-- Record-mapping transformation `mapHistogram f` on histograms, `1`-stable under
`symmetricDistanceMetric` [GaboardiHayVadhan2024, §2.1, eq. (1)]. -/
@[expose] def mapHistogramTransformation {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) :
    Transformation Set.univ Set.univ (symmetricDistanceMetric X) (symmetricDistanceMetric Y) where
  eval := mapHistogram f
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d
  stability _ h₁ h₂ _ _ h := (histogramL1Dist_mapHistogram_le f h₁ h₂).trans h

end Primitives

end Cslib.Privacy
