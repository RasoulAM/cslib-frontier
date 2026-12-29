/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Combinators
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.PMF.Mix
import CslibFrontier.Probability.HockeyStickMixture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric-cast bridges, fallible and coupling combinators, and clamped tabular measurements

This module extends the OpenDP-style combinator calculus of
`CslibFrontier.Privacy.DifferentialPrivacy.Combinators` along four orthogonal axes, without
duplicating the core `DataMetric`, `PrivacyMeasure`, `Transformation`, or `Measurement` primitives
already provided there:

1. **Metric-cast bridges:**
   * `DataMetric.comap` (pullback of any `DataMetric` along a map), `changeOneHistogramMetric`
     (multiset substitution/change-one distance
     `max (∑ a, (h₁ a - h₂ a)) (∑ a, (h₂ a - h₁ a))`), `tableSymmetricMetric` (table-level
     symmetric distance `histogramL1Dist (rowCount x) (rowCount y)`), `intAbsDistMetric`
     (`(x - y).natAbs ≤ d`), and finite-vector `l1DistMetric` / `l2DistMetric` on `κ → ℝ`.
   * Stability-tracked metric casts: `changeOneToSymmetricTransformation` (factor `2`),
     `symmetricToChangeOneTransformation` (exact halving `d / 2` on fixed-weight histograms
     `{h | histogramWeight h = n}`), `symmetricToChangeOneUnboundedTransformation` (factor `1` on
     unbounded histograms), `rowCountChangeOneTransformation`
     (`hammingMetric → changeOneHistogramMetric`, factor `1`), `l1ToL2Transformation`
     (factor `1`), `l2ToL1Transformation` (Cauchy–Schwarz factor `√|κ|`), and
     `Measurement.ofPermInvariantTableSymmetric` (exact `d / 2` privacy transfer for
     permutation-invariant table measurements via `exists_perm_hammingDist_eq_countExcess`).
2. **Fallible (`Except E β`) transformations and error-handling soundness:**
   * `exceptMetric E m` equates equal `.error` values and compares `.ok` values under `m`,
     forbidding `.ok`/`.error` pairs and distinct error tags within any distance bound.
   * `FallibleTransformation` with `.id`, `.ofTransformation`, monadic short-circuiting `.comp`,
     and data-independent `.guard`, plus fail-closed chaining `Measurement.liftExcept` and
     `Measurement.compFallible` over any `ComposablePrivacyMeasure` (`pureDPMeasure`,
     `approxDPMeasure`, `renyiDPMeasure`, `zcdpMeasure`).
   * Privacy-failure impossibility theorems
     (`not_differentiallyPrivate_failClosed_of_dataDependentError`,
     `not_zeroConcentratedDP_failClosed_of_dataDependentError`): whenever `f x = .error e` and
     `f y ≠ .error e` on an adjacent pair `(x, y)` (covering both `.ok` and distinct `.error e'`),
     `failClosed f M` fails `(ε, δ)`-DP for every `ε : ℝ` and `δ < 1`, and fails `ρ`-zCDP for
     every `ρ : ℝ`.
3. **Randomized coupling-stable transformations (`RandTransformation`):**
   * `couplingMetric D m` on `PMF β` (existence of an exact coupling `IsCoupling γ p q` supported
     on `D × D` pairs within `m.Close d`) and `RandTransformation` with `.ofTransformation` and
     monadic `.comp`.
   * Measure-polymorphic coupling chaining (`ComposablePrivacyMeasure.bind_of_coupling`,
     `Measurement.compRandTransformation`), preserving pure DP, approximate `(ε, δ)`-DP,
     order-`α` RDP, and `ρ`-zCDP in one unified proof via `ComposablePrivacyMeasure.bind_pair` and
     `Probability.PMF.map_snd_bind_pair`.
   * Approximate `(G, η)`-coupling transfer (`approxDP_bind_of_approxCoupling`), adding the
     bad-pair probability `η` outside `G` to `δ` via `Probability.PMF.hockeyStick_bind_mixture_le`.
   * Unbiased stochastic rounding `stochasticRound : ℝ → PMF ℤ` (`stochasticRound_expect`,
     `abs_sub_lt_one_of_mem_support_stochasticRound`) packaged as `stochasticRoundTransformation`
     from `absDistMetric` to `intAbsDistMetric` with monotone-coupling stability `⌈d⌉₊`.
4. **Clamped tabular aggregations and end-to-end DP/zCDP measurements:**
   * Row-clamped real and integer sums (`clampedRealSumTransformation` with sensitivity
     `d * (b - a)`, `clampedIntSumTransformation` with sensitivity `d * (b - a).toNat`, composing
     with polymorphic `clampTransformation` from `Combinators.lean`), bounded empirical variance
     (`boundedVarianceTransformation` with sensitivity `d * (b - a)² / |ι|`), and add/remove
     histogram sums (`histogramRealSumTransformation` and `histogramIntSumTransformation` with
     sensitivity `d * max |a| |b|`).
   * Base noise measurements (`discreteLaplaceMeasurement` for `pureDPMeasure`,
     `discreteGaussianMeasurement` and `discreteGaussianVecMeasurement` for `zcdpMeasure`) and
     end-to-end composed clamped sum, mean, and scaled variance measurements
     (`clampedIntSumLaplaceMeasurement`, `clampedRealMeanGaussianMeasurement`,
     `boundedVarianceGaussianMeasurement`) with explicit finite-sample accuracy tail bounds.

**Scope and model disclosures:** This is a library-original Lean formulation over exact `PMF` laws
and exact `ℤ`/`ℝ` arithmetic. It does not model IEEE-754 floating-point rounding, finite-bit
sampler algorithms, or continuous `Measure`-valued mechanisms. The fail-closed error model captures
explicit `Except E β` error returns (`Option β` corresponds to `E = PUnit`), not side-channel
timing or memory exceptions.

## Main definitions

* `Cslib.Privacy.DataMetric.comap`, `Cslib.Privacy.changeOneHistogramMetric`,
  `Cslib.Privacy.tableSymmetricMetric`, `Cslib.Privacy.intAbsDistMetric`,
  `Cslib.Privacy.l1DistMetric`, `Cslib.Privacy.l2DistMetric`: dataset and numeric metrics
  extending `Combinators.lean`.
* `Cslib.Privacy.changeOneToSymmetricTransformation`,
  `Cslib.Privacy.symmetricToChangeOneTransformation`,
  `Cslib.Privacy.symmetricToChangeOneUnboundedTransformation`,
  `Cslib.Privacy.rowCountChangeOneTransformation`, `Cslib.Privacy.l1ToL2Transformation`,
  `Cslib.Privacy.l2ToL1Transformation`: stability-tracked metric-cast transformations.
* `Cslib.Privacy.exceptMetric`, `Cslib.Privacy.FallibleTransformation`,
  `Cslib.Privacy.failClosed`: fallible transformations and fail-closed measurement execution.
* `Cslib.Privacy.couplingMetric`, `Cslib.Privacy.RandTransformation`,
  `Cslib.Privacy.stochasticRound`, `Cslib.Privacy.stochasticRoundTransformation`: coupling-stable
  randomized transformations and unbiased stochastic rounding.
* `Cslib.Privacy.clampedRealSumTransformation`, `Cslib.Privacy.clampedIntSumTransformation`,
  `Cslib.Privacy.boundedVarianceTransformation`,
  `Cslib.Privacy.histogramRealSumTransformation`, `Cslib.Privacy.histogramIntSumTransformation`:
  clamped tabular sum and variance transformations.
* `Cslib.Privacy.discreteLaplaceMeasurement`, `Cslib.Privacy.discreteGaussianMeasurement`,
  `Cslib.Privacy.discreteGaussianVecMeasurement`,
  `Cslib.Privacy.clampedIntSumLaplaceMeasurement`,
  `Cslib.Privacy.clampedRealMeanGaussianMeasurement`,
  `Cslib.Privacy.boundedVarianceGaussianMeasurement`: end-to-end DP and zCDP measurements.

## Main results

* `Cslib.Privacy.Measurement.ofPermInvariantTableSymmetric`: exact `d / 2` symmetric-distance
  transfer for permutation-invariant table measurements.
* `Cslib.Privacy.Measurement.liftExcept`, `Cslib.Privacy.Measurement.compFallible`: fail-closed
  fallible chaining preserving any `ComposablePrivacyMeasure`.
* `Cslib.Privacy.not_differentiallyPrivate_failClosed_of_dataDependentError`,
  `Cslib.Privacy.not_zeroConcentratedDP_failClosed_of_dataDependentError`: unguarded data-dependent
  errors destroy `(ε, δ)`-DP (`δ < 1`) and `ρ`-zCDP.
* `Cslib.Privacy.ComposablePrivacyMeasure.bind_of_coupling`,
  `Cslib.Privacy.Measurement.compRandTransformation`: measure-polymorphic coupling chaining.
* `Cslib.Privacy.approxDP_bind_of_approxCoupling`: approximate `(G, η)`-coupling transfer for
  `approxDPMeasure`.
* `Cslib.Privacy.stochasticRound_expect`,
  `Cslib.Privacy.abs_sub_lt_one_of_mem_support_stochasticRound`,
  `Cslib.Privacy.stochasticRound_coupling`: unbiasedness, unit error bound, and `⌈d⌉₊`
  monotone coupling for `stochasticRound`.
* `Cslib.Privacy.clampedIntSumLaplaceMeasurement_accuracy`,
  `Cslib.Privacy.clampedRealMeanGaussianMeasurement_accuracy`,
  `Cslib.Privacy.boundedVarianceGaussianMeasurement_accuracy`: finite-sample accuracy tail bounds.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u u₁ u₂ u₃ u₄ v

section MetricCasts

/-- Pull back a `DataMetric` on `β` along any function `f : α → β`. -/
@[expose] def DataMetric.comap {α : Type u₁} {β : Type u₂} {Δ : Type u₃} [Preorder Δ]
    (m : DataMetric β Δ) (f : α → β) : DataMetric α Δ where
  Close d x y := m.Close d (f x) (f y)
  mono _ _ hle _ _ h := m.mono hle h

/-- Multiset change-one (substitution) distance on `Histogram X`:
`max (∑ a, (h₁ a - h₂ a)) (∑ a, (h₂ a - h₁ a)) ≤ d`. For equal-weight histograms, both sums agree
and equal `histogramL1Dist h₁ h₂ / 2`. -/
@[expose] def changeOneHistogramMetric (X : Type u₁) [Fintype X] :
    DataMetric (Histogram X) ℕ where
  Close d h₁ h₂ := max (∑ a, (h₁ a - h₂ a)) (∑ a, (h₂ a - h₁ a)) ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Symmetric distance (`histogramL1Dist (rowCount x) (rowCount y) ≤ d`) pulled back to fixed-size
tables `ι → X`. -/
@[expose] def tableSymmetricMetric (ι : Type u₁) (X : Type u₂)
    [Fintype ι] [Fintype X] [DecidableEq X] : DataMetric (ι → X) ℕ :=
  (symmetricDistanceMetric X).comap rowCount

/-- Exact integer absolute distance metric `(x - y).natAbs ≤ d` on `ℤ`. -/
@[expose] def intAbsDistMetric : DataMetric ℤ ℕ where
  Close d x y := (x - y).natAbs ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Finite-dimensional `ℓ₁` metric `∑ k, |u k - v k| ≤ d` on `κ → ℝ`. -/
@[expose] noncomputable def l1DistMetric (κ : Type u₁) [Fintype κ] : DataMetric (κ → ℝ) ℝ where
  Close d u v := ∑ k, |u k - v k| ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Finite-dimensional `ℓ₂` metric `√(∑ k, (u k - v k) ^ 2) ≤ d` on `κ → ℝ`. -/
@[expose] noncomputable def l2DistMetric (κ : Type u₁) [Fintype κ] : DataMetric (κ → ℝ) ℝ where
  Close d u v := Real.sqrt (∑ k, (u k - v k) ^ 2) ≤ d
  mono _ _ hle _ _ h := h.trans hle

/-- Metric cast from `changeOneHistogramMetric` to `symmetricDistanceMetric` with stability map
`d ↦ 2 * d`. -/
@[expose] def changeOneToSymmetricTransformation (X : Type u₁) [Fintype X] :
    Transformation Set.univ Set.univ (changeOneHistogramMetric X) (symmetricDistanceMetric X) where
  eval := _root_.id
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := 2 * d
  stability d h₁ h₂ _ _ h := by
    have h1 : ∑ a, (h₁ a - h₂ a) ≤ d := (le_max_left _ _).trans h
    have h2 : ∑ a, (h₂ a - h₁ a) ≤ d := (le_max_right _ _).trans h
    change histogramL1Dist h₁ h₂ ≤ 2 * d
    simp only [histogramL1Dist, Nat.dist, Finset.sum_add_distrib]
    omega

/-- Exact halving metric cast from `symmetricDistanceMetric` to `changeOneHistogramMetric` on the
fixed-weight domain `{h : Histogram X | histogramWeight h = n}`, with `stabilityMap d := d / 2`. -/
@[expose] def symmetricToChangeOneTransformation (X : Type u₁) [Fintype X] (n : ℕ) :
    Transformation {h : Histogram X | histogramWeight h = n}
      {h : Histogram X | histogramWeight h = n}
      (symmetricDistanceMetric X) (changeOneHistogramMetric X) where
  eval := _root_.id
  mapsTo _ hx := hx
  stabilityMap d := d / 2
  stability d h₁ h₂ hx hy h := by
    change histogramL1Dist h₁ h₂ ≤ d at h
    have hw : histogramWeight h₁ = histogramWeight h₂ := hx.trans hy.symm
    have heq₁ : histogramL1Dist h₁ h₂ = 2 * ∑ a, (h₁ a - h₂ a) :=
      histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq hw
    have heq₂ : histogramL1Dist h₂ h₁ = 2 * ∑ a, (h₂ a - h₁ a) :=
      histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq hw.symm
    have hsymm : histogramL1Dist h₂ h₁ ≤ d := by
      rwa [histogramL1Dist_comm]
    change max (∑ a, (h₁ a - h₂ a)) (∑ a, (h₂ a - h₁ a)) ≤ d / 2
    exact max_le (by omega) (by omega)

/-- Unbounded metric cast from `symmetricDistanceMetric` to `changeOneHistogramMetric` on
`Set.univ`, with `stabilityMap d := d`. -/
@[expose] def symmetricToChangeOneUnboundedTransformation (X : Type u₁) [Fintype X] :
    Transformation Set.univ Set.univ (symmetricDistanceMetric X) (changeOneHistogramMetric X) where
  eval := _root_.id
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d
  stability d h₁ h₂ _ _ h := by
    change histogramL1Dist h₁ h₂ ≤ d at h
    have hsplit : histogramL1Dist h₁ h₂ = ∑ a, (h₁ a - h₂ a) + ∑ a, (h₂ a - h₁ a) := by
      simp only [histogramL1Dist, Nat.dist, Finset.sum_add_distrib]
    change max (∑ a, (h₁ a - h₂ a)) (∑ a, (h₂ a - h₁ a)) ≤ d
    exact max_le (by omega) (by omega)

/-- `rowCount` maps `hammingMetric ι X` to `changeOneHistogramMetric X` with `1`-stability
(avoiding the factor-of-2 loss of `rowCountTransformation` into `symmetricDistanceMetric`). -/
@[expose] def rowCountChangeOneTransformation (ι : Type u₁) (X : Type u₂)
    [Fintype ι] [Fintype X] [DecidableEq X] :
    Transformation Set.univ Set.univ (hammingMetric ι X) (changeOneHistogramMetric X) where
  eval := rowCount
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d
  stability d x y _ _ hxy := by
    have h1 : histogramL1Dist (rowCount x) (rowCount y) = 2 * ∑ a, (rowCount x a - rowCount y a) :=
      histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq
        ((histogramWeight_rowCount x).trans (histogramWeight_rowCount y).symm)
    have h2 : histogramL1Dist (rowCount y) (rowCount x) = 2 * ∑ a, (rowCount y a - rowCount x a) :=
      histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq
        ((histogramWeight_rowCount y).trans (histogramWeight_rowCount x).symm)
    have hbound : histogramL1Dist (rowCount x) (rowCount y) ≤ 2 * d :=
      (histogramL1Dist_rowCount_le_two_mul_hammingDist x y).trans (Nat.mul_le_mul_left 2 hxy)
    have hbound' : histogramL1Dist (rowCount y) (rowCount x) ≤ 2 * d := by
      rwa [histogramL1Dist_comm]
    change max (∑ a, (rowCount x a - rowCount y a)) (∑ a, (rowCount y a - rowCount x a)) ≤ d
    exact max_le (by omega) (by omega)

/-- Metric cast from `l1DistMetric κ` to `l2DistMetric κ` with stability `d ↦ d`, reflecting
`‖u - v‖₂ ≤ ‖u - v‖₁`. -/
@[expose] noncomputable def l1ToL2Transformation (κ : Type u₁) [Fintype κ] :
    Transformation Set.univ Set.univ (l1DistMetric κ) (l2DistMetric κ) where
  eval := _root_.id
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d
  stability d u v _ _ huv := by
    have hsum_nn : 0 ≤ ∑ k : κ, |u k - v k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsq : ∑ k : κ, (u k - v k) ^ 2 ≤ (∑ k : κ, |u k - v k|) ^ 2 := by
      have hterm : ∑ k : κ, (u k - v k) ^ 2 = ∑ k : κ, |u k - v k| ^ 2 :=
        Finset.sum_congr rfl fun k _ => (sq_abs _).symm
      rw [hterm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => abs_nonneg _
    exact (Real.sqrt_le_sqrt hsq).trans ((Real.sqrt_sq hsum_nn).le.trans huv)

/-- Metric cast from `l2DistMetric κ` to `l1DistMetric κ` with Cauchy–Schwarz stability
`d ↦ √|κ| * d`, reflecting `‖u - v‖₁ ≤ √|κ| · ‖u - v‖₂`. -/
@[expose] noncomputable def l2ToL1Transformation (κ : Type u₁) [Fintype κ] :
    Transformation Set.univ Set.univ (l2DistMetric κ) (l1DistMetric κ) where
  eval := _root_.id
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := Real.sqrt (Fintype.card κ : ℝ) * d
  stability d u v _ _ huv := by
    have hcs : (∑ k : κ, (1 : ℝ) * |u k - v k|) ^ 2 ≤
        (∑ _k : κ, (1 : ℝ) ^ 2) * ∑ k : κ, |u k - v k| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun k => |u k - v k|)
    have hlhs : ∑ k : κ, (1 : ℝ) * |u k - v k| = ∑ k : κ, |u k - v k| := by
      simp
    have hcard : ∑ _k : κ, (1 : ℝ) ^ 2 = (Fintype.card κ : ℝ) := by
      simp
    have hsq : ∑ k : κ, |u k - v k| ^ 2 = ∑ k : κ, (u k - v k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => sq_abs _
    rw [hlhs, hcard, hsq] at hcs
    have hsum_nn : 0 ≤ ∑ k : κ, |u k - v k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsqrt : ∑ k : κ, |u k - v k| ≤
        Real.sqrt (Fintype.card κ : ℝ) * Real.sqrt (∑ k : κ, (u k - v k) ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq hsum_nn]
      exact Real.sqrt_le_sqrt hcs
    exact hsqrt.trans (mul_le_mul_of_nonneg_left huv (Real.sqrt_nonneg _))

/-- **Symmetric-distance transfer for permutation-invariant table measurements:** any measurement
`M` on a permutation-invariant domain `D ⊆ (ι → X)` under `hammingMetric ι X` whose law is
invariant under row permutations transfers to `tableSymmetricMetric ι X` with exact halving
`d ↦ M.privacyMap (d / 2)` via optimal row matching (`exists_perm_hammingDist_eq_countExcess`). -/
@[expose] def Measurement.ofPermInvariantTableSymmetric
    {ι : Type u₁} {X : Type u₂} {β : Type v} {Γ : Type u₃}
    [Fintype ι] [Fintype X] [DecidableEq X] [Preorder Γ]
    {D : Set (ι → X)} {Q : PrivacyMeasure.{u₃, v} Γ}
    (M : Measurement (β := β) D (hammingMetric ι X) Q)
    (hD : ∀ ⦃x : ι → X⦄ (σ : Equiv.Perm ι), x ∈ D → x ∘ σ ∈ D)
    (hperm : ∀ ⦃x : ι → X⦄ (σ : Equiv.Perm ι), x ∈ D → M.eval (x ∘ σ) = M.eval x) :
    Measurement (β := β) D (tableSymmetricMetric ι X) Q where
  eval := M.eval
  privacyMap d := M.privacyMap (d / 2)
  privacy d x y hx hy hxy := by
    obtain ⟨σ, hσ⟩ := exists_perm_hammingDist_eq_countExcess x y
    have h2 : 2 * countExcess x y ≤ d := by
      rwa [← histogramL1Dist_rowCount_eq_two_mul_countExcess]
    have hhd : hammingDist x (y ∘ σ) ≤ d / 2 := by
      omega
    have hclose := M.privacy hx (hD σ hy) hhd
    rwa [hperm σ hy] at hclose

end MetricCasts

section Fallible

/-- Metric lift to `Except E β`: two fallible outputs are `d`-close iff either both fail with the
same error `e` (data-independent failure) or both succeed with `m.Close d`-close values. Mixed
`.ok`/`.error` pairs and distinct error tags are never close at any distance. -/
@[expose] def exceptMetric (E : Type u₁) {β : Type u₂} {Δ : Type u₃} [Preorder Δ]
    (m : DataMetric β Δ) : DataMetric (Except E β) Δ where
  Close d u v := match u, v with
    | .ok a, .ok b => m.Close d a b
    | .error e₁, .error e₂ => e₁ = e₂
    | _, _ => False
  mono _ _ hle u v h := by
    cases u <;> cases v
    · exact h
    · exact False.elim h
    · exact False.elim h
    · exact m.mono hle h

/-- A fallible deterministic OpenDP transformation `α → Except E β` whose `.ok` outputs land in
`outputDomain` and whose stability under `exceptMetric E outputMetric` forbids data-dependent
errors across `d`-close inputs in `inputDomain`. -/
structure FallibleTransformation {α : Type u₁} {β : Type u₂} {Δ₁ : Type u₃} {Δ₂ : Type u₄}
    [Preorder Δ₁] [Preorder Δ₂]
    (inputDomain : Set α) (outputDomain : Set β)
    (inputMetric : DataMetric α Δ₁) (outputMetric : DataMetric β Δ₂) (E : Type*) where
  /-- Underlying fallible map. -/
  eval : α → Except E β
  /-- Every `.ok` output on `inputDomain` lies in `outputDomain`. -/
  mapsTo : ∀ ⦃x : α⦄, x ∈ inputDomain → ∀ ⦃y : β⦄, eval x = .ok y → y ∈ outputDomain
  /-- Maps an input distance bound to an output distance bound. -/
  stabilityMap : Δ₁ → Δ₂
  /-- Stability in `exceptMetric`: `d`-close inputs either fail identically or succeed with
  `stabilityMap d`-close outputs. -/
  stability : ∀ ⦃d : Δ₁⦄ ⦃x y : α⦄, x ∈ inputDomain → y ∈ inputDomain →
    inputMetric.Close d x y → (exceptMetric E outputMetric).Close (stabilityMap d) (eval x) (eval y)

/-- Identity fallible transformation on `(D, m)`. -/
@[expose] def FallibleTransformation.id {α : Type u₁} {Δ : Type u₂} [Preorder Δ]
    (D : Set α) (m : DataMetric α Δ) (E : Type*) : FallibleTransformation D D m m E where
  eval := Except.ok
  mapsTo _ hx _ hy := by
    cases hy
    exact hx
  stabilityMap := _root_.id
  stability _ _ _ _ _ h := h

/-- Embed any infallible `Transformation` as a `FallibleTransformation`. -/
@[expose] def FallibleTransformation.ofTransformation {α β : Type*} {Δ₁ Δ₂ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] {D₁ : Set α} {D₂ : Set β}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂} (E : Type*)
    (T : Transformation D₁ D₂ m₁ m₂) : FallibleTransformation D₁ D₂ m₁ m₂ E where
  eval x := .ok (T.eval x)
  mapsTo _ hx _ hy := by
    cases hy
    exact T.mapsTo hx
  stabilityMap := T.stabilityMap
  stability _ _ _ hx hy h := T.stability hx hy h

/-- Short-circuiting monadic composition of two `FallibleTransformation`s. -/
@[expose] def FallibleTransformation.comp {α β γ E : Type*} {Δ₁ Δ₂ Δ₃ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] [Preorder Δ₃]
    {D₁ : Set α} {D₂ : Set β} {D₃ : Set γ}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂} {m₃ : DataMetric γ Δ₃}
    (T₂ : FallibleTransformation D₂ D₃ m₂ m₃ E)
    (T₁ : FallibleTransformation D₁ D₂ m₁ m₂ E) :
    FallibleTransformation D₁ D₃ m₁ m₃ E where
  eval x := match T₁.eval x with
    | .error e => .error e
    | .ok y => T₂.eval y
  mapsTo x hx z hz := by
    cases h1 : T₁.eval x with
    | error e =>
      simp only [h1] at hz
      cases hz
    | ok y =>
      simp only [h1] at hz
      exact T₂.mapsTo (T₁.mapsTo hx h1) hz
  stabilityMap := T₂.stabilityMap ∘ T₁.stabilityMap
  stability d x y hx hy hxy := by
    have h1 := T₁.stability hx hy hxy
    cases hx1 : T₁.eval x with
    | error e₁ =>
      cases hy1 : T₁.eval y with
      | error e₂ =>
        rw [hx1, hy1] at h1
        exact h1
      | ok b =>
        rw [hx1, hy1] at h1
        exact False.elim h1
    | ok a =>
      cases hy1 : T₁.eval y with
      | error e₂ =>
        rw [hx1, hy1] at h1
        exact False.elim h1
      | ok b =>
        rw [hx1, hy1] at h1
        exact T₂.stability (T₁.mapsTo hx hx1) (T₁.mapsTo hy hy1) h1

/-- Data-independent precondition guard: if `P` holds (independent of the dataset `x`), run `T`;
otherwise return `.error e` uniformly on all inputs. -/
@[expose] def FallibleTransformation.guard {α β E : Type*} {Δ₁ Δ₂ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] {D₁ : Set α} {D₂ : Set β}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    (P : Prop) [Decidable P] (e : E)
    (T : P → FallibleTransformation D₁ D₂ m₁ m₂ E)
    (sMap : Δ₁ → Δ₂) (hs : ∀ (hP : P) d, (T hP).stabilityMap d ≤ sMap d) :
    FallibleTransformation D₁ D₂ m₁ m₂ E where
  eval x := if hP : P then (T hP).eval x else .error e
  mapsTo x hx y hy := by
    by_cases hP : P
    · rw [dite_eq_left hP] at hy
      exact (T hP).mapsTo hx hy
    · rw [dite_eq_right hP] at hy
      cases hy
  stabilityMap := sMap
  stability d x y hx hy hxy := by
    by_cases hP : P
    · simp only [dite_eq_left hP]
      exact (exceptMetric E m₂).mono (hs hP d) ((T hP).stability hx hy hxy)
    · simp only [dite_eq_right hP]
      rfl

/-- Fail-closed execution of a fallible function `f : α → Except E β` followed by a randomized
mechanism `M : β → PMF γ`: `.error e` returns `PMF.pure (.error e)` without invoking `M`, and
`.ok b` releases `(M b).map Except.ok`. -/
@[expose] noncomputable def failClosed {α β γ E : Type*}
    (f : α → Except E β) (M : β → PMF γ) (x : α) : PMF (Except E γ) :=
  match f x with
  | .error e => PMF.pure (.error e)
  | .ok b => (M b).map Except.ok

/-- Lift any `Measurement` over a `ComposablePrivacyMeasure` to accept `Except E β` inputs under
`exceptMetric E m` with fail-closed semantics, provided `Q.zero ≤ M.privacyMap d` for every `d`. -/
@[expose] noncomputable def Measurement.liftExcept
    {β : Type u₂} {γ : Type v} {E : Type v} {Δ : Type u₃} {Γ : Type u₄}
    [Preorder Δ] [Preorder Γ] {D : Set β} {m : DataMetric β Δ}
    {Q : ComposablePrivacyMeasure.{u₄, v} Γ}
    (M : Measurement (β := γ) D m Q.toPrivacyMeasure)
    (hzero : ∀ d, Q.zero ≤ M.privacyMap d) :
    Measurement (β := Except E γ) {r : Except E β | ∀ b, r = .ok b → b ∈ D}
      (exceptMetric E m) Q.toPrivacyMeasure where
  eval := failClosed _root_.id M.eval
  privacyMap := M.privacyMap
  privacy d u v hu hv huv := by
    cases u with
    | error e₁ =>
      cases v with
      | error e₂ =>
        change e₁ = e₂ at huv
        subst huv
        exact Q.mono (hzero d) (Q.close_self (PMF.pure (Except.error e₁)))
      | ok b => exact False.elim huv
    | ok a =>
      cases v with
      | error e₂ => exact False.elim huv
      | ok b =>
        exact Q.map Except.ok (M.privacy (hu a rfl) (hv b rfl) huv)

/-- **Fail-closed fallible chaining:** precomposing a measurement `M` over a
`ComposablePrivacyMeasure` with a `FallibleTransformation` `T` preserves
`M.privacyMap ∘ T.stabilityMap` whenever `Q.zero ≤ M.privacyMap (T.stabilityMap d)`. -/
@[expose] noncomputable def Measurement.compFallible
    {α : Type u₁} {β : Type u₂} {γ : Type v} {E : Type v} {Δ₁ : Type u₃} {Δ₂ : Type u₄}
    {Γ : Type*} [Preorder Δ₁] [Preorder Δ₂] [Preorder Γ]
    {D₁ : Set α} {D₂ : Set β} {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    {Q : ComposablePrivacyMeasure.{_, v} Γ}
    (M : Measurement (β := γ) D₂ m₂ Q.toPrivacyMeasure)
    (T : FallibleTransformation D₁ D₂ m₁ m₂ E)
    (hzero : ∀ d, Q.zero ≤ M.privacyMap (T.stabilityMap d)) :
    Measurement (β := Except E γ) D₁ m₁ Q.toPrivacyMeasure where
  eval := failClosed T.eval M.eval
  privacyMap := M.privacyMap ∘ T.stabilityMap
  privacy d x y hx hy hxy := by
    have hT := T.stability hx hy hxy
    change Q.Close (M.privacyMap (T.stabilityMap d))
      (failClosed T.eval M.eval x) (failClosed T.eval M.eval y)
    cases hxT : T.eval x with
    | error e₁ =>
      cases hyT : T.eval y with
      | error e₂ =>
        rw [hxT, hyT] at hT
        change e₁ = e₂ at hT
        subst hT
        simp only [failClosed, hxT, hyT]
        exact Q.mono (hzero d) (Q.close_self (PMF.pure (Except.error e₁)))
      | ok b =>
        rw [hxT, hyT] at hT
        exact False.elim hT
    | ok a =>
      cases hyT : T.eval y with
      | error e₂ =>
        rw [hxT, hyT] at hT
        exact False.elim hT
      | ok b =>
        rw [hxT, hyT] at hT
        simp only [failClosed, hxT, hyT]
        exact Q.map Except.ok (M.privacy (T.mapsTo hx hxT) (T.mapsTo hy hyT) hT)

/-- **Data-dependent errors destroy `(ε, δ)`-DP:** if `f` returns `.error e` on `x` and any
different outcome (`f y ≠ .error e`, either `.ok b` or a distinct `.error e'`) on an adjacent
input `y`, then `failClosed f M` fails `(ε, δ)`-differential privacy for every `ε : ℝ` and every
`δ < 1`, regardless of how private `M` is. -/
theorem not_differentiallyPrivate_failClosed_of_dataDependentError
    {α β γ E : Type*} {Adj : α → α → Prop} {f : α → Except E β} {M : β → PMF γ}
    {x y : α} {e : E} (hxy : Adj x y) (hx : f x = .error e) (hy : f y ≠ .error e)
    (ε : ℝ) {δ : ℝ≥0∞} (hδ : δ < 1) :
    ¬ DifferentiallyPrivate Adj (failClosed f M) ε δ := by
  intro hdp
  have hS := hdp hxy {Except.error e}
  have hlhs : (failClosed f M x).toOuterMeasure {Except.error e} = 1 := by
    simp [failClosed, hx]
  have hrhs : (failClosed f M y).toOuterMeasure {Except.error e} = 0 := by
    cases hfy : f y with
    | error e' =>
      have hne : e' ≠ e := fun h => hy (h ▸ hfy)
      simp [failClosed, hfy, hne]
    | ok b =>
      rw [failClosed, hfy, PMF.toOuterMeasure_map_apply]
      have hempty : Except.ok ⁻¹' ({Except.error e} : Set (Except E γ)) = ∅ := by
        ext z
        simp
      rw [hempty]
      simp
  rw [hlhs, hrhs, mul_zero, zero_add] at hS
  exact not_le_of_gt hδ hS

/-- **Data-dependent errors destroy `ρ`-zCDP:** under the same data-dependent error hypothesis
(`f x = .error e` and `f y ≠ .error e` on adjacent `x`, `y`), `failClosed f M` fails `ρ`-zCDP for
every `ρ : ℝ`. -/
theorem not_zeroConcentratedDP_failClosed_of_dataDependentError
    {α β γ E : Type*} {Adj : α → α → Prop} {f : α → Except E β} {M : β → PMF γ}
    {x y : α} {e : E} (hxy : Adj x y) (hx : f x = .error e) (hy : f y ≠ .error e)
    (ρ : ℝ) :
    ¬ ZeroConcentratedDP Adj (failClosed f M) ρ := by
  intro hz
  have hdp := hz.differentiallyPrivate (δ := (1 : ℝ) / 2) (by norm_num)
  have hlt : ENNReal.ofReal ((1 : ℝ) / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_differentiallyPrivate_failClosed_of_dataDependentError hxy hx hy _ hlt hdp

end Fallible

section RandomizedCoupling

/-- Coupling closeness on `PMF β` induced by `(D, m)`: `p` and `q` are `d`-coupling-close when
there exists an exact coupling `Probability.PMF.IsCoupling γ p q` supported entirely on pairs
`(u, v) ∈ D × D` satisfying `m.Close d u v`. -/
@[expose] def couplingMetric {β : Type u₁} {Δ : Type u₂} [Preorder Δ]
    (D : Set β) (m : DataMetric β Δ) : DataMetric (PMF β) Δ where
  Close d p q :=
    ∃ γ : PMF (β × β), Probability.PMF.IsCoupling γ p q ∧
      ∀ uv ∈ γ.support, uv.1 ∈ D ∧ uv.2 ∈ D ∧ m.Close d uv.1 uv.2
  mono _ _ hle _ _ h := by
    rcases h with ⟨γ, hcoup, hsupp⟩
    exact ⟨γ, hcoup, fun uv huv =>
      let ⟨h1, h2, hm⟩ := hsupp uv huv
      ⟨h1, h2, m.mono hle hm⟩⟩

/-- A randomized coupling-stable transformation `α → PMF β`: every `x ∈ inputDomain` produces a law
supported on `outputDomain`, and `d`-close inputs admit a joint coupling supported on
`stabilityMap d`-close pairs in `outputDomain`. -/
structure RandTransformation {α : Type u₁} {β : Type u₂} {Δ₁ : Type u₃} {Δ₂ : Type u₄}
    [Preorder Δ₁] [Preorder Δ₂]
    (inputDomain : Set α) (outputDomain : Set β)
    (inputMetric : DataMetric α Δ₁) (outputMetric : DataMetric β Δ₂) where
  /-- Underlying randomized data transformation. -/
  eval : α → PMF β
  /-- Outputs on `inputDomain` are supported inside `outputDomain`. -/
  support_subset : ∀ ⦃x : α⦄, x ∈ inputDomain → (eval x).support ⊆ outputDomain
  /-- Maps an input distance bound to an output coupling distance bound. -/
  stabilityMap : Δ₁ → Δ₂
  /-- Coupling stability guarantee. -/
  couplingStability : ∀ ⦃d : Δ₁⦄ ⦃x y : α⦄, x ∈ inputDomain → y ∈ inputDomain →
    inputMetric.Close d x y →
    (couplingMetric outputDomain outputMetric).Close (stabilityMap d) (eval x) (eval y)

/-- Embed any deterministic `Transformation` as a `RandTransformation` via `PMF.pure`. -/
@[expose] noncomputable def RandTransformation.ofTransformation
    {α : Type u₁} {β : Type u₂} {Δ₁ : Type u₃} {Δ₂ : Type u₄}
    [Preorder Δ₁] [Preorder Δ₂] {D₁ : Set α} {D₂ : Set β}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    (T : Transformation D₁ D₂ m₁ m₂) : RandTransformation D₁ D₂ m₁ m₂ where
  eval x := PMF.pure (T.eval x)
  support_subset _ hx _ hy := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    exact hy ▸ T.mapsTo hx
  stabilityMap := T.stabilityMap
  couplingStability _ x y hx hy hxy :=
    ⟨PMF.pure (T.eval x, T.eval y), ⟨PMF.pure_map _ _, PMF.pure_map _ _⟩, fun uv huv => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at huv
      subst huv
      exact ⟨T.mapsTo hx, T.mapsTo hy, T.stability hx hy hxy⟩⟩

private theorem randTransformation_comp_coupling
    {α : Type u₁} {β : Type u₂} {γ : Type u₃} {Δ₁ Δ₂ Δ₃ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] [Preorder Δ₃]
    {D₁ : Set α} {D₂ : Set β} {D₃ : Set γ}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂} {m₃ : DataMetric γ Δ₃}
    (R₂ : RandTransformation D₂ D₃ m₂ m₃) (R₁ : RandTransformation D₁ D₂ m₁ m₂)
    {d : Δ₁} {x y : α} (hx : x ∈ D₁) (hy : y ∈ D₁) (hxy : m₁.Close d x y) :
    (couplingMetric D₃ m₃).Close (R₂.stabilityMap (R₁.stabilityMap d))
      ((R₁.eval x).bind R₂.eval) ((R₁.eval y).bind R₂.eval) := by
  classical
  obtain ⟨γ₁, ⟨hfst₁, hsnd₁⟩, hsupp₁⟩ := R₁.couplingStability hx hy hxy
  let K : β × β → PMF (γ × γ) := fun uv =>
    if huv : uv ∈ γ₁.support then
      let ⟨hu, hv, hclose⟩ := hsupp₁ uv huv
      Classical.choose (R₂.couplingStability hu hv hclose)
    else
      Probability.PMF.indepCoupling (R₂.eval uv.1) (R₂.eval uv.2)
  have hK_fst : ∀ uv ∈ γ₁.support, (K uv).map Prod.fst = R₂.eval uv.1 := fun uv huv => by
    simp only [K, dite_eq_left huv]
    exact (Classical.choose_spec (R₂.couplingStability (hsupp₁ uv huv).1 (hsupp₁ uv huv).2.1
      (hsupp₁ uv huv).2.2)).1.1
  have hK_snd : ∀ uv ∈ γ₁.support, (K uv).map Prod.snd = R₂.eval uv.2 := fun uv huv => by
    simp only [K, dite_eq_left huv]
    exact (Classical.choose_spec (R₂.couplingStability (hsupp₁ uv huv).1 (hsupp₁ uv huv).2.1
      (hsupp₁ uv huv).2.2)).1.2
  have hK_supp : ∀ uv ∈ γ₁.support, ∀ w ∈ (K uv).support,
      w.1 ∈ D₃ ∧ w.2 ∈ D₃ ∧ m₃.Close (R₂.stabilityMap (R₁.stabilityMap d)) w.1 w.2 :=
    fun uv huv w hw => by
      simp only [K, dite_eq_left huv] at hw
      exact (Classical.choose_spec (R₂.couplingStability (hsupp₁ uv huv).1 (hsupp₁ uv huv).2.1
        (hsupp₁ uv huv).2.2)).2 w hw
  have hmarg : ∀ (proj₁ : β × β → β) (proj₂ : γ × γ → γ) (p : PMF β),
      γ₁.map proj₁ = p → (∀ uv ∈ γ₁.support, (K uv).map proj₂ = R₂.eval (proj₁ uv)) →
      (γ₁.bind K).map proj₂ = p.bind R₂.eval := fun proj₁ proj₂ p hp hK => by
    calc (γ₁.bind K).map proj₂
        = γ₁.bind (fun uv => (K uv).map proj₂) := PMF.map_bind ..
      _ = γ₁.bind (fun uv => R₂.eval (proj₁ uv)) :=
          Probability.PMF.bind_congr_on_support γ₁ _ _ hK
      _ = (γ₁.map proj₁).bind R₂.eval := (PMF.bind_map ..).symm
      _ = p.bind R₂.eval := by rw [hp]
  refine ⟨γ₁.bind K, ⟨hmarg Prod.fst Prod.fst _ hfst₁ hK_fst,
    hmarg Prod.snd Prod.snd _ hsnd₁ hK_snd⟩, ?_⟩
  intro w hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨uv, huv, hwu⟩ := hw
  exact hK_supp uv huv w hwu

/-- **Monadic composition of randomized coupling-stable transformations:** composing `R₁` with `R₂`
via `PMF.bind` composes their couplings and their stability maps. -/
@[expose] noncomputable def RandTransformation.comp
    {α : Type u₁} {β : Type u₂} {γ : Type u₃} {Δ₁ Δ₂ Δ₃ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] [Preorder Δ₃]
    {D₁ : Set α} {D₂ : Set β} {D₃ : Set γ}
    {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂} {m₃ : DataMetric γ Δ₃}
    (R₂ : RandTransformation D₂ D₃ m₂ m₃) (R₁ : RandTransformation D₁ D₂ m₁ m₂) :
    RandTransformation D₁ D₃ m₁ m₃ where
  eval x := (R₁.eval x).bind R₂.eval
  support_subset x hx z hz := by
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨b, hb, hzb⟩ := hz
    exact R₂.support_subset (R₁.support_subset hx hb) hzb
  stabilityMap := R₂.stabilityMap ∘ R₁.stabilityMap
  couplingStability _ _ _ hx hy hxy := by
    exact randTransformation_comp_coupling R₂ R₁ hx hy hxy

/-- **Measure-polymorphic coupling transfer:** for any `ComposablePrivacyMeasure` `Q`, if `γ`
is an exact coupling of `p` and `q` (`IsCoupling γ p q`) such that `K uv.1` and `L uv.2` are
`g`-close for every `uv ∈ γ.support`, then `p.bind K` and `q.bind L` are `Q.comp Q.zero g`-close.
Covers pure DP, `(ε, δ)`-DP, `(α, ε)`-RDP, and `ρ`-zCDP in one proof. -/
theorem ComposablePrivacyMeasure.bind_of_coupling {β₁ β₂ R : Type v} {Γ : Type u} [Preorder Γ]
    (Q : ComposablePrivacyMeasure.{u, v} Γ) {g : Γ}
    {p : PMF β₁} {q : PMF β₂} {K : β₁ → PMF R} {L : β₂ → PMF R}
    {γ : PMF (β₁ × β₂)} (hcoup : Probability.PMF.IsCoupling γ p q)
    (hclose : ∀ uv ∈ γ.support, Q.Close g (K uv.1) (L uv.2)) :
    Q.Close (Q.comp Q.zero g) (p.bind K) (q.bind L) := by
  have hpair := Q.bind_pair (Q.close_self γ) hclose
  have hmap := Q.map Prod.snd hpair
  have hmarg : ∀ {β' : Type v} (proj : β₁ × β₂ → β') (F : β' → PMF R) (r : PMF β'),
      γ.map proj = r →
      (γ.bind fun uv => (F (proj uv)).bind fun x => PMF.pure (uv, x)).map Prod.snd = r.bind F :=
    fun proj F r hproj => by
      calc (γ.bind fun uv => (F (proj uv)).bind fun x => PMF.pure (uv, x)).map Prod.snd
          = (γ.bind fun uv => (F (proj uv)).map (uv, ·)).map Prod.snd := rfl
        _ = γ.bind (fun uv => F (proj uv)) :=
            Probability.PMF.map_snd_bind_pair γ (fun uv => F (proj uv))
        _ = (γ.map proj).bind F := (PMF.bind_map ..).symm
        _ = r.bind F := by rw [hproj]
  rwa [hmarg Prod.fst K p hcoup.1, hmarg Prod.snd L q hcoup.2] at hmap

/-- **Randomized transformation–measurement chaining:** precomposing a measurement `M` over any
`ComposablePrivacyMeasure` `Q` (with left-unit `Q.comp Q.zero g ≤ g`, satisfied by `pureDPMeasure`,
`approxDPMeasure`, `renyiDPMeasure`, and `zcdpMeasure`) with a `RandTransformation` `R` yields a
measurement with privacy map `M.privacyMap ∘ R.stabilityMap`. -/
@[expose] noncomputable def Measurement.compRandTransformation
    {α : Type u₁} {β γ : Type v} {Δ₁ Δ₂ Γ : Type*}
    [Preorder Δ₁] [Preorder Δ₂] [Preorder Γ]
    {D₁ : Set α} {D₂ : Set β} {m₁ : DataMetric α Δ₁} {m₂ : DataMetric β Δ₂}
    {Q : ComposablePrivacyMeasure.{_, v} Γ}
    (M : Measurement (β := γ) D₂ m₂ Q.toPrivacyMeasure)
    (R : RandTransformation D₁ D₂ m₁ m₂)
    (hzero : ∀ d, Q.comp Q.zero (M.privacyMap (R.stabilityMap d)) ≤
      M.privacyMap (R.stabilityMap d)) :
    Measurement (β := γ) D₁ m₁ Q.toPrivacyMeasure where
  eval x := (R.eval x).bind M.eval
  privacyMap := M.privacyMap ∘ R.stabilityMap
  privacy d x y hx hy hxy := by
    obtain ⟨γ₀, hcoup, hsupp⟩ := R.couplingStability hx hy hxy
    exact Q.mono (hzero d) (Q.bind_of_coupling hcoup fun uv huv =>
      let ⟨hu, hv, hm⟩ := hsupp uv huv
      M.privacy hu hv hm)

/-- **Approximate `(G, η)`-coupling transfer for approximate `(ε, δ)`-DP:** if `γ` is an exact
coupling of `p` and `q` with bad-pair probability at most `η` outside `G`, and
`approxDPMeasure.Close (ε, δ) (K uv.1) (L uv.2)` holds on `G ∩ γ.support`, then `p.bind K` and
`q.bind L` satisfy `approxDPMeasure.Close (ε, δ + η)`. -/
theorem approxDP_bind_of_approxCoupling {β₁ : Type u₁} {β₂ : Type u₂} {R : Type v}
    {ε : ℝ} {δ η : ℝ≥0∞} {p : PMF β₁} {q : PMF β₂} {K : β₁ → PMF R} {L : β₂ → PMF R}
    {γ : PMF (β₁ × β₂)} (hcoup : Probability.PMF.IsCoupling γ p q)
    (G : Set (β₁ × β₂)) (hbad : γ.toOuterMeasure Gᶜ ≤ η)
    (hgood : ∀ uv ∈ G ∩ γ.support, approxDPMeasure.Close (ε, δ) (K uv.1) (L uv.2)) :
    approxDPMeasure.Close (ε, δ + η) (p.bind K) (q.bind L) := by
  classical
  refine (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top
    (p.bind K) (q.bind L) (δ + η)).mpr ?_
  have hp : p.bind K = γ.bind (fun uv => K uv.1) := by
    rw [← hcoup.1, PMF.bind_map]
    rfl
  have hq : q.bind L = γ.bind (fun uv => L uv.2) := by
    rw [← hcoup.2, PMF.bind_map]
    rfl
  rw [hp, hq]
  have hpt (uv : β₁ × β₂) :
      γ uv * Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (K uv.1) (L uv.2) ≤
        γ uv * δ + Gᶜ.indicator (fun w => γ w) uv := by
    by_cases hsupp : uv ∈ γ.support
    · by_cases huv : uv ∈ G
      · have hhs :
            Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (K uv.1) (L uv.2) ≤ δ :=
          (Probability.PMF.forall_toOuterMeasure_le_iff_hockeyStick_le ENNReal.ofReal_ne_top
            (K uv.1) (L uv.2) δ).mp (hgood uv ⟨huv, hsupp⟩)
        exact (mul_le_mul_right hhs (γ uv)).trans le_self_add
      · have hmem : uv ∈ Gᶜ := huv
        have hhs :
            Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (K uv.1) (L uv.2) ≤ 1 :=
          Probability.PMF.hockeyStick_le_one _ _ _
        rw [Set.indicator_of_mem hmem]
        calc γ uv * Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε)) (K uv.1) (L uv.2)
            ≤ γ uv * 1 := mul_le_mul_right hhs (γ uv)
          _ = γ uv := mul_one _
          _ ≤ γ uv * δ + γ uv := le_add_self
    · have h0 : γ uv = 0 := not_not.mp (mt (PMF.mem_support_iff γ uv).mpr hsupp)
      simp [h0]
  calc Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
          (γ.bind fun uv => K uv.1) (γ.bind fun uv => L uv.2)
      ≤ ∑' uv, γ uv * Probability.PMF.hockeyStick (ENNReal.ofReal (Real.exp ε))
          (K uv.1) (L uv.2) :=
        Probability.PMF.hockeyStick_bind_mixture_le _ γ _ _
    _ ≤ ∑' uv, (γ uv * δ + Gᶜ.indicator (fun w => γ w) uv) := tsum_le_tsum hpt
    _ = (∑' uv, γ uv * δ) + ∑' uv, Gᶜ.indicator (fun w => γ w) uv := tsum_add
    _ = δ + γ.toOuterMeasure Gᶜ := by
        rw [Probability.PMF.tsum_mul_const, PMF.toOuterMeasure_apply]
    _ ≤ δ + η := add_le_add_right hbad δ

/-- Unbiased stochastic rounding of a real number `x` to `ℤ`: outputs `⌊x⌋ + 1` with probability
`Int.fract x` and `⌊x⌋` with probability `1 - Int.fract x`. -/
@[expose] noncomputable def stochasticRound (x : ℝ) : PMF ℤ :=
  Probability.PMF.mix ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    (PMF.pure (⌊x⌋ + 1)) (PMF.pure ⌊x⌋)

/-- Mass of `⌊x⌋ + 1` under `stochasticRound x`. -/
theorem stochasticRound_apply_floor_add_one (x : ℝ) :
    stochasticRound x (⌊x⌋ + 1) = ENNReal.ofReal (Int.fract x) := by
  simp only [stochasticRound, Probability.PMF.mix_apply, PMF.pure_apply, ↓reduceIte, mul_one]
  have hne : (⌊x⌋ + 1 : ℤ) ≠ ⌊x⌋ := by omega
  simp [hne]

/-- Mass of `⌊x⌋` under `stochasticRound x`. -/
theorem stochasticRound_apply_floor (x : ℝ) :
    stochasticRound x ⌊x⌋ = ENNReal.ofReal (1 - Int.fract x) := by
  simp only [stochasticRound, Probability.PMF.mix_apply, PMF.pure_apply, ↓reduceIte, mul_one]
  have hne : (⌊x⌋ : ℤ) ≠ ⌊x⌋ + 1 := by omega
  simp [hne]

/-- Support inclusion for `stochasticRound x`: every sampled integer is `⌊x⌋` or `⌊x⌋ + 1`. -/
theorem stochasticRound_support_subset (x : ℝ) :
    (stochasticRound x).support ⊆ ({⌊x⌋, ⌊x⌋ + 1} : Set ℤ) := by
  intro z hz
  rw [PMF.mem_support_iff, stochasticRound, Probability.PMF.mix_apply] at hz
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  apply hz
  simp only [PMF.pure_apply, ite_eq_right hnot.2, ite_eq_right hnot.1, mul_zero, add_zero]

/-- Every sample `z ∈ (stochasticRound x).support` satisfies `|(z : ℝ) - x| < 1`. -/
theorem abs_sub_lt_one_of_mem_support_stochasticRound (x : ℝ) {z : ℤ}
    (hz : z ∈ (stochasticRound x).support) : |(z : ℝ) - x| < 1 := by
  have hmem := stochasticRound_support_subset x hz
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  rcases hmem with rfl | rfl
  · rw [abs_lt]
    constructor <;> linarith
  · push_cast
    rw [abs_lt]
    constructor
    · linarith
    · by_cases hp : Int.fract x = 0
      · exfalso
        rw [PMF.mem_support_iff, stochasticRound_apply_floor_add_one, hp, ENNReal.ofReal_zero] at hz
        exact hz rfl
      · have hpos : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm hp)
        linarith

/-- **Unbiasedness of `stochasticRound`:** `∑' z : ℤ, (stochasticRound x z).toReal * z = x`. -/
theorem stochasticRound_expect (x : ℝ) :
    (∑' z : ℤ, (stochasticRound x z).toReal * (z : ℝ)) = x := by
  have hsupp : Function.support (fun z : ℤ => (stochasticRound x z).toReal * (z : ℝ)) ⊆
      ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) := by
    intro z hz
    have hne : stochasticRound x z ≠ 0 := by
      intro h0
      apply hz
      simp [h0]
    have hmem := stochasticRound_support_subset x ((PMF.mem_support_iff _ _).mpr hne)
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hmem
  rw [tsum_eq_sum (s := ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ)) fun z hz => by
    by_contra hnz
    exact hz (hsupp hnz)]
  have hne : (⌊x⌋ : ℤ) ≠ ⌊x⌋ + 1 := by omega
  rw [Finset.sum_pair hne, stochasticRound_apply_floor, stochasticRound_apply_floor_add_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Int.fract_lt_one x).le),
    ENNReal.toReal_ofReal (Int.fract_nonneg x)]
  have hfx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  cast_linarith

private theorem stochasticRound_coupling_of_fract_le {x y d : ℝ}
    (hxy : |x - y| ≤ d) (hfr : Int.fract x ≤ Int.fract y) :
    (couplingMetric Set.univ intAbsDistMetric).Close ⌈d⌉₊
      (stochasticRound x) (stochasticRound y) := by
  let p₁ : ℝ := Int.fract x
  let p₂ : ℝ := Int.fract y
  have hp₁0 : 0 ≤ p₁ := Int.fract_nonneg x
  have hsub0 : 0 ≤ p₂ - p₁ := sub_nonneg.mpr hfr
  have h1sub0 : 0 ≤ 1 - p₂ := sub_nonneg.mpr (Int.fract_lt_one y).le
  let w : Fin 3 → ℝ≥0∞ := ![ENNReal.ofReal p₁, ENNReal.ofReal (p₂ - p₁), ENNReal.ofReal (1 - p₂)]
  have hw : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.ofReal_add hp₁0 hsub0, ← ENNReal.ofReal_add (by linarith) h1sub0]
    norm_num
  let pts : Fin 3 → ℤ × ℤ := ![(⌊x⌋ + 1, ⌊y⌋ + 1), (⌊x⌋, ⌊y⌋ + 1), (⌊x⌋, ⌊y⌋)]
  refine ⟨(PMF.ofFintype w hw).map pts, ⟨?_, ?_⟩, ?_⟩
  · ext z
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, pts, PMF.ofFintype_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, stochasticRound, Probability.PMF.mix_apply,
      PMF.pure_apply, mul_ite, mul_one, mul_zero]
    by_cases hz1 : z = ⌊x⌋ + 1
    · simp [hz1, p₁]
    · by_cases hz2 : z = ⌊x⌋
      · have hne : (⌊x⌋ : ℤ) ≠ ⌊x⌋ + 1 := by omega
        simp only [hz2, hne, ↓reduceIte, zero_add]
        rw [← ENNReal.ofReal_add hsub0 h1sub0, show p₂ - p₁ + (1 - p₂) = 1 - p₁ by ring]
      · simp [hz1, hz2]
  · ext z
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, pts, PMF.ofFintype_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, stochasticRound, Probability.PMF.mix_apply,
      PMF.pure_apply, mul_ite, mul_one, mul_zero]
    by_cases hz1 : z = ⌊y⌋ + 1
    · have hne : (⌊y⌋ + 1 : ℤ) ≠ ⌊y⌋ := by omega
      simp only [hz1, hne, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_add hp₁0 hsub0, show p₁ + (p₂ - p₁) = p₂ by ring]
    · by_cases hz2 : z = ⌊y⌋
      · simp [hz2, p₂]
      · simp [hz1, hz2]
  · intro uv huv
    rw [PMF.mem_support_map_iff] at huv
    obtain ⟨i, hi, rfl⟩ := huv
    have hfx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
    have hfy : (⌊y⌋ : ℝ) + Int.fract y = y := Int.floor_add_fract y
    have hd : d ≤ (⌈d⌉₊ : ℝ) := Nat.le_ceil d
    have hdiff : -d ≤ x - y ∧ x - y ≤ d := abs_le.mp hxy
    have h1y : Int.fract y < 1 := Int.fract_lt_one y
    have hnat (m : ℤ) (h1 : (m : ℝ) < (⌈d⌉₊ : ℝ) + 1) (h2 : -((⌈d⌉₊ : ℝ) + 1) < (m : ℝ)) :
        m.natAbs ≤ ⌈d⌉₊ := by
      have hi1 : m < (⌈d⌉₊ : ℤ) + 1 := by exact_mod_cast h1
      have hi2 : -((⌈d⌉₊ : ℤ) + 1) < m := by exact_mod_cast h2
      omega
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
    fin_cases i
    · change ((⌊x⌋ + 1) - (⌊y⌋ + 1)).natAbs ≤ ⌈d⌉₊
      rw [add_sub_add_right_eq_sub]
      exact hnat (⌊x⌋ - ⌊y⌋) (by cast_linarith) (by cast_linarith)
    · rw [PMF.mem_support_iff, PMF.ofFintype_apply] at hi
      have hpos : 0 < p₂ - p₁ := lt_of_not_ge fun hle => hi (ENNReal.ofReal_eq_zero.mpr hle)
      exact hnat (⌊x⌋ - (⌊y⌋ + 1)) (by cast_linarith) (by cast_linarith)
    · exact hnat (⌊x⌋ - ⌊y⌋) (by cast_linarith) (by cast_linarith)

/-- **Monotone-coupling stability of `stochasticRound`:** whenever `|x - y| ≤ d`,
`stochasticRound x` and `stochasticRound y` admit an exact coupling supported on pairs `(u, v)`
with `(u - v).natAbs ≤ ⌈d⌉₊`. -/
theorem stochasticRound_coupling {x y d : ℝ} (hxy : |x - y| ≤ d) :
    (couplingMetric Set.univ intAbsDistMetric).Close ⌈d⌉₊
      (stochasticRound x) (stochasticRound y) := by
  rcases le_total (Int.fract x) (Int.fract y) with hle | hle
  · exact stochasticRound_coupling_of_fract_le hxy hle
  · obtain ⟨γ, hcoup, hsupp⟩ :=
      stochasticRound_coupling_of_fract_le (abs_sub_comm x y ▸ hxy) hle
    refine ⟨γ.map Prod.swap, hcoup.symm, fun uv huv => ?_⟩
    rw [PMF.mem_support_map_iff] at huv
    obtain ⟨w, hw, rfl⟩ := huv
    have hm := (hsupp w hw).2.2
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
    change (w.2 - w.1).natAbs ≤ ⌈d⌉₊
    rwa [← Int.natAbs_neg, neg_sub]

/-- Unbiased stochastic rounding as a `RandTransformation` from `absDistMetric` to
`intAbsDistMetric` with stability map `d ↦ ⌈d⌉₊`. -/
@[expose] noncomputable def stochasticRoundTransformation :
    RandTransformation Set.univ Set.univ absDistMetric intAbsDistMetric where
  eval := stochasticRound
  support_subset _ _ _ _ := Set.mem_univ _
  stabilityMap d := ⌈d⌉₊
  couplingStability _ _ _ _ _ hxy := stochasticRound_coupling hxy

end RandomizedCoupling

section TabularAggregations

/-- Clamped real sum on `{x : ι → ℝ | ∀ i, a ≤ x i ∧ x i ≤ b}` (`a ≤ b`): maps `hammingMetric ι ℝ`
distance `d` to `absDistMetric` with sensitivity `d * (b - a)`. -/
@[expose] noncomputable def clampedRealSumTransformation (ι : Type u₁) [Fintype ι]
    (a b : ℝ) (hab : a ≤ b) :
    Transformation {x : ι → ℝ | ∀ i, a ≤ x i ∧ x i ≤ b} Set.univ
      (hammingMetric ι ℝ) absDistMetric where
  eval x := ∑ i, x i
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := (d : ℝ) * (b - a)
  stability d x y hx hy hxy := by
    classical
    have hsub : ∑ i, (x i - y i) =
        ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (x i - y i) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, sub_self]).symm
    change |∑ i, x i - ∑ i, y i| ≤ (d : ℝ) * (b - a)
    rw [← Finset.sum_sub_distrib, hsub]
    calc |∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), (x i - y i)|
        ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), |x i - y i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => x i ≠ y i), (b - a) :=
          Finset.sum_le_sum fun i _ => abs_sub_le_iff.mpr
            ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
      _ = (hammingDist x y : ℝ) * (b - a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
      _ ≤ (d : ℝ) * (b - a) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxy) (sub_nonneg.mpr hab)

/-- Clamped integer sum on `{x : ι → ℤ | ∀ i, a ≤ x i ∧ x i ≤ b}`: maps `hammingMetric ι ℤ`
distance `d` to `intAbsDistMetric` with sensitivity `d * (b - a).toNat`. -/
@[expose] def clampedIntSumTransformation (ι : Type u₁) [Fintype ι] (a b : ℤ) :
    Transformation {x : ι → ℤ | ∀ i, a ≤ x i ∧ x i ≤ b} Set.univ
      (hammingMetric ι ℤ) intAbsDistMetric where
  eval x := ∑ i, x i
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d * (b - a).toNat
  stability d x y hx hy hxy := by
    rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
    · change (∑ i, x i - ∑ i, y i).natAbs ≤ d * (b - a).toNat
      simp
    have hab : a ≤ b := (hx i₀).1.trans (hx i₀).2
    have hreal := (clampedRealSumTransformation ι (a : ℝ) (b : ℝ) (Int.cast_le.mpr hab)).stability
      (fun i => ⟨Int.cast_le.mpr (hx i).1, Int.cast_le.mpr (hx i).2⟩)
      (fun i => ⟨Int.cast_le.mpr (hy i).1, Int.cast_le.mpr (hy i).2⟩)
      ((hammingDist_comp_le_hammingDist (fun _ (z : ℤ) => (z : ℝ))).trans hxy)
    change |∑ i, (x i : ℝ) - ∑ i, (y i : ℝ)| ≤ (d : ℝ) * ((b : ℝ) - (a : ℝ)) at hreal
    have hba : ((b - a).toNat : ℝ) = (b : ℝ) - (a : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    have hnat : (((∑ i, x i - ∑ i, y i).natAbs : ℕ) : ℝ) ≤ ((d * (b - a).toNat : ℕ) : ℝ) := by
      rw [Nat.cast_mul, hba, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_sum,
        Int.cast_sum]
      exact hreal
    exact Nat.cast_le.mp hnat

private theorem boundedVariance_one_side {ι : Type u₁} [Fintype ι] [Nonempty ι]
    {a b : ℝ} {d : ℕ} {u v : ι → ℝ}
    (hu : ∀ i, a ≤ u i ∧ u i ≤ b) (hv : ∀ i, a ≤ v i ∧ v i ≤ b) (huv : hammingDist u v ≤ d) :
    ∑ i, (u i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j) ^ 2 -
      ∑ i, (v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j) ^ 2 ≤ (d : ℝ) * (b - a) ^ 2 := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set μu : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j, u j
  set μv : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j
  have hmin : ∑ i, (u i - μu) ^ 2 ≤ ∑ i, (u i - μv) ^ 2 := by
    have hdiff : ∑ i, (u i - μv) ^ 2 - ∑ i, (u i - μu) ^ 2 =
        (Fintype.card ι : ℝ) * (μu - μv) ^ 2 := by
      have hsum_u : ∑ i, u i = (Fintype.card ι : ℝ) * μu := by
        dsimp only [μu]
        field_simp [hcard_pos.ne']
      rw [← Finset.sum_sub_distrib]
      have hexp : ∑ i : ι, ((u i - μv) ^ 2 - (u i - μu) ^ 2) =
          2 * (μu - μv) * (∑ i, u i) + (Fintype.card ι : ℝ) * (μv ^ 2 - μu ^ 2) := by
        have hpt : ∀ i : ι, (u i - μv) ^ 2 - (u i - μu) ^ 2 =
            2 * (μu - μv) * u i + (μv ^ 2 - μu ^ 2) := fun i => by ring
        simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      rw [hexp, hsum_u]
      ring
    nlinarith [sq_nonneg (μu - μv)]
  have hμv_mem : a ≤ μv ∧ μv ≤ b := by
    have hlo : (Fintype.card ι : ℝ) * a ≤ ∑ j, v j := by
      calc (Fintype.card ι : ℝ) * a = ∑ _j : ι, a := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ j, v j := Finset.sum_le_sum fun j _ => (hv j).1
    have hhi : ∑ j, v j ≤ (Fintype.card ι : ℝ) * b := by
      calc ∑ j, v j ≤ ∑ _j : ι, b := Finset.sum_le_sum fun j _ => (hv j).2
        _ = (Fintype.card ι : ℝ) * b := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [μv]
    exact ⟨(le_inv_mul_iff₀ hcard_pos).mpr (by linarith),
      (inv_mul_le_iff₀ hcard_pos).mpr (by linarith)⟩
  have hsub : ∑ i, ((u i - μv) ^ 2 - (v i - μv) ^ 2) =
      ∑ i ∈ Finset.univ.filter (fun i => u i ≠ v i), ((u i - μv) ^ 2 - (v i - μv) ^ 2) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, sub_self]).symm
  calc ∑ i, (u i - μu) ^ 2 - ∑ i, (v i - μv) ^ 2
      ≤ ∑ i, (u i - μv) ^ 2 - ∑ i, (v i - μv) ^ 2 := sub_le_sub_right hmin _
    _ = ∑ i ∈ Finset.univ.filter (fun i => u i ≠ v i), ((u i - μv) ^ 2 - (v i - μv) ^ 2) := by
        rw [← Finset.sum_sub_distrib, hsub]
    _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => u i ≠ v i), (b - a) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have hle : |u i - μv| ≤ b - a := abs_sub_le_iff.mpr
            ⟨by linarith [(hu i).2, hμv_mem.1], by linarith [hμv_mem.2, (hu i).1]⟩
          have hsq : (u i - μv) ^ 2 ≤ (b - a) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          nlinarith [sq_nonneg (v i - μv)]
    _ = (hammingDist u v : ℝ) * (b - a) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (d : ℝ) * (b - a) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr huv) (sq_nonneg _)

/-- Empirical sample variance `(1 / |ι|) ∑ i, (x i - mean x) ^ 2` on a clamped dataset
`{x : ι → ℝ | ∀ i, a ≤ x i ∧ x i ≤ b}` (`[Nonempty ι]`): maps `hammingMetric ι ℝ` distance `d` to
`absDistMetric` with stability `d * (b - a) ^ 2 / |ι|`. -/
@[expose] noncomputable def boundedVarianceTransformation (ι : Type u₁) [Fintype ι] [Nonempty ι]
    (a b : ℝ) :
    Transformation {x : ι → ℝ | ∀ i, a ≤ x i ∧ x i ≤ b} Set.univ
      (hammingMetric ι ℝ) absDistMetric where
  eval x := (Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := (d : ℝ) * (b - a) ^ 2 / Fintype.card ι
  stability d x y hx hy hxy := by
    change hammingDist x y ≤ d at hxy
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    change |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (x i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) ^ 2 -
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, (y i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, y j) ^ 2| ≤
      (d : ℝ) * (b - a) ^ 2 / Fintype.card ι
    rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hcard_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hcard_pos.le
    exact abs_le.mpr
      ⟨by linarith [boundedVariance_one_side hy hx (hammingDist_comm x y ▸ hxy)],
       boundedVariance_one_side hx hy hxy⟩

/-- Bounded real histogram sum `h ↦ ∑ v, (h v : ℝ) * f v` for `f : X → ℝ` bounded in `[a, b]`:
under add/remove `symmetricDistanceMetric X`, sensitivity is `d * max |a| |b|`. -/
@[expose] noncomputable def histogramRealSumTransformation (X : Type u₁) [Fintype X] (a b : ℝ)
    (f : X → ℝ) (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    Transformation Set.univ Set.univ (symmetricDistanceMetric X) absDistMetric where
  eval h := ∑ v : X, (h v : ℝ) * f v
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := (d : ℝ) * max |a| |b|
  stability d h₁ h₂ _ _ h12 := by
    have hbound : ∀ v : X, |f v| ≤ max |a| |b| := fun v =>
      abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (hf v).1),
        (hf v).2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have hnatDist : ∀ m n : ℕ, |(m : ℝ) - (n : ℝ)| = (Nat.dist m n : ℝ) := fun m n => by
      rcases le_total m n with h | h
      · rw [Nat.dist_eq_sub_of_le h, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),
          neg_sub, Nat.cast_sub h]
      · rw [Nat.dist_eq_sub_of_le_right h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),
          Nat.cast_sub h]
    change |∑ v : X, (h₁ v : ℝ) * f v - ∑ v : X, (h₂ v : ℝ) * f v| ≤ (d : ℝ) * max |a| |b|
    rw [← Finset.sum_sub_distrib]
    calc |∑ v : X, ((h₁ v : ℝ) * f v - (h₂ v : ℝ) * f v)|
        ≤ ∑ v : X, |(h₁ v : ℝ) * f v - (h₂ v : ℝ) * f v| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : X, (Nat.dist (h₁ v) (h₂ v) : ℝ) * |f v| :=
          Finset.sum_congr rfl fun v _ => by
            rw [← sub_mul, abs_mul, hnatDist]
      _ ≤ ∑ v : X, (Nat.dist (h₁ v) (h₂ v) : ℝ) * max |a| |b| :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hbound v) (Nat.cast_nonneg _)
      _ = (histogramL1Dist h₁ h₂ : ℝ) * max |a| |b| := by
          rw [← Finset.sum_mul, histogramL1Dist, Nat.cast_sum]
      _ ≤ (d : ℝ) * max |a| |b| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h12)
            (le_trans (abs_nonneg a) (le_max_left _ _))

/-- Bounded integer histogram sum `h ↦ ∑ v, (h v : ℤ) * f v` for `f : X → ℤ` bounded in `[a, b]`:
under add/remove `symmetricDistanceMetric X`, sensitivity is `d * max a.natAbs b.natAbs`
(contrasting with `d * (b - a).toNat` under row-replacement `hammingMetric`). -/
@[expose] def histogramIntSumTransformation (X : Type u₁) [Fintype X] (a b : ℤ)
    (f : X → ℤ) (hf : ∀ v, a ≤ f v ∧ f v ≤ b) :
    Transformation Set.univ Set.univ (symmetricDistanceMetric X) intAbsDistMetric where
  eval h := ∑ v : X, (h v : ℤ) * f v
  mapsTo _ _ := Set.mem_univ _
  stabilityMap d := d * max a.natAbs b.natAbs
  stability d h₁ h₂ _ _ h12 := by
    have hreal := (histogramRealSumTransformation X (a : ℝ) (b : ℝ) (fun v => (f v : ℝ))
      fun v => ⟨Int.cast_le.mpr (hf v).1, Int.cast_le.mpr (hf v).2⟩).stability
      (Set.mem_univ h₁) (Set.mem_univ h₂) h12
    have hcast :
        |∑ v : X, (h₁ v : ℝ) * (f v : ℝ) - ∑ v : X, (h₂ v : ℝ) * (f v : ℝ)| =
          (((∑ v : X, (h₁ v : ℤ) * f v - ∑ v : X, (h₂ v : ℤ) * f v).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      rfl
    have hmax : max |(a : ℝ)| |(b : ℝ)| = ((max a.natAbs b.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    change (∑ v : X, (h₁ v : ℤ) * f v - ∑ v : X, (h₂ v : ℤ) * f v).natAbs ≤
      d * max a.natAbs b.natAbs
    change |∑ v : X, (h₁ v : ℝ) * (f v : ℝ) - ∑ v : X, (h₂ v : ℝ) * (f v : ℝ)| ≤
      (d : ℝ) * max |(a : ℝ)| |(b : ℝ)| at hreal
    rw [hcast, hmax, ← Nat.cast_mul] at hreal
    exact Nat.cast_le.mp hreal

end TabularAggregations

section EndToEndMeasurements

/-- **Discrete Laplace base measurement:** adding `discreteLaplace t ht` noise (`t > 0`) to an
integer value is a pure-DP `Measurement` over `intAbsDistMetric` with `privacyMap d := d / t`. -/
@[expose] noncomputable def discreteLaplaceMeasurement (t : ℝ) (ht : 0 < t) :
    Measurement (β := ℤ) Set.univ intAbsDistMetric pureDPMeasure.toPrivacyMeasure where
  eval z := addNoise _root_.id (discreteLaplace t ht) z
  privacyMap d := (d : ℝ) / t
  privacy d x y _ _ hxy S := by
    have hdp : DifferentiallyPrivate (fun u v : ℤ => (u - v).natAbs ≤ d)
        (addNoise _root_.id (discreteLaplace t ht)) ((d : ℝ) / t) 0 :=
      DifferentiallyPrivate.addNoise (Δ := (d : ℝ))
        (fun u v huv => by
          change |(u : ℝ) - (v : ℝ)| ≤ (d : ℝ)
          rw [← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
          exact Nat.cast_le.mpr huv)
        fun z s hs => discreteLaplace_apply_le t ht z s hs
    simpa only [add_zero] using hdp hxy S

/-- **Discrete Gaussian base measurement:** adding centered `discreteGaussian σ hσ 0` noise
(`σ > 0`) to an integer value is a `zcdpMeasure` `Measurement` over `intAbsDistMetric` with
`privacyMap d := d ^ 2 / (2 * σ ^ 2)`. -/
@[expose] noncomputable def discreteGaussianMeasurement (σ : ℝ) (hσ : 0 < σ) :
    Measurement (β := ℤ) Set.univ intAbsDistMetric zcdpMeasure.toPrivacyMeasure where
  eval z := addNoise _root_.id (discreteGaussian σ hσ 0) z
  privacyMap d := (d : ℝ) ^ 2 / (2 * σ ^ 2)
  privacy d x y _ _ hxy := by
    refine ⟨by positivity, fun α hα => ?_⟩
    rw [addNoise_discreteGaussian _root_.id hσ x, addNoise_discreteGaussian _root_.id hσ y]
    refine (renyiDiv_discreteGaussian_int_le hσ hα x y).trans ?_
    have habs : |(x : ℝ) - (y : ℝ)| ≤ (d : ℝ) := by
      rw [← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact Nat.cast_le.mpr hxy
    have hsq : ((x : ℝ) - (y : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
    gcongr

/-- **Multivariate isotropic Discrete Gaussian base measurement:** adding independent
`discreteGaussian σ hσ 0` noise to each coordinate of `v : κ → ℤ` is a `zcdpMeasure`
`Measurement` over `(l2DistMetric κ).comap (fun v k => (v k : ℝ))` with
`privacyMap d := d ^ 2 / (2 * σ ^ 2)`. -/
@[expose] noncomputable def discreteGaussianVecMeasurement (κ : Type u₁) [Fintype κ]
    (σ : ℝ) (hσ : 0 < σ) :
    Measurement (β := κ → ℤ) Set.univ ((l2DistMetric κ).comap fun (v : κ → ℤ) k => (v k : ℝ))
      zcdpMeasure.toPrivacyMeasure where
  eval v := (Probability.PMF.piFintype fun _ : κ => discreteGaussian σ hσ 0).map
    fun y k => v k + y k
  privacyMap d := d ^ 2 / (2 * σ ^ 2)
  privacy d u v _ _ huv := by
    have hsq : ∑ k : κ, ((u k : ℝ) - (v k : ℝ)) ^ 2 ≤ d ^ 2 := by
      have hnn : 0 ≤ ∑ k : κ, ((u k : ℝ) - (v k : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle : Real.sqrt (∑ k : κ, ((u k : ℝ) - (v k : ℝ)) ^ 2) ≤ d := huv
      have hd0 : 0 ≤ d := (Real.sqrt_nonneg _).trans hle
      simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    have hz := zeroConcentratedDP_piFintype_discreteGaussian_isotropic
      (Adj := fun x y : κ → ℤ => ∑ k : κ, ((x k : ℝ) - y k) ^ 2 ≤ d ^ 2)
      (q := _root_.id) hσ fun _ _ h => h
    exact ⟨hz.nonneg, fun _ hα => hz.bound hsq hα⟩

/-- **End-to-end clamped integer sum with Discrete Laplace noise:** chains `clampTransformation`
(`Combinators.lean`), `clampedIntSumTransformation`, and `discreteLaplaceMeasurement`, achieving
pure DP with `privacyMap d := (d * (b - a).toNat : ℝ) / t` under `hammingMetric ι ℤ`. -/
@[expose] noncomputable def clampedIntSumLaplaceMeasurement (ι : Type u₁) [Fintype ι]
    (a b : ℤ) (hab : a ≤ b) (t : ℝ) (ht : 0 < t) :
    Measurement (β := ℤ) Set.univ (hammingMetric ι ℤ) pureDPMeasure.toPrivacyMeasure :=
  (discreteLaplaceMeasurement t ht).compTransformation
    ((clampedIntSumTransformation ι a b).comp (clampTransformation ι a b hab))

/-- **Finite-sample accuracy tail bound for `clampedIntSumLaplaceMeasurement`:** for any threshold
`r : ℝ` (including `r < 0`), the absolute error from the true clamped sum exceeds `r` with
probability at most `2 * exp (-r / t)`. -/
theorem clampedIntSumLaplaceMeasurement_accuracy {ι : Type u₁} [Fintype ι]
    (a b : ℤ) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) (x : ι → ℤ) (r : ℝ) :
    ((clampedIntSumLaplaceMeasurement ι a b hab t ht).eval x).toOuterMeasure
        {y : ℤ | r < |((y - ∑ i, max a (min b (x i)) : ℤ) : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-r / t)) := by
  rcases le_total 0 r with hr | hr
  · change (addNoise _root_.id (discreteLaplace t ht) (∑ i, max a (min b (x i)))).toOuterMeasure
        {y : ℤ | r < |((y - ∑ i, max a (min b (x i)) : ℤ) : ℝ)|} ≤ _
    rw [addNoise_eq_map, PMF.toOuterMeasure_map_apply]
    dsimp only [_root_.id]
    have hpre : ((∑ i, max a (min b (x i)) + ·) ⁻¹'
          {y : ℤ | r < |((y - ∑ i, max a (min b (x i)) : ℤ) : ℝ)|}) =
        {z : ℤ | r < |(z : ℝ)|} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, add_sub_cancel_left]
    rw [hpre]
    exact discreteLaplace_toOuterMeasure_lt_abs_le t ht hr
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr ?_)
    have hexp : 1 ≤ Real.exp (-r / t) := Real.one_le_exp (div_nonneg (neg_nonneg.mpr hr) ht.le)
    linarith

private theorem roundedScaledGaussian_accuracy {σ : ℝ} (hσ : 0 < σ) {n : ℝ} (hn : 0 < n)
    (S : ℝ) {r : ℝ} (hr : 1 ≤ n * r) :
    (((stochasticRound S).bind fun z => addNoise _root_.id (discreteGaussian σ hσ 0) z).map
        fun y : ℤ => (y : ℝ) / n).toOuterMeasure {y : ℝ | r ≤ |y - n⁻¹ * S|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n * r - 1) ^ 2 / (2 * σ ^ 2))) := by
  have hr' : 0 ≤ n * r - 1 := sub_nonneg.mpr hr
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_support (stochasticRound S) fun z hz => ?_
  have hround : |(z : ℝ) - S| < 1 := abs_sub_lt_one_of_mem_support_stochasticRound S hz
  have hsub : ((fun y : ℤ => (y : ℝ) / n) ⁻¹' {y : ℝ | r ≤ |y - n⁻¹ * S|}) ⊆
      {y : ℤ | n * r - 1 ≤ |((y - z : ℤ) : ℝ)|} := by
    intro y hy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
    have hmul : n * r ≤ |(y : ℝ) - S| := by
      have heq : |(y : ℝ) / n - n⁻¹ * S| = |(y : ℝ) - S| / n := by
        rw [show (y : ℝ) / n - n⁻¹ * S = ((y : ℝ) - S) / n by field_simp [hn.ne'],
          abs_div, abs_of_pos hn]
      rw [heq, le_div_iff₀ hn] at hy
      linarith
    have htri : |(y : ℝ) - S| ≤ |(y : ℝ) - (z : ℝ)| + |(z : ℝ) - S| := abs_sub_le _ _ _
    cast_linarith
  exact ((addNoise _root_.id (discreteGaussian σ hσ 0) z).toOuterMeasure.mono hsub).trans
    (addNoise_discreteGaussian_toOuterMeasure_abs_sub_le _root_.id hσ hr' z)

/-- **End-to-end clamped real empirical mean with stochastic rounding and Discrete Gaussian noise:**
chains `clampTransformation` (`Combinators.lean`), `clampedRealSumTransformation`,
`stochasticRoundTransformation` (via `Measurement.compRandTransformation`),
`discreteGaussianMeasurement`, and deterministic division by `|ι|` (`Measurement.postProcess`,
guarded by `[Nonempty ι]`), achieving `zcdpMeasure` with
`privacyMap d := (⌈(d : ℝ) * (b - a)⌉₊ : ℝ) ^ 2 / (2 * σ ^ 2)`. -/
@[expose, nolint unusedArguments] noncomputable def clampedRealMeanGaussianMeasurement
    (ι : Type u₁) [Fintype ι] [Nonempty ι] (a b : ℝ) (hab : a ≤ b) (σ : ℝ) (hσ : 0 < σ) :
    Measurement (β := ℝ) Set.univ (hammingMetric ι ℝ) zcdpMeasure.toPrivacyMeasure :=
  (((discreteGaussianMeasurement σ hσ).compRandTransformation stochasticRoundTransformation
      fun _ => (zero_add _).le).compTransformation
    ((clampedRealSumTransformation ι a b hab).comp (clampTransformation ι a b hab))).postProcess
    fun z : ℤ => (z : ℝ) / Fintype.card ι

/-- **Finite-sample accuracy tail bound for `clampedRealMeanGaussianMeasurement`:** for any
error tolerance `r` satisfying `1 ≤ |ι| * r`, the noisy mean deviates from the true clamped mean by
at least `r` with probability at most `2 * exp (-(|ι| * r - 1) ^ 2 / (2 * σ ^ 2))`. -/
theorem clampedRealMeanGaussianMeasurement_accuracy {ι : Type u₁} [Fintype ι] [Nonempty ι]
    (a b : ℝ) (hab : a ≤ b) {σ : ℝ} (hσ : 0 < σ) (x : ι → ℝ) {r : ℝ}
    (hr : 1 ≤ (Fintype.card ι : ℝ) * r) :
    ((clampedRealMeanGaussianMeasurement ι a b hab σ hσ).eval x).toOuterMeasure
        {y : ℝ | r ≤ |y - (Fintype.card ι : ℝ)⁻¹ * ∑ i, max a (min b (x i))|} ≤
      ENNReal.ofReal (2 * Real.exp (-((Fintype.card ι : ℝ) * r - 1) ^ 2 / (2 * σ ^ 2))) :=
  roundedScaledGaussian_accuracy hσ (Nat.cast_pos.mpr Fintype.card_pos)
    (∑ i, max a (min b (x i))) hr

/-- **End-to-end clamped empirical variance with scaling, stochastic rounding, and Discrete Gaussian
noise:** chains `clampTransformation` (`Combinators.lean`), `boundedVarianceTransformation`,
scaling by `|ι|` (avoiding integer truncation of sub-unit variances),
`stochasticRoundTransformation`, `discreteGaussianMeasurement`, and deterministic division by `|ι|`
(`Measurement.postProcess`), achieving `zcdpMeasure` with
`privacyMap d := (⌈(d : ℝ) * (b - a) ^ 2⌉₊ : ℝ) ^ 2 / (2 * σ ^ 2)`. -/
@[expose] noncomputable def boundedVarianceGaussianMeasurement (ι : Type u₁) [Fintype ι]
    [Nonempty ι] (a b : ℝ) (hab : a ≤ b) (σ : ℝ) (hσ : 0 < σ) :
    Measurement (β := ℝ) Set.univ (hammingMetric ι ℝ) zcdpMeasure.toPrivacyMeasure :=
  let scale : Transformation Set.univ Set.univ absDistMetric absDistMetric :=
    { eval := fun v => (Fintype.card ι : ℝ) * v
      mapsTo := fun _ _ => Set.mem_univ _
      stabilityMap := fun d => (Fintype.card ι : ℝ) * d
      stability := fun _ x y _ _ hxy => by
        change |(Fintype.card ι : ℝ) * x - (Fintype.card ι : ℝ) * y| ≤ (Fintype.card ι : ℝ) * _
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _) }
  ((((discreteGaussianMeasurement σ hσ).compRandTransformation stochasticRoundTransformation
      fun _ => (zero_add _).le).compTransformation
    (scale.comp ((boundedVarianceTransformation ι a b).comp
      (clampTransformation ι a b hab)))).relax
    (fun d => (⌈(d : ℝ) * (b - a) ^ 2⌉₊ : ℝ) ^ 2 / (2 * σ ^ 2)) fun d => by
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      change (⌈(Fintype.card ι : ℝ) * ((d : ℝ) * (b - a) ^ 2 / (Fintype.card ι : ℝ))⌉₊ : ℝ) ^ 2 /
          (2 * σ ^ 2) ≤ (⌈(d : ℝ) * (b - a) ^ 2⌉₊ : ℝ) ^ 2 / (2 * σ ^ 2)
      rw [mul_div_cancel₀ _ hcard]).postProcess fun z : ℤ => (z : ℝ) / Fintype.card ι

/-- **Finite-sample accuracy tail bound for `boundedVarianceGaussianMeasurement`:** for any
error tolerance `r` satisfying `1 ≤ |ι| * r`, the noisy variance deviates from the true clamped
empirical variance by at least `r` with probability at most
`2 * exp (-(|ι| * r - 1) ^ 2 / (2 * σ ^ 2))`. -/
theorem boundedVarianceGaussianMeasurement_accuracy {ι : Type u₁} [Fintype ι] [Nonempty ι]
    (a b : ℝ) (hab : a ≤ b) {σ : ℝ} (hσ : 0 < σ) (x : ι → ℝ) {r : ℝ}
    (hr : 1 ≤ (Fintype.card ι : ℝ) * r) :
    ((boundedVarianceGaussianMeasurement ι a b hab σ hσ).eval x).toOuterMeasure
        {y : ℝ | r ≤ |y - (boundedVarianceTransformation ι a b).eval
          ((clampTransformation ι a b hab).eval x)|} ≤
      ENNReal.ofReal (2 * Real.exp (-((Fintype.card ι : ℝ) * r - 1) ^ 2 / (2 * σ ^ 2))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set V : ℝ := (boundedVarianceTransformation ι a b).eval ((clampTransformation ι a b hab).eval x)
  have hV : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * V) = V :=
    inv_mul_cancel_left₀ hn.ne' V
  have hacc := roundedScaledGaussian_accuracy hσ hn ((Fintype.card ι : ℝ) * V) hr
  rw [hV] at hacc
  exact hacc

end EndToEndMeasurements

/-! ### Non-vacuous concrete witnesses -/

/-- Metric-cast witness: exercises all histogram/table/vector metric casts (including `.eval` and
`.stability`), `discreteGaussianVecMeasurement` over `l2DistMetric`, and
`ofPermInvariantTableSymmetric` halving `d = 2` to `1` on `Fin 2 → Bool`. -/
private example :
    let h₁ : Histogram Bool := fun b => if b then 2 else 0
    let h₂ : Histogram Bool := fun b => if b then 1 else 1
    let boolCount : Transformation Set.univ {x : Fin 2 → ℤ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
        (hammingMetric (Fin 2) Bool) (hammingMetric (Fin 2) ℤ) :=
      { eval := fun x i => if x i then 1 else 0
        mapsTo := fun x _ i => by
          by_cases h : x i = true
          · simp [h]
          · simp [h]
        stabilityMap := _root_.id
        stability := fun _ x y _ _ h =>
          (hammingDist_comp_le_hammingDist (f := fun (_ : Fin 2) (b : Bool) =>
            if b then (1 : ℤ) else 0) (x := x) (y := y)).trans h }
    let baseM := (discreteLaplaceMeasurement 2 (by norm_num)).compTransformation
      ((clampedIntSumTransformation (Fin 2) 0 1).comp boolCount)
    (changeOneHistogramMetric Bool).Close 1 h₁ h₂ ∧
      (symmetricDistanceMetric Bool).Close 2 h₁ h₂ ∧
      (changeOneToSymmetricTransformation Bool).stabilityMap 1 = 2 ∧
      (symmetricToChangeOneUnboundedTransformation Bool).stabilityMap 2 = 2 ∧
      (rowCountChangeOneTransformation (Fin 2) Bool).stabilityMap 1 = 1 ∧
      (l1ToL2Transformation (Fin 2)).stabilityMap 3 = 3 ∧
      (l2ToL1Transformation (Fin 2)).stabilityMap 2 = Real.sqrt 2 * 2 ∧
      (discreteGaussianVecMeasurement (Fin 2) 2 (by norm_num)).privacyMap 2 = 1 / 2 ∧
      (Measurement.ofPermInvariantTableSymmetric (M := baseM)
        (fun _ _ _ => Set.mem_univ _)
        (fun x σ _ => by
          change addNoise _root_.id (discreteLaplace 2 (by norm_num))
              (∑ i : Fin 2, if x (σ i) then (1 : ℤ) else 0) =
            addNoise _root_.id (discreteLaplace 2 (by norm_num))
              (∑ i : Fin 2, if x i then (1 : ℤ) else 0)
          rw [Equiv.sum_comp σ (fun i => if x i then (1 : ℤ) else 0)])).privacyMap 2 = 1 / 2 := by
  have hh1 : histogramWeight (fun b : Bool => if b then 2 else 0) = 2 := by decide
  have hh2 : histogramWeight (fun b : Bool => if b then 1 else 1) = 2 := by decide
  have hsym : (symmetricDistanceMetric Bool).Close 2
      (fun b : Bool => if b then 2 else 0) (fun b : Bool => if b then 1 else 1) := by
    change histogramL1Dist (fun b : Bool => if b then 2 else 0)
      (fun b : Bool => if b then 1 else 1) ≤ 2
    decide
  have hco := (symmetricToChangeOneTransformation Bool 2).stability hh1 hh2 hsym
  refine ⟨hco, hsym, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [l2ToL1Transformation, Fintype.card_fin, Nat.cast_ofNat]
  · change (2 : ℝ) ^ 2 / (2 * 2 ^ 2) = 1 / 2
    norm_num
  · change (((1 * (1 - 0 : ℤ).toNat : ℕ) : ℝ) / 2) = 1 / 2
    norm_num

/-- Fallible-combinator positive & falsification witness: exercises `FallibleTransformation.id`,
`.comp`, `.guard` (both true and false branches), `Measurement.liftExcept`, and
`Measurement.compFallible`, plus unguarded data-dependent errors violating both `(ε, 1 / 2)`-DP
and `ρ`-zCDP on adjacent `Fin 2 → ℤ` tables. -/
private example :
    let Ttrue : FallibleTransformation Set.univ {x : Fin 2 → ℤ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
        (hammingMetric (Fin 2) ℤ) (hammingMetric (Fin 2) ℤ) String :=
      (FallibleTransformation.id _ _ String).comp
        (FallibleTransformation.guard (0 ≤ (1 : ℤ)) "invalid bounds"
          (fun h => FallibleTransformation.ofTransformation String
            (clampTransformation (Fin 2) (0 : ℤ) 1 h))
          (fun d => d) (fun _ _ => le_rfl))
    let Tfalse : FallibleTransformation Set.univ Set.univ
        (hammingMetric (Fin 2) ℤ) (hammingMetric (Fin 2) ℤ) String :=
      FallibleTransformation.guard ((1 : ℤ) ≤ 0) "bad bounds"
        (fun _ => FallibleTransformation.id Set.univ (hammingMetric (Fin 2) ℤ) String)
        (fun d => d) (fun _ _ => le_rfl)
    let M0 := (discreteLaplaceMeasurement 2 (by norm_num)).compTransformation
      (clampedIntSumTransformation (Fin 2) 0 1)
    let Mlift := M0.liftExcept (E := String) (fun d => by
      simp only [M0, Measurement.compTransformation, discreteLaplaceMeasurement,
        clampedIntSumTransformation, Function.comp_apply, pureDPMeasure]
      positivity)
    let Mcomp := M0.compFallible Ttrue (fun d => by
      simp only [M0, Ttrue, FallibleTransformation.comp, FallibleTransformation.id,
        FallibleTransformation.guard, Measurement.compTransformation, discreteLaplaceMeasurement,
        clampedIntSumTransformation, Function.comp_apply, _root_.id, pureDPMeasure]
      positivity)
    let bad : (Fin 2 → ℤ) → Except String ℤ := fun x =>
      if x 0 = 0 then .error "zero" else .ok (x 0)
    Tfalse.eval (fun _ => 0) = .error "bad bounds" ∧
      Mlift.privacyMap 1 = 1 / 2 ∧
      Mcomp.privacyMap 1 = 1 / 2 ∧
      (∀ ε : ℝ, ¬ DifferentiallyPrivate (HammingAdjacent (ι := Fin 2) (X := ℤ))
        (failClosed bad (discreteLaplaceMeasurement 2 (by norm_num)).eval) ε
        (ENNReal.ofReal (1 / 2))) ∧
      (∀ ρ : ℝ, ¬ ZeroConcentratedDP (HammingAdjacent (ι := Fin 2) (X := ℤ))
        (failClosed bad (discreteLaplaceMeasurement 2 (by norm_num)).eval) ρ) := by
  have hadj : HammingAdjacent (fun _ : Fin 2 => (0 : ℤ))
      (fun i : Fin 2 => if i = 0 then 1 else 0) := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  have hne : (if (if (0 : Fin 2) = 0 then (1 : ℤ) else 0) = 0 then Except.error "zero"
      else Except.ok (if (0 : Fin 2) = 0 then (1 : ℤ) else 0)) ≠ Except.error "zero" := by
    simp
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change ((1 * (1 - 0 : ℤ).toNat : ℕ) : ℝ) / 2 = 1 / 2
    norm_num
  · change ((1 * (1 - 0 : ℤ).toNat : ℕ) : ℝ) / 2 = 1 / 2
    norm_num
  · intro ε
    have hlt : ENNReal.ofReal ((1 : ℝ) / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_differentiallyPrivate_failClosed_of_dataDependentError
      (f := fun x : Fin 2 → ℤ => if x 0 = 0 then .error "zero" else .ok (x 0))
      (M := (discreteLaplaceMeasurement 2 (by norm_num)).eval)
      hadj rfl hne ε hlt
  · intro ρ
    exact not_zeroConcentratedDP_failClosed_of_dataDependentError
      (f := fun x : Fin 2 → ℤ => if x 0 = 0 then .error "zero" else .ok (x 0))
      (M := (discreteLaplaceMeasurement 2 (by norm_num)).eval)
      hadj rfl hne ρ

/-- Randomized-coupling witness: exercises `RandTransformation.ofTransformation`, `.comp`,
`stochasticRoundTransformation` chained into pure DP and zCDP, and a genuinely non-vacuous
`η = 1 / 2 > 0` approximate-coupling instance where `(0, 1 / 2)`-DP holds while `(0, 0)`-DP
fails. -/
private example :
    let Rcomp := stochasticRoundTransformation.comp
      (RandTransformation.ofTransformation
        (histogramRealSumTransformation Bool (-1) 2 (fun b => if b then 2 else -1)
          (fun b => by cases b <;> norm_num)))
    let half : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    let p : PMF ℤ := PMF.pure 0
    let q : PMF ℤ := Probability.PMF.mix half (PMF.pure 0) (PMF.pure 1)
    (∑' z : ℤ, (stochasticRound (3 / 2) z).toReal * (z : ℝ)) = 3 / 2 ∧
      ((discreteGaussianMeasurement 2 (by norm_num)).compRandTransformation Rcomp
        fun _ => (zero_add _).le).privacyMap 1 = 1 / 2 ∧
      ((discreteLaplaceMeasurement 2 (by norm_num)).compRandTransformation
        stochasticRoundTransformation fun _ => (zero_add _).le).privacyMap (3 / 2) = 1 ∧
      approxDPMeasure.Close (0, ENNReal.ofReal (1 / 2)) (p.bind PMF.pure) (q.bind PMF.pure) ∧
      ¬ approxDPMeasure.Close (0, 0) (p.bind PMF.pure) (q.bind PMF.pure) := by
  let half : Set.Icc (0 : ℝ) 1 := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let γ : PMF (ℤ × ℤ) :=
    Probability.PMF.mix half (PMF.pure ((0 : ℤ), (0 : ℤ))) (PMF.pure ((0 : ℤ), (1 : ℤ)))
  have hcoup : Probability.PMF.IsCoupling γ (PMF.pure 0)
      (Probability.PMF.mix half (PMF.pure 0) (PMF.pure 1)) := by
    refine ⟨?_, ?_⟩
    · rw [Probability.PMF.mix_map, PMF.pure_map, PMF.pure_map, Probability.PMF.mix_self]
    · rw [Probability.PMF.mix_map, PMF.pure_map, PMF.pure_map]
  have hbad : γ.toOuterMeasure ({((0 : ℤ), (0 : ℤ))} : Set (ℤ × ℤ))ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [Probability.PMF.toOuterMeasure_mix]
    have h1 : (PMF.pure ((0 : ℤ), (0 : ℤ))).toOuterMeasure ({(0, 0)} : Set (ℤ × ℤ))ᶜ = 0 := by
      simp
    have h2 : (PMF.pure ((0 : ℤ), (1 : ℤ))).toOuterMeasure ({(0, 0)} : Set (ℤ × ℤ))ᶜ = 1 := by
      simp
    rw [h1, h2, mul_zero, zero_add, mul_one]
    have hsub : (1 : ℝ) - (half : ℝ) = 1 / 2 := by
      dsimp only [half]
      norm_num
    rw [hsub]
  refine ⟨stochasticRound_expect (3 / 2), ?_, ?_, ?_, ?_⟩
  · simp only [Measurement.compRandTransformation, discreteGaussianMeasurement,
      RandTransformation.comp, stochasticRoundTransformation, RandTransformation.ofTransformation,
      histogramRealSumTransformation, Function.comp_apply, Nat.cast_one]
    have hmax : (1 : ℝ) * max |(-1 : ℝ)| |(2 : ℝ)| = 2 := by norm_num
    have hceil : ⌈(1 : ℝ) * max |(-1 : ℝ)| |(2 : ℝ)|⌉₊ = 2 := by
      rw [hmax, Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
    norm_num
  · have hceil : ⌈(3 : ℝ) / 2⌉₊ = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    change (⌈(3 : ℝ) / 2⌉₊ : ℝ) / 2 = 1
    rw [hceil]
    norm_num
  · have h := approxDP_bind_of_approxCoupling (ε := 0) (δ := 0) (η := ENNReal.ofReal (1 / 2))
      (K := PMF.pure) (L := PMF.pure) hcoup {((0 : ℤ), (0 : ℤ))} hbad fun uv huv => by
        rcases huv.1 with rfl
        exact approxDPMeasure.close_self (PMF.pure 0)
    simpa only [zero_add] using h
  · intro h0
    have hS := h0 {(0 : ℤ)}
    simp only [PMF.bind_pure, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero,
      Probability.PMF.toOuterMeasure_mix] at hS
    have hp0 : (PMF.pure (0 : ℤ)).toOuterMeasure {0} = 1 := by simp
    have hp1 : (PMF.pure (1 : ℤ)).toOuterMeasure {0} = 0 := by simp
    rw [hp0, hp1, mul_one, mul_zero, add_zero] at hS
    have hlt : ENNReal.ofReal (half : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by
        dsimp only [half]
        norm_num)
    exact not_le_of_gt hlt hS

/-- End-to-end clamped tabular witness: exercises direct `.compTransformation` chaining of
`histogramIntSumTransformation` and `clampedIntSumTransformation` with Discrete Laplace and
Discrete Gaussian noise, plus non-vacuous strictly `< 1` finite-sample accuracy tails for
`clampedIntSumLaplaceMeasurement`, `clampedRealMeanGaussianMeasurement`, and
`boundedVarianceGaussianMeasurement` on `Fin 2`. -/
private example :
    ((discreteLaplaceMeasurement 2 (by norm_num)).compTransformation
        (histogramIntSumTransformation Bool (-1) 2 (fun b => if b then 2 else -1)
          (fun b => by cases b <;> norm_num))).privacyMap 1 = 1 ∧
      ((discreteGaussianMeasurement 2 (by norm_num)).compTransformation
        (histogramIntSumTransformation Bool (-1) 2 (fun b => if b then 2 else -1)
          (fun b => by cases b <;> norm_num))).privacyMap 1 = 1 / 2 ∧
      ((discreteGaussianMeasurement 2 (by norm_num)).compTransformation
        ((clampedIntSumTransformation (Fin 2) 0 1).comp
          (clampTransformation (Fin 2) (0 : ℤ) 1 (by norm_num)))).privacyMap 1 = 1 / 8 ∧
      (boundedVarianceGaussianMeasurement (Fin 2) 0 1 (by norm_num) 1 (by norm_num)).privacyMap 1 =
        1 / 2 ∧
      ((clampedIntSumLaplaceMeasurement (Fin 2) 0 1 (by norm_num) 1 (by norm_num)).eval
          (fun _ => 0)).toOuterMeasure
          {y : ℤ | 2 < |((y - ∑ i : Fin 2, max 0 (min 1 (0 : ℤ)) : ℤ) : ℝ)|} < 1 ∧
      ((clampedRealMeanGaussianMeasurement (Fin 2) 0 1 (by norm_num) 1 (by norm_num)).eval
          (fun _ => 0)).toOuterMeasure
          {y : ℝ | (3 : ℝ) / 2 ≤ |y - (Fintype.card (Fin 2) : ℝ)⁻¹ *
            ∑ i : Fin 2, max 0 (min 1 (0 : ℝ))|} < 1 ∧
      ((boundedVarianceGaussianMeasurement (Fin 2) 0 2 (by norm_num) 1 (by norm_num)).eval
          (fun _ => 0)).toOuterMeasure
          {y : ℝ | (3 : ℝ) / 2 ≤ |y -
            (boundedVarianceTransformation (Fin 2) 0 2).eval
              ((clampTransformation (Fin 2) (0 : ℝ) 2 (by norm_num)).eval (fun _ => 0))|} < 1 := by
  have hexp : 2 * Real.exp (-2) < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have h1le : (1 : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) * (3 / 2) := by
    simp only [Fintype.card_fin]
    norm_num
  have hneg2 : -((Fintype.card (Fin 2) : ℝ) * (3 / 2) - 1) ^ 2 / (2 * 1 ^ 2) = -2 := by
    simp only [Fintype.card_fin]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((1 * max (-1 : ℤ).natAbs (2 : ℤ).natAbs : ℕ) : ℝ) / 2 = 1
    norm_num
  · change ((1 * max (-1 : ℤ).natAbs (2 : ℤ).natAbs : ℕ) : ℝ) ^ 2 / (2 * 2 ^ 2) = 1 / 2
    norm_num
  · change ((1 * (1 - 0 : ℤ).toNat : ℕ) : ℝ) ^ 2 / (2 * 2 ^ 2) = 1 / 8
    norm_num
  · change (⌈((1 : ℕ) : ℝ) * (1 - 0) ^ 2⌉₊ : ℝ) ^ 2 / (2 * 1 ^ 2) = 1 / 2
    have hceil : ⌈((1 : ℕ) : ℝ) * (1 - 0) ^ 2⌉₊ = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      norm_num
    rw [hceil]
    norm_num
  · refine (clampedIntSumLaplaceMeasurement_accuracy 0 1 (by norm_num) (by norm_num) _ 2).trans_lt
      ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by
      have hdiv : -(2 : ℝ) / 1 = -2 := by norm_num
      rwa [hdiv])
  · refine (clampedRealMeanGaussianMeasurement_accuracy 0 1 (by norm_num) (by norm_num) _
      h1le).trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by rwa [hneg2])
  · refine (boundedVarianceGaussianMeasurement_accuracy 0 2 (by norm_num) (by norm_num) _
      h1le).trans_lt ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by rwa [hneg2])

end Cslib.Privacy
