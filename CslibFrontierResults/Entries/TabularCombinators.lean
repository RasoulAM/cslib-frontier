/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.TabularCombinators

/-!
# Collected results: OpenDP metric-cast, fallible, coupling, and tabular combinators
-/

register_result "opendp-tabular-fallible-combinators" where
  title := "OpenDP metric-cast bridges, fallible and randomized coupling combinators, and \
    clamped tabular sum/mean/variance measurements"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.not_differentiallyPrivate_failClosed_of_dataDependentError,
    Cslib.Privacy.not_zeroConcentratedDP_failClosed_of_dataDependentError,
    Cslib.Privacy.ComposablePrivacyMeasure.bind_of_coupling,
    Cslib.Privacy.approxDP_bind_of_approxCoupling,
    Cslib.Privacy.stochasticRound_expect,
    Cslib.Privacy.abs_sub_lt_one_of_mem_support_stochasticRound,
    Cslib.Privacy.stochasticRound_coupling,
    Cslib.Privacy.clampedIntSumLaplaceMeasurement_accuracy,
    Cslib.Privacy.clampedRealMeanGaussianMeasurement_accuracy,
    Cslib.Privacy.boundedVarianceGaussianMeasurement_accuracy
  ]
  corollaries := [
    Cslib.Privacy.stochasticRound_apply_floor,
    Cslib.Privacy.stochasticRound_apply_floor_add_one,
    Cslib.Privacy.stochasticRound_support_subset
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point audit by \
    tholop-source-opendp-tabular-combinators at commit \
    db069f7d3b35a356192bedfc0e25b883c8a1e46f (meaning hash 6827d35803d8c19c; \
    https://github.com/cslib-community/cslib-frontier/pull/24300; not human review): \
    6/6 SOURCE PASS for library-original entry (original := true, sources := []), \
    verifying polymorphic Combinators.clampTransformation, all opened metric-cast, \
    fallible, coupling, stochastic-rounding, and tabular definitions (including \
    [Nonempty ι]-guarded clampedRealMeanGaussianMeasurement and |ι|-scaled \
    boundedVarianceGaussianMeasurement), all 10 registered theorems and 3 corollaries, \
    standard-3 axioms [propext, Classical.choice, Quot.sound], scope disclosures, and \
    all 4 inline concrete non-vacuous witnesses."
  scope := "Library-original Lean formalization extending Cslib.Privacy.Combinators with four \
    OpenDP-style components over exact discrete PMF laws and exact ℤ/ℝ arithmetic: (1) dataset \
    and numeric metric-cast bridges (DataMetric.comap, changeOneHistogramMetric, \
    tableSymmetricMetric, intAbsDistMetric, l1DistMetric, l2DistMetric; 2×, fixed-weight d/2, \
    unbounded 1×, rowCount 1×, ℓ₁→ℓ₂ 1×, and Cauchy-Schwarz ℓ₂→ℓ₁ √|κ| stability-tracked casts; \
    plus exact d/2 symmetric-distance transfer for permutation-invariant table measurements via \
    optimal row matching); (2) fallible Except E β transformations (exceptMetric, \
    FallibleTransformation, failClosed, Measurement.liftExcept, Measurement.compFallible) \
    preserving any ComposablePrivacyMeasure when errors are data-independent, alongside \
    impossibility theorems proving unguarded data-dependent errors \
    (f x = .error e, f y ≠ .error e) destroy (ε, δ)-DP for all δ < 1 and ρ-zCDP for all ρ; \
    (3) randomized coupling-stable transformations (couplingMetric over \
    Probability.PMF.IsCoupling, RandTransformation, measure-polymorphic \
    ComposablePrivacyMeasure.bind_of_coupling and Measurement.compRandTransformation covering \
    pure DP, (ε, δ)-DP, RDP, and zCDP, plus approximate (G, η)-coupling transfer \
    approxDP_bind_of_approxCoupling and unbiased stochastic rounding stochasticRound with ⌈d⌉₊ \
    monotone coupling); and (4) clamped tabular sum, bounded empirical variance \
    (d·(b-a)²/|ι|), and add/remove histogram sum (d·max|a||b|) transformations composed \
    with DiscreteLaplace (pure DP) and univariate/multivariate DiscreteGaussian \
    (ρ-zCDP) measurements, including end-to-end clamped sum, clamped mean, and scaled \
    clamped variance measurements with explicit finite-sample accuracy tail bounds. Does not \
    model IEEE-754 floating-point arithmetic, finite-bit sampler implementations, continuous \
    Measure mechanisms, or side-channel exceptions."
