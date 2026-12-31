/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.DeterministicEstimation

/-!
# Collected results: deterministic polynomial-time Fourier and bucket-weight estimation
-/

register_result "odonnell-deterministic-fourier-coeff-estimation" where
  title := "Deterministic poly(n, L, 1/ε) estimation of a Fourier coefficient"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 6.40",
      locator := "arXiv:2105.10386v1, §6.4, printed p. 157" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.detCoeffQueries_polyTime,
    Cslib.MachineLearning.UniformLearning.detCoeffQueries_length_le,
    Cslib.MachineLearning.UniformLearning.detCoeffTally_polyTime,
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detCoeffOracle,
    Cslib.MachineLearning.UniformLearning.detCoeffOracle_accuracy
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.run_detCoeffOracle
  ]
  scope := "Combines the uniform deterministic polynomial-time AGHP small-bias generator \
    poweringMasks with exact rational aggregation detCoeffTally to form the zero-coin oracle \
    algorithm detCoeffOracle. Certifies uniform deterministic multi-tape TM polynomial time for \
    both query generation (detCoeffQueries_polyTime, at most 4 (n s r + 1)^2 queries) and \
    aggregation (detCoeffTally_polyTime), uniform polynomial oracle runtime in unary \
    (n, s, r, cap) and mask U (isOraclePPTOn_detCoeffOracle; input length O(n + L + 1/ε + cap + 1) \
    at s = ⌈L⌉₊, r = ⌈1/ε⌉₊, hence poly(n, L, 1/ε) when replies have poly(n, L, 1/ε) bit length), \
    and deterministic pure-output accuracy within ε of f̂(U) for any rational-valued \
    f : BitString n → ℚ with ‖f̂‖₁ ≤ L and replies of bit length at most cap \
    (run_detCoeffOracle, detCoeffOracle_accuracy)."

register_result "odonnell-deterministic-bucket-weight-estimation" where
  title := "Deterministic poly(n, L, 1/ε) estimation of a Fourier bucket weight"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 6.41",
      locator := "arXiv:2105.10386v1, §6.4, printed p. 158" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.detBucketSample_polyTime,
    Cslib.MachineLearning.UniformLearning.detBucketSample_length_le,
    Cslib.MachineLearning.UniformLearning.detBucketTally_polyTime,
    Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detBucketOracle,
    Cslib.MachineLearning.UniformLearning.detBucketOracle_accuracy
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.run_detBucketOracle
  ]
  scope := "Combines detBucketSample n s r = poweringMasks n ((2 s + s^2) r) with \
    BucketCounter.splice and exact integer-squared aggregation detBucketTally (reusing \
    coefficientTally) to form the zero-coin oracle algorithm detBucketOracle. Certifies uniform \
    deterministic multi-tape TM polynomial time for both sample-space generation \
    (detBucketSample_polyTime, at most 4 (n (2 s + s^2) r + 1)^2 points per factor, so at most its \
    square queries) and aggregation (detBucketTally_polyTime), uniform polynomial oracle runtime \
    in unary (n, s, r) and masks (J, S) (isOraclePPTOn_detBucketOracle; input length \
    O(n + L + 1/ε + 1) at s = ⌈L⌉₊, r = ⌈1/ε⌉₊), and deterministic pure-output accuracy within ε \
    of W^{S | J̄}[f] for any Boolean function f : BooleanFunction n with ‖f̂‖₁ ≤ L and any \
    J, S : Finset (Fin n) (run_detBucketOracle, detBucketOracle_accuracy)."
