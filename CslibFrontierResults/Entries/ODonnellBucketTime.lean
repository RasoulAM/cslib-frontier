/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketTime

/-!
# Collected results: estimating a Fourier bucket by queries
-/

register_result "odonnell-bucket-time" where
  title := "Confidence-sensitive query estimation of a Fourier bucket weight"
  topic := "statistical learning"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.40",
      locator := "arXiv:2105.10386v1, §3.5, printed p. 84" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.estimate_time_le,
    Cslib.MachineLearning.UniformLearning.BucketCounter.estimate_failure_le
  ]
  corollaries := [
    Cslib.MachineLearning.UniformLearning.BucketCounter.time_estimate,
    Cslib.MachineLearning.UniformLearning.BucketCounter.width_le,
    Cslib.MachineLearning.UniformLearning.BucketCounter.failure_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, Section 3.5, Proposition 3.40, printed p. 84): native oracle machine \
    BucketCounter.estimate matches the accuracy (< eps with probability >= 1 - delta) and poly(n, \
    1/eps) * log(1/delta) running time using internal uniform triple sampling with exhaustive \
    fallback at 2^(3n), with the complement mask convention (in BucketTime.lean) and numerator \
    encoding (in scope) cleanly documented. Pinned source: arXiv:2105.10386v1 (May 2021), \
    https://arxiv.org/pdf/2105.10386v1.pdf (419 pp., SHA-256 624b33577351086b)."
  scope := "From two masks, unary ⌈1/ε⌉ and binary ⌈log(2/δ)⌉, the oracle machine computes \
    its own budget. It switches to exhaustive enumeration at the size of the triple space. \
    The returned negative tally and round count encode an estimate with error below ε except \
    with probability at most δ for all positive ε and δ. The clock, including preparation, \
    is poly(n,1/ε) log(1/δ) for δ ≤ 1/2."
