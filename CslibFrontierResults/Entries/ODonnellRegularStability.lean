/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularStability

/-!
# Collected results: noise stability of regular linear thresholds
-/

register_result "odonnell-regular-threshold-noise-stability" where
  title := "Regular homogeneous linear thresholds obey the Gaussian arcsine law up to linear error"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 5.17",
      locator := "arXiv:2105.10386v1, §5.2, printed p. 121" }
  ]
  theorems := [Cslib.BitString.abs_noiseStability_signRound_sub_arcsin_le]
  review := .agentReviewed
  reviewNote := "Non-author AI source check by reg517_source (Codex) against O’Donnell, \
    arXiv:2105.10386v1, pp. 26, 53, 113–114, 120–121 and 138, PDF SHA-256 \
    624b33577351086b7d8140d288af81ea9d60150ee1e56c5645060a45b4c9acb6. \
    Checked correlated inputs, both signs of ρ and the Gaussian comparison. \
    The bound includes the unbiased case and allows ties rounded to +1."
  scope := "For real weights of squared norm one with |aᵢ| ≤ ε, the stability of the sign \
    of their linear form differs from (2/π) arcsin ρ by at most 1592ε/√(1−ρ²) for |ρ| < 1. \
    Zero rounds to +1. This includes the unbiased case and also allows nonzero mean. \
    Conditioning on a random mask reduces the proof to two univariate comparisons. \
    The multivariate Berry–Esseen argument in Exercise 5.33 is separate."
