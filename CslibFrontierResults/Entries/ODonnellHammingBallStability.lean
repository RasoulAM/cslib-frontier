/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallStability

/-!
# Collected results: limiting noise stability of Hamming balls
-/

register_result "odonnell-hamming-ball-stability" where
  title := "Noise stability of Hamming balls tends to a Gaussian quadrant probability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.32",
      locator := "arXiv:2105.10386v1, §5.6, p. 138, using Proposition 5.25, p. 125" }
  ]
  theorems := [Cslib.BitString.tendstoUniformlyOn_noiseStability_hammingBall]
  corollaries := [Cslib.ForMathlib.ProbabilityTheory.gaussianQuadrant_one_sub_cdf]
  scope := "Uniformly in real t and −1 ≤ ρ ≤ 1, the ρ-noise stability of the 0/1 \
    indicator of (√n)⁻¹ Σᵢ xᵢ > t on the uniform sign cube converges to Λρ(μ, μ) \
    with μ = 1 − Φ(t). This equals the probability that both ρ-correlated standard \
    Gaussians exceed t. The lower-tail identity at α = Φ(t) is the existing \
    ProbabilityTheory.gaussianQuadrant_cdf_cdf at equal thresholds."

register_result "uniform-regular-halfspace-stability" where
  title := "Gaussian noise stability comparison uniform in correlation and threshold"
  topic := "analysis of Boolean functions"
  original := true
  sources := []
  theorems := [Cslib.BitString.abs_noiseStability_strictHalfspace_sub_gaussianQuadrant_le]
  scope := "For a real unit vector with entries of magnitude at most ε, the 0/1 indicator \
    that its linear form on uniform signs exceeds t has noise stability within 48√ε \
    of Λρ(1−Φ(t), 1−Φ(t)) for every real t and |ρ| ≤ 1. This gives a uniform error \
    bound of 48/n^(1/4) for the Hamming balls of [ODonnell2014], Exercise 5.32, for n ≥ 1."
