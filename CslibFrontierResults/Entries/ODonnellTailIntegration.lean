/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.Rademacher.TailIntegration

/-!
# Collected results: tail integration for regular linear forms
-/

register_result "odonnell-tail-integral-regular-linear-form" where
  title := "Integrating Berry–Esseen bounds for Rademacher first absolute moments"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.31(b–d)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 137, with Theorem 5.16 on p. 119" }
  ]
  theorems := [
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_integral_le,
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_log,
    Cslib.BitString.abs_expect_abs_sum_mul_signVal_sub_sqrt_le_of_nonuniform
  ]
  review := .recorded
  scope := "For independent uniform signs with real weights of squared norm one and magnitudes \
    at most ε, the difference of first absolute moments from the standard Gaussian is at most \
    2(30εT + exp(−T²/2)) for T ≥ 0. This gives 2(30√2 + 1)ε√(log(1/ε)) for ε ≤ exp(−1). \
    Part (d) deduces error at most 8Cε assuming the given nonuniform CDF error bound \
    C Σ |aᵢ|³/(1 + |t|³) on t ≥ 0. The nonuniform theorem itself is not proved here. \
    An inline example checks both tails in (a) using existing concentration bounds."
