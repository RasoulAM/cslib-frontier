/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateCorrelation

/-!
# Collected results: correlation distillation
-/

register_result "odonnell-coordinate-correlation" where
  title := "Coordinate correlation and the optimal common singleton coefficient"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.7(a–b)",
      locator := "arXiv:2105.10386v1, §5.6, printed pp. 134–135" }
  ]
  theorems := [Cslib.BitString.sum_pair_weight_mul_signVal_mul_signVal,
    Cslib.BitString.fourierCoeff_singleton_le_majority_of_eq]
  scope := "For independent fair bit pairs with correlations ρᵢ in [−1,1], the one-round \
    expectation E[f(a)bᵢ] in signs is f̂(i)ρᵢ. The product-mass identity extends algebraically \
    to all real parameters. Among Boolean messages with equal singleton coefficients, \
    the common value is maximal exactly for majority rules. On tied inputs any \
    choice consistent with equal singleton coefficients is allowed. No bound on \
    estimation error or the number of rounds is claimed."
