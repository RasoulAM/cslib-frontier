/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.LinearThresholdInfluence

/-!
# Collected results: mean and influences of linear threshold functions
-/

register_result "odonnell-ltf-mean" where
  title := "Constant term and mean of a linear threshold function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.2",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 134, with §5.1, pp. 113–114" }
  ]
  theorems := [
    Cslib.BitString.expect_eq_zero_of_linear_threshold,
    Cslib.BitString.expect_nonneg_of_affine_threshold,
    Cslib.BitString.exists_negative_constant_balanced_threshold,
    Cslib.BitString.IsPTF.exists_linear_threshold_of_expect_eq_zero
  ]
  scope := "Under the strict representation convention on p. 114, zero constant term implies \
    mean zero. A nonnegative constant term implies nonnegative mean even allowing ties to \
    round to +1. A dictator with constant term −1/2 disproves the converse. Every unbiased \
    linear threshold function admits a strict representation with zero constant term."

register_result "odonnell-ltf-influence-order" where
  title := "Absolute weights order the influences of a linear threshold function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.3",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 134" }
  ]
  theorems := [Cslib.BitString.influence_le_of_abs_weight_le]
  scope := "For any two coordinates of an affine threshold with ties rounded to +1, the \
    coordinate with larger absolute weight has at least as much influence. Equal absolute \
    weights give equal influences."

register_result "odonnell-unbiased-ltf-influence" where
  title := "A large influence in every unbiased linear threshold function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.6",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 134" }
  ]
  theorems := [Cslib.BitString.IsPTF.exists_le_influence_of_expect_eq_zero]
  scope := "Every unbiased linear threshold function on n bits has a coordinate of \
    influence at least 1/√(2n)."
