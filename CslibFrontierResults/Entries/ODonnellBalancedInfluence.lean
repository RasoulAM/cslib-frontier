/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.BalancedInfluence

/-!
# Collected results: exact balance and transitive symmetry
-/

register_result "odonnell-balanced-tribes" where
  title := "Exactly unbiased functions with small influences at every Tribes length"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.7",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 108, using Definition 4.11 on p. 96" }
  ]
  theorems := [
    Cslib.BitString.exists_expect_eq_zero_influence_le_of_tribes
  ]
  scope := "For every w ≥ 1 and n = tribesSize w times w, a Boolean function on n bits has \
    sign mean exactly zero and each influence at most twice that of Tribes. For w ≥ 2 each \
    influence is at most 12 ln(n)/n. The construction enlarges the truth set of Tribes."

register_result "odonnell-transitive-total-influence" where
  title := "Transitive symmetry forces a logarithmic lower bound on total influence"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.16",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 109" }
  ]
  theorems := [
    Cslib.BitString.expect_sub_expect_sq_mul_log_card_div_le_totalInfluence
  ]
  scope := "On any nonempty finite coordinate set of size n, a Boolean function whose \
    automorphism group acts transitively has total influence at least Var[f] ln(n)/4, \
    reading its values as signs under the uniform measure."
