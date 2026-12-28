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
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.6 Exercise 4.7 p. 108 and §4.2 Definition 4.11 p. \
    96): tribesSize w matches Definition 4.11 exactly, and \
    exists_expect_eq_zero_influence_le_of_tribes gives an unbiased extension with influence <= 2 * \
    Inf_i[Tribes] for all w >= 1 and <= 12 * ln(n)/n for w >= 2."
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
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (2014), arXiv:2105.10386v1, SHA-256 624b3357, §4.6, printed p. 109, Exercise 4.16: verified \
    expect_sub_expect_sq_mul_log_card_div_le_totalInfluence proves I[f] >= Var[f] * ln(n) / 4 from \
    KKL and transitive symmetry on any nonempty finite cube."
  scope := "On any nonempty finite coordinate set of size n, a Boolean function whose \
    automorphism group acts transitively has total influence at least Var[f] ln(n)/4, \
    reading its values as signs under the uniform measure."
