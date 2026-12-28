/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DNF.Influence

/-!
# Collected results: total influence of DNF formulas
-/

register_result "odonnell-dnf-influence-width" where
  title := "Fourier concentration from minimum DNF width"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Corollary 4.8",
      locator := "arXiv:2105.10386v1, §4.1, printed p. 95" }
  ]
  theorems := [
    Cslib.BitString.totalInfluence_le_two_mul_minWidth,
    Cslib.BitString.sum_fourierCoeff_sq_le_of_minWidth
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.1 Corollary 4.8 and Proposition 4.7, p. 95): \
    totalInfluence_le_two_mul_minWidth and sum_fourierCoeff_sq_le_of_minWidth establish I[f] <= \
    2*minWidth and eps-concentration up to 2*w/eps exactly."
  scope := "By Proposition 4.7 the total influence of any n-bit Boolean function is at most twice \
    its minimum DNF width. For every width bound w and ε > 0, the Fourier weight on sets \
    of cardinality strictly above the floor of 2w/ε is at most ε."

register_result "odonnell-dnf-influence-size" where
  title := "Logarithmic influence bound for small DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 4.20",
      locator := "arXiv:2105.10386v1, §4.3, printed pp. 99–100" }
  ]
  theorems := [Cslib.BitString.totalInfluence_le_two_mul_logb_minSize]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.3 Theorem 4.20, pp. 99-100): \
    totalInfluence_le_two_mul_logb_minSize proves I[f] <= 2 * log_2(DNF.minSize f + 1), \
    establishing the O(log s) bound with explicit constant and including s = 0 and s = 1."
  scope := "For every n-bit Boolean function read as signs with minimum DNF size s, total \
    influence is at most 2 log₂(s + 1). This gives the stated O(log s) bound and includes \
    s = 0 and s = 1. The proof bounds an exponential moment of directed pivotal counts."
