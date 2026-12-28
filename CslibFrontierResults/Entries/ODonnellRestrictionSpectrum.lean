/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.RestrictionSpectrum
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF

/-!
# Collected results: spectral concentration from random restrictions
-/

register_result "odonnell-restriction-spectrum" where
  title := "Fourier tail and spectral norm from restricted decision tree complexity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Lemmas 4.21 and 4.23",
      locator := "arXiv:2105.10386v1, §4.4, printed pp. 101–102" }
  ]
  theorems := [
    Cslib.DecisionTree.sum_fourierCoeff_sq_le_two_mul_rpProb,
    Cslib.DecisionTree.sum_pow_mul_abs_fourierCoeff_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.4, Lemmas 4.21 and 4.23, printed pp. 101-102): \
    faithful. sum_fourierCoeff_sq_le_two_mul_rpProb strengthens both factors of 3 to 2 in Lemma \
    4.21 (covering >= 2k/p), and sum_pow_mul_abs_fourierCoeff_le matches Lemma 4.23 verbatim."
  scope := "For every Boolean function under independent restrictions of free probability \
    p ∈ (0,1], the Fourier weight on degrees at least 2k/p is at most twice the probability \
    that the restricted function has decision tree complexity at least k. This strengthens \
    both factors of three in Lemma 4.21. For p ∈ [0,1] the sum of absolute coefficients \
    weighted by p^|S| is at most the expected value of two raised to this complexity."

register_result "odonnell-dnf-logarithmic-error" where
  title := "DNF Fourier concentration with logarithmic dependence on inverse error"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 4.22",
      locator := "arXiv:2105.10386v1, §4.4, printed p. 101" }
  ]
  theorems := [Cslib.Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le_of_error]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.4 Theorem 4.22, p. 101): \
    sum_fourierCoeff_sq_dnf_le_of_error establishes size-independent eps-concentration of \
    width-<=w DNFs up to degree 68*w*max(4, ceil(log_2(2/eps))) - 1 = O(w*log(1/eps)) for all eps \
    > 0 and w : Nat."
  scope := "For every DNF of width at most w and every ε > 0, the Fourier weight on degrees \
    strictly above 68 w max(4,⌈log₂(2/ε)⌉) − 1 is at most ε. The cutoff uses truncated \
    natural subtraction, so it is zero at w = 0. The bound is independent of the number of \
    terms and follows from the existing fixed-size switching estimate."
