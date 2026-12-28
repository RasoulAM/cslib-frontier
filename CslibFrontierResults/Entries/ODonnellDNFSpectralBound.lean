/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.DNFSpectralBound

/-!
# Collected results: spectral bounds for DNFs
-/

register_result "odonnell-dnf-low-degree-spectral-norm" where
  title := "Low-degree spectral norm of a bounded-width DNF"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 4.24 (positive width bound)",
      locator := "arXiv:2105.10386v1, §4.4, printed p. 102" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_le_of_width,
    Cslib.Logic.PL.DNF.empty_dnf_low_degree_sum_gt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.4, printed p. 102, Theorem 4.24): verified \
    positive-width bound (3/2)(20w)^k tightening printed factor 2 and width-0 counterexample \
    empty_dnf_low_degree_sum_gt."
  scope := "For every DNF with terms of length at most w and every natural k, the sum of \
    the absolute Fourier coefficients of its sign function through degree k is at most \
    (3/2) (20 w)^k for w > 0, improving the printed factor 2. The printed proof uses \
    1/(20w). Every width-zero DNF is constant, so the sum is one while the printed bound \
    is zero for every k ≥ 1. The empty DNF witnesses this at degree one."

register_result "odonnell-dnf-sparse-concentration" where
  title := "Sparse Fourier concentration for bounded-width DNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 4.25",
      locator := "arXiv:2105.10386v1, §4.4, printed p. 102" }
  ]
  theorems := [Cslib.Logic.PL.DNF.exists_card_le_sum_fourierCoeff_sq_le_of_width]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §4.4, printed p. 102, Theorem 4.25): verified explicit \
    eps-concentration bound (9/2)(20w)^(2k)/eps matching w^{O(w log(1/eps))} for w >= 2 and eps <= \
    1/2."
  scope := "For any natural w and ε > 0, put k = 68 w max(4, ceil(log₂(4/ε))) − 1, \
    with subtraction truncated at zero. A DNF of width \
    at most w has squared Fourier mass at most ε outside a collection of cardinality at \
    most (9/2) (20 w)^(2k) / ε. This is w^O(w log(1/ε)) when w ≥ 2 and ε ≤ 1/2. Both bounds \
    are independent of the number of terms and the input length."
