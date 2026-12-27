/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.SzegoInfimum

/-!
# Szegő's infimum
-/

register_result "szego-infimum" where
  title := "Szego's theorem: the infimum of the weighted mean squares of the polynomials with \
    constant coefficient one is the geometric mean of the weight"
  topic := "complex analysis"
  sources := [
    { paper := Bingham2012,
      theorem := "Theorem 3 (i) and (iv) for an absolutely continuous measure, in terms of \
        polynomials",
      locator := "Section 3" }
  ]
  theorems := [
    Cslib.ForMathlib.Szego.infimum_eq,
    Cslib.ForMathlib.Szego.infimum_pos_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-180 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    both registered statements, the definition and the entry at commit 85cff95f82 against \
    Section 3 of Bingham. Since then only its \
    wording suggestions were applied; no registered statement has changed. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23069#issuecomment-8108090973"
  scope := "A nonnegative integrable weight on a circle of any length with the normalized \
    measure. The infimum is over all complex polynomials with constant coefficient one, of any \
    degree. It is the geometric mean of the weight if the weight is positive almost everywhere \
    and its logarithm is integrable, and it is positive only in this case. The source states the \
    theorem for the prediction error of a stationary process and passes to polynomials by the \
    isomorphism theorem of Kolmogorov; here the statement is about polynomials, and the \
    prediction error is in the entry infinite-past-prediction-error. Not included: measures with \
    a singular part, the Verblunsky coefficients, and the limit theorems for Toeplitz \
    determinants."
