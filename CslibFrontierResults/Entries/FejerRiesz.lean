/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.FejerRiesz

/-!
# The Fejér–Riesz factorization
-/

register_result "fejer-riesz-positive" where
  title := "Fejer-Riesz theorem: a positive trigonometric polynomial is the squared absolute \
    value of a polynomial without zeros in the closed unit disc"
  topic := "complex analysis"
  sources := [
    { paper := DritschelRovnyak2010,
      theorem := "Fejer-Riesz Theorem (Section 1) for strictly positive values, and the \
        uniqueness of the outer factor (remark after the proof of Theorem 2.1)",
      locator := "Sections 1 and 2" }
  ]
  theorems := [
    Cslib.ForMathlib.FejerRiesz.exists_eval_eq_norm_sq,
    Cslib.ForMathlib.FejerRiesz.eq_of_norm_eval_eq
  ]
  corollaries := [
    Cslib.ForMathlib.FejerRiesz.exists_re_aeval_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 5f267c09ce (before a rebase) \
    against Sections 1 and 2 of the arXiv version of Dritschel and Rovnyak. No registered \
    statement has changed since then. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23083#issuecomment-8110402136"
  scope := "A trigonometric polynomial with complex coefficients and strictly positive values on \
    the unit circle, written as P z / z ^ m for a polynomial P; its degree is then at most 2 m. \
    The factor has degree at most m and no zeros in the closed unit disc. The source states the \
    factorization for nonnegative values and a factor without zeros in the open disc. The \
    corollary is for a cosine polynomial, the real part of a polynomial with real coefficients: \
    the factor then has real coefficients and constant coefficient one, and a positive constant \
    takes the place of the normalization at zero. The uniqueness is for complex polynomials with \
    the same constant coefficient, where one of them has no zeros in the open unit disc, which is \
    the condition of the source. The source mentions the uniqueness without proof, in the remark \
    that closes Section 2, for outer factors with a nonnegative value at zero; a scalar \
    polynomial is outer if it has no zeros in the open disc. Here the equality of the constant \
    coefficients is a hypothesis, and the uniqueness of the positive constant in the corollary is \
    not proved. Not included: trigonometric polynomials with zeros on the unit circle, and the \
    versions for matrices and operators."
