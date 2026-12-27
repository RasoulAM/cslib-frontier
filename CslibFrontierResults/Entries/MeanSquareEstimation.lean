/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.MeanSquareEstimation

/-!
# Mean squared error estimation
-/

register_result "mean-square-estimation" where
  title := "The best linear, affine and unrestricted estimates of a random vector"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Theorems 4.2.1 to 4.2.4; Problem 4.4",
      locator := "Section 4.2, pp. 84-93; Section 4.11, p. 126" }
  ]
  theorems := [
    Cslib.Probability.eLpNorm_sub_condExp_le,
    Cslib.Probability.forall_linearError_le_iff_orthogonal,
    Cslib.Probability.forall_linearError_le_iff,
    Cslib.Probability.forall_affineError_le_iff,
    Cslib.Probability.condExp_ae_eq_affine
  ]
  corollaries := [
    Cslib.Probability.exists_forall_linearError_le,
    Cslib.Probability.forall_linearError_le_iff_eq,
    Cslib.Probability.exists_mul_covarianceMatrix_eq,
    Cslib.Probability.exists_forall_affineError_le,
    Cslib.Probability.forall_affineError_le_iff_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-170 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 58ef646f4e against the page \
    images of Section 4.2 and Problem 4.4. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23019#issuecomment-8104638747 It then \
    checked the four registered statements whose hypotheses were weakened, and the scope, at \
    commit 273cd79f80. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23019#issuecomment-8105575406"
  scope := "Random vectors with finite second moments; for the conditional expectation, an \
    integrable one. The measure is finite for the conditional expectation, the covariances and \
    the existence of affine estimates, and a probability measure for the formulas of affine \
    estimates. The conditional expectation has the least mean squared error among all functions \
    of the observations. A linear estimate is optimal exactly if its errors are orthogonal to \
    the observations, and exactly if it solves the normal equations, also if the autocorrelation \
    matrix is singular. An affine estimate is optimal exactly if it solves them for covariances \
    and has mean error zero. Best linear and affine estimates always exist. For jointly Gaussian \
    vectors with measurable observations the conditional expectation is the affine estimate \
    given by any solution of the normal equations for covariances. Beyond the source: Theorem \
    4.2.2 is an equivalence also for a singular autocorrelation matrix, Theorem 4.2.3 is an \
    equivalence, and best estimates exist for singular matrices."

register_result "random-walk-prediction" where
  title := "The best prediction of a random walk is its last value"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problem 4.6",
      locator := "Section 4.11, p. 126" }
  ]
  theorems := [
    Cslib.Probability.condExp_randomWalk,
    Cslib.Probability.eLpNorm_sub_randomWalk_le
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 259a8dcd1f (before a rebase) \
    against the page image of Problem 4.6. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23205#issuecomment-8116039643"
  scope := "A random walk from zero with integrable, independent steps, where the next step has \
    mean zero; the source has independent Gaussian steps with mean zero and the same variance. \
    The conditional expectation of the next value, given the walk up to now, is the last value, \
    for steps in a separable Banach space. In a separable Hilbert space the last value has the \
    least mean squared error among all measurable functions of the walk up to now. Not included: \
    a separate statement on the best linear prediction, which the source also asks for; the last \
    value is linear in the observations."

register_result "mean-square-estimation-errors" where
  title := "The mean squared errors of the best linear and affine estimates"
  topic := "signal processing"
  sources := [
    { paper := GershoGray1992,
      theorem := "Problems 4.1 to 4.3",
      locator := "Section 4.11, pp. 125-126" }
  ]
  theorems := [
    Cslib.Probability.linearError_eq_sub_integral,
    Cslib.Probability.linearError_eq_trace,
    Cslib.Probability.affineError_eq_trace,
    Cslib.Probability.affineError_lt_linearError_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-182 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked all \
    registered statements, the definitions and the entry at commit 6116e2febd (before a rebase) \
    against the page images of Problems 4.1 to 4.3. Record: \
    https://github.com/cslib-community/cslib-frontier/pull/23242#issuecomment-8118321363"
  scope := "Random vectors with finite second moments. The mean squared error of a best linear \
    estimate is the mean square of the vector minus the mean square of the estimate. The source \
    states this for vectors with mean zero, where these are variances; here the means are \
    arbitrary and mean squares take the place of the variances, which also answers the first \
    question of Problem 4.3. The errors of best linear and affine estimates have formulas in the \
    matrices of second moments and of covariances, also if these are singular; Problems 4.1 and \
    4.3 ask for expressions and do not state them. The formula with covariances is stated for a \
    finite measure. On a probability space a best affine estimate is strictly better than a best \
    linear one exactly if the best linear estimate has a mean error that is not zero. Problem \
    4.3, for an X whose mean is not zero, asks to prove that the affine error is strictly \
    smaller. This fails if the best linear estimate has mean error zero, for example for Y = X \
    with mean one, where both errors are zero."
