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
  review := .recorded
  reviewNote := "Reset from agentReviewed to recorded: linearError, affineError, the \
    registered statements, and scope were updated to ENNReal squared L2 seminorms after the \
    prior checks at commits 58ef646f4e and 273cd79f80 (records: \
    https://github.com/cslib-community/cslib-frontier/pull/23019#issuecomment-8104638747 and \
    https://github.com/cslib-community/cslib-frontier/pull/23019#issuecomment-8105575406) and \
    await fresh source verification."
  scope := "Linear and affine mean squared errors are valued in extended nonnegative reals via \
    squared L2 seminorms: non-measurable or non-square-integrable residuals evaluate to top, \
    and the errors agree with the real integral of squared errors whenever the residual has \
    finite second moment (e.g. under finite second moments, and on a finite measure for affine \
    errors). Best linear and affine estimates exist unconditionally for arbitrary measures and \
    random vectors (allowing a top minimum when no estimate yields a square-integrable \
    residual). The orthogonality principle and normal-equation characterizations assume finite \
    second moments; for the conditional expectation, integrability and a finite measure \
    suffice. The measure is finite for the covariance equations and a probability measure for \
    the formulas of best affine estimates. The conditional expectation has the least mean \
    squared error among all functions of the observations. A linear estimate is optimal under \
    finite second moments exactly if its errors are orthogonal to the observations, and \
    exactly if it solves the normal equations, also if the autocorrelation matrix is singular. \
    An affine estimate is optimal under finite second moments on a probability space exactly \
    if it solves them for covariances and has mean error zero. For jointly Gaussian vectors \
    with measurable observations the conditional expectation is the affine estimate given by \
    any solution of the normal equations for covariances. Beyond the source: Theorem 4.2.2 is \
    an equivalence also for a singular autocorrelation matrix, Theorem 4.2.3 is an \
    equivalence, and best estimates exist unconditionally."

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
  review := .recorded
  reviewNote := "Reset from agentReviewed to recorded: linearError, affineError, the \
    registered statements, and scope were updated to ENNReal squared L2 seminorms after the \
    prior check at commit 6116e2febd (record: \
    https://github.com/cslib-community/cslib-frontier/pull/23242#issuecomment-8118321363) and \
    await fresh source verification."
  scope := "Random vectors with finite second moments, with mean squared errors defined in \
    extended nonnegative reals via squared L2 seminorms and equated to ENNReal.ofReal of the \
    real expressions by these closed-form identities. The mean squared error of a best linear \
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
