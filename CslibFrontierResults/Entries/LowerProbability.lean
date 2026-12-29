/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.SuccessProbability
import CslibFrontier.Foundations.Probability.LowerProbability

/-! # Collected results: lower probabilities, and success of temporal networks -/

register_result "lower-probability-product" where
  title := "Product rule for lower probabilities: for independent variables whose distributions \
    are in given nonempty sets, the lower probability of a box is the product of those of its \
    sides"
  topic := "probability"
  sources := [
    { paper := Klir2006,
      theorem := "Equation (4.39), with the definitions of Equations (4.11) and (4.21) \
        and Section 4.3.7",
      locator := "Section 4.3.1, pp. 112 and 114, and Section 4.3.7, p. 123" }
  ]
  theorems := [
    Cslib.Probability.lowerProbability_pi
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-28, at commit acedf268708a4c1516349c95aa2529d41f12d574, \
    recorded on #24117 \
    (https://github.com/cslib-community/cslib-frontier/pull/24117#issuecomment-8169078059)."
  scope := "Finitely many variables on any measurable spaces, with arbitrary nonempty sets of \
    probability measures. The joint set has the products of one measure from each set. The \
    sides of the box need not be measurable. The right side has the lower probability of each \
    set. The source states the rule for two variables with finitely many values, where each set \
    has all distributions between a lower and an upper probability that are Choquet capacities \
    of order 2, and with the given lower probabilities on the right side. That these are the \
    lower probabilities of the sets is not proved here. For a proof it refers to other work \
    (Note 4.5, p. 138). Its rules for upper probabilities and for unions, Equations (4.40) to \
    (4.42), are not included."

open Cslib.Algorithms.TemporalNetworks.STNU in
register_result "stnu-success-probability" where
  title := "Bounds on the probabilities of success and failure of a dynamically controllable \
    simple temporal network with uncertainty, and an example in which a bound on the \
    possibility of failure does not bound its probability"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := Klir2006,
      theorem := "Equations (4.11), (5.3) and (5.19), Sections 4.3.7, 5.2.3 and 5.2.5, and \
        the reading of possibilities as upper probabilities in Section 5.2 (definitions)",
      locator := "pp. 112, 123, 146, 149, 153–154 and 158" }
  ]
  theorems := [
    IsDynamicallyControllable.exists_prod_le_lowerProbability,
    IsDynamicallyControllable.exists_measure_compl_le_sum,
    exists_possibility_le_and_measure_le
  ]
  corollaries := [
    IsDynamicallyControllable.exists_pow_le_of_possibility,
    IsDynamicallyControllable.exists_measure_compl_le_mul_of_possibility
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-28, at commit acedf268708a4c1516349c95aa2529d41f12d574, \
    recorded on #24117 \
    (https://github.com/cslib-community/cslib-frontier/pull/24117#issuecomment-8169078059)."
  scope := "Finitely many time-points, a well-formed network, times in any linearly ordered \
    commutative group with any sigma-algebra, and delayed or instantaneous reaction. The terms \
    are those of stnu-possibility-of-failure: a strategy is dynamic on all positive durations \
    and gives every link its duration, and it succeeds where it meets every requirement. In \
    each bound one strategy serves for all distributions. For independent links with \
    distributions from given sets, the lower probability of success is at least the product of \
    the lower probabilities of the bounds. For any joint distribution, the probability of \
    failure is at most the sum of the probabilities that a link is outside its bounds. If \
    possibility profiles bound the probabilities of the single durations and the bounds contain \
    their cut above α, then n independent links succeed with probability at least (1 - α) ^ n, \
    and in general n links fail with probability at most n * α. The bounds need not be sharp, \
    since a strategy may also succeed outside the bounds. A set that is not measurable has its \
    outer measure as its probability. The example has two independent links with integer \
    durations: some strategy fails with possibility at most 1/2, and every strategy succeeds \
    with probability at most 1/4. The example is for delayed reaction. The source has no \
    temporal networks."
