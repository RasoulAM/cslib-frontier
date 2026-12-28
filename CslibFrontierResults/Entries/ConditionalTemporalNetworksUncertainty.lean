/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Checker
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Propagation
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Uncertain

/-! # Dynamic controllability of conditional simple temporal networks with uncertainty -/

register_result "hunsberger-posenato-cstnu-reduction" where
  title := "Uncertain durations in a conditional simple temporal network can be replaced by \
    observations, without changing whether there is a viable dynamic strategy (after Hunsberger \
    and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Complete,
      theorem := "Algorithm 1 (stated without proof)",
      locator := "Section 5, p. 14:8; Definitions 2, 4 and 7 to 13, pp. 14:2 to 14:6" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.toConditional_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllableOn_extremes_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllable_iff_scale,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllable_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 423dc680063e45f27c455f69ec05b3ad77766c5a, \
    recorded on #21686 \
    (https://github.com/cslib-community/cslib-frontier/pull/21686#issuecomment-8018282894). \
    Not checked: that dynamic controllability is the same without the condition on the \
    order of the observations."
  scope := "Networks with finitely many time-points, propositions and contingent links, labels on \
    constraints only (streamlined, Definition 4 of the source), and positive least durations. The \
    least and the greatest duration of a link may be equal, while the source asks that they \
    differ. The source states that its conversion preserves dynamic controllability, and refers \
    to Cairo and Rizzi (2017) for the restriction to the least and the greatest durations, which \
    is there for networks without observations and with delayed reaction (Corollary 14). The \
    proof here is not from the source. Strategies have to order the observations in agreement \
    with their times, which the source defines (Definition 10) but does not ask for in Definition \
    13. Times lie in any linearly ordered commutative group and end within a horizon, which is \
    the same for both networks. The program CSTNU.isControllable takes integers as bounds, first \
    validates CSTNU.WellFormed with a finite decidable check, and returns Option Bool: none on \
    ill-formed networks (a non-positive least duration, a least duration above its greatest, \
    duplicate observation or link-target vertices, or an observation at a link target) and \
    some b on well-formed networks, where b decides dynamic controllability (and likewise for \
    bounds that are integer multiples of one positive element). Algorithm 2 of the source is a \
    separate entry. The running time of the program is not covered. That the conversion takes \
    polynomial time is part of the entry bhargava-williams-cstnu-pspace-complete."

register_result "hunsberger-posenato-cstnu-propagation" where
  title := "Constraint propagation for conditional simple temporal networks with uncertainty is \
    sound and complete, and gives a program that decides whether there is a viable dynamic \
    strategy (after Hunsberger and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Complete,
      theorem := "Theorem 24 and Lemmas 21 to 23; Algorithm 2 with the rules of Table 3",
      locator := "Section 6, pp. 14:8 to 14:14; Definitions 16 to 20, pp. 14:8 to 14:10" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllable_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllable_iff_exists,
    Cslib.Algorithms.TemporalNetworks.CSTNU.propagate_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllableDirect_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllableDirect_iff_scale
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 4ac9f2858b09824c2eb5aefdf104e9bb05e31471, \
    recorded on #21796 \
    (https://github.com/cslib-community/cslib-frontier/pull/21796#issuecomment-8024814721). \
    It covers the horizon and its use in the program. An earlier check of the same kind, \
    at commit 5816a520261df0869f8d91a4251b65c3dc542b0f, covers the rest and is recorded \
    on #21753 \
    (https://github.com/cslib-community/cslib-frontier/pull/21753#issuecomment-8021766104). \
    Both compared the statements and definitions with the published paper and did not \
    build the code."
  scope := "Networks with finitely many time-points, propositions and contingent links, labels on \
    constraints only (streamlined, Definition 4 of the source), and positive least durations. The \
    least and the greatest duration of a link may be equal, while the source asks that they \
    differ. Strategies have to order the observations in agreement with their times, which the \
    source defines (Definition 10) but does not ask for in Definition 13. The rules are those of \
    Table 3, for lower bounds of times, but three of them are also used when the new bound is not \
    positive. The proof is not from the source, which sketches the one of completeness: here both \
    directions go through the network in which observations replace the durations. Times lie in a \
    linearly ordered commutative group, which is Archimedean for completeness, and end within a \
    given horizon. The source uses the horizon M * n for n time-points and the largest absolute \
    value M of a negative edge, which is at least every greatest duration, without a proof that \
    it is enough for uncertain durations; here M * (n - 1) is proved to be enough, and the \
    program uses it. The Boolean programs CSTNU.propagate and CSTNU.isControllableDirect take \
    integers as bounds and require CSTNU.WellFormed as a precondition for soundness and \
    completeness (unlike the conversion-based CSTNU.isControllable, they do not reject invalid \
    networks with none); on well-formed networks, the answer of CSTNU.isControllableDirect also \
    holds for integer multiples of one positive element. It uses all rules on all bounds in \
    every round. No running-time claim."

register_result "bhargava-williams-cstnu-pspace-complete" where
  title := "Dynamic controllability of conditional simple temporal networks with uncertainty and \
    integer bounds is PSPACE-complete (after Bhargava and Williams 2019)"
  topic := "space complexity"
  sources := [
    { paper := BhargavaWilliams2019,
      theorem := "Theorem 9, for CSTNUs",
      locator := "Section 3.2.3 of the arXiv version, 1901.02307v1, pp. 23-26; Definition 8, \
        p. 9; the assumption on numbers, p. 20" },
    { paper := HunsbergerPosenato2018Complete,
      theorem := "Algorithm 1 (background)",
      locator := "Section 5, p. 14:8; Definitions 2, 4 and 7 to 13, pp. 14:2 to 14:6" }
  ]
  theorems := [
    Cslib.Complexity.UncertainNetwork.dynamicallyControllable_pspaceComplete
  ]
  corollaries := [
    Cslib.Complexity.UncertainNetwork.dynamicallyControllable_reducible
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-26, at commit d841885bc680c8868a099163a9ee76e87fab6f3b, \
    recorded on #22940 \
    (https://github.com/cslib-community/cslib-frontier/pull/22940#issuecomment-8099048537). \
    It compared the statements, definitions and the reduction with both papers, and did not \
    build the code. The arXiv version of the first source was checked, not the journal version."
  scope := "Networks with finitely many time-points, propositions and contingent links, integers \
    in binary as bounds, and labels on constraints only, as in Definition 8 of the first source. \
    Times and durations lie in any linearly ordered commutative ring, such as the real numbers. \
    The first source describes dynamic controllability in words. The definition here follows the \
    second one: observations and ends of links can be used at the time at which they happen, and \
    observations at one time are ordered. The definition here also asks that this order agrees \
    with the times, and that all times are at most some horizon. One time-point is at time 0, and \
    no time is negative. Least durations are positive, while the first source allows 0, and also \
    real bounds. The least and the greatest duration of a link may be equal, while the second \
    source asks that they differ. A network in which two propositions have the same observation, \
    or a link ends at an observation, is a negative instance, while the first source allows both. \
    So is one in which two links have the same end, or a link has a least duration that is not \
    positive or is above its greatest. In the first source a link starts at a time-point that is \
    not the end of another link, which is not required here. Hardness comes from networks without \
    links, as in the first source. For membership, observations replace the links in polynomial \
    time (Algorithm 1 of the second source, which says that it takes linear time). The first \
    source has a recursive algorithm that tries finitely many times and durations. It assumes \
    that all numbers have a fixed number of bits, and does not prove that this makes no \
    difference for real times. Its theorem also covers networks with disjunctions, which are not \
    covered here."
