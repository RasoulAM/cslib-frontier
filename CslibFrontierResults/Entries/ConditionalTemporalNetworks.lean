/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Checker
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.ReactionTime
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.StrictHorizon
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Hardness
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Membership
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.ReactionTime

/-! # Dynamic consistency of conditional simple temporal networks -/

register_result "hunsberger-posenato-cstn-dynamic-consistency" where
  title := "Three propagation rules characterize the dynamic consistency of a conditional simple \
    temporal network within a given horizon (after Hunsberger and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Simpler,
      theorem := "Theorem 1",
      locator := "Section 4.2, p. 1329; Definitions 1-6, p. 1325, 9-18, pp. 1326-1327, and 19, \
        p. 1328; Table 1, p. 1326; Lemmas 2-4, p. 1327, and 6, p. 1328" },
    { paper := CairoCominRizzi2016,
      theorem := "The definition of pi-dynamic consistency (background)",
      locator := "Definitions 14-16 of the arXiv version, 1608.04132v4" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.isDynamicallyConsistent_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.IsDynamicallyConsistent.not_hasContradiction
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 2945e1873f0a4a91eb044ed2271a2cc27a23bf76, \
    recorded on #21571 \
    (https://github.com/cslib-community/cslib-frontier/pull/21571#issuecomment-8011493636). \
    It read Sections 1-4 of Hunsberger and Posenato (2018), Definitions 1-9 and 14-16 of \
    the arXiv version of Cairo, Comin and Rizzi (2016), and Lemmas 16 and 17 of Cairo et \
    al. (TIME 2017). It did not build the code."
  scope := "Theorem 1 of the source for a given horizon, and for what the rules derive. Dynamic \
    consistency is pi-dynamic consistency: an observation can be used at the time at which it is \
    made, and the strategy orders the observations made at one time. Finitely \
    many time-points, hence finitely many propositions, each with its own observation, and labels \
    on constraints only, as in the source. For two time-points and a label there is one bound, \
    instead of a set of constraints. All times are between 0 and the horizon. The source has no \
    horizon in its definition or in Theorem 1. Its algorithm (Algorithm 1, p. 1328) adds the \
    constraint 0 <= X <= M * n, for the largest absolute value M of a negative bound and the \
    number n of time-points, and the source cites a proof, for rational bounds, that the upper \
    limit keeps a consistent network consistent. The separate entry cairo-et-al-cstn-horizon has \
    the corresponding bound for the definition used here, in which an observation can be used at \
    the same time. The lower limit does matter: \
    a network with a time-point that has to come before the one at 0 is not consistent \
    here. Bounds and times lie in any Archimedean linearly ordered commutative group, such as the \
    real numbers; the source has real times and assumes rational bounds. An example shows that \
    the rules are not complete without the Archimedean property. They are still sound then, also \
    for infinitely many time-points and countably many propositions. A strategy orders the \
    observations by any different natural numbers, where the source uses 1 to k. Soundness \
    follows Lemmas 2-4. Completeness uses the Spreading Lemma (Lemma 6) and an earliest-first \
    strategy like Algorithm 2 (p. 1329), but executes the time-points one by one and checks each \
    constraint directly instead of looking at negative loops. The existence of a greatest derived \
    bound is proved without termination of the algorithm. There is no claim about termination \
    or running time. The separate entry hunsberger-posenato-cstn-checker has a program."

register_result "cairo-et-al-cstn-horizon" where
  title := "A conditional simple temporal network with a viable dynamic strategy has one that ends \
    by (n - 1) * M (after Cairo, Hunsberger, Posenato and Rizzi 2017)"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := CairoHunsbergerPosenatoRizzi2017,
      theorem := "Lemma 17 (background)",
      locator := "Section 4.1, p. 10:7; proof in the appendix, pp. 10:17-10:19" },
    { paper := HunsbergerPosenato2018Simpler,
      theorem := "The horizon of Algorithm 1 (background)",
      locator := "Algorithm 1, p. 1328" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.isDynamicallyConsistent_iff_exists
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.exists_isDynamicallyConsistent_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 6610a268f4bc6997f6b1f1dc712bffd3b6c20717, \
    recorded on #21602 \
    (https://github.com/cslib-community/cslib-frontier/pull/21602#issuecomment-8013298628). \
    It compared the statements and definitions with the published papers and did not \
    build the code."
  scope := "Networks with n time-points, each proposition with its own observation, and labels on \
    constraints only. No constraint has a bound below -M, where M is at least 0. The source has \
    the horizon M * n, for rational bounds, and conjectures it for real ones. Here bounds and \
    times lie in any linearly ordered commutative group, and every horizon from (n - 1) * M on \
    is long enough. The source's lemma is for the definition in which an observation can only be \
    used later. Here it can be used at the same time, in the order of the observations, as in \
    Hunsberger and Posenato (2018), so the lemma is not stated in its original form and the \
    conjecture for that definition is not claimed. The source also allows labels on time-points, \
    and times before 0; here only constraints have labels, and all times are at least 0. The \
    proof shortens the gaps between consecutive times of a given strategy to at most M; the \
    source looks at the bounds that its rules derive. The corollary, that there is a strategy if \
    and only if the rules with such a horizon give no contradiction, needs an Archimedean group. \
    No algorithm and no running-time claim."

register_result "cairo-et-al-cstn-strict-horizon" where
  title := "A dynamically consistent conditional simple temporal network has a viable dynamic \
    strategy with all times between 0 and (n - 1) * M (after Cairo, Hunsberger, Posenato and \
    Rizzi 2017)"
  topic := "graph algorithms"
  sources := [
    { paper := CairoHunsbergerPosenatoRizzi2017,
      theorem := "Lemma 17, and the conjecture that it holds for real weights",
      locator := "Section 4.1, p. 10:7; appendix: proof, pp. 10:17-10:19, conjecture, p. 10:19" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.LabeledCSTN.isDynamicallyConsistentWithin_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit ed1d36e07f6dc1b1f469436290b4926acd2c6d81, \
    recorded on #21627 \
    (https://github.com/cslib-community/cslib-frontier/pull/21627#issuecomment-8014397092). \
    It compared the statements and definitions with the published paper and did not \
    build the code."
  scope := "Networks with n time-points, with labels on constraints and time-points, and \
    strategies that only use what has been observed at a strictly earlier time (Definitions 2 \
    and 8-14). No constraint has a bound below -M, where M is at least 0. The source proves the \
    horizon M * n for rational bounds and conjectures it for real ones. Here bounds and times \
    lie in any linearly ordered commutative group, such as the real numbers, and every horizon \
    from (n - 1) * M on is long enough. If M = 0, a constraint also has to put every time-point \
    after the observations in its label (Definition 5(b)). Lemma 17 does not state this \
    condition; an example shows that it is needed then. The other conditions for a well-defined \
    network are not used. For two time-points and a label there is one bound, instead of a set \
    of constraints. A constraint has to hold if both of its time-points are executed; in a \
    well-defined network they are whenever its label is satisfied. There is no special \
    time-point at time 0; the source's definitions have none, but its proof fixes one. \
    Propositions may share an observation and need not be finitely many. The proof shortens the \
    gaps between consecutive times of a given strategy to at most M; the source looks at the \
    bounds that its rules derive. No algorithm and no running-time claim."

register_result "hunsberger-posenato-cstn-checker" where
  title := "A program that decides whether a conditional simple temporal network with integer \
    bounds, or integer multiples of a positive element, has a viable dynamic strategy (after \
    Hunsberger and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Simpler,
      theorem := "Theorem 1",
      locator := "Section 4.2, p. 1329; Algorithm 1, p. 1328; Table 1, p. 1326" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.isConsistent_iff_scale
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.exists_eq_scale,
    Cslib.Algorithms.TemporalNetworks.CSTN.isConsistent_iff,
    Cslib.Algorithms.TemporalNetworks.CSTN.check_iff,
    Cslib.Algorithms.TemporalNetworks.CSTN.check_iff_not_hasContradiction
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 8174d8ae6cadbf80dfbf873cb8a1304ad5a29431, \
    recorded on #21640 \
    (https://github.com/cslib-community/cslib-frontier/pull/21640#issuecomment-8015245579). \
    It compared the statements, definitions and program with the published paper and did \
    not build the code."
  scope := "Networks with n numbered time-points and finitely many numbered propositions, each \
    with its own observation, and labels on constraints only, with the definitions of the \
    entry hunsberger-posenato-cstn-dynamic-consistency. In these no time is before 0, \
    which the algorithm of the source requires but its definition of dynamic consistency \
    does not. The program takes integers as bounds. The main theorem is for the network \
    that has the same multiples of one positive element as bounds, with times in any \
    linearly ordered commutative group. By exists_eq_scale this covers rational bounds and \
    real times: a finite network with rational bounds has a common denominator, as the \
    source notes too. That theorem only states that the denominator exists; the program \
    does not compute it. In isConsistent_iff and check_iff the times are integers too. The \
    program is a variant of Algorithm 1 with the same three rules. It keeps the largest \
    bound for every time-point and q-label, applies the rules in every round to all bounds \
    and not only to the new ones, and also stops when a bound is above the horizon. Its \
    horizon is (n - 1) * M, where M is the largest absolute value of a negative bound, or \
    0 if there is none, and in the source M * n. It does not drop a bound that follows \
    from one with another q-label, as the source does. That it stops is proved. There is \
    no claim about the running time, which the source bounds by O(M * n^4 * 3^k) for k \
    propositions. The corollaries for check are for a given horizon."

register_result "hunsberger-posenato-cstn-reaction-time" where
  title := "A conditional simple temporal network has a strategy with a given reaction time if and \
    only if the network with later observations is dynamically consistent (Hunsberger and Posenato \
    2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Epsilon,
      theorem := "Theorem 24; Theorem 14 (corollary)",
      locator := "Definition 7, p. 15:4; Definitions 8-13 and Theorem 14, pp. 15:6-15:7; \
        Definitions 15-23 and Theorem 24, pp. 15:8-15:9" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.delay_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.delay_onlyUsesPast_iff,
    Cslib.Algorithms.TemporalNetworks.CSTN.exists_isDelayedConsistent_iff,
    Cslib.Algorithms.TemporalNetworks.CSTN.isConsistentWithDelay_iff_scale
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-27, at commit 0458e3a6ed2209c4de8322b9823f628a80c14504, \
    recorded on #23375 \
    (https://github.com/cslib-community/cslib-frontier/pull/23375#issuecomment-8126290236). \
    It read Definitions 1-24 and Theorems 14, 24 and 27 of the source. \
    A follow-up check of the later changes to the assumptions, at commit \
    938561873914fa32ecda572fd8672eb3daa464bb, is at \
    https://github.com/cslib-community/cslib-frontier/pull/23375#issuecomment-8128139531. \
    Neither check built the code."
  scope := "Theorem 24 of the source: a decision can use what was observed at least a time e > 0 \
    earlier, and in the new network an observation can be used at once. The source omits the \
    proof. Finitely many propositions, and labels on constraints only, as in the source, where the \
    time-points are finitely many too. Propositions can share an observation. For two time-points \
    and a label there is one bound, instead of a set of constraints. No time is before 0, and a \
    strategy ends within some horizon; the source asks for neither. Times lie in any linearly \
    ordered commutative group, such as the real numbers of the source. The first corollary is \
    Theorem 14, for observations that can be used after more than e, and only later in the new \
    network. It asks that scenarios agree on what the first one has observed, instead of equal \
    histories, which is equivalent for finitely many time-points. The other two are not stated in \
    the source: the propagation rules, and a program for bounds and a reaction time that are \
    integer multiples of one positive element, decide whether there is a strategy. The corollary \
    on the rules needs finitely many time-points, an Archimedean group and a long enough horizon. \
    In the new network, observations made at one time are ordered, as in the entry \
    hunsberger-posenato-cstn-dynamic-consistency. Theorem 27, which compares rules for the two \
    networks, is not covered. There is no claim about the running time."

register_result "cairo-comin-rizzi-cstn-short-reaction-time" where
  title := "With integer bounds, a conditional simple temporal network is dynamically consistent \
    if and only if it has a strategy with the reaction time 1 / (2^k * n) (after Comin and Rizzi \
    2015)"
  topic := "graph algorithms"
  sources := [
    { paper := CairoCominRizzi2016,
      theorem := "Theorem 2, quoted there from Comin and Rizzi (2015)",
      locator := "Section 2.3 of the arXiv version, 1608.04132v4, p. 9; Definitions 7-9, p. 7, \
        and 13, p. 9" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTN.exists_onlyUsesPast_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTN.IsDelayedConsistent.mono
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-27, at commit 0458e3a6ed2209c4de8322b9823f628a80c14504, \
    recorded on #23375 \
    (https://github.com/cslib-community/cslib-frontier/pull/23375#issuecomment-8126290236). \
    It read Definitions 1-10 and 13 and Theorem 2 of the arXiv version, not the paper of \
    Comin and Rizzi (2015). \
    A follow-up check of the later changes to the assumptions, at commit \
    938561873914fa32ecda572fd8672eb3daa464bb, is at \
    https://github.com/cslib-community/cslib-frontier/pull/23375#issuecomment-8128139531. \
    Neither check built the code."
  scope := "Networks with n time-points and k propositions, with integers as bounds, as in the \
    source, which has labels on time-points too. Here only constraints have labels. On one side an \
    observation can only be used later, on the other after at least 1 / (2^k * n). The source \
    defines the reaction time by an inequality for every two scenarios (Definition 13); here a \
    strategy depends only on what was observed at least that much earlier, as in Hunsberger and \
    Posenato (2018), which is equivalent for such finite networks. One of the n time-points is \
    fixed at 0 and none comes before it. The source has no such time-point; a network without one \
    needs an extra time-point here, which counts in n. A strategy ends within some horizon, which \
    the source does not ask for. Times lie in any linearly ordered field, such as the real \
    numbers. The corollary is the second half of Theorem 2: a shorter reaction time does no harm. \
    The source does not prove the theorem; the proof here shortens long gaps and then rounds all \
    times to multiples of the reaction time."

register_result "cairo-rizzi-cstn-pspace-hard" where
  title := "Dynamic consistency of conditional simple temporal networks is PSPACE-hard (Cairo and \
    Rizzi 2016)"
  topic := "space complexity"
  sources := [
    { paper := CairoRizzi2016,
      theorem := "Theorem 1",
      locator := "Sections II and III of the arXiv version, 1608.08545v1: Definitions 1-14; \
        Lemmas 1-6; Figures 1-3" }
  ]
  theorems := [
    Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_pspaceHard
  ]
  corollaries := [
    Cslib.Complexity.ConditionalNetwork.dynamicallyConsistent_pspaceHard
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    codex-cstn-source-22121 (edemaine's account), 2026-12-24, at commit \
    5fb922b12a3e77ad88d38fa2334cda50f2e38424, recorded on #22121 \
    (https://github.com/cslib-community/cslib-frontier/pull/22121#pullrequestreview-6501412594). \
    It read Definitions 7 and 10-13, Section III.B, Lemmas 2-6, Figures 1-3 and Theorem \
    1 of the arXiv version. An earlier check: source check by a non-author agent of the \
    authoring fleet, not a human review: Claude (Opus 5.6), 2026-12-24, at commit \
    3f0c46acca5f45719a0c919bd17525cac7271d1a, recorded on #22121 \
    (https://github.com/cslib-community/cslib-frontier/pull/22121#issuecomment-8047064701). \
    It read Sections I-III of the arXiv version, confirmed the remark on Lemma 3, and \
    did not build the code."
  scope := "Hardness only. That the problem is in PSPACE (Theorem 2 of the source) is the \
    entry cairo-rizzi-cstn-pspace-complete. \
    The first theorem is for the definition of the source, in which an observation can only \
    be used later. The corollary is for the definition in which it can be used at the same \
    time; that is not in the source, but the same reduction proves it. Networks are finite \
    data with integer bounds in binary, each proposition has its own observation, and only \
    constraints have labels. The source also allows real bounds and labels on time-points, \
    but its reduction uses neither. In the corollary one time-point is at time 0 and no time \
    is negative. Times lie in any linearly ordered commutative ring, such as the real \
    numbers of the source. The reduction is that of the source, in polynomial time; the \
    source notes that logarithmic space is enough. It starts from formulas in conjunctive \
    normal form with clauses of any length. The proof of Lemma 3 in the arXiv version treats \
    the case in which D is exactly B + 1 incorrectly: it claims that D <= B + 1 is violated. \
    The lemma still holds, and the proof here handles this case."

register_result "cairo-rizzi-cstn-pspace-complete" where
  title := "Dynamic consistency of conditional simple temporal networks with integer bounds is \
    PSPACE-complete (Cairo and Rizzi 2016)"
  topic := "space complexity"
  sources := [
    { paper := CairoRizzi2016,
      theorem := "Theorems 1 and 2",
      locator := "Sections II-IV of the arXiv version, 1608.08545v1: Definitions 5-13; \
        Theorem 1, Section III; Theorem 2, Section IV.C, with Definitions 15-25, Lemmas 7-15 and \
        Algorithm 1" },
    { paper := CairoHunsbergerPosenatoRizzi2017,
      theorem := "Definition 18 and Theorem 19 (background)",
      locator := "Section 4.1, pp. 10:7-10:9" }
  ]
  theorems := [
    Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_pspaceComplete
  ]
  corollaries := [
    Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_int_pspaceComplete,
    Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_pspaceComplete,
    Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_int_pspaceComplete,
    Cslib.Complexity.ConditionalNetwork.dynamicallyConsistent_pspaceComplete
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 1b643226cf06a7d2c4a96c3e6a96efad231ca50d, \
    recorded on #22187 \
    (https://github.com/cslib-community/cslib-frontier/pull/22187#issuecomment-8050442610). \
    It read the arXiv version of the source and the definitions and results of the TIME 2017 \
    paper that are cited, and did not build the code. An earlier check for networks with \
    labels on constraints only: Claude (Opus 5.6), 2026-12-24, at commit \
    b7f64c45718f993e06655c03d0c045d8823dc3ea, recorded on #22161 \
    (https://github.com/cslib-community/cslib-frontier/pull/22161#issuecomment-8048969878)."
  scope := "The first theorem is for the definition of the source, in which an \
    observation can only be used later, and for times in any linearly ordered field, such as \
    the real numbers of the source. Bounds are integers in binary. The source allows integer \
    multiples of a real number w. If w is not 0, this is the same up to the unit of time and \
    the sign of the multiples, and if w is 0, all bounds are 0. The source also says, \
    without a proof, that the result extends to all real bounds (Section IV.D); that is not \
    claimed here. Constraints and time-points have labels, as in \
    the source. The source requires that the label of a constraint implies the labels of its \
    time-points (Definition 8). Here this is not required, and a constraint only has to hold \
    if both of its time-points are executed; for the networks of the source this is the \
    same. The corollaries are for integer times, for networks with labels on constraints \
    only, and for observations that can be used at the same time. The last of these is for \
    labels on constraints only and times in any linearly ordered commutative ring; there one \
    time-point is at time 0, no time is negative, and all times are at most some horizon. \
    Integer times and observations that can be used at the same time are not in the source. \
    In a label of a time-point the first entry for a proposition counts, and a network in \
    which two propositions have the same observation is a negative instance. Labels on \
    time-points are first replaced by constraints, in polynomial time: what is not executed \
    gets a late time. This is not in the source; the idea is that of Definition 18 and \
    Theorem 19 of Cairo, Hunsberger, Posenato and Rizzi (TIME 2017), who assume that the \
    network is well defined and compare all times with a horizon. The proof has a game \
    against nature, whose plays a referee checks in polynomial time, instead of the \
    recursive Algorithm 1. Fractional parts of times are replaced by ranks as in Lemma 13, \
    but a horizon bounds the integer parts. The space bound of Lemma 15 is not proved, only \
    that the space is polynomial. The proof of that lemma in the arXiv version omits a term: \
    log M is linear in the number of propositions, since K = 2^|P| |T|. The bound that it \
    gives is still polynomial."

register_result "cstn-reaction-time-pspace-complete" where
  title := "Whether a conditional simple temporal network with integer bounds has a strategy with \
    a given integer reaction time is PSPACE-complete"
  topic := "space complexity"
  original := true
  sources := [
    { paper := HunsbergerPosenato2018Epsilon,
      theorem := "The reduction CSTN and Theorem 24 (background)",
      locator := "Definition 7 and Section 3.1, p. 15:4; Definitions 15-23 and Theorem 24, \
        pp. 15:8-15:9" },
    { paper := CairoRizzi2016,
      theorem := "Theorem 1 (background)",
      locator := "Section III of the arXiv version, 1608.08545v1" }
  ]
  theorems := [
    Cslib.Complexity.DelayedNetwork.dynamicallyConsistent_pspaceComplete
  ]
  corollaries := [
    Cslib.Complexity.DelayedNetwork.dynamicallyConsistent_reducible,
    Cslib.Complexity.ConditionalNetwork.delayed_one_pspaceHard
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-27, at commit fa89ffb01ee8785b6a68df98b1954bcdc56c24bc, \
    recorded on #23394 \
    (https://github.com/cslib-community/cslib-frontier/pull/23394#issuecomment-8127005100). \
    It read Definitions 5-23, Section 3.1 and the statements of Theorems 14 and 24 of the first \
    source, and Definitions 5-14, Section III up to the strategy in Lemma 2 and the statement of \
    Theorem 1 of the second. \
    It did not build the code."
  scope := "The input is a finite network with integer bounds and a positive integer e, all in \
    binary. The question is whether there is a strategy that meets all constraints and uses an \
    observation only after at least the time e. Each proposition has its own observation, and only \
    constraints have labels. One time-point is at time 0, no time is negative, and all times are \
    at most some horizon. Times lie in any linearly ordered commutative ring, such as the real \
    numbers. The first source gives the conversion used for membership and notes that it takes \
    linearly many operations; it does not state the complexity of the problem. Here the conversion \
    is in polynomial time on Turing machines. Hardness follows from the reduction of the second \
    source, whose Theorem 1 is for observations that can be used at any later time; that it also \
    works here is not in the source. By the second corollary the problem is hard even if e is \
    always 1. Rational bounds and reaction times are not part of the input."
