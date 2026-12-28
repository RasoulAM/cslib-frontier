/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.LoadBalancing.Basic
import CslibFrontier.GameTheory.LoadBalancing.MixedNash
import CslibFrontier.GameTheory.LoadBalancing.PureNash
import CslibFrontier.GameTheory.LoadBalancing.PurePoA

/-!
# Result registry entries for selfish load-balancing games
-/

open Cslib.GameTheory
open Cslib.GameTheory.LoadBalancingGame

register_result "load-balancing-pure-nash-characterization" where
  title := "Pure Nash equilibrium characterization and scheduling agreement for selfish \
    load-balancing games"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Proposition 20.2 (with Eq. (20.1))",
      locator := "Section 20.1.1, p. 519" },
    { paper := KoutsoupiasPapadimitriou1999,
      theorem := "Section 2 pure/mixed Nash equilibrium condition Eq. (2) and volume lower bound \
        on opt",
      locator := "Section 2, p. 4 (STACS 1999, p. 407)" }
  ]
  theorems := [
    LoadBalancingGame.isPureNash_iff,
    LoadBalancingGame.sum_weight_le_sum_speed_mul_optMakespan,
    LoadBalancingGame.IsIdentical.makespan_eq_scheduling,
    LoadBalancingGame.IsIdentical.optMakespan_eq_scheduling
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking (NRTV \
    2007, Ch. 20, Section 20.1.1, Proposition 20.2 and Eq. (20.1), p. 519) and Koutsoupias and \
    Papadimitriou (STACS 1999, Section 2, p. 4 / proc. p. 407): pure Nash characterization and \
    speed-weighted volume lower bound match both primary sources, and scheduling agreement is a \
    clean internal bridge. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://cgi.di.uoa.gr/~elias/publications/paper-kp99.pdf (SHA-256 \
    bbefdbb3b2835994)."
  scope := "Over uniformly related load-balancing games LoadBalancingGame ι M with finite jobs \
    [Fintype ι] [DecidableEq ι], decidable machines [DecidableEq M], nonnegative job weights, \
    and strictly positive machine speeds: characterizes CostGame.IsPureNash via load A (A i) ≤ \
    load A k + weight i / speed k for all k ≠ A i ([Vocking2007]), proves the \
    speed-weighted volume lower bound on optMakespan, and identifies load, makespan, and \
    optMakespan on identical Fin n / Fin m instances with Cslib.Algorithms.Lean.Scheduling."

register_result "load-balancing-fip-pos-one" where
  title := "Finite improvement property, pure Nash existence, and price of stability 1 on \
    uniformly related machines"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Proposition 20.3 and p. 520 makespan/PoS remark",
      locator := "Chapter 20, Section 20.1.1, pp. 519-520" }
  ]
  theorems := [
    LoadBalancingGame.hasFIP,
    LoadBalancingGame.exists_isPureNash,
    LoadBalancingGame.exists_isPureNash_makespan_eq_optMakespan
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking (NRTV \
    2007, Ch. 20, Section 20.1.1, Proposition 20.3 and p. 520 makespan/PoS remark, pp. 519-520): \
    all three LoadBalancingGame theorems match Proposition 20.3 and the p. 520 remark cleanly \
    (extending uniformly related games to allow zero-weight jobs). Unrelated-machine FIP and PoS \
    = 1 were split out into load-balancing-unrelated-fip-pos-one because Vocking2007 studies \
    uniformly related machines only. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Establishes CostGame.HasFIP, pure Nash equilibrium existence, and price of stability 1 \
    (existence of a pure Nash equilibrium with makespan equal to optMakespan) for all finite \
    uniformly related load-balancing games including zero-weight jobs (via lexicographic descent \
    on sorted machine loads with CostGame.socialCost tie-breaking; [Vocking2007], Proposition \
    20.3 and p. 520). Unrelated-machine FIP and PoS = 1 are registered separately in \
    load-balancing-unrelated-fip-pos-one."

register_result "load-balancing-unrelated-fip-pos-one" where
  title := "Finite improvement property and price of stability 1 on positive unrelated machines"
  topic := "game theory"
  original := true
  sources := []
  theorems := [
    UnrelatedLoadBalancingGame.hasFIP_of_pos,
    UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_optMakespan_of_pos
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): verified both \
    UnrelatedLoadBalancingGame theorems in CslibFrontier/GameTheory/LoadBalancing/PureNash.lean \
    (lines 171 and 184) are mathematically sound via lexicographic descent on sorted machine \
    loads under strictly positive processing times, and confirmed Vocking (NRTV 2007, Ch. 20, \
    pp. 517-542; https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf, \
    SHA-256 83084d9996024ca9) never defines or analyzes unrelated machines; split from \
    load-balancing-fip-pos-one as an independent formulation (original := true, sources := [])."
  scope := "For finite unrelated load-balancing games UnrelatedLoadBalancingGame with strictly \
    positive processing times (∀ i j, 0 < U.procTime i j), proves CostGame.HasFIP via \
    lexicographic descent on descending sorted machine loads and deduces price of stability 1 \
    (existence of a pure Nash equilibrium with makespan equal to optMakespan). Registered as an \
    independent formulation (original := true, sources := []) because Vocking (NRTV 2007, Ch. 20) \
    studies uniformly related machines only."

register_result "load-balancing-max-weight-best-response-convergence" where
  title := "Linear-step convergence of max-weight best-response dynamics on identical machines"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Theorem 20.6",
      locator := "Chapter 20, Section 20.2.2, p. 524" }
  ]
  theorems := [
    LoadBalancingGame.IsIdentical.maxWeightBestResponse_injective,
    LoadBalancingGame.IsIdentical.maxWeightBestResponse_length_le,
    LoadBalancingGame.IsIdentical.exists_maxWeightBestResponse_isPureNash
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking2007 \
    (CUP 2007, Ch. 20, Section 20.2.2, Theorem 20.6, p. 524): all three theorems faithfully \
    formalize injectivity of moving jobs, the |ι|-step bound, and convergence to pure Nash \
    equilibrium on identical machines. EvenDarKesselmanMansour2003 (ICALP 2003 LNCS 2719, pp. \
    502-513) is paywalled and not directly retrieved (extended journal PDF convergence.pdf, \
    Section 5, Theorem 5.4, p. 11 was inspected). Uninspected historical credit omitted from \
    sources: EvenDarKesselmanMansour2003. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); https://www.cs.tau.ac.il/~fiat/cgt08/convergence.pdf (SHA-256 \
    0feed2fc27ce1b9c)."
  scope := "For any finite job set [Fintype ι] and finite nonempty identical machine set \
    (G.IsIdentical), every sequence of max-weight best-response steps activates each job at most \
    once (Function.Injective move), has length at most |ι|, and reaches a pure Nash equilibrium \
    from any initial assignment A₀ in at most |ι| steps ([EvenDarKesselmanMansour2003]; \
    [Vocking2007])."

register_result "load-balancing-lpt-pure-nash" where
  title := "Graham's LPT rule produces a pure Nash equilibrium on uniformly related and identical \
    machines"
  topic := "game theory"
  sources := [
    { paper := FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002,
      theorem := "Theorem 2 (algorithm A_pure)",
      locator := "Section 3, p. 7 of ICALP 2002 PDF (LNCS 2380, pp. 123-134)" },
    { paper := Graham1969,
      theorem := "Theorem 2, equation (7)",
      locator := "Section 5, p. 421 (SIAM J. Appl. Math. 17(2), pp. 416-429)" },
    { paper := Vocking2007,
      theorem := "Theorem 20.10",
      locator := "Chapter 20, Section 20.3.2, pp. 528-529" }
  ]
  theorems := [
    LoadBalancingGame.IsRelatedLPT.isPureNash,
    LoadBalancingGame.exists_isPureNash_of_lptOrder,
    LoadBalancingGame.IsIdentical.isRelatedLPT_iff_isListSchedule,
    LoadBalancingGame.IsIdentical.isPureNash_lptSchedule,
    LoadBalancingGame.IsIdentical.makespan_lptSchedule_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking2007 \
    (CUP 2007, Ch. 20, Section 20.3.2, Theorem 20.10, pp. 528-529), \
    FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002 (12-page ICALP 2002 LNCS author PDF \
    hosted at paper-fkkms09.pdf with references through June 2002, matching LNCS 2380 pp. 123-134; \
    Section 3, Theorem 2, p. 7), and Graham1969 (SIAM J. Appl. Math. 17(2), Section 5, Theorem 2 \
    eq. (7), p. 421): all five theorems faithfully formalize related-machine LPT pure Nash \
    existence and Graham's 4/3 - 1/(3m) makespan bound. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); https://cgi.di.uoa.gr/~elias/papers/paper-fkkms09.pdf (SHA-256 \
    fe5a0db7c3218ec4); https://mathweb.ucsd.edu/~ronspubs/69_02_multiprocessing.pdf (SHA-256 \
    055b9ceff0246710)."
  scope := "On uniformly related machines with Fin n jobs sorted by non-increasing weight, greedy \
    post-insertion load minimization (IsRelatedLPT) produces a pure Nash equilibrium \
    ([FotakisKontogiannisKoutsoupiasMavronicolasSpirakis2002]; [Vocking2007]). On \
    Fin m identical machines with [NeZero m], IsRelatedLPT coincides with \
    Scheduling.IsListSchedule and Graham's computable Scheduling.lptSchedule is itself a pure \
    Nash equilibrium achieving makespan ≤ (4 / 3 - 1 / (3m)) * optMakespan ([Graham1969])."

register_result "load-balancing-identical-pure-poa" where
  title := "Exact 2m / (m + 1) pure price of anarchy and tightness on m identical machines"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Theorem 20.5 and Exercises 20.1, 20.2, 20.6(a)",
      locator := "Chapter 20, Section 20.2.1, pp. 522-523, and Exercises, p. 542 (see also §20.7, \
        p. 539)" }
  ]
  theorems := [
    LoadBalancingGame.IsIdentical.makespan_le_of_isPureNash,
    LoadBalancingGame.IsIdentical.makespan_lt_two_mul_of_isPureNash,
    LoadBalancingGame.IsIdentical.makespan_le_four_thirds_of_isPureNash,
    LoadBalancingGame.isPureNash_finnHorowitzTightNE,
    LoadBalancingGame.makespan_finnHorowitzTightNE_eq_ratio,
    LoadBalancingGame.IsIdentical.makespan_eq_opt_of_three_jobs_two_machines,
    LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking2007 \
    (CUP 2007, Ch. 20, Section 20.2.1 Theorem 20.5 pp. 522-523 and Exercises 20.1, 20.2, 20.6(a) \
    p. 542): all seven theorems match Vocking2007 verbatim. FinnHorowitz1979 (BIT 19(3), pp. \
    312-320) is paywalled and remains unverified directly (historical attribution confirmed via \
    Vocking2007 Section 20.7 p. 539). Uninspected historical credit omitted from sources: \
    FinnHorowitz1979. Pinned source: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608)."
  scope := "For finite jobs on m = |M| ≥ 1 identical machines (G.IsIdentical), every pure Nash \
    equilibrium A satisfies makespan A ≤ (2m / (m + 1)) * optMakespan ([FinnHorowitz1979]; \
    [Vocking2007]), matched with equality for every m ≥ 1 on the explicit 2m-job \
    instance finnHorowitzTight m ([Vocking2007]). Also proves optimality of all \
    pure Nash equilibria for 3 jobs on 2 identical machines and the additive \
    small-job bound optMakespan + (1 - 1 / m) * B when ∀ i, weight i ≤ B ([Vocking2007])."

register_result "load-balancing-two-related-golden-ratio-poa" where
  title := "Exact golden-ratio pure price of anarchy on two uniformly related machines"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Exercise 20.3(a)-(b)",
      locator := "Chapter 20, Exercises, p. 542" }
  ]
  theorems := [
    LoadBalancingGame.makespan_le_goldenRatio_mul_optMakespan,
    LoadBalancingGame.isPureNash_goldenRatioTightNE,
    LoadBalancingGame.makespan_goldenRatioTightNE
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking (NRTV \
    2007, Ch. 20, Exercise 20.3(a)-(b), p. 542): all three theorems faithfully formalize the exact \
    golden-ratio pure PoA on two uniformly related machines, generalizing part (b) to arbitrary \
    finite job sets (explicitly stated in scope). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For any finite set of jobs on Fin 2 uniformly related machines, every pure Nash \
    equilibrium satisfies makespan A ≤ ((1 + √5) / 2) * optMakespan, and the 2-job instance \
    goldenRatioTight attains exact equality ((1 + √5) / 2) * optMakespan ([Vocking2007])."

register_result "load-balancing-related-pure-poa-log-over-log-log" where
  title := "Factorial and O(log m / log log m) pure price of anarchy on uniformly related machines"
  topic := "game theory"
  sources := [
    { paper := Vocking2007,
      theorem := "Theorem 20.7 and Lemma 20.8",
      locator := "Chapter 20, Section 20.3.1, Theorem 20.7 and Lemma 20.8, pp. 525-527" }
  ]
  theorems := [
    LoadBalancingGame.card_speedPrefix_ge,
    LoadBalancingGame.factorial_le_card_of_makespan_ge,
    LoadBalancingGame.makespan_le_log_div_log_log_mul_optMakespan
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking (NRTV \
    2007, Chapter 20, Section 20.3.1, Theorem 20.7 and Lemma 20.8, pp. 525-527): all 6 points \
    match card_speedPrefix_ge, factorial_le_card_of_makespan_ge, and \
    makespan_le_log_div_log_log_mul_optMakespan with explicit constant 4 log m / log log m + 3 for \
    m >= 3. CzumajVocking2002 (SODA 2002, pp. 413-420) is paywalled/unavailable. Uninspected \
    historical credit omitted from sources: CzumajVocking2002. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For finite uniformly related load-balancing games on M, proves the speed-prefix \
    chain bound (k + 1) * #(L_{k+1}) ≤ #(L_k) ([Vocking2007]), the factorial bound \
    (c + 1) * optMakespan ≤ makespan A → c! ≤ |M|, and for 3 ≤ |M| the explicit bound \
    makespan A ≤ (4 * log |M| / log (log |M|) + 3) * optMakespan ([CzumajVocking2002]; \
    [Vocking2007])."

register_result "load-balancing-unrelated-unbounded-pure-poa" where
  title := "Unbounded pure price of anarchy on two unrelated machines"
  topic := "game theory"
  original := true
  sources := []
  theorems := [
    UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_mul_optMakespan
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): verified \
    UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_mul_optMakespan in \
    CslibFrontier/GameTheory/LoadBalancing/PurePoA.lean (line 667) is mathematically sound and \
    confirmed Vocking (NRTV 2007, Ch. 20, pp. 517-542; \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf, SHA-256 \
    83084d9996024ca9) studies uniformly related machines only; removed Vocking2007 and \
    reclassified as an independent formulation (original := true, sources := []) of the standard \
    folklore 2-job, 2-machine construction."
  scope := "Folklore 2-job, 2-machine unrelated load-balancing lower-bound construction: for \
    every K ≥ 1, constructs an UnrelatedLoadBalancingGame with diagonal processing time K and \
    off-diagonal processing time 1 having optMakespan = 1 and a pure Nash equilibrium of \
    makespan K * optMakespan. Registered as an independent formulation (original := true, \
    sources := []) because Vocking (NRTV 2007, Ch. 20) studies uniformly related machines only."

register_result "load-balancing-mixed-nash-characterization-and-uniqueness" where
  title := "Mixed Nash deviation-cost characterization and uniqueness of totally mixed Nash \
    equilibria"
  topic := "game theory"
  sources := [
    { paper := KoutsoupiasPapadimitriou1999,
      theorem := "Section 2, Equations (2) and (8)",
      locator := "STACS 99 PDF (poa.pdf), Section 2, pp. 4 and 6" },
    { paper := MavronicolasSpirakis2001,
      theorem := "Theorem 14 (uniqueness of fully mixed Nash equilibrium)",
      locator := "STOC 2001 Extended Abstract (NASH.pdf), Section 4, p. 514 (PDF p. 6)" },
    { paper := Vocking2007,
      theorem := "Equation (20.1), Proposition 20.1, Exercises 20.4(a)-(b), and Exercise 20.5",
      locator := "Chapter 20, Section 20.1.1, p. 519, and Exercises, p. 542" }
  ]
  theorems := [
    LoadBalancingGame.deviationCost_toCostGame,
    LoadBalancingGame.isMixedNash_iff,
    LoadBalancingGame.eq_of_isTotallyMixedNash,
    LoadBalancingGame.exists_isTotallyMixedNash_twoUnitRelated_iff,
    LoadBalancingGame.isTotallyMixedNash_twoUnitRelated_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Vocking2007 \
    (CUP 2007, Ch. 20, Section 20.1.1 Eq. (20.1) and Prop. 20.1 p. 519, Exercises 20.4(a)-(b) and \
    20.5 p. 542), KoutsoupiasPapadimitriou1999 (STACS 99 PDF, Section 2 Eqs. (2) and (8), pp. 4 \
    and 6), and MavronicolasSpirakis2001 (STOC 2001 PDF, Section 4 Theorem 14, p. 514): all five \
    theorems faithfully formalize expected deviation cost, mixed NE support characterization, FMNE \
    uniqueness (with explicit w_i > 0 and |ι| != 1 hypotheses), and the two-unit-job \
    related-machine FMNE characterization. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); http://www.cs.yale.edu/homes/jf/poa.pdf (SHA-256 \
    64b8aec2c5b27c0f); \
    https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/worsteql.pdf (SHA-256 \
    7fb9baf1d220d05c); http://www.cs.ucy.ac.cy/~mavronic/pdf/NASH.pdf (SHA-256 6cf611beae52421a)."
  scope := "Proves the closed-form expected deviation cost E[ℓ_j] + (1 - p_i^j) * w_i / s_j and \
    mixed Nash support characterization ([Vocking2007]), uniqueness of totally \
    mixed Nash equilibria whenever all job weights are strictly positive and |ι| ≠ 1 \
    ([MavronicolasSpirakis2001]; [Vocking2007]), and the exact 1 / 2 < s < 2 \
    characterization and closed form for 2 unit jobs on 2 related machines of speeds (1, s) \
    ([Vocking2007])."

register_result "load-balancing-kp-two-identical-mixed-poa" where
  title := "Koutsoupias-Papadimitriou exact 3 / 2 mixed price of anarchy on two identical machines"
  topic := "game theory"
  sources := [
    { paper := KoutsoupiasPapadimitriou1999,
      theorem := "Theorems 1 and 2 (Section 2, two identical links)",
      locator := "STACS 99 PDF (poa.pdf), Section 2, pp. 5-6 \
        (LNCS 1563, pp. 404-413; also 2009 CSR §3 Theorems 1-2)" }
  ]
  theorems := [
    LoadBalancingGame.IsIdentical.expectedMakespan_le_three_halves_mul_optMakespan,
    LoadBalancingGame.isMixedNash_kpTwoUnitUniform,
    LoadBalancingGame.expectedMakespan_kpTwoUnitUniform
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KoutsoupiasPapadimitriou1999 (STACS 99 PDF, Section 2, Theorems 1 and 2, pp. 5-6): all three \
    theorems faithfully formalize the 3/2 mixed PoA upper bound on two identical machines and the \
    2-unit-job uniform mixed NE tightness witness. Removed extraneous Vocking2007 from sources \
    after full-text inspection of NRTV Ch. 20 (pp. 517-542) confirmed it does not state or prove \
    this bound or witness. Pinned sources: http://www.cs.yale.edu/homes/jf/poa.pdf (SHA-256 \
    64b8aec2c5b27c0f); \
    https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/worsteql.pdf (SHA-256 \
    7fb9baf1d220d05c); \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608)."
  scope := "For any finite set of jobs with nonnegative weights on 2 identical machines, every \
    mixed Nash equilibrium p satisfies expectedMakespan p ≤ (3 / 2) * optMakespan \
    ([KoutsoupiasPapadimitriou1999]), attained with equality by the uniform mixed equilibrium on \
    2 unit jobs (kpTwoUnit / kpTwoUnitUniform)."
