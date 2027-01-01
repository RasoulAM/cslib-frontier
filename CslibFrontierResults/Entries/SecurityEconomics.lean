/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Security.Interdependent
import CslibFrontier.GameTheory.Security.SystemReliability

/-!
# Collected results: Economics of security — system reliability and interdependent security games
-/

register_result "varian-system-reliability-equilibria-and-welfare" where
  title := "Equilibria, underprovision, wrong-agent allocation, group-size comparative statics, \
    and liability internalization in Varian's total-effort, weakest-link, and best-shot system \
    reliability games"
  topic := "game theory"
  sources := [
    { paper := Varian2004,
      theorem := "Facts 1, 2, 3, 4, 5, 7, 8, and 9, and §3.3 best-shot analysis",
      locator := "§§3.1-7.2, pp. 3-11" }
  ]
  theorems := [
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_totalEffortGame_iff,
    Cslib.GameTheory.SystemReliabilitySpec.eq_single_of_isPureNash_totalEffortGame,
    Cslib.GameTheory.SystemReliabilitySpec.socialCost_totalEffortGame_single_le,
    Cslib.GameTheory.SystemReliabilitySpec.totalEffort_le_socialOpt_of_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.totalEffort_lt_socialOpt_of_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.wrongAgent_support_disjoint,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_weakestLinkGame_const_inf,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_weakestLinkGame_iff,
    Cslib.GameTheory.SystemReliabilitySpec.cost_weakestLinkGame_const_inf_le_of_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.weakestLink_socialOpt_le_totalEffort_socialOpt,
    Cslib.GameTheory.SystemReliabilitySpec.prob_weakestLink_socialOpt_le_prob_totalEffort_socialOpt,
    Cslib.GameTheory.SystemReliabilitySpec.prob_weakestLink_socialOpt_lt_prob_totalEffort_socialOpt,
    Cslib.GameTheory.SystemReliabilitySpec.prob_totalEffort_le_of_subset_of_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.prob_weakestLink_le_of_subset_of_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.identicalAgents_weakestLink_socialOpt_isPureNash,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_totalEffortLiabilityGame_single,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_weakestLinkStrictLiabilityGame_iff,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_weakestLinkStrictLiabilityGame_of_ratio_eq,
    Cslib.GameTheory.SystemReliabilitySpec.not_isPureNash_weakestLinkStrictLiabilityGame_socialOpt,
    Cslib.GameTheory.SystemReliabilitySpec.weakestLink_lt_socialOpt_of_isPureNash_strictLiability,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_weakestLinkNegligenceGame_const,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_bestShotGame_single_iff,
    Cslib.GameTheory.SystemReliabilitySpec.isPureNash_bestShotGame_champion,
    Cslib.GameTheory.SystemReliabilitySpec.exists_eq_single_of_isPureNash_bestShotGame
  ]
  review := .recorded
  reviewNote := "Prior separate-context AI primary-source check against Varian2004 (Nov 30, 2004 \
    author manuscript, https://people.ischool.berkeley.edu/~hal/Papers/2004/reliability, SHA-256 \
    48789bac7b4855b4, Sections 3.1-7.2, pp. 3-11) confirmed the original 18 theorems and flagged \
    the missing Fact 4 probability-of-success bound and Fact 9 weakest-link mutual \
    strict-liability inadequacy result. The newly added Fact 4 probability corollaries and Fact 9 \
    mutual strict-liability theorems (eqs. (7)-(13), pp. 10-11) remain at .recorded awaiting a \
    separate-context delta primary-source check."
  scope := "Finite player sets [Fintype ι] choosing nonnegative continuous efforts x : ι → ℝ≥0 in \
    CostGame minimization form val i * (1 - prob (agg x)) + unitCost i * x i (strategically \
    equivalent to maximizing Varian's expected net payoff val i * prob (agg x) - unitCost i * x i \
    up to the profile-independent constant val i, surveyed qualitatively in \
    Anderson-Moore-Nagaraja-Ozment 2007, Chapter 25, §25.2.1, printed p. 635), allowing boundary \
    corner standalone optima xBar i = 0 as well as interior first-order optima via \
    isStandaloneOpt_of_hasDerivAt. isPureNash_weakestLinkGame_iff explicitly records \
    [Nontrivial ι] (|ι| ≥ 2) for the [0, inf_i xBar i] continuum, since |ι| = 1 admits only \
    xBar i₀; Fact 4 covers both effort (zOpt ≤ xOpt) and probability of success: given \
    [Nontrivial ι] (|ι| ≥ 2), positive unit costs (∀ i, 0 < R.unitCost i), positive aggregate \
    valuation (0 < ∑ i, R.val i), and the two standalone social optima zOpt and xOpt, both \
    zOpt ≤ xOpt and R.prob zOpt ≤ R.prob xOpt need no interiority or monotonicity premise, while \
    strictly R.prob zOpt < R.prob xOpt additionally assumes an interior total-effort optimum \
    0 < xOpt with DifferentiableAt ℝ R.prob xOpt (without requiring monotonicity of R.prob or an \
    explicit FOC hypothesis); Fact 5 is proved on equilibrium system \
    reliability prob (totalEffort _) and prob (weakestLink _) across sub-populations S ⊆ T via \
    SystemReliabilitySpec.restrict; Fact 8 (totalEffortLiabilityGame, §7.1, pp. 8-9) models \
    Varian's decoupled Pigouvian failure fine on a least-cost avoider iMin paid outside the game \
    (no transfer to other agents, matching Fact 8 rather than the subsequent strict-liability \
    remark, so off-equilibrium socialCost exceeds totalEffortGame.socialCost by that fine); \
    Fact 9 covers both §7.2 mutual strict liability \
    (weakestLinkStrictLiabilityGame, using budget-balanced 1 / (|ι| - 1) cross-compensation that \
    reduces identically to Varian's two-agent eqs. (7)-(11) for |ι| = 2: given [Nontrivial ι] and \
    positive unit costs, balanced strict-liability valuation-cost ratios (v_1 * c_1 = v_2 * c_2 \
    for |ι| = 2) make any social optimum zOpt a pure Nash equilibrium; under asymmetric ratios, \
    positive unit costs, and 0 < zOpt with HasDerivAt R.prob P' zOpt satisfying the interior \
    social FOC (∑ i, R.val i) * P' = ∑ i, R.unitCost i, fun _ => zOpt is not pure Nash; and under \
    asymmetric ratios, positive unit costs, strict concavity of R.prob on [0, ∞), and a positive \
    differentiable social optimum 0 < zOpt with DifferentiableAt ℝ R.prob zOpt, every pure Nash \
    equilibrium strictly underprovides effort with strictly higher social cost, since asymmetry \
    alone permits a zero-effort social optimum zOpt = 0 that is also pure Nash) and the §7.2 \
    budget-balanced compensatory negligence due-care rule (weakestLinkNegligenceGame, where \
    compliant agents bear zero failure loss whenever any peer is negligent and negligent agents \
    split (∑ j, R.val j) * (1 - R.prob (weakestLink x)) equally across {k | x k < zDue}, \
    preserving socialCost = weakestLinkGame.socialCost on every profile via \
    socialCost_weakestLinkNegligenceGame, matching Varian's §7.2 unilateral-deviation payoff at \
    singleton negligent sets, and making fun _ => zOpt pure Nash for any social optimum zOpt \
    under 0 ≤ R.val i, 0 ≤ R.unitCost i, and R.prob zOpt ≤ 1). \
    SystemReliabilitySpec places no condition on prob: the pure-Nash results for Facts 1, 2, 3, \
    5, 7, and 8 assume prob strictly concave on [0, ∞) and positive valuations; Fact 5 also \
    assumes prob nondecreasing; in Fact 9, none of the mutual strict-liability theorems \
    (isPureNash_weakestLinkStrictLiabilityGame_iff, \
    isPureNash_weakestLinkStrictLiabilityGame_of_ratio_eq, \
    not_isPureNash_weakestLinkStrictLiabilityGame_socialOpt, \
    weakestLink_lt_socialOpt_of_isPureNash_strictLiability) assume valuation positivity \
    (isPureNash_weakestLinkStrictLiabilityGame_iff assumes [Nontrivial ι], strict concavity, \
    positive unit costs, and standalone strict-liability optima xHat, while 0 < ∑ i, R.val i is \
    derived automatically in weakestLink_lt_socialOpt_of_isPureNash_strictLiability from strict \
    concavity, positive unit costs, and the positive differentiable social optimum 0 < zOpt with \
    DifferentiableAt ℝ R.prob zOpt, without standalone strict-liability optima or an explicit \
    FOC); and \
    exists_eq_single_of_isPureNash_bestShotGame assumes prob strictly concave and positive unit \
    costs. \
    Original robust ((∑ i, c_i) / c_min) / |ι| Price-of-Anarchy bounds are kept separate from \
    this entry. Sequential two-player moves (§8, Facts 10-12, pp. 11-13), adversaries (§9, \
    pp. 13-14), combined sum-of-efforts and weakest-link technologies (§10, pp. 14-15), and \
    imperfect-information future work (§11, p. 15) are not covered."

register_result "kunreuther-heal-interdependent-security-and-tipping" where
  title := "Contagion limits, symmetric pure Nash equilibria, Pigouvian taxation, and tipping \
    cascades in Kunreuther-Heal interdependent security games"
  topic := "game theory"
  sources := [
    { paper := KunreutherHeal2003,
      theorem := "Proposition 1, Corollary 1, §2 symmetry of pure Nash equilibria (proved for \
        n = 2 and conjectured for general n on p. 9), and §3 Pigouvian non-investment tax",
      locator := "§§2-3, NBER Feb 2002 PDF pp. 3-13 (J. Risk Uncertain. 26(2-3), 231-249)" },
    { paper := HealKunreuther2007,
      theorem := "Definitions 1-2, Theorems 1, 2, and 3 (corrected reluctance-alignment \
        hypothesis), and §5.2 multi-round tipping cascades",
      locator := "§§3 (pp. 6-10) and 5.2 (pp. 15-17), and Appendix (pp. 20-21), \
        Wharton Nov 2006 PDF (Risk Analysis 27(3), 621-634)" }
  ]
  theorems := [
    Cslib.GameTheory.InterdependentSecuritySpec.isPureNash_toCostGame_iff,
    Cslib.GameTheory.InterdependentSecuritySpec.isPureNash_iterate_bestResponse_bot,
    Cslib.GameTheory.InterdependentSecuritySpec.exists_isPureNash,
    Cslib.GameTheory.InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto,
    Cslib.GameTheory.InterdependentSecuritySpec.IsCriticalCoalition.tipsAll,
    Cslib.GameTheory.InterdependentSecuritySpec.isPureNash_allTrue_of_tipsAll,
    Cslib.GameTheory.InterdependentSecuritySpec.isCriticalCoalition_of_higher_contagion,
    Cslib.GameTheory.symmetricIDSSpec_cost_allFalse_eq_geom_sum,
    Cslib.GameTheory.symmetricIDSSpec_criticalCost_eq_geom_sum,
    Cslib.GameTheory.tendsto_symmetricIDSSpec_cost_allFalse_atTop,
    Cslib.GameTheory.eventually_not_dominant_invest_symmetricIDSSpec,
    Cslib.GameTheory.eq_const_of_isPureNash_symmetricIDSSpec,
    Cslib.GameTheory.isCoarseCorrelatedEquilibrium_symmetricIDSSpec_taxed_unique
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    KunreutherHeal2003 (NBER Feb 2002 PDF, Sections 2-3, pp. 3-13) and HealKunreuther2007 \
    (Wharton Nov 2006 PDF, Sections 3 pp. 6-10, 5.2 pp. 15-17, and Appendix pp. 20-21): all 13 \
    theorems are mathematically sound and faithfully formalize the results (including the \
    disclosed reluctance-alignment repair to HealKunreuther2007 Theorem 3 with Fin 3/Fin 4 \
    counterexamples); extended HealKunreuther2007 locator to include pp. 17 and 21 and clarified \
    that KunreutherHeal2003 Sec. 2 p. 9 proves pure-NE symmetry for n = 2 and conjectures it for \
    n > 2. Pinned sources: https://users.nber.org/~confer/2002/insw02/kunreuther.pdf (SHA-256 \
    4e9c1f53919ee2fa); \
    https://repository.upenn.edu/server/api/core/bitstreams/deed4e9e-2751-441c-82fb-1b7c426dd954/content \
    (SHA-256 15d6d58af75f9bcb)."
  scope := "Finite Class 1 (partial-protection) binary interdependent security games \
    (CostGame ι (fun _ => Bool)) with non-additive direct and peer-contagion losses (surveyed \
    qualitatively in Anderson-Moore-Nagaraja-Ozment 2007, Chapter 25, §25.2.1, printed p. 635). \
    eq_const_of_isPureNash_symmetricIDSSpec proves pure-NE symmetry for arbitrary finite n \
    (resolving the general-n conjecture in Kunreuther-Heal 2003, §2, p. 9). For \
    Heal-Kunreuther (2007) Theorem 3, isCriticalCoalition_of_higher_contagion adds \
    normalized-reluctance alignment c_k / (p_k L_k) ≤ c_j / (p_j L_j) on replaced vs. replacing \
    agents (automatic for homogeneous (p, L, c)), correcting an omitted k ∈ M' \\ M case in \
    Appendix eq. (17) (pp. 20-21) witnessed by checked Fin 3 and Fin 4 counterexamples in \
    CslibFrontierTests.GameTheory.SecurityEconomics. Original extensions in the same module \
    (public-signal correlated equilibria, the 2-agent mixed-vs-correlated strict cost gap, \
    Roughgarden (1, μ)-smoothness CCE Price of Anarchy, and the 1 + n q Prisoner's Dilemma \
    social-cost ratio) are omitted from this source-attributed entry. Insurance, \
    bankruptcy/limited liability, multi-period discounting, endogenous direct-loss risks (§4, \
    pp. 11-12), and Class 2 complete protection (§6, pp. 17-19) are not covered."
