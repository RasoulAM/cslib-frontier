/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Mechanism.MultiParamRevenueEquivalence
import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaiteReduction

/-!
# Collected results: VCG, Gibbard–Satterthwaite, revelation principles, and revenue equivalence
-/

open Cslib.GameTheory

register_result "gibbard-satterthwaite-single-monotonicity" where
  title := "Single-voter monotonicity is equivalent to strategy-proofness"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Proposition 9.6",
      locator := "§9.2.4, p. 214" }
  ]
  theorems := [
    SocialChoice.SocialChoiceFunction.isSingleMonotone_iff_isStrategyProof,
    SocialChoice.SocialChoiceFunction.isSingleMonotone_iff_isMaskinMonotone
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 9, Section 9.2.4, Definitions 9.4-9.5 and \
    Proposition 9.6 (p. 214). Statement matches verbatim (accounting for Nisan's reversed \
    preference notation), with isSingleMonotone_iff_isMaskinMonotone scoped as a derived \
    finite-electorate corollary. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Proposition 9.6 proves that single-voter monotonicity (Definition 9.5) is equivalent \
    to strategy-proofness (incentive compatibility) on arbitrary voter and alternative types \
    (isSingleMonotone_iff_isStrategyProof); isSingleMonotone_iff_isMaskinMonotone is a derived \
    finite-electorate [Finite V] corollary composing Proposition 9.6 with the library's \
    isStrategyProof_iff_isMaskinMonotone. Note that Nisan's x ≺ y denotes 'y preferred to x' \
    (Prefers y x)."

register_result "gibbard-satterthwaite-nisan-swf-order" where
  title := "Nisan's pairwise-top extension defines a strict social welfare function"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Lemma 9.10",
      locator := "§9.2.4, p. 215" }
  ]
  theorems := [
    SocialChoice.SocialChoiceFunction.nisanSWF_antisymm,
    SocialChoice.SocialChoiceFunction.toWeakRanking_nisanRanking
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan2007 (CUP \
    2007, Ch. 9, Section 9.2.4, Definition 9.9 pp. 214-215 and Lemma 9.10 p. 215): \
    nisanSWF_antisymm and toWeakRanking_nisanRanking (together with nisanSWF and nisanRanking) \
    faithfully formalize that Nisan's pairwise-top extension of any strategy-proof surjective \
    social choice function on a finite electorate defines a strict linear social welfare function. \
    Pinned source: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608)."
  scope := "For finite V and any strategy-proof social choice function f onto A, Nisan's \
    extension nisanSWF (a ≽_P b ↔ f (P.toTopSet {a, b}) = a, Definition 9.9) defines a total, \
    transitive, antisymmetric weak ranking—equivalently a strict Ranking A via nisanRanking."

register_result "gibbard-satterthwaite-nisan-swf-properties" where
  title := "Nisan's induced social welfare function is Pareto, IIA, and preserves dictators"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Lemma 9.11",
      locator := "§9.2.4, p. 215" }
  ]
  theorems := [
    SocialChoice.SocialChoiceFunction.nisanSWF_isPareto,
    SocialChoice.SocialChoiceFunction.nisanSWF_isPareto_of_nontrivial,
    SocialChoice.SocialChoiceFunction.nisanSWF_isIIA,
    SocialChoice.SocialChoiceFunction.nisanSWF_isDictator_iff,
    SocialChoice.SocialChoiceFunction.nisanSWF_isDictatorial_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 9, Section 9.2.4, Lemma 9.11 (p. 215; with \
    Definitions 9.2, 9.7, 9.9 on pp. 212-215). All five theorems match Lemma 9.11 (discharging \
    implicit n >= 1 via [Nonempty V] or [Nontrivial A] and strengthening non-dictatorship to iff). \
    Pinned source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf \
    (SHA-256 83084d9996024ca9)."
  scope := "For finite V and any strategy-proof social choice function f onto A, Nisan's \
    extension nisanSWF (a ≽_P b ↔ f (P.toTopSet {a, b}) = a, Definition 9.9) satisfies \
    unanimity / weak Pareto (under [Nonempty V] or [Nontrivial A], discharging the source's \
    implicit n ≥ 1 assumption when |A| = 1) and independence of irrelevant alternatives. \
    Where Lemma 9.11 concludes non-dictatorship of F given non-dictatorship of f (using one \
    direction), nisanSWF_isDictator_iff and nisanSWF_isDictatorial_iff give the strengthening \
    to a full equivalence (↔) between dictators of nisanSWF and dictators of f."

register_result "vcg-groves-dsic-restricted-domain" where
  title := "Groves and VCG mechanisms are DSIC on restricted valuation domains"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Theorem 9.17",
      locator := "§9.3.3, p. 219" }
  ]
  theorems := [
    Cslib.GameTheory.Mechanism.groves_isDSICOn,
    Cslib.GameTheory.Mechanism.vcg_isDSICOn
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan (NRTV \
    2007, Ch. 9, Section 9.3.3, Definitions 9.14-9.16 and Theorem 9.17, pp. 218-219) and Groves \
    (Econometrica 41(4), 1973, pp. 624-625): both theorems match Nisan Theorem 9.17 verbatim. \
    Moved Groves1973 out of sources into scope as historical credit because Groves (1973) Theorem \
    1 models stochastic conglomerate teams rather than deterministic restricted-domain VCG. Pinned \
    sources: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); http://jmvidal.cse.sc.edu/library/groves73a.pdf (SHA-256 \
    0a39900e45359591)."
  scope := "Direct quasilinear mechanisms on restricted valuation domains V : ι → Set (Ω → ℝ) \
    with finitely many agents [Fintype ι] [DecidableEq ι]: any Groves mechanism whose outcome \
    rule maximizes reported welfare on V and whose pivots are independent of agent i's report on \
    V is dominant-strategy incentive compatible on V (IsDSICOn V), in particular VCG with Clarke \
    pivot payments on a finite nonempty outcome type Ω (historical credit: Groves 1973, \
    Econometrica 41(4), pp. 617-631, in a stochastic conglomerate-team setting)."

register_result "vcg-clarke-pivot-properties-restricted-domain" where
  title := "VCG with Clarke pivot makes no positive transfers and is individually rational on \
    nonnegative domains"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Lemma 9.20",
      locator := "§9.3.4, pp. 219-220" }
  ]
  theorems := [
    Cslib.GameTheory.Mechanism.vcg_noPositiveTransfersOn,
    Cslib.GameTheory.Mechanism.vcg_isIROn
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan (NRTV \
    2007, Ch. 9, Section 9.3.4, Definitions 9.18-9.19 and Lemma 9.20, pp. 219-220): both theorems \
    match Lemma 9.20 verbatim (vcg_noPositiveTransfersOn holds without welfare maximization). \
    Paywalled historical credit omitted from sources: Clarke1971. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For finite agents [Fintype ι] [DecidableEq ι] and finite nonempty outcomes Ω, VCG \
    with Clarke pivot payments (historical credit: Clarke 1971) makes no positive transfers on \
    every domain V (NoPositiveTransfersOn V), and whenever the outcome rule maximizes welfare on V \
    and every valuation in every V i is nonnegative, VCG is ex-post individually rational on V \
    (IsIROn V)."

register_result "revelation-principle-restrict-range" where
  title := "Restricting action spaces to equilibrium ranges turns ex-post Nash into dominant \
    strategies"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Proposition 9.23",
      locator := "§9.4.1, p. 223" }
  ]
  theorems := [
    Cslib.GameTheory.IncompleteInfoGame.IsExPostNash.isDominantStrategyEquilibrium_restrictRange
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 9, Section 9.4.1, Definitions 9.21-9.22 and \
    Proposition 9.23 (pp. 222-223). Exact verbatim match. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For arbitrary player, type, and action spaces (with [DecidableEq ι] for \
    Function.update): restricting each player's action space X i to Set.range (s i) turns any \
    ex-post Nash equilibrium s of an IncompleteInfoGame into a dominant-strategy equilibrium."

register_result "revelation-principle-dominant" where
  title := "Dominant-strategy revelation principle for indirect mechanisms"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Proposition 9.25",
      locator := "§9.4.3, pp. 224-225" }
  ]
  theorems := [
    Cslib.GameTheory.IndirectMechanism.revelation_isTruthful,
    Cslib.GameTheory.IndirectMechanism.exists_truthful_of_implementsInDominantStrategies
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan (NRTV \
    2007, Ch. 9, Section 9.4.3, Proposition 9.25, pp. 224-225; Definitions 9.21-9.22 and 9.24 on \
    pp. 222-224): both theorems match Proposition 9.25 verbatim and generalize to arbitrary \
    player types. Paywalled historical credit omitted from sources: DasguptaHammondMaskin1979. \
    Pinned source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf \
    (SHA-256 83084d9996024ca9)."
  scope := "For arbitrary player, type, action, and outcome types (with [DecidableEq ι]): \
    composing an indirect quasilinear mechanism M with a dominant-strategy equilibrium s yields \
    a truthful direct mechanism M.revelation s implementing the same social choice function with \
    identical equilibrium payments (historical credit: Dasgupta, Hammond, and Maskin 1979)."

register_result "revelation-principle-ex-post-nash" where
  title := "Ex-post-Nash revelation principle for indirect mechanisms"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Corollary 9.26",
      locator := "§9.4.3, p. 225" }
  ]
  theorems := [
    Cslib.GameTheory.IndirectMechanism.revelation_isTruthful_of_isExPostNash,
    Cslib.GameTheory.IndirectMechanism.exists_truthful_of_implementsInExPostNash,
    Cslib.GameTheory.IndirectMechanism.revelation_isDSICOn_of_isExPostNash
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 9, Section 9.4.3, Corollary 9.26 (p. 225; with \
    Definitions 9.22 and 9.24 on pp. 223-224). All three theorems match Corollary 9.26 verbatim \
    and generalize cleanly to arbitrary player/type/action spaces and restricted domains. Pinned \
    source: https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "For arbitrary player, type, action, and outcome types (with [DecidableEq ι]): \
    composing an indirect quasilinear mechanism M with an ex-post Nash equilibrium s yields a \
    truthful direct mechanism M.revelation s implementing the same social choice function with \
    identical equilibrium payments (via Proposition 9.23), and induces an IsDSICOn val S direct \
    mechanism on restricted type domains S (specializing to Mechanism.IsDSICOn on valuation \
    domains)."

register_result "revelation-principle-bayesian" where
  title := "Bayesian revelation principle for indirect mechanisms"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Proposition 9.44",
      locator := "§9.6.1, p. 234" }
  ]
  theorems := [
    Cslib.GameTheory.BayesianMechanism.exists_truthful_of_implementsInBayesNash,
    Cslib.GameTheory.BayesianMechanism.revelation_integral_payment_eq
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan (NRTV \
    2007, Ch. 9, Section 9.6.1, Definitions 9.40-9.43 and Proposition 9.44, pp. 233-234): both \
    theorems match Proposition 9.44 with explicit measure-theoretic Bochner integrability \
    hypotheses. Uninspected historical credits omitted from sources: Myerson1981 (Bayesian \
    revelation principle) and Harsanyi1967 (Bayesian incomplete-information games, cited on p. \
    233 rather than for the revelation principle). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite player set [Fintype ι] [DecidableEq ι] with measurable type spaces T i and \
    independent probability priors [∀ i, IsProbabilityMeasure (M.prior i)]. Under integrable \
    interim utilities (ImplementsInBayesNash, Definition 9.42), composing an indirect \
    BayesianMechanism M with an implementing Bayes-Nash equilibrium s yields a truthful direct \
    BayesianMechanism D = M.revelation s with probability priors, integrable truthful interim \
    utilities, identical implemented outcome f, identical ex-post and interim payment integrals, \
    and (whenever player i's equilibrium payment in M is product-measure integrable) integrable \
    ex-ante payment in D with identical ex-ante expected payment (equal by Fubini to the prior \
    expectation of interim payments via revelation_integral_payment_eq). All-types interim-payment \
    slice integrability is given separately in exists_truthful_hasIntegrableInterimPayment; \
    derived from the guarded direct form revelation_isTruthful, where revelation_interimTruthful \
    transfers the interim optimality inequalities and the measure-theoretic integral equalities \
    are revelation_interimUtility_eq and revelation_interimPayment_eq. Historical credit: Myerson \
    (1981) for the Bayesian revelation principle and Harsanyi (1967-1968) for Bayesian \
    incomplete-information games."

register_result "revenue-equivalence-multiparam-convex" where
  title := "Multi-parameter convex-domain Bayesian revenue equivalence"
  topic := "game theory"
  sources := [
    { paper := Nisan2007,
      theorem := "Theorem 9.46",
      locator := "§9.6.3, pp. 236–237" }
  ]
  theorems := [
    Cslib.GameTheory.BayesianMechanism.interimPayment_eq_of_implementsInBayesNash,
    Cslib.GameTheory.BayesianMechanism.integral_payment_eq_of_implementsInBayesNash,
    Cslib.GameTheory.BayesianMechanism.integral_sum_payment_eq_of_implementsInBayesNash
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Nisan, \
    Algorithmic Game Theory (Cambridge, 2007), Ch. 9, Section 9.6.3, Theorem 9.46 and proof (pp. \
    236-237). All three theorems match Theorem 9.46 under Nisan's Assumption 1 (convex valuation \
    spaces), strictly dropping Assumption 2 (C^1) and finite outcomes while making \
    measure-theoretic Bochner integrability explicit. Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Finite player set [Fintype ι] [DecidableEq ι] with measurable type spaces T i, \
    arbitrary action spaces X₁, X₂, and arbitrary outcome space Ω (dropping Nisan's Assumption 2 \
    continuous differentiability and finite-Ω assumptions via convex-segment reduction to \
    SingleParameter.IsTruthfulOn.payment_eq). For two indirect BayesianMechanisms sharing priors \
    and valuations with InterimOptimal strategies realizing the same social choice function, \
    integrable interim utilities (HasIntegrableUtility), and integrable interim payment slices \
    (HasIntegrableInterimPayment): (1) for a fixed player i with a convex valuation space \
    Set.range (M₁.valuation i) and matching raw interim payment integrals at a reference type \
    t₀ : T i, interimPayment_eq_of_implementsInBayesNash concludes equal raw interim payment \
    integrals across all types t : T i for arbitrary prior measures (reducing to the direct \
    measure-theoretic step interimPayment_sub_eq_of_interimTruthful), and \
    integral_payment_eq_of_implementsInBayesNash adds independent probability priors \
    [∀ j, IsProbabilityMeasure (M₁.prior j)] and product-measure integrable ex-ante equilibrium \
    payments for player i against Measure.pi M₁.prior and Measure.pi M₂.prior to conclude equal \
    ex-ante expected payments from player i; (2) for total expected revenue, \
    integral_sum_payment_eq_of_implementsInBayesNash assumes independent probability priors \
    [∀ i, IsProbabilityMeasure (M₁.prior i)] together with a convex valuation space \
    Set.range (M₁.valuation i), a reference type t₀ : T i with matching interim expected \
    payments, and product-measure integrable ex-ante equilibrium payments against \
    Measure.pi M₁.prior and Measure.pi M₂.prior for every player i."
