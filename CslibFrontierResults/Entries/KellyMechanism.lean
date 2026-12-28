/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism
import CslibFrontier.GameTheory.ResourceAllocation.SSVCG

/-!
# Collected results: Kelly proportional allocation and SSVCG mechanisms (NRTV Ch. 21)

Registers the headline theorems of Chapter 21 of Nisan–Roughgarden–Tardos–Vazirani ([Johari2007])
and Johari–Tsitsiklis ([JohariTsitsiklis2004]) / Kelly ([Kelly1997]) formalized in
`CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism` and
`CslibFrontier.GameTheory.ResourceAllocation.SSVCG`.
-/

section
open Cslib.GameTheory

register_result "kelly-competitive-equilibrium-welfare" where
  title := "Existence and welfare optimality of Kelly price-taking competitive equilibrium"
  topic := "algorithmic game theory"
  sources := [
    { paper := Johari2007,
      theorem := "Theorem 21.1",
      locator := "Chapter 21, §21.2.1, pp. 546-547" },
    { paper := Kelly1997,
      theorem := "Section 4, Theorem 2 (multi-link strictly concave case, revised Section 4)",
      locator := "Section 4, corrected author PDF pp. 8-10, revised pp. 13-16 \
        (Eur. Trans. Telecomm. 8(1), pp. 33-37)" }
  ]
  theorems := [
    KellyGame.IsCompetitiveEquilibrium.isSocialOptimum,
    KellyGame.exists_isCompetitiveEquilibrium,
    KellyGame.existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Johari2007 \
    (NRTV 2007 Ch. 21, Sec. 21.2.1, Thm. 21.1, pp. 546-547) and Kelly1997 (author corrected PDF \
    elastic.pdf, Sec. 4 Thm. 2 pp. 8-10 and Johari-Kelly revised Sec. 4 pp. 13-16; multi-link \
    strictly concave precursor): all three registered theorems match Johari2007 Theorem 21.1 \
    (also JohariTsitsiklis2004 Theorem 1, p. 410). Populated Kelly1997 locators and narrowed \
    Johari2007 page span. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://www.statslab.cam.ac.uk/~frank/elastic.pdf (SHA-256 \
    62cc909a0d27c1ed); https://web.mit.edu/jnt/www/Papers/J097-04-joh-ncgame.pdf (SHA-256 \
    cebd90477ce16b10)."
  scope := "Single infinitely divisible resource of positive capacity C > 0 shared among a finite \
    nonempty user set ι. KellyGame.IsCompetitiveEquilibrium.isSocialOptimum proves the First \
    Welfare Theorem for every price-taking competitive equilibrium without concavity or \
    differentiability assumptions. KellyGame.exists_isCompetitiveEquilibrium proves existence of \
    a competitive equilibrium (w, μ) whose allocation solves SYSTEM under IsAdmissibleUtility \
    (concave, strictly increasing, differentiable within [0, ∞), matching Assumption 1 of \
    [Johari2007] §21.2; C¹ continuity on (0, ∞) is automatic for differentiable concave \
    functions). KellyGame.existsUnique_isCompetitiveEquilibrium_of_strictConcaveOn establishes \
    uniqueness when utilities are strictly concave on [0, ∞)."

register_result "kelly-nash-existence-uniqueness-game" where
  title := "Existence, uniqueness, GAME optimization problem, and variational inequality for \
    Kelly Nash equilibria"
  topic := "algorithmic game theory"
  sources := [
    { paper := Johari2007,
      theorem := "Theorem 21.2 and Corollary 21.3",
      locator := "Chapter 21, §21.2.2, pp. 547-549" },
    { paper := JohariTsitsiklis2004,
      theorem := "Theorem 2 (existence, uniqueness, and GAME; variational inequality used inline \
        in Section 3)",
      locator := "Section 2.2, pp. 412-414" }
  ]
  theorems := [
    KellyGame.existsUnique_isNashEquilibrium,
    KellyGame.IsNashEquilibrium.variational_inequality
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Johari2007 \
    (NRTV 2007 Ch. 21, Sec. 21.2.2, Thm. 21.2 and Cor. 21.3, pp. 547-549) and \
    JohariTsitsiklis2004 (Math. Oper. Res. 29(3), Sec. 2.2, Thm. 2, pp. 412-414; Cor. 21.3 is \
    unnumbered inline in Sec. 3): both registered theorems are mathematically faithful; populated \
    JohariTsitsiklis2004 locators and narrowed Johari2007 page span. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://web.mit.edu/jnt/www/Papers/J097-04-joh-ncgame.pdf (SHA-256 \
    cebd90477ce16b10)."
  scope := "Single divisible resource of positive capacity C > 0 with at least two users \
    (2 ≤ Fintype.card ι) and admissible utilities IsAdmissibleUtility (Assumption 1 of \
    [Johari2007] §21.2). KellyGame.existsUnique_isNashEquilibrium proves existence and uniqueness \
    of the price-anticipating Nash equilibrium w and shows its allocation d = G.allocation w \
    uniquely maximizes the strictly concave GAME objective ∑_i Û_i(d_i) where \
    Û_i(x) = (1 - x / C) U_i(x) + (1 / C) ∫_0^x U_i(z) dz. \
    KellyGame.IsNashEquilibrium.variational_inequality establishes the corresponding variational \
    inequality ∑_i U_i'(d_i) (1 - d_i / C) (x_i - d_i) ≤ 0 for all feasible x. Single-link model \
    only; multi-link network extensions are not included."

register_result "johari-tsitsiklis-kelly-three-fourths-efficiency" where
  title := "Johari-Tsitsiklis 3/4 worst-case efficiency guarantee and tightness for Kelly's \
    proportional allocation mechanism"
  topic := "algorithmic game theory"
  sources := [
    { paper := Johari2007,
      theorem := "Theorem 21.4",
      locator := "Chapter 21, §21.2.3, pp. 549-551" },
    { paper := JohariTsitsiklis2004,
      theorem := "Theorem 3",
      locator := "Section 3, pp. 415-418" }
  ]
  theorems := [
    KellyGame.IsNashEquilibrium.three_fourths_welfare_le,
    KellyGame.exists_nash_welfare_lt_three_fourths_add
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Johari2007 \
    (NRTV 2007 Ch. 21, Sec. 21.2.3, Thm. 21.4, pp. 549-551) and JohariTsitsiklis2004 (Math. \
    Oper. Res. 29(3), Sec. 3, Thm. 3, pp. 415-418): both theorems faithfully formalize the 3/4 \
    efficiency lower bound and tightness family; populated JohariTsitsiklis2004 locators and \
    narrowed Johari2007 page span. Pinned sources: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9); https://web.mit.edu/jnt/www/Papers/J097-04-joh-ncgame.pdf (SHA-256 \
    cebd90477ce16b10)."
  scope := "Single divisible resource of positive capacity C > 0 with finite user set ι and \
    admissible utilities IsAdmissibleUtility satisfying U_i(0) ≥ 0. \
    KellyGame.IsNashEquilibrium.three_fourths_welfare_le proves 3 / 4 * G.welfare x ≤ \
    G.welfare (G.allocation w) for every Nash equilibrium w and every feasible allocation x \
    (inefficiency ratio at most 4/3). KellyGame.exists_nash_welfare_lt_three_fourths_add proves \
    tightness to within every ε > 0 using the explicit (n + 1)-user linear-utility family \
    kellyTightGame n whose unique Nash equilibrium attains welfare 3/4 + 1 / (4 (2 n - 1)) \
    against optimal welfare 1. Single-link model only; general network routing extensions are not \
    included."

register_result "ssvcg-nash-characterization-and-efficiency" where
  title := "Scalar Strategy VCG Nash characterization, efficient equilibrium existence, bluff \
    equilibrium, and full efficiency under infinite initial slope"
  topic := "algorithmic game theory"
  sources := [
    { paper := Johari2007,
      theorem := "Lemma 21.11, Corollary 21.12, Example 21.13, and Proposition 21.14 \
        (Assumption 2)",
      locator := "Chapter 21, §21.4.2, pp. 561-563" }
  ]
  theorems := [
    SSVCGMechanism.isNashEquilibrium_iff,
    SSVCGMechanism.exists_efficient_isNashEquilibrium,
    exists_bluff_isNashEquilibrium,
    SSVCGMechanism.isSocialOptimum_of_isNashEquilibrium_of_infiniteSlope
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Johari2007 \
    (NRTV 2007 Ch. 21, Sec. 21.4.2, pp. 561-563): all four registered theorems faithfully match \
    Lemma 21.11 (p. 562), Corollary 21.12 (pp. 562-563), Example 21.13 (p. 563, concrete 2-user \
    instantiation), and Proposition 21.14 (p. 563). Narrowed locator from Sec. 21.4 (pp. 543-568) \
    to Sec. 21.4.2 (pp. 561-563) and recorded the fixed Clarke pivot specialization in scope \
    (noting that SSVCG.lean module docstrings cite p. 564 whereas both Example 21.13 and \
    Proposition 21.14 appear entirely on p. 563). Pinned source: \
    https://www.cs.cmu.edu/~sandholm/cs15-892F13/algorithmic-game-theory.pdf (SHA-256 \
    83084d9996024ca9)."
  scope := "Single divisible resource of positive capacity C > 0 with an admissible \
    single-parameter surrogate family IsSSVCGSurrogateFamily (Assumption 2 of [Johari2007] \
    §21.4.2, p. 561) and the fixed Clarke-pivot payment clarkePivot (whose Nash equilibrium set \
    coincides with arbitrary Groves pivots h_r(θ_{-r}) in Eq. (21.42), p. 561). \
    SSVCGMechanism.isNashEquilibrium_iff characterizes Nash equilibria via unilateral hybrid \
    welfare maximization; SSVCGMechanism.exists_efficient_isNashEquilibrium establishes PoS = 1 \
    for admissible utilities; exists_bluff_isNashEquilibrium exhibits a concrete 2-user \
    inefficient bluff Nash equilibrium on U(x) = log (1 + x); and \
    SSVCGMechanism.isSocialOptimum_of_isNashEquilibrium_of_infiniteSlope proves PoA = 1 whenever \
    all users satisfy HasInfiniteInitialSlope (U_i'(x) → +∞ as x → 0⁺)."

end
