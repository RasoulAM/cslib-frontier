/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Graphical.Basic
import CslibFrontier.GameTheory.Graphical.TreeNash

/-!
# Collected results: graphical games and `TreeNash`
-/

register_result "kearns-graphical-games-grid-perturbation" where
  title := "Rounding a Nash equilibrium of a degree-d graphical game to the nearest L1 tau-grid \
    strategy yields a (d * tau)-Nash equilibrium"
  topic := "game theory"
  sources := [
    { paper := Kearns2007,
      theorem := "Lemma 7.4",
      locator := "Chapter 7, Section 7.3.1, p. 167" }
  ]
  theorems := [
    Cslib.GameTheory.GraphicalGame.isApproxNash_nearestGridStrategy,
    Cslib.GameTheory.GraphicalGame.l1_nearestGridStrategy_le_of_mem
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kearns2007 \
    (CUP 2007, Ch. 7, Section 7.3.1, Lemma 7.4, p. 167): both theorems faithfully formalize \
    nearest L1 tau-grid rounding and the resulting (d * tau)-Nash equilibrium guarantee for \
    binary-action graphical games with [0, 1] payoffs. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); https://jmvidal.cse.sc.edu/library/kearns07a.pdf (SHA-256 \
    8eb3e1cfdcd9927e)."
  scope := "For any finite binary-action graphical game M : GraphicalGame ι (fun _ => Bool) with \
    local payoffs in [0, 1], maximum vertex degree at most d, exact mixed Nash equilibrium p of \
    M.toCostGame, and grid resolution m ≥ 1 (grid spacing τ = 1 / m on binaryTauGrid m), \
    nearestGridStrategy m (p i) minimizes L1 distance to p i over binaryTauGrid m (within 1 / m \
    in L1 norm) and fun i => nearestGridStrategy m (p i) is an additive (d * (1 / m))-Nash \
    equilibrium of M (GraphicalGame.IsApproxNash). Proved via the multi-action L1 perturbation \
    lemma isApproxNash_of_l1_le."

register_result "kearns-graphical-games-local-neighborhood-payoff-equiv" where
  title := "Local neighborhood equivalence characterizes expected payoff equivalence across all \
    graphical games on a given graph"
  topic := "game theory"
  sources := [
    { paper := Kearns2007,
      theorem := "Lemma 7.9",
      locator := "Chapter 7, Section 7.4.1, p. 171" }
  ]
  theorems := [
    Cslib.GameTheory.LocalNeighborhoodEquiv.expectedPayoffEquiv,
    Cslib.GameTheory.exists_graphicalGame_not_expectedPayoffEquiv
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kearns2007 \
    (CUP 2007, Ch. 7, Section 7.4.1, Lemma 7.9, p. 171): both directions faithfully formalize the \
    characterization of expected payoff equivalence across all graphical games on G via \
    closed-neighborhood marginals, including the {0, 1}-payoff separating game. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); https://jmvidal.cse.sc.edu/library/kearns07a.pdf (SHA-256 \
    8eb3e1cfdcd9927e)."
  scope := "Over finitely supported joint action distributions (Convexity.StdSimplex ℝ (∀ i, S i)) \
    for arbitrary player and strategy types ι and S, identical closed-neighborhood marginals \
    with respect to M.graph (LocalNeighborhoodEquiv) imply identical expected payoffs for every \
    player in M (GraphicalGame.ExpectedPayoffEquiv); conversely, whenever two distributions are \
    not local-neighborhood equivalent on G, there exists a {0, 1}-payoff graphical game on G \
    separating their expected payoffs."

register_result "kearns-graphical-games-local-neighborhood-ce" where
  title := "Local neighborhood equivalence preserves correlated equilibria in graphical games"
  topic := "game theory"
  sources := [
    { paper := Kearns2007,
      theorem := "Lemma 7.10",
      locator := "Chapter 7, Section 7.4.1, p. 171" }
  ]
  theorems := [
    Cslib.GameTheory.LocalNeighborhoodEquiv.isCorrelatedEquilibrium_iff
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kearns2007 \
    (CUP 2007, Ch. 7, Section 7.4.1, Lemma 7.10, p. 171): \
    LocalNeighborhoodEquiv.isCorrelatedEquilibrium_iff faithfully formalizes preservation of \
    correlated equilibria under local neighborhood equivalence. Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); https://jmvidal.cse.sc.edu/library/kearns07a.pdf (SHA-256 \
    8eb3e1cfdcd9927e)."
  scope := "For any graphical game M : GraphicalGame ι S with decidable player equality and any \
    finitely supported joint distributions σ, τ satisfying LocalNeighborhoodEquiv M.graph σ τ, σ \
    is a correlated equilibrium of M.toCostGame (CostGame.IsCorrelatedEquilibrium) if and only if \
    τ is."
