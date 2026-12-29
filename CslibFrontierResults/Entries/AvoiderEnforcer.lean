/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Completeness

/-!
# Collected results: avoider-enforcer games are PSPACE-complete
-/

register_result "avoider-enforcer-pspace-complete" where
  title := "Gledel–Oijid: avoider-enforcer games are PSPACE-complete, even with avoider sets of at \
    most six cells, and even 6-uniform"
  topic := "space complexity"
  sources := [
    { paper := GledelOijid2023, theorem := "Theorem 2 and Corollary 16 (with Lemma 15)",
      locator := "Theorem 2: statement §1.2, printed p. 34:3, proof §§3–4, pp. 34:5–34:12; \
        Lemma 15 and Corollary 16: §5, pp. 34:12–34:13" }
  ]
  theorems := [
    Cslib.Complexity.AvoiderEnforcerAtMost_avoiderFirst_pspaceComplete,
    Cslib.Complexity.AvoiderEnforcerUniform_avoiderFirst_pspaceComplete
  ]
  corollaries := [
    Cslib.Complexity.AvoiderEnforcer_pspaceComplete
  ]
  review := .recorded
  scope := "An avoider-enforcer game is a hypergraph on a finite board: the two players \
    alternately claim free cells until the board is full, and the avoider loses exactly when they \
    claim every cell of some avoider set (hyperedge). Instances are AvoiderEnforcerInstance: a \
    list of cells (natural numbers), a list of avoider sets (lists of natural numbers, read as \
    sets and restricted to the board) and the first player. As in the paper (§1.2), the avoider \
    moves first: Theorem 2 is the problem with avoider sets of at most six entries, Corollary 16 \
    the problem with avoider sets of exactly six distinct cells of the board. Membership in PSPACE \
    and hardness under polynomial-time many-one reductions from problems with arbitrary injective \
    encodings. The corollary states completeness with the first player part of the instance. The \
    proof adapts the gadget reduction of Theorem 2, with the enforcer first and formulas in any \
    conjunctive normal form, and passes the first move to the avoider by one dead cell, a cell in \
    no avoider set. The padding to six cells pads, in each of six rounds, every avoider set of \
    fewer than six cells, rather than those of the least size as Lemma 15 does."
