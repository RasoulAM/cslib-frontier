/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.BabySwitching

/-!
# Collected results: the baby switching lemma
-/

register_result "odonnell-baby-switching" where
  title := "Baby switching for independently restricted DNFs and CNFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Baby Switching Lemma and Exercise 4.19",
      locator := "arXiv:2105.10386v1, §4.4, printed p. 100 and §4.6, printed p. 110" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.rpProb_nonconstant_le,
    Cslib.Logic.PL.CNF.rpProb_nonconstant_le,
    Cslib.Logic.PL.DNF.card_filter_firstTerm_update_le
  ]
  scope := "For any DNF or CNF of width at most w, the probability of remaining nonconstant \
    under independent restrictions of free probability p in [0,1] is at most 3 p w. For a \
    satisfiable first unfalsified term, fixing any one of its free variables has a unique \
    choice preserving the term. Each resulting restriction has at most w preimages. The \
    original weight equals the new weight times 2p/(1-p) for p < 1."
