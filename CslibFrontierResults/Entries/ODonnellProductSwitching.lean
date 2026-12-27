/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.ProductSwitching

/-!
# Collected results: Håstad's switching lemma for independent restrictions
-/

register_result "odonnell-product-switching" where
  title := "Håstad's switching lemma for independent restrictions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Håstad's Switching Lemma and Baby Switching Lemma",
      locator := "arXiv:2105.10386v1, §4.4, printed p. 100" }
  ]
  theorems := [
    Cslib.Logic.PL.DNF.rpProb_complexity_ge_le,
    Cslib.Logic.PL.CNF.rpProb_complexity_ge_le
  ]
  scope := "For any n-bit DNF or CNF with at most w literals per term or clause and every \
    p in [0,1], leave each coordinate free independently with probability p and otherwise \
    fix it to an independent fair bit. For every natural k, the probability that the \
    restricted function has decision tree complexity at least k is at most (5pw)^k. \
    At k = 1 the event is nonconstancy by complexity_eq_zero_iff. Width zero is allowed. \
    Both signs may occur, and each repeated literal counts toward the width bound."
