/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.QueryComplexity.Randomized.GapMajority

/-! # Gap Majority and the cost of completing the promise -/

register_result "gap-majority-ordinary-randomized-query-complexity" where
  title := "Exact one-query Gap Majority and a linear lower bound for every total completion"
  topic := "query complexity"
  original := true
  sources := [
    { paper := GoosHarmsRiazanovSofronovaSokolovYuan2026,
      theorem := "Gap Majority definition and sampling algorithm; unnumbered linear \
        ordinary decision-tree argument",
      locator := "arXiv:2511.04794v2, §1 printed p. 1 and §2 printed p. 5, before §2.1 \
        and Theorem 5" }
  ]
  theorems := [
    Cslib.QueryComplexity.promiseRandomizedComplexity_gapMajority_eq_one,
    Cslib.QueryComplexity.div_three_add_one_le_three_mul_randomizedComplexity_of_gapMajority
  ]
  scope := "Finite native formulation for ordinary bit queries at pointwise error 1/3 and \
    worst-case depth. For every n > 0 the promise has cost exactly one: the source's uniform \
    coordinate query suffices, and a depth-zero mixture cannot distinguish the two constant \
    inputs with opposite labels. Every total Boolean completion f has ⌊n / 3⌋ + 1 ≤ 3 R₁/₃(f); \
    this lower bound uses Nisan's block-sensitivity inequality in place of the source's OR \
    restriction. No formal parity decision-tree, communication or Theorem 5 coverage is claimed."
