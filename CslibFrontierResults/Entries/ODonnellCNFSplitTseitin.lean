/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CNF.ExactThreeSplit
import CslibFrontier.Computability.Complexity.Problems.TseitinThreeSAT

/-!
# Collected results: O'Donnell Exercises 7.11 and 7.13 (exact 3-CNF splitting and Tseitin)
-/

register_result "odonnell-exact-three-cnf-split" where
  title := "Exact width-three distinct-variable CNF splitting"
  topic := "structural complexity"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 7.11",
      locator := "arXiv:2105.10386v1, §7.5, printed pp. 196–197" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.exists_widthThree_equiv,
    Cslib.Logic.PL.CNF.exists_exactThreeDistinct_equiv,
    Cslib.Logic.PL.CNF.isPolyTime_toExactThreeDistinct
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.length_to3CNF_le_of_width,
    Cslib.Logic.PL.CNF.card_auxVars_to3CNF_le,
    Cslib.Logic.PL.CNF.isExactThreeDistinct_toExactThreeDistinct,
    Cslib.Logic.PL.CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct,
    Cslib.Logic.PL.CNF.length_toExactThreeDistinct_le
  ]
  scope := "Formalizes O'Donnell Exercise 7.11(a)-(b): for any CNF of size s and width w >= 3, \
    to3CNF has at most (w - 2) * s width-3 clauses and at most (w - 3) * s auxiliary variables \
    with pointwise assignment equivalence; simplifying tautologies and duplicate literals, \
    splitting via to3CNF, and padding short clauses with three fresh variables produces in \
    polynomial time an equivalent exact-width-3 CNF with three pairwise distinct variables per \
    clause, at most (w - 2) * s + 7 * s clauses, and at most (w - 3) * s + 3 auxiliary variables."

register_result "odonnell-tseitin-circuit-to-3cnf" where
  title := "Direct Tseitin reduction from Circuit-SAT to 3SAT and exact distinct 3SAT"
  topic := "structural complexity"
  sources := [
    { paper := ODonnell2014, theorem := "Exercises 7.11(b) and 7.13",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 197" }
  ]
  theorems := [
    Cslib.Complexity.computableInPolyTime_toExactThreeDistinctNat,
    Cslib.Complexity.polyTimeReducible_SAT_EUThreeSAT_of_exactThreeSplit,
    Cslib.Complexity.computableInPolyTime_circuitToThreeSAT,
    Cslib.Complexity.polyTimeReducible_CircuitSAT_ThreeSAT,
    Cslib.Complexity.CircuitSAT_mem_P_of_threeSAT_mem_P,
    Cslib.Complexity.CircuitSAT_mem_P_of_threeSAT_search,
    Cslib.Complexity.polyTimeReducible_CircuitSAT_EUThreeSAT,
    Cslib.Complexity.CircuitSAT_mem_P_of_EUThreeSAT_search,
    Cslib.Complexity.polyTimeReducible_CircuitSAT_ThreeColoring
  ]
  corollaries := [
    Cslib.Complexity.polyTimeReducible_ThreeSAT_EUThreeSAT_of_exactThreeSplit,
    Cslib.Complexity.length_circuitToThreeSAT,
    Cslib.Complexity.mem_ThreeSAT_circuitToThreeSAT_iff,
    Cslib.Complexity.ThreeSAT_mem_P_of_search,
    Cslib.Complexity.computableInPolyTime_circuitToEUThreeSAT,
    Cslib.Complexity.mem_EUThreeSAT_circuitToEUThreeSAT_iff,
    Cslib.Complexity.EUThreeSAT_mem_P_of_search
  ]
  scope := "Formalizes O'Donnell Exercise 7.13(a)-(c) and the binary-encoded polynomial-time \
    version of Exercise 7.11(b): certifies polynomial-time computability of the Tseitin \
    circuit-to-3CNF formula tseitinSatCNF of size 1 + 3 * c.size, shows polynomial-time \
    (1, 1)-distinguishing or (1, 1)-approximating (search via SAT.assignment) for Max-3-Sat or \
    Max-E3-Sat puts CircuitSAT in P, and composes with Exercise 7.11(b) (toExactThreeDistinctNat) \
    and polyTimeReducible_ThreeSAT_ThreeColoring to cover both Max-E3-Sat and Max-3-Coloring in \
    Theorem 7.33 (alongside EUThreeSAT_npHard and ThreeColoring_npHard)."
