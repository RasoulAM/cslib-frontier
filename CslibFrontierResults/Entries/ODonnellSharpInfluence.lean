/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.CNF.Seed
import CslibFrontier.Logics.Propositional.CNF.SharpInfluence

/-!
# Collected results: forcing and the sharp influence bound
-/

register_result "odonnell-cnf-random-seed" where
  title := "The random-seed procedure for a bounded-width CNF"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.17(a–d)",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 109" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.IsSeedOutput.unique,
    Cslib.Logic.PL.CNF.IsSeedOutput.eval_iff,
    Cslib.Logic.PL.CNF.empty_clause_seedOutput,
    Cslib.Logic.PL.CNF.IsSeedOutput.mem_forced_iff,
    Cslib.Logic.PL.CNF.isSeedOutput_self,
    Cslib.Logic.PL.CNF.seedProb_eq,
    Cslib.Logic.PL.CNF.two_mul_sum_forced_fraction_le,
    Cslib.Logic.PL.CNF.one_div_le_forced_fraction
  ]
  scope := "A non-aborting execution is represented by its trace, in order of increasing \
    permutation rank. Repeated copies of a literal count once for unit detection. The output \
    is unique and satisfies the CNF iff there is no initially empty clause. This corrects (a) \
    for the library convention allowing empty clauses. A single empty clause never forces \
    a bit and rejects every output. For a solution x, using x as seed reproduces x. If m \
    coordinates are forced, the conditional probability of x given the order is 2^(m−n). \
    Over uniform orders, 2^n times the output probability is at least twice the sum of \
    the forcing probabilities. A coordinate whose flip loses satisfaction is forced for \
    at least a 1/w fraction of orders at width at most w."

register_result "odonnell-sharp-width-influence" where
  title := "Total influence is at most the width of a CNF or DNF"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.17(e)",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 109" }
  ]
  theorems := [
    Cslib.BitString.totalInfluence_cnf_le_width,
    Cslib.BitString.totalInfluence_dnf_le_width
  ]
  scope := "For every CNF with at most w literals per clause the total influence of its sign \
    function on the uniform cube is at most w. Complementing the output gives the same bound \
    for DNFs. Both include width zero and formulas containing empty clauses or terms."
