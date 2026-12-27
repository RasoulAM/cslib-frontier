/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.DecisionTree.TermRestriction
import CslibFrontier.Foundations.BooleanAnalysis.RandomRestriction

/-!
# Collected results: random restrictions and Fourier analysis
-/

register_result "odonnell-random-restriction-fourier" where
  title := "First and second Fourier moments under independent restrictions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 4.15 and Proposition 4.17",
      locator := "arXiv:2105.10386v1, §4.3, printed pp. 98–99" }
  ]
  theorems := [
    Cslib.BitString.sum_rpWeight_mul_eq_sum_expect,
    Cslib.BitString.sum_rpWeight_mul_fourierCoeff,
    Cslib.BitString.sum_rpWeight_mul_fourierCoeff_sq
  ]
  scope := "Leave each bit free with probability p and otherwise fix it uniformly and \
    independently. For every real function on the n-cube the expected coefficient on S is \
    p^|S| times the old coefficient. The expected square sums the squared coefficients on \
    supersets U with weights p^|S| (1−p)^|U ∖ S|. The identities are polynomial in p and \
    hold throughout the probability range including both endpoints."

register_result "odonnell-random-restriction-influence" where
  title := "Independent restrictions scale expected influences by the free probability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Corollary 4.18",
      locator := "arXiv:2105.10386v1, §4.3, printed p. 99" }
  ]
  theorems := [
    Cslib.BitString.sum_rpWeight_mul_influence,
    Cslib.BitString.sum_rpWeight_mul_totalInfluence
  ]
  scope := "For any real function on the n-cube, the expected influence of each coordinate \
    and the expected total influence under a product restriction equal p times their \
    original values. Influences are computed on the full cube, ignoring fixed bits."

register_result "odonnell-term-restriction-width" where
  title := "Exponential width tail for a randomly restricted term"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Lemma 4.19",
      locator := "arXiv:2105.10386v1, §4.3, printed p. 99" }
  ]
  theorems := [Cslib.Logic.PL.Term.rpProb_restricted_width_ge_le]
  scope := "For every DNF term and every natural number w, the probability of \
    retaining width at least w under a half-random restriction is at most (3/4)^w. A term \
    with a literal fixed to false has width zero. Otherwise count distinct free variables, \
    even if a variable occurs with both signs. For consistent terms this counts the remaining \
    literals after removing repetitions."
