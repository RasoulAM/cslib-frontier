/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularLevelOne

/-!
# Collected results: the 2/π theorem
-/

register_result "odonnell-two-over-pi" where
  title := "Regular functions have degree-one weight at most 2/π + O(ε), with stability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "The 2/π Theorem",
      locator := "arXiv:2105.10386v1, §5.4, printed pp. 127–129, (5.16) and stability" }
  ]
  theorems := [
    Cslib.BitString.levelWeight_one_le_two_div_pi_add,
    Cslib.BitString.hammingDist_signRound_levelPart_one_div_le
  ]
  scope := "On the uniform cube, assume each singleton Fourier coefficient has magnitude at most \
    ε ≥ 0. Every function with values in [-1,1] has degree-one weight at most 2/π + 8ε. \
    If a Boolean function has degree-one weight at least 2/π − ε, its disagreement probability \
    with the sign of its degree-one part is at most 23√ε. The sign of zero is +1."
