/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.UniformLearning.AC0Time

/-!
# Collected results: learning constant-depth circuits in quasipolynomial time
-/

register_result "odonnell-ac0-learning-time" where
  title := "Quasipolynomial learning of constant-depth circuits from random examples"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 4.31",
      locator := "arXiv:2105.10386v1, §4.5, printed p. 106" }
  ]
  theorems := [
    Cslib.MachineLearning.UniformLearning.learns_ac0Votes,
    Cslib.MachineLearning.UniformLearning.ac0Votes_time,
    Cslib.MachineLearning.UniformLearning.computableInPolyTime_ac0Votes
  ]
  scope := "For fixed d ≥ 1 and b, take AND/OR depth at most d and AND/OR cost at most \
    n^b, counting the output. At 0 < ε ≤ 1/2 with 4d/ε ≤ n^b, use n^(4t+b+10) independent \
    uniform labeled examples, where t = 272 (340b)^(d−1) b ⌈log₂ n⌉^d. One multi-tape \
    machine computes the cutoff and writes signed parity votes for a De Morgan circuit \
    in time at most n^(K ⌈log₂ n⌉^d) for K depending only on d and b. The circuit has \
    error at most ε with probability at least 9/10. A single b can absorb both polynomial \
    bounds for all sufficiently large n. As usual the learner takes its batch as input."
