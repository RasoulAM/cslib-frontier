/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet

/-!
# Collected results: randomized bounds for Bipartite Permutation Independent Set
-/

register_result "rsh-bipartite-permutation-independent-set" where
  title := "Randomized SH gives block-size bounds for Bipartite Permutation Independent Set"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_BipartitePermutationIndependentSet,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_BipartitePermutationIndependentSet_binary
  ]
  scope := "For every fixed power p with 0 < p < 1, randomized SH rules out bounded-error \
    multitape solvers running in time 2^O((n+1)^p) times a polynomial in the encoded input \
    length, where n is the size of one permutation block. The two statements use unary and \
    binary coordinates. The bound applies on every seed and includes the time to prepare the \
    seed. The error is at most one third on either answer."
