/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.CliqueGrouping

/-!
# Collected results: randomized lower bounds for parameterized Clique
-/

register_result "rsh-parameterized-clique-power-bounds" where
  title := "Randomized SH gives fixed-power time lower bounds for parameterized Clique"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSH.not_clique_powerEnc,
    Cslib.Complexity.rSH.not_clique_powerVertex
  ]
  scope := "For each fixed a > 0 and 0 < p < 1, randomized SH rules out bounded-error \
    multitape Clique solvers in time 2^O((k+1)^a) times (L+1)^O((k+1)^p). The vertex-count bound \
    replaces L in the power factor with V and allows polynomial overhead in L. Here k is the \
    requested clique size, V counts declared vertices, and L is the native binary encoding \
    length of the graph and k. The time bound covers every seed and includes preparing the \
    seed. Error is at most one third on either answer."
