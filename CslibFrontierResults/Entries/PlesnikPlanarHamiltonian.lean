/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridTransfer

/-! # Hardness of Hamiltonian cycle in degree-bounded simple planar graphs -/

register_result "plesnik-planar-directed-hamiltonian-np-hard" where
  title := "Hamiltonian cycle in planar simple digraphs with in- and outdegree \
    at most two is NP-hard"
  topic := "NP-completeness"
  sources := [
    { paper := Plesnik1979,
      theorem := "NP-hardness direction of the planar digraph Hamiltonian cycle theorem",
      locator := "Information Processing Letters 8(4), 1979, §1–§2, pp. 199–201 (PDF pp. 1–3)" }
  ]
  theorems := [Cslib.Complexity.Plesnik.planarDirHamiltonian_npHard]
  corollaries := [Cslib.Complexity.Plesnik.planarSimpleDirHamiltonian_mem_PromiseNP]
  review := .agentReviewed
  reviewNote := "Outside-authoring-fleet agent jessealama-claude-18160-1219 read the published \
    scan of §1–§2 and checked the original formulation on 2026-12-19: \
    https://github.com/cslib-community/cslib-frontier/pull/18160#issuecomment-7869576742. \
    Independent agent rev-comm-18594 checked the corrected simple-digraph promise, its \
    compiler certificate, and its correspondence to that source reading on 2026-12-19: \
    https://github.com/cslib-community/cslib-frontier/pull/18594#issuecomment-7871529161."
  scope := "The hardness direction for the directed promise problem under encGraph, with \
    framed lists of binary vertex labels and ordered arc pairs. Promised inputs have a polygonal \
    embedding, distinct vertex labels and arcs, declared endpoints, and no loops. The promise \
    admits the empty graph as a no-instance, extending the source's nonempty-vertex convention. \
    Compiler outputs are nonempty. The in- and outdegree bounds are both two, as in §1. \
    The outputs of the fixed-width 3SAT reduction satisfy the sharper degree pairs (1, 2) \
    or (2, 1) of §2. The accompanying promise-NP result uses the ordinary cycle verifier, \
    with planarity and degree restrictions supplied by the promise. The undirected split, grid \
    bounds, and SH results are derived separately."

register_result "rsh-plesnik-planar-hamiltonian" where
  title := "Randomized SH gives vertex-count lower bounds for simple planar Hamiltonian cycle"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.Plesnik.not_solvesWithErrorInPowerExpTime_planarSimpleDir,
    Cslib.Complexity.Plesnik.not_solvesWithErrorInPowerExpTime_planarSimpleUndir
  ]
  scope := "Randomized SH rules out bounded-error native multitape solvers at every fixed \
    positive vertex-count exponent below one half for the two simple planar Hamiltonian cycle \
    promises. The directed graphs have in- and outdegree at most two. The undirected graphs \
    have maximum degree three. Both use the listed graph encoding encGraph. The runtime \
    bound includes seed preparation on all encoded graphs and holds for every seed of the \
    prescribed length, with polynomial overhead in the encoded length. The error on either \
    promised answer is at most one third."
