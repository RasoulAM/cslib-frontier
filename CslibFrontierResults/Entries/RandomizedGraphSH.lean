/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems

/-!
# Collected results: randomized SH lower bounds for graph decisions
-/

register_result "rsh-linear-graph-decisions" where
  title := "Randomized SH gives power-exponential lower bounds for graph decisions"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 7.1(b) (randomized transfer framework)",
      locator := "arXiv:2611.02650v2, §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ThreeColoring,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ThreeColoring_vertices,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_IndependentSet,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_IndependentSet_vertices,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_VertexCover,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Clique,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_HamCycle,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_DirHamCycle,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_DirHamPath,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_HamPath
  ]
  scope := "Native applications to encoded graph languages. Under randomized SH, each bound \
    excludes worst-case seeded multitape time 2^O((μ+1)^p) times a polynomial in the actual \
    encoded input length, for every fixed 0 < p < 1 and error at most one third. The parameter \
    μ counts declared vertices plus edges or arcs for 3-coloring, Independent Set, Vertex \
    Cover, and directed or undirected Hamiltonian Path and Cycle. The vertex-only parameter \
    is used for Clique and is also covered for 3-coloring and Independent Set. The paired \
    graph inputs retain their encoded thresholds or designated endpoints."
