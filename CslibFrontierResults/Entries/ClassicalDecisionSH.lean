/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.FineGrained.GraphProblems
import CslibFrontier.Computability.Complexity.FineGrained.KarpGraphSH
import CslibFrontier.Computability.Complexity.FineGrained.NumericPartitionSH

/-!
# Collected results: SH lower bounds for classical decision problems
-/

register_result "sh-linear-graph-decisions" where
  title := "SH gives power-exponential lower bounds for graph decisions"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorem 3.1 (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8" }
  ]
  theorems := [
    Cslib.Complexity.SH.not_decidableInPowerExpTime_ThreeColoring,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_ThreeColoring_vertices,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_IndependentSet,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_IndependentSet_vertices,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_VertexCover,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_Clique,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_HamCycle,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_DirHamCycle,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_DirHamPath,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_HamPath
  ]
  scope := "Under SH, deterministic multitape algorithms cannot decide these native encoded \
    graph languages in worst-case time 2^O((μ+1)^p) times a polynomial in the input encoding \
    length for 0 < p < 1. The parameter μ counts declared vertices plus edges or arcs for \
    3-coloring, Independent Set, Vertex Cover, and directed or undirected Hamiltonian Path and \
    Cycle. It counts only declared vertices for Clique, and the vertex-only bounds also hold \
    for 3-coloring and Independent Set. The randomized counterparts are indexed in \
    rsh-linear-graph-decisions."

register_result "sh-karp-graph-set-tsp-decisions" where
  title := "SH and randomized SH lower bounds for classical graph, set, and tour decisions"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorems 3.1 and 7.1(b) (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.SH.not_decidableInPowerExpTime_DominatingSet,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_DominatingSet,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_HittingSet_size,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_HittingSet_size,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_FeedbackVertexSet,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_FeedbackVertexSet,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_FeedbackArcSet,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_FeedbackArcSet,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_KColoring,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_KColoring,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_ChromaticNumber,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ChromaticNumber,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_CliqueCover,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_CliqueCover,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_TSP,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_TSP
  ]
  scope := "Under SH and randomized SH, respectively, deterministic and bounded-error seeded \
    multitape algorithms cannot decide these native encoded languages in worst-case time \
    2^O((μ+1)^p) times a polynomial in the input encoding length for 0 < p < 1. The parameter μ \
    counts declared vertices plus edges for Dominating Set, k-Coloring (fixed k ≥ 3), and \
    Chromatic Number decision, and declared vertices plus arcs for Feedback Vertex Set and \
    Feedback Arc Set. It counts ground elements, listed sets, and their element occurrences \
    for Hitting Set, declared vertices for Clique Cover, and cities for TSP decision."

register_result "sh-numeric-scheduling-decisions" where
  title := "SH and randomized SH lower bounds for numeric and scheduling decisions"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorems 3.1 and 7.1(b) (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.SH.not_decidableInPowerExpTime_SubsetSum,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SubsetSum,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_Partition,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Partition,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_Knapsack,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Knapsack,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_ZeroOneIP,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_JobSequencing,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_JobSequencing
  ]
  scope := "Under SH and randomized SH, respectively, deterministic and bounded-error seeded \
    multitape algorithms cannot decide these native binary encoded languages in worst-case time \
    2^O((μ+1)^p) times a polynomial in the input encoding length for 0 < p < 1. The parameter μ \
    counts items plus target bit-length for Subset Sum, list length plus total-sum bit-length \
    for Partition, items plus capacity and goal bit-lengths for Knapsack, equations plus \
    coefficient entries for zero-one integer programming, and jobs plus penalty-bound \
    bit-length for Job Sequencing."

register_result "sh-max-cut-decisions" where
  title := "SH and randomized SH lower bounds for unweighted and weighted Max-Cut decision"
  topic := "fine-grained complexity"
  original := true
  sources := [
    { paper := MITHardnessGroup2026SH,
      theorem := "Theorems 3.1 and 7.1(b) (exponent transfer background)",
      locator := "arXiv:2611.02650v2, §3, p. 8 and §7, p. 11" }
  ]
  theorems := [
    Cslib.Complexity.SH.not_decidableInPowerExpTime_SimpleMaxCut,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SimpleMaxCut,
    Cslib.Complexity.SH.not_decidableInPowerExpTime_MaxCut,
    Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_MaxCut
  ]
  scope := "Under SH and randomized SH, respectively, deterministic and bounded-error seeded \
    multitape algorithms cannot decide whether the cut value reaches the input threshold in \
    worst-case time 2^O((μ+1)^p) times a polynomial in the input encoding length for 0 < p < 1. \
    The parameter μ is the number of declared vertices plus listed edges for unweighted simple \
    graphs and the number of distinct endpoints plus listed weighted edges for weighted graphs."
