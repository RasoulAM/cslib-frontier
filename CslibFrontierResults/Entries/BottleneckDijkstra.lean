/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.BottleneckDijkstra

/-! # Collected results: bottleneck paths by the generalized Dijkstra algorithm -/

register_result "bottleneck-paths-generalized-dijkstra" where
  title := "The generalized Dijkstra algorithm computes minimum sup-section (bottleneck) path \
    values in the dioid (min, max)"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, §6.3 (paths of minimal sup-section), with Theorem 1 (§3.3, \
        p. 125) and Theorem 6 with Algorithm 3 (§4.3, pp. 133–136)",
      locator := "Ch. 4, §6.3, p. 159; §3.3, p. 125; §4.3, pp. 133–136" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.down_generalizedDijkstra_toBottleneck,
    Cslib.Algorithms.ShortestPaths.down_generalizedDijkstra_toBottleneck_le
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.down_partialStar_toBottleneck_apply,
    Cslib.Algorithms.ShortestPaths.Bottleneck.add_eq_or_eq,
    Cslib.Algorithms.ShortestPaths.Bottleneck.le_one
  ]
  review := .recorded
  scope := "The source names the dioid (R, Min, Max) for paths of minimal sup-section and reads \
    the values off A* by Theorem 1; it does not run Algorithm 3 on this dioid. Here the \
    carrier is any linear order α with ⊥ and ⊤ (the source's R needs these adjoined for \
    ε and e), as the semiring Bottleneck α with zero ⊤ and one ⊥. That this dioid is \
    selective with e largest in its canonical order, so that Theorem 6 and Algorithm 3 \
    apply, is proved here. Started from the unit row e_i, the algorithm's value at j is \
    the least sup-section of a walk from i to j with at most n − 1 arcs, and it lies \
    below the sup-section of every walk from i to j of any length; walks may repeat \
    vertices. The empty walk has sup- section ⊥. An absent arc is an entry ⊤ (the \
    semiring's zero); when ⊥ ≠ ⊤, the value is ⊤ exactly when every walk from i to j \
    uses one (in the one-element order the empty walk already has sup-section ⊥ = ⊤). \
    The minimax equalities hold for every bounded linear order, the trivial one \
    included. With α the order dual, the same result covers the maximum capacity dioid \
    (max, min) of the same section. The source's remark on minimum spanning trees (Hu \
    1961) is not formalized."
