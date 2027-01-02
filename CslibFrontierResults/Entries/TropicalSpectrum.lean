/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Games.TropicalSpectrum

/-! # Tropical eigenvectors and the minimum cycle mean -/

register_result "tropical-spectrum-minimum-cycle-mean" where
  title := "Minimum cycle mean, the potential LP and critical columns of the tropical closure"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Theorem 5.1.1, Proposition 5.1.2 and Theorem 5.1.3",
      locator := "11 August 2014 draft, §5.1, pp. 220–223, equations (5.1.1) and (5.1.3)" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.ArcGraph.exists_unique_tropicalEigenvalue,
    Cslib.Algorithms.ShortestPaths.ArcGraph.IsMinCycleMean.isLeast_closedWalk,
    Cslib.Algorithms.ShortestPaths.ArcGraph.IsMinCycleMean.isGreatest_potential,
    Cslib.Algorithms.ShortestPaths.ArcGraph.IsMinCycleMean.exists_criticalColumns
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.isTropicalEigenvector_distanceGraph_iff,
    Cslib.Algorithms.Games.MeanPayoff.exists_isTropicalEigenvector_iff_eq_karpMinCycleMean
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent source check of the 2014 draft, PDF pp. 226–229, \
    https://github.com/brandonweeks/cslib-frontier/commit/94acb75d0eb672049b641f1abc0a10ab584a8ca3."
  scope := "Finite nonempty directed graphs with ordered-field weights and nonempty walks \
    between all ordered pairs, excluding the loopless singleton. Missing entries are infinite. \
    The minimum over simple cycles also minimizes over all nonempty closed walks. Kleene plus \
    uses shortest nonempty walks of at most n arcs. The image uses finite coefficients on \
    zero-diagonal columns. The rational Karp application ignores ownership and makes no \
    runtime claim."
