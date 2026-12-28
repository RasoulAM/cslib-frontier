/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.SubdominantUltrametric

/-! # Collected results: ultrametrics in the bottleneck semiring -/

register_result "ultrametric-matrix-idempotent-bottleneck" where
  title := "A matrix with bottom diagonal is ultrametric iff it is idempotent in the (min, max) \
    semiring"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Proposition 6.14.1",
      locator := "Ch. 4, §6.14, p. 167" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_iff_sq
  ]
  review := .recorded
  scope := "Values lie in any linear order with bottom and top (the source uses ℝ₊; a top is \
    added as the neutral element of min). The source's dissimilarities are symmetric with \
    d_ij = 0 iff i = j; the bottom diagonal is kept, but symmetry and d_ij = ⊥ → i = j are not \
    assumed, so the statement also covers asymmetric matrices and pseudo-ultrametrics."

register_result "subdominant-ultrametric" where
  title := "The subdominant ultrametric of a dissimilarity matrix is its (n−1)-th power in the \
    (min, max) semiring"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Proposition 6.14.2",
      locator := "Ch. 4, §6.14, pp. 167–168" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.isUltrametricMatrix_subdominant,
    Cslib.Algorithms.ShortestPaths.subdominant_le,
    Cslib.Algorithms.ShortestPaths.le_subdominant_iff,
    Cslib.Algorithms.ShortestPaths.toBottleneck_pow_eq_subdominant
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.le_subdominant,
    Cslib.Algorithms.ShortestPaths.one_add_pow_eq_subdominant,
    Cslib.Algorithms.ShortestPaths.isSymm_subdominant
  ]
  review := .recorded
  scope := "Same setting as Proposition 6.14.1: any bounded linear order, no symmetry and no \
    d_ij = ⊥ → i = j assumed (symmetry is shown to pass to the subdominant ultrametric). \
    subdominant D is defined as (I ⊕ D)^(n−1), the book's quasi-inverse D*, so ultrametricity, \
    subdominant D ≤ D and maximality hold for every D, its diagonal being ignored; for D with \
    bottom on the diagonal it equals the book's D^(n−1) = D^n = ⋯ \
    (toBottleneck_pow_eq_subdominant). The stabilization uses Theorem 1 of Chapter 4, §3.3. The \
    correspondence with indexed hierarchical classifications, which the source cites from \
    Benzécri, is not formalized."
