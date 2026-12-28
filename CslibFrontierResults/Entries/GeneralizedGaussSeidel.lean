/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.GaussSeidel

/-! # Collected results: the generalized Gauss–Seidel iteration -/

register_result "generalized-gauss-seidel-finite-convergence" where
  title := "The generalized Gauss–Seidel iterates equal a row of A* from sweep max K 1 on when \
    A^(K) = A^(K+1)"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 5 (i), first statement, and Algorithm 2",
      locator := "Ch. 4, §4.2, pp. 130–132" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.gaussSeidelIter_single_eq_of_ge
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.gaussSeidelIter_eq_of_ge,
    Cslib.Algorithms.ShortestPaths.vecMul_partialStar_le_gaussSeidelIter,
    Cslib.Algorithms.ShortestPaths.gaussSeidelIter_le
  ]
  review := .recorded
  scope := "The dioid is a Mathlib Semiring with PartialOrder and CanonicallyOrderedAdd; \
    the lower and upper bounds on the iterates (corollaries) need only a Preorder. The book \
    splits A = L ⊕ U with zero diagonal and updates in index order; here each \
    update z_j ↦ b_j ⊕ (z A)_j \
    uses the current value of every component including z_j, and the sweep order is any \
    list visiting every index. Existence of A* is the hypothesis A^(K+1) = A^(K). The headline \
    is the book's data: b the unit row e_j, an order starting at j, and a_jj = 0; then every \
    sweep from max K 1 on equals e_j A^(K). For general b and order the bound is K + 1 sweeps \
    (gaussSeidelIter_eq_of_ge), and an in-file example shows it is sharp. The book's printed \
    proof only supports K + 1 sweeps; the K-sweep bound for K ≥ 1 uses an added first-sweep \
    argument, and the book's statement fails at K = 0. The second statement of Theorem 5 (i) is \
    the contrapositive for K ≥ 1 (false at K = 0) and is not stated separately; the stopping \
    rule itself is not modelled. The quasi-invertible-diagonal variant and Theorem 5 (ii) are \
    not covered."
