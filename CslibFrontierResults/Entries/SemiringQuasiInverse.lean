/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.QuasiInverse

/-! # Collected results: the quasi-inverse of a matrix over a semiring -/

register_result "semiring-quasi-inverse-least-solution" where
  title := "The quasi-inverse of a matrix over a dioid gives the least solutions of \
    Y = Y A + B and Z = A Z + B"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Properties 3.4.1 and 3.4.2",
      locator := "Ch. 4, §3.4, pp. 127–128" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.mul_partialStar_eq,
    Cslib.Algorithms.ShortestPaths.partialStar_mul_eq,
    Cslib.Algorithms.ShortestPaths.mul_partialStar_isLeast,
    Cslib.Algorithms.ShortestPaths.partialStar_mul_isLeast
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.mul_partialStar_apply_le,
    Cslib.Algorithms.ShortestPaths.partialStar_mul_apply_le,
    Cslib.Algorithms.ShortestPaths.vecMul_partialStar_apply_le
  ]
  review := .recorded
  scope := "Property 3.4.1 (B A* and A* B solve the equations) is stated over any \
    Mathlib Semiring. \
    For Property 3.4.2 the book's dioid is a semiring whose canonical preorder is an order; \
    here it is a Mathlib Semiring with a Preorder and CanonicallyOrderedAdd, which forces \
    the given preorder to be the canonical one, so antisymmetry is not assumed (a \
    generalization). The book says minimal; its proof gives least, as stated here. The lower \
    bound holds for every pre-fixed point (Y A + B ≤ Y), not only for solutions. Existence \
    of A* = A^(K) = A^(K+1) = ⋯ is the hypothesis partialStar A (K + 1) = partialStar A K, \
    which implies the whole chain (partialStar_eq_of_succ_eq). B may be any m × V or V × m \
    matrix, a generalization of the book's 1 ≤ m ≤ n; minimality is entrywise. Mathlib's \
    MinTropical carries the order dual to its canonical order, so these minimality \
    statements do not apply to it as instantiated."

register_result "semiring-partial-star-walk-sums" where
  title := "The partial sums of the quasi-inverse sum the weights of the walks with at most k arcs"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Property 3.2.1 (ii)",
      locator := "Ch. 4, §3.2, p. 122" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_apply_eq_sum_walksLe
  ]
  review := .recorded
  scope := "Any Mathlib Semiring, not necessarily commutative. Walks are lists of vertices \
    (walksLe), weighted left to right. Walks that use an arc of weight 0 \
    contribute 0, so the sum equals the source's sum over paths of the graph of A."

register_result "idempotent-partial-star-one-add-pow" where
  title := "Over an idempotent semiring the k-th partial sum of the quasi-inverse is (I + A)^k"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Proposition 3.1.1",
      locator := "Ch. 4, §3.1, p. 121" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_pow
  ]
  review := .recorded
  scope := "Any Mathlib Semiring with IsAddIdempotent; commutativity is not needed."

register_result "quasi-inverse-stable-equations" where
  title := "A stable quasi-inverse satisfies A* = I + A A* = I + A* A"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, equation (11)",
      locator := "Ch. 4, §3.3, pp. 125–127" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul,
    Cslib.Algorithms.ShortestPaths.partialStar_eq_one_add_mul_self
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_of_succ_eq
  ]
  review := .recorded
  scope := "Any Mathlib Semiring. The book defines A* as a limit; here existence is the finite \
    stabilization partialStar A (K + 1) = partialStar A K, which implies the chain is constant \
    from K on (partialStar_eq_of_succ_eq)."

register_result "quasi-inverse-no-absorbing-circuit" where
  title := "Without 0-absorbing circuits the quasi-inverse exists and equals A^(n−1)"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 1 (Carré et al. 1971; Gondran 1973)",
      locator := "Ch. 4, §3.3, p. 125" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_of_absorbs_circuits
  ]
  review := .recorded
  scope := "Any Mathlib Semiring, not necessarily commutative or idempotent. No 0-absorbing \
    circuit is the hypothesis 1 + w(c) = 1 for the weight of every nonempty closed walk c, \
    written out in the statement; the source states the condition for its circuits. The \
    conclusion is finite stabilization A^(k) = A^(n−1) for k ≥ n − 1; the equations of (11) \
    follow from quasi-inverse-stable-equations."

register_result "generalized-jacobi-finite-convergence" where
  title := "The generalized Jacobi iteration reaches B A* and stops when A* exists"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 4 (i) and Algorithm 1",
      locator := "Ch. 4, §4.1, p. 129" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.jacobiIter_succ_eq_of_ge,
    Cslib.Algorithms.ShortestPaths.jacobiIter_eq_mul_partialStar_of_succ_eq
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.jacobiIter_eq,
    Cslib.Algorithms.ShortestPaths.jacobiIter_eq_of_succ_eq
  ]
  review := .recorded
  scope := "Any Mathlib Semiring and any m × V right-hand side B (the book uses a row). The \
    iterates are modelled as values; the stopping rule is the hypothesis Y_{t+1} = Y_t. The \
    book's remark that a change after step K shows A* ≠ A^(K) is the contrapositive of \
    jacobiIter_succ_eq_of_ge at t = K."

register_result "semiring-quasi-inverse-nilpotent" where
  title := "A matrix whose entries form a p-nilpotent set has quasi-inverse A^(p)"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Theorem 3 (Minoux 1976)",
      locator := "Ch. 4, §3.3, pp. 126–127" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.partialStar_eq_of_nilpotent
  ]
  review := .recorded
  scope := "p-nilpotency of the entry set F is stated as: every list of p + 1 entries of A, with \
    repetition and in any order, has product 0. The book requires p > 0; p = 0 is allowed here. \
    The theorem gives finite stabilization A^(k) = A^(p) for k ≥ p; the equations \
    A* = I + A A* = I + A* A then follow from partialStar_eq_one_add_mul and \
    partialStar_eq_one_add_mul_self. Multiplication need not be commutative."
