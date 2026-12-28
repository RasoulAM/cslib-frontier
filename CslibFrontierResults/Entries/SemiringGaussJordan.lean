/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.GaussJordan

/-! # Collected results: the generalized Gauss–Jordan method -/

register_result "semiring-gauss-jordan-floyd" where
  title := "In the idempotent case without 0-absorbing circuits, the generalized Gauss–Jordan \
    method (Algorithm 4′) with any covering pivot list computes A*"
  topic := "graph algorithms"
  sources := [
    { paper := GondranMinoux2008,
      theorem := "Chapter 4, Algorithm 4′",
      locator := "Ch. 4, §5.2, pp. 151–152" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.one_add_foldl_fwStep_eq_partialStar
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.fwStep_one_add,
    Cslib.Algorithms.ShortestPaths.foldl_fwStep_one_add
  ]
  review := .recorded
  scope := "Any Mathlib Semiring; the no-0-absorbing-circuit hypothesis is the existing \
    CycleAbsorbed, which also covers the empty circuit and so forces additive idempotence \
    (derived, not assumed). The book states the method over topological dioids, which need \
    not be idempotent; that case is not covered, and with pivots allowed to repeat it is \
    false (over ℕ the pivot list [0, 1, 1, 2] counts a walk twice; an in-file example shows \
    it). No commutativity or order is needed, and the pivots may come in any order covering \
    every vertex. The book's further claim A⁺ = A[n], Algorithm 4 with pivot stars, and \
    Theorem 7 are not formalized."
