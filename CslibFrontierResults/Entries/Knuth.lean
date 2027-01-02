/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Knuth

/-! # Knuth's generalized Dijkstra algorithm -/

register_result "knuth-superior-grammars" where
  title := "Minimum derivation costs and uniqueness for superior grammars"
  topic := "algorithms"
  sources := [
    { paper := Knuth1977,
      theorem := "Height, emptiness, algorithm correctness, settlement order and uniqueness",
      locator := "§2(B), p. 2 and §§3–5, pp. 3–4" }
  ]
  theorems := [
    Cslib.Algorithms.Knuth.Grammar.solve_correct,
    Cslib.Algorithms.Knuth.Grammar.nondecreasing,
    Cslib.Algorithms.Knuth.Grammar.relax_solve,
    Cslib.Algorithms.Knuth.Grammar.unique_solution
  ]
  corollaries := [
    Cslib.Algorithms.Knuth.Grammar.solve_emptiness,
    Cslib.Algorithms.Knuth.Grammar.height_unique
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex source agent knuth77-source checked commit 7ec758af1e \
    against Knuth1977, printed pp. 1–4, including §§2(B), 3–5. Agent review only. \
    See [source check](manual/sources/knuth.md#knuth1977)."
  scope := "Finite ordered production trees represent fully parenthesized terms. Costs range \
    over a linear order with top. The solver rescans productions and breaks ties by symbol \
    order. Strict growth at finite outputs suffices for uniqueness. The two §2(B) instances \
    use Boolean productivity and height counting a leaf as one. The priority-queue runtime \
    estimate and other application reductions are outside this entry."
