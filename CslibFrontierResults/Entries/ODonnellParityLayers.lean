/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.ParityLayers

/-!
# Collected results: exact normal form size and layered upper bounds for parity
-/

register_result "odonnell-parity-layers" where
  title := "Parity by normal forms and alternating circuits"
  topic := "circuit complexity"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 4.12(a–d)",
      locator := "arXiv:2105.10386v1, §4.6, printed p. 108" }
  ]
  theorems := [
    Cslib.Logic.PL.isLeast_parity_normal_forms,
    Cslib.Circuits.Boolean.Unbounded.Alternating.exists_parity
  ]
  scope := "For n ≥ 1 the minimum number of terms in a DNF and the minimum number of \
    clauses in a CNF computing parity are both 2^(n−1). For every n and every depth d ≥ 2, \
    a strictly layered alternating circuit computes parity with at most \
    (d−1) 2^(d−1) n^(1−1/(d−1)) 2^(n^(1/(d−1))) interior gates. In Lean the depth \
    parameter is d minus two. At depth three this gives 8 √n 2^√n."
