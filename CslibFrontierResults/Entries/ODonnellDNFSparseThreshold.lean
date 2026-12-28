/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.DNF.SparseThreshold

/-!
# Collected results: sparse polynomial thresholds for DNFs
-/

register_result "odonnell-dnf-ptf-sparsity" where
  title := "DNFs admit threshold representations of quadratic sparsity in their size"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.13",
      locator := "arXiv:2105.10386v1, §5.6, p. 135, Definitions 4.1 and 4.3, pp. 93–94" }
  ]
  theorems := [Cslib.BitString.exists_isPTFOn_dnf_card_le]
  scope := "Every s-term DNF on n ≥ 1 variables has a strict polynomial threshold \
    representation supported on at most 4n(2s + 1)² characters. For s ≥ 1 this is at most \
    36ns², proving the requested O(ns³) bound and its O(ns²) improvement. Empty formulas, \
    repeated literals and contradictory terms are allowed."
