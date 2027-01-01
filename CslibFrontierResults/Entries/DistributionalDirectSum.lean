/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.DirectSumInfo

/-!
# Collected result: Per-coordinate distributional embedding at equal reached cost
-/

open Cslib.Communication in
register_result "binary-tree-reached-cost-distributional-embedding" where
  title := "Single-copy distributional embedding at equal reached cost"
  topic := "communication complexity"
  original := true
  sources := []
  theorems := [
    Protocol.SolvesCoordinates.exists_mixedProtocol_le_average_with_reachedCost_eq
  ]
  scope := "Independent formulation in the native binary-tree model. For a positive number of \
    independent copies of one input law and relation on finite inputs, a deterministic protocol \
    meeting the same distributional error bound in each coordinate yields a mixed single-copy \
    protocol with that error bound and at most the original internal information per copy, \
    itself bounded by the original communication per copy. By prepending fixed bits if needed, \
    the single-copy protocol matches the original worst-case reached communication, measured \
    over all inputs and supported coins. No optimality assumption is needed. The sampling \
    argument is based on Braverman–Rao, arXiv:1106.3595v1, proof of Theorem 3.17, pp. 9–10. \
    Finite fixed-choice message transport is separate; transport of public tags and full \
    amortization remain open. No source coverage claimed."
