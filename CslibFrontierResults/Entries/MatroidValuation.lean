/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Matroid.Valuation

register_result "murota-valuated-matroid-exchange" where
  title := "Price shifts and symmetric exchange of maximizing matroid bases"
  topic := "combinatorial optimization"
  sources := [
    { paper := Murota2003,
      theorem := "Exchange of maximizers following (2.75) and valuation under prices (2.76)",
      locator := "Section 2.4.2, p. 72, (VM) and discussion of (2.75)–(2.76)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Matroid.IsBasisValuation.sub_sum,
    Cslib.Algorithms.Lean.Matroid.IsBasisValuation.exchange_maximizers
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked da1c6840b80bfa72bb58663a76735831ed0297b0 \
    against Murota, Discrete Convex Analysis, SIAM 2003, printed p. 72 (PDF p. 93). \
    The agent rechecked the finite ground set formulation in PR #25182."
  scope := "A fixed finite matroid supplies the nonempty feasible family in (2.75). \
    Only bases are scored, ignoring values elsewhere in place of minus infinity. \
    Linearly ordered additive commutative groups generalize the real scores. \
    The results cover price shifts and the symmetric exchange step for maximizers, \
    leaving the construction of their matroid and the characterization in Theorem 2.32 open."
