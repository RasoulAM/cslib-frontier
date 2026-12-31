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

register_result "murota-valuated-matroid-optimality" where
  title := "Improving exchanges and the local optimality criterion for valuated matroids"
  topic := "combinatorial optimization"
  sources := [
    { paper := Murota2003,
      theorem := "Proposition 6.23 and Theorem 6.26(1), basis indicator cases",
      locator := "Section 6.6, (6.50), pp. 146–147 and Section 6.7, (6.56), p. 148" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Matroid.IsBasisValuation.exists_improving_exchange,
    Cslib.Algorithms.Lean.Matroid.IsBasisValuation.optimal_iff_no_improving_exchange
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked f64d3fc6b2c66ab28b27a40389934169a44a486a \
    against Murota, Discrete Convex Analysis (SIAM, 2003), pp. 72 and 146–148."
  scope := "Use negative scores on basis indicators and positive infinity elsewhere. \
    The valuation axiom (VM) gives the M-convex exchange inequality after negation. \
    The two difference sets are the positive and negative supports in (6.50). \
    In (6.56) unchanged moves are ties and infeasible moves cannot improve. \
    Lean works directly on bases, allowing linearly ordered additive commutative groups. \
    General lattice domains, Theorem 6.26(2) and algorithmic bounds are outside scope."
