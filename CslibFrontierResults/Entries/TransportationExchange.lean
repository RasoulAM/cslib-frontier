/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation

register_result "murota-fixed-supply-transportation-exchange" where
  title := "Symmetric exchange for fixed-supply integral transportation (Murota 2003)"
  topic := "graph algorithms"
  sources := [
    { paper := Murota2003,
      theorem := "Theorem 9.26(1), M-convex flow induction, fixed-supply linear-cost consequence",
      locator := "Section 9.6.1, Theorem 9.26(1), p. 270 and equation (9.81), p. 269. \
        Section 9.6.2, equation (9.84), p. 273" }
  ]
  theorems := [Cslib.Algorithms.Lean.MaxFlow.IsIntegralTransportPlan.exists_minCost_exchange]
  review := .agentReviewed
  reviewNote := "Independent non-author Codex primary-source check at \
    c4d57a79398570f0fa9eca686abf51582b0aed06 \
    against Murota, Discrete Convex Analysis (SIAM, 2003), printed pp. 269, 270, 273. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/24540#issuecomment-8221802721."
  scope := "In the SIAM 2003 PDF, printed pp. 269, 270, 273 are PDF pp. 287, 288, 291. \
    In (9.81) the graph consists of disjoint finite suppliers and receivers with one directed \
    arc per pair. The entrance function is the M-convex indicator of the singleton supply. \
    The arc costs are linear on the nonnegative integers and +∞ elsewhere. The divergence \
    is supply at the suppliers and negative demand at the receivers. Every cell is bounded \
    by its row supply, so feasible demands have attained finite values. The auxiliary \
    potential-side functions in the source hypotheses can all be zero. In (9.84) use r, q \
    as the first and second source demands. The strict differences select the exchange \
    signs and ensure the decremented coordinates r j and q k are positive. Each unshifted \
    minimum is at most the corresponding input-plan cost, giving the bound for any feasible \
    input pair. Coverage is limited to the fixed-supply linear-cost exchange consequence \
    for integer costs. Lean extends the cost codomain to linearly ordered additive \
    commutative groups. Arbitrary convex arc costs, general network induction, conjugacy, \
    and efficiency are outside scope."
