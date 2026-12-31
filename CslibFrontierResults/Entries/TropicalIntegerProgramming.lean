/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Knapsack.TropicalDP

/-! # Nonnegative integer programming by tropical coefficient extraction -/

register_result "tropical-integer-programming" where
  title := "The minimum cost of a nonnegative integer solution as a tropical coefficient"
  topic := "algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Proposition 1.2.3 with positive common column sum",
      locator := "11 August 2014 draft, §1.2, p. 13, equations (1.2.4) and (1.2.5)" }
  ]
  theorems := [
    Cslib.Algorithms.Tropical.coeff_pow_eq_iff_isLeast,
    Cslib.Algorithms.Tropical.coeff_pow_eq_top_iff,
    Cslib.Algorithms.Tropical.coeff_pow_le_iff
  ]
  corollaries := [
    Cslib.Algorithms.Tropical.coefficientTable_read,
    Cslib.Algorithms.Tropical.coefficientTable_eq_iff_isLeast,
    Cslib.Algorithms.Tropical.coefficientTable_candidates,
    Cslib.Algorithms.Lean.Knapsack.isGreatest_unboundedProfit
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent spectral_source checked the 2014 draft, PDF pp. 19–20, \
    https://github.com/cslib-community/cslib-frontier/issues/25007#issuecomment-8249133299."
  scope := "Natural matrix, target and multiplicities. Finite costs in a linearly ordered \
    cancellative additive commutative monoid. The unrestricted theorem requires a positive \
    common column sum (omitted in the draft) and the corresponding target sum. Otherwise \
    the power fixes the count. Infinite cost denotes infeasibility. The executable table, \
    candidate count and positive-weight knapsack application are extensions. No runtime bound."
