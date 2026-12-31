/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Assignment.Tropical

/-! # Collected results on tropical determinants and assignment -/

register_result "tropical-determinant-assignment" where
  title := "The Hungarian method computes tropical determinants of integer cost matrices"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Remark 1.2.5 and the singularity criterion",
      locator := "2014 draft, §1.2, (1.2.6) and Remark 1.2.5, p. 14, and §1.3, pp. 15–16" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Assignment.permanent_eq_matchingCost,
    Cslib.Algorithms.Lean.Assignment.permanent_eq_hungarian,
    Cslib.Algorithms.Lean.Assignment.isTropicallySingular_iff_hungarian
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent primary24749 checked the 11 August 2014 draft, \
    printed pp. 14–16, at a07972856eba. See \
    https://github.com/cslib-community/cslib-frontier/pull/24749#issuecomment-8234200440"
  scope := "For complete square assignments with finite costs in a linearly ordered cancellative \
    additive commutative monoid with monotone addition, the min-plus permanent equals the cost \
    of any optimal perfect matching. For integers the Hungarian method supplies the matching. \
    Singularity then means another perfect matching has the same cost. No running time or \
    algorithm for finding a second optimum is claimed."
