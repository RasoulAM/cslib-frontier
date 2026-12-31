/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Assignment.TropicalRankSeparation

/-! # Tropical rank and the width of min-plus factorizations -/

register_result "tropical-rank-min-plus-factorization" where
  title := "Min-plus factor width, column hulls and the unique assignment lower bound"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Proposition 5.3.5 and the outer inequality of (5.3.1)",
      locator := "11 August 2014 draft, §5.3, pp. 241–243, Definitions 5.3.1 and 5.3.3" }
  ]
  theorems := [
    Cslib.Algorithms.Tropical.barvinokRank_le_iff_hull,
    Cslib.Algorithms.Tropical.barvinokRank_le_iff_mul,
    Cslib.Algorithms.Tropical.tropicalRank_le_barvinokRank
  ]
  corollaries := [
    Cslib.Algorithms.Tropical.IsFactorization.tropicalRank_le
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent spectral_source checked the 2014 draft, PDF pp. 247–249, \
    https://github.com/cslib-community/cslib-frontier/issues/24997#issuecomment-8248273254."
  scope := "Finite matrices over a linearly ordered additive commutative group. The hull \
    criterion requires a nonempty row type. The comparison is direct and covers only the \
    outer inequality of (5.3.1). No Kapranov rank, infinite costs or runtime claim."

register_result "tropical-rank-diagonal-separation" where
  title := "Barvinok rank is unbounded at tropical rank two"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Proposition 5.3.9 and the rank assertion of Example 5.3.18",
      locator := "11 August 2014 draft, §5.3, pp. 244–245 and 249, matrix (5.3.5)" }
  ]
  theorems := [
    Cslib.Algorithms.Tropical.barvinokRank_one_le_iff,
    Cslib.Algorithms.Tropical.tropicalRank_one
  ]
  corollaries := [
    Cslib.Algorithms.Tropical.exists_tropicalRank_two_and_barvinokRank_gt
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent spectral_source checked the 2014 draft, PDF pp. 250–251 \
    and 255, https://github.com/cslib-community/cslib-frontier/issues/24997#issuecomment-8248273254."
  scope := "Ordinary identity matrix with positive one in a linearly ordered additive \
    commutative group. Exact width threshold for positive size, tropical rank two from \
    size two on. No support-poset characterization or asymptotic estimate."
