/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.ShortestPaths.TropicalCell

/-! # Tropical hull certificates and cells of feasible potentials -/

register_result "tropical-hull-certificates" where
  title := "Tropical hull membership, sparse generators and separation"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Propositions 5.2.6, 5.2.7, 5.2.10 and 5.2.17",
      locator := "11 August 2014 draft, §5.2, pp. 229–235, equation (5.2.5)" }
  ]
  theorems := [
    Cslib.Algorithms.Tropical.mem_hull_iff_combination,
    Cslib.Algorithms.Tropical.exists_small_generators,
    Cslib.Algorithms.Tropical.notMem_hull_iff_separates,
    Cslib.Algorithms.Tropical.exists_least_generators
  ]
  corollaries := [
    Cslib.Algorithms.Tropical.contains_eq_true
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent spectral_source checked the 2014 draft, PDF pp. 232–241, \
    https://github.com/cslib-community/cslib-frontier/pull/24936#issuecomment-8246082746."
  scope := "Linearly ordered additive commutative group with finite-valued coordinates. \
    Finite combinations and least generators allow any nonempty coordinate set. The latter \
    uses a finite generating family and fixes one coordinate at zero. Carathéodory and \
    separation use a finite nonempty coordinate set. The finite test also handles zero \
    coordinates. No runtime claim."

register_result "tropical-potential-cell" where
  title := "Bounded feasible potentials as a tropical cell of the shortest distance rows"
  topic := "graph algorithms"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Proposition 5.2.14",
      locator := "11 August 2014 draft, §5.2, p. 233, equation (5.2.5) on p. 232" }
  ]
  theorems := [
    Cslib.Algorithms.ShortestPaths.exists_tropical_cell
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.IsShortestDistanceMatrix.isFeasiblePotential_iff_mem_hull
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent spectral_source checked the 2014 draft, PDF pp. 232–241, \
    https://github.com/cslib-community/cslib-frontier/pull/24936#issuecomment-8246082746."
  scope := "Finite nonempty vertex set over an ordered field. The feasible set is nonempty \
    and bounded in every coordinate difference. Missing arcs are allowed. The cell is defined \
    by all contacts at a feasible point, including forced ties."
