/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Matroid.TropicalPlucker

register_result "tropical-plucker-basis-valuations" where
  title := "Tropical Plücker relations characterize matroid basis valuations"
  topic := "combinatorial optimization"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Valuations following Definition 4.4.1 and the quartet condition in Lemma 4.3.6",
      locator := "2014 draft, §4.4, (4.4.2), pp. 183–184 and §4.3, p. 173" },
    { paper := Murota2003,
      theorem := "Valuated exchange axiom (VM)",
      locator := "Section 2.4.2, p. 72, (VM) and (2.75)" }
  ]
  theorems := [
    Cslib.Algorithms.Lean.Matroid.isBasisValuation_iff_tropicalPlucker,
    Cslib.Algorithms.Lean.Matroid.isBasisValuation_iff_fourPoint
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked 49347e773e6ae82f3e96bfc0142cad70b0e0eb95 \
    against Maclagan and Sturmfels (11 August 2014), pp. 173, 183–184 and Murota (2003), p. 72."
  scope := "Negate maximizing scores on the bases of a given finite matroid. Nonbases \
    have infinite cost by omission. Any term forces the required sizes and ranks. \
    Empty supports impose no constraint and nested sets give an automatic tie. \
    Coordinates are representatives before quotienting by constant shifts, generalized \
    to linearly ordered additive commutative groups. The uniform rank-two equivalence \
    uses only the distinct-label quartet inequality, without metricity, tree realization \
    or a claim about the tropical Grassmannian."
