/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.TreeReconstruction.RemovablePair

register_result "tree-removable-pair" where
  title := "A maximizing triple recovers both limbs and all distances to other labels"
  topic := "metric geometry"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6, numerical step of the converse proof",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.removablePair]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked 1f65fd6ffb2c33addb6bb1cc0903d1f928b9219b \
    against the induction step on p. 173."
  scope := "Ordered distinct triples on rational symmetric tables satisfying triangle and \
    four-point inequalities. No separation or zero diagonal required. The residual triangle \
    bound for all outside pairs is additional. Grafting and reconstruction remain open."
