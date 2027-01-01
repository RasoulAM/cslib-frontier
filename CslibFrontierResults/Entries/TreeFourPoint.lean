/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.FourPoint

register_result "tree-four-point-necessity" where
  title := "Distances in positive-length metric trees satisfy the four-point condition"
  topic := "metric geometry"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6, necessary direction for positive edge lengths",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.ForMathlib.SimpleGraph.MetricGraph.fourPoint_of_isTree]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked c88d6ef6f95502b60198fd87e22f91a35845a71f \
    against the draft, pp. 171–173, including its allowance for zero lengths."
  scope := "Arbitrary ordered points of a finite metric tree, including interior points \
    and repetitions. Permuting the inequality excludes a unique maximum. Edges have \
    strictly positive real length. Zero-edge contraction and reconstruction remain open."
