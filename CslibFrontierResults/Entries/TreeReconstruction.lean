/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.TreeReconstruction.Recognition

register_result "tree-reconstruction" where
  title := "Recursive reconstruction realizes every entry of a rational four-point pseudometric"
  topic := "metric geometry"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6, constructive sufficiency over the rationals",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.reconstruct_spec]
  review := .agentReviewed
  reviewNote := "Independent Codex agent checked 359ce16c9675dda3825fc2fdd4dadbe6a3888d0e \
    against the draft, pp. 172–174, including the change to the induction step."
  scope := "Nonempty duplicate-free lists with rational symmetric zero-diagonal tables \
    satisfying triangle and ordered four-point inequalities. Distinct labels may coincide. \
    Shortening before recursion yields a rooted binary tree with nonnegative rational \
    lengths. No uniqueness, zero-edge contraction or invalid-input recognition."

register_result "tree-recognition" where
  title := "Rational tree distance recognition with rejection witnesses in at most n⁴ quartet tests"
  topic := "metric geometry"
  sources := [
    { paper := MaclaganSturmfels2014,
      theorem := "Lemma 4.3.6, rational algorithmic application",
      locator := "11 August 2014 draft, §4.3, p. 173 (PDF 179)" }
  ]
  theorems := [Cslib.Algorithms.Lean.TreeReconstruction.recognize_spec]
  review := .agentReviewed
  reviewNote := "Independent Codex agent compared a2fe522fd61b83e4d968f82e2175913b94dd70d5 \
    with pp. 172–174 of the draft, including repetitions and the scope of the count."
  scope := "Arbitrary rational tables on a nonempty list of n distinct labels. Each test \
    checks a diagonal entry, symmetry and an ordered four-point inequality. Acceptance \
    guarantees reconstruction. A failure excludes all rooted binary realizations with \
    nonnegative rational edges. The scan and count are original. Reconstruction cost, \
    machine runtime, zero-edge contraction and uniqueness are excluded."
