/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Wendel

/-! # Wendel's theorem on random open hemispheres -/

register_result "wendel-hemisphere" where
  title := "Wendel's theorem on random open hemispheres"
  topic := "geometric probability"
  sources := [
    { paper := Wendel1962, theorem := "Eq. (1)",
      locator := "Math. Scand. 11(1), 1962, Eq. (1), printed pp. 109–110" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.wendel_theorem
  ]
  review := .recorded
  scope := "For ambient dimension d ≥ 1 and sample size n ≥ 1 (Wendel's n and N respectively), \
    the probability under the product of n copies of the uniform probability measure \
    sphereMeasure d on S^{d - 1} ⊂ EuclideanSpace ℝ (Fin d) that the n points lie strictly inside \
    a common open hemisphere {z | 0 < ⟪z, w⟫} (for some unit vector w) equals \
    wendelProb n d = 2^{-(n - 1)} * ∑_{k < d} C(n - 1, k). This formalizes the i.i.d. uniform \
    spherical case of Wendel's broader reflection-invariant, almost-sure general-position theorem."
