/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.ConvexGradient
import CslibFrontier.Foundations.Probability.Gaussian.CutoffStein

/-!
# Collected results: translated convex cutoffs and directional Gaussian weights
-/

register_result "gaussian-convex-gradient" where
  title := "Variation of translated cutoff derivatives under Gaussian comparison"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.measureReal_convex_outer_strip_le,
    Cslib.ForMathlib.ProbabilityTheory.integral_norm_fderiv_convexCutoff_sub_le,
    Cslib.ForMathlib.ProbabilityTheory.hasFDerivAt_integral_convexCutoff,
    Cslib.ForMathlib.ProbabilityTheory.norm_fderiv_integral_convexCutoff_sub_le
  ]
  scope := "Let a finite Borel measure differ by at most δ on measurable convex events \
    from the image of a d-dimensional standard Gaussian under a linear map admitting \
    preimages of norm at most 1/r times the output norm, with r positive. For a \
    convex set K in the target real inner product space, at scale t ≠ 0 and width \
    ε > 0, each translated outer strip has mass at most \
    B = 7 d^(1/4) ε/(r |t|) + 2δ. The integrated norm of the cutoff derivative \
    difference between shifts a and b is at most 32 B ‖a - b‖/ε²."

register_result "gaussian-cutoff-small-noise" where
  title := "A small-noise bound for a centered quadratic Gaussian weight"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_convexCutoff_sub_mul_centered_sq_le
  ]
  scope := "Under the comparison and scaling hypotheses of gaussian-convex-gradient, \
    let f(z) be the cutoff of the convex set K averaged at t y + z. For standard \
    Gaussian G in the target space, the absolute value of the expectation of \
    (f(sG + a) - f(sG + b)) (⟪u,G⟫² - ‖u‖²) is at most \
    32 B ‖a - b‖ |s| ‖u‖² √(2/π)/ε². This independent estimate does not prove \
    the general cutoff step or the third-moment comparison in Theorem 5.38."
