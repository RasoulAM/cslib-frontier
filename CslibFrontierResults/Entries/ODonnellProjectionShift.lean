/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.WeightedShift
import CslibFrontier.Foundations.Probability.Gaussian.ProjectionShift

/-!
# Collected results: translation of weighted Gaussian expectations
-/

register_result "gaussian-weighted-shifts" where
  title := "Weighted Gaussian translation bounds with directional derivatives"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_sub_mul_stdGaussian_le
  ]
  scope := "For a standard Gaussian G in a finite-dimensional real inner product space, \
    take a continuous g bounded in absolute value by B with bounded directional \
    derivative along v. The absolute value of E[(g(G+v) - g(G)) w(G)] is at most \
    B E|w(G) ⟪v,G⟫ - D_v w(G)| when w has that directional derivative and w and \
    both terms inside the absolute value are integrable."

register_result "gaussian-projection-shifts" where
  title := "Linear and centered quadratic weights in Gaussian translation estimates"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_sub_mul_inner_stdGaussian_le,
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_sub_mul_centered_sq_stdGaussian_le
  ]
  scope := "For a standard Gaussian G in a finite-dimensional real inner product space, \
    take a continuous g bounded in absolute value by B with bounded directional \
    derivative along v. The absolute value of E[(g(G+v) - g(G)) w(G)] is bounded \
    by 2B ‖u‖ ‖v‖ for w(x) = ⟪u,x⟫ and by 4B ‖u‖² ‖v‖ for w(x) = ⟪u,x⟫² - ‖u‖²."
