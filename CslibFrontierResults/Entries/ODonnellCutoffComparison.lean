/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.CutoffComparison
import CslibFrontier.Foundations.Probability.Gaussian.ShiftDerivative

/-!
# Collected results: width-independent estimates for Gaussian cutoffs
-/

register_result "gaussian-shift-derivative" where
  title := "Derivatives of Gaussian averages of bounded measurable tests"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.fderiv_integral_stdGaussian_apply,
    Cslib.ForMathlib.ProbabilityTheory.norm_fderiv_integral_stdGaussian_sub_le
  ]
  scope := "Let T be a surjective linear map from a finite-dimensional real inner product \
    space to a real normed space and G standard Gaussian in its domain. For a measurable \
    test h bounded by B in absolute value, the derivative of E[h(T G + z)] along \
    T u is E[h(T G + z) ⟪u,G⟫]. If every output admits a lift of norm at most 1/r \
    times its norm, r > 0, the derivative is 2B/r²-Lipschitz."

register_result "gaussian-cutoff-translation" where
  title := "Width-independent translation estimates for Gaussian cutoffs"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_cutoff_discrepancy_mul_centered_sq_le,
    Cslib.ForMathlib.ProbabilityTheory.norm_fderiv_gaussian_convexCutoff_sub_le
  ]
  scope := "Given finite Borel measures within δ on measurable convex events, let f(z) \
    be the difference of their integrals of the cutoff of a convex K at t y + z. \
    For standard Gaussian G and s ≠ 0, the absolute value of the expectation of \
    (f(sG+a) - f(sG+b)) (⟪u,G⟫² - ‖u‖²) is at most 4δ ‖u‖² ‖a-b‖/|s|. Separately, \
    for a linear map T from a finite-dimensional real inner product space to a real \
    normed space with lifts of norm at most 1/r times the output norm, r > 0, the \
    Gaussian average of the cutoff of any set at T G + z has 2/r²-Lipschitz derivative. \
    Both estimates are uniform in the width. The general comparison remains open."
