/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.Isoperimetric

/-!
# Collected results: the Gaussian isoperimetric function
-/

register_result "odonnell-gaussian-isoperimetric-function" where
  title := "The Gaussian isoperimetric function and its symmetry"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Definition 5.26",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 125" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_of_mem_Ioo,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_zero,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_one,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_cdf,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_one_sub,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_half,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_nonneg,
    Cslib.ForMathlib.ProbabilityTheory.gaussianIsoperimetric_le
  ]
  scope := "On (0, 1), U is the standard Gaussian density evaluated at the standard Gaussian \
    quantile. It takes values between zero and 1/√(2π) and satisfies U(1 − α) = U(α). \
    The real-valued extension is zero at both endpoints and outside the interval."

register_result "odonnell-gaussian-isoperimetric-asymptotic" where
  title := "Small-volume asymptotic of the Gaussian isoperimetric function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 5.27",
      locator := "arXiv:2105.10386v1, §5.4, printed p. 125" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.isEquivalent_gaussianIsoperimetric
  ]
  scope := "As α tends to zero from above, U(α) is asymptotic to α√(2 ln(1/α)), with \
    natural logarithm. The tail asymptotic follows from two-sided Mills ratio bounds."

register_result "odonnell-gaussian-isoperimetric-concavity" where
  title := "Differential equation and concavity of the Gaussian isoperimetric function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.43",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.hasDerivAt_gaussianIsoperimetric,
    Cslib.ForMathlib.ProbabilityTheory.hasDerivAt_deriv_gaussianIsoperimetric,
    Cslib.ForMathlib.ProbabilityTheory.continuousOn_gaussianIsoperimetric,
    Cslib.ForMathlib.ProbabilityTheory.strictConcaveOn_gaussianIsoperimetric
  ]
  scope := "On (0, 1) the derivative is the negative quantile and the second derivative \
    equals −1/U. The continuous extension is strictly concave on the entire closed interval [0, 1]."
