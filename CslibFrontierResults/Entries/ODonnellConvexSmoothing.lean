/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
import CslibFrontier.Foundations.Probability.Gaussian.ConvexSmoothing

/-!
# Collected results: smooth tests for convex sets
-/

register_result "convex-quadratic-cutoff" where
  title := "Differentiable quadratic cutoffs of convex sets"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" },
    { paper := Bentkus2004, theorem := "Lemma 2.2 (background)",
      locator := "§2, p. 402" },
    { paper := Raic2019, theorem := "Lemma 2.1, outer cutoff profile (background)",
      locator := "arXiv:1802.06475v4, §2, pp. 8–9" }
  ]
  theorems := [
    Cslib.convexCutoff_eq_one,
    Cslib.convexCutoff_eq_zero,
    Cslib.convexCutoff_mem_Icc,
    Cslib.lipschitzWith_convexCutoff,
    Cslib.convex_superlevel_convexCutoff,
    Cslib.differentiable_convexCutoff,
    Cslib.lipschitzWith_fderiv_convexCutoff
  ]
  scope := "For positive width ε and any convex set in a real Hilbert space, the test \
    takes values in [0,1], equals one on the set and vanishes outside its open \
    ε-neighborhood. It has convex upper levels and is differentiable, with Lipschitz \
    constants at most 2/ε for the test and 16/ε² for its derivative. This Hilbert-space \
    argument gives a weaker derivative bound than the Euclidean 8/ε² in Bentkus."

register_result "gaussian-convex-smoothing" where
  title := "Comparison on convex sets via quadratic cutoffs at one width"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" },
    { paper := Bentkus2004, theorem := "Lemma 2.1 (background)",
      locator := "§2, p. 402" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.abs_integral_convexCutoff_sub_le,
    Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_stdGaussian_le_of_convexCutoff
  ]
  scope := "If a finite Borel measure and a standard Gaussian in dimension d have \
    integral gap at most δ on the quadratic cutoffs of all closed convex sets at a \
    fixed width ε > 0, their mass gap on every convex set is at most δ + 7 d^(1/4) ε. \
    A uniform bound on closed convex sets transfers to the cutoff integrals without \
    loss for any two finite measures on a real normed space with all open sets \
    measurable. This step alone gives no third-moment estimate for independent \
    sums in Theorem 5.38."
