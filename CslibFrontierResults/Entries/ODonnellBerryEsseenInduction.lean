/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BerryEsseenInduction

/-!
# Collected results: a conditional induction for multivariate Gaussian comparison
-/

register_result "berry-esseen-cutoff-induction" where
  title := "Reduction of multivariate Gaussian comparison to a cutoff estimate after deletion"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.convexCutoffStep_of_iIndepFun,
    Cslib.ForMathlib.Probability.berryEsseen_sum_of_convexCutoffStep
  ]
  scope := "Conditional induction for independent centered vectors with finite third \
    moments and invertible total covariance. For every isotropic family of at most the \
    original size on the same space with third-moment sum γ in (0,1/6), assume that \
    comparison error δ for every deletion implies cutoff integral error at most \
    A γ + δ/4 at width L γ, with L > 0. Then the measurable convex-set comparison \
    costs at most max(6, 2 A + 14 L d^(1/4)) times the whitened third-moment sum. \
    The cutoff step holds with A = 60 when the sum has independent coordinates in \
    some orthonormal basis. It remains open in general, as does Theorem 5.38 here."
