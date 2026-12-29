/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.Gaussian.ConvexBoundary

/-!
# Collected results: Gaussian mass near convex boundaries
-/

register_result "gaussian-convex-boundary" where
  title := "A fourth-root dimension bound for Gaussian mass near a convex boundary"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" },
    { paper := Bentkus2004, theorem := "One-sided Gaussian strip estimates (background)",
      locator := "§1, (1.3)–(1.4), p. 401" },
    { paper := Raic2019, theorem := "Proposition 1.1 and Theorem 1.2 (background)",
      locator := "arXiv:1802.06475v4, §1, p. 3" }
  ]
  theorems := [
    Cslib.ForMathlib.ProbabilityTheory.measureReal_stdGaussian_cthickening_inter_compl_le
  ]
  scope := "For a convex set in a finite-dimensional real inner product space and \
    nonnegative r and t, standard Gaussian mass within distance r of the set and \
    distance t of its complement is at most 7 d^(1/4) (r + t). This direct \
    geometric estimate concerns only the Gaussian law. It does not establish the \
    third-moment comparison for sums of independent vectors in Theorem 5.38."
