/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CorrelatedSignMoments
import CslibFrontier.Foundations.BooleanAnalysis.CorrelatedSignReduction

/-!
# Collected results: inverse covariance of correlated signs
-/

register_result "odonnell-correlated-sign-inverse" where
  title := "Inverse covariance factorization and quadratic form for correlated signs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33(a) and (b)",
      locator := "arXiv:2105.10386v1, §5.6, p. 138" }
  ]
  theorems := [Cslib.BitString.inv_signCorrelationMatrix,
    Cslib.BitString.dotProduct_inv_signCorrelationMatrix]
  scope := "For −1 < ρ < 1 the inverse of the 2 × 2 correlation matrix has the stated \
    triangular factorization. On (x, y) with equal absolute coordinates the quadratic \
    form is 2x²/(1 + ρ) for equal signs and 2x²/(1 − ρ) otherwise. The module also \
    bounds the weighted third moments for part (c). Theorem 5.38 remains open."

register_result "odonnell-bivariate-threshold-reduction" where
  title := "Conditional convex-set comparison step for homogeneous threshold stability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33(c), deduction step from Theorem 5.38",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138 and §5.2, pp. 120–121" }
  ]
  theorems := [
    Cslib.BitString.abs_noiseStability_signRound_sub_arcsin_le_of_finiteBivariateBerryEsseen
  ]
  scope := "Conditional step only. Assume the finite bivariate convex-set inequality with \
    constant C incorporating the dimensional factor. For |ρ| < 1 and homogeneous \
    sign thresholds of unit vectors with all coordinate magnitudes ≤ ε, the error from \
    (2/π) arcsin ρ is at most 16Cε/√(1−ρ²). The sign at zero is positive. This entry does \
    not establish Theorem 5.38. Theorem 5.17 has a separate unconditional proof."
