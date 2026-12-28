/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularStability

/-!
# Collected results: correlated sign sums on convex sets
-/

register_result "correlated-sign-convex-comparison" where
  title := "Gaussian comparison on convex sets for a linear form on correlated signs"
  topic := "analysis of Boolean functions"
  original := true
  sources := []
  theorems := [Cslib.BitString.abs_correlatedSignSum_sub_gaussian_le]
  scope := "For a unit vector with coordinates bounded in magnitude by ε, evaluate the \
    same linear form on two ρ-correlated sign strings, |ρ| < 1. On any measurable \
    convex subset of the plane, its joint probability differs from the matching \
    Gaussian probability by at most 488 ε / √(1 − ρ²). This independent estimate for \
    the inputs in [ODonnell2014], Exercise 5.33, uses one-dimensional comparisons. \
    It does not give the general third-moment bound of Theorem 5.38."
