/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BerryEsseenDeletion

/-!
# Collected results: Gaussian comparison after deleting a summand
-/

register_result "berry-esseen-deletion" where
  title := "Whitening and Gaussian comparison after deleting one summand"
  topic := "analysis of Boolean functions"
  original := true
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.33, Theorem 5.38 (background)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 138" }
  ]
  theorems := [
    Cslib.ForMathlib.Probability.posDef_and_sum_integral_inv_sqrt_cube_le_erase,
    Cslib.ForMathlib.Probability.berryEsseen_sum_erase_mem_slab,
    Cslib.ForMathlib.Probability.berryEsseen_sum_erase_of_isotropic_halfspaces
  ]
  scope := "For independent centered vectors whose sum has identity covariance, let γ be \
    the finite sum of third absolute moments. If the deleted vector has third absolute \
    moment at most 1/6, the remaining covariance is positive definite and whitening at \
    most doubles the remaining third-moment sum. For any deletion the probability gap \
    against the Gaussian with the remaining covariance is at most 120γ on all slabs. \
    On measurable convex sets the bound is 2 max(3,C) γ assuming the isotropic bound \
    with coefficient C for finite systems of weak linear inequalities on one fewer \
    summand. This last step is conditional. The general estimate remains unformalized here."
