/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.QuadraticBentEquiv

/-!
# Collected results: Dickson rank and equivalence of quadratic bent functions
-/

register_result "odonnell-quadratic-bent-equiv" where
  title := "Dickson rank decomposition and characterization of quadratic bent functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.19",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 165" }
  ]
  theorems := [
    Cslib.BooleanAnalysis.DicksonBent.two_mul_add_finrank_polarRadical_of_hasDicksonRank,
    Cslib.BooleanAnalysis.DicksonBent.existsUnique_hasDicksonRank,
    Cslib.BooleanAnalysis.DicksonBent.isBent_innerProdZMod2,
    Cslib.BooleanAnalysis.DicksonBent.quadratic_isBent_tfae
  ]
  scope := "Quadratic Boolean functions p : (Fin n → ZMod 2) → ZMod 2 (boolAlgDeg p ≤ 2) in the \
    zero-Real DicksonBent framework. Defines the Dickson rank-k decomposition HasDicksonRank p k \
    (eq. (6.8): affine part plus k products of 2k linearly independent linear functionals), proves \
    2k + finrank (polarRadical p hp) = n and existence/uniqueness of k \
    (existsUnique_hasDicksonRank), and proves for even n = 2m the three-way equivalence \
    quadratic_isBent_tfae between IsBent p, HasDicksonRank p m, and arising from innerProdZMod2 m \
    via an invertible linear transformation M ∈ GL_{2m}(𝔽₂), a linear phase γ, and a constant \
    shift c (Proposition 6.28)."
