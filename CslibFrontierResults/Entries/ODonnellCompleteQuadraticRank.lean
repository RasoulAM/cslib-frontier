/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.CompleteQuadraticDecomposition

/-!
# Collected results: elementary Dickson decomposition of the complete quadratic function
-/

register_result "odonnell-complete-quadratic-rank" where
  title := "Elementary rank-floor(n/2) Dickson decomposition of the complete quadratic function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.20",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.exists_linearIndependent_dickson_sum_lt_mul
  ]
  scope := "Formalizes O'Donnell Exercise 6.20: by elementary two-step induction on n without \
    appealing to Dickson's Theorem, the complete quadratic x ↦ ∑_{i < j} x_i x_j on Fin n → ZMod 2 \
    equals ℓ₀(x) + ∑_{r < ⌊n/2⌋} ℓ_r(x) ℓ'_r(x) for a linear (hence affine) form ℓ₀ and \
    2 ⌊n/2⌋ linearly independent linear forms ℓ_r, ℓ'_r over 𝔽₂."
