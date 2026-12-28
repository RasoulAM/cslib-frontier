/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.SparseApproximation

/-!
# Collected results: sparse Fourier approximation and majority of parities
-/

register_result "odonnell-sparse-uniform-approximation" where
  title := "Sparse uniform approximation from the Fourier one-norm"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Theorem 5.12",
      locator := "arXiv:2105.10386v1, §5.1, printed p. 117" }
  ]
  theorems := [Cslib.BitString.exists_sparse_approx_of_sum_abs_fourierCoeff]
  scope := "For positive n, any real function on the n-cube with Fourier one-norm A, \
    any positive δ and any integer s ≥ 4nA²/δ², a real multilinear polynomial with at most \
    s nonzero Fourier coefficients achieves error strictly below δ on every input. \
    This includes the zero function, which the book excludes."

register_result "odonnell-majority-of-signed-parities" where
  title := "Boolean functions as majorities of signed parities"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Corollary 5.13",
      locator := "arXiv:2105.10386v1, §5.1, printed p. 117" }
  ]
  theorems := [Cslib.BitString.exists_majority_parityOn]
  scope := "For positive n, every Boolean function with Fourier one-norm A in sign encoding \
    is a majority of exactly ⌈4nA²⌉ possibly repeated parities or negated parities. It has \
    a strict PTF supported on the same family of at most ⌈4nA²⌉ distinct characters."
