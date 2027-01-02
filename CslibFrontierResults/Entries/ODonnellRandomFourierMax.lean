/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.RandomFourierMax

/-!
# Collected results: maximum Fourier coefficient of a random Boolean function
-/

register_result "odonnell-random-fourier-max" where
  title := "High-probability bound on maximum Fourier coefficient of a random Boolean function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.8",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 135" }
  ]
  theorems := [
    Cslib.BitString.dens_exists_abs_fourierCoeff_signVal_ge_le
  ]
  scope := "Formalizes O'Donnell Exercise 5.8: for any finite cube of dimension n = |ι| \
    (including all n ≥ 2 as stated in the exercise), a uniformly random Boolean function \
    f : (ι → Bool) → Bool satisfies |f̂(S)| < 2 √n 2^(-n/2) for all S \
    (hence ‖f̂‖_∞ ≤ 2 √n 2^(-n/2)) except with probability at most 2^(-n)."
