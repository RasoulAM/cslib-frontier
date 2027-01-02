/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.BitString.RandomRegularity

/-!
# Collected results: Fourier concentration and regularity of random Boolean functions
-/

register_result "odonnell-random-function-regularity" where
  title := "Fourier variance and high-probability regularity of p-biased random Boolean functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Proposition 6.1 and Exercise 6.1",
      locator := "arXiv:2105.10386v1, §6.1, printed pp. 143–144 and §6.6, printed p. 163" }
  ]
  theorems := [
    Cslib.BitString.expect_bernoulliPMF_fourierCoeff_bitVal,
    Cslib.BitString.variance_bernoulliPMF_fourierCoeff_bitVal,
    Cslib.BitString.toOuterMeasure_bernoulliPMF_abs_fourierCoeff_bitVal_sub_ge_le,
    Cslib.BitString.toOuterMeasure_bernoulliPMF_not_fourierCoeff_bitVal_le,
    Cslib.BitString.toOuterMeasure_bernoulliPMF_not_regular_le_inv_two_pow,
    Cslib.BitString.exists_isFourierRegular_bitVal
  ]
  scope := "For a p-biased random {0, 1}-valued Boolean function modeled by bernoulliPMF p on \
    (ι → Bool) → Bool (0 ≤ p ≤ 1), computes the mean and exact variance p(1 - p) / 2^n of every \
    Fourier coefficient f̂(S), proves the per-character Hoeffding tail 2 exp(-2 ε² · 2^n) and \
    union bound, shows that |f̂(∅) - p| ≤ 2√n · 2^(-n/2) and (2√n · 2^(-n/2))-regularity hold \
    simultaneously except with probability at most 2^(-n) for every finite ι (covering n > 1 in \
    the source), and deduces existence of such a regular Boolean function on every \
    positive-dimensional cube (nonempty coordinate type ι)."
