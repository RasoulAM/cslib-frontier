/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.MajoritySpectralNorm

/-!
# Collected results: spectral 1-norm of majority
-/

register_result "odonnell-majority-spectral-one-norm" where
  title := "Exact spectral 1-norm of majority and asymptotics"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.26",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 137" }
  ]
  theorems := [
    Cslib.BitString.sum_abs_fourierCoeff_signVal_majority_of_card_eq,
    Cslib.BitString.sum_abs_fourierCoeff_signVal_majority,
    Cslib.BitString.sum_abs_fourierCoeff_signVal_majority_isEquivalent
  ]
  scope := "Formalizes all three parts (a)–(c) of O'Donnell Exercise 5.26: the exact odd-level \
    Fourier ℓ₁ norm of Maj_{2m+1}, the total spectral 1-norm expressed via E[1/(2X+1)] for \
    X ~ Binomial(m, 1/2), and the asymptotic ‖Maĵ_n‖₁ ~ (2/√π)(1/√n) 2^{n/2} along odd n = 2m+1."
