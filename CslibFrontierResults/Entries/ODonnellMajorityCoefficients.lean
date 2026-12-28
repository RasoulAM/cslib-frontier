/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.MajorityPeres

/-!
# Collected results: largest Fourier coefficients of majority
-/

register_result "odonnell-majority-singleton-asymptotic" where
  title := "Asymptotic size of the largest Fourier coefficient of majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 5.21 (asymptotic)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 136" }
  ]
  theorems := [Cslib.BitString.fourierCoeff_signVal_majority_singleton_isEquivalent]
  scope := "For n = 2m + 1 and any choice of a coordinate in each dimension, the singleton \
    coefficient of majority read as signs is asymptotic to √(2/π)/√n as m tends to infinity."
