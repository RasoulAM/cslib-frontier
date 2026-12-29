/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.ModThree

/-!
# Collected results: `mod₃` Fourier regularity
-/

register_result "odonnell-mod3-fourier-regularity" where
  title := "Exact Fourier expansion and exponential regularity of mod_3"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 6.21",
      locator := "arXiv:2105.10386v1, §6.6, printed p. 166" }
  ]
  theorems := [
    Cslib.BitString.bitVal_mod3_eq_sum,
    Cslib.BitString.fourierCoeff_bitVal_mod3_empty,
    Cslib.BitString.fourierCoeff_bitVal_mod3_of_nonempty,
    Cslib.BitString.isFourierRegular_bitVal_mod3
  ]
  scope := "The Boolean function mod3 : (ι → Bool) → Bool over any finite coordinate type, \
    outputting true iff 3 divides the sum of the ±1 input signs. Proves the exact Fourier \
    expansion of bitVal ℝ ∘ mod3 via a primitive cube root of unity, computes its empty and \
    nonempty Fourier coefficients explicitly, and deduces (2/3) * (√3 / 2)^n-regularity."
