/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.PTFNoiseSensitivity

/-!
# Collected results: derivative and converse bounds for PTF noise sensitivity
-/

register_result "odonnell-ltf-noise-sensitivity-deriv" where
  title := "Derivative bound on LTF noise sensitivity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.39",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.hasDerivAt_noiseSensitivity,
    Cslib.BitString.totalStableInfluence_le_of_sum_fourierCoeff_sq_ge_le,
    Cslib.BitString.IsPTF.sum_fourierCoeff_sq_ge_le,
    Cslib.BitString.IsPTF.deriv_noiseSensitivity_le
  ]
  scope := "Formalizes O'Donnell Exercise 5.39: proves d/dδ NS_δ[f] = I^{(1 - 2 δ)}[f], deduces \
    I^{(1 - 2 δ)}[f] ≤ (3 √2 / 2) C / √δ from a Fourier tail bound W^{≥k}[f] ≤ C / √k, derives \
    W^{≥k}[f] ≤ 3 √(3 / 2) / √k for every LTF from Peres's theorem and Proposition 3.3, and \
    concludes d/dδ NS_δ[f] ≤ 8 / √δ for every LTF and 0 < δ ≤ 1 / 2."

register_result "odonnell-ptf-noise-sensitivity-converse" where
  title := "Necessity of total influence bounds for PTF noise sensitivity"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.40",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.totalInfluence_le_mul_noiseSensitivity_inv,
    Cslib.BitString.totalInfluence_le_three_mul_card_mul_noiseSensitivity_inv,
    Cslib.BitString.isUniformlyNoiseStable_iff_exists_tendsto_totalInfluence_div,
    Cslib.BitString.isUniformlyNoiseStable_isPTF_iff,
    Cslib.BitString.exists_isPTF_noiseSensitivity_le_mul_sqrt_iff
  ]
  scope := "Formalizes O'Donnell Exercise 5.40: proves I[f] ≤ (2 / (1 - e⁻²)) n NS_{1 / n}[f] \
    ≤ 3 n NS_{1 / n}[f], deduces that any class closed under variable negation, identification, \
    and dummy variables (in particular degree-k PTFs) is uniformly noise-stable iff I[f] = o(n) \
    uniformly, and proves NS_δ[f] ≤ O(k √δ) across degree-k PTFs iff I[f] ≤ O(k √n)."
