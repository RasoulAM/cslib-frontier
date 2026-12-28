/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.Concentration

/-!
# Sharp spectral concentration from noise sensitivity
-/

register_result "odonnell-noise-concentration" where
  title := "Sharp low-degree concentration from noise sensitivity and stability"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Proposition 3.3 and Exercises 3.2–3.3",
      locator := "arXiv:2105.10386v1, §3.1, printed p. 70 and §3.6, printed p. 86" }
  ]
  theorems := [
    Cslib.BitString.sum_fourierCoeff_sq_le_mul_noiseSensitivity,
    Cslib.BitString.sum_fourierCoeff_sq_le_three_mul_noiseSensitivity,
    Cslib.BitString.le_of_sum_fourierCoeff_sq_le_mul_noiseSensitivity,
    Cslib.BitString.sum_fourierCoeff_sq_le_sub_noiseStability_div
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §3.1, printed p. 70, Proposition 3.3; Def 3.1 p. 69; \
    §3.6, printed p. 86, Exercises 3.2-3.3): all four theorems in Concentration.lean match \
    Proposition 3.3, optimality of 2/(1 - e^(-2)) (Exercise 3.2), and the real-valued \
    generalization at c = 1, t = floor(1/delta) (Exercise 3.3)."
  scope := "For Boolean functions on finite cubes and 0 < δ ≤ 1/2, the Fourier weight above \
    degree t with δ(t+1) ≥ 1 is at most 2 NS_δ[f]/(1−exp(−2)) ≤ 3 NS_δ[f]. Even for δ = 1/n \
    on n+1 bits and t = n, no smaller universal constant works. For real functions, 0 < δ ≤ 1 \
    and 0 < c ≤ δ(t+1), the bound is (E[f²]−Stab_{1−δ}[f])/(1−exp(−c)). Taking c = 1 and \
    t = floor(1/δ) gives Exercise 3.3."
