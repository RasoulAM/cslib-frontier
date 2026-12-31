/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivity
import CslibFrontier.Foundations.BooleanAnalysis.TribesStability

/-!
# Tribes noise stability, average-influence bounds, and noise-sensitivity composition
-/

register_result "odonnell-tribes-noise-stability" where
  title := "Exact noise stability and noise sensitivity of Tribes_{w,s}"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.38",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [
    Cslib.BitString.noiseStability_signVal_tribes,
    Cslib.BitString.noiseSensitivity_tribes
  ]
  scope := "Proves Stab_ρ[Tribes_{w,s}] = 4 (1 − 2 · 2^(-w) + ((1 + ρ) / 4)^w)^s − \
    4 (1 − 2^(-w))^s + 1 and NS_δ[Tribes_{w,s}] = 2 (1 − 2^(-w))^s − \
    2 (1 − 2 · 2^(-w) + ((1 − δ) / 2)^w)^s for all w, s : ℕ and all real ρ, δ."

register_result "odonnell-average-influence-noise-sensitivity" where
  title := "Comparison of NS_{1/n}[f] with average influence and NS_{1/k}[f] with tail weights"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.43",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [
    Cslib.BitString.averageInfluence_signVal_eq_expect,
    Cslib.BitString.averageInfluence_signVal_eq_expect_prod,
    Cslib.BitString.avgTailWeight_eq_sum,
    Cslib.BitString.avgTailWeight_card,
    Cslib.BitString.mul_avgTailWeight_le_noiseSensitivity,
    Cslib.BitString.noiseSensitivity_le_avgTailWeight,
    Cslib.BitString.mul_averageInfluence_le_noiseSensitivity,
    Cslib.BitString.noiseSensitivity_le_averageInfluence
  ]
  scope := "Defines average influence E[f] = I[f] / |ι| and first-k tail-weight average \
    A_k[f] = (1 / k) ∑_{j=1}^k W^{≥j}[f], proves E[f] = Pr_{x,i}[f(x) ≠ f(x^{⊕i})], \
    (1 − e⁻²) / 2 · A_k[f] ≤ NS_{1/k}[f] ≤ A_k[f] for k ≥ 2 (upper bound for all k : ℕ), and \
    (1 − e⁻²) / 2 · E[f] ≤ NS_{1/n}[f] ≤ E[f] for every finite coordinate type (the probabilistic \
    readings apply for nonempty ι and k ≥ 1; the empty and k = 0 cases hold algebraically via \
    x / 0 = 0)."

register_result "odonnell-noise-sensitivity-composition" where
  title := "Subadditivity of noise sensitivity under composition"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.44",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [Cslib.BitString.noiseSensitivity_comp_le_sum]
  scope := "For 0 ≤ δ ≤ 1, any finite index type κ, outer Boolean function g : (κ → Bool) → Bool, \
    and inner functions f : κ → (ι → Bool) → Bool, NS_δ[g ∘ f] ≤ ∑_j NS_δ[f_j] (and hence \
    ≤ ∑_j ε_j whenever NS_δ[f_j] ≤ ε_j)."
