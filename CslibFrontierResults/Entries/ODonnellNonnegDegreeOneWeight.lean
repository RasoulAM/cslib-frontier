/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.NonnegDegreeOneWeight

/-!
# Degree-1 weight of nonnegative functions via positivity of `T_ρ`
-/

register_result "odonnell-nonneg-degree-one-weight" where
  title := "Positivity-based degree-1 weight bound for nonnegative and {0,1}-valued functions, \
    degree-2 weight bound, and I[f] >= 3 - o(1) / MaxInf[f] >= 3/n - o(1/n)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.57",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 67" }
  ]
  theorems := [
    Cslib.BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_sum,
    Cslib.BitString.abs_levelPart_le_sqrt_expect_mul_choose,
    Cslib.BitString.sup'_abs_levelPart_le_sqrt_expect_mul_choose,
    Cslib.BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_two_mul,
    Cslib.BitString.abs_fourierCoeff_le_expect,
    Cslib.BitString.sum_abs_fourierCoeff_singleton_le_of_zero_one,
    Cslib.BitString.levelWeight_one_le_of_zero_one,
    Cslib.BitString.levelWeight_two_signVal_le_of_monotone,
    Cslib.BitString.three_div_le_totalInfluence_of_expect_eq_zero,
    Cslib.BitString.eventually_three_sub_le_totalInfluence_of_expect_eq_zero,
    Cslib.BitString.exists_three_div_le_influence_of_expect_eq_zero,
    Cslib.BitString.eventually_exists_three_sub_div_le_influence_of_expect_eq_zero
  ]
  scope := "Covers all parts (a)-(e) of Exercise 2.57 over any finite coordinate type ι (parts \
    (a)-(d) and explicit finite bounds in (e)) and BooleanFunction n (asymptotic bounds in (e)): \
    (a) ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + ∑_{k=2}^{|ι|} ρ^k ‖g^{=k}‖_∞ for nonnegative g and ρ ∈ [0, 1]; \
    (b) ‖g^{=k}‖_∞ ≤ √(𝔼[g] · C(|ι|, k)) and ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + 2 ρ^2 √(𝔼[g]) |ι| for \
    {0, 1}-valued g, |ι| ≥ 1, and 0 ≤ ρ ≤ 1 / (2 √|ι|); (c) |ĝ(S)| ≤ 𝔼[g] for all S : Finset ι \
    (nonnegative g), ∑_j |ĝ(j)| ≤ 2 √2 · (𝔼[g])^{3/4} √|ι|, and W^1[g] ≤ 2 √2 · (𝔼[g])^{7/4} √|ι| \
    for all {0, 1}-valued g (strengthening the book's 𝔼[g] ≤ 1/4 condition unconditionally via \
    Cauchy-Schwarz and Parseval); (d) W^2[f] ≤ √2 · δ^{3/4} · I[f] · √|ι| for monotone Boolean f \
    with ∀ i, Inf_i[f] ≤ δ; (e) explicit finite lower bound 3 / (1 + 2 δ + √2 δ^{3/4} √|ι|) ≤ I[f] \
    for all unbiased Boolean f (proved for monotone f and lifted via Polarization.monotonizeBool, \
    Exercise 2.52), yielding both MaxInf[f] ≤ o(n^{-2/3}) → I[f] ≥ 3 - o(1) and \
    MaxInf[f] ≥ 3/n - o(1/n) without assuming monotonicity."
