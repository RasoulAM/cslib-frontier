/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.MajorityRates
import CslibFrontier.Foundations.BooleanAnalysis.TribesPowTwo

/-!
# Quantitative majority rates, Proposition 2.58 O(1/n) rate, and Tribes_{w, 2^w} asymptotics
-/

register_result "odonnell-majority-quantitative-rates" where
  title := "Exact and quantitative asymptotic rates for Majority influences and degree-1 weight"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 2.33 (O(n^{-1/2}) asymptotic error rate) and Exercise 2.22(b)–(f)",
      locator := "arXiv:2105.10386v1, §2.3 p. 51 and §2.6 pp. 62–63" }
  ]
  theorems := [
    Cslib.BitString.influence_signVal_majority_succ_lt,
    Cslib.BitString.influence_signVal_majority_mem_Icc,
    Cslib.BitString.levelWeight_one_signVal_majority_mem_Icc,
    Cslib.BitString.totalInfluence_signVal_majority_odd_mem_Icc,
    Cslib.BitString.totalInfluence_eq_majority_of_even_majority,
    Cslib.BitString.abs_totalInfluence_sub_sqrt_le_of_even_majority,
    Cslib.BitString.abs_totalInfluence_majority_sub_sqrt_le,
    Cslib.BitString.totalInfluence_majority_sub_isBigO
  ]
  scope := "Using Wallis central-binomial bounds (ArcsinSeries.lean), proves Exercise 2.22(b)–(f) \
    and the O(n^(-1/2)) error term of Theorem 2.33: strict decrease of Inf_i[Maj_{2m+1}], \
    explicit nonnegative O(n^(-3/2)) bounds √(2/(πn)) ≤ Inf_i[Maj_n] ≤ √(2/(πn))(1 + 1/n), \
    2/π ≤ W^1[Maj_n] ≤ (2/π)(1 + 2/n), √(2/π)√n ≤ I[Maj_n] ≤ √(2/π)√n + √(2/π)/√n for odd n, \
    exact equality I[f] = I[Maj_{n-1}] and |I[f] - √(2/π)√n| ≤ 2√(2/π)/√n for every even-n \
    majority function f with arbitrary tie-breaking on balanced inputs, and the unified \
    |I[Maj_n] - √(2/π)√n| ≤ 2√(2/π)/√n (IsBigO of 1/√n) for all n ≥ 1. Part (a)'s exact formula \
    follows from MajorityFourier.fourierCoeff_signVal_majority_singleton and monotonicity."

register_result "odonnell-equal-coefficients-degree-one-weight-rate" where
  title := "O(1/n) quantitative Proposition 2.58 for equal degree-1 Fourier coefficients"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.24",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 63" }
  ]
  theorems := [
    Cslib.BitString.abs_fourierCoeff_singleton_le_of_fourierCoeff_singleton_eq,
    Cslib.BitString.levelWeight_one_le_two_div_pi_add_of_fourierCoeff_singleton_eq
  ]
  scope := "Sharpens Proposition 2.58 from o_n(1) to an explicit O(1/n) bound valid for every \
    n ≥ 1: for any Boolean function f : BooleanFunction n with all degree-1 Fourier coefficients \
    equal, |f̂({i})| ≤ √(2/(πn))(1 + 1/n) for each i : Fin n and W^1[f] ≤ 2/π + 6/(πn)."

register_result "odonnell-tribes-pow-two-asymptotics" where
  title := "Exact formulas, discrete derivative, and asymptotics for Tribes_{w, 2^w}"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.13",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.expect_signVal_tribes,
    Cslib.BitString.variance_signVal_tribes,
    Cslib.BitString.tendsto_expect_signVal_tribes_two_pow,
    Cslib.BitString.tendsto_variance_signVal_tribes_two_pow,
    Cslib.BitString.abs_expect_signVal_tribes_two_pow_sub_le,
    Cslib.BitString.abs_variance_signVal_tribes_two_pow_sub_le,
    Cslib.BitString.derivative_finProdFinEquiv_tribes,
    Cslib.BitString.tendsto_totalInfluence_tribes_two_pow_div_logb,
    Cslib.BitString.tendsto_totalInfluence_tribes_two_pow_div_log,
    Cslib.BitString.eventually_influence_tribes_two_pow_div_logb
  ]
  scope := "Covers all three parts of Exercise 2.13 for Tribes_{w, 2^w} on n = w 2^w bits (under \
    signVal: false ↦ +1, true ↦ -1): exact expectation 2(1 - 2^(-w))^s - 1 and variance \
    4(1 - 2^(-w))^s(1 - (1 - 2^(-w))^s) with limits 2e^(-1) - 1 and 4e^(-1)(1 - e^(-1)) and \
    explicit O((log₂ n)/n) error bounds (part (a)); exact {0, 1}-indicator formula for the \
    discrete derivative D_{(j₀, i₀)} Tribes_{w, s} (part (b)); and asymptotic influences \
    I[Tribes_{w, 2^w}] / log₂ n → 2e^(-1) (equivalently / ln n → 2e^(-1)/ln 2) and \
    Inf_i[Tribes_{w, 2^w}] = (2e^(-1) ± o(1))(log₂ n)/n uniformly in i (part (c)), building on \
    TribesInfluence.lean's exact formulas."
