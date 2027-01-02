/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.PTFInfluence

/-!
# Collected results: elementary total-influence and noise-sensitivity bounds for PTFs
-/

register_result "odonnell-ptf-total-influence-elementary" where
  title := "Elementary total-influence and noise-sensitivity bounds for degree-k PTFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.45",
      locator := "arXiv:2105.10386v1, §5.6, printed pp. 139–140" }
  ]
  theorems := [
    Cslib.BitString.expect_signVal_mul_chi_mul_signRound_derivative,
    Cslib.BitString.totalInfluence_le_expect_abs_sum_chi_mul_signRound_derivative,
    Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_offDiag,
    Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_totalInfluence_derivative,
    Cslib.BitString.IsPTF.totalInfluence_le_two_mul_rpow,
    Cslib.BitString.IsPTF.noiseSensitivity_le_three_mul_rpow,
    Cslib.BitString.isUniformlyNoiseStable_isPTF
  ]
  scope := "Formalizes all six parts (a)–(f) of O'Donnell Exercise 5.45 (DHK+10): for any real \
    polynomial p with f = sgn(p), proves E[f(x) x_i sgn(D_i p(x))] = Inf_i[f], \
    I[f] ≤ E[|∑_i x_i sgn(D_i p(x))|], the Cauchy–Schwarz off-diagonal bound, \
    I[f] ≤ √(n + ∑_i I[sgn(D_i p)]) via Exercise 2.19 and AM–GM, by induction on k that every \
    degree-k PTF on any finite cube satisfies I[f] ≤ 2 * n ^ (1 - 1 / 2 ^ k), and via Theorem 5.35 \
    that NS_δ[f] ≤ 3 * δ ^ (1 / 2 ^ k) for all 0 ≤ δ ≤ 1 / 2, hence the class of degree-k PTFs is \
    uniformly noise-stable (IsUniformlyNoiseStable)."
