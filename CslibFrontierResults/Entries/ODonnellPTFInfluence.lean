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
# Collected results: elementary total-influence bound for polynomial threshold functions
-/

register_result "odonnell-ptf-total-influence-elementary" where
  title := "Elementary inductive total-influence bound for degree-k PTFs"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.45(a)–(e)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 139" }
  ]
  theorems := [
    Cslib.BitString.expect_signVal_mul_chi_mul_signRound_derivative,
    Cslib.BitString.totalInfluence_le_expect_abs_sum_chi_mul_signRound_derivative,
    Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_offDiag,
    Cslib.BitString.totalInfluence_le_sqrt_card_add_sum_totalInfluence_derivative,
    Cslib.BitString.IsPTF.totalInfluence_le_two_mul_rpow
  ]
  scope := "Formalizes parts (a)–(e) of O'Donnell Exercise 5.45 (DHK+10; part (f) on p. 140 \
    remains unformalized): for any real polynomial p with f = sgn(p), proves \
    E[f(x) x_i sgn(D_i p(x))] = Inf_i[f], I[f] ≤ E[|∑_i x_i sgn(D_i p(x))|], the Cauchy–Schwarz \
    off-diagonal bound, I[f] ≤ √(n + ∑_i I[sgn(D_i p)]) via Exercise 2.19 and AM–GM, and by \
    induction on k that every degree-k PTF on any finite cube satisfies \
    I[f] ≤ 2 * n ^ (1 - 1 / 2 ^ k)."
