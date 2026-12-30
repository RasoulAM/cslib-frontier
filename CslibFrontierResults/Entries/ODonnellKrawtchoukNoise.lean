/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.KrawtchoukNoise
import CslibFrontier.Foundations.Data.Code.Krawtchouk

/-!
# Collected results: Kravchuk polynomials and the Boolean noise operator
-/

register_result "odonnell-kravchuk-polynomial-degree" where
  title := "Kravchuk character sum as a degree-j polynomial in Hamming weight"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.28(a)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 137" }
  ]
  theorems := [
    Cslib.Code.krawtchouk_eval_weight_eq_sum_powersetCard,
    Cslib.Code.natDegree_krawtchouk
  ]
  scope := "Formalizes O'Donnell Exercise 5.28(a): the level-j character sum ∑_{|S|=j} χ_S(x) \
    depends only on the Hamming weight weight x and equals the binary Krawtchouk polynomial \
    Cslib.Code.krawtchouk |ι| j evaluated at weight x, which has exact degree j."

register_result "odonnell-kravchuk-noise" where
  title := "Kravchuk character-sum noise-operator identity and generating function"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 5.28(b)-(d)",
      locator := "arXiv:2105.10386v1, §5.6, printed p. 137" }
  ]
  theorems := [
    Cslib.BitString.sum_sum_powersetCard_chi,
    Cslib.BitString.sum_sum_powersetCard_chi_mul_pow,
    Cslib.BitString.two_pow_mul_noiseOp_ite_zero,
    Cslib.BitString.coeff_one_sub_pow_mul_one_add_pow_eq_sum_powersetCard_chi
  ]
  scope := "Formalizes O'Donnell Exercise 5.28(b)-(d): (b) ∑_{j=0}^n 𝒦_j(x) = 2^n · 1_{0}(x); \
    (c) ∑_{j=0}^n 𝒦_j(x) ρ^j = 2^n · T_ρ(1_{0})(x) = (1 - ρ)^(weight x) (1 + ρ)^(|ι| - weight x) \
    for all ρ : ℝ (in particular ρ ∈ [-1, 1]); (d) the generating function coefficient identity \
    𝒦_j(x) = [ρ^j]((1 - ρ)^z (1 + ρ)^(n - z))."
