/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.RegularityExamples
import CslibFrontier.Probability.SmallBias.Regularity

/-!
# Collected results: Fourier regularity and small-bias examples
-/

register_result "odonnell-regularity-examples" where
  title := "Fourier regularity of affine subspaces, inner product, complete quadratic, and majority"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Example 6.4 (affine subspace, IP_n, CQ_n, and Maj_n cases)",
      locator := "arXiv:2105.10386v1, §6.1, printed p. 144" }
  ]
  theorems := [
    Cslib.BitString.isFourierRegular_ite_add_mem,
    Cslib.BitString.isFourierRegular_bitVal_dotProduct_fstBits_sndBits,
    Cslib.BitString.isFourierRegular_bitVal_completeQuadratic,
    Cslib.BitString.isFourierRegular_signVal_majority
  ]
  scope := "Concrete ε-regular function families from Example 6.4 complementing the constant and \
    parity cases in odonnell-regularity-fourth-moment: the indicator 1_{H + a} of any affine \
    subspace of codimension k = finrank Bool (orthogonal H) is 2^(-k)-regular; for even arity 2m, \
    the {0, 1}-valued functions IP_{2m} and CQ_{2m} are 2^(-m - 1)-regular; and for odd arity \
    n = 2m + 1, Maj_n is (1 / √n)-regular via Nat.centralBinom_sq_mul_le. The random-function \
    case (Proposition 6.1) is registered separately in odonnell-random-function-regularity."

register_result "odonnell-small-bias-subspace-examples" where
  title := "Maximal bias of proper affine subspaces and exact bias of {0, 1^n}"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014,
      theorem := "Example 6.6 (proper affine subspaces and E = {0, 1^n}, with source correction)",
      locator := "arXiv:2105.10386v1, §6.1, printed p. 144" }
  ]
  theorems := [
    Cslib.BitString.bias_uniformOfFinset_add_mem,
    Cslib.BitString.not_isSmallBias_uniformOfFinset_add_mem,
    Cslib.BitString.bias_uniformOfFinset_zero_constTrue,
    Cslib.BitString.isSmallBias_zero_uniformOfFinset_zero_constTrue,
    Cslib.BitString.not_isSmallBias_uniformOfFinset_zero_constTrue
  ]
  scope := "Completes Example 6.6 alongside isSmallBias_one, isSmallBias_uniformOfFintype, and \
    isSmallBias_zero_iff. For any subspace H ≤ (ι → Bool) and shift a, the uniform distribution on \
    the coset H + a has bias χ_S(a) on orthogonal H and 0 elsewhere, so whenever finrank Bool H < \
    |ι| it is not ε-biased for any ε < 1. For E = {0, (1, …, 1)}, the uniform distribution on E \
    has bias 1 on even-sized S and 0 on odd-sized S, so E is 0-biased for |ι| ≤ 1 and not \
    ε-biased for any ε < 1 when |ι| ≥ 2 — refuting the final sentence of Example 6.6, which \
    erroneously claims E is 1/2-biased."
