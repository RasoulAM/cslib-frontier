/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.VectorValuedFourier

/-!
# Vector-valued Fourier analysis on the Boolean cube (O'Donnell Exercise 2.58)
-/

register_result "odonnell-vector-valued-fourier" where
  title := "Vector-valued Fourier analysis, L^p noise contraction, and inner-product spectral \
    identities"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.58",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 67" }
  ]
  theorems := [
    Cslib.BitString.sum_fourierCoeffV_smul_chi,
    Cslib.BitString.fourierCoeffV_sum_smul_chi,
    Cslib.BitString.fourierCoeffV_injective,
    Cslib.BitString.fourierCoeffV_derivativeV,
    Cslib.BitString.fourierCoeffV_coordExpectV,
    Cslib.BitString.fourierCoeffV_coordLaplacianV,
    Cslib.BitString.fourierCoeffV_laplacianV,
    Cslib.BitString.fourierCoeffV_noiseOpV,
    Cslib.BitString.noiseOpV_noiseOpV,
    Cslib.BitString.norm_fourierCoeffV_le_lpNorm_one,
    Cslib.BitString.norm_le_sum_norm_fourierCoeffV,
    Cslib.BitString.norm_noiseOpV_le,
    Cslib.BitString.lpNorm_noiseOpV_le,
    Cslib.BitString.exists_expect_norm_sq_ne_sum_norm_fourierCoeffV_sq,
    Cslib.BitString.expect_inner_eq_sum_inner_fourierCoeffV,
    Cslib.BitString.expect_norm_sq_eq_sum_norm_fourierCoeffV_sq,
    Cslib.BitString.expect_norm_sub_fourierCoeffV_empty_sq,
    Cslib.BitString.influenceV_eq_sum_norm_fourierCoeffV_sq,
    Cslib.BitString.totalInfluenceV_eq_sum_card_mul_norm_fourierCoeffV_sq,
    Cslib.BitString.expect_inner_laplacianV,
    Cslib.BitString.expect_norm_sub_fourierCoeffV_empty_sq_le_totalInfluenceV,
    Cslib.BitString.expect_inner_noiseOpV_comm,
    Cslib.BitString.noiseStabilityV_eq_sum
  ]
  scope := "Answers Exercise 2.58 over any finite coordinate type ι, separating three tiers: \
    (1) in any real vector space V, Fourier expansion/uniqueness, derivative, coordinate \
    expectation/Laplacian, total Laplacian, and noise operator T_ρ Fourier formulas and semigroup \
    extend verbatim (agreeing with scalar definitions at V = ℝ); (2) in any real seminormed \
    space V with ‖f‖_p = lpNorm p (fun x => ‖f x‖), ‖f̂(S)‖ ≤ ‖f‖_1, ‖f(x)‖ ≤ ∑ ‖f̂(S)‖, \
    ‖T_ρ f‖ ≤ T_ρ ‖f‖, L^p contraction of T_ρ (1 ≤ p, |ρ| ≤ 1), and the general influence \
    definitions influenceV/totalInfluenceV extend, while Parseval fails in general (witnessed on \
    ℓ^∞(ℝ²) by x ↦ (1, signVal (x 0))); (3) in any real inner-product space V, Plancherel, \
    Parseval, variance, spectral influence identities, Laplacian–influence, Poincaré inequality, \
    T_ρ self-adjointness, and noise stability extend verbatim."
