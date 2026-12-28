/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.AntiConcentration.BallSincIntegral
import CslibFrontier.Probability.AntiConcentration.BallCubeSlicing

/-!
# Keith Ball's sharp L^p sinc integral and cube-slicing inequalities
-/

register_result "ball-sinc-integral" where
  title := "Keith Ball's sharp L^p sinc integral inequality"
  topic := "probability"
  sources := [
    { paper := Ball1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.AntiConcentration.BallSincIntegral.ball_sinc_integral_le
  ]
  corollaries := [
    Cslib.Probability.AntiConcentration.BallSincIntegral.integral_sinc_sq,
    Cslib.Probability.AntiConcentration.BallSincIntegral.integral_abs_sinc_mul_rpow_le
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source Ball1986 (Proc. Amer. Math. Soc. 97(3):465-473, 1986, DOI \
    10.1090/S0002-9939-1986-0840631-0) is gated by AMS HTTP 403 anti-bot protection and no \
    non-gated PDF mirror was retrieved. Internal Lean inspection of ball_sinc_integral_le and \
    corollaries found no defects. Not yet verified."
  scope := "For every real p ≥ 2, ball_sinc_integral_le proves \
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) with Mathlib's \
    Real.sinc t = Real.sin t / t (Real.sinc 0 = 1). Tightness at p = 2 is witnessed by the \
    Plancherel identity integral_sinc_sq ((1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1), \
    and integral_abs_sinc_mul_rpow_le gives the c ≠ 0 rescaling \
    ∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c|. Exact lemma and page \
    numbers in Ball1986 (Proc. Amer. Math. Soc. 97(3):465–473, \
    DOI 10.1090/S0002-9939-1986-0840631-0) are marked unverified pending direct inspection of \
    the journal PDF."

register_result "ball-cube-slicing" where
  title := "Keith Ball's cube-slicing bounded-density and slab anti-concentration inequality"
  topic := "probability"
  sources := [
    { paper := Ball1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Probability.AntiConcentration.BallCubeSlicing.ball_density_le,
    Cslib.Probability.AntiConcentration.BallCubeSlicing.ball_cube_slicing_le
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): blocked because the \
    sole cited primary source Ball1986 (Proc. Amer. Math. Soc. 97(3):465-473, 1986, DOI \
    10.1090/S0002-9939-1986-0840631-0) is gated by AMS HTTP 403 anti-bot protection and no \
    non-gated PDF mirror was retrieved. Internal Lean inspection of ball_density_le and \
    ball_cube_slicing_le found no defects. Not yet verified."
  scope := "For any n : ℕ, weights a : Fin n → ℝ with σ = Real.sqrt (∑ i, a i ^ 2) > 0, and \
    independent uniformHalf coordinates (Lebesgue measure restricted to [-1/2, 1/2], giving the \
    unit cube [-1/2, 1/2]^n), ball_density_le proves that for every c ≤ d the probability that \
    ∑ i, a i * u i ∈ Set.Icc c d is at most (Real.sqrt 2 / σ) * (d - c), and \
    ball_cube_slicing_le specializes this to symmetric slabs |∑ i, a i * u i - θ| ≤ Δ (0 ≤ Δ) \
    with bound 2 * Real.sqrt 2 * Δ / σ. For unit normal a / σ, the √2 / σ bounded density is \
    the integrated form of Ball's sharp √2 upper bound on the (n - 1)-dimensional volume of \
    every hyperplane section of [-1/2, 1/2]^n; characterization of equality cases (central \
    sections normal to (±1/√2, ±1/√2, 0, …, 0)) is not formalized. Exact theorem and page \
    numbers in Ball1986 (Proc. Amer. Math. Soc. 97(3):465–473, \
    DOI 10.1090/S0002-9939-1986-0840631-0) are marked unverified pending direct inspection of \
    the journal PDF."
