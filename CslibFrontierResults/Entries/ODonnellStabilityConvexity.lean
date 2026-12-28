/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.StabilityConvexity

/-!
# Derivatives, convexity, and Lipschitz bounds for noise operators and spectral functionals
-/

register_result "odonnell-laplacian-deriv-noise-op" where
  title := "The Laplacian is the derivative of T_ρ at ρ = 1 and minus the derivative of \
    T_{e^{−t}} at t = 0"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.18",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 62" }
  ]
  theorems := [
    Cslib.BitString.hasDerivAt_noiseOp_one,
    Cslib.BitString.hasDerivAt_noiseOp_exp_neg_zero
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, printed p. 62, Exercise 2.18): verified both \
    HasDerivAt identities linking noiseOp and laplacian."
  scope := "For every real function f on a finite cube and every point x, the two-sided \
    derivative of ρ ↦ T_ρ f(x) at ρ = 1 is L f(x), and the two-sided derivative of \
    t ↦ T_{e^{−t}} f(x) at t = 0 is −L f(x)."

register_result "odonnell-noise-stability-convex" where
  title := "Noise stability Stab_ρ[f] is a convex function of ρ on [0, ∞)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.41",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [Cslib.BitString.convexOn_noiseStability]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against O'Donnell \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, printed p. 64, Exercise 2.41): \
    convexOn_noiseStability proves convexity of rho |-> Stab_rho[f] on [0, infty) for every real \
    function on a finite cube, strictly implying Exercise 2.41 on [0, 1]."
  scope := "For every real function f on a finite cube, ρ ↦ Stab_ρ[f] is convex on [0, ∞) \
    (and hence on [0, 1] by restriction), proved as a nonnegative sum of convex monomials ρ^|S|."

register_result "odonnell-noise-stability-lipschitz" where
  title := "Lipschitz bound |Stab_ρ[f] − Stab_{ρ−ε}[f]| ≤ (ε / (1 − ρ)) Var[f]"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.46",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [Cslib.BitString.abs_noiseStability_sub_le]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, Exercise 2.46, printed p. 64): faithful. \
    abs_noiseStability_sub_le matches the Lipschitz bound |Stab_ρ[f] - Stab_{ρ-ε}[f]| <= (ε/(1-ρ)) \
    Var[f] for 0 <= ρ - ε <= ρ < 1 on any finite cube."
  scope := "For every real function f on a finite cube and 0 ≤ ρ − ε ≤ ρ < 1, \
    |Stab_ρ[f] − Stab_{ρ − ε}[f]| ≤ (ε / (1 − ρ)) Var[f], proved via the Mean Value Theorem \
    from d/dρ Stab_ρ[f] = I^{(ρ)}[f] and (1 − ρ) I^{(ρ)}[f] ≤ Var[f]."

register_result "odonnell-quadratic-spectral-convex" where
  title := "Every nonnegative quadratic spectral functional ∑ c_S f̂(S)² is convex"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.48",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 65" }
  ]
  theorems := [Cslib.BitString.convexOn_sum_mul_fourierCoeff_sq]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against ODonnell2014 \
    (arXiv:2105.10386v1, SHA-256 624b3357, §2.6, Exercise 2.48, printed p. 65): faithful. \
    convexOn_sum_mul_fourierCoeff_sq matches the convexity of ∑_S c_S f̂(S)^2 for nonnegative c_S."
  scope := "For every weight function c : Finset ι → ℝ with c S ≥ 0 for all S, the functional \
    f ↦ ∑_S c S · f̂(S)² is convex on (ι → Bool) → ℝ, covering Var, W^k, Inf_i, I, Inf_i^{(1−δ)}, \
    and Stab_ρ (for ρ ≥ 0) via their Fourier sum representations."
