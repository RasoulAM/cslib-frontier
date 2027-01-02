/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Kernel.Scaling.Basic

/-!
# Collected results: eigenlearning fixed-point equation and spectral bounds
-/

register_result "eigenlearning-kappa-bounds" where
  title := "Eigenlearning effective regularization κ: existence, uniqueness, monotonicity, and \
    spectral tail/mode bounds"
  topic := "statistical learning"
  sources := [
    { paper := SimonDickensKarkadaDeWeese2023, theorem := "Lemma I.1",
      locator := "§4.1 Eqs. (6)–(7), rational expression in Eq. (8), and Appendix I, \
        Lemma I.1(b)–(d)" },
    { paper := CanatarBordelonPehlevan2021, theorem := "Eq. (4)",
      locator := "Eq. (4) (self-consistent κ_CBP = P * κ and γ = P⁻¹ ∑_ρ L_ρ²)" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_existsUnique,
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_lt_of_n_gt,
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_le_tail,
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_ge_mode
  ]
  corollaries := [
    Cslib.MachineLearning.Kernel.Scaling.cbpKappa_eq,
    Cslib.MachineLearning.Kernel.Scaling.cbpKappa_unique,
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_lt_of_ridge_lt,
    Cslib.MachineLearning.Kernel.Scaling.eigenKappa_ge_ridge_div,
    Cslib.MachineLearning.Kernel.Scaling.cbpGamma_bounds,
    Cslib.MachineLearning.Kernel.Scaling.cbpGamma_eq_cbp_form,
    Cslib.MachineLearning.Kernel.Scaling.eigenOverfit_eq_and_bounds
  ]
  review := .recorded
  scope := "Finite-mode analytical fixed-point system for a nonnegative spectrum \
    `lam : Fin M → ℝ`, ridge `δ ≥ 0`, and positive sample-size parameter `n > 0` under \
    `EigenValid lam δ n` (`δ > 0`, or `δ = 0` and `n < #{i | λ_i > 0}`). Proves unconditional \
    existence and uniqueness of `κ > 0` solving `∑_i λ_i / (λ_i + κ) + δ / κ = n`, exact \
    equivalence with the Canatar–Bordelon–Pehlevan rescaled variable `κ_CBP = P * κ` and \
    `γ ∈ [0, 1)` (`cbpGamma_bounds`, with the explicit CBP `γ` formula in \
    `cbpGamma_eq_cbp_form`), the rational overfitting expression \
    `e_0 = n / (n - ∑_i L_i²) = 1 / (1 - γ)` in Eq. (8) (excluding Eq. (8)'s derivative equality \
    `n * ∂κ/∂δ`), strict monotonicity in `n` and `δ`, the ridge lower bound `δ / n ≤ κ`, the \
    spectral tail upper bound `κ ≤ (δ + ∑_{i ≥ ℓ} λ_i) / (n - ℓ)` for `ℓ < n`, and the mode \
    lower bound `λ_ℓ * ((ℓ + 1) / n - 1) ≤ κ` for antitone `lam`. Distinct from finite-sample \
    or replica-method claims about the empirical or expected risk of a trained KRR estimator: \
    only the deterministic finite-mode fixed-point equations are formalized here."
