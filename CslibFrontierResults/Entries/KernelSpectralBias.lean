/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Kernel.Scaling.ErrorAndBias

/-!
# Collected results: KRR predicted risk identities, spectral bias, and task-model alignment
-/

register_result "kernel-spectral-bias-alignment" where
  title := "Finite-mode KRR predicted risk identities, spectral bias ordering, and task-model \
    alignment"
  topic := "statistical learning"
  sources := [
    { paper := CanatarBordelonPehlevan2021, theorem := "Eqs. (4)–(6)",
      locator := "Eqs. (4)–(6) and Methods (predicted excess error E_g, mode errors E_ρ, \
        spectral bias, and task-model alignment via cumulative power C(ρ))" },
    { paper := SimonDickensKarkadaDeWeese2023, theorem := "Eqs. (9)–(12)",
      locator := "§4.1 Eqs. (9)–(12) (predicted test bias, variance, test MSE, and training MSE \
        identities)" }
  ]
  theorems := [
    Cslib.MachineLearning.Kernel.Scaling.eigenlearning_identities,
    Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_eq_eigenTestMSE_sub_sq,
    Cslib.MachineLearning.Kernel.Scaling.cbpModeErr_lt_of_eig_gt,
    Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_norm_le_of_cumPower_ge
  ]
  corollaries := [
    Cslib.MachineLearning.Kernel.Scaling.eigenTrainMSE_bounds,
    Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_noiseless_eq_sum_modeErr,
    Cslib.MachineLearning.Kernel.Scaling.cbpModeErr_le_of_eig_ge,
    Cslib.MachineLearning.Kernel.Scaling.eigenModeLrn_mono_n,
    Cslib.MachineLearning.Kernel.Scaling.cbpBias_anti_P,
    Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_norm_sub_eq,
    Cslib.MachineLearning.Kernel.Scaling.cbpGenErr_norm_lt_of_cumPower_gt
  ]
  review := .recorded
  scope := "Finite-mode analytical error formulas built on `Scaling.Basic` for a nonnegative \
    spectrum `η : Fin M → ℝ`, ridge `reg ≥ 0`, and positive sample-size parameter `P > 0` under \
    `EigenValid η reg P`. Proves the Simon et al. §4.1 Eqs. (9)–(12) risk identities \
    (`eigenlearning_identities`), training MSE bounds `0 ≤ e_tr ≤ e` and ridgeless interpolation \
    (`eigenTrainMSE_bounds`), the exact Simon ↔ Canatar–Bordelon–Pehlevan dictionary \
    (`cbpGenErr_eq_eigenTestMSE_sub_sq` with `b_ρ = √(η_ρ) w̄_ρ`), modewise spectral bias \
    (`cbpModeErr_lt_of_eig_gt`), bias monotonicity in `P` (`cbpBias_anti_P`), and task-model \
    alignment via Abel summation by parts on cumulative power `cbpCumPower` \
    (`cbpGenErr_norm_le_of_cumPower_ge`, `cbpGenErr_norm_lt_of_cumPower_gt`). Distinct from \
    finite-sample or replica-method claims about the empirical or expected risk of a trained KRR \
    estimator: only the deterministic finite-mode fixed-point error formulas are formalized here."
