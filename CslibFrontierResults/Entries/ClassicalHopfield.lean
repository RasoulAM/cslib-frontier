/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Hopfield.Classical.Dynamics

/-! # Classical Hopfield networks (Hopfield 1982; Goles–Fogelman–Pellegrin 1985) -/

register_result "classical-hopfield-async-convergence" where
  title := "Asynchronous convergence of classical binary Hopfield networks"
  topic := "statistical learning"
  sources := [
    { paper := Hopfield1982,
      theorem := "Energy monotonicity and convergence to stable states (Eq. (7))",
      locator := "PNAS 79(8), 2554–2558 (1982); exact equation numbers and PDF page/line locators \
        not verified" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Classical.energy_flip_sub,
    Cslib.MachineLearning.Hopfield.Classical.asyncOrbit_flips_lt,
    Cslib.MachineLearning.Hopfield.Classical.asyncOrbit_terminates,
    Cslib.MachineLearning.Hopfield.Classical.asyncOrbitKeepTie_terminates
  ]
  corollaries := [
    Cslib.MachineLearning.Hopfield.Classical.energy_asyncStep_lt_of_ne,
    Cslib.MachineLearning.Hopfield.Classical.energy_asyncStep_le,
    Cslib.MachineLearning.Hopfield.Classical.energy_asyncStepKeepTie_lt
  ]
  scope := "Formalized over any finite neuron index type ι, any symmetric coupling matrix \
    J : Matrix ι ι ℝ with nonnegative diagonal (0 ≤ J i i; generalizing Hopfield's zero-diagonal \
    T_{ii} = 0), and any threshold vector θ : ι → ℝ, with ±1 spins encoded via \
    Cslib.BitString.signVal. Proves both the 0 ↦ +1 tie-breaking rule (via lexicographic descent \
    on (energy, -countPos)) and the tie-keeping rule, with < 2 ^ |ι| flips and finite-time \
    convergence to a fixed point under any fair schedule. An inline witness shows 0 ≤ J i i is \
    necessary. Exact journal PDF page/line locators were not verified."


register_result "goles-fogelman-pellegrin-period-two" where
  title := "Synchronous Hopfield networks converge to fixed points or 2-cycles"
  topic := "statistical learning"
  sources := [
    { paper := Goles1985,
      theorem := "Theorem 1 (period ≤ 2 for symmetric threshold networks)",
      locator := "Discrete Applied Mathematics 12(3), 261–277 (1985); exact theorem numbers and \
        PDF page/line locators not verified" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Classical.syncStep_eventually_period_two
  ]
  scope := "Formalized over any finite neuron index type ι, any symmetric coupling matrix \
    J : Matrix ι ι ℝ (no diagonal sign restriction), and any threshold vector θ : ι → ℝ, with \
    0 ↦ +1 tie-breaking. Proves every synchronous orbit eventually satisfies σ^{t+2} = σ^t via \
    the bilinear Lyapunov function L(σ, τ) = -∑_i σ_i h_i(τ) + ∑_i θ_i (σ_i + τ_i) and \
    lexicographic tie-breaking. An inline witness (J = !![0, -1; -1, 0], θ = 0) shows period 2 is \
    sharp. Transient-length bounds for integer weights are not included. Exact journal PDF \
    page/line locators were not verified."
