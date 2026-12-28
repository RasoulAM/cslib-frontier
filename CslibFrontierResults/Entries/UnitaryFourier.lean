/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Linear.Unitary

/-! # Ailon's unitary Fourier bound and the structure of tight circuits -/

register_result "ailon-normalized-fourier-two-level" where
  title := "Ailon's normalized Fourier lower bound for two-level unitaries"
  topic := "circuit complexity"
  sources := [
    { paper := Ailon2013, theorem := "Theorem 2.1",
      locator := "arXiv:1305.4745v1, §2, pp. 2–3 (statement p. 3)" }
  ]
  theorems := [Cslib.Circuits.Linear.TwoLevel.mul_logb_le_two_mul_length_dft]
  review := .agentReviewed
  reviewNote := "Independent Codex agent sourcereview, 2026-12-27, not human review. Checked \
    arXiv:1305.4745v1 §2, pp. 2–4 against TwoLevel, eval and the DFT statement. Identity rows \
    off the two ports force identity columns by unitarity. Zero-based indices, unordered ports \
    and matrix-product list order implement the same model; any primitive root is allowed."
  scope := "Every exact in-place realization of the normalized complex DFT, positive dimension n, \
    costs at least n log₂ n / 2 gates. Each gate acts on two distinct registers; no ancillas."

register_result "flat-unitary-tight-schedule" where
  title := "Flat unitary lower bound and perfect matching schedule at equality"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Linear.TwoLevel.mul_logb_le_two_mul_length,
    Cslib.Circuits.Linear.TwoLevel.exists_layers_of_eq
  ]
  review := .recorded
  reviewNote := "Independent formulation extending the matrix entropy argument of Ailon2013. \
    No claim of historical novelty or of source coverage for the equality case."
  scope := "For n = 2^d, a flat unitary circuit of exactly nd/2 two-level gates admits tags \
    0 through d - 1, each occurring once per wire in order. Sorting by tag preserves the \
    product. This does not require or assert a unique wiring pattern."
