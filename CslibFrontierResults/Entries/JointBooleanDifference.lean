/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Derivative

/-! # A joint Boolean difference bound for circuits with sharing -/

register_result "boolean-joint-difference-multiplicative-complexity" where
  title := "At most 2^k joint output differences from k nonaffine gates"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.Zhegalkin.card_image_add_le_two_pow_multiplicativeComplexity,
    Cslib.Circuits.Circuit.card_image_add_le_of_fixed_gate_differences,
    Cslib.Circuits.Circuit.card_image_add_le_two_pow_nonlinearCost
  ]
  review := .recorded
  reviewNote := "Independent deduction from a shared affine representation and wire induction. \
    No claim of historical novelty."
  scope := "For any fixed input direction, all output changes together take at most 2^k \
    values, where k is the minimum AND count over XOR, AND and one, or the nonaffine \
    gate count in a circuit with arbitrary arities and fanout. On a restricted input set, \
    nonaffine gates whose differences are fixed may be omitted from the count."
