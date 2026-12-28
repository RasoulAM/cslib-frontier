/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Linear.Morgenstern

/-! # Morgenstern's `Ω(N log N)` linear-circuit determinant bound and FWHT synthesis -/

register_result "morgenstern-linear-circuit-determinant-bound" where
  title := "Morgenstern's bounded-coefficient determinant bound, Ω(N log N) Hadamard/DFT \
    lower bounds, and matching radix-2 FWHT synthesis"
  topic := "algebraic complexity"
  sources := [
    { paper := Morgenstern1973,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Circuit.Computes.norm_det_le_prod_max_one_sum_norm,
    Cslib.Circuits.Circuit.Computes.norm_det_le_pow_innerSize_of_norm_le,
    Cslib.Circuits.Circuit.Computes.norm_det_le_two_pow_multiarySize_of_norm_le_one,
    Matrix.IsHadamard.norm_det_sq,
    Matrix.isHadamard_vandermonde_of_isPrimitiveRoot,
    Cslib.Circuits.Circuit.Computes.mul_logb_le_innerSize_of_isHadamard_of_norm_le,
    Cslib.Circuits.Circuit.Computes.mul_logb_le_multiarySize_of_isHadamard_of_norm_le_one,
    Cslib.Circuits.Circuit.Computes.mul_two_pow_le_multiarySize_sylvesterHadamard_of_norm_le_one,
    Cslib.Circuits.Circuit.Computes.mul_logb_le_innerSize_dft_of_norm_le,
    Cslib.Circuits.Circuit.Computes.mul_logb_le_multiarySize_dft_of_norm_le_one,
    Cslib.Circuits.Linear.computes_sylvesterHadamardCircuit,
    Cslib.Circuits.Linear.size_sylvesterHadamardCircuit,
    Cslib.Circuits.Linear.depth_sylvesterHadamardCircuit_le,
    Cslib.Circuits.Linear.sylvesterHadamard_morgenstern_vs_valiant_rigidity
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    Morgenstern1973 (JACM 20(2):305-306, DOI 10.1145/321752.321761) is paywalled and unavailable \
    for direct verification. All 14 Lean theorem statements and definitions in Morgenstern.lean \
    were inspected and show no internal Lean defects."
  scope := "Proves Morgenstern's arbitrary-depth determinant/minor upper bound for linear \
    circuits over any [NormedCommRing K] [NormOneClass K] (general product form, bounded-weight \
    fan-in-2 innerSize form for 1 / 2 ≤ M, and unit-modulus multiarySize form for ‖a_i‖ ≤ 1), \
    derives unconditional Ω(N log N) lower bounds for all Hadamard matrices (including \
    Sylvester–Hadamard k * 2^k ≤ 2 * c.multiarySize and Vandermonde DFT matrices at primitive \
    roots of unity over any [RCLike K]), constructs the matching depth-≤k size-(k * 2^k) \
    radix-2 Fast Walsh–Hadamard Transform circuit with {1, -1} weights, and packages the \
    Morgenstern vs. Valiant-rigidity dichotomy via Alman–Williams Sylvester–Hadamard \
    non-rigidity. Unbounded-coefficient linear circuit lower bounds are outside the scope of \
    Morgenstern's determinant method."
