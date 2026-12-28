/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.SL2F4OreCommutator

/-!
# Ore's commutator theorem, Barrington compilation, and involution dichotomy on `SL₂(𝔽₄)`
-/

register_result "sl2f4-ore-commutator-and-barrington-compilation" where
  title := "Ore's commutator theorem and Barrington compilation on SL₂(𝔽₄)"
  topic := "circuit complexity"
  sources := [
    { paper := Ore1951,
      theorem := unverified,
      locator := unverified },
    { paper := Barrington1989,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.SL2F4.orderOf_mem_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.exists_commutator_eq_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_computes_and2_length_four,
    Cslib.Circuits.Boolean.SL2F4.exists_sl2GF4_program_of_formulaDepth_of_orderOf_three_or_five
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): Lean \
    statements and definitions in SL2F4OreCommutator.lean show no internal defect, but primary \
    journal copies of Ore1951 (AMS HTTP 403) and Barrington1989 (JCSS paywalled) could not be \
    retrieved locally for direct statement and locator verification."
  scope := "Establishes the element-order spectrum {1, 2, 3, 5} and Ore's commutator theorem \
    (every element is a single commutator) for SL₂(𝔽₄) ≅ A₅, yields length-4 positive-literal \
    AND₂ programs for all targets, and extends length-≤ 4 ^ formulaDepth Barrington compilation \
    to all 44 elements of order 3 or 5 (requiring [NeZero n] since n = 0 only permits empty \
    programs)."

register_result "sl2f4-self-conjugate-commutator-and-involution-and2-impossibility" where
  title := "Self-conjugate commutator dichotomy and length-5 involution AND₂ impossibility in \
    SL₂(𝔽₄)"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.SL2F4.exists_isConj_commutator_iff_sl2GF4,
    Cslib.Circuits.Boolean.SL2F4.not_exists_positive_involution_and2_length_le_five
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) for library-original entry (sources := []): inspected \
    exists_isConj_commutator_iff_sl2GF4 and not_exists_positive_involution_and2_length_le_five. \
    Confirmed faithful, non-vacuous structural results on SL₂(𝔽₄) complementing the length-6 \
    V₄–V₄ gadget in Foundations/GroupTheory/SL2F4.lean."
  scope := "Proves two original results on SL₂(𝔽₄): (1) an element g ∈ SL₂(𝔽₄) is a commutator \
    [a, b] of two elements conjugate to g iff orderOf g ≠ 2, and (2) no positive-literal \
    monoid program over involutions in SL₂(𝔽₄) of length at most 5 computes AND₂ with an \
    order-2 target."
