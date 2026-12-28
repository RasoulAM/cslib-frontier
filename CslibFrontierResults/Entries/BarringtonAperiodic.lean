/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic

/-! # Barrington–Thérien characterization of `AC⁰` by finite aperiodic monoids -/

register_result "barrington-therien-ac0-aperiodic-monoids" where
  title := "Barrington–Thérien characterization of AC⁰ by finite aperiodic monoids and \
    forward solvable-monoid ACC⁰ inclusion"
  topic := "circuit complexity"
  sources := [
    { paper := BarringtonTherien1988,
      theorem := unverified,
      locator := unverified },
    { paper := FurstSaxeSipser1984,
      theorem := unverified,
      locator := unverified },
    { paper := Hastad1986,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_ac0_circuit_of_aperiodic_monoidProgram,
    Cslib.Circuits.Boolean.polyLength_aperiodic_subset_AC0,
    Cslib.Circuits.Boolean.exists_aperiodic_monoidProgram_of_ac0_circuit,
    Cslib.Circuits.Boolean.mem_AC0_iff_exists_aperiodic_monoid,
    Cslib.Circuits.Boolean.AC0_eq_iUnion_polyLength_aperiodic,
    Cslib.Circuits.Boolean.ACC0_subset_iUnion_polyLength_solvable,
    Cslib.Circuits.Boolean.parity_notMem_polyLength_of_isAperiodic,
    Cslib.Circuits.Boolean.majority_notMem_polyLength_of_isAperiodic,
    Cslib.Circuits.Boolean.exists_mem_P_notMem_polyLength_of_isAperiodic
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): primary \
    sources BarringtonTherien1988 (JACM 35(4):941-952) and FurstSaxeSipser1984 (Math. Systems \
    Theory 17:13-27) are paywalled and unavailable. Retrieved Hastad1986 (largesmalldepth.pdf, \
    SHA-256 49bf8033, section 4 Theorems 1 and 3, pp. 10-11) covers only the parity and majority \
    AC^0 lower bounds. All 9 Lean theorems and opened definitions in BarringtonAperiodic.lean were \
    inspected with no internal defects found; not human review."
  scope := "Proves the exact nonuniform Barrington–Thérien characterization AC0 = ⋃_{M aperiodic} \
    PolyLength Bool M over finite aperiodic monoids M (via ideal-stratified prefix contraction \
    for the forward inclusion PolyLength Bool M ⊆ AC0 without Krohn–Rhodes decomposition, and \
    iterated aperiodic reset-wreath products for the converse AC0 ⊆ ⋃ PolyLength Bool M), \
    together with the unconditional lower bounds parity ∉ PolyLength Bool M, \
    majority ∉ PolyLength Bool M, and P ⊄ ⋃_{M aperiodic} PolyLength Bool M. For finite solvable \
    monoids, only the forward inclusion ACC0 ⊆ ⋃_{M solvable} PolyLength Bool M is proved \
    (ACC0_subset_iUnion_polyLength_solvable); the converse PolyLength Bool M ⊆ ACC0 for \
    arbitrary finite solvable monoids M and the depth-by-dot-depth fine hierarchy inside AC⁰ \
    remain open."
