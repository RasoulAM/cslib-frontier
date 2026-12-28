/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.HornSAT.Completeness

/-!
# Collected results: logspace `P`-completeness of `HornSAT` and `DualHornSAT`
-/

register_result "hornsat-logspace-p-complete" where
  title := "HornSAT and DualHornSAT are P-complete under logspace reductions"
  topic := "structural complexity"
  sources := [
    { paper := Papadimitriou94, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.HornSAT.logSpaceComplete,
    Cslib.Complexity.DualHornSAT.logSpaceComplete
  ]
  corollaries := [
    Cslib.Complexity.HornSAT.mcvToHornCNF_mem_HornSAT_iff,
    Cslib.Complexity.HornSAT.computableInLogSpace_mcvToHornCNF,
    Cslib.Complexity.HornSAT.mem_L_iff_forall_P_eq_L,
    Cslib.Complexity.DualHornSAT.computableInLogSpace_flip,
    Cslib.Complexity.DualHornSAT.mem_L_iff_forall_P_eq_L
  ]
  scope := "Unconditional logspace many-one P-completeness of HornSAT and DualHornSAT over binary \
    CNF encodings (encCNF) via direct streaming logspace reduction mcvToHornCNF from \
    MonotoneCircuitValueᶜ (using MonotoneCircuitValue.logSpaceHard) and a 14-state zero-workspace \
    polarity-flipping transducer for CNF.flip."
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified) on \
    Papadimitriou94 (Computational Complexity, Addison-Wesley, 1994, Chapter 8): copyrighted print \
    textbook could not be retrieved to verify exact theorem and page locators. Lean statements \
    HornSAT.logSpaceComplete, DualHornSAT.logSpaceComplete, all five corollaries, and \
    CNF.IsHorn/IsDualHorn definitions were inspected directly with zero internal defects. Agent \
    review, not human review."
