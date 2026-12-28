/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Linear.BinaryXorComplexity

/-!
# Exact total-size tightness and the `𝔽₂` transposition principle for linear circuit complexity
-/

register_result "binary-xor-transposition-duality" where
  title := "Exact total-size tightness and the GF(2) transposition principle for linearComplexity"
  topic := "algebraic complexity"
  sources := [
    { paper := BurgisserClausenShokrollahi1997,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Linear.linearComplexity_add_zeroRowPenalty_le_size,
    Cslib.Circuits.Linear.exists_affineCircuit_eq_linearComplexity,
    Cslib.Circuits.Linear.linearComplexity_add_nonzeroRowCount_eq_transpose
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): \
    BurgisserClausenShokrollahi1997 (Springer Grundlehren 315, 1997) is paywalled and unavailable \
    for direct verification. Lean statements in BinaryXorComplexity.lean and AffineComplexity.lean \
    were inspected and show no internal Lean defects."
  scope := "Extends Cslib.Circuits.linearComplexity over ZMod 2: for unrestricted-depth fan-in-2 \
    affine circuits computing linear maps M : Matrix (Fin m) (Fin n) (ZMod 2), proves that \
    minimum total gate count equals linearComplexity M + zeroRowPenalty M (tightly realized by \
    exists_affineCircuit_eq_linearComplexity), and establishes exact transposition duality \
    linearComplexity M + nonzeroRowCount M = linearComplexity Mᵀ + nonzeroColCount M for every \
    finite matrix M : Matrix O I (ZMod 2)."
