/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BitonicSortNative

/-!
# Collected results: Native packed BGV and BFV bitonic sorting
-/

section
open Cslib.Crypto.RLWE.SlotBatching

register_result "slot-bitonic-sort-native" where
  title := "Native packed BGV and BFV homomorphic bitonic sorting and decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    slotMaskPolyResidues_eq,
    partnerCtResidues_eq,
    slotBitonicStageBGVResidues_eq,
    slotBitonicStageBFVResidues_eq,
    slotBitonicRunBGVResidues_eq,
    slotBitonicRunBFVResidues_eq,
    slotBitonicSortBGVResidues_eq,
    slotBitonicSortBFVResidues_eq,
    slotBitonicSortBGVDecryptResidues_eq,
    slotBitonicSortBFVDecryptResidues_eq,
    computableInPolyTime_slotMaskPolyResidues,
    computableInPolyTime_partnerCtResidues,
    computableInPolyTime_slotBitonicStageBGVResidues,
    computableInPolyTime_slotBitonicStageBFVResidues,
    computableInPolyTime_slotBitonicRunBGVResidues,
    computableInPolyTime_slotBitonicRunBFVResidues,
    computableInPolyTime_slotBitonicSortBGVResidues,
    computableInPolyTime_slotBitonicSortBFVResidues,
    computableInPolyTime_slotBitonicSortBGVDecryptResidues,
    computableInPolyTime_slotBitonicSortBFVDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Provides native \
    residue-list arithmetic, semantic agreement theorems, and uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses for \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BitonicSort.lean, bundling gadget and \
    key parameters in BitonicSortKeys with encBitonicSortKeys and projection \
    bitonicSortKeysResidues, reusing slotEncodeResidues, slotDecodeResidues, rotStepResidues, \
    BGV.bgvLtResidues, BGV.bgvSelectResidues, BGV.bgvDecryptResidues, BFV.bfvLtResidues, \
    BFV.bfvSelectResidues, and BFV.bfvDecryptResidues. All semantic equivalences assume \
    [Fact t.Prime], 1 ≤ m, and a primitive (2 * 2 ^ m)-th root ζ : ZMod t. \
    slotBitonicStageBFVResidues_eq, slotBitonicRunBFVResidues_eq, slotBitonicSortBFVResidues_eq, \
    and slotBitonicSortBFVDecryptResidues_eq hold for every q : ℕ including q = 0 (both \
    slotBitonicStageBGVResidues and slotBitonicStageBFVResidues return ct when e ≥ d.size - 2 or \
    q = 0, and BFV.mul collapses to zero at q = 0). slotMaskPolyResidues_eq, \
    partnerCtResidues_eq (unconditional in e : ℕ), and slotBitonicSortBGVDecryptResidues_eq \
    require 0 < q, slotBitonicStageBGVResidues_eq guards e < m - 1 → 0 < q, \
    slotBitonicRunBGVResidues_eq guards (∃ p ∈ sch, p.2 < m - 1) → 0 < q, and \
    slotBitonicSortBGVResidues_eq guards 1 < m → 0 < q. On the PPT witnesses, d and t are \
    encoded in unary (encUnary) for the stage, runner, full sort, and decrypt pipelines, \
    slotMaskPolyResidues and partnerCtResidues keep t in binary (encNat), and q, ζ, keys, asc, \
    dLayer, e, sch, s, and ct are encoded in binary throughout. Does not prove new noise bounds, \
    sortedness, permutation preservation, or computational security."

end
