/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.BootstrapSuiteEndToEndNative

/-!
# Collected results: End-to-end native TFHE bootstrapping suite pipelines
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-bootstrap-suite-native" where
  title := "End-to-end native TFHE bootstrapping suite pipelines (approx-mul, batched, FHEW/AP, \
    multi-bit, PBSmanyLUT, slot-packing public functional KS, signed, ternary, tree, vertical WoP, \
    and windowed automorphic PBS)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    approxPBSPhaseResidues_eq,
    batchPBSPhaseResidues_eq,
    apPBSPhaseResidues_eq,
    multiBitPBSPhaseResidues_eq,
    pbsManyLUTPhaseResidues_eq,
    lwePackSlotsPubFuncKSPhaseResidues_eq,
    approxSignedPBSPhaseResidues_eq,
    ternaryPBSPhaseResidues_eq,
    treePBSPhaseResidues_eq,
    wopPBSVerticalPhaseResidues_eq,
    windowedAutPBSPhaseResidues_eq,
    computableInPolyTime_approxPBSPhaseResidues,
    computableInPolyTime_batchPBSPhaseResidues,
    computableInPolyTime_apPBSPhaseResidues,
    computableInPolyTime_multiBitPBSPhaseResidues,
    computableInPolyTime_pbsManyLUTPhaseResidues,
    computableInPolyTime_lwePackSlotsPubFuncKSPhaseResidues,
    computableInPolyTime_approxSignedPBSPhaseResidues,
    computableInPolyTime_ternaryPBSPhaseResidues,
    computableInPolyTime_treePBSPhaseResidues,
    computableInPolyTime_wopPBSVerticalPhaseResidues,
    computableInPolyTime_windowedAutPBSPhaseResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Composes eleven \
    native TFHE bootstrapping and packing modules \
    (CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMulNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/BatchedPBSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/FHEWBlindRotateNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/MultiBitPBSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/PBSmanyLUTNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/PublicFuncKSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedPBSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/TernaryPBSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/TreePBSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/VerticalPackingNative.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/WindowedAutomorphicNative.lean) with \
    sampleExtractResidues and lwePhaseResidues into eleven end-to-end Eval-to-Phase pipelines \
    with exact semantic equivalences (guarding 0 < q on k ≠ 0 → for batchPBSPhaseResidues_eq and \
    treePBSPhaseResidues_eq, on 0 < κ → κ ≤ d → κ ∣ d → for pbsManyLUTPhaseResidues_eq, using \
    only the five-premise guard k_hi + k_lo ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → \
    Odd q on wopPBSVerticalPhaseResidues_eq, and guarding 0 < q unconditionally on the remaining \
    seven pipelines). approxPBSPhaseResidues takes a fixed caller-supplied integer multiplier \
    mulRes, assuming hmul agreement for ℓ ≠ 0 and n ≠ 0 in approxPBSPhaseResidues_eq and \
    ComputableInPolyTime on encIntPolyPair → encList encIntBin in \
    computableInPolyTime_approxPBSPhaseResidues. lwePackSlotsPubFuncKSPhaseResidues outputs only \
    coefficient 0 of the packed RLWE phase (not the full RLWE phase or decoded CRT slots) and \
    assumes d = 2 ^ m (1 ≤ m), prime t, and a primitive (2 * 2 ^ m)-th root ζ : ZMod t. The \
    theorem windowedAutPBSPhaseResidues_eq fixes d = 2 ^ m. Uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses use unary d on all eleven pipelines and unary \
    TFHECircuitBootParams.ellOut on wopPBSVerticalPhaseResidues, with all other scalar parameters \
    binary (with multiBitPBS, treePBS, and wopPBSVertical runtimes polynomial in the encoded \
    k × 2 ^ β key and B ^ k or 2 ^ (k_hi + k_lo) table lengths). Does not prove new noise bounds, \
    bootstrapping failure probabilities, or IND-CPA security reductions."

end
