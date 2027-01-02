/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.EndToEndNative

/-!
# Collected results: End-to-end native packed FHE and comparison pipelines
-/

section
open Cslib.Crypto.RLWE.SlotBatching

register_result "packed-fhe-end-to-end-native" where
  title := "End-to-end native packed FHE and comparison pipelines (BGV/BFV comparison, \
    BSGS polynomial evaluation, PSI, pure RNS, slot linear algebra, CKKS inner products, \
    and scheme-switched LUTs)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bgvCompareDecryptResidues_eq,
    bfvCompareDecryptResidues_eq,
    bgvPackedPolyPSIDecryptResidues_eq,
    bfvPackedPolyPSIDecryptResidues_eq,
    bgvRNSMulDecryptResidues_eq,
    bfvRNSEncryptMulDecryptResidues_eq,
    bgvSlotPipelineDecryptResidues_eq,
    bgvDoubleHoistedDecryptResidues_eq,
    bfvSlotMatMulDecryptResidues_eq,
    ckksInnerProductDecryptResidues_eq,
    bfvEvalLUTDecryptResidues_eq,
    bgvEvalLUTDecryptResidues_eq,
    computableInPolyTime_bgvCompareDecryptResidues,
    computableInPolyTime_bfvCompareDecryptResidues,
    computableInPolyTime_bgvPackedPolyPSIDecryptResidues,
    computableInPolyTime_bfvPackedPolyPSIDecryptResidues,
    computableInPolyTime_bgvRNSMulDecryptResidues,
    computableInPolyTime_bfvRNSEncryptMulDecryptResidues,
    computableInPolyTime_bgvSlotPipelineDecryptResidues,
    computableInPolyTime_bgvDoubleHoistedDecryptResidues,
    computableInPolyTime_bfvSlotMatMulDecryptResidues,
    computableInPolyTime_ckksInnerProductDecryptResidues,
    computableInPolyTime_bfvEvalLUTDecryptResidues,
    computableInPolyTime_bgvEvalLUTDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Composes sixteen native RLWE modules \
    (CslibFrontier/Crypto/Computational/RLWE/Compare/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BGV/CompareNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/CompareNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BGV/PolyEvalBSGSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/PolyEvalBSGSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BGV/RNSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFV/RNSNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BenesPermNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Conv2DNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/HoistedLinearNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/MatMulNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/SlotBatching/PSINative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/TotalSumsNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BFVSchemeSwitchNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BGVSchemeSwitchNative.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean) into twelve \
    end-to-end Eval-to-Decrypt and Eval-to-ThresholdDecrypt pipelines with exact semantic \
    equivalences (no modulus guard in q or t for bfvCompareDecryptResidues_eq and \
    ckksInnerProductDecryptResidues_eq, no 0 < q guard for bfvPackedPolyPSIDecryptResidues_eq \
    and bfvSlotMatMulDecryptResidues_eq, no 0 < q guard on bfvEvalLUTDecryptResidues_eq with \
    Odd q gated on q ≠ 0 and 2 ≤ t, t ≠ 1 gated guards on bgvCompareDecryptResidues_eq (plus \
    t = 0 signed-lift agreement on active oddSum coefficients), \
    bgvDoubleHoistedDecryptResidues_eq, and bfvRNSEncryptMulDecryptResidues_eq, 2 ≤ t gated \
    0 < q and Odd q on bgvEvalLUTDecryptResidues_eq, kPsi ≠ 0 and rPsi ≠ 0 gated 0 < q on \
    bgvPackedPolyPSIDecryptResidues_eq, [Fact t.Prime], 1 ≤ m, and primitive root ζ on \
    bgvPackedPolyPSIDecryptResidues_eq, bfvPackedPolyPSIDecryptResidues_eq, \
    bgvSlotPipelineDecryptResidues_eq, and bfvSlotMatMulDecryptResidues_eq (plus r * r = d / 2 \
    on the latter two), 0 < q on bgvSlotPipelineDecryptResidues_eq, and \
    coprimality on bgvRNSMulDecryptResidues_eq) and uniform ComputableInPolyTime \
    multi-tape Turing machine witnesses using lowerCamelCase enc_structure parameter and key \
    bundles (unary d, t in comparison pipelines, oddTerms, kPsi, rPsi, prec, and r, with all \
    other parameters binary). Does not prove new noise bounds, failure probabilities, or IND-CPA \
    security reductions."

end
