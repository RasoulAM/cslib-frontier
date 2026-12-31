/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PrimePowerCRTNative

/-!
# Collected results: Native prime-power CRT, Hensel lifting, and C2S/S2C diagonal generation
-/

section
open Cslib.Crypto.RLWE

register_result "prime-power-crt-native" where
  title := "Native prime-power negacyclic CRT, Hensel lifting, and C2S/S2C BSGS diagonal tables"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    henselLiftRootResidue_eq,
    negacyclicInvEvalRingResidues_eq,
    primePowerEvalSlotResidue_eq,
    primePowerCRTEvalResidues_eq,
    primePowerCRTInvEvalResidues_eq,
    primePowerBatchDecodeResidues_eq,
    primePowerBatchEncodeResidues_eq,
    primePowerBatchDecodeResidues_encode,
    primePowerBatchEncodeResidues_decode,
    negacyclicEvalMatResidues_eq,
    negacyclicInvEvalMatResidues_eq,
    primePowerDiagPolyResidues_eq,
    primePowerDiagTablesResidues_eq,
    primePowerC2SDiagsResidues_eq,
    primePowerS2CDiagsResidues_eq,
    computableInPolyTime_henselLiftRootResidue,
    computableInPolyTime_negacyclicInvEvalRingResidues,
    computableInPolyTime_primePowerEvalSlotResidue,
    computableInPolyTime_primePowerCRTEvalResidues,
    computableInPolyTime_primePowerCRTInvEvalResidues,
    computableInPolyTime_primePowerBatchDecodeResidues,
    computableInPolyTime_primePowerBatchEncodeResidues,
    computableInPolyTime_negacyclicEvalMatResidues,
    computableInPolyTime_negacyclicInvEvalMatResidues,
    computableInPolyTime_primePowerDiagPolyResidues,
    computableInPolyTime_primePowerDiagTablesResidues,
    computableInPolyTime_primePowerC2SDiagsResidues,
    computableInPolyTime_primePowerS2CDiagsResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty. Background references in the defining module are context only). \
    CslibFrontier/Crypto/Computational/RLWE/PrimePowerCRTNative.lean provides native \
    residue-list arithmetic, exact semantic equivalences, and unconditional uniform \
    ComputableInPolyTime multi-tape Turing machine witnesses for \
    CslibFrontier/Crypto/Computational/RLWE/PrimePowerCRT.lean and the centered Halevi-Shoup \
    CoeffToSlot and SlotToCoeff BSGS diagonal tables in \
    CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean and \
    CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean, reusing \
    SlotBatching.slotIndexNat, SlotBatching.computableInPolyTime_slotIndexNat, \
    SlotBatching.slotMatrixResidues, SlotBatching.encSlotMatrixResidues, \
    SlotBatching.slotBlockMat, BinaryGcd.modInv, BinaryGcd.modInv_eq_zmod_inv_val, \
    valMinAbsResidue, and encIntPolyList (from \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean). Composite-modulus NTT/INTT via \
    BinaryGcd.modInv already exists in \
    CslibFrontier/Crypto/Computational/RLWE/NTT/Native.lean (negacyclicNTTResidues_polyResidues \
    and negacyclicINTTResidues_eq_negacyclicInvEval), whereas this module takes unary ring \
    degree d (not m), provides unconditional explicit-dInv negacyclicInvEvalRingResidues, shares \
    binary-j linear primePowerEvalSlotResidue (unlike unexposed prime-only \
    SearchToDecision.crtEvalSlot used by SlotBatching.slotDecodeResidues, and unlike prime-only \
    Fermat negacyclicInvEvalResidues used by SlotBatching.slotEncodeResidues), and adds Hensel \
    lifting, Vandermonde matrices, and C2S/S2C BSGS diagonal tables. \
    henselLiftRootResidue and primePowerEvalSlotResidue take all inputs in binary (encNat) with \
    no unary parameter. All remaining operations take only ring degree d in unary (encUnary) and \
    encode p, k, T, ζ₀, n₁, n₂, i, j, and residue/matrix inputs in binary. \
    henselLiftRootResidue_eq guards k ≠ 0 → 0 < p. Inverse transforms call BinaryGcd.modInv \
    directly (bridged via BinaryGcd.modInv_eq_zmod_inv_val under Odd p). \
    negacyclicInvEvalRingResidues_eq and negacyclicInvEvalMatResidues_eq require 0 < T (no \
    primality needed). primePowerEvalSlotResidue_eq and negacyclicEvalMatResidues_eq guard \
    m ≠ 0 → 0 < T. primePowerCRTEvalResidues_eq and primePowerCRTInvEvalResidues_eq assume Odd p \
    and ζ₀ ^ (2 ^ m) = -1 (all m, k : ℕ). primePowerBatchDecodeResidues_encode gates Odd p and \
    ζ₀ ^ (2 ^ m) = -1 on m ≠ 0 → p ^ k ≠ 1 →. primePowerBatchEncodeResidues_decode requires \
    1 ≤ m and gates Odd p and ζ₀ ^ (2 ^ m) = -1 on p ^ k ≠ 1 →. \
    primePowerBatchDecodeResidues_eq, primePowerBatchEncodeResidues_eq, and \
    primePowerDiagPolyResidues_eq require 1 ≤ m, Odd p, and ζ₀ ^ (2 ^ m) = -1. \
    primePowerDiagTablesResidues_eq, primePowerC2SDiagsResidues_eq, and \
    primePowerS2CDiagsResidues_eq additionally require n₂ ≠ 0 → n₁ ≤ 2 ^ m and n₂ ≤ 2 ^ m. \
    Output diagonal tables use encDiagTablePair (encList encIntPolyList pairs) directly for \
    BSGS.bsgsDiagResidues and SlotBatching.fullLinearResidues. Does not prove new noise bounds, \
    Hensel digit-extraction polynomial table generation, or computational security."

end
