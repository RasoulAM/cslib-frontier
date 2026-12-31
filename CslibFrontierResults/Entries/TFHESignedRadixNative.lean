/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedRadixNative

/-!
# Collected results: Native two's-complement signed radix-`B` TFHE arithmetic
-/

section
open Cslib.Crypto.RLWE.TFHE

register_result "tfhe-signed-radix-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic and phase pipelines for \
    two's-complement signed radix-B TFHE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfheSignedSignBitResidues_eq,
    tfheSignedNegResidues_eq,
    tfheSignedAddResidues_eq,
    tfheSignedSubResidues_eq,
    tfheSignedLtResidues_eq,
    tfheSignedExtendResidues_eq,
    tfheSignedSignBitPhaseResidues_eq,
    tfheSignedNegPhaseResidues_eq,
    tfheSignedAddPhaseResidues_eq,
    tfheSignedSubPhaseResidues_eq,
    tfheSignedLtPhaseResidues_eq,
    tfheSignedExtendPhaseResidues_eq,
    computableInPolyTime_tfheSignedSignBitResidues,
    computableInPolyTime_tfheSignedNegResidues,
    computableInPolyTime_tfheSignedAddResidues,
    computableInPolyTime_tfheSignedSubResidues,
    computableInPolyTime_tfheSignedLtResidues,
    computableInPolyTime_tfheSignedExtendResidues,
    computableInPolyTime_tfheSignedSignBitPhaseResidues,
    computableInPolyTime_tfheSignedNegPhaseResidues,
    computableInPolyTime_tfheSignedAddPhaseResidues,
    computableInPolyTime_tfheSignedSubPhaseResidues,
    computableInPolyTime_tfheSignedLtPhaseResidues,
    computableInPolyTime_tfheSignedExtendPhaseResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    ChillottiGamaGeorgievaIzabachene2016 and GentrySahaiWaters2013 are cited in the defining \
    module as context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedRadixNative.lean, \
    realizing the six two's-complement signed radix-B operations in \
    CslibFrontier/Crypto/Computational/RLWE/TFHE/SignedRadix.lean (tfheSignedSignBit, \
    tfheSignedNeg, tfheSignedAdd, tfheSignedSub, tfheSignedLt, tfheSignedExtend) and composing \
    each with lwePhaseResidues into six end-to-end evaluation-to-phase pipelines. Reuses \
    TFHECircuitBootParams, fullDomainPBSResidues, radixLUTResidues, lweConstResidues, \
    lweAddResidues, tfheRadixAddResidues, tfheRadixSubResidues, tfheRadixLtResidues, and \
    lwePhaseResidues. Model boundary and limitations: derives the LWE mask dimension n from \
    cbk.1.length and input limb width k from A.length. Only ring degree d, \
    TFHECircuitBootParams.ellOut, and target width k' (in tfheSignedExtendResidues and \
    tfheSignedExtendPhaseResidues) use unary encUnary while moduli q, base B, remaining gadget \
    parameters, keys, secret key s, and ciphertexts remain binary. All 12 computableInPolyTime_* \
    theorems are unconditional. Semantic agreement theorems assume [NeZero d] and guard Odd q on \
    k ≠ 0 → p.ellOut ≠ 0 → p.bOut ≠ 0 → p.ellPf ≠ 0 → p.bPf ≠ 0 → B ≠ 0 → B ≤ d → 2 * B ≤ q → \
    Odd q for Lt and LtPhase (backed by a B = 1, d = 1, q = 6 separation), and with 2 ≤ B for \
    SignBit, Neg, Add, and Sub (and their phase pipelines). At B = 1, SignBit collapses to a \
    constant LUT whose negacyclic halves coincide for even q > 0. tfheSignedExtendResidues_eq \
    assumes hk : k ≤ k' and guards Odd q on k ≠ 0 → k < k' → p.ellOut ≠ 0 → p.bOut ≠ 0 → \
    p.ellPf ≠ 0 → p.bPf ≠ 0 → 2 ≤ B → B ≤ d → 2 * B ≤ q → Odd q. tfheSignedExtendPhaseResidues_eq \
    additionally assumes k ≠ 0 → n ≠ 0 → 0 < q because low limbs i < k pass through verbatim \
    into lwePhaseResidues (at n = 0 all masks are empty). No new noise bounds, signed \
    multiplication, probabilistic analysis, or computational security reductions are modeled."

end
