/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.MatMulNative

/-!
# Collected results: native polynomial-time homomorphic CKKS matrix multiplication
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-matmul-native" where
  title := "Native polynomial-time homomorphic CKKS matrix multiplication with exact \
    algebraic agreement and end-to-end phase/error bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    sparseDiagLinearRescaleResidues_eq,
    computableInPolyTime_sparseDiagLinearRescaleResidues,
    ckksMatMulResidues_eq,
    computableInPolyTime_ckksMatMulResidues,
    ckksMatMulEncryptDecryptResidues_eq,
    computableInPolyTime_ckksMatMulEncryptDecryptResidues,
    ckksMatMulResidues_phase_and_error_le
  ]
  review := .recorded
  scope := "Original native-representation and uniform polynomial-time formalization \
    (original := true, sources := [], background references CheonHanKimKimSong2018, \
    CheonKimKimSong2017, and JiangKimLauterSong2018 are cited in the defining module as \
    background context only). Provides full-input native residue-list realizations, exact \
    algebraic agreement theorems, and uniform ComputableInPolyTime certificates for \
    rescaled sparse diagonal linear transforms (sparseDiagLinearRescaleResidues), depth-3 \
    square CKKS matrix multiplication (ckksMatMulResidues), and the composed \
    encrypt-matmul-decrypt pipeline (ckksMatMulEncryptDecryptResidues), plus \
    ckksMatMulResidues_phase_and_error_le chaining ckksMatMulResidues_eq and \
    ckksDecryptIntResidues_eq into CKKS.ckksMatMul_phase_and_error_le. Bundles level \
    parameters, evaluation keys, and diagonal tables into three enc_structure records \
    (CKKSMatMulLevelParams, CKKSMatMulKeysResidues, CKKSMatMulDiagsResidues) with binary \
    encodings for all moduli, gadget widths/lengths, keys, diagonals, and ciphertexts, while only \
    ring degree d uses unary encUnary (matrix dimension r is kept binary via the \
    r = 0 ∨ d < r ∨ P.q0 = 0 short-circuit). Model boundary and limitations: \
    ckksMatMulResidues_eq and ckksMatMulEncryptDecryptResidues_eq take P : LeveledParams m \
    (enforcing 0 < P.q ℓ, so q_i = 1 collapses are covered by those theorems while raw \
    q_i = 0 collapse is verified on ckksMatMulResidues directly). \
    ckksMatMulResidues_phase_and_error_le inherits the ValidMatMulKeys, ValidMatMulDiags, \
    and 0 < r-gated input phase assumptions from CKKS.ckksMatMul_phase_and_error_le. \
    ckksMatMulResidues truncates the loop to the shortest of r, diags.diagPhi.length, and \
    diags.diagPsi.length. Noise bounds, canonical-embedding error arithmetic, and \
    approximate decryption remain in CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMul.lean. \
    No security or sampling claim is made."

end
