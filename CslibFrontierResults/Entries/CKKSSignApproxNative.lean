/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.SignApproxNative

/-!
# Collected results: Native leveled CKKS sign, comparison, and ReLU
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-sign-approx-native-equiv" where
  title := "Exact semantic equivalences and analytic error-bound bridges for native leveled CKKS \
    iterative sign, comparison, and ReLU"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksIterSignResidues_eq,
    ckksCompareResidues_eq,
    ckksReluResidues_eq,
    ckksIterSignDecryptResidues_eq,
    ckksCompareDecryptResidues_eq,
    ckksReluDecryptResidues_eq,
    decode_ckksIterSignDecryptResidues_eq_decrypt,
    decode_ckksCompareDecryptResidues_eq_decrypt,
    decode_ckksReluDecryptResidues_eq_decrypt,
    decode_ckksIterSignDecryptResidues_error_le,
    decode_ckksCompareDecryptResidues_error_le,
    decode_ckksReluDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    ckksIterSign, ckksCompare, ckksRelu, and the corresponding encrypt-evaluate-decrypt pipelines \
    from CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApprox.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApproxNative.lean, reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean. All exactness theorems \
    quantify over P : LeveledParams m (supplying P.q_pos at every level), with level-table bounds \
    guarded on non-trivial output modulus/size: k ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * k ≤ top \
    (ckksIterSignResidues_eq), P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top (ckksCompareResidues_eq, \
    ckksCompareDecryptResidues_eq), P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top (ckksReluResidues_eq, \
    ckksReluDecryptResidues_eq), (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top \
    (ckksIterSignDecryptResidues_eq), m ≠ 0 → (k = 0 ∨ P.q ℓ ≠ 1) → ℓ + 3 * k ≤ top \
    (decode_ckksIterSignDecryptResidues_eq_decrypt), m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 3 * (k + 1) ≤ top \
    (decode_ckksCompareDecryptResidues_eq_decrypt), m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top \
    (decode_ckksReluDecryptResidues_eq_decrypt), and unconditional ℓ + 3 * (k₁ + k₂) ≤ top, \
    ℓ + 3 * (k₁ + k₂ + 1) ≤ top, and ℓ + 1 + 3 * (k₁ + k₂ + 1) ≤ top for the three \
    decode_*_error_le bridges (where j : Fin (2 ^ m / 2) forces m ≥ 1 and hnowrap forces P.q ℓ ≥ \
    3 whenever a cubic step executes). The three decrypt pipelines take a signed secret key s_key \
    reduced modulo both input and output level moduli. The decode bridges and error bounds chain \
    directly to CKKS.decrypt, decrypt_ckksIterSign_error_le, decrypt_ckksCompare_error_le, and \
    decrypt_ckksRelu_error_le, inheriting their input-range, gap, and no-wrap-around hypotheses. \
    Does not prove new noise bounds, polynomial-approximation bounds, or IND-CPA security \
    reductions."

register_result "ckks-sign-approx-native-polytime" where
  title := "Uniform polynomial-time witnesses for native leveled CKKS iterative sign, comparison, \
    ReLU, and end-to-end centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksIterSignResidues,
    computableInPolyTime_ckksCompareResidues,
    computableInPolyTime_ckksReluResidues,
    computableInPolyTime_ckksIterSignDecryptResidues,
    computableInPolyTime_ckksCompareDecryptResidues,
    computableInPolyTime_ckksReluDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApproxNative.lean keeping only ring degree d \
    in encUnary across all six theorems, and keeping ℓ, keys, stepLeaves, compLeaves, signed \
    secret key s_key, masks, messages, errors, and ciphertexts in binary \
    (encNat / encIntBin / encList / encCtResidues / encCKKSLeveledKeysResidues / \
    encIntTable / encList encIntTable). The iteration count k = stepLeaves.length is derived \
    directly from \
    stepLeaves, so there is no unary k argument. Precomputed leveled key bundles (keys), sign step \
    tables (stepLeaves), and comparison leaf tables (compLeaves) are passed as binary inputs, so \
    the bounds are polynomial in their encoded sizes rather than in binary k or real coefficients \
    (computing leveledKeysResidues, signStepLeafTables, or chebBSGSLeafCoeffs is noncomputable \
    and out of scope). Complex-slot CKKS.decode (Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ) is \
    noncomputable and outside the PPT theorems (bridged only in ckks-sign-approx-native-equiv). \
    Does not prove new noise bounds or IND-CPA security reductions."

end
