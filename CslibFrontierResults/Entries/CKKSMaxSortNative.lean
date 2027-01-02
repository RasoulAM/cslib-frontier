/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.CKKS.MaxSortNative

/-!
# Collected results: Native leveled CKKS abs, compare-swap, max, and bitonic sort
-/

section
open Cslib.Crypto.RLWE.CKKS

register_result "ckks-max-sort-native-equiv" where
  title := "Exact semantic equivalences and centered integer decryption for native leveled CKKS \
    abs, compare-swap, tournament max, and bitonic sort"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ckksAbsResidues_eq,
    ckksCompareSwapResidues_eq,
    ckksTournamentMaxResidues_eq,
    ckksBitonicCompareLayerResidues_eq,
    ckksBitonicMergeResidues_eq,
    ckksBitonicSortResidues_eq,
    ckksAbsDecryptResidues_eq,
    ckksCompareSwapDecryptResidues_eq,
    ckksTournamentMaxDecryptResidues_eq,
    ckksBitonicSortDecryptResidues_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Realizes \
    ckksAbs, ckksCompareSwap, ckksTournamentMax, ckksBitonicCompareLayer, ckksBitonicMerge, \
    ckksBitonicSort, and the corresponding encrypt-evaluate-centered-integer-decrypt pipelines \
    from CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSort.lean in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative/Core.lean (re-exported by \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative.lean), reusing \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/SignApproxNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/BitonicLayerNative.lean. All exactness theorems \
    quantify over P : LeveledParams m (supplying P.q_pos at every level), with level-table bounds \
    guarded on non-trivial output modulus/size: P.q ℓ ≠ 1 → ℓ + 1 + 3 * k ≤ top \
    (ckksAbsResidues_eq, ckksAbsDecryptResidues_eq), P.q ℓ ≠ 1 → ℓ + 1 + 3 * (k + 1) ≤ top \
    (ckksCompareSwapResidues_eq, ckksCompareSwapDecryptResidues_eq), n ≠ 0 → P.q ℓ ≠ 1 → \
    ℓ + 1 + 3 * (k + 1) ≤ top (ckksBitonicCompareLayerResidues_eq), r ≠ 0 → P.q ℓ ≠ 1 → \
    ℓ + r * (1 + 3 * (k + 1)) ≤ top (ckksTournamentMaxResidues_eq, ckksBitonicMergeResidues_eq), \
    r ≠ 0 → P.q ℓ ≠ 1 → ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top \
    (ckksBitonicSortResidues_eq), (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + r * (1 + 3 * (k + 1)) ≤ top \
    (ckksTournamentMaxDecryptResidues_eq), and (r = 0 ∨ P.q ℓ ≠ 1) → \
    ℓ + BitonicSort.numBitonicLayers r * (1 + 3 * (k + 1)) ≤ top \
    (ckksBitonicSortDecryptResidues_eq). The maps leveledKeysResidues, signStepLeafTables, \
    chebBSGSLeafCoeffs, reluRoundLeaves, and stageRoundLeaves are noncomputable. The four \
    centered integer decrypt pipelines take a signed secret key s_key reduced modulo both input \
    and output level moduli. The tournament maximum drops an unpaired trailing ciphertext each \
    round via pairAdjacent and returns the zero ciphertext when empty. The raw half-split compare \
    layer drops an odd last element, \
    ckksBitonicLayerStepResidues partitions into blocks via repeated drops, and merge/sort run \
    layers paired by zip retaining any partial-block remainder (exact theorems assume power-of-two \
    arity and the canonical stageRoundLeaves schedule). Does not prove new noise bounds, \
    polynomial-approximation bounds, non-power-of-two padding, bootstrapping, or IND-CPA security \
    reductions."

register_result "ckks-max-sort-native-decode" where
  title := "Complex-slot CKKS.decode bridges and analytic error bounds for native leveled CKKS \
    abs, compare-swap, tournament max, and bitonic sort"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    decode_ckksAbsDecryptResidues_eq_decrypt,
    decode_ckksCompareSwapDecryptResidues_eq_decrypt,
    decode_ckksTournamentMaxDecryptResidues_eq_decrypt,
    decode_ckksBitonicSortDecryptResidues_eq_decrypt,
    decode_ckksAbsDecryptResidues_error_le,
    decode_ckksCompareSwapDecryptResidues_error_le,
    decode_ckksTournamentMaxDecryptResidues_error_le,
    decode_ckksBitonicSortDecryptResidues_error_le
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Bridges the \
    four centered-integer-decryption pipelines from \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative/Core.lean to CKKS.decode in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative.lean. The four \
    decode_*_eq_decrypt bridges guard level bounds with m ≠ 0 → alongside the output-modulus and \
    size guards from ckks-max-sort-native-equiv, decode_ckksAbsDecryptResidues_error_le and \
    decode_ckksCompareSwapDecryptResidues_error_le take unconditional level bounds, and \
    decode_ckksTournamentMaxDecryptResidues_error_le and \
    decode_ckksBitonicSortDecryptResidues_error_le guard their level bounds with 2 < P.q ℓ → \
    (where j : Fin (2 ^ m / 2) forces m ≥ 1, r ≥ 1 gives *Err ≥ 2, and r = 0 with P.q ℓ ≤ 2 \
    forces msg + e = 0). The maps leveledKeysResidues, signStepLeafTables, \
    chebBSGSLeafCoeffs, reluRoundLeaves, stageRoundLeaves, and CKKS.decode are noncomputable. The \
    decode bridges and error bounds chain directly to CKKS.decrypt, decrypt_ckksAbs_error_le, \
    decrypt_ckksCompareSwap_error_le, decrypt_ckksTournamentMax_error_le, and \
    decrypt_ckksBitonicSort_error_le, inheriting their input-range, iteration-budget hk₁, and \
    no-wrap-around hypotheses. Does not prove new noise bounds, polynomial-approximation bounds, \
    non-power-of-two padding, bootstrapping, or IND-CPA security reductions."

register_result "ckks-max-sort-native-polytime" where
  title := "Uniform polynomial-time witnesses for native leveled CKKS abs, compare-swap, \
    tournament max, bitonic sort, and end-to-end centered integer decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    computableInPolyTime_ckksAbsResidues,
    computableInPolyTime_ckksCompareSwapResidues,
    computableInPolyTime_ckksTournamentMaxResidues,
    computableInPolyTime_ckksBitonicCompareLayerResidues,
    computableInPolyTime_ckksBitonicLayerStepResidues,
    computableInPolyTime_ckksBitonicMergeResidues,
    computableInPolyTime_ckksBitonicSortResidues,
    computableInPolyTime_ckksAbsDecryptResidues,
    computableInPolyTime_ckksCompareSwapDecryptResidues,
    computableInPolyTime_ckksTournamentMaxDecryptResidues,
    computableInPolyTime_ckksBitonicSortDecryptResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of \
    historical novelty, background references cited in the defining module are context only). \
    Supplies @[fun_prop] ComputableInPolyTime witnesses in \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MaxSortNative.lean keeping only ring degree d \
    in encUnary across all eleven theorems, and keeping ℓ, keys, stepLeaves, compLeaves, \
    roundLeaves, layerLeaves, ascending, depth, kj, signed secret key s_key, plaintext input \
    records CKKSPlainInput, masks, messages, errors, and ciphertexts in binary \
    (encNat / encBool / encIntBin / encList / encCtResidues / encCKKSLeveledKeysResidues / \
    encCKKSPlainInput / encIntTable / encList encIntTable / encCKKSReluRoundLeaves). Sign \
    iteration count k, round count r, merge height m, and sort depth are derived directly from \
    the encoded table and ciphertext \
    list lengths, so there are no unary k, r, m, or depth arguments. Precomputed leveled key \
    bundles (keys) and leaf tables (stepLeaves, compLeaves, roundLeaves, layerLeaves) are passed \
    as binary inputs, so the bounds are polynomial in their encoded sizes rather than in binary \
    k, r, or real coefficients (computing leveledKeysResidues, signStepLeafTables, \
    chebBSGSLeafCoeffs, reluRoundLeaves, or stageRoundLeaves is noncomputable and out of scope). \
    Complex-slot CKKS.decode (Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ) is noncomputable and \
    outside the PPT theorems (bridged only in ckks-max-sort-native-decode). Does not prove new \
    noise bounds or IND-CPA security reductions."

end
