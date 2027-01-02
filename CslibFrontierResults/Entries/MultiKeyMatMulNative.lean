/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.MatMulNative

/-!
# Collected results: native residue arithmetic for multi-key CKKS matrix multiplication
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-matmul-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic for multi-key sparse \
    diagonal linear transforms and depth-3 CKKS matrix multiplication"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkSparseDiagLinearResidues_eq,
    computableInPolyTime_mkSparseDiagLinearResidues,
    mkSparseDiagLinearRescaleResidues_eq,
    computableInPolyTime_mkSparseDiagLinearRescaleResidues,
    mkMatMulResidues_eq,
    computableInPolyTime_mkMatMulResidues,
    mkSparseDiagLinearCombineResidues_eq,
    computableInPolyTime_mkSparseDiagLinearCombineResidues,
    mkSparseDiagLinearRescaleCombineResidues_eq,
    computableInPolyTime_mkSparseDiagLinearRescaleCombineResidues,
    mkMatMulCombineResidues_eq,
    computableInPolyTime_mkMatMulCombineResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, CheonKimKimSong2017, and \
    JiangKimLauterSong2018 are cited in the defining module as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMulNative.lean (reusing \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/MatMul.lean, \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinearNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean, \
    CslibFrontier/Crypto/Computational/RLWE/CKKS/MatMulNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean). Reuses \
    CKKSMatMulLevelParams, CKKSMatMulDiagsResidues, and the four promoted diagonal offset \
    enumerators (sigmaDiagsList, tauDiagsList, phiDiagsList, psiDiagsList) from it, \
    provides MKMatMulKeysResidues with its enc_structure encoding, \
    native residue-list realizations (short-circuiting offsets = [], d ≤ 1, q = 1, and q ≤ 1 or \
    q' ≤ 1 when rescaling), semantic agreement theorems, and uniform @[fun_prop] \
    ComputableInPolyTime witnesses for multi-key sparse diagonal linear transforms (unrescaled and \
    rescaled), Jiang-Kim-Lauter-Song depth-3 multi-key CKKS square matrix multiplication, and \
    three end-to-end distributed partial-decryption and combine pipelines. Model boundary and \
    limitations: only ring degree d uses unary encUnary, while party count n is derived from mask \
    list length, r stays binary via the r = 0 or d < r or P.q0 = 0 guard, and all moduli, scale \
    η, gadget parameters, offsets, keys, diagonals, ciphertexts, and smudging noise lists remain \
    binary. All 6 computableInPolyTime_* theorems are unconditional. mkMatMulResidues_eq and \
    mkMatMulCombineResidues_eq hold unconditionally for all n, m, r, η, P, ℓ, and \
    hr : r * r = 2 ^ m / 2 (with P : LeveledParams m carrying P.q_pos). Agreement guards: \
    mkSparseDiagLinearResidues_eq assumes \
    S.Nonempty → 0 < q, S.Nonempty → 1 < q → offsets.Nodup, and \
    m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S. \
    mkSparseDiagLinearRescaleResidues_eq assumes S.Nonempty → 1 < q → 1 < q' → offsets.Nodup and \
    m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S. \
    mkSparseDiagLinearCombineResidues_eq assumes (S.Nonempty ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q, \
    S.Nonempty → 1 < q → offsets.Nodup, and \
    m ≠ 0 → q ≠ 1 → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S. \
    mkSparseDiagLinearRescaleCombineResidues_eq assumes (n ≠ 0 ∧ η ≠ 0) → 0 < q', \
    S.Nonempty → 1 < q → 1 < q' → offsets.Nodup, and \
    m ≠ 0 → 1 < q → 1 < q' → ∀ k, k ∈ offsets ↔ ∃ hk : k < 2 ^ m / 2, ⟨k, hk⟩ ∈ S. \
    No noise bounds, no canonical-embedding error bounds, no PMF smudging simulation, and no \
    computational RLWE security are proved in this native module."

end
