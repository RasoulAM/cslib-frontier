/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.BootstrapNative

/-!
# Collected results: native residue arithmetic for one-round threshold RLWE bootstrapping
-/

section
open Cslib.Crypto.RLWE.ThresholdFHE

register_result "threshold-bootstrap-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic for additive and Shamir \
    one-round threshold RLWE bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    refreshShare0Residues_eq,
    computableInPolyTime_refreshShare0Residues,
    refreshCombineResidues_eq,
    computableInPolyTime_refreshCombineResidues,
    bfvRefreshShare0Residues_eq,
    computableInPolyTime_bfvRefreshShare0Residues,
    bfvRefreshCombineResidues_eq,
    computableInPolyTime_bfvRefreshCombineResidues,
    shamirRefreshShare0Residues_eq,
    computableInPolyTime_shamirRefreshShare0Residues,
    shamirRefreshShare1Residues_eq,
    computableInPolyTime_shamirRefreshShare1Residues,
    shamirRefreshCombineResidues_eq,
    computableInPolyTime_shamirRefreshCombineResidues,
    shamirBfvRefreshShare0Residues_eq,
    computableInPolyTime_shamirBfvRefreshShare0Residues,
    shamirBfvRefreshShare1Residues_eq,
    computableInPolyTime_shamirBfvRefreshShare1Residues,
    shamirBfvRefreshCombineResidues_eq,
    computableInPolyTime_shamirBfvRefreshCombineResidues,
    additiveRefreshDecryptResidues_eq,
    computableInPolyTime_additiveRefreshDecryptResidues,
    additiveBfvRefreshDecryptResidues_eq,
    computableInPolyTime_additiveBfvRefreshDecryptResidues,
    shamirRefreshDecryptResidues_eq,
    computableInPolyTime_shamirRefreshDecryptResidues,
    shamirBfvRefreshDecryptResidues_eq,
    computableInPolyTime_shamirBfvRefreshDecryptResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, \
    CheonKimKimSong2017, FanVercauteren2012, Shamir1979, and Shoup2000Threshold are cited in the \
    defining module as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BootstrapNative.lean (reusing \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirNative.lean, \
    CslibFrontier/Crypto/Computational/ThresholdRSA/Lagrange.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean). Provides native residue-list \
    realizations, semantic agreement theorems, and uniform @[fun_prop] ComputableInPolyTime \
    witnesses for additive n-of-n and Shamir (k + 1)-of-n one-round collective bootstrapping \
    (q → Q) and four end-to-end refresh-and-decrypt pipelines (zipping per-party shares linearly \
    via List.zip). Model boundary and limitations: only ring degree d uses unary encUnary in the \
    additive operations and only d and party count n use unary encUnary in the Shamir operations \
    while moduli t, q, Q, scale η, coalition indices (via min i n), keys, masks, smudging errors, \
    and ciphertexts remain binary. All 14 computableInPolyTime_* theorems are unconditional. \
    Agreement guards: share0 *_eq assume d ≠ 0 → 0 < q. Shamir share1 *_eq assume d ≠ 0 → 0 < Q. \
    refreshCombineResidues_eq assumes d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q and \
    d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q. \
    bfvRefreshCombineResidues_eq assumes d ≠ 0 → 1 < n → 0 < Q (all t, q). \
    shamirRefreshCombineResidues_eq assumes d ≠ 0 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q, \
    d ≠ 0 → (1 < S.card ∨ (S.card = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q, and coalition guards gated on \
    d ≠ 0 → Q ≠ 1 (with S.Nonempty on hnodup/hbound). \
    shamirBfvRefreshCombineResidues_eq assumes d ≠ 0 → 1 < S.card → 0 < Q (all t, q) and \
    coalition guards gated on d ≠ 0 → Q ≠ 1 (with S.Nonempty on hnodup/hbound). \
    additiveRefreshDecryptResidues_eq assumes d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q \
    and d ≠ 0 → t ≠ 1 → 0 < Q. additiveBfvRefreshDecryptResidues_eq has no modulus guards. \
    shamirRefreshDecryptResidues_eq assumes Nat.Coprime (n!) t, \
    d ≠ 0 → t ≠ 1 → 1 < Q → (S.Nonempty ∨ 2 < Q) → 0 < q, d ≠ 0 → t ≠ 1 → 0 < Q, and coalition \
    guards gated on d ≠ 0 → t ≠ 1 → 1 < Q (with S.Nonempty on hnodup/hbound). \
    shamirBfvRefreshDecryptResidues_eq assumes Nat.Coprime (n!) t and coalition guards gated on \
    d ≠ 0 → 1 < t → 1 < Q (with S.Nonempty on hnodup/hbound, no modulus guards). \
    No noise bounds, no PMF smudging simulation, no \
    distributed key generation, no malicious-share proofs, and no adaptive corruptions are \
    modeled."

end
