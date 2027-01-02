/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BootstrapNative

/-!
# Collected results: native residue arithmetic for one-round multi-key RLWE bootstrapping
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-bootstrap-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic for one-round multi-key \
    RLWE and BFV bootstrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mkRefreshShare0Residues_eq,
    computableInPolyTime_mkRefreshShare0Residues,
    mkRefreshCombineResidues_eq,
    computableInPolyTime_mkRefreshCombineResidues,
    mkBfvRefreshShare0Residues_eq,
    computableInPolyTime_mkBfvRefreshShare0Residues,
    mkBfvRefreshCombineResidues_eq,
    computableInPolyTime_mkBfvRefreshCombineResidues,
    mkRefreshRoundResidues_eq,
    computableInPolyTime_mkRefreshRoundResidues,
    mkBfvRefreshRoundResidues_eq,
    computableInPolyTime_mkBfvRefreshRoundResidues,
    mkRefreshBGVDecryptResidues_eq,
    computableInPolyTime_mkRefreshBGVDecryptResidues,
    mkBfvRefreshDecryptResidues_eq,
    computableInPolyTime_mkBfvRefreshDecryptResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, \
    CheonKimKimSong2017, and FanVercauteren2012 are cited in the defining module as background \
    context only). Covers CslibFrontier/Crypto/Computational/RLWE/MultiKey/BootstrapNative.lean \
    (reusing CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean, \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BootstrapNative.lean, \
    CslibFrontier/Crypto/Computational/RLWE/BGV/Native.lean, and \
    CslibFrontier/Crypto/Computational/RLWE/BFV/Native.lean). Provides native residue-list \
    realizations, semantic agreement theorems, and uniform @[fun_prop] ComputableInPolyTime \
    witnesses for one-round multi-key η-scaled RLWE and exact-modulus BFV collective \
    bootstrapping (q → Q) and two end-to-end refresh-and-decrypt pipelines (zipping per-party \
    inputs linearly via List.zip). Model boundary and limitations: only ring degree d uses unary \
    encUnary, while party counts are derived from list lengths and moduli t, q, Q, scale η, party \
    index i, keys, masks, smudging errors, and ciphertexts remain binary. All 8 \
    computableInPolyTime_* theorems are unconditional. Agreement guards: \
    mkRefreshShare0Residues_eq and mkBfvRefreshShare0Residues_eq assume d ≠ 0 → 0 < q. \
    mkRefreshCombineResidues_eq assumes d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q and \
    d ≠ 0 → (1 < n ∨ (n = 1 ∧ q ≠ 1) ∨ 2 < q) → 0 < Q. mkBfvRefreshCombineResidues_eq assumes \
    d ≠ 0 → 1 < n → 0 < Q (all t, q). mkRefreshRoundResidues_eq assumes \
    d ≠ 0 → 1 < Q → (n ≠ 0 ∨ 2 < Q) → 0 < q and d ≠ 0 → (n ≠ 0 ∨ 2 < q) → 0 < Q. \
    mkBfvRefreshRoundResidues_eq assumes d ≠ 0 → n ≠ 0 → 0 < Q (all t, q). \
    mkRefreshBGVDecryptResidues_eq assumes \
    d ≠ 0 → t ≠ 1 → 1 < Q → (n ≠ 0 ∨ (2 < Q ∧ 2 < t)) → 0 < q and \
    d ≠ 0 → t ≠ 1 → (n ≠ 0 ∨ 2 < q ∨ 2 < t) → 0 < Q. mkBfvRefreshDecryptResidues_eq has no modulus \
    guards. No noise bounds, no PMF smudging simulation, no computational RLWE security, no \
    malicious-share proofs, and no key generation are modeled."

end
