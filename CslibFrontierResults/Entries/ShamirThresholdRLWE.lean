/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ShamirPipelineNative
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ShamirThresholdFHE
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirNative

/-!
# Collected results: static-passive Shamir threshold RLWE PKE and native decryption pipelines
-/

section
open Cslib.Crypto.RLWE.PublicKey

register_result "shamir-threshold-rlwe" where
  title := "Static-passive (k + 1)-of-n Shamir threshold RLWE public-key encryption with \
    IND-CPA on valid messages from DecisionModuleLWEWith and exact (k + 1)-corruption break"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    shamirShareWord_eq,
    computableInPolyTime_shamirShareWord,
    eval_passiveShamirKeyGen,
    isPPTOn_passiveShamirKeyGen,
    closeTo_shamirCorruptView_uniform,
    passiveShamir_indCPAOn_of_decisionModuleLWEWith,
    shamir_bfv_decrypt_encryptDet,
    shamir_bgv_decrypt_encryptDet,
    shamir_ckks_decrypt_encryptDet_error_le,
    lagrangeWeightMod_eq,
    reconstructShamirWord_eq,
    computableInPolyTime_reconstructShamirWord,
    isPPT_shamirCorruptAdversary,
    advantage_shamirCorruptAdversary_eq_one,
    not_indCPAOn_passiveShamir_of_corrupt_gt_threshold
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    Shamir1979, Shoup2000Threshold, LyubashevskyPeikertRegev2010, \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, FanVercauteren2012, \
    BrakerskiGentryVaikuntanathan2014, and CheonKimKimSong2017 are cited in the defining module \
    as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/PublicKey/ShamirThresholdFHE.lean. Provides \
    static-passive (k + 1)-of-n Shamir threshold RLWE public-key encryption over prime F.q κ with \
    duplicate-free corrupt index list C κ satisfying ∀ i ∈ C κ, i + 1 < F.q κ and \
    (C κ).length ≤ k κ (for security) or k κ + 1 ≤ (C κ).length (for the exact break). \
    Corrupt-share statistical uniformity within 1 / 2 ^ κ holds for passiveShamirKeyGen (which \
    returns full sk alongside (corr, pk)). Encryption.INDCPAOn F.validMessages assumes \
    Nat.Coprime (F.η κ) (F.q κ), rank-1 1- and 2-sample DecisionModuleLWEWith on caller-supplied \
    Family sampler laws, and IsPPTOn encryption samplers with polynomial-time unary d and binary \
    q, η, C. Fresh BFV and BGV threshold decryption assume k < n < q, [NeZero t], \
    Nat.Coprime (n!) t, k + 1 ≤ S.card, and the pkNoiseBound modulus inequality. Fresh CKKS \
    threshold decryption assumes k < n < q, 0 < Δ, k + 1 ≤ S.card, and the hnowrap bound with \
    d ≠ 0. The Adv = 1 \
    break assumes prime F.q κ, 1 ≤ F.d κ, and (when (F.η κ : ZMod (F.q κ)) ≠ 0) bounded sampler \
    supports with 4 * (F.η κ * pkNoiseBound) + 2 < F.q κ (for all κ in \
    not_indCPAOn_passiveShamir_of_corrupt_gt_threshold). Model boundary and limitations: no \
    distributed key generation, no malicious-share proofs, no adaptive corruptions, no \
    circular-security assumptions, and no partial-decryption oracle (IND-CPA^D) are modeled."

end

section
open Cslib.Crypto.RLWE.PublicKey

register_result "shamir-threshold-pipeline-native" where
  title := "End-to-end native Shamir threshold RLWE combine and BFV/BGV decryption pipelines"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    shamirCombinePipelineResidues_eq,
    computableInPolyTime_shamirCombinePipelineResidues,
    shamirBfvDecryptPipelineResidues_eq,
    computableInPolyTime_shamirBfvDecryptPipelineResidues,
    shamirBfvDecryptPipelineResidues_correct,
    shamirBgvDecryptPipelineResidues_eq,
    computableInPolyTime_shamirBgvDecryptPipelineResidues,
    shamirBgvDecryptPipelineResidues_correct
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    Shamir1979, Shoup2000Threshold, LyubashevskyPeikertRegev2010, \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, FanVercauteren2012, and \
    BrakerskiGentryVaikuntanathan2014 are cited in the defining module as background context \
    only). Covers CslibFrontier/Crypto/Computational/RLWE/PublicKey/ShamirPipelineNative.lean \
    (composing shamir-threshold-native with PublicKey.mulAddRes, PublicKey.encryptDetResidues, and \
    PublicKey.shamirShareWord via linear List.zip). Provides exact semantic agreement, uniform \
    @[fun_prop] polynomial-time witnesses, and end-to-end correctness for arbitrary (possibly \
    composite) ciphertext moduli q via integer-Lagrange reconstruction of shamirShareWord, \
    BFV.decrypt_correct_int, and BGV.decrypt_of_phase. Model boundary and \
    limitations: only ring degree d, threshold k, and party count n use unary encUnary while \
    moduli t, q, scale, coalition indices (via min i n), keys, randomness, smudging errors, and \
    ciphertexts remain binary. The three computableInPolyTime_* theorems are unconditional. The \
    three _eq theorems assume [Fact q.Prime], k < n, and n < q (plus Nat.Coprime (n!) t for BFV \
    and BGV, coalition guards gated on d ≠ 0 → 1 < t for BFV, and [NeZero t] for BGV since \
    ZMod.val loses signs on ZMod 0 = ℤ). Both _correct theorems hold for every ciphertext modulus \
    q (no primality assumption), assume [NeZero t] (t = 0 collapses BFV.delta q 0 = q / 0 = 0 in \
    BFV and sets t / 2 = 0 over unbounded ZMod 0 = ℤ in BGV), d ≠ 0 → Nat.Coprime (n!) t, \
    k + 1 ≤ S.card, and the pkNoiseBound modulus inequality, and gate hnodup/hbound on \
    d ≠ 0 → t ≠ 1 only. \
    In the three _eq theorems, coalition guards require S.Nonempty for hnodup/hbound where \
    non-degenerate. No distributed \
    key generation, no malicious-share proofs, no adaptive corruptions, and no partial-decryption \
    oracle (IND-CPA^D) are modeled."

end

section
open Cslib.Crypto.RLWE.ThresholdFHE

register_result "shamir-threshold-native" where
  title := "Full-input uniform polynomial-time native residue arithmetic for (k + 1)-of-n Shamir \
    threshold BFV and BGV decryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    shamirPartialResidues_eq,
    computableInPolyTime_shamirPartialResidues,
    shamirPartialsZip_eq,
    computableInPolyTime_shamirPartialsZip,
    shamirCombineResidues_eq,
    computableInPolyTime_shamirCombineResidues,
    shamirBfvDecryptResidues_eq,
    computableInPolyTime_shamirBfvDecryptResidues,
    shamirBgvDecryptResidues_eq,
    computableInPolyTime_shamirBgvDecryptResidues
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := [], background references \
    Shamir1979, Shoup2000Threshold, AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, and \
    FanVercauteren2012 are cited in the defining module as background context only). Covers \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirNative.lean (reusing \
    CslibFrontier/Crypto/Computational/ThresholdRSA/Lagrange.lean for lagrangeIntList_eq and \
    computableInPolyTime_lagrangeIntList, and \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/DecryptNative.lean for \
    partialScaledResidues and combineResidues). Provides native residue-list realizations, \
    semantic agreement theorems, and uniform @[fun_prop] ComputableInPolyTime witnesses for \
    n!-scaled partial decryption, linear partial-share zipping, integer-Lagrange combination, and \
    BFV/BGV final decryption. Model boundary and limitations: only ring degree d and party count n \
    use unary encUnary while moduli t, q, scale, coalition indices (via min i n), polynomials, \
    shares, and ciphertexts remain binary. shamirBfvDecryptResidues_eq has no modulus guard (given \
    Nat.Coprime (n!) t and coalition guards gated on d ≠ 0, 1 < t, 1 < q, and S.Nonempty for \
    hnodup/hbound), while shamirPartialResidues_eq requires \
    d ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q, shamirPartialsZip_eq requires \
    d ≠ 0 → n ≠ 0 → (1 < d ∨ scale ≠ 0) → 0 < q, shamirCombineResidues_eq requires \
    d ≠ 0 → S.Nonempty → 0 < q (with q ≠ 1 on hS and 1 < q, S.Nonempty on hnodup/hbound), and \
    shamirBgvDecryptResidues_eq requires Nat.Coprime (n!) t and \
    d ≠ 0 → t ≠ 1 → (S.Nonempty ∨ 2 < t) → 0 < q (with q ≠ 1 on hS and 1 < q, S.Nonempty on \
    hnodup/hbound). No distributed key generation, no malicious-\
    share proofs, and no adaptive corruptions are modeled."

end
