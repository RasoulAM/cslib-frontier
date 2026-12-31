/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.MultiKey

/-!
# Collected results: non-interactive multi-key RLWE PKE and native BGV evaluation

Result registry entry for the static-passive `(n - 1)`-corruption `IND-CPA` non-interactive
multi-key RLWE public-key encryption scheme, its 1-round smudged BGV/BFV/CKKS decryption
correctness/error bounds, and its end-to-end uniform polynomial-time native multi-key BGV
evaluation pipeline in `CslibFrontier/Crypto/Computational/RLWE/PublicKey/MultiKey.lean`
(consuming `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean`).
-/

register_result "multikey-rlwe-pke-and-native-bgv-eval" where
  title := "Non-interactive multi-key RLWE PKE achieves static-passive IND-CPA from Module-LWE \
    with 1-round smudged decryption and polynomial-time native BGV evaluation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.RLWE.PublicKey.passiveMK_indCPA_of_decisionModuleLWEWith,
    Cslib.Crypto.RLWE.PublicKey.mk_indCPAOn_of_decisionModuleLWEWith,
    Cslib.Crypto.RLWE.PublicKey.mkFresh_bgv_decrypt_eq,
    Cslib.Crypto.RLWE.PublicKey.mkFresh_bfv_decrypt_eq,
    Cslib.Crypto.RLWE.PublicKey.mkFresh_ckks_decrypt_error_le,
    Cslib.Crypto.RLWE.PublicKey.mkBGVEvalPipelineResidues_eq,
    Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_mkBGVEvalPipelineResidues
  ]
  review := .recorded
  scope := "Combines non-interactive (m κ + 1)-party multi-key RLWE public-key encryption \
    (independent PublicKey.Family.keyGen pairs with no CRS or key-aggregation round, arity-\
    validated mkEncrypt returning encMKCtResidues words sharing MultiKey.Native's wire layout) \
    with fresh-ciphertext 1-round smudged multi-key BGV, BFV, and CKKS decryption and an \
    end-to-end native multi-key BGV evaluation pipeline (mkBGVEvalPipelineResidues on arbitrary \
    MKCiphertext inputs including mkFreshEncrypt ciphertexts, composing mkBGVMulResidues, \
    mkTensorMulResidues, mkRelinResidues, mkMulConstResidues, mkOfSingleResidues, and \
    mkAddResidues). Static-passive (n - 1)-corruption IND-CPA and all-honest INDCPAOn assume \
    rank-one one-sample and two-sample DecisionModuleLWEWith, Nat.Coprime (F.η κ) (F.q κ), and \
    uniform strict-PPT samplers. Native pipeline agreement holds for d ≠ 0 → 0 < q (including \
    d = 0, q = 0 collapse), and uniform polynomial-time computability encodes d and n in unary \
    (encUnary) with q, b, ℓ, i, keys, CRS vectors, plaintext polynomials, and ciphertexts in \
    binary. Does not include malicious-key zero-knowledge proofs, adaptive corruption, circular \
    security, partial-decryption oracles, or IND-CPA^D security."
