/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.TFHEAutomorphic

/-!
# Collected results: Public-key IND-CPA and decryption-error games for automorphic TFHE
-/

section
open Cslib.Crypto.RLWE.PublicKey

register_result "public-key-tfhe-automorphic-keygen" where
  title := "Word-level PPT key generation, joint (epk, sk) semantics, and marginal laws for \
    automorphic and windowed-automorphic TFHE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_automorphicTFHEKeyGenWithEvalKeys,
    automorphicTFHEKeyGenWithEvalKeys_map_pk_sk,
    isPPTOn_automorphicTFHEKeyGenWithEvalKeys,
    eval_windowedAutomorphicTFHEKeyGenWithEvalKeys,
    windowedAutomorphicTFHEKeyGenWithEvalKeys_map_pk_sk,
    isPPTOn_windowedAutomorphicTFHEKeyGenWithEvalKeys
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, and background references cited in the defining module are context only, including \
    Lee et al., IACR ePrint 2022/198, and [ChillottiGamaGeorgievaIzabachene2016]). In \
    CslibFrontier/Crypto/Computational/RLWE/PublicKey/TFHEAutomorphic/KeyGen.lean, \
    automorphicTFHEKeyGenWithEvalKeys and windowedAutomorphicTFHEKeyGenWithEvalKeys sample \
    arbitrary integer LWE secrets (encList encIntBin), monomial RGSW bootstrapping keys, Galois \
    automorphism key-switching keys (with 5^(r + 1) reduced modulo 2 * d via powMod), \
    integer-secret LWE key-switching keys, and η = 1 RLWE public keys via Family.samplePKWord. \
    Uniform strict PPT witnesses take F.d, n, ℓ_g, ℓ_ak, ℓ_ks, and w in unary encUnary (so \
    d = 2 ^ m restricts m to logarithmic growth) and F.q, b_g, b_ak, b_ks, and s_in entries in \
    binary."

register_result "public-key-tfhe-automorphic" where
  title := "Public-key correctness, conditional IND-CPA with public evaluation keys, and PBS \
    decryption-error games for automorphic and windowed-automorphic TFHE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    tfhePK_autPBS_decode_correct,
    tfhePK_windowedAutPBS_decode_correct,
    automorphicTFHE_indCPAOn_of_evalKeyInd,
    windowedAutomorphicTFHE_indCPAOn_of_evalKeyInd,
    succProbability_automorphicTFHEPKPBSGame_le,
    succProbability_automorphicTFHEPKPBSGame_le_of_subgaussian,
    succProbability_automorphicTFHEPKPBSGame_eq_one,
    succProbability_windowedAutomorphicTFHEPKPBSGame_le,
    succProbability_windowedAutomorphicTFHEPKPBSGame_le_of_subgaussian,
    succProbability_windowedAutomorphicTFHEPKPBSGame_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, and background references cited in the defining module are context only, including \
    Lee et al., IACR ePrint 2022/198, and [ChillottiGamaGeorgievaIzabachene2016]). In \
    CslibFrontier/Crypto/Computational/RLWE/PublicKey/TFHEAutomorphic.lean, \
    tfhePK_autPBS_decode_correct and tfhePK_windowedAutPBS_decode_correct compose \
    tfhePKEncrypt_phase_and_noise_le with autPBS_correct and windowedAutPBS_correct (via the \
    n ≠ 0 → relaxation proved in this module) and ZMod.modulusSwitch_scale_add_val_eq \
    (for arbitrary integer LWE secrets s_in : Fin n → ℤ, with all non-structural \
    premises guarded by p ≠ 1 →, hm / hq_g / hq_ak additionally guarded by n ≠ 0 →, \
    two-key habk / he₅ / he_neg and windowed hw / hwbk / he_ak / he_neg additionally guarded by \
    n ≠ 0 → where unused). \
    The conditional IND-CPA theorems (for pre-extraction RLWE encryption \
    PublicKey.encryptWithAuxKey F) introduce no new named hardness assumption: they keep the \
    explicit circular/KDM ComputationallyIndistinguishable hypothesis (real evaluation keys paired \
    with a real rank-1 ModuleLWE sample vs independent uniform evaluation keys paired with the \
    same real rank-1 ModuleLWE sample) strictly separate from rank-1 one-sample \
    DecisionModuleLWEWith on the public key and rank-1 two-sample DecisionModuleLWEWith on \
    encryption. The public-key PBS decryption-error games share the sampled LWE key-switching key \
    between tfhePKEncrypt and autPBS / windowedAutPBS, proving eight-/nine-source tail union \
    bounds and unguarded-variance sub-Gaussian specializations (with hm / hq_g / hq_ak, two-key \
    hak / hsubAk, and windowed hw / hak / hneg / hsubAk / hsubNeg guarded by p ≠ 1 → n ≠ 0 →), \
    and exact = 1 half-modulus failure witnesses (for arbitrary integer LWE secrets \
    s_in : Fin n → ℤ, with hm / hq_g / hq_ak, two-key hak_supp, and windowed hw / hak_supp / \
    hneg_supp guarded by n ≠ 0 →) when \
    2 * 2 ^ m ∣ q, outMsg ≠ -outMsg, public-key encryption noise equals q / 2, and kskErrLaw is \
    supported on 0. Does not formalize IND-CPA^D security, word-level public-key encryption, or \
    variance-based blind-rotation bounds."

end
