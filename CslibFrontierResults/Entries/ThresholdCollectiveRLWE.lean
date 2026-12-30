/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CollectiveEvalKeys
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CollectiveRKG
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ThresholdFHE

/-!
# Collected results: additive `n`-of-`n` collective threshold RLWE protocols
-/

section
open Cslib.Crypto.RLWE.PublicKey

register_result "threshold-collective-pk-rlwe" where
  title := "Static-passive additive n-of-n collective RLWE public-key encryption, \
    fresh decryption, and 1-round PCKS/CKS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    collectivePKWord_eq,
    computableInPolyTime_collectivePKWord,
    passiveCollective_indCPAOn_of_decisionModuleLWEWith,
    collective_bgv_decrypt_eq,
    collective_bfv_decrypt_eq,
    collective_ckks_decrypt_error_le,
    collectivePCKSResidues_eq,
    computableInPolyTime_collectivePCKSResidues,
    collectiveCKSResidues_eq,
    computableInPolyTime_collectiveCKSResidues
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty or external source-endpoint coverage. \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, \
    CheonKimKimSong2017, FanVercauteren2012, and LyubashevskyPeikertRegev2010 are cited in the \
    defining module as background context only). \
    Covers additive n-of-n collective RLWE public-key encryption (n = m κ + 1 with one honest \
    party and m κ static-passive corruptions, including m κ = 0) built on \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveNative.lean: fail-closed \
    collectivePKWord delegating to \
    collectivePKResidues, IND-CPA security from DecisionModuleLWEWith, fresh 1-round threshold \
    BGV/BFV/CKKS decryption, and end-to-end 1-round PCKS and CKS evaluators \
    (collectivePCKSResidues, collectiveCKSResidues) with semantic equivalences and uniform \
    polynomial-time witnesses. Does not cover t-of-n Shamir access structures, active malicious \
    zero-knowledge proofs, adaptive corruption, or IND-CPA^D partial-decryption oracles."

register_result "threshold-collective-rtg-rlwe" where
  title := "Static-passive additive n-of-n 1-round collective RLWE automorphism key generation \
    and security-necessity breaks"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    collectiveAutKeyWord_eq,
    computableInPolyTime_collectiveAutKeyWord,
    passiveCollectiveWithAut_indCPAOn_of_keyIndistinguishable,
    collective_aut_bgv_decrypt_eq,
    not_indCPAOn_fullCoalition,
    rogueKey_advantage_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty or external source-endpoint coverage. \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, \
    FanVercauteren2012, GentryHaleviSmart2012, and LyubashevskyPeikertRegev2010 are cited in \
    the defining module as background context only). \
    Covers 1-round collective Galois automorphism key generation (collectiveAutKeyWord, \
    passiveCollectiveKeyGenWithAut) delegating to collectiveAutKeyShareResidues and \
    collectiveAutKeyResidues in \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveNative.lean, conditional \
    IND-CPA \
    composition assuming single-party (autk_h, pk_h) pseudorandomness directly, 1-round threshold \
    BGV automorphism decryption, and exact Adv = 1 full-coalition and rushing rogue-key necessity \
    breaks. Does not prove automorphism-key pseudorandomness from circular/KDM assumptions, nor \
    cover t-of-n Shamir access structures, adaptive corruption, or IND-CPA^D oracles."

register_result "threshold-collective-rkg-rlwe" where
  title := "Static-passive additive n-of-n 2-round collective RLWE relinearization key generation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    sumKSKWord_eq,
    computableInPolyTime_sumKSKWord,
    collectiveRKGWord_eq,
    computableInPolyTime_collectiveRKGWord,
    passiveCollectiveWithRKG_indCPAOn_of_keyIndistinguishable,
    collective_rkg_bgv_mul_decrypt_eq
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty or external source-endpoint coverage. \
    AsharovJainLopezAltTromerVaikuntanathanWichs2012, \
    BonehGennaroGoldfederJainKimRasmussenSahai2018, BrakerskiGentryVaikuntanathan2014, \
    FanVercauteren2012, and LyubashevskyPeikertRegev2010 are cited in the defining module as \
    background context only). \
    Covers 2-round collective relinearization key generation (sumKSKWord, collectiveRKGWord, \
    passiveCollectiveKeyGenWithRKG) delegating to sumKeySwitchKeysResidues, \
    rkgRound1ShareResidues, and rkgRound2ShareResidues in \
    CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/CollectiveNative.lean, \
    conditional IND-CPA composition assuming indistinguishability against idealRKGView directly, \
    and 1-round threshold BGV multiplication decryption. Does not prove circular/KDM security, \
    active malicious zero-knowledge proofs, t-of-n Shamir access structures, adaptive corruption, \
    or IND-CPA^D oracles."

end
