/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption

/-!
# Collected results: Salted dual-DH random-oracle signcryption in BF-ROM and AI-ROM
-/

register_result "airom-salted-signcryption-scheme" where
  title := "Correctness, receiver deniability, and direction separation of salted dual-DH \
    signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedUnsigncrypt_signcrypt,
    Cslib.Crypto.AIROM.saltedSigncryptAsReceiver_eq_signcrypt,
    Cslib.Crypto.AIROM.signcryptDomain_direction_ne
  ]
  review := .recorded
  scope := "Library-original formalization of asymmetric, sender-receiver identity-bound dual-DH \
    salted random-oracle Encrypt-then-MAC signcryption over a ZMod q-module G with base g in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Defs. Establishes exact decryption \
    correctness, exact receiver deniability (honest-model boundary: receiver can locally forge \
    ciphertexts using skR and pkS), and sender-receiver direction separation."

register_result "airom-salted-signcryption-outsider" where
  title := "BF-ROM outsider INT-CTXT, IND$-CPA, IND-CCA, and IND$-CCA bounds for salted \
    dual-DH signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_signcrypt_intCtxt_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_intCtxt_le_cdh,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCpa_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCpa_le_cdh,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCca_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCca_le_cdh,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCcaUniform_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_indCcaUniform_le_cdh
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_signcrypt_ccaIdeal_eq_uniform_of_bijective
  ]
  review := .recorded
  scope := "Library-original unconditional P >= 0 BF-ROM security bounds against adaptive outsider \
    adversaries knowing (salt, pkS, pkR) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Outsider. Reduces INT-CTXT, IND$-CPA, \
    IND-CCA, and uniform-ciphertext IND$-CCA to the explicit trapdoor-free OracleComp.traceHandler \
    static-CDH solvers signcryptIntCtxtCdhSolver and signcryptCcaCdhSolver under injectivity (and \
    bijectivity for uniform ciphertexts) of x |-> x * g."

register_result "airom-salted-signcryption-insider" where
  title := "BF-ROM insider-sender forward-secret confidentiality of salted dual-DH signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderRealIdeal_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderRealIdeal_le_cdh,
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderUniform_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderLR_le_hit,
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderLR_le_cdh
  ]
  corollaries := [
    Cslib.Crypto.AIROM.bfrom_signcrypt_insiderIdeal_eq_uniform_of_bijective
  ]
  review := .recorded
  scope := "Library-original unconditional P >= 0 BF-ROM confidentiality bounds against an \
    insider-sender adversary given the corrupted sender secret skS in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Insider. Planting the single-challenge \
    ephemeral-DH slice via signcryptChallEmb yields exact blind equivalence and reduces both \
    real-vs-ideal IND$-CPA and left-vs-right IND-CPA (charging presampled triples once) to the \
    explicit trapdoor-free ephemeral-CDH solver signcryptInsiderCdhSolver."

register_result "airom-salted-signcryption-airom" where
  title := "Pure-ROM corollaries, concrete AI-ROM reduction steps, and zero-query bounds for \
    salted dual-DH signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_signcrypt_intCtxt_le_of_cdh_le,
    Cslib.Crypto.AIROM.airom_signcrypt_indCpa_le_of_cdh_le,
    Cslib.Crypto.AIROM.airom_signcrypt_indCca_le_of_cdh_le,
    Cslib.Crypto.AIROM.airom_signcrypt_insiderRealIdeal_le_of_cdh_le,
    Cslib.Crypto.AIROM.airom_signcrypt_insiderLR_le_of_cdh_le,
    Cslib.Crypto.AIROM.airom_signcrypt_intCtxt_zeroQuery_le,
    Cslib.Crypto.AIROM.airom_signcrypt_indCca_zeroQuery_le,
    Cslib.Crypto.AIROM.airom_signcrypt_insiderLR_zeroQuery_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.rom_signcrypt_intCtxt_le_cdh,
    Cslib.Crypto.AIROM.rom_signcrypt_indCpa_le_cdh,
    Cslib.Crypto.AIROM.rom_signcrypt_indCca_le_cdh,
    Cslib.Crypto.AIROM.rom_signcrypt_insiderRealIdeal_le_cdh,
    Cslib.Crypto.AIROM.rom_signcrypt_insiderLR_le_cdh
  ]
  review := .recorded
  scope := "Library-original junk-free S = 0 pure-ROM corollaries, concrete AI-ROM presampling \
    reduction steps (requiring 1 <= P and 0 < slack, conditioning on explicit BF-ROM CDH bounds \
    for computationally unbounded AIROMAdversary without an efficiency certificate), and \
    unconditional T = 0 balanced square-root bounds via SaltedSlice in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.AIROM."

register_result "airom-salted-signcryption-asymptotic" where
  title := "Asymptotic AI-ROM reduction steps for salted dual-DH signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.negligible_airom_signcrypt_intCtxt_of_cdh_le,
    Cslib.Crypto.AIROM.negligible_airom_signcrypt_indCca_of_cdh_le,
    Cslib.Crypto.AIROM.negligible_airom_signcrypt_insiderLR_of_cdh_le
  ]
  review := .recorded
  scope := "Library-original asymptotic Negligible AI-ROM reduction steps (not standalone \
    computational theorems; conditioning on explicit BF-ROM CDH hypotheses) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Asymptotic."

register_result "airom-salted-signcryption-separation" where
  title := "Salted vs. unsalted AI-ROM separation for dual-DH signcryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedSigncrypt_intCtxt_eq_one,
    Cslib.Crypto.AIROM.advantage_unsaltedSigncrypt_indCca_eq_one,
    Cslib.Crypto.AIROM.advantage_unsaltedSigncrypt_insiderLR_eq_one,
    Cslib.Crypto.AIROM.salted_vs_unsalted_signcrypt_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedSigncryptForgeAdversary,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedSigncryptInsiderAdversary
  ]
  review := .recorded
  scope := "Library-original unsalted preprocessing breaks and concrete separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption. For Salt = Unit, zero-RO-query \
    preprocessing adversaries break outsider INT-CTXT, outsider IND-CCA (S >= |G|^2 * n), and \
    insider-sender left-vs-right IND-CPA (S >= |G|^3) with exact probability / advantage 1. On \
    G = ZMod 5, n = 4, S = 125, qOps = 1, T = 0, salted_vs_unsalted_signcrypt_separation contrasts \
    these exact breaks against Salt = BitString 20 where every (125, 0)-AI-ROM adversary achieves \
    probability / advantage strictly below 1 / 4 across all three security notions."
