/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap

/-!
# Collected results: Salted random-oracle deterministic authenticated key wrapping
-/

register_result "airom-salted-keywrap-int-ctxt" where
  title := "BF-ROM and AI-ROM INT-CTXT security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_intCtxt_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_intCtxt_le_two,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_intCtxt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedKeyUnwrap_wrap,
    Cslib.Crypto.AIROM.saltedKeyWrap_eq_of_unwrap_eq_some,
    Cslib.Crypto.AIROM.saltedKeyWrap_injective
  ]
  review := .recorded
  scope := "Library-original specialization of SaltedSIV to single-BitString-kLen random-oracle \
    deterministic SIV key wrapping (AD = Unit, ivLen = msgLen = kLen; classical SIV deterministic \
    authenticated encryption background: Rogaway-Shrimpton 2006 / RFC 5297). Proves correctness, \
    tidiness, injectivity, the unconditional BF-ROM INT-CTXT bound \
    P / (|Salt| * |K|) + (qw + 1) * T / |K| + 1 / 2 ^ kLen, AI-ROM lifts (unconditional in \
    slack), and asymptotic Negligible authenticity needing only S lam * 2 ^ lam <= \
    |Salt lam| * |K lam|, 2 ^ lam <= |K lam|, and lam <= kLen lam."

register_result "airom-salted-keywrap-ind-cpa" where
  title := "BF-ROM and AI-ROM IND$-CPA security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCpa_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCpa_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCpa
  ]
  review := .recorded
  scope := "Library-original wrap-only real-vs-random indistinguishability (IND$-CPA on distinct \
    inputs, qu = 0) for single-BitString-kLen salted SIV key wrapping (classical SIV background: \
    Rogaway-Shrimpton 2006 / RFC 5297), derived from SaltedSIV.MRAE via a private oracle \
    projection bridge. Proves P / (|Salt| * |K|) + (qw + 1) * T / |K| + \
    qw * (qw - 1) / (2 * 2 ^ kLen) for all P, qw, T, AI-ROM lift, and asymptotic Negligible \
    security under S lam * 2 ^ lam <= |Salt lam| * |K lam| without a polynomial bound on S."

register_result "airom-salted-keywrap-ind-cca" where
  title := "BF-ROM and AI-ROM IND-CCA security of salted deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKeyWrap_indCca_le,
    Cslib.Crypto.AIROM.airom_saltedKeyWrap_indCca_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedKeyWrap_indCca
  ]
  review := .recorded
  scope := "Library-original adaptive IND-CCA (nonce-free DAE) security for single-BitString-kLen \
    salted SIV key wrapping (classical SIV background: Rogaway-Shrimpton 2006 / RFC 5297), \
    derived from SaltedSIV.MRAE via a private oracle projection bridge. Proves \
    P / (|Salt| * |K|) + (qw + qu + 1) * T / |K| + qw * (qw - 1) / (2 * 2 ^ kLen) + \
    qu / 2 ^ kLen for all P, qw, qu, T, AI-ROM lift, and asymptotic Negligible security under \
    S lam * 2 ^ lam <= |Salt lam| * |K lam| without a polynomial bound on S."

register_result "airom-salted-keywrap-separation" where
  title := "Salted vs. unsalted AI-ROM separation for deterministic SIV key wrapping"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedKeyWrap_intCtxt_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedKeyWrap_indCpa_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedKeyWrap_indCca_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_keyWrap_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.unsaltedKeyWrapIntCtxtAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.unsaltedKeyWrapCcaAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.unsaltedKeyWrapCpaAdversary_isQueryBounded
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversaries break unsalted (Salt = Unit) SIV key wrapping \
    in INT-CTXT (qw = 1, 2 * kLen * 2 ^ kLen <= S), IND-CCA (qw = 1, qu = 1, zero ideal false \
    positives, 2 * kLen * 2 ^ kLen <= S), and wrap-only IND$-CPA (qw = 1, kLen * 2 ^ kLen <= S, \
    half the advice and wrap queries of the two-encryption SIV table attack). At K = BitString 3, \
    kLen = 5, S = 320, T = 0, unsalted reaches >= 1/2 while salted (Salt = BitString 30) stays \
    < 1/4 across all three notions."
