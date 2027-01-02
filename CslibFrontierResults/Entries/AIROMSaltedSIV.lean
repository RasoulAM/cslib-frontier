/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV

/-!
# Collected results: Salted deterministic SIV MRAE in BF-ROM and AI-ROM
-/

register_result "airom-salted-siv-defs" where
  title := "Salted deterministic SIV primitives, correctness, tidiness, and oracle experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSIV.sivDec_sivEnc,
    Cslib.Crypto.AIROM.SaltedSIV.sivEnc_eq_of_sivDec_eq_some,
    Cslib.Crypto.AIROM.SaltedSIV.sivNonceCipher_correct,
    Cslib.Crypto.AIROM.SaltedSIV.sivNonceCipher_tidy
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSIV.sivEnc_injective_msg,
    Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_sivEncM,
    Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_sivDecM,
    Cslib.Crypto.AIROM.SaltedSIV.run_sivEncM,
    Cslib.Crypto.AIROM.SaltedSIV.run_sivDecM,
    Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivIntCtxtExp,
    Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivMraeRealExp,
    Cslib.Crypto.AIROM.SaltedSIV.isQueryBounded_saltedSivMraeIdealExp
  ]
  review := .recorded
  scope := "Library-original definitions of salted deterministic Synthetic IV (SIV) in a \
    domain-separated random oracle model (iv = H(a, 0, k, ad, m), c = m + H(a, 1, k, iv)) using \
    BitString coordinatewise XOR and Cslib.Crypto.NonceCipher with trivial nonce space Unit. \
    Proves decryption correctness, tidiness, plaintext injectivity, two-query oracle execution \
    with run_* agreement, and adaptive INT-CTXT and MRAE (nonce-free DAE) experiment query bounds."

register_result "airom-salted-siv-intctxt" where
  title := "BF-ROM and AI-ROM INT-CTXT authenticity bounds for salted deterministic SIV"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivIntCtxt_le,
    Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le,
    Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivIntCtxt_le_two,
    Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivIntCtxt
  ]
  review := .recorded
  scope := "Library-original adaptive ciphertext-integrity (INT-CTXT) forgery upper bounds for \
    salted deterministic SIV in the (P, T)-BF-ROM and (S, T)-AI-ROM. Proves the unconditional \
    BF-ROM bound P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / 2 ^ ivLen (allowing duplicate \
    encryption queries, arbitrary IV collisions, and P = q = T = 0), lifts through \
    airom_to_bfrom_search_of_le for 1 <= P and arbitrary slack : R (plus the standard-regime \
    bound covering P = 0 when S = 0 and slack <= 0), and establishes asymptotic Negligible \
    authenticity under Filter.Eventually hypotheses allowing arbitrary advice S whenever \
    S n * 2 ^ n <= |Salt n| * |K n|, 2 ^ n <= |K n|, and n <= ivLen n."

register_result "airom-salted-siv-mrae" where
  title := "BF-ROM and AI-ROM MRAE (nonce-free DAE) bounds for salted deterministic SIV"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivMrae_le,
    Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivMrae_le,
    Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivMrae
  ]
  review := .recorded
  scope := "Library-original adaptive real-or-random misuse-resistant authenticated encryption \
    (MRAE / nonce-free DAE) security bounds for salted deterministic SIV in the (P, T)-BF-ROM and \
    (S, T)-AI-ROM, with qd = 0 specializing directly to encryption-only deterministic IND$-CPA. \
    Uses slice-planting, identical-until-bad decryption rejection, and lazy single-coordinate \
    conditioning to prove the unconditional BF-ROM bound \
    P / (|Salt| * |K|) + (qe + qd + 1) * T / |K| + qe * (qe - 1) / (2 * 2 ^ ivLen) + \
    qd / 2 ^ ivLen. Lifts through airom_to_bfrom_distinguish_of_le for 1 <= P and 0 <= slack, and \
    derives asymptotic Negligible corollaries under Filter.Eventually bounds S n * 2 ^ n <= \
    |Salt n| * |K n|, 2 ^ n <= |K n|, and n <= ivLen n (no polynomial bound on S; accepting \
    canonical Salt n = K n = BitString n and ivLen n = n even at S n = 2 ^ n)."

register_result "airom-salted-siv-separation" where
  title := "Unsalted SIV zero-RO-query attacks, salted separation witness, and sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSIV.succProbability_unsaltedSivForgeryAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSIV.advantage_unsaltedSivDaeAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSIV.salted_vs_unsalted_siv_separation,
    Cslib.Crypto.AIROM.SaltedSIV.succProbability_blindSivForgeryAdversary_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivForgeryAdversary_isQueryBounded,
    Cslib.Crypto.AIROM.SaltedSIV.unsaltedSivDaeAdversary_isQueryBounded
  ]
  review := .recorded
  scope := "Library-original zero-RO-query preprocessing attacks breaking both INT-CTXT (one \
    encryption query) and encryption-only deterministic IND$-CPA (two encryption queries, \
    qd = 0) of unsalted \
    (Salt = Unit) SIV whenever |IV -> (IV x M)| <= 2 ^ S, a concrete separation witness on \
    K = BitString 3, AD = Unit, ivLen = msgLen = 3, S = 48, T = 0 (>= 1/2 unsalted vs < 1/2 with \
    Salt = BitString 52 for both games), and an exact zero-query blind forgery sharpness witness \
    matching bfrom_saltedSivIntCtxt_le at P = q = T = 0 with equality 1 / 2 ^ ivLen."
