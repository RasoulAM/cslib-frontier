/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCommitment

/-!
# Collected results: salted random-oracle commitments in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-commitment" where
  title := "Salted random-oracle commitment hiding and binding in the BF-ROM and AI-ROM, with \
    an unsalted zero-query separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitHiding_ideal_le,
    Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitHiding_le,
    Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitHiding_ideal_le,
    Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitHiding_le,
    Cslib.Crypto.AIROM.SaltedCommitment.negligible_airom_saltedCommitHiding,
    Cslib.Crypto.AIROM.SaltedCommitment.succProbability_saltedCommitMsgBinding_le,
    Cslib.Crypto.AIROM.SaltedCommitment.bfrom_saltedCommitMsgBinding_le,
    Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitMsgBinding_le,
    Cslib.Crypto.AIROM.SaltedCommitment.airom_saltedCommitMsgBinding_le_two,
    Cslib.Crypto.AIROM.SaltedCommitment.negligible_airom_saltedCommitMsgBinding,
    Cslib.Crypto.AIROM.SaltedCommitment.advantage_unsaltedHidingAdversary_ge,
    Cslib.Crypto.AIROM.SaltedCommitment.salted_vs_unsalted_hiding_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitHidingExp,
    Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitIdealExp,
    Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_saltedCommitMsgBindingExp,
    Cslib.Crypto.AIROM.SaltedCommitment.isQueryBounded_unsaltedHidingAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of hiding and binding for the \
    salted random-oracle commitment Com(a, m, r) = H(a, (m, r)) in the BF-ROM and AI-ROM, built \
    on CslibFrontier.Crypto.Models.AIROM.Core and \
    CslibFrontier.Crypto.Models.AIROM.SaltedCollision. \
    For hiding, an adaptive two-stage adversary receives a uniform public salt a, picks challenge \
    messages (m0, m1) and private state st with at most T oracle queries, receives \
    c = H(a, (m_b, r)) for uniform r (or uniform c in the ideal experiment), and outputs a guess \
    with at most T further oracle queries. Proves output-size-independent BF-ROM bounds \
    P / (|Salt| * |Rnd|) + (2 * T) / |Rnd| (real-vs-random) and \
    P / (|Salt| * |Rnd|) + (3 * T) / |Rnd| (left-vs-right), lifts them to AI-ROM via \
    airom_to_bfrom_distinguish_of_le, and derives asymptotic Negligible hiding for polynomially \
    bounded per-stage queries T and any advice schedule S eventually satisfying \
    (S n + n + 1) * 2 ^ n <= |Salt n| * |Rnd n| and 2 ^ n <= |Rnd n| (even for 1-bit outputs), \
    so salting absorbs super-polynomial advice. Since \
    opening-binding ((m, r) != (m', r') with H(a, (m, r)) = H(a, (m', r'))) is directly \
    SaltedCollision on Salt x (M x Rnd), reduces message-binding (m != m') to SaltedCollision \
    by monotonicity and lifts BF-ROM, AI-ROM, and asymptotic Negligible bounds (for polynomially \
    bounded (S, T) with 2 ^ n <= |Salt n| and 2 ^ n <= |Out n| eventually). Finally, \
    proves that a zero-query preprocessing adversary storing \
    r |-> H((), (m0, r)) breaks unsalted (Salt = Unit) hiding with advantage at least \
    1 - |Rnd| / |Out| when |Rnd -> Out| <= 2 ^ S, with a concrete separation witness on M = Bool, \
    Rnd = BitString 1, Out = BitString 3, S = 6, T = 0 (>= 3 / 4 unsalted vs < 1 / 4 with \
    Salt = BitString 16)."
