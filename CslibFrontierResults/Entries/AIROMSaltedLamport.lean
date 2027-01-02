/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedLamport

/-!
# Collected results: Salted random-oracle Lamport one-time signatures in BF-ROM and AI-ROM
-/

register_result "airom-salted-lamport-defs" where
  title := "Salted random-oracle Lamport one-time signature definitions and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedLamport.lamportVerify_sign,
    Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_lamportPkM,
    Cslib.Crypto.AIROM.SaltedLamport.run_lamportPkM,
    Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_lamportVerifyM,
    Cslib.Crypto.AIROM.SaltedLamport.run_lamportVerifyM,
    Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_saltedLamportExp,
    Cslib.Crypto.AIROM.SaltedLamport.run_saltedLamportBody
  ]
  review := .recorded
  scope := "Original formalization defining salted random-oracle Lamport one-time signatures over \
    H : Salt x (Fin L x Bool) x K -> R with pk (i, b) = H (a, (i, b), sk (i, b)), \
    sig i = sk (i, m i), and verification checking all L bit coordinates without recursive \
    Fin.cons. Defines the adaptive 1-signing-query EUF-1-CMA experiment saltedLamportExp and its \
    AI-ROM game saltedLamportGame with exact query bound 2 * T + 3 * L valid for all L, T : Nat."

register_result "airom-salted-lamport-bfrom" where
  title := "Unconditional BF-ROM EUF-1-CMA bound for salted Lamport signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedLamport.bfrom_saltedLamport_le
  ]
  review := .recorded
  scope := "Original unconditional information-theoretic BF-ROM EUF-1-CMA proof for salted \
    random-oracle Lamport one-time signatures. For L >= 1, bfrom_saltedLamport_le proves \
    P / (|Salt| * |K|) + P / (|Salt| * |R|) + (2 * T + 1) / |K| + (2 * T + 1) / |R| against any \
    P-bit-fixing oracle (and <= 1 at L = 0) by resampling unfixed public-key entries with \
    BitFixingOracle.toPMF_bind_bind_extend, bounding key-recovery hits with \
    OracleComp.latchHandler, and bounding blind preimage hits via cylinderAcc."

register_result "airom-salted-lamport-airom" where
  title := "Unconditional AI-ROM and asymptotic EUF-1-CMA security for salted Lamport signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le,
    Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_two,
    Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_sqrt,
    Cslib.Crypto.AIROM.SaltedLamport.airom_saltedLamport_le_of_advice_zero,
    Cslib.Crypto.AIROM.SaltedLamport.negligible_airom_saltedLamport
  ]
  review := .recorded
  scope := "Lifts bfrom_saltedLamport_le through airom_to_bfrom_search_of_le and \
    airom_sqrt_of_two_mul_le to concrete (S, T)-AI-ROM EUF-1-CMA bounds requiring hP : 1 <= P \
    whenever / P appears, a junk-free pure-ROM S = 0 corollary without P or slack, and an \
    asymptotic Negligible theorem without a redundant |Salt| lower bound."

register_result "airom-salted-lamport-separation" where
  title := "Unsalted Lamport preprocessing break and salted-vs-unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedLamport.isQueryBounded_unsaltedLamportAdversary,
    Cslib.Crypto.AIROM.SaltedLamport.succProbability_unsaltedLamport_eq_one,
    Cslib.Crypto.AIROM.SaltedLamport.salted_vs_unsalted_lamport_separation
  ]
  review := .recorded
  scope := "Original zero-RO-query, 1-signing-query preprocessing adversary against unsalted \
    (Salt = Unit) Lamport signatures achieving exact forgery probability 1 whenever 0 < L and \
    |R -> R| <= 2 ^ S, combined with airom_saltedLamport_le_two to give a concrete separation \
    (= 1 unsalted, >= 1/2, vs < 1/4 salted at L = 1, K = R = BitString 5, Salt = BitString 10, \
    S = 160, T = 0), plus closed non-vacuity and boundary examples (L = 0, P = 0, T = 0, T = 1, \
    S = 0)."
