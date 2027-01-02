/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig

/-!
# Collected results: Salted full-domain-hash blind signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-blind-sig-correctness" where
  title := "Correctness and query bounds for salted full-domain-hash blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSig.blindSigVerify_unblind_sign,
    Cslib.Crypto.AIROM.SaltedBlindSig.blindSigUnblind_sign_blind
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSig.isQueryBounded_blindSigExp,
    Cslib.Crypto.AIROM.SaltedBlindSig.isQueryBounded_blindSigInverter
  ]
  review := .recorded
  scope := "Library-original formalization of salted full-domain-hash blind signatures over an \
    abstract keyed homomorphic trapdoor bijection family f : PK -> MulEquiv G G on a finite \
    commutative group G: the user sends y = f pk r * H (a, m), the signer answers \
    (f pk).symm y, and the user unblinds s' * r^(-1), which always equals the deterministic \
    salted FDH signature (f pk).symm (H (a, m)) (blindSigUnblind_sign_blind) and always verifies \
    (blindSigVerify_unblind_sign). The one-more unforgeability experiment makes at most \
    (q + 1) * (T + 1) random-oracle queries (isQueryBounded_blindSigExp) and the explicit \
    chosen-target one-more inversion reduction makes at most (q + 1) * T + q oracle queries \
    (isQueryBounded_blindSigInverter)."

register_result "airom-salted-blind-sig-blindness" where
  title := "Perfect blindness of salted full-domain-hash blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSig.blindSigView_eq_uniform,
    Cslib.Crypto.AIROM.SaltedBlindSig.blindnessExp_false_eq_true,
    Cslib.Crypto.AIROM.SaltedBlindSig.advantage_blindnessExp_eq_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSig.blindSigVerify_unblind_iff,
    Cslib.Crypto.AIROM.SaltedBlindSig.blindSigUnblind_eq_of_eq
  ]
  review := .recorded
  scope := "Perfect information-theoretic blindness of salted FDH blind signatures: the \
    single-session signer view f pk r * H (a, m) is exactly uniform for uniform r \
    (blindSigView_eq_uniform), and in the two-session experiment blindnessExp the output \
    distribution is identical for both session orders against every malicious stateful signer \
    and distinguisher, for every key, salt, oracle table, and message pair \
    (blindnessExp_false_eq_true), so the distinguishing advantage is exactly 0 \
    (advantage_blindnessExp_eq_zero). A response s to y is accepted iff f pk s = y \
    (blindSigVerify_unblind_iff), and every accepted signature is the deterministic salted FDH \
    signature (blindSigUnblind_eq_of_eq)."

register_result "airom-salted-blind-sig-bfrom-reduction" where
  title := "BF-ROM one-more unforgeability reduction for salted FDH blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le_of_cti_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM reduction from one-more unforgeability (used + 1 distinct \
    valid forgeries after used <= q blinded signer queries) to the chosen-target one-more \
    inversion experiment ctiExp with labelled uniform targets, whose winning check uses only the \
    forward map. The explicit trapdoor-free inverter blindSigInverter (coins: a uniform salt and \
    an off-slice table drawn from O.toPMF) answers salt-a random-oracle queries with target \
    queries and blinded queries with inversion queries, makes at most (q + 1) * T + q oracle \
    queries, and yields P / |Salt| + Pr[blindSigCtiGame] (bfrom_blindSig_le), where \
    blindSigCtiGame is ctiExp run with blindSigCoins O and blindSigInverter q B, valid for all \
    P, q, T, and |Salt|."

register_result "airom-salted-blind-sig-airom-bounds" where
  title := "AI-ROM reduction steps for salted FDH blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSig.airom_blindSig_le_of_cti_le,
    Cslib.Crypto.AIROM.SaltedBlindSig.airom_blindSig_le_two_of_cti_le,
    Cslib.Crypto.AIROM.SaltedBlindSig.rom_blindSig_le_of_cti_le,
    Cslib.Crypto.AIROM.SaltedBlindSig.negligible_airom_blindSig_of_cti_le
  ]
  review := .recorded
  scope := "Conditional reduction steps (not standalone computational security theorems) lifting \
    bfrom_blindSig_le through airom_to_bfrom_search_of_le: for every 1 <= P and 0 < slack, \
    exp(log 2 * (S + slack) * (q + 1) * (T + 1) / P) * (P / |Salt| + eps) + 2 ^ (-slack) \
    (airom_blindSig_le_of_cti_le), its factor-2 regime form (airom_blindSig_le_two_of_cti_le), \
    a junk-free S = 0 pure-ROM bound eps without P or slack via airomGame_zero_advice_eq_bfromGame \
    and bfrom_blindSig_le_of_cti_le (rom_blindSig_le_of_cti_le), and an asymptotic Negligible \
    step at the budget P n = (S n + n + 1) * ((q n + 1) * (T n + 1)) assuming polynomially \
    bounded q and T, negligible (S n + 1) / |Salt n|, and an eventual negligible bound eps on \
    ctiExp against blindSigInverter for every P-bit-fixing oracle and advice string \
    (negligible_airom_blindSig_of_cti_le). Every \
    theorem assumes the bound eps on the chosen-target one-more inversion experiment against the \
    explicit inverter; computational one-more inversion hardness of any concrete trapdoor \
    bijection is not formalized."

register_result "airom-salted-blind-sig-unsalted-separation" where
  title := "Unsalted preprocessing attack and salted separation for FDH blind signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBlindSig.succProbability_unsaltedBlindSigForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedBlindSig.salted_vs_unsalted_blindSig_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedBlindSig.isQueryBounded_unsaltedBlindSigForgeAdversary,
    Cslib.Crypto.AIROM.SaltedBlindSig.ctiExp_le_of_isQueryBounded_zero
  ]
  review := .recorded
  scope := "The zero-query preprocessing forger unsaltedBlindSigForgeAdversary breaks unsalted \
    (Salt = Unit) blind signatures with exact probability 1 after zero signer queries whenever \
    |PK -> G| <= 2 ^ S. The concrete witness salted_vs_unsalted_blindSig_separation shows \
    probability >= 1 / 2 unsalted versus < 1 / 4 for every (8, 0)-AI-ROM adversary with \
    Salt = BitString 16, q = 0, and any keyed bijection on Multiplicative (Fin 8 -> ZMod 2); the \
    salted side is unconditional because zero-query inverters win ctiExp with probability at \
    most 1 / |X| (ctiExp_le_of_isQueryBounded_zero)."
