/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS

/-!
# Collected results: Salted Winternitz one-time signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-wots-scheme" where
  title := "Step-indexed salted Winternitz hash-chain scheme and checksum encoding"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedWOTS.wotsChain_add,
    Cslib.Crypto.AIROM.SaltedWOTS.wotsVerify_sign,
    Cslib.Crypto.AIROM.SaltedWOTS.wotsEnc_incomparable,
    Cslib.Crypto.AIROM.SaltedWOTS.wotsEnc_injective,
    Cslib.Crypto.AIROM.SaltedWOTS.isQueryBounded_wots1CmaExpAux
  ]
  review := .recorded
  scope := "Defines salted step-indexed Winternitz hash chains calling H (a, i, step, x), \
    public-key/sign/verify operations with exact completeness for all L and w, a concrete \
    base-w Winternitz checksum encoding (l1 * (w - 1) < w ^ l2) proved incomparable and \
    injective, oracle-program evaluators matching pure execution, and adaptive EUF-1-CMA \
    experiments (allowing 0 or 1 signing query, or requiring 1 signing query) with experiment \
    query bound 2 * T + 3 * L * (w - 1)."

register_result "airom-salted-wots-bounds" where
  title := "Unconditional BF-ROM, AI-ROM, pure-ROM, and asymptotic EUF-1-CMA bounds for salted WOTS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedWOTS.bfrom_saltedWots_le,
    Cslib.Crypto.AIROM.SaltedWOTS.bfrom_saltedWotsSign_le,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_le,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_le,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_le_two,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_le_two,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWots_sqrt_le,
    Cslib.Crypto.AIROM.SaltedWOTS.airom_saltedWotsSign_sqrt_le,
    Cslib.Crypto.AIROM.SaltedWOTS.pureRom_saltedWots_le,
    Cslib.Crypto.AIROM.SaltedWOTS.pureRom_saltedWotsSign_le,
    Cslib.Crypto.AIROM.SaltedWOTS.negligible_airom_saltedWots,
    Cslib.Crypto.AIROM.SaltedWOTS.negligible_airom_saltedWotsSign
  ]
  review := .recorded
  scope := "100% unconditional information-theoretic EUF-1-CMA security for salted step-indexed \
    Winternitz hash-chain one-time signatures over any incomparable encoding enc : Msg -> Fin L -> \
    Fin w. An exact bijection couples (H, sk) to a planted oracle over i.i.d. uniform chain \
    tables with bad-event mass at most 2 * P / (|Salt| * |X|); two latchHandler hops strip \
    planted entries below the signature cutoff at cost T / |X| each; below-cut forgery hits cost \
    L * (w - 1) / |X|; and a cylinderAcc target-hitting bound covers the remaining preimage hit \
    at cost (2 * T + L * (w - 1)) / |X|, yielding the (P, T)-BF-ROM bound 2 * P / (|Salt| * |X|) \
    + (4 * T + 2 * L * (w - 1)) / |X|. Lifts through CDGS bit-fixing presampling to general \
    (hP : 1 <= P), standard-regime, balanced square-root (via airom_sqrt_of_two_mul_le), \
    junk-free S = 0 pure-ROM, and asymptotic Negligible bounds via Filter.Eventually without \
    redundant salt-size lower bounds (requiring [Nontrivial Msg] only for the 0/1-sign-query \
    variants, and not for the 1-sign-query variants). Closed non-vacuity witnesses cover T = 1 \
    strictly below 1, S = 0, P = 0, T = 0, L = 0, w = 0, and w = 1."

register_result "airom-salted-wots-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for WOTS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedWOTS.succProbability_unsaltedWotsForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedWOTS.salted_vs_unsalted_wots_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedWOTS.isQueryBounded_unsaltedWotsForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing adversary storing a single X -> X preimage table via \
    tableEmb breaks unsalted (Salt = Unit) 1-bit Winternitz WOTS (l1 = 1, l2 = 1, w = 2, L = 2) \
    with exact probability 1 whenever |X -> X| <= 2 ^ S. Yields the concrete separation witness \
    salted_vs_unsalted_wots_separation (>= 1 / 2 unsalted vs < 1 / 4 with Salt = BitString 12 \
    on X = BitString 6, S = 384, T = 0)."
