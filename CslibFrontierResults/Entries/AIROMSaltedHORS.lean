/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS

/-!
# Collected results: Salted random-oracle HORS few-time signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-hors-defs" where
  title := "Salted HORS scheme completeness and EUF-r-CMA experiment model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHORS.horsVerify_sign,
    Cslib.Crypto.AIROM.SaltedHORS.saltedHorsExp_eq_uncovered_of_isSubsetResilient,
    Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_saltedHorsUncoveredExp
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_saltedHorsExp
  ]
  review := .recorded
  scope := "Salted random-oracle HORS few-time hash-based signatures (pk i = H(a, i, sk i) for \
    i : Fin t, signing m via subset map S : Msg -> Fin k -> Fin t by revealing sig j = sk (S m j)) \
    with completeness (horsVerify_sign), uncovered-index and r-subset-resilience predicates, \
    adaptive r-signing-query EUF-r-CMA experiments and AI-ROM games, and exact query budget \
    t + (r + 1) * T + k."

register_result "airom-salted-hors-bfrom" where
  title := "Unconditional BF-ROM EUF-r-CMA bound for salted HORS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHORS.bfrom_saltedHorsUncovered_le,
    Cslib.Crypto.AIROM.SaltedHORS.bfrom_saltedHors_le
  ]
  review := .recorded
  scope := "Unconditional (P, T)-BF-ROM EUF-r-CMA bound for salted random-oracle HORS: \
    simultaneously plants an independent uniform public key y : Fin t -> R via \
    BitFixingOracle.toPMF_bind_bind_extend, couples against a blind oracle with \
    OracleComp.latchHandler and IdenticalUntilBad, bounds unrevealed secret-key hits over \
    skDist rev, and bounds image hits via cylinderAcc to prove \
    P / (|Salt| * |K|) + ((r + 1) * T + 1) / |K| + P / (|Salt| * |R|) + ((r + 1) * T + 1) / |R| \
    for all t, k, r, P, T : Nat (no factor of t on the key-hit or image-hit terms), both for \
    the unconditional uncovered-index game and for standard EUF-r-CMA under IsSubsetResilient S r."

register_result "airom-salted-hors-airom" where
  title := "Concrete and asymptotic AI-ROM EUF-r-CMA bounds for salted HORS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_le_two,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_sqrt_two_mul_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_sqrt_exp_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHorsUncovered_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_le_two,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_sqrt_two_mul_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_sqrt_exp_le,
    Cslib.Crypto.AIROM.SaltedHORS.airom_saltedHors_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedHORS.negligible_airom_saltedHorsUncovered,
    Cslib.Crypto.AIROM.SaltedHORS.negligible_airom_saltedHors
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting the unconditional \
    BF-ROM salted HORS bound through Coretti-Dodis-Guo-Steinberger presampling to concrete \
    (S_adv, T)-AI-ROM bounds: general exponential (requiring 1 <= P), multiplicative regime-2, \
    balanced square-root bounds via SaltedSlice.airom_sqrt_of_two_mul_le and \
    SaltedSlice.airom_sqrt_of_exp_le, and junk-free pure-ROM (S_adv = 0) corollaries without P \
    or slack. Also proves asymptotic Negligible EUF-r-CMA lifts via Filter.Eventually assuming \
    polynomially bounded t, k, r, T, eventually 2 ^ n <= |K n| and 2 ^ n <= |R n|, and negligible \
    S_adv n / (|Salt n| * |K n|) and S_adv n / (|Salt n| * |R n|), with no redundant salt-size \
    lower bound."

register_result "airom-salted-hors-separation" where
  title := "Unsalted preprocessing break and salted separation for few-time HORS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHORS.isQueryBounded_unsaltedHorsAdversary,
    Cslib.Crypto.AIROM.SaltedHORS.succProbability_unsaltedHors_eq_one,
    Cslib.Crypto.AIROM.SaltedHORS.salted_vs_unsalted_hors_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing a \
    zero-oracle-query, zero-signing-query preprocessing forger (unsaltedHorsAdversary, reusing \
    SaltedSlice.tableEmb) that breaks unsalted (Salt = Unit) k = 1 HORS with exact probability 1 \
    whenever K = R, S m0 0 = i0, and |R -> R| <= 2 ^ S_adv, together with the concrete few-time \
    separation salted_vs_unsalted_hors_separation (= 1 unsalted vs < 1 / 4 with Salt = \
    BitString 12 at t = 3, k = 1, r = 2, Msg = Fin 3, K = R = BitString 6, S_adv = 384, T = 0)."
