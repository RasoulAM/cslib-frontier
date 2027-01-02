/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKDF

/-!
# Collected results: Salted random-oracle multi-key KDF pseudorandomness in BF-ROM and AI-ROM
-/

register_result "airom-salted-kdf-pseudorandomness" where
  title := "BF-ROM and AI-ROM multi-key pseudorandomness of a salted random-oracle KDF and \
    unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedKdf_le,
    Cslib.Crypto.AIROM.airom_saltedKdf_le_exp,
    Cslib.Crypto.AIROM.airom_saltedKdf_le,
    Cslib.Crypto.AIROM.airom_saltedKdf_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedKdf,
    Cslib.Crypto.AIROM.negligible_airom_saltedKdf_of_polyAdvice,
    Cslib.Crypto.AIROM.negligible_airom_saltedKdf_zeroRO,
    Cslib.Crypto.AIROM.advantage_unsaltedKdfTableAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_kdf_separation,
    Cslib.Crypto.AIROM.advantage_unsaltedKdfOneQueryAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_kdf_oneQuery_separation
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive multi-user, multi-context key-derivation \
    pseudorandomness for the salted random-oracle KDF H(salt, ikm, info) in the BF-ROM and AI-ROM, \
    built on the bit-fixing presampling engine in CslibFrontier.Crypto.Models.AIROM.Core. Across \
    users U, the challenger samples independent uniform public salts a : U -> Salt and secret \
    input keying material ikm : U -> IKM. An adaptive adversary with private state State makes up \
    to q derivation queries (j, info) (answered with H(a j, ikm j, info) in saltedKdfRealExp q or \
    an independent uniform function f j info in saltedKdfIdealExp q) and up to T random-oracle \
    queries per round. Resampling all unfixed slices simultaneously via \
    BitFixingOracle.toPMF_bind_bind_extend and applying an identical-until-bad hop with \
    latchHandler and runLog gives the concrete (P, T)-BF-ROM bound \
    |U| * P / (|Salt| * |IKM|) + |U| * (|U| - 1) / (2 * |Salt| * |IKM|) + \
    |U| * (q + 1) * T / |IKM| (bfrom_saltedKdf_le; the collision term vanishes when U = Unit). \
    Lifting through airom_to_bfrom_distinguish_exp_of_le and airom_to_bfrom_distinguish_of_le \
    yields exponential and linear (S, T)-AI-ROM bounds (airom_saltedKdf_le_exp, \
    airom_saltedKdf_le), an AM-GM balanced bound (airom_saltedKdf_le_sqrt), and three asymptotic \
    Negligible theorems: negligible_airom_saltedKdf for polynomially bounded (|U|, q, T) and \
    arbitrary advice S eventually satisfying |U n| * (S n + n + 1) * 2 ^ (2 * n) <= \
    |Salt n| * |IKM n| and 2 ^ n <= |IKM n|; negligible_airom_saltedKdf_of_polyAdvice for \
    polynomially bounded (|U|, S, q, T) whenever 2 ^ n <= |IKM n| (even without large salts); and \
    negligible_airom_saltedKdf_zeroRO for zero-RO-query adversaries (T = 0) and polynomially \
    bounded (|U|, S, q) whenever 2 ^ n <= |Salt n| * |IKM n| (even for small |IKM n|). Finally, \
    two unsalted (Salt = Unit, U = Unit) fixed-advice table separations are proved: \
    unsaltedKdfTableAdversary (2 derivation queries, |Out -> Out| <= 2 ^ S) achieves advantage >= \
    (|Out| / |IKM|) * (1 - (1 - 1 / |Out|) ^ |IKM|) - 1 / |Out| \
    (advantage_unsaltedKdfTableAdversary_ge; separated at IKM = Out = BitString 3, Info = Bool, \
    S = 24, q = 2, T = 0 with >= 1 / 2 unsalted vs < 1 / 2 for Salt = BitString 30 in \
    salted_vs_unsalted_kdf_separation), and unsaltedKdfOneQueryAdversary (1 derivation query, \
    |IKM -> Out| <= 2 ^ S) achieves advantage >= 1 - |IKM| / |Out| \
    (advantage_unsaltedKdfOneQueryAdversary_ge; separated at IKM = BitString 2, Info = Unit, \
    Out = BitString 4, S = 16, q = 1, T = 0 with >= 3 / 4 unsalted vs < 1 / 8 for \
    Salt = BitString 16 in salted_vs_unsalted_kdf_oneQuery_separation)."
