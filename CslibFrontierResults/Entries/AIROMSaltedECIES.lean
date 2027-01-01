/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedECIES.Separation

/-!
# Collected results: Salted random-oracle hashed-ElGamal / ECIES in AI-ROM and BF-ROM
-/

register_result "airom-salted-ecies-defs" where
  title := "Salted hashed-ElGamal / ECIES correctness and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.saltedECIESDecrypt_encrypt
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRealExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRandExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESLRExp,
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedCDHExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle hashed-ElGamal / ECIES \
    encryption Enc(a, pk, r, m) = (r smul g, m + H(a, pk, r smul g, r smul pk)) over a \
    ZMod q-module (G, g), exact decryption correctness, single-challenge IND$-CPA and \
    left-vs-right IND-CPA experiments and AI-ROM games, the salted CDH experiment \
    saltedCDHExperiment, and per-experiment query bounds."

register_result "airom-salted-ecies-security" where
  title := "Concrete BF-ROM and AI-ROM IND-CPA reduction bounds for salted hashed-ElGamal / ECIES"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESRealRand_le,
    Cslib.Crypto.AIROM.SaltedECIES.bfrom_saltedECIESLR_le,
    Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESRealRand_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedECIES.airom_saltedECIESLR_of_cdh_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_eciesToCDH
  ]
  review := .recorded
  scope := "Black-box 2 * T-query CDH reduction eciesToCDH (built via simulateState and \
    traceHandler) and concrete (P, T)-BF-ROM bounds P / (|Salt| * q ^ 2) + 2 * T * \
    Pr[evalAgainstOracle O.toPMF (saltedECIESExtractCDHExperiment q g T B)] (IND$-CPA) and \
    P / (|Salt| * q ^ 2) + 4 * T * Pr[...] (left-vs-right IND-CPA, splitting fixed challenge \
    coordinates before the triangle inequality so P / (|Salt| * q ^ 2) is charged once). Also \
    provides intermediate (S, T)-AI-ROM reduction steps (airom_saltedECIESRealRand_of_cdh_le, \
    airom_saltedECIESLR_of_cdh_le) via airom_to_bfrom_distinguish_exp_of_le for caller-chosen \
    P >= 1 and 0 < slack; these are intermediate reduction steps (not standalone computational \
    security theorems) whose hcdh hypothesis directly bounds the proof-built extraction game \
    saltedECIESExtractCDHExperiment q g T (A.online sigma) for computationally unbounded \
    AIROMAdversary without an adversary efficiency class or reduction efficiency certificate. \
    Closed T = 1 non-vacuity witnesses (< 1) cover all four bounds in Separation.lean."

register_result "airom-salted-ecies-separation" where
  title := "Unsalted hashed-ElGamal preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_realRand_eq,
    Cslib.Crypto.AIROM.SaltedECIES.advantage_unsaltedECIESTableAdversary_lr_eq,
    Cslib.Crypto.AIROM.SaltedECIES.salted_vs_unsalted_ecies_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_unsaltedECIESTableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break against unsalted (Salt = Unit) hashed-ElGamal \
    using S >= |G| * |G| advice bits (no Function.Injective hypothesis), achieving exact \
    advantage 1 / 2 (IND$-CPA) and 1 (IND-CPA), yielding salted_vs_unsalted_ecies_separation at \
    q = 3, G = ZMod 3, g = 1, mLen = 1, S = 9, T = 0, and Salt = BitString 12 (< 1 / 4 in both \
    games, via airom_saltedECIESRealRand_of_cdh_le and airom_saltedECIESLR_of_cdh_le at \
    eps = 1)."
