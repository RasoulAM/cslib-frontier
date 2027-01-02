/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Separation

/-!
# Collected results: Salted random-oracle NAXOS-style AKE in AI-ROM and BF-ROM
-/

register_result "airom-salted-ake-defs" where
  title := "Salted NAXOS-style AKE session-key agreement and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAKE.respInput_eq_initInput
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKERealExp,
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKERandExp,
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_akeToCDH,
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKECDHExperiment,
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKEExtractCDHExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of a salted random-oracle three-Diffie-Hellman \
    authenticated key exchange in the style of NAXOS / HMQV over a ZMod q-module (G, g): \
    initiator key H(salt, ctx, skA smul Y, x smul pkB, x smul Y) and responder key \
    H(salt, ctx, y smul pkA, skB smul X, y smul X) with ctx = (idA, idB, pkA, pkB, X, Y), exact \
    session-key agreement (respInput_eq_initInput), single-test-session eCK-style real-key vs \
    random-key experiments and AI-ROM games for three non-adaptive static-vs-ephemeral reveal \
    patterns (both long-term keys; initiator long-term plus responder ephemeral; initiator \
    ephemeral plus responder long-term; the ephemeral-ephemeral pattern is not covered because \
    the key has no static-static term), the salted CDH experiment, the black-box T-query \
    reduction akeToCDH with its extraction experiment, and per-experiment query bounds (T + 1 \
    real, T random, T reduction). Only a passive test session is modelled: no Send, session-key \
    reveal, or adaptive corruption oracles."

register_result "airom-salted-ake-security" where
  title := "Concrete BF-ROM and AI-ROM session-key bounds for salted NAXOS-style AKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAKE.bfrom_saltedAKE_le,
    Cslib.Crypto.AIROM.SaltedAKE.airom_saltedAKE_le_exp_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAKE.airom_saltedAKE_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAKE.rom_saltedAKE_le
  ]
  corollaries := []
  review := .recorded
  scope := "For every reveal pattern, injective k -> k smul g, and every P-bit-fixing oracle, a \
    T-query test-session adversary B has advantage at most P / (|Salt| * q ^ 4) + T * \
    Pr[evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment q g rev idA idB T B)] \
    (bfrom_saltedAKE_le, valid for all P, T, and |Salt| including P = 0, T = 0, |Salt| = 1). \
    The (S, T)-AI-ROM statements airom_saltedAKE_le_exp_of_cdh_le and \
    airom_saltedAKE_le_of_cdh_le (via airom_to_bfrom_distinguish_exp_of_le and \
    airom_to_bfrom_distinguish_of_le, with hypotheses 1 <= P and 0 < slack) add \
    2 * (1 - exp(-log 2 * (S + slack) * (T + 1) / P)) + 2 ^ (-slack), respectively its \
    linearization; they are intermediate reduction steps, not standalone computational security \
    theorems: their hcdh hypothesis directly bounds the extraction experiment on the proof-built \
    reduction akeToCDH for a computationally unbounded AIROMAdversary without an adversary \
    efficiency class or reduction efficiency certificate. The zero-advice bound rom_saltedAKE_le \
    directly bounds the advantage by T * Pr[evalAgainstOracle (uniformOracle ...) \
    (saltedAKEExtractCDHExperiment ...)] without hg (injectivity of k -> k smul g), P, slack, \
    or a salt-size term."

register_result "airom-salted-ake-asymptotic" where
  title := "Asymptotic AI-ROM and pure-ROM reduction steps for salted NAXOS-style AKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAKE.negligible_airom_saltedAKE_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedAKE.negligible_rom_saltedAKE_of_cdh_le
  ]
  corollaries := []
  review := .recorded
  scope := "Intermediate asymptotic reduction steps (not standalone computational security \
    theorems: hCDH directly bounds saltedAKEExtractCDHExperiment on the proof-built reduction \
    akeToCDH for a computationally unbounded AIROMAdversary without an adversary efficiency \
    class or reduction efficiency certificate). negligible_airom_saltedAKE_of_cdh_le: the \
    session-key advantage is negligible under the positive sufficient hypotheses T polynomially \
    bounded; S n / (|Salt n| * q n ^ 4) negligible; A n eventually T n-query bounded; and for \
    every d, eventually every P_d(n)-bit-fixing oracle with \
    P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) and every advice string bound the \
    extraction experiment success by eps d n with eps d negligible (slack = n + 1). \
    negligible_rom_saltedAKE_of_cdh_le: for zero-advice families, T polynomially bounded, \
    eventual T n-query bounds, and an eventual uniform-random-oracle extraction bound by a \
    negligible eps n suffice, with no salt-size hypothesis and no hg injectivity hypothesis."

register_result "airom-salted-ake-separation" where
  title := "Unsalted AKE preprocessing break and concrete salted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedAKE.advantage_unsaltedAKETableAdversary_eq,
    Cslib.Crypto.AIROM.SaltedAKE.salted_vs_unsalted_ake_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_unsaltedAKETableAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing break against the unsalted (Salt = Unit) AKE using \
    S >= |G| ^ 4 advice bits that store the first key bit indexed by (pkA, pkB, X, Y) (no \
    Function.Injective hypothesis), with exact advantage 1 / 2 under every reveal pattern, \
    yielding salted_vs_unsalted_ake_separation at q = 3, G = ZMod 3, g = 1, one-bit keys, \
    S = 81, T = 0, and Salt = BitString 10 (< 1 / 4 via airom_saltedAKE_le_of_cdh_le with \
    P = 2048, slack = 4, eps = 1). Closed T = 1 non-vacuity witnesses (< 1) at q = 2 cover the \
    BF-ROM, AI-ROM, and pure-ROM bounds with an extraction success of exactly 1 / 4."
