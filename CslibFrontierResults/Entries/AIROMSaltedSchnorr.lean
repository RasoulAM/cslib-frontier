/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSchnorr

/-!
# Collected results: Salted Schnorr signatures in BF-ROM and AI-ROM
-/

register_result "airom-salted-schnorr-sigma-properties" where
  title := "Correctness, perfect HVZK, and 2-special soundness for salted Schnorr signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSchnorr.schnorrVerify_sign,
    Cslib.Crypto.AIROM.SaltedSchnorr.eval_schnorrSimTranscript_eq_honest,
    Cslib.Crypto.AIROM.SaltedSchnorr.schnorr_extract_smul,
    Cslib.Crypto.AIROM.SaltedSchnorr.schnorr_extract_eq_sk
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSchnorr.eval_schnorrSimTranscript_eq_simulateConversation,
    Cslib.Crypto.AIROM.SaltedSchnorr.schnorrSimTranscript_accepts,
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_saltedSchnorrExperiment
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle Schnorr signatures over an \
    abstract ZMod p-module G with base point g and oracle H : Salt x G x G x M -> ZMod p \
    (pk = sk * g, R = r * g, c = H (a, pk, R, m), z = r + c * sk, verify z * g = R + c * pk). \
    Proves exact verification correctness (schnorrVerify_sign), perfect HVZK distribution match \
    for the secret-key-free ProbComp simulator (c * (-pk) + z * g, c, z) with uniform (c, z) \
    reusing SigmaProtocol.schnorr_specialHVZK (eval_schnorrSimTranscript_eq_honest, requiring \
    NeZero p), 2-special-soundness extraction ((z1 - z2) / (c1 - c2)) * g = pk (prime p) and \
    exact recovery (z1 - z2) / (c1 - c2) = sk (prime p, g != 0) reusing \
    SigmaProtocol.schnorr_specialSoundness, and the (q + 1) * (T + 1) query bound for the \
    adaptive q-signing-query EUF-CMA experiment saltedSchnorrExperiment."

register_result "airom-salted-schnorr-forking-extractor" where
  title := "Forking discrete-logarithm extractor for salted Schnorr signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSchnorr.eval_run_schnorrForkExtractor_eq_fork,
    Cslib.Crypto.AIROM.SaltedSchnorr.schnorrForkExtractor_sound,
    Cslib.Crypto.AIROM.SaltedSchnorr.succProbability_saltedSchnorrForkDLogExperiment_zero_queries_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_runForkPass,
    Cslib.Crypto.AIROM.SaltedSchnorr.run_runForkPass_eq,
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_schnorrForkExtractor,
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_saltedSchnorrForkDLogExperiment
  ]
  review := .recorded
  scope := "Explicit, type-level secret-key-free, 2 * ((q + 1) * T)-query forking \
    discrete-logarithm extractor schnorrForkExtractor and experiment \
    saltedSchnorrForkDLogExperiment for salted Schnorr signatures over a finite ZMod p-module G \
    with prime p. Samples the full finite ProbOracleComp.Coins tree (no PPT/TM runtime \
    certificate) and q + (q + 1) * T simulated HVZK transcripts, answers (a, pk)-slice queries \
    from two uniform answer tapes spliced via Forking.splice, and forwards out-of-slice queries \
    to the external oracle. Proves exact equivalence with Forking.fork on \
    FiatShamir.forkingProgram, soundness (some sk' in support implies sk' * g = pk), the \
    2 * ((q + 1) * T) query bounds, and the zero-query (T = 0) bound <= 1 / p for all P, q, O \
    when g != 0."

register_result "airom-salted-schnorr-bfrom-reduction" where
  title := "BF-ROM forking reduction for salted Schnorr signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSchnorr.bfrom_saltedSchnorr_le
  ]
  review := .recorded
  scope := "Library-original concrete (P, T)-BF-ROM adaptive q-signing-query EUF-CMA reduction \
    step (not a standalone computational security theorem) for salted Schnorr signatures over a \
    finite ZMod p-module G with prime p and g != 0. Because (a, sk) |-> (a, sk * g) is injective, \
    at most P pairs touch O.fixed. On each free (a, sk * g)-slice, toPMF_bind_plantOracle \
    resamples the slice uniformly, RandomOracle.interpret_prob_eq_memoize passes to the lazy \
    oracle of ROMSignature.eufCmaGame, and \
    SigmaProtocol.succProbability_eufCmaGame_le_fork_of_closeTo with schnorr_commit_map_fst_le \
    and Jensen averaging yields, for Qro = (q + 1) * T, \
    P / (|Salt| * p) + q * (q + Qro) / p + (Qro + 1) / p + sqrt ((Qro + 1) * \
    Pr[bfromGame O (saltedSchnorrForkDLogExperiment p g q T) B]), valid at all boundaries \
    (P = 0, q = 0, T = 0, |Salt| = 1, empty M, arbitrary State). \
    saltedSchnorrForkDLogExperiment embeds the explicit, secret-key-free, 2 * Qro-query \
    schnorrForkExtractor (no PPT/TM runtime certificate)."

register_result "airom-salted-schnorr-airom-bounds" where
  title := "AI-ROM presampling reduction steps for salted Schnorr signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_le_of_forkDLog_le,
    Cslib.Crypto.AIROM.SaltedSchnorr.airom_saltedSchnorr_le_two_of_forkDLog_le,
    Cslib.Crypto.AIROM.SaltedSchnorr.negligible_airom_saltedSchnorr_of_forkDLog_le
  ]
  review := .recorded
  scope := "Conditional reduction steps (not standalone computational security theorems) lifting \
    bfrom_saltedSchnorr_le to: (1) a junk-free S = 0 pure-ROM corollary \
    airom_saltedSchnorr_zero_advice_le without P or slack (via \
    airomGame_zero_advice_eq_bfromGame); (2) concrete (S, T)-AI-ROM bounds \
    airom_saltedSchnorr_le_of_forkDLog_le (requiring 1 <= P and 0 < slack) and \
    airom_saltedSchnorr_le_two_of_forkDLog_le (requiring 0 < slack and \
    (S + slack) * ((q + 1) * (T + 1)) <= P) via airom_to_bfrom_search_of_le; and (3) the \
    asymptotic lift negligible_airom_saltedSchnorr_of_forkDLog_le. Exact positive sufficient \
    asymptotic hypotheses: for all n, p n is prime, Salt n is finite and nonempty, G n is a \
    finite ZMod (p n)-module, M n is finite (all with DecidableEq); eventually g n != 0; q and T \
    are PolynomiallyBounded; S n / (|Salt n| * p n), 1 / p n, and eps_fork are Negligible; \
    eventually (A n).IsQueryBounded (T n); and eventually for all P n-bit-fixing oracles O and \
    advice strings sigma : BitString (S n) at the single polynomial-factor budget \
    P n = (S n + (n + 1)) * ((q n + 1) * (T n + 1)), \
    Pr[bfromGame O (saltedSchnorrForkDLogExperiment (p n) (g n) (q n) (T n)) ((A n).online sigma)] \
    <= eps_fork n. Because search-game presampling is multiplicative, this single P n (with \
    slack = n + 1) gives factor 2 and is strictly weaker than quantifying over degree-indexed \
    P_d n = (n + 1) ^ (d + 1) * P n. Every AI-ROM bound assumes hFork directly on the \
    proof-built saltedSchnorrForkDLogExperiment (embedding schnorrForkExtractor without an \
    adversary efficiency class or PPT/TM runtime certificate); computational discrete-logarithm \
    EUF-CMA security in the AI-ROM remains open. Against unrestricted T >= 2 adversaries with \
    |Salt| >= 2 and nonempty M, hFork requires P < p (otherwise O can fix \
    H (a0, sk * g, 0, m0) = sk on an auxiliary salt a0 != a)."

register_result "airom-salted-schnorr-unsalted-separation" where
  title := "Unsalted preprocessing attack, salted separation, and 1-query witness for Schnorr"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSchnorr.succProbability_unsaltedSchnorrForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedSchnorr.salted_vs_unsalted_schnorr_separation,
    Cslib.Crypto.AIROM.SaltedSchnorr.succProbability_saltedSchnorrForkDLogExperiment_echo_eq
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_unsaltedSchnorrForgeAdversary,
    Cslib.Crypto.AIROM.SaltedSchnorr.isQueryBounded_echoSchnorrOnline
  ]
  review := .recorded
  scope := "A zero-RO-query preprocessing adversary (unsaltedSchnorrForgeAdversary, with \
    computationally unbounded offline preprocessing and a pure table lookup online) breaks \
    unsalted (Salt = Unit) Schnorr with exact probability 1 whenever |G -> ZMod p| <= 2 ^ S. At \
    p = 257, G = ZMod 257, g = 1, M = Bool, S = 2313, q = 1, and T = 0, \
    salted_vs_unsalted_schnorr_separation shows exact probability 1 (hence >= 1 / 2) unsalted \
    versus strictly below 1 / 4 for every (2313, 0)-AI-ROM adversary with Salt = BitString 12. \
    For the genuine 1-query adversary echoSchnorrOnline, \
    succProbability_saltedSchnorrForkDLogExperiment_echo_eq proves exact forking probability \
    (p - 1) / p ^ 2 (strictly positive and <= 1 / p), powering closed non-vacuity examples for \
    T = 1 (BF-ROM with nonempty O.fixed, AI-ROM at P = 32 < 257 with RHS < 1 / 2, S = 0 \
    pure-ROM, and asymptotic), the boundary P = 0, q = 0, T = 0, Salt = Unit, and the \
    large-advice S n = 2 ^ n, T n = 0 asymptotic regime."
