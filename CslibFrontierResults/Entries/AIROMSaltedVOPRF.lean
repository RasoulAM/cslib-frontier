/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF

/-!
# Collected results: Salted random-oracle verifiable oblivious PRF in AI-ROM and BF-ROM
-/

register_result "airom-salted-voprf-protocol" where
  title := "Correctness, perfect blindness, and DLEQ completeness for a salted DH VOPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.saltedVoprf_finalize_eq_eval,
    Cslib.Crypto.AIROM.eval_saltedVoprfBlindSample_eq,
    Cslib.Crypto.AIROM.dleqVerify_prove,
    Cslib.Crypto.AIROM.dleq_challenge_unique
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedVoprfUnblind_evaluate_blind,
    Cslib.Crypto.AIROM.not_dleqRel_smul_iff,
    Cslib.Crypto.AIROM.isQueryBounded_dleqSoundExperiment
  ]
  review := .recorded
  scope := "Library-original formalization in CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Defs \
    of an RFC 9497-style Diffie-Hellman VOPRF over a field F acting on an F-module G, with a \
    public salt a in every random-oracle input: the client blinds M = r * H_in(a, x) with a \
    uniform unit r, the server returns Z = k * M with a Chaum-Pedersen DLEQ proof (c, s), \
    c = H_dleq(a, (pk, M, Z, t * g, t * M)), s = t - c * k, and the client unblinds \
    N = r^-1 * Z and finalizes H_out(a, (x, N)). H_in is an arbitrary public function. \
    saltedVoprf_finalize_eq_eval is exact correctness for every r; \
    eval_saltedVoprfBlindSample_eq is perfect blindness (the blinded element has the same \
    distribution for x1 and x2) assuming every element of G is a multiple of g and H_in(a, x1) \
    and H_in(a, x2) are nonzero; dleqVerify_prove is completeness for every oracle, salt, and \
    nonce; and \
    dleq_challenge_unique is special soundness (a false statement admits at most one valid \
    challenge per commitment), with not_dleqRel_smul_iff identifying falsity with Z != k * M \
    for g != 0."

register_result "airom-salted-voprf-dleq-soundness" where
  title := "BF-ROM, AI-ROM, and asymptotic soundness of the salted DLEQ proof in a VOPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_dleqSound_le,
    Cslib.Crypto.AIROM.airom_dleqSound_le,
    Cslib.Crypto.AIROM.airom_dleqSound_le_two,
    Cslib.Crypto.AIROM.negligible_dleqSound
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_dleqSound_le_of_zero_advice
  ]
  review := .recorded
  scope := "Library-original unconditional soundness in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.DLEQ: a T-query malicious prover that receives \
    a uniform salt outputs a verifying DLEQ proof for a false statement with probability at most \
    P / |Salt| + (T + 1) / |F| against every P-bit-fixing oracle (bfrom_dleqSound_le, valid at \
    P = 0, T = 0, |Salt| = 1), proved by a cylinder-acceptance fresh-hit induction using \
    special soundness. The AI-ROM bounds follow by bit-fixing presampling: \
    exp(log 2 * (S + slack) * (T + 1) / P) * (P / |Salt| + (T + 1) / |F|) + 2^-slack for \
    1 <= P and 0 < slack, and 2 * (P / |Salt| + (T + 1) / |F|) + 2^-slack whenever \
    (S + slack) * (T + 1) <= P; the S = 0 pure random-oracle bound is (T + 1) / |F|. \
    negligible_dleqSound gives negligible soundness error whenever T is polynomially bounded, \
    S / |Salt| is negligible, 1 / |F| is negligible, and the prover is eventually T-query \
    bounded."

register_result "airom-salted-voprf-bfrom" where
  title := "BF-ROM adaptive pseudorandomness for a salted DH VOPRF via an explicit VRF reduction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedVoprf_le,
    Cslib.Crypto.AIROM.saltedVrfRealExperiment_toVrf,
    Cslib.Crypto.AIROM.saltedVrfIdealExperiment_toVrf,
    Cslib.Crypto.AIROM.saltedVrfHitExperiment_toVrf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.succProbability_saltedVoprfHit_eq_zero_of_zero_queries,
    Cslib.Crypto.AIROM.isQueryBounded_saltedVoprfToVrf,
    Cslib.Crypto.AIROM.isQueryBounded_saltedVoprfRealExperiment,
    Cslib.Crypto.AIROM.isQueryBounded_saltedVoprfIdealExperiment
  ]
  review := .recorded
  scope := "Library-original adaptive q-evaluation-query (pre- and post-challenge) BF-ROM \
    pseudorandomness in CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.BFROM, where each evaluation \
    reply reveals F(k, x) and the unblinded element k * H_in(a, x) and the adversary sees \
    pk = k * g; DLEQ proof transcripts are not part of this experiment. The explicit simulator \
    saltedVoprfToVrf (which samples k itself and maps x to the input (x, k * H_in(a, x)) of the \
    trivial-proof VRF saltedVoprfVrfSpec) makes the real, ideal, and output-hitting VOPRF \
    experiments equal as oracle programs to the salted VRF experiments run against it, so \
    bfrom_saltedVrf_le yields the (P, T)-BF-ROM bound P / |Salt| + Pr[Hit] for every key \
    generator and input hash (bfrom_saltedVoprf_le, valid at P = 0, q = 0, T = 0, |Salt| = 1)."

register_result "airom-salted-voprf-airom" where
  title := "Concrete, pure-ROM, and asymptotic AI-ROM reduction steps for a salted DH VOPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_hit_le,
    Cslib.Crypto.AIROM.negligible_airom_saltedVoprf_of_hit_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.airom_saltedVoprf_le_of_zero_advice
  ]
  review := .recorded
  scope := "Conditional AI-ROM reduction steps (not standalone pseudorandomness theorems) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.AIROM lifting bfrom_saltedVoprf_le through \
    airom_to_bfrom_distinguish_of_le: airom_saltedVoprf_le_of_hit_le gives \
    P / |Salt| + eps + 2 * log 2 * (S + slack) * ((q + 2) * T + (q + 1)) / P + 2^-slack for \
    1 <= P and 0 < slack, where eps bounds the BF-ROM output-hitting probability of the same \
    adversary's online stage against every P-bit-fixing oracle and advice string; the S = 0 \
    pure random-oracle step is Pr[Hit] with no P or slack; negligible_airom_saltedVoprf_of_hit_le \
    requires q and T polynomially bounded, S / |Salt| negligible, eventual T-query boundedness, \
    and eventual negligible hitting bounds at P_d(n) = (n + 1)^(d + 1) * (S n + n + 1) * \
    ((q n + 2) * T n + (q n + 1)). Note: AIROMAdversary is computationally unbounded \
    (query-bounded only, with no efficiency class or DH/OMDH assumption) and hHit is assumed \
    directly on saltedVoprfHitExperiment (broken in 1 RO query by an unbounded DLog solver; \
    bounding it from group DH/OMDH also requires H_in to avoid collisions and linear relations); \
    standalone computational pseudorandomness in AI-ROM remains open."

register_result "airom-salted-voprf-separation" where
  title := "Salted vs. unsalted AI-ROM separation for the DLEQ proof of a DH VOPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedDleqAdversary_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_dleq_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedDleqAdversary
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedVOPRF.Separation. For Salt = Unit, the \
    zero-RO-query preprocessing forger unsaltedDleqAdversary stores a response s with \
    H_dleq((), (pk, M, Z, s * g, s * M)) = 0 for a fixed false statement and outputs the \
    proof (0, s), winning with probability exactly 1 - (1 - 1 / |F|)^|F| whenever g != 0 (and \
    >= 3 / 5 via one_sub_inv_pow_le_two_fifths). On F = G = ZMod 31, g = 1, statement (1, 1, 0), \
    and S = 5, \
    salted_vs_unsalted_dleq_separation shows unsalted success >= 1 / 2, while every \
    (5, 1)-AI-ROM prover against the salted proof with Salt = BitString 20 has success < 1 / 4, \
    unconditionally."
