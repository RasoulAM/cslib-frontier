/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK

/-!
# Collected results: Salted random-oracle Fiat-Shamir NIZK
-/

register_result "airom-salted-nizk-soundness" where
  title := "Salted Fiat-Shamir NIZK: completeness and adaptive soundness in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkSound_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkSound_le,
    Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkSound_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve,
    Cslib.Crypto.AIROM.SaltedNIZK.fsVerify_fsProve_prob,
    Cslib.Crypto.AIROM.SaltedNIZK.exists_uniqueBadChallenge_of_specialSoundness,
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkSoundExp,
    Cslib.Crypto.AIROM.SaltedNIZK.forgeWin_eq_bad
  ]
  review := .recorded
  scope := "Salted Fiat-Shamir compilation c = H(a, (x, com)) for H : Salt x (Stmt x Com) -> Chal \
    of any SigmaProtocol (Cslib.Crypto.Protocols.SigmaProtocol): exact and probabilistic \
    completeness (fsVerify_fsProve, fsVerify_fsProve_prob), derivation of UniqueBadChallenge from \
    2-special soundness (exists_uniqueBadChallenge_of_specialSoundness), query bounds, and \
    adaptive soundness for false statements x notin L under UniqueBadChallenge. BF-ROM bound \
    P / |Salt| + (T + 1) / |Chal| for all P, T (bfrom_nizkSound_le); AI-ROM bound \
    exp(log 2 * (S + slack) * (T + 1) / P) * (P / |Salt| + (T + 1) / |Chal|) + 2^(-slack) \
    assuming 1 <= P and 0 < slack (airom_nizkSound_le); junk-free S = 0 pure-ROM bound \
    (T + 1) / |Chal| (rom_nizkSound_le)."

register_result "airom-salted-nizk-zero-knowledge" where
  title := "Salted Fiat-Shamir NIZK: adaptive zero knowledge in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.bfrom_nizkZk_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_exp_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le,
    Cslib.Crypto.AIROM.SaltedNIZK.airom_nizkZk_le_sqrt,
    Cslib.Crypto.AIROM.SaltedNIZK.rom_nizkZk_le
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkRealExp,
    Cslib.Crypto.AIROM.SaltedNIZK.isQueryBounded_nizkZkSimExp
  ]
  review := .recorded
  scope := "Adaptive q-prove-query, T-RO-query-per-round zero knowledge for any SigmaProtocol \
    with SpecialHVZK, a ProbComp commitment sampler realizing sp.commit (CommitRealizedBy), and \
    delta-unpredictable commitments (UnpredictableCommitments). BF-ROM bound \
    P / |Salt| + (q * ((q + 1) * T) + q.choose 2) * delta for all P, q, T (bfrom_nizkZk_le); \
    AI-ROM exponential, linear (1 <= P, 0 < slack), and square-root bounds; junk-free S = 0 \
    pure-ROM bound (q * ((q + 1) * T) + q.choose 2) * delta (rom_nizkZk_le)."

register_result "airom-salted-nizk-asymptotic" where
  title := "Salted Fiat-Shamir NIZK: asymptotic AI-ROM soundness and zero knowledge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkSound,
    Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkZk
  ]
  review := .recorded
  scope := "Negligible adaptive soundness and adaptive zero-knowledge errors in the AI-ROM under \
    sharp Filter.Eventually hypotheses (T, q polynomially bounded, Negligible (S n / |Salt n|), \
    Negligible (|Chal n|⁻¹) for soundness, Negligible delta for zero knowledge), splitting \
    S n = 0 via the pure-ROM bounds so no lower bound on |Salt n| is required."

register_result "airom-salted-nizk-separation" where
  title := "Salted Fiat-Shamir NIZK: concrete unsalted-vs-salted soundness and ZK separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkSound_separation,
    Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkZk_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedNIZK.succProbability_unsaltedNizkSound_eq,
    Cslib.Crypto.AIROM.SaltedNIZK.three_fifths_le_unsaltedNizkSound,
    Cslib.Crypto.AIROM.SaltedNIZK.advantage_unsaltedNizkZk_eq
  ]
  review := .recorded
  scope := "Concrete XOR-mask Sigma protocol xorSigma k showing that without salting \
    (Salt = Unit), zero-RO-query preprocessing adversaries break soundness with probability \
    >= 3/5 (at S = 6) and distinguish real vs simulated proofs with exact advantage 31/32 (at \
    k = 5, S = 160, q = 1), whereas salting keeps every (S, 1)-AI-ROM adversary strictly \
    below 1/4."
