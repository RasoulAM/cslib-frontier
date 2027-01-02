/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedBloom

/-!
# Collected results: Salted random-oracle Bloom filter security in BF-ROM and AI-ROM
-/

register_result "airom-salted-bloom-bfrom" where
  title := "BF-ROM false-positive bound for a salted random-oracle Bloom filter"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBloom.bfrom_saltedBloom_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of the unconditional \
    concrete (P, T)-BF-ROM false-positive upper bound P / |Salt| + (T + 1) * (min 1 (D.card * k \
    / m)) ^ k for a salted k-hash, m-bit Bloom filter over H : Salt x Fin k x X -> Fin m storing \
    D : Finset X (definitions and query bound T + (D.card + 1) * k in \
    CslibFrontier.Crypto.Models.AIROM.SaltedBloom.Defs). Proved by resampling non-member \
    coordinates under good salts via BitFixingOracle.toPMF_bind_bind_extend and tracking a \
    query-score supermartingale on the reduced uniform oracle."

register_result "airom-salted-bloom-filter" where
  title := "AI-ROM salted random-oracle Bloom filter security and unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le,
    Cslib.Crypto.AIROM.SaltedBloom.airom_saltedBloom_le_two,
    Cslib.Crypto.AIROM.SaltedBloom.negligible_airom_saltedBloom,
    Cslib.Crypto.AIROM.SaltedBloom.unsaltedBloomAdversary_wins_of_exists,
    Cslib.Crypto.AIROM.SaltedBloom.succProbability_unsaltedBloomAdversary_ge,
    Cslib.Crypto.AIROM.SaltedBloom.salted_vs_unsalted_bloom_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting the BF-ROM bound \
    bfrom_saltedBloom_good_salt_le into the AI-ROM presampling framework via \
    airom_to_bfrom_search_of_le on the curried oracle Salt -> (Fin k x X -> Fin m) (experiment \
    query bound T + 1): concrete bounds airom_saltedBloom_le (1 <= P, arbitrary real slack) and \
    airom_saltedBloom_le_two (standard regime (S + slack) * (T + 1) <= P, arbitrary real slack \
    including T = k = P = 0), asymptotic Negligible security (negligible_airom_saltedBloom) for \
    polynomially bounded T under eventual bounds lam <= k and 2 * D.card * k <= m with negligible \
    advice-to-salt ratio S / |Salt| and eventually T-query adversaries A, a zero-query unsalted \
    (Salt = Unit) preprocessing attack (deterministic win when a false positive exists, and \
    overall probability >= 1 - (1 - 1 / m ^ k) ^ (|X| - D.card) when |X| <= 2 ^ S and k = 0 or D \
    is nonempty), and a concrete separation on X = BitString 10, D = {0}, k = 3, m = 8, S = 10, \
    T = 0 (>= 1/2 unsalted vs < 1/4 with Salt = BitString 20, P = 14)."
