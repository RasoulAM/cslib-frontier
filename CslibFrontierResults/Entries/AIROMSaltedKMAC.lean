/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC

/-!
# Collected results: Salted keyed sponge / KMAC PRF and EUF-CMA in AI-ROM and BF-ROM
-/

register_result "airom-salted-kmac-prf" where
  title := "BF-ROM and AI-ROM PRF bounds for salted keyed sponge / KMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKMAC.bfrom_saltedKmacPRF_le,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_le,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_le_sqrt,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacPRF_zero_le,
    Cslib.Crypto.AIROM.SaltedKMAC.negligible_airom_saltedKmacPRF
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKMAC.saltedKmac_advantage_eq_zero_of_queries_zero
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive PRF security for a variable-length keyed \
    random-oracle sponge / KMAC over a salted random oracle \
    H : Salt x K x KmacInput Ch Block -> Ch x Tag, where \
    KmacInput Ch Block := (Unit + (Ch x Block)) + Ch separates key initialization (inl (inl ())), \
    block absorption (inl (inr (s, b))), and tag squeezing (inr s). Every phase passes (a, k), \
    modeling the keyed-slice random-oracle sponge (not the unkeyed-permutation capacity-secrecy \
    variant). Messages range over KmacMsg Block L (all lengths 0..L, including L = 0). Delegating \
    keyed-slice decoupling to SaltedSlice.bfrom_slice_avg_le and proving the lazy composition and \
    sponge-state collision bounds via RandomOracle.closeTo_runWith_memoize_simulate_query and \
    RandomOracle.toOuterMeasure_collision_memoize_uniform_le yields the unconditional \
    (P, T)-BF-ROM PRF bound P / (|Salt| * |K|) + ((q + 1) * T) / |K| + (q * L + 1).choose 2 / |Ch| \
    for all P, L, q, T : Nat. Lifting through Core and SaltedSlice.airom_sqrt_of_exp_le yields \
    concrete (S, T)-AI-ROM bounds (1 <= P, 0 < slack), a balanced square-root bound, a junk-free \
    pure-ROM S = 0 corollary without P or slack, and an asymptotic Negligible corollary for \
    polynomially bounded (q, T, L) whenever S n / (|Salt n| * |K n|) is negligible, \
    2 ^ n <= |K n|, and 2 ^ n <= |Ch n| (no redundant |Salt n| lower bound)."

register_result "airom-salted-kmac-eufcma" where
  title := "BF-ROM and AI-ROM EUF-CMA bounds for salted keyed sponge / KMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKMAC.bfrom_saltedKmacMac_le,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_le,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_le_two,
    Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_zero_le,
    Cslib.Crypto.AIROM.SaltedKMAC.negligible_airom_saltedKmacMac
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive EUF-CMA (equivalently SUF-CMA for \
    deterministic MACs) security for the salted keyed random-oracle sponge / KMAC over \
    H : Salt x K x KmacInput Ch Block -> Ch x Tag and variable-length messages KmacMsg Block L. \
    Via a PRF-to-MAC reduction to bfrom_saltedKmacPRF_le with PRF budget q + 1 and bounding ideal \
    random-function forgery by 1 / |Tag| using SaltedSlice.cylinderAcc_blindMacLoop_le, \
    bfrom_saltedKmacMac_le proves the unconditional (P, T)-BF-ROM EUF-CMA bound \
    P / (|Salt| * |K|) + ((q + 2) * T) / |K| + ((q + 1) * L + 1).choose 2 / |Ch| + 1 / |Tag| for \
    all P, L, q, T : Nat. Lifting through Core yields concrete (S, T)-AI-ROM bounds (1 <= P, \
    0 < slack), a factor-2 bound in the regime (S + slack) * (q + 1) * (T + L + 2) <= P, a \
    junk-free pure-ROM S = 0 corollary without P or slack, and an asymptotic Negligible corollary \
    for polynomially bounded (q, T, L) whenever S n / (|Salt n| * |K n|) is negligible, \
    2 ^ n <= |K n|, 2 ^ n <= |Ch n|, and 2 ^ n <= |Tag n| (no redundant |Salt n| lower bound)."

register_result "airom-salted-kmac-separation" where
  title := "AI-ROM preprocessing separation between salted and unsalted keyed sponge / KMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedKMAC.advantage_unsaltedKmacPrfAdversary_ge,
    Cslib.Crypto.AIROM.SaltedKMAC.succProbability_unsaltedKmacMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedKMAC.salted_vs_unsalted_kmac_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_unsaltedKmacPrfAdversary,
    Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_unsaltedKmacMacAdversary
  ]
  review := .recorded
  scope := "Library-original preprocessing attack and concrete AI-ROM separation showing that \
    salting is necessary for the keyed sponge / KMAC construction. Whenever emptyMsg != m1 and \
    |Tag -> Tag| <= 2 ^ S, zero-RO-query table-lookup preprocessing adversaries (q = 2 for PRF, \
    q = 1 for EUF-CMA, reusing SaltedSlice.tableEmb and image_card_le_sum_extend) break unsalted \
    (Salt = Unit) KMAC with PRF advantage at least \
    (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag| and EUF-CMA forgery probability at \
    least (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|). Instantiating K = Ch = Tag = BitString 6, \
    Block = Unit, L = 1, S = 384, and T = 0 yields salted_vs_unsalted_kmac_separation: unsalted \
    PRF advantage >= 1 / 2 and EUF-CMA forgery probability >= 1 / 2, versus < 1 / 4 for both games \
    with Salt = BitString 32."
