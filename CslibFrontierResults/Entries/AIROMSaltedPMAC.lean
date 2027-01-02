/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPMAC

/-!
# Collected results: Salted random-oracle PMAC PRF and EUF-CMA in AI-ROM and BF-ROM
-/

register_result "airom-salted-pmac-prf" where
  title := "BF-ROM and AI-ROM PRF bounds for salted random-oracle PMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacPRF_le,
    Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le,
    Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacPRF_le_sqrt,
    Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacPRF
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive PRF security for bounded-length salted \
    random-oracle PMAC PMAC_H(a, k, msg) = H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i)))) \
    over BitString m blocks of length at most L and a salted random oracle \
    H : Salt x ((K x Fin L x BitString m) + (K x BitString m)) -> BitString m in BF-ROM and \
    AI-ROM, built on CslibFrontier.Crypto.Models.AIROM.{Core,SaltedSlice,AdaptivePRF,Composition} \
    and Cslib.Crypto.UHF.isDeltaUniversalHash_xorHash. Reusing SaltedSlice.{plantOracle, \
    abs_plant_step_le, sum_evalFlag_le, bfrom_slice_avg_le, airom_sqrt_of_exp_le}, \
    AdaptivePRF.{bfrom_salted_adv_eq_reindex, compilePrfLoop_spec, uniformOracle_sum_split}, \
    and Composition.advantage_compose_twoUniversal_le yields the \
    unconditional (P, T)-BF-ROM PRF bound \
    P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / 2 ^ m for all P, q, T, m, L : Nat \
    (including P = 0, q = 0, T = 0, m = 0, and L = 0). Lifting through Core yields concrete \
    (S, T)-AI-ROM bounds (including the balanced square-root bound via airom_sqrt_of_exp_le) and \
    an asymptotic Negligible corollary for polynomially bounded (q, T, L) whenever \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), 2 ^ n <= |K n|, and n <= m n, \
    with no separate lower bound on |Salt n| (accepting S n = 0 with Salt n = Unit as well as \
    canonical Salt n = K n = BitString n, m n = n, and S n <= 2 ^ n)."

register_result "airom-salted-pmac-eufcma" where
  title := "BF-ROM and AI-ROM EUF-CMA bounds for salted random-oracle PMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPMAC.bfrom_saltedPmacMac_le,
    Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le,
    Cslib.Crypto.AIROM.SaltedPMAC.airom_saltedPmacMac_le_two,
    Cslib.Crypto.AIROM.SaltedPMAC.negligible_airom_saltedPmacMac
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive EUF-CMA (equivalently SUF-CMA for \
    deterministic MACs) security for bounded-length salted random-oracle PMAC \
    PMAC_H(a, k, msg) = H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i)))) in BF-ROM and \
    AI-ROM. Via a PRF-to-MAC reduction reducing to bfrom_saltedPmacPRF_le with PRF budget q + 1 \
    and bounding ideal random-function forgery by 1 / 2 ^ m via cylinderAcc_blindMacLoop_le and \
    Probability.PMF.sum_mul_le, bfrom_saltedPmacMac_le proves the unconditional (P, T)-BF-ROM \
    EUF-CMA bound P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 / 2 ^ m + \
    1 / 2 ^ m for all P, q, T, m, L : Nat (including P = 0, q = 0, T = 0, m = 0, and L = 0). \
    Lifting through Core yields concrete (S, T)-AI-ROM bounds (including the factor-2 regime \
    handling P = 0 when S = 0 and slack <= 0) and an asymptotic Negligible corollary for \
    polynomially bounded (q, T, L) whenever \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), 2 ^ n <= |K n|, and n <= m n, \
    with no separate lower bound on |Salt n|."

register_result "airom-salted-pmac-separation" where
  title := "AI-ROM preprocessing separation between salted and unsalted random-oracle PMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPMAC.advantage_unsaltedPmacPrfAdversary_ge,
    Cslib.Crypto.AIROM.SaltedPMAC.succProbability_unsaltedPmacMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedPMAC.salted_vs_unsalted_pmac_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_unsaltedPmacPrfAdversary,
    Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_unsaltedPmacMacAdversary
  ]
  review := .recorded
  scope := "Library-original preprocessing attack and concrete AI-ROM separation showing that \
    salting is necessary for random-oracle PMAC. Whenever |BitString m -> BitString m| <= 2 ^ S \
    and [b0] != m1, zero-RO-query table-lookup preprocessing adversaries (q = 2 for PRF, q = 1 \
    for EUF-CMA) break unsalted (Salt = Unit) single-block (L = 1) PMAC with PRF advantage at \
    least (2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|) - 1 / 2 ^ m and EUF-CMA forgery \
    probability at least (2 ^ m / |K|) * (1 - (1 - 1 / 2 ^ m) ^ |K|). Instantiating m = 5, \
    L = 1, K = BitString 5, S = 160, and T = 0 yields salted_vs_unsalted_pmac_separation: \
    unsalted PRF advantage >= 1 / 2 and EUF-CMA forgery probability >= 1 / 2, versus < 1 / 4 \
    for both games with Salt = BitString 32."
