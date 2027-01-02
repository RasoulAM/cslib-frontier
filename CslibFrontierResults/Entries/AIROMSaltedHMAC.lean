/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedHMAC

/-!
# Collected results: Salted nested domain-separated HMAC PRF and EUF-CMA in AI-ROM and BF-ROM
-/

register_result "airom-salted-hmac-prf" where
  title := "BF-ROM and AI-ROM PRF bounds for salted nested domain-separated HMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHMAC.bfrom_saltedHmacPRF_le,
    Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le,
    Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacPRF_le_sqrt,
    Cslib.Crypto.AIROM.SaltedHMAC.negligible_airom_saltedHmacPRF
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive PRF security for single-key salted nested \
    domain-separated HMAC HMAC_H(a, k, m) = H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m))) \
    over a salted random oracle H : Salt x Bool x K x (Tag + M) -> Tag in the BF-ROM and AI-ROM, \
    built on CslibFrontier.Crypto.Models.AIROM.{Core,SaltedSlice,AdaptivePRF,Composition}. The \
    domain bit Bool separates inner (false, ipad) and outer (true, opad) calls, and Tag + M \
    separates outer tags from arbitrary finite messages M. Reusing \
    BitFixingOracle.toPMF_bind_bind_extend, identicalUntilBad_latchHandler, \
    bind_uniformOfFintype_map_true_le, toOuterMeasure_uniformOfFintype_mem_list_le, \
    AdaptivePRF.{compilePrfLoop_spec, uniformOracle_sum_split}, and \
    Composition.advantage_compose_twoUniversal_le yields the unconditional (P, T)-BF-ROM PRF \
    bound P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |Tag| for all P, q, T : Nat \
    (including P = 0, q = 0, T = 0). Lifting through Core yields concrete (S, T)-AI-ROM bounds \
    (including the balanced square-root regime) \
    and an asymptotic Negligible corollary for polynomially bounded (q, T) whenever \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), 2 ^ n <= |K n|, and \
    2 ^ n <= |Tag n| (accepting canonical Salt n = K n = Tag n = BitString n with S n <= 2 ^ n)."

register_result "airom-salted-hmac-eufcma" where
  title := "BF-ROM and AI-ROM EUF-CMA bounds for salted nested domain-separated HMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHMAC.bfrom_saltedHmacMac_le,
    Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacMac_le,
    Cslib.Crypto.AIROM.SaltedHMAC.airom_saltedHmacMac_le_two,
    Cslib.Crypto.AIROM.SaltedHMAC.negligible_airom_saltedHmacMac
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive EUF-CMA (equivalently SUF-CMA for \
    deterministic MACs) security for single-key salted nested domain-separated HMAC \
    HMAC_H(a, k, m) = H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m))) in the BF-ROM and AI-ROM. \
    Via a PRF-to-MAC reduction reducing to bfrom_saltedHmacPRF_le with PRF budget q + 1 and \
    bounding ideal random-function forgery by 1 / |Tag| via cylinder acceptance and \
    Probability.PMF.sum_mul_le, bfrom_saltedHmacMac_le proves the unconditional (P, T)-BF-ROM \
    EUF-CMA bound P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 / |Tag| + 1 / |Tag| \
    for all P, q, T : Nat (including P = 0, q = 0, T = 0). Lifting through Core yields concrete \
    (S, T)-AI-ROM bounds (including multiplicative-factor-2 slack) and an asymptotic Negligible \
    corollary for polynomially bounded (q, T) whenever \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), 2 ^ n <= |K n|, and \
    2 ^ n <= |Tag n| (accepting canonical Salt n = K n = Tag n = BitString n with S n <= 2 ^ n)."

register_result "airom-salted-hmac-separation" where
  title := "AI-ROM preprocessing separation between salted and unsalted nested HMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedHMAC.advantage_unsaltedHmacPrfAdversary_ge,
    Cslib.Crypto.AIROM.SaltedHMAC.succProbability_unsaltedHmacMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedHMAC.salted_vs_unsalted_hmac_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_unsaltedHmacPrfAdversary,
    Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_unsaltedHmacMacAdversary
  ]
  review := .recorded
  scope := "Library-original preprocessing attack and concrete AI-ROM separation showing that \
    salting is necessary for nested domain-separated HMAC. Whenever |Tag -> Tag| <= 2 ^ S and \
    m0 != m1, zero-RO-query table-lookup preprocessing adversaries (q = 2 for PRF, q = 1 for \
    EUF-CMA) break unsalted (Salt = Unit) HMAC with PRF advantage at least \
    (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|) - 1 / |Tag| and EUF-CMA forgery probability at \
    least (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|). Instantiating K = Tag = BitString 5, \
    M = Bool, S = 160, and T = 0 yields salted_vs_unsalted_hmac_separation: unsalted PRF \
    advantage >= 1 / 2 and EUF-CMA forgery probability >= 1 / 2, versus < 1 / 4 for both games \
    with Salt = BitString 32."
