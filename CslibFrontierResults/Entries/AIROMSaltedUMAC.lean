/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedUMAC

/-!
# Collected results: Salted Nonce-Based UMAC EUF-CMA and Separations in AI-ROM and BF-ROM
-/

register_result "airom-salted-umac-eufcma" where
  title := "BF-ROM and AI-ROM nonce-respecting EUF-CMA bounds for salted UMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUMAC.bfrom_saltedUmacMac_le,
    Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le,
    Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le_two,
    Cslib.Crypto.AIROM.SaltedUMAC.airom_saltedUmacMac_le_pure,
    Cslib.Crypto.AIROM.SaltedUMAC.negligible_airom_saltedUmacMac
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacVerify_saltedUmacTag,
    Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop_prob_le
  ]
  review := .recorded
  scope := "Library-original formalization of salted random-oracle nonce-based UMAC \
    (Wegman-Carter-Shoup MAC) over a salted random oracle H : Salt x (K + (K x N)) -> KH x Tag, \
    an additive group `Tag` (including BitString mLen and ZMod p), and an \
    eps-Delta-universal (eps-AXU) hash family h : KH -> M -> Tag for arbitrary message type M \
    with [DecidableEq M] (no [Finite M] assumption). Tag generation computes \
    h (H (a, hashKey k)).1 m + (H (a, tagPad (k, nonce))).2, and \
    saltedUmacVerify_saltedUmacTag proves exact verification correctness. The adaptive \
    q-signing-query EUF-CMA game explicitly enforces nonce uniqueness by returning none on \
    repeated signing nonces. Reusing Core (airom_to_bfrom_search_of_le, \
    airomGame_zero_advice_eq_bfromGame), SaltedSlice (bfrom_slice_avg_le, abs_plant_step_le, \
    sum_evalFlag_le, sum_uniformOracle_sumElim), AXUCylinder (axuAvgCyl, axuAvgCyl_sample_le, \
    axuAvgCyl_fresh_eq, axuAvgCyl_forge_le), and AdaptivePRF \
    (AdaptivePRF.saltedKeyedPairEquiv, BitFixingOracle.sum_toReal_reindex, \
    AdaptivePRF.airom_search_le_two_of_le), blindUmacTagLoop_prob_le \
    bounds the ideal-pad step by max eps (1 / |Tag|), bfrom_saltedUmacMac_le yields the \
    unconditional (P, T)-BF-ROM bound \
    P / (|Salt| * |K|) + ((q + 1) * T) / |K| + max eps (1 / |Tag|), airom_saltedUmacMac_le \
    lifts to (S, T)-AI-ROM for 1 <= P and 0 < slack, airom_saltedUmacMac_le_two proves the \
    factor-2 regime (S + slack) * ((q + 1) * (T + 2)) <= P, airom_saltedUmacMac_le_pure gives \
    the junk-free S = 0 pure-ROM corollary, and negligible_airom_saltedUmacMac lifts under \
    PolynomiallyBounded q, PolynomiallyBounded T, \
    Negligible (fun n => (S n : NNReal) / (|Salt n| * |K n|)), \
    Negligible (fun n => (|K n| : NNReal)^(-1)), Negligible (fun n => (|Tag n| : NNReal)^(-1)), \
    eventual eps n-Delta-universality, Negligible eps, and eventual T n-query boundedness."

register_result "airom-salted-umac-separation" where
  title := "AI-ROM unsalted and eps_uhf-vs-eps_axu separations for salted UMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedUMAC.succProbability_unsaltedUmacMacAdversary_ge,
    Cslib.Crypto.AIROM.SaltedUMAC.salted_vs_unsalted_umac_separation,
    Cslib.Crypto.AIROM.SaltedUMAC.succProbability_uhfOnlyUmacAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedUMAC.salted_cwmac_vs_umac_uhf_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedUMAC.isQueryBounded_unsaltedUmacMacAdversary,
    Cslib.Crypto.AIROM.SaltedUMAC.isDeltaUniversalHash_umacXorAxuHash,
    Cslib.Crypto.AIROM.SaltedUMAC.isUniversalHash_umacUhfHash,
    Cslib.Crypto.AIROM.SaltedUMAC.not_isDeltaUniversalHash_umacUhfHash,
    Cslib.Crypto.AIROM.SaltedUMAC.isQueryBounded_uhfOnlyUmacAdversary
  ]
  review := .recorded
  scope := "Library-original AI-ROM preprocessing and hash-assumption separations for salted \
    UMAC. For unsalted UMAC (Salt = Unit), whenever |Tag -> Tag| <= 2 ^ S and m0 != m1, the \
    zero-RO-query one-signing-query adversary unsaltedUmacMacAdversary (reusing \
    AdaptivePRF.expected_image_card_of_equiv_prod and SaltedSlice table helpers) forges with \
    probability at least (|Tag| / |K|) * (1 - (1 - 1 / |Tag|) ^ |K|), giving \
    salted_vs_unsalted_umac_separation over BitString 5 with umacXorAxuHash 5 (>= 1 / 2 \
    unsalted vs < 1 / 4 with Salt = BitString 32). For the eps_uhf-vs-eps_axu separation, \
    umacUhfHash (polyHash on 1-block messages over ZMod 37) is 1 / 37-universal \
    (IsUniversalHash) but not eps-Delta-universal for any eps < 1; in pure ROM (S = 0, T = 0), \
    SaltedCWMAC achieves EUF-CMA forgery probability < 1 / 16 while uhfOnlyUmacAdversary \
    breaks SaltedUMAC with probability 1. Closed non-vacuity examples verify T = 1 bounds \
    strictly below 1 and asymptotic Negligible instantiation over BitString."
