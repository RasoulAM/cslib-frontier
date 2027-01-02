/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC

/-!
# Collected results: Salted domain-separated CBC-MAC in AI-ROM and BF-ROM
-/

register_result "airom-salted-cbcmac-collision" where
  title := "Pairwise and multi-message collision bounds for a random-oracle CBC chain"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.prob_saltedCBCChain_eq_le,
    Cslib.Crypto.AIROM.prob_saltedCBCChain_not_nodup_le
  ]
  review := .recorded
  scope := "Library-original collision bounds for the inner random-oracle CBC chain \
    c_{i+1} = f0(c_i + m_i) starting from c_0 = 0 on variable-length messages of at most L \
    m-bit blocks in CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Collision. Splitting any \
    two distinct messages at their longest common prefix and analyzing fresh-query invariants \
    via cylinderAcc over uniformOracle yields the unconditional bound 3 * L ^ 2 / 2 ^ m \
    (prob_saltedCBCChain_eq_le), and a union bound over distinct pairs yields \
    msgs.length.choose 2 * 3 * L ^ 2 / 2 ^ m for any duplicate-free list of messages \
    (prob_saltedCBCChain_not_nodup_le)."

register_result "airom-salted-cbcmac-prf" where
  title := "BF-ROM and AI-ROM PRF security of salted domain-separated CBC-MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedCBCMAC_prf_le,
    Cslib.Crypto.AIROM.airom_saltedCBCMAC_prf_le,
    Cslib.Crypto.AIROM.airom_saltedCBCMAC_prf_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedCBCMAC_prf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedCBCMACQuery_run
  ]
  review := .recorded
  scope := "Library-original adaptive q-query PRF security proofs for salted domain-separated \
    CBC-MAC (EMAC) over BitString m blocks with messages of length at most L in \
    CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Security. A single salted random oracle \
    H(a, k, (isFinal, x)) separates the inner chain (false) and outer tag finalization (true). \
    Reusing CslibFrontier.Crypto.Models.AIROM.SaltedSlice for slice planting and key-hit \
    budgeting and bounding the blind real-vs-ideal gap by the inner-chain collision probability \
    gives the BF-ROM bound P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 * 3 * L ^ 2 / \
    2 ^ m (bfrom_saltedCBCMAC_prf_le), concrete and balanced square-root AI-ROM lifts \
    (airom_saltedCBCMAC_prf_le, airom_saltedCBCMAC_prf_le_sqrt), and asymptotic Negligible \
    security via Cslib.Crypto.Negligible.sqrt (negligible_airom_saltedCBCMAC_prf)."

register_result "airom-salted-cbcmac-ufcma" where
  title := "BF-ROM and AI-ROM UF-CMA unforgeability of salted domain-separated CBC-MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedCBCMAC_ufCma_le,
    Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le,
    Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le_two,
    Cslib.Crypto.AIROM.airom_saltedCBCMAC_ufCma_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedCBCMAC_ufCma
  ]
  review := .recorded
  scope := "Library-original adaptive q-signing-query EUF-CMA (coinciding with SUF-CMA for \
    deterministic MACs) unforgeability proofs for salted domain-separated CBC-MAC in \
    CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.UfCma. Reducing a q-signing-query forger to \
    a (q + 1)-query PRF distinguisher via ufToPrfOnline yields the BF-ROM bound \
    P / (|Salt| * |K|) + ((q + 2) * T) / |K| + (q + 1).choose 2 * 3 * L ^ 2 / 2 ^ m + 1 / 2 ^ m \
    (bfrom_saltedCBCMAC_ufCma_le), concrete, standard-regime, and balanced square-root AI-ROM \
    lifts (airom_saltedCBCMAC_ufCma_le, airom_saltedCBCMAC_ufCma_le_two, \
    airom_saltedCBCMAC_ufCma_le_sqrt), and asymptotic Negligible security via \
    Cslib.Crypto.Negligible.sqrt (negligible_airom_saltedCBCMAC_ufCma)."

register_result "airom-salted-cbcmac-separation" where
  title := "Salted vs. unsalted AI-ROM separation for multi-block CBC-MAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.succProbability_unsaltedCBCMAC_ufCma_ge,
    Cslib.Crypto.AIROM.advantage_unsaltedCBCMAC_prf_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_cbcmac_separation
  ]
  review := .recorded
  scope := "Library-original separation in CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC. \
    Conditioning on the inner domain (false) half of H and reusing \
    expected_image_card_uniformOracle and image_card_le_sum_extend from SaltedSlice yields \
    zero-RO-query preprocessing attacks breaking unsalted (Salt = Unit) CBC-MAC whenever \
    m * 2 ^ m <= S (succProbability_unsaltedCBCMAC_ufCma_ge, advantage_unsaltedCBCMAC_prf_ge). \
    Instantiating at m = 8, L = 2 (two-block messages), K = BitString 3, S = 2048, T = 0 gives \
    >= 1/2 unsalted versus < 1/4 salted with Salt = BitString 30 for both UF-CMA and PRF \
    (salted_vs_unsalted_cbcmac_separation)."
