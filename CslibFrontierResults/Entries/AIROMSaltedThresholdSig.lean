/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig

/-!
# Collected results: Salted random-oracle threshold signatures in AI-ROM and BF-ROM
-/

register_result "airom-salted-threshold-sig-defs" where
  title := "Salted t-out-of-n threshold signature correctness, robustness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.verifyPartial_partialSign,
    Cslib.Crypto.AIROM.SaltedThresholdSig.verify_combine_partialSign,
    Cslib.Crypto.AIROM.SaltedThresholdSig.verify_combine_of_verifyPartial,
    Cslib.Crypto.AIROM.SaltedThresholdSig.combine_eq_of_verifyPartial_two
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_saltedThreshExp,
    Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_saltedThreshKoaExp
  ]
  review := .recorded
  scope := "Library-original formalization of salted t-out-of-n threshold BLS / threshold-FDH \
    signatures over a finite field F, Shamir.Params F Party (threshold quorum t = \
    params.threshold + 1, static corrupt coalition I of size < t), and bilinear pairing pair : \
    G0 -> G1 -> Gt with salted RO hash H(a, m) in G0. Covers partial signing (share * H(a, m)), \
    Lagrange coalition aggregation via Shamir.combine, partial and aggregate pairing verification, \
    exact completeness (verifyPartial_partialSign, verify_combine_partialSign), unconditional \
    robustness for arbitrary commitment vectors C (verify_combine_of_verifyPartial), \
    cross-coalition uniqueness (combine_eq_of_verifyPartial_two), adaptive q-partial-signing-query \
    EUF-CMA and key-only EUF-KOA experiments/games, and experiment query bounds ((q + 1) * (T + 1) \
    and T + 1)."

register_result "airom-salted-threshold-sig-bfrom-reduction" where
  title := "BF-ROM zero-loss threshold reduction for salted t-out-of-n threshold signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.bfrom_saltedThresh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.bfrom_saltedThreshKoa_le
  ]
  review := .recorded
  scope := "Concrete (P, T)-BF-ROM adaptive EUF-CMA and key-only EUF-KOA reductions for salted \
    t-out-of-n threshold signatures against any static corrupt coalition I subset J with J.card = \
    params.threshold (< t corrupt signers), where honest partial-signing queries log the signed \
    message (unqueried-message freshness). Uses Shamir.uniformOfFintype_map_restrict_share, \
    Shamir.Feldman.interpCoeffCommitOfShares_eq_commit, and \
    ThresholdPRF.simShareInExp_eq_share_smul for an exact zero-loss threshold-to-FDH bridge into \
    SaltedFDH.bfrom_saltedFdh_le / bfrom_saltedFdhKoa_le, reparameterized via scalar-table \
    equivalence to trapdoor-free co-CDH target games (saltedThreshCDHGame / \
    saltedThreshKoaCDHGame receiving only (sk * g0, sk * g1, y)), combined with a direct T = 0 \
    blind-MAC bound via SaltedSlice.cylinderAcc_blindMacLoop_le. \
    Proves P / |Salt| + 1 / |G0| + ((q + 1) * (2 * T)) * Pr[saltedThreshCDHGame] (EUF-CMA) and \
    P / |Salt| + 1 / |G0| + T * Pr[saltedThreshKoaCDHGame] (EUF-KOA), valid at all boundaries \
    P = 0, T = 0, q = 0, and |Salt| = 1."

register_result "airom-salted-threshold-sig-airom-bounds" where
  title := "AI-ROM presampling reduction steps and pure-ROM bounds for salted threshold signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_le_two_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_zero_le_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.negligible_airom_saltedThresh_of_cdh_le,
    Cslib.Crypto.AIROM.SaltedThresholdSig.negligible_airom_saltedThreshKoa_of_cdh_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone computational co-CDH security theorems) \
    lifting the BF-ROM reductions via airom_to_bfrom_search_of_le for 1 <= P and 0 < slack, plus \
    junk-free S = 0 pure-ROM corollaries (no P or slack, via airomGame_zero_advice_eq_bfromGame) \
    and sharp Filter.Eventually Negligible lifts. Exact positive sufficient asymptotic hypotheses: \
    PolynomiallyBounded q (EUF-CMA only), PolynomiallyBounded T, Negligible (S n / |Salt n|), \
    eventually 2 ^ n <= |Salt n|, eventually 2 ^ n <= |G0 n|, Negligible eps_cdh, and eventually \
    hCdhBound on saltedThreshCDHGame / saltedThreshKoaCDHGame (no size bounds needed on Party n, \
    G1 n, Gt n, or M n). Each theorem bounds the proof-built co-CDH target game directly without \
    an adversary efficiency class or reduction efficiency certificate; computational co-CDH \
    threshold EUF-CMA/EUF-KOA security remains open, and for T >= 1 hCdhBound requires P n < \
    |G0 n|. Closed T = 1 concrete (2-out-of-3 ZMod 257 in BF-ROM, AI-ROM, and S = 0 pure-ROM) and \
    asymptotic (prime-order 2-out-of-3 ZMod (p n)) non-vacuity witnesses appear in Bounds.lean."

register_result "airom-salted-threshold-sig-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for threshold signatures"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_unsaltedThreshForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedThresholdSig.succProbability_unsaltedThreshKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedThresholdSig.salted_vs_unsalted_threshold_sig_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_unsaltedThreshForgeAdversary,
    Cslib.Crypto.AIROM.SaltedThresholdSig.isQueryBounded_unsaltedThreshKoaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forgers (unsaltedThreshForgeAdversary and \
    unsaltedThreshKoaForgeAdversary) break unsalted (Salt = Unit) threshold signatures with exact \
    probability 1 whenever |G0| <= 2 ^ S (storing only H((), m0) in S advice bits, with no \
    injectivity assumption on g1 or pair). Yields the concrete 2-out-of-3 (t = 2, n = 3, I = {0}) \
    ZMod 17 separation witness salted_vs_unsalted_threshold_sig_separation (= 1 unsalted vs \
    < 1 / 4 with Salt = BitString 12, M = BitString 8, S = 5, q = 1, T = 0)."
