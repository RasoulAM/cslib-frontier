/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPoW

/-!
# Collected results: Salted random-oracle partial-preimage and threshold PoW in BF-ROM and AI-ROM
-/

register_result "airom-salted-pow" where
  title := "Salted random-oracle partial-preimage and k-solution threshold PoW hardness in \
    BF-ROM and AI-ROM, with an unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_binom_le,
    Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_le,
    Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_sharp_le,
    Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoW_le,
    Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoWK_le,
    Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoWK_le_two,
    Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoW_le,
    Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoW_le_two,
    Cslib.Crypto.AIROM.SaltedPoW.negligible_airom_saltedPoWK,
    Cslib.Crypto.AIROM.SaltedPoW.negligible_airom_saltedPoW,
    Cslib.Crypto.AIROM.SaltedPoW.succProbability_unsaltedPoWK_eq,
    Cslib.Crypto.AIROM.SaltedPoW.salted_vs_unsalted_pow_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_saltedPoWExp,
    Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_saltedPoWKExp,
    Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_unsaltedPoWKAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of salted random-oracle \
    partial-preimage and k-distinct-solution threshold Proof-of-Work / Hashcash puzzle hardness \
    in the BF-ROM and AI-ROM, built on CslibFrontier.Crypto.Models.AIROM.Core. For a uniform \
    public salt a in K and target set Target in R of density p = |Target| / |R|, proves the exact \
    binomial-tail (P, T)-BF-ROM bound P / |K| + binomialAtLeast (T + k) k p, its closed-form \
    consequence P / |K| + ((T + k).choose k) * p ^ k, a sharpened bound \
    P / (k * |K|) + P * (T + k) * p / |K| + ((T + k).choose k) * p ^ k for 1 <= k, and the \
    single-solution specialization P / |K| + (T + 1) * |Target| / |R|. Lifts the closed-form \
    bounds (bfrom_saltedPoWK_le and bfrom_saltedPoW_le, not _binom_le or _sharp_le) to the \
    (S, T)-AI-ROM via presampling in both general-slack and factor-2 regimes, and proves \
    asymptotic Negligible bounds for polynomially bounded (S, T) whenever eventually 1 <= k n, \
    2^n <= |K n|, and 2^n * |Target n| <= |R n|. Finally, defines a zero-query unsalted \
    (K = Unit) adversary storing k distinct valid solutions whenever |Fin k -> X| <= 2 ^ S, \
    proves its exact success probability binomialAtLeast |X| k p against a uniform random oracle \
    (deterministic win on every oracle with at least k solutions), and instantiates a concrete \
    separation at k = 2, R = BitString 2, Target = {0}, X = Fin 32, S = 10, T = 0 (>= 3/4 \
    unsalted vs < 1/4 for K = BitString 12)."
