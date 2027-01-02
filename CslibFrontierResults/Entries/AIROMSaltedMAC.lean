/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedMAC

/-!
# Collected results: Salted random-oracle MAC unforgeability in AI-ROM and BF-ROM
-/

register_result "airom-salted-mac-unforgeability" where
  title := "BF-ROM and AI-ROM unforgeability of a salted random-oracle MAC and unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedMac_le,
    Cslib.Crypto.AIROM.airom_saltedMac_le,
    Cslib.Crypto.AIROM.airom_saltedMac_le_two,
    Cslib.Crypto.AIROM.negligible_airom_saltedMac,
    Cslib.Crypto.AIROM.succProbability_unsaltedMacTableAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_mac_separation
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive chosen-message unforgeability (EUF-CMA, \
    which coincides with SUF-CMA for deterministic MACs) for the salted random-oracle MAC \
    H(a, k, m) in the BF-ROM and AI-ROM, built on the bit-fixing presampling engine in \
    CslibFrontier.Crypto.Models.AIROM.Core. An adaptive q-signing-query adversary carries \
    arbitrary private state State and makes at most T random-oracle queries per round; in \
    saltedMacExp q, the challenger samples a uniform public salt a and uniform secret key k, \
    answers up to q signing queries with H(a, k, m), and accepts a forgery (m, t) iff m was never \
    signed and H(a, k, m) = t. By slice-planting coupling against an independent uniform function \
    f : M -> R (using BitFixingOracle.toPMF_bind_update_uniform) and cylinder-acceptance bounds \
    from Core, bfrom_saltedMac_le proves the (P, T)-BF-ROM upper bound \
    P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|. Lifting through airom_to_bfrom_search_of_le \
    yields concrete (S, T)-AI-ROM bounds (airom_saltedMac_le, airom_saltedMac_le_two) and an \
    asymptotic Negligible bound (negligible_airom_saltedMac) for polynomially bounded (q, T) and \
    arbitrary advice S satisfying (S n + n + 1) * 2 ^ n <= |Salt n| * |K n|, 2 ^ n <= |K n|, \
    and 2 ^ n <= |R n|. Finally, unsaltedMacTableAdversary (zero online RO queries, one signing \
    query) breaks the unsalted Salt = Unit MAC whenever |R -> R| <= 2 ^ S with probability at \
    least (|R| / |K|) * (1 - (1 - 1 / |R|) ^ |K|) (succProbability_unsaltedMacTableAdversary_ge), \
    and salted_vs_unsalted_mac_separation instantiates a concrete separation at K = R = \
    BitString 3, M = Bool, S = 24, q = 1, T = 0 (>= 1/2 unsalted vs < 1/2 with Salt = \
    BitString 30)."
