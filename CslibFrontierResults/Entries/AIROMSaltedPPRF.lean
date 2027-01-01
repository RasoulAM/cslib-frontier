/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPPRF

/-!
# Collected results: Salted binary-tree GGM puncturable PRF in AI-ROM and BF-ROM
-/

register_result "airom-salted-pprf-security" where
  title := "BF-ROM and AI-ROM selective punctured pseudorandomness of a salted GGM PPRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedPprf_le,
    Cslib.Crypto.AIROM.airom_saltedPprf_le,
    Cslib.Crypto.AIROM.airom_saltedPprf_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedPprf
  ]
  corollaries := [
    Cslib.Crypto.AIROM.evalPunctured_eq_of_ne,
    Cslib.Crypto.AIROM.evalPunctured_self
  ]
  review := .recorded
  scope := "Library-original formalization of a depth-d salted binary-tree GGM puncturable PRF \
    over a random oracle H : Salt x K x Bool -> K in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.{Defs,Hybrid,Security}, built directly on \
    CslibFrontier.Crypto.Models.AIROM.Core and CslibFrontier.Crypto.Models.AIROM.SaltedSlice. \
    punctureKey reveals the punctured point xstar and its d sibling co-path nodes, and \
    evalPunctured_eq_of_ne proves exact agreement with evalPPRF on every x != xstar while \
    evalPunctured_self returns none at xstar. A two-sided hybrid over the d on-path nodes via \
    bfrom_slice_avg_le yields the (P, T)-BF-ROM selective punctured pseudorandomness bound \
    2 * d * (P / (|Salt| * |K|) + T / |K|) + d * (d - 1) / |K| (bfrom_saltedPprf_le). Lifting \
    through airom_to_bfrom_distinguish_of_le gives linear (airom_saltedPprf_le) and balanced \
    square-root (airom_saltedPprf_le_sqrt) (S, T)-AI-ROM bounds, plus an asymptotic Negligible \
    corollary (negligible_airom_saltedPprf) for polynomially bounded (d, T) under \
    S n * 2 ^ n <= |Salt n| * |K n| and 2 ^ n <= |K n| with no separate salt-size hypothesis."

register_result "airom-salted-pprf-separation" where
  title := "Salted vs. unsalted AI-ROM separation for a binary-tree GGM puncturable PRF"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedPprfTableAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_pprf_separation
  ]
  review := .recorded
  scope := "Library-original separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPPRF.Separation. The zero-RO-query preprocessing \
    adversary unsaltedPprfTableAdversary breaks the unsalted Salt = Unit depth-1 GGM PPRF \
    whenever |K -> K| <= 2 ^ S with advantage at least \
    1 - (1 - 1 / |K|) ^ |K| - 1 / |K| (advantage_unsaltedPprfTableAdversary_ge), yielding the \
    concrete separation salted_vs_unsalted_pprf_separation on K = BitString 3, d = 1, S = 24, \
    T = 0 (>= 1/2 unsalted vs < 1/4 salted with Salt = BitString 30)."
