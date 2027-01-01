/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedTCR

/-!
# Collected results: salted target collision resistance in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-target-collision-resistance" where
  title := "Salted random-oracle target collision and second-preimage resistance in the \
    BF-ROM and AI-ROM, with an unsalted zero-query separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTCR.bfrom_saltedSpr_le,
    Cslib.Crypto.AIROM.SaltedTCR.bfrom_saltedTcr_le,
    Cslib.Crypto.AIROM.SaltedTCR.airom_saltedSpr_le,
    Cslib.Crypto.AIROM.SaltedTCR.airom_saltedSpr_le_two,
    Cslib.Crypto.AIROM.SaltedTCR.negligible_airom_saltedSpr,
    Cslib.Crypto.AIROM.SaltedTCR.airom_saltedTcr_le,
    Cslib.Crypto.AIROM.SaltedTCR.airom_saltedTcr_le_two,
    Cslib.Crypto.AIROM.SaltedTCR.negligible_airom_saltedTcr,
    Cslib.Crypto.AIROM.SaltedTCR.succProbability_unsaltedTcr_eq_one,
    Cslib.Crypto.AIROM.SaltedTCR.salted_vs_unsalted_tcr_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_saltedSprExp,
    Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_saltedTcrExp,
    Cslib.Crypto.AIROM.SaltedTCR.isQueryBounded_unsaltedTcrAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of salted target collision \
    resistance (UOWHF) and random-target second-preimage resistance for a random oracle \
    H : K x X -> R in this library's BF-ROM / AI-ROM presampling framework from \
    CslibFrontier.Crypto.Models.AIROM.Core. For random-target second-preimage resistance \
    (saltedSprExp, saltedSprGame), the challenger samples uniform salt a <- K and uniform target \
    x <- X and accepts x' != x with H (a, x) = H (a, x'); bfrom_saltedSpr_le proves the \
    (P, T)-BF-ROM bound P / (|K| * |X|) + P / (|K| * |R|) + (T + 1) / |R|, replacing the \
    quadratic birthday term (T + 1)^2 / |R| of SaltedCollision with the linear term (T + 1) / |R| \
    and shrinking P / |K| by min(|X|, |R|) up to a factor of 2. For two-stage TCR / UOWHF \
    (saltedTcrExp, saltedTcrGame), stage 1 commits to target x and state st before a uniform \
    salt a <- K is revealed and stage 2 outputs x'; bfrom_saltedTcr_le proves the asymmetric \
    (P, T_1, T_2)-BF-ROM bound (P + T_1) / |K| + (T_2 + 1) / |R| (charging T_1 / |K| for \
    stage-1 queries hitting the uniform salt a, matching O(S * T / |K| + T / |R|) in AI-ROM). \
    Lifting via airom_to_bfrom_search_of_le yields concrete and asymptotic AI-ROM bounds \
    (negligible_airom_saltedSpr requires only \
    (S n + n + 1) * 2 ^ n <= |K n| * min(|X n|, |R n|) and 2 ^ n <= |R n| for polynomial T; \
    negligible_airom_saltedTcr covers polynomial (S, T) with 2 ^ n <= |K n| and 2 ^ n <= |R n|). \
    Also proves an unsalted (K = Unit) fixed-advice separation witness: a zero-query \
    colliding-pair adversary breaks two-stage TCR with probability 1 when |R| < |X| and \
    |X x X| <= 2 ^ S (= 1 vs < 1 / 4 for R = BitString 4, X = Fin 17, S = 9, T = 0, and \
    K = BitString 20)."
