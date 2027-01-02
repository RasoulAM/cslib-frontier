/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision

/-!
# Collected results: salted collision resistance in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-collision-resistance" where
  title := "Salted random-oracle collision resistance in the BF-ROM and AI-ROM, with an \
    unsalted zero-query separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCollision.bfrom_saltedRoCollision_le,
    Cslib.Crypto.AIROM.SaltedCollision.airom_saltedRoCollision_le,
    Cslib.Crypto.AIROM.SaltedCollision.airom_saltedRoCollision_le_two,
    Cslib.Crypto.AIROM.SaltedCollision.negligible_airom_saltedRoCollision,
    Cslib.Crypto.AIROM.SaltedCollision.succProbability_unsaltedCollision_eq_one
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedCollision.isQueryBounded_saltedRoCollisionExp,
    Cslib.Crypto.AIROM.SaltedCollision.isQueryBounded_unsaltedCollisionAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of salted collision \
    resistance for a random oracle H : K x X -> R in this library's BF-ROM / AI-ROM presampling \
    framework, in the spirit of the salted collision-resistance results of Coretti, Dodis, Guo, \
    and Steinberger (EUROCRYPT 2018; no theorem locator verified). The experiment samples a \
    uniform salt a, runs the online adversary on a, queries H (a, x) and H (a, x'), and accepts \
    iff x != x' and the answers agree. Proves the unconditional concrete (P, T)-BF-ROM bound \
    P / |K| + (T + 1)^2 / |R|, the concrete (S, T)-AI-ROM presampling lifts (general slack and \
    the regime (S + slack) * (T + 2) <= P giving 2 * (P / |K| + (T + 1)^2 / |R|) + 2^(-slack)), \
    the asymptotic Negligible corollary for polynomially bounded (S, T) with 2^n <= |K| and \
    2^n <= |R|, and a separation: with salt space Unit, |R| < |X|, and |X x X| <= 2^S, a \
    zero-query preprocessing adversary storing one collision succeeds with probability 1."
