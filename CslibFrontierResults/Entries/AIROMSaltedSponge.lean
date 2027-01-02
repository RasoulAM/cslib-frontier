/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSponge

/-!
# Collected results: salted sponge security in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-sponge-collision" where
  title := "BF-ROM and AI-ROM collision resistance of a salted sponge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSponge.bfrom_saltedSpongeCollision_le,
    Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongeCollision_le,
    Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongeCollision_le_two,
    Cslib.Crypto.AIROM.SaltedSponge.negligible_airom_saltedSpongeCollision
  ]
  review := .recorded
  scope := "Library-original formalization of collision resistance for a salted ideal-\
    transformation sponge hash over rate R, capacity C, and public salt Salt, built on \
    Cslib.Crypto.Sponge and the AI-ROM / BF-ROM presampling engine in \
    CslibFrontier.Crypto.Models.AIROM.Core. Under oracle H : Salt x (R x C) -> R x C with uniform \
    public salt (a, c0) in Salt x C and initial state (0, c0), proves the unconditional \
    (P, T)-BF-ROM collision bound \
    (q + 1) * P / (|Salt| * |C|) + q * (q - 1) / (2 * |R|) + q * (q + 1) / (2 * |C|) \
    (q = T + 2 * L) via a generalized Claim 7.8 ([KatzLindell2020], Section 7.3.3) reduction \
    and cylinder-level bad-event analysis. Reduces pointwise to the first output block before \
    presampling so the AI-ROM bounds depend only on T + 2 * L (independent of k) and lifts to \
    (S, T)-AI-ROM adversaries for arbitrary real slack (including slack <= 0). Establishes an \
    asymptotic Negligible corollary requiring polynomially bounded (T, L) (no k bound) and \
    S lam * 2 ^ lam <= |Salt lam| * |C lam|, admitting canonical lam-bit salt and capacity at \
    both S = 0 and S = 2 ^ lam."

register_result "airom-salted-sponge-preimage" where
  title := "BF-ROM and AI-ROM random-target preimage resistance of a salted sponge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSponge.bfrom_saltedSpongePreimage_le,
    Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongePreimage_le,
    Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongePreimage_le_two,
    Cslib.Crypto.AIROM.SaltedSponge.negligible_airom_saltedSpongePreimage
  ]
  review := .recorded
  scope := "Library-original formalization of random-target preimage resistance for the salted \
    ideal-transformation sponge hash over rate R, capacity C, and public salt Salt under oracle \
    H : Salt x (R x C) -> R x C with uniform public salt (a, c0) in Salt x C and uniform \
    (k + 1)-block target y. Proves the unconditional (P, T)-BF-ROM bound \
    P / (|Salt| * |R|) + (T + L) / |R| (holding even for trivial C), reduces pointwise to the \
    first output block before presampling so the AI-ROM bounds depend only on T + L (independent \
    of k), lifts to (S, T)-AI-ROM adversaries for arbitrary real slack (including slack <= 0), \
    and proves an asymptotic Negligible corollary requiring polynomially bounded (T, L) (no k \
    bound) and S lam * 2 ^ lam <= |Salt lam| * |R lam|."

register_result "airom-salted-sponge-separation" where
  title := "Unsalted preprocessing attacks and concrete separation for the salted sponge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSponge.succProbability_unsaltedSpongeTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedSponge.half_le_succProbability_unsaltedSpongePreimage,
    Cslib.Crypto.AIROM.SaltedSponge.salted_vs_unsalted_sponge_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedSponge.isQueryBounded_unsaltedSpongeTableAdversary,
    Cslib.Crypto.AIROM.SaltedSponge.isQueryBounded_unsaltedSpongePreimageAdversary,
    Cslib.Crypto.AIROM.SaltedSponge.exists_sponge_collision_of_card_lt,
    Cslib.Crypto.AIROM.SaltedSponge.isSpongePadding_sepPad
  ]
  review := .recorded
  scope := "Zero-online-query preprocessing attacks on the unsalted (Salt = Unit) sponge and a \
    concrete separation witness. Storing colliding pairs for a capacity subset K yields \
    collision probability >= |K| / |C| when every (H, c0) with c0 in K admits a collision; \
    storing a preimage table C -> R -> R for the single-block sponge yields preimage probability \
    >= 1 / 2 via toOuterMeasure_iid_forall and one_sub_pow_le_half. At R = C = BitString 8, \
    M = Bool x BitString 8, pad = sepPad (IsSpongePadding, L = 2), k = 0, S = 2304, T = 0, the \
    unsalted sponge is broken with probability >= 1 / 2 while every (2304, 0)-AI-ROM adversary \
    against the salted sponge with Salt = BitString 20 has collision probability < 1 / 4."
