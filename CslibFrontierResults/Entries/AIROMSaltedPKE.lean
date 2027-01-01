/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPKE

/-!
# Collected results: Salted random-oracle public-key encryption IND-CPA in AI-ROM and BF-ROM
-/

register_result "airom-salted-pke-bfrom" where
  title := "BF-ROM IND-CPA and IND$-CPA bounds for salted random-oracle hashed-trapdoor PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedPKEIdeal_eq_uniform_of_bijective,
    Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le,
    Cslib.Crypto.AIROM.bfrom_saltedPKERealUniform_le,
    Cslib.Crypto.AIROM.bfrom_saltedPKELR_le,
    Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le_invert,
    Cslib.Crypto.AIROM.bfrom_saltedPKELR_le_invert,
    Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le_stage2,
    Cslib.Crypto.AIROM.bfrom_saltedPKELR_le_stage2
  ]
  corollaries := [
    Cslib.Crypto.AIROM.saltedPKEDecrypt_encrypt,
    Cslib.Crypto.AIROM.saltedPKEDecrypt_encrypt_of_bijective,
    Cslib.Crypto.AIROM.succProbability_saltedPKEHit_le_invert,
    Cslib.Crypto.AIROM.bfrom_saltedPKEHit_eq_invert_of_injective,
    Cslib.Crypto.AIROM.succProbability_saltedPKEHit_le_stage2,
    Cslib.Crypto.AIROM.succProbability_saltedPKEHit_eq_zero_of_zero_queries
  ]
  review := .recorded
  scope := "Library-original formalization of salted hashed-trapdoor (Bellare-Rogaway-style) \
    public-key encryption Enc(a, pk, m) = (f pk r, m + H(a, pk, r)) over BitString mLen and an \
    abstract family f : PK -> R -> C in CslibFrontier.Crypto.Models.AIROM.SaltedPKE.{Defs,BFROM}. \
    Decryption is exact whenever inv is a left inverse of f pk (saltedPKEDecrypt_encrypt). For \
    every P, T : Nat and arbitrary key generator pkGen : ProbComp PK, reprogramming unfixed \
    triples (a, pk, r) not in O.fixed via BitFixingOracle.toPMF_bind_update_uniform and applying \
    identicalUntilBad_latchHandler yields P / (|Salt| * |R|) + Pr[Hit] (real-vs-ideal and, for \
    bijective f pk, real-vs-uniform IND$-CPA) and P / (|Salt| * |R|) + 2 * Pr[Hit] \
    (left-vs-right IND-CPA, charging presampled triples once), together with the one-wayness \
    preimage-extraction bounds (saltedPKEInvertExperiment) and the T / |R| stage-1/stage-2 split."

register_result "airom-salted-pke-airom" where
  title := "Concrete and asymptotic AI-ROM IND-CPA bounds for salted random-oracle PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.airom_saltedPKERealIdeal_le,
    Cslib.Crypto.AIROM.airom_saltedPKERealIdeal_le_invert,
    Cslib.Crypto.AIROM.airom_saltedPKERealUniform_le,
    Cslib.Crypto.AIROM.airom_saltedPKELR_le,
    Cslib.Crypto.AIROM.airom_saltedPKELR_le_invert,
    Cslib.Crypto.AIROM.negligible_airom_saltedPKERealIdeal,
    Cslib.Crypto.AIROM.negligible_airom_saltedPKELR
  ]
  corollaries := [
    Cslib.Crypto.AIROM.negligible_airom_saltedPKERealIdeal_of_invert,
    Cslib.Crypto.AIROM.negligible_airom_saltedPKELR_of_invert
  ]
  review := .recorded
  scope := "Library-original AI-ROM lift in CslibFrontier.Crypto.Models.AIROM.SaltedPKE.AIROM \
    combining the BF-ROM bounds with airom_to_bfrom_distinguish_of_le for every 1 <= P and \
    0 < slack (with total experiment query count 2 * T + 1), yielding concrete general-(P, slack) \
    bounds for real-vs-ideal, real-vs-uniform, and left-vs-right IND-CPA in both seed-hitting and \
    one-wayness forms, plus asymptotic Negligible lifts via negligible_iff_eventually_le_inv_pow \
    over the polynomial-factor bit-fixing budget family \
    P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)."

register_result "airom-salted-pke-separation" where
  title := "Salted vs. unsalted AI-ROM separation for random-oracle hashed-trapdoor PKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.advantage_unsaltedPKETableAdversary_realIdeal_eq,
    Cslib.Crypto.AIROM.advantage_unsaltedPKETableAdversary_lr_eq,
    Cslib.Crypto.AIROM.salted_vs_unsalted_pke_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedPKETableAdversary
  ]
  review := .recorded
  scope := "Library-original unsalted preprocessing break and concrete separation in \
    CslibFrontier.Crypto.Models.AIROM.SaltedPKE. For Salt = Unit, whenever |PK| * |C| <= S and \
    f pk is injective on the support of pkGen, unsaltedPKETableAdversary makes zero online \
    random-oracle queries and achieves exact advantage 1 / 2 (real-vs-ideal) and 1 \
    (left-vs-right IND-CPA). Instantiated at PK = Bool, R = C = BitString 2, mLen = 1, S = 8, \
    T = 0, salted_vs_unsalted_pke_separation shows these breaks against Salt = BitString 20 \
    where every (8, 0)-AI-ROM adversary achieves advantage strictly below 1 / 4 in both games."
