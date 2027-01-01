/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH

/-!
# Collected results: Salted Full-Domain Hash unforgeability in AI-ROM and BF-ROM
-/

register_result "airom-salted-fdh-bfrom-reduction" where
  title := "BF-ROM Bellare-Rogaway reduction for salted Full-Domain Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFDH.bfrom_saltedFdh_le,
    Cslib.Crypto.AIROM.SaltedFDH.bfrom_saltedFdhKoa_le
  ]
  review := .recorded
  scope := "Library-original formalization of adaptive q-signing-query EUF-CMA and key-only \
    EUF-KOA security for salted Full-Domain Hash signatures Sign(pk, a, m) = (a, (f pk).symm \
    (H (a, m))) over an abstract keyed trapdoor permutation family f : PK -> Equiv X X in the \
    (P, T)-BF-ROM. On every salt a not touching O.fixed (all but at most P / |Salt| salts), \
    BitFixingOracle.toPMF_bind_bind_extend decouples the salt-a slice into an independent uniform \
    oracle m |-> f pk (r m), enabling trapdoor-free signing via r m. Partitioning winning \
    forgeries into unqueried forgeries (<= 1 / |X|) and queried forgeries at one of at most \
    (q + 1) * T fresh salt-a RO queries proves P / |Salt| + 1 / |X| + ((q + 1) * T) * \
    Pr[saltedFdhTargetInvertGame] (bfrom_saltedFdh_le) and T * Pr[saltedFdhKoaTargetInvertGame] \
    for EUF-KOA (bfrom_saltedFdhKoa_le), handling P = 0, T = 0, and q = 0 cleanly."

register_result "airom-salted-fdh-airom-bounds" where
  title := "AI-ROM presampling reduction steps for salted Full-Domain Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdh_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdh_le_two_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdhKoa_le_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedFDH.airom_saltedFdhKoa_le_two_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedFDH.negligible_airom_saltedFdh_of_targetInvert_le,
    Cslib.Crypto.AIROM.SaltedFDH.negligible_airom_saltedFdhKoa_of_targetInvert_le
  ]
  review := .recorded
  scope := "Intermediate reduction steps (not standalone security theorems) lifting the BF-ROM \
    Bellare-Rogaway reductions through airom_to_bfrom_search_of_le to concrete (S, T)-AI-ROM \
    bounds (airom_saltedFdh_le_of_targetInvert_le, airom_saltedFdh_le_two_of_targetInvert_le, \
    airom_saltedFdhKoa_le_of_targetInvert_le, airom_saltedFdhKoa_le_two_of_targetInvert_le) and \
    asymptotic Negligible bounds (negligible_airom_saltedFdh_of_targetInvert_le, \
    negligible_airom_saltedFdhKoa_of_targetInvert_le) under Filter.Eventually hypotheses. Each \
    theorem assumes a bound directly on the proof-built Bellare-Rogaway target-inversion game \
    (saltedFdhTargetInvertGame / saltedFdhKoaTargetInvertGame), which embeds saltedFdhSimLoop and \
    saltedFdhPlantOracle without an adversary efficiency class or inverter efficiency witness; \
    computational TDP/OWP EUF-CMA and EUF-KOA security of salted FDH remain open. For T >= 1, \
    hInvBound requires P n < |X n| (at P n >= |X n| with PK = Unit, O can fix (f n ()).symm on \
    an auxiliary salt a0 != a to invert at T = 2). Closed non-vacuity witnesses cover T = 0 \
    (canonical n-bit parameters and S n <= 2 ^ n with 2n-bit salts) and T = 1 (via \
    succProbability_saltedFdhTargetInvertGame_const, exercising ((q + 1) * T) * eps_inv > 0)."

register_result "airom-salted-fdh-unsalted-separation" where
  title := "Unsalted preprocessing forgery attack and salted separation for Full-Domain Hash"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFDH.succProbability_unsaltedFdhForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedFDH.succProbability_unsaltedFdhKoaForgeAdversary_eq_one,
    Cslib.Crypto.AIROM.SaltedFDH.salted_vs_unsalted_fdh_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_unsaltedFdhForgeAdversary,
    Cslib.Crypto.AIROM.SaltedFDH.isQueryBounded_unsaltedFdhKoaForgeAdversary
  ]
  review := .recorded
  scope := "Zero-RO-query preprocessing forgers (unsaltedFdhForgeAdversary and \
    unsaltedFdhKoaForgeAdversary) break unsalted (Salt = Unit) Full-Domain Hash with exact \
    probability 1 whenever |PK -> X| <= 2 ^ S, yielding the concrete separation witness \
    salted_vs_unsalted_fdh_separation (= 1 unsalted vs < 1 / 8 with Salt = BitString 16 for every \
    bijection f : Unit -> Equiv (BitString 8) (BitString 8) at S = 8, q = 1, T = 0)."
