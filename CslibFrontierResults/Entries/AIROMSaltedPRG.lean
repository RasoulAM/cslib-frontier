/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPRG

/-!
# Collected results: Salted random oracle PRG bounds in AI-ROM

Result registry entry for concrete BF-ROM and AI-ROM distinguishing bounds on salted random oracle
PRGs `H(a, s)`, the asymptotic preprocessing-defeat lift, the Unit-salt embedding, and the
unsalted zero-query fixed-advice separation witness in
`CslibFrontier.Crypto.Models.AIROM.SaltedPRG`.
-/

section
open Cslib.Crypto.AIROM

register_result "airom-salted-prg-distinguishing-bounds" where
  title := "Salted random oracle PRG distinguishing bounds in BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    bfrom_saltedPRG_slice_le,
    bfrom_saltedPRG_le,
    bfromMaxAdvantage_saltedPRG_le,
    airom_saltedPRG_exp_le,
    airom_saltedPRG_le,
    airom_saltedPRG_le_balanced,
    airom_saltedPRG_le_defeat,
    negligible_airom_saltedPRG,
    liftUnitSaltPRGAdversary_isQueryBounded,
    saltedPRGRealGame_liftUnitSalt,
    saltedPRGIdealGame_liftUnitSalt,
    unsaltedPRGImageAdversary_isQueryBounded,
    succProbability_roPRGRealGame_imageAdversary,
    succProbability_roPRGIdealGame_imageAdversary_le,
    advantage_roPRG_imageAdversary_ge
  ]
  scope := "Library-original formalization in CslibFrontier's AI-ROM / BF-ROM framework \
    (background: Coretti-Dodis-Guo-Steinberger 2018 on bit-fixing presampling and salting in the \
    AI-ROM; no specific PRG theorem locator claimed). For finite nonempty salt space A, seed space \
    D, and output space R over oracle H : A x D -> R, proves per-salt and uniform-salt \
    (P, T)-BF-ROM PRG distinguishing bounds (|{p in O.fixed | p.1 = a}| + T) / |D| and \
    (P / |A| + T) / |D| via single-point sensitivity (pointUpdate_sensitivity_le) and unfixed \
    coordinate resampling (BitFixingOracle.toPMF_bind_update_uniform). Lifts through \
    airom_to_bfrom_distinguish_exp_of_le and airom_to_bfrom_distinguish_of_le to concrete \
    (S, T)-AI-ROM bounds, balances P to obtain \
    T / |D| + 3 * sqrt((S + slack) * (T + 1) / (|A| * |D|)) + 1 / (|A| * |D|) + 2 ^ (-slack), \
    derives the preprocessing-defeat bound T / |D| + 3 / sqrt(|D|) + 1 / (|A| * |D|) + \
    2 ^ (-slack) when (S + slack) * (T + 1) <= |A|, and lifts asymptotically to Negligible PRG \
    distinguishing advantage with no polynomial bound on advice S n (provided T is polynomially \
    bounded, 2 ^ n <= |D n|, and (S n + (n + 1)) * (T n + 1) <= |A n|). Also embeds unsalted \
    PRG games at A = Unit and proves a zero-query fixed-advice separation witness when |R| <= S \
    with advantage at least 1 - |D| / |R| in the unsalted real-vs-ideal game (including concrete \
    length-expanding separation BitString 12 -> BitString 13 with S = 8192 and A = BitString 22, \
    plus a concrete saltedPRGRealExp != saltedPRGIdealExp witness). Query-bounded \
    information-theoretic model with deterministic offline preprocessing (no runtime bound)."
  review := .recorded
  reviewNote := "Self-checked library-original formalization (original := true, sources := []); \
    independent non-author review pending."

end
