/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedSectorEnc.Separation

/-!
# Collected results: Salted RO sector-tweakable stream encryption in AI-ROM and BF-ROM
-/

register_result "airom-salted-sector-enc-defs" where
  title := "Salted RO sector-tweakable stream encryption definitions, correctness, and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSectorEnc.decrypt_encrypt,
    Cslib.Crypto.AIROM.SaltedSectorEnc.run_querySectorM,
    Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_querySectorM,
    Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_realExp,
    Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_randExp,
    Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_lrExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of domain-separated, \
    salted random-oracle sector-tweakable stream encryption over L-block sectors \
    Fin L -> BitString m under salt a : Salt, key k : K, and adversary-chosen distinct sector \
    tweaks tw : Tweak (encrypt H a k tw ms i = ms i + H (a, k, tw, i)). Proves exact decryption \
    correctness (decrypt_encrypt), L-query mask evaluation semantics and bound (querySectorM), \
    and adaptive distinct-tweak q-sector IND$-CPA and left-vs-right IND-CPA experiments, AI-ROM \
    games, and query bounds ((q + 1) * T + q * L real/LR, (q + 1) * T ideal)."

register_result "airom-salted-sector-enc-bounds" where
  title := "BF-ROM and AI-ROM IND$-CPA and LR IND-CPA bounds for salted RO sector encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSectorEnc.bfrom_realRand_le,
    Cslib.Crypto.AIROM.SaltedSectorEnc.bfrom_lr_le,
    Cslib.Crypto.AIROM.SaltedSectorEnc.airom_realRand_le,
    Cslib.Crypto.AIROM.SaltedSectorEnc.airom_realRand_le_sqrt,
    Cslib.Crypto.AIROM.SaltedSectorEnc.airom_lr_le,
    Cslib.Crypto.AIROM.SaltedSectorEnc.airom_lr_le_sqrt,
    Cslib.Crypto.AIROM.SaltedSectorEnc.negligible_airom_realRand,
    Cslib.Crypto.AIROM.SaltedSectorEnc.negligible_airom_lr
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving concrete \
    (P, T)-BF-ROM and (S, T)-AI-ROM IND$-CPA and left-vs-right IND-CPA bounds for distinct-tweak \
    salted RO sector-tweakable stream encryption using the shared salted-slice engine \
    (bfrom_slice_avg_le, bfrom_slice_avg_diff_le, airom_sqrt_of_exp_le, airom_asymp_step) in \
    CslibFrontier.Crypto.Models.AIROM.SaltedSlice. Yields zero tweak-collision error and zero \
    dependence on sector length L: P / (|Salt| * |K|) + ((q + 1) * T) / |K| (IND$-CPA) and \
    P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| (LR IND-CPA), valid for all P, q, T, L. \
    Currying H to Salt x K x Tweak -> (Fin L -> BitString m) lifts to AI-ROM bounds via \
    airom_to_bfrom_distinguish_exp_of_le with T_exp = (q + 1) * T + q (independent of L), \
    yielding balanced square-root bounds and sharp asymptotic Negligible lifts requiring only \
    PolynomiallyBounded q, PolynomiallyBounded T, Negligible (S n / (|Salt n| * |K n|)), \
    eventually 2 ^ n <= |K n|, and eventually (A n).IsQueryBounded (T n) (no hSalt and no \
    PolynomiallyBounded L)."

register_result "airom-salted-sector-enc-separation" where
  title := "Unsalted vs. salted AI-ROM separation for RO sector-tweakable stream encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedSectorEnc.isQueryBounded_unsaltedTableAdversary,
    Cslib.Crypto.AIROM.SaltedSectorEnc.advantage_unsaltedTableAdversary_realRand_ge,
    Cslib.Crypto.AIROM.SaltedSectorEnc.advantage_unsaltedTableAdversary_lr_ge,
    Cslib.Crypto.AIROM.SaltedSectorEnc.salted_vs_unsalted_sectorEnc_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing a zero-RO-query, \
    one-sector-query indicator-table preprocessing adversary unsaltedTableAdversary against the \
    unsalted (Salt = Unit) RO sector-tweakable stream encryption scheme with S >= 2 ^ m advice \
    bits. Proves advantage at least 1 - |K| / 2 ^ m (IND$-CPA) and 1 - (|K| - 1) / 2 ^ m \
    (LR IND-CPA, 0 < m), and instantiates salted_vs_unsalted_sectorEnc_separation at \
    K = BitString 6, Tweak = BitString 2, L = 2, m = 7, S = 128, q = 1, T = 1 (>= 1 / 2 unsalted \
    vs < 1 / 4 with Salt = BitString 20 in both games)."
