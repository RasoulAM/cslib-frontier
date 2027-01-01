/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Security
import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Separation

/-!
# Collected results: Salted variable-length Cascade / NMAC PRF security in AI-ROM and BF-ROM
-/

register_result "airom-salted-cascade-defs" where
  title := "Salted Cascade / NMAC PRF definitions, query bounds, and q = 0 edge case"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCascade.cascadeState_append,
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_cascadeStateM,
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_nmacEvalM,
    Cslib.Crypto.AIROM.SaltedCascade.run_cascadeStateM,
    Cslib.Crypto.AIROM.SaltedCascade.run_nmacEvalM,
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_saltedCascadeLoop,
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_saltedCascadeRealExp,
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_saltedCascadeIdealExp,
    Cslib.Crypto.AIROM.SaltedCascade.saltedCascade_advantage_eq_zero_of_queries_zero
  ]
  review := .recorded
  scope := "Original formalization defining salted variable-length Cascade / NMAC over \
    H : Salt x ((K x M) + (K x K)) -> K with bounded block messages BlockMsg M L (with Fintype), \
    pure and oracle evaluation, adaptive q-query real/ideal experiments and AI-ROM games, query \
    bounds ((q + 1) * T + q * (L + 1)), and exact zero advantage at q = 0."

register_result "airom-salted-cascade-bounds" where
  title := "BF-ROM and AI-ROM adaptive multi-query PRF bounds for salted Cascade / NMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCascade.bfrom_saltedCascade_le,
    Cslib.Crypto.AIROM.SaltedCascade.airom_saltedCascade_le,
    Cslib.Crypto.AIROM.SaltedCascade.airom_saltedCascade_sqrt_le,
    Cslib.Crypto.AIROM.SaltedCascade.negligible_airom_saltedCascade
  ]
  review := .recorded
  scope := "Original formalization proving adaptive q-query PRF bounds for salted Cascade / NMAC \
    in BF-ROM and AI-ROM: Stage 1 (outer key via SaltedSlice) costs P / (|Salt| * |K|) + \
    ((q + 1) * T + q * L) / |K|; Stage 2 (inner lazy-table coupling via SaltedGGM.completeMap and \
    BFS prefix-walk collision avoidance) costs (q * L + 1) * P / (|Salt| * |K|) + \
    ((q * L + 1) * ((q + 1) * T) + (q * L + 1).choose 2) / |K|. Yields bfrom_saltedCascade_le \
    (all P, T, q, L), airom_saltedCascade_le (1 <= P, 0 < slack), airom_saltedCascade_sqrt_le \
    (all S, L, q, T), and negligible_airom_saltedCascade (polynomially bounded q, T, L, \
    eventually 2 ^ n <= |K n|, and Negligible (S n / (|Salt n| * |K n|)))."

register_result "airom-salted-cascade-separation" where
  title := "Unsalted Cascade / NMAC preprocessing break and concrete separation witness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedCascade.isQueryBounded_unsaltedCascadeTableAdversary,
    Cslib.Crypto.AIROM.SaltedCascade.advantage_unsaltedCascadeTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedCascade.salted_vs_unsalted_cascade_separation
  ]
  review := .recorded
  scope := "Original formalization of a zero-RO-query, three-PRF-query preprocessing \
    distinguisher against unsalted (Salt = Unit) Cascade / NMAC (L >= 2, |K|^3 <= S) achieving \
    advantage >= 1 - 1 / |K|, plus separation witness at L = 2, K = BitString 8, M = Unit, \
    Salt = BitString 64, S = 2 ^ 24, q = 3, T = 0 (>= 1 / 2 unsalted vs < 1 / 4 salted)."
