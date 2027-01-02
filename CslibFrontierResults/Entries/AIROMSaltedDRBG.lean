/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedDRBG

/-!
# Collected results: Salted random-oracle DRBG forward security in AI-ROM and BF-ROM
-/

register_result "airom-salted-drbg-forward-security" where
  title := "BF-ROM and AI-ROM forward security of a salted random-oracle DRBG and unsalted \
    separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedDrbg_le,
    Cslib.Crypto.AIROM.airom_saltedDrbg_le,
    Cslib.Crypto.AIROM.airom_saltedDrbg_le_sqrt,
    Cslib.Crypto.AIROM.negligible_airom_saltedDrbg,
    Cslib.Crypto.AIROM.bfrom_saltedDrbg_prg_le,
    Cslib.Crypto.AIROM.airom_saltedDrbg_prg_le_sqrt,
    Cslib.Crypto.AIROM.advantage_unsaltedDrbgAdversary_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_drbg_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgM,
    Cslib.Crypto.AIROM.run_saltedDrbgM,
    Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgRealExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgIdealExp,
    Cslib.Crypto.AIROM.unsaltedDrbgAdversary_isQueryBounded
  ]
  review := .recorded
  scope := "Library-original formalization of forward-secure L-block pseudorandomness for the \
    iterated salted random-oracle DRBG (st_{i+1}, out_i) = H(a, st_i) in the BF-ROM and AI-ROM, \
    built on the bit-fixing presampling engine in CslibFrontier.Crypto.Models.AIROM.Core. The \
    real experiment samples a uniform public salt a and uniform initial seed st_0, executes L \
    refreshing steps, and exposes (a, st_L, outs) to model state compromise after step L; the \
    ideal experiment exposes (a, st_L', outs') with independent uniform st_L' and outs'. By \
    exact trace-planting sub-distribution coupling on distinct unfixed state traces and a \
    singleton-hitting union bound, bfrom_saltedDrbg_le proves the (P, T)-BF-ROM distinguishing \
    bound L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S| with zero 1 / |Out| loss. \
    Lifting through airom_to_bfrom_distinguish_of_le yields concrete (S_adv, T)-AI-ROM bounds \
    (airom_saltedDrbg_le and the unconditional-in-slack square-root bound \
    airom_saltedDrbg_le_sqrt) and asymptotic Negligible forward security \
    (negligible_airom_saltedDrbg) for polynomially bounded (L, T), eventual query bound hA, and \
    any advice schedule S_adv eventually satisfying S_adv n * 2 ^ n <= |K n| * |S n| and \
    2 ^ n <= |S n|. State-hidden PRG corollaries follow by discarding st_L. Finally, \
    unsaltedDrbgAdversary (zero \
    online RO queries) distinguishes the unsalted K = Unit DRBG whenever |S -> S x Out| <= \
    2 ^ S_adv with advantage at least 1 - 1 / |Out| ^ L, and salted_vs_unsalted_drbg_separation \
    instantiates a separation at S = BitString 4, Out = Bool, L = 1, S_adv = 80, T = 0 (>= 1 / 2 \
    unsalted vs < 1 / 4 with K = BitString 16)."
