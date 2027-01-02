/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedRatchet.Separation

/-!
# Collected results: Salted random-oracle symmetric KDF-chain (key ratchet) in AI-ROM and BF-ROM
-/

register_result "airom-salted-ratchet-defs" where
  title := "Salted random-oracle symmetric KDF-chain definitions, query bounds, and L = 0 edge case"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRatchet.ratchetEval_fst_eq,
    Cslib.Crypto.AIROM.SaltedRatchet.ratchetEval_snd_eq,
    Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetEvalM,
    Cslib.Crypto.AIROM.SaltedRatchet.run_ratchetEvalM,
    Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetRealExp,
    Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_ratchetIdealExp,
    Cslib.Crypto.AIROM.SaltedRatchet.ratchet_advantage_eq_zero_of_steps_zero
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining an L-step \
    domain-separated salted random-oracle symmetric KDF-chain (forward-secure key ratchet) over \
    H : Salt x ((K x AD) + (K x AD)) -> K. Starting from uniform c_0 : K, salt a : Salt, and \
    associated data ad : Fin L -> AD, step i computes c_{i+1} = H(a, Sum.inl (c_i, ad i)) and \
    k_i = H(a, Sum.inr (c_i, ad i)). Defines pure evaluation (ratchetEval, ratchetChainKey) with \
    pointwise agreement proofs, 2 * L-query oracle evaluation ratchetEvalM, real and ideal \
    forward-secure experiments (exposing the final chain key c_L alongside k_0..k_{L-1}) and \
    AI-ROM games, (2 * L + T) query bounds, and exact zero advantage at L = 0."

register_result "airom-salted-ratchet-bounds" where
  title := "BF-ROM, pure-ROM, and AI-ROM forward-secure key-ratchet bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRatchet.bfrom_saltedRatchet_le,
    Cslib.Crypto.AIROM.SaltedRatchet.rom_saltedRatchet_le,
    Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_zero_advice_le,
    Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_le,
    Cslib.Crypto.AIROM.SaltedRatchet.airom_saltedRatchet_sqrt_le,
    Cslib.Crypto.AIROM.SaltedRatchet.negligible_airom_saltedRatchet
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving forward-secure \
    real-or-random session-key and final-chain-key indistinguishability for the L-step salted \
    symmetric KDF-chain by induction on L, transporting the BitFixingOracle into SaltedSlice and \
    reusing bfrom_slice_avg_le, abs_plant_step_le, sum_evalFlag_le, and airom_sqrt_of_exp_le. \
    Proves the unconditional (P, T)-BF-ROM bound L * P / (|Salt| * |K|) + (L * T + L * (L - 1)) / \
    |K| for all P, L, T : Nat, junk-free pure-ROM and S = 0 AI-ROM corollaries (no P or slack), \
    the general (S, T)-AI-ROM bound (1 <= P, 0 < slack), the balanced square-root AI-ROM bound \
    (all S, L, T : Nat, 0 < slack), and the asymptotic Negligible corollary for polynomially \
    bounded (L, T), eventually 2 ^ n <= |K n|, eventually (A n).IsQueryBounded (T n), and \
    Negligible (S n / (|Salt n| * |K n|)) with no redundant Salt lower bound."

register_result "airom-salted-ratchet-separation" where
  title := "Unsalted key-ratchet preprocessing break and salted-vs-unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedRatchet.isQueryBounded_unsaltedRatchetTableAdversary,
    Cslib.Crypto.AIROM.SaltedRatchet.advantage_unsaltedRatchetTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedRatchet.salted_vs_unsalted_ratchet_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing a zero-RO-query \
    preprocessing distinguisher unsaltedRatchetTableAdversary against the unsalted (Salt = Unit) \
    L-step key ratchet (1 <= L, |K| * |K| <= S) that stores the Boolean image predicate of \
    c_0 |-> (k_0, c_L). Proves advantage at least 1 - 1 / |K| (real probability 1, ideal \
    probability <= 1 / |K|) and instantiates the concrete separation witness at L = 1, AD = Unit, \
    K = BitString 6, S = 4096, T = 0 (>= 1 / 2 unsalted vs < 1 / 4 with Salt = BitString 32)."
