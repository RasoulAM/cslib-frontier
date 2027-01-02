/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Coupling
import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Separation

/-!
# Collected results: Salted 3-round Luby-Rackoff Feistel PRP security in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-feistel-defs" where
  title := "Salted 3-round Luby-Rackoff Feistel permutation, inverse symmetry, and CPA experiments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistel3_symm_eq_swap_reverse,
    Cslib.Crypto.AIROM.SaltedFeistel.evalAgainstOracle_saltedFeistelRealExp_zero
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFeistel.run_saltedFeistelQuery,
    Cslib.Crypto.AIROM.SaltedFeistel.isQueryBounded_saltedFeistelQuery,
    Cslib.Crypto.AIROM.SaltedFeistel.isQueryBounded_saltedFeistelRealExp,
    Cslib.Crypto.AIROM.SaltedFeistel.isQueryBounded_saltedFeistelIdealExp
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining the salted 3-round \
    Luby-Rackoff Feistel permutation saltedFeistel3 on BitString m x BitString m keyed by (a, k) : \
    Salt x K with domain-separated round functions x |-> H (a, k, r, x) (r : Fin 3), reusing \
    Cslib.Crypto.LubyRackoff.feistel3 and feistel3ChannelQuery via ProbOracleComp.simulate. \
    Establishes inverse symmetry via BitString.neg_eq_self and LubyRackoff.feistel3_symm_eq_conj, \
    exact random-oracle query bounds ((q + 1) * T + 3 * q real, (q + 1) * T ideal), and exact \
    equality of real and ideal distributions when q = 0."

register_result "airom-salted-feistel-bfrom" where
  title := "BF-ROM CPA PRP bound for salted 3-round Luby-Rackoff Feistel"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_advantage_eq_zero,
    Cslib.Crypto.AIROM.SaltedFeistel.bfrom_saltedFeistel_le
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving the adaptive CPA PRP \
    distinguishing advantage bound for salted 3-round Luby-Rackoff Feistel in BF-ROM. Combines \
    slice planting via `SaltedSlice.toPMF_bind_plantOracle`, a two-sided hit-flag coupling \
    bounding |Pr[Real] - Pr[Blind]| <= Pr[Hit] with sum_k Pr[Hit] <= (q + 1) * T, and direct \
    reuse of LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le. Proves the \
    unconditional (P, T)-BF-ROM bound P / (|Salt| * |K|) + ((q + 1) * T) / |K| + \
    2 * q.choose 2 / 2^m + q.choose 2 / (2^m)^2 (valid for P = 0, T = 0, q = 0) and exact zero \
    advantage at q = 0."

register_result "airom-salted-feistel-airom" where
  title := "AI-ROM CPA PRP bounds and asymptotic security for salted 3-round Luby-Rackoff Feistel"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_advantage_eq_zero,
    Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_le,
    Cslib.Crypto.AIROM.SaltedFeistel.airom_saltedFeistel_le_balanced,
    Cslib.Crypto.AIROM.SaltedFeistel.negligible_airom_saltedFeistel
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting \
    bfrom_saltedFeistel_le \
    through airom_to_bfrom_distinguish_of_le to concrete (S, T)-AI-ROM bounds (both general P >= 1 \
    and balanced square-root form choosing \
    P = Nat.ceil (Real.sqrt ((S + slack) * ((q + 1) * T + 3 * q) * |Salt| * |K|)), valid for all \
    S, q, T and slack > 0), exact zero advantage at q = 0, and an asymptotic Negligible corollary \
    under Filter.Eventually hypotheses (2^n <= |K n|, n <= m n) and \
    Negligible (fun n => S n / (|Salt n| * |K n|))."

register_result "airom-salted-feistel-separation" where
  title := "Unsalted preprocessing attack and concrete separation for 3-round Luby-Rackoff Feistel"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedFeistel.advantage_unsaltedFeistelTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedFeistel.salted_vs_unsalted_feistel_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedFeistel.unsaltedFeistelTableAdversary_isQueryBounded
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) giving a zero-RO-query, \
    one-block-query preprocessing adversary unsaltedFeistelTableAdversary against unsalted \
    (Salt = Unit) 3-round Luby-Rackoff Feistel. When 2 ^ (2 * m) <= S, advice stores the \
    indicator table of {c : Block m | exists k : K, saltedFeistel3 H () k p0 = c}; real \
    acceptance is 1 and ideal acceptance is at most |K| / 2 ^ (2 * m) via \
    Cslib.RandomPermutation.uniformPerm_map_apply_eq_uniform, giving advantage \
    >= 1 - |K| / 2 ^ (2 * m). \
    Instantiates a concrete separation at m = 2, K = BitString 2, S = 16, q = 1, T = 0, \
    Salt = BitString 16 (>= 3/4 unsalted vs < 1/4 salted)."
