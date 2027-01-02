/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Separation

/-!
# Collected results: Salted random-oracle GGM tree PRF security in AI-ROM and BF-ROM
-/

register_result "airom-salted-ggm-defs" where
  title := "Salted random-oracle GGM tree PRF definitions, query bounds, and zero edge cases"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_ggmEvalM,
    Cslib.Crypto.AIROM.SaltedGGM.run_ggmEvalM,
    Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_saltedGgmLoop,
    Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_saltedGgmRealExp,
    Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_saltedGgmIdealExp,
    Cslib.Crypto.AIROM.SaltedGGM.saltedGgm_advantage_eq_zero_of_depth_zero,
    Cslib.Crypto.AIROM.SaltedGGM.saltedGgm_advantage_eq_zero_of_queries_zero
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining a depth-d salted \
    GGM PRF tree evaluated via a domain-separated random-oracle PRG H : Salt x Bool x Seed -> \
    Seed. Defines pure evaluation ggmEval, d-query oracle evaluation ggmEvalM with exact \
    agreement run_ggmEvalM, the adaptive q-query PRF interaction loop saltedGgmLoop with \
    arbitrary adversary state State, real and ideal experiments (saltedGgmRealExp, \
    saltedGgmIdealExp) and AI-ROM games (saltedGgmRealGame, saltedGgmIdealGame), query bounds \
    ((q + 1) * T + q * d), and exact zero-advantage edge cases at d = 0 and q = 0."

register_result "airom-salted-ggm-bounds" where
  title := "BF-ROM and AI-ROM adaptive multi-query PRF bounds for the salted GGM tree"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGGM.bfrom_saltedGgm_le,
    Cslib.Crypto.AIROM.SaltedGGM.airom_saltedGgm_le,
    Cslib.Crypto.AIROM.SaltedGGM.airom_saltedGgm_sqrt_le,
    Cslib.Crypto.AIROM.SaltedGGM.negligible_airom_saltedGgm
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving adaptive multi-query \
    PRF distinguishing bounds for the depth-d salted GGM tree in the BF-ROM and AI-ROM using a \
    level-by-level (i = 0, ..., d - 1) and query-by-query (j = 0, ..., q - 1) lazy prefix-table \
    hybrid argument, two-point oracle planting (reusing \
    BitFixingOracle.toPMF_bind_update_uniform), \
    and ProbOracleComp.identicalUntilBad_latchHandler. Proves the concrete (P, T)-BF-ROM bound \
    q * d * P / (|Salt| * |Seed|) + q * d * ((q + 1) * T + q * (d + 1)) / |Seed| (valid for \
    P = 0, d = 0, q = 0, T = 0), the general AI-ROM presampling lift airom_saltedGgm_le (1 <= P, \
    0 < slack), the balanced square-root AI-ROM bound airom_saltedGgm_sqrt_le (all S, q, T, d), \
    and the asymptotic Negligible corollary negligible_airom_saltedGgm for polynomially bounded \
    (q, T, d), eventually 2 ^ n <= |Seed n|, and Negligible (S n / (|Salt n| * |Seed n|)), \
    covering canonical n-bit parameters Salt n = Seed n = BitString n with S n <= 2 ^ n."

register_result "airom-salted-ggm-separation" where
  title := "Unsalted GGM preprocessing break and concrete salted-vs-unsalted separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedGGM.isQueryBounded_unsaltedGgmTableAdversary,
    Cslib.Crypto.AIROM.SaltedGGM.advantage_unsaltedGgmTableAdversary_ge,
    Cslib.Crypto.AIROM.SaltedGGM.salted_vs_unsalted_ggm_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing a zero-RO-query, \
    two-PRF-query preprocessing distinguisher unsaltedGgmTableAdversary against the unsalted \
    (Salt = Unit) depth-d GGM tree (d >= 1, |Seed| * |Seed| <= S) that stores the Boolean image \
    predicate of k |-> (ggmEval H () k 0^d, ggmEval H () k 1^d). Proves advantage at least \
    1 - 1 / |Seed| (real probability 1, ideal probability <= 1 / |Seed|) and instantiates the \
    concrete separation salted_vs_unsalted_ggm_separation at d = 1, Seed = BitString 6, S = 4096, \
    q = 2, T = 0 (>= 1 / 2 unsalted vs < 1 / 4 with Salt = BitString 32)."
