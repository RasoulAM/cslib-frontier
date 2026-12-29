/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Concrete

/-!
# Collected results: concrete budgets, bounds, separations, and sharpness for `PAKE-to-aPAKE`
-/

section
open Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

register_result "uc-pake-to-apake-concrete-budgets" where
  title := "Exact call, external-query, and offline-test budgets for salted-hash PAKE-to-aPAKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pakeToApakeCore_isBounded_zero_of_corruptBoth,
    not_isExtQueryBounded_one_pakeToApakeLocalHybrid,
    not_isBounded_one_pakeToApakeLocalHybrid,
    pakeToApakeSim_isExtQueryBounded_three,
    not_isExtQueryBounded_two_pakeToApakeSim,
    not_isBounded_six_pakeToApakeSim,
    pakeToApakeSim_offlineTestCost_le,
    not_offlineTestCost_zero_pakeToApakeSim
  ]
  review := .recorded
  scope := "Library-original exact pointwise call budgets (background context: Canetti 2020, \
    Canetti–Dodis–Pass–Walfish 2007, and Jarecki–Krawczyk–Xu 2018; no external theorem \
    correspondence claimed) in the statistical, unbounded-local-computation, static-corruption, \
    pull-only UC/GUC port model: `Machine.IsBounded` charges `1` per external query and `1` per \
    private sample, whereas `Machine.IsExtQueryBounded` charges external queries only (not \
    running time). Proves: (1) `pakeToApakeCore` makes `0` total calls when both parties are \
    corrupted (`0 ∈ C ∧ 1 ∈ C`, covering local, `gRO`, and `goroSetup` hybrids simultaneously); \
    (2) `pakeToApakeLocalHybrid` is neither `IsExtQueryBounded 1` (for `1 ∉ C`) nor \
    `IsBounded 1` (for `0 ∉ C ∨ 1 ∉ C`), matching its upper bound `2` from \
    `pakeToApakeLocalHybrid_polyBounded`; (3) `pakeToApakeSim` is `IsExtQueryBounded 3` (excluding \
    private coin draws) and neither `IsExtQueryBounded 2` nor `IsBounded 6` (matching its \
    total-call bound `7` from `pakeToApakeSim_polyBounded`); and (4) under \
    `pakeToApakeOfflineTestCost` (charging `1` per ideal `APAKEBackQ.offlineTestPwd` query and \
    `0` elsewhere), `pakeToApakeSim` has per-activation cost at most `1` when \
    `s.serverCorrupt = true` and `0` when `s.serverCorrupt = false`, with `0` refuted at a \
    `s.serverCorrupt = true` witness state."

register_result "uc-pake-to-apake-concrete-realization" where
  title := "Concrete UC realization and ConcreteEmulates bounds for salted-hash PAKE-to-aPAKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pakeToApakeLocalDummyError_mono,
    pakeToApakeStatic_dummy_indistinguishableWithin,
    pakeToApakeStatic_indistinguishableWithin_ext,
    pakeToApakeStatic_indistinguishableWithin,
    pakeToApakeStatic_concreteEmulates,
    pakeToApake_corruptBoth_indistinguishableWithin,
    pakeToApakeLocal_corruptBoth_concreteEmulates,
    pakeToApakeLocal_serverCorrupt_indistinguishableWithin,
    pakeToApakeLocal_serverCorrupt_concreteEmulates,
    pakeToApakeLocal_noCompromise_dummy_indistinguishableWithin
  ]
  review := .recorded
  scope := "Library-original concrete (non-polynomial) `Game.IndistinguishableWithin` and \
    `Computational.ConcreteEmulates` realization certificates (background context: Canetti 2020 \
    and Jarecki–Krawczyk–Xu 2018; no external theorem correspondence claimed) in the statistical, \
    unbounded-local-computation, static-corruption, pull-only local `(fpakeBundle, froBits)`-\
    hybrid UC model; budgets count oracle queries and/or private coin draws, not running time. \
    Covers: (1) monotonicity of `pakeToApakeLocalDummyError` in `qZ` and antitonicity in \
    `saltLen κ`, `outLen κ`, and `kcLen κ`; (2) `pakeToApakeStaticProtocol` realizing \
    `fapakeStaticUniform` across all static corruption sets `C` against the dummy adversary under \
    `ucWithinCalls`, against external-query-bounded adversaries (`qA : ℕ → ℕ`, uncharged coins, \
    `compSim` bounded by `qA κ * 3`, absorbed environment query count `max (qA κ) 1 * qZ`), \
    against total-call adversaries (`compSim` bounded by `ucCompSimBound 7 (qA κ)`, absorbed count \
    `ucAbsorbBound qZ (qA κ)`), and via `Computational.ConcreteEmulates` over `ucCallProfile` \
    with identity resource map; (3) exact `0`-error realization on `C = {0, 1}` for both \
    compromise modes against unbounded adversaries and `ConcreteEmulates` over \
    `ucFixedCorruptCallProfile` for `pakeToApakeLocalProtocol` vs. unmodified `fapakeUniform`; \
    (4) general-adversary external-query realization and `ucFixedCorruptCallProfile` \
    `ConcreteEmulates` of unmodified `fapakeUniform` by `pakeToApakeLocalProtocol` for every \
    server-corrupted set `0 ∈ C` (`{0}` and `{0, 1}`); and (5) dummy-adversary realization across \
    all `C` restricted to `NoCompromiseLocalEnv` environments with `IsQueryBounded qZ`. Does not \
    cover unmodified `fapakeUniform` when `0 ∉ C` and file compromise is permitted (refuted in \
    the separation entry)."

register_result "uc-pake-to-apake-stolen-verifier-and-global-ro-separations" where
  title := "Stolen-verifier, gRO, and authenticated goroSetup separations for PAKE-to-aPAKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_pakeToApake_stolenVerifier,
    advantage_pakeToApakeLocal_stolenVerifier_sim_eq_one,
    eval_exec_fapake_stolenVerifier_le_of_isBounded,
    advantage_pakeToApakeLocal_stolenVerifier_ge_of_isBounded,
    not_indistinguishableWithin_pakeToApakeLocal_fapake,
    not_concreteEmulates_fixedC_pakeToApakeLocal_fapake,
    not_concreteEmulates_pakeToApakeLocal_fapake,
    not_realizesWithin_pakeToApakeLocal_fapake,
    eval_globalExec_fapake_gro_offlineCheck_le_of_isBounded,
    gAdvantage_pakeToApakeGRO_offlineCheck_ge_of_isBounded,
    not_gIndistinguishableWithin_pakeToApakeGRO,
    not_gRealizesWithin_pakeToApakeGRO,
    eval_globalExec_fapake_goro_offlineCheck_le_of_isBounded,
    gAdvantage_pakeToApakeGORO_offlineCheck_ge_of_isBounded,
    not_authIndistinguishableWithin_pakeToApakeGORO,
    not_authEmulatesWithin_pakeToApakeGORO_of_lt
  ]
  review := .recorded
  scope := "Library-original pointwise (non-polynomial, single-`κ`, no `Negligible` premise) \
    impossibility bounds and corruption-set separations (background context: Canetti 2020, \
    Canetti–Dodis–Pass–Walfish 2007, and Jarecki–Krawczyk–Xu 2018; no external theorem \
    correspondence claimed) in the statistical, unbounded-local-computation, static-corruption, \
    pull-only UC/GUC port model (budgets count oracle queries and private coin draws, not running \
    time). Local stolen-verifier results use ideal bound \
    `pakeToApakeStolenVerifierIdealBound qS κ = 4 * qS / 2 ^ κ` and `9`-call \
    `stolenVerifierImpersonateEnv`: `eval_exec_pakeToApake_stolenVerifier` characterizes \
    real-world output as `PMF.pure (allowEnvCompromise && decide (0 ∉ C))` across both compromise \
    modes and all four corruption sets; `advantage_pakeToApakeLocal_stolenVerifier_sim_eq_one` \
    proves exact advantage `1` against `pakeToApakeSim` for every `0 ∉ C` (`∅` and `{1}`) and \
    every `κ`; all arbitrary-simulator upper bounds, advantage lower bounds, and \
    `Game.IndistinguishableWithin`, fixed-`C` `ConcreteEmulates`, full `ucCallProfile` \
    `ConcreteEmulates` (`1 ≤ qA κ`), and single-`κ` `RealizesWithin` refutations are proved \
    specifically at `C = {1}` (server honest, client corrupted, matching `StolenVerifier.lean`) \
    for `qZ ≥ 9`. Global-RO results use ideal bound \
    `pakeToApakeGlobalOfflineIdealBound qS κ bits = 2 * qS / 2 ^ κ + 1 / 2 ^ bits` and `5`-call \
    offline-check environments at `C = {0}` (server corrupted, client honest): under `gRO outLen`, \
    refutes `gWithinCalls` indistinguishability (`qZ ≥ 5`) and single-`κ` `GRealizesWithin`; \
    under authenticated `goroSetup outBits` (both `allowEnvCompromise` modes), the ideal-world \
    upper bound and `gAdvantage` lower bound hold even against arbitrary raw unstamped simulators \
    on `GOROSpec outBits`, and `not_authIndistinguishableWithin_pakeToApakeGORO` (`qZ ≥ 5`, under \
    `GlobalPort.authWithinCalls Position.party`) and \
    `not_authEmulatesWithin_pakeToApakeGORO_of_lt` refute authenticated emulation whenever \
    `ε 1 5 κ < 1 - pakeToApakeGlobalOfflineIdealBound (g.eval (κ + 1)) κ outBits` (forcing \
    `1 ≤ outBits`)."

register_result "uc-pake-to-apake-concrete-sharpness-witnesses" where
  title := "Offline query-budget and digest-width sharpness witnesses for PAKE-to-aPAKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    stolenVerifierGuessSim_isBounded,
    eval_exec_fapake_stolenVerifierGuessSim,
    exists_sim_gro_offlineCheck_zero_eval_eq,
    exists_scopedSim_goro_offlineCheck_zero_eval_eq
  ]
  review := .recorded
  scope := "Library-original sharpness witnesses (no external theorem correspondence claimed) in \
    the statistical, unbounded-local-computation, static-corruption, pull-only UC/GUC port model: \
    (1) on `C = {1}`, the ideal-world dictionary-scanning simulator \
    `stolenVerifierGuessSim keyLen κ qS` is `IsBounded qS` for every `qS ≥ 1` and passes \
    `stolenVerifierImpersonateEnv` with exact `Game.succProbability` equal to \
    `min qS (2 ^ κ) / 2 ^ κ` for all `qS : ℕ` (reaching `1` whenever `2 ^ κ ≤ qS`, matching `0` \
    at `qS = 0`, and matching `pakeToApakeStolenVerifierIdealBound qS κ = 4 * qS / 2 ^ κ` within \
    constant factor `4`; offline queries are concentrated in `readPwdFile` rather than spread \
    across four activations); and (2) on `C = {0}` at `qS = 0`, there exist `0`-call simulators \
    (including an authenticated `ScopedAdv` for `goroSetup outBits`) passing `groOfflineCheckEnv` \
    with exact probability `1 / 2 ^ outLen κ` and `goroOfflineCheckEnv outBits` with exact \
    probability `1 / 2 ^ outBits`, matching `pakeToApakeGlobalOfflineIdealBound 0 κ bits` with \
    equality (reaching `1` at width `0`, showing `1 ≤ outBits` is necessary in \
    `not_authEmulatesWithin_pakeToApakeGORO_of_lt`). Does not construct positive-budget (`qS ≥ 1`) \
    global-RO dictionary-scan witnesses."

end
