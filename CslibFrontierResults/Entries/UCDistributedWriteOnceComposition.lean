/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition

/-!
# Collected results: adaptive UC composition for per-party write-once distributed hybrid protocols
-/

open Cslib.Crypto.Protocols.UC

register_result "uc-distributed-write-once-hybrid-budgets" where
  title := "Oracle-importing private-coin logging and zero-overhead call budgets for per-party \
    write-once distributed hybrid protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    recordOracleCoins_bind,
    recordOracleCoins_sample,
    recordOracleCoins_empty,
    fst_map_recordOracleCoins,
    isQueryBounded_recordOracleCoins,
    queriesSatisfy_recordOracleCoins,
    isQueryBounded_liftOwnParty,
    queriesSatisfy_liftOwnParty,
    DistributedHybridProtocol.withInitRecord_isBoundedAt,
    DistributedHybridProtocol.withInitRecord_polyBounded,
    DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_isBounded,
    DistributedHybridProtocol.toWriteOnceAdaptiveHybrid_polyBounded,
    DistributedHybridProtocol.mem_support_toWriteOnce_init_iff,
    absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at
  ]
  review := .recorded
  scope := "Library-original infrastructure in this library's statistical, call-bounded, \
    fixed-`n`-party, pull-only adaptive UC port model (not the PPT ITM write-once worktape model \
    of Canetti 2020 Section 7.1.1). Budgets use `OracleComp.IsQueryBounded` / `Machine.IsBounded`, \
    counting both external subroutine queries and private `ProbComp.unifFin` draws with unbounded \
    local computation. `DistributedHybridProtocol.onInput` restricts party `i` to its own \
    `PartyState`, shared `NetState`, and own subroutine port `(i, subX)` via `liftOwnParty i`; \
    `onNet` accesses only `NetState` without subroutine queries. `recordOracleCoins` logs only \
    outer `ProbComp.unifFin` draws (not subroutine-internal coins, `initNet`/`onNet` coins, or a \
    separate outer copy of intermediate `(subX, subOut)` pairs), `toWriteOnceAdaptiveHybrid` sets \
    `memory := .erasing` so `CorruptionReport.history = none`, and \
    `absorbAdaptiveHybrid_toWriteOnce_isQueryBounded_at` separates one-time `n`-party \
    initialization cost from per-query activation cost via `distAbsorbBound`."

register_result "uc-distributed-write-once-composition-isolation" where
  title := "Per-party write-once monotonicity, coin exposure, and isolation across single-session \
    adaptive UC composition"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mem_support_adaptiveRouter_compose_toWriteOnce_init,
    mem_support_compose_toWriteOnce_handle_input,
    mem_support_compose_toWriteOnce_handle_net,
    adaptiveRouter_compose_toWriteOnce_monotone,
    adaptiveRouter_compose_toWriteOnce_outer_party_eq,
    adaptiveRouter_compose_toWriteOnce_dist_monotone,
    adaptiveRouter_compose_toWriteOnce_dist_party_eq
  ]
  review := .recorded
  scope := "Library-original write-once storage invariants for `composeAdaptive` applied to \
    `DistributedHybridProtocol.toWriteOnceAdaptiveHybrid` in the statistical, call-bounded, \
    fixed-`n`-party, single-subroutine, pull-only adaptive UC port model (not PPT ITMs from \
    Canetti 2020 Section 7.1.1). For an arbitrary subroutine `σ`, outer activation tapes evolve \
    append-only (`TapePrefix`), outer `initRecord`s remain immutable, outer activation records \
    capture `recordOracleCoins` of `ρ.onInput`, and an unactivated uncorrupted party's outer \
    `CorruptionReport` is invariant across other parties' activations/corruptions and `.net` \
    calls. When `σ = P.toWriteOnceAdaptive memσ`, own-party routing extends monotonicity, \
    `initRecord` immutability, and full composed `CorruptionReport` invariance to both outer and \
    subroutine states (requiring `j ∉ rs.corrupted` and `j ∉ rs.inner.sub.corrupted`, both \
    established from `j ∉ C₀` at initialization). Shared `NetState` is not isolated across \
    handlers, and both honest and adversary-driven corrupted-party inputs append to `tapes i`."

register_result "uc-distributed-write-once-composition" where
  title := "Projection laws, exact erasing equivalence, and single-session call-bounded adaptive \
    UC composition for per-party write-once distributed hybrid protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveExec_compose_toWriteOnce_outer_project,
    adaptiveExec_compose_toWriteOnce_outer_erasing,
    adaptiveExec_compose_toWriteOnce_outer_erasing_eq,
    adaptiveExec_compose_toWriteOnce_sub_project,
    adaptiveExec_compose_toWriteOnce_sub_erasing,
    adaptiveExec_compose_toWriteOnce_sub_erasing_eq,
    adaptiveExec_compose_toWriteOnce_joint_project,
    adaptiveExec_compose_toWriteOnce_joint_erasing_eq,
    AdaptiveEmulatesWithin.of_compose_toWriteOnceAdaptiveHybrid,
    AdaptiveEmulates.of_compose_toWriteOnceAdaptiveHybrid,
    AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid_erasing_iff,
    AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid_erasing_iff,
    compose_toWriteOnce_dummy_indistinguishableWithin,
    compose_toWriteOnce_indistinguishableWithin,
    compose_toWriteOnce_dummy_indistinguishableWithin_of_corruptSync,
    compose_toWriteOnce_indistinguishableWithin_of_corruptSync,
    AdaptiveEmulatesDummyWithin.compose_toWriteOnceAdaptiveHybrid,
    AdaptiveEmulatesWithin.compose_toWriteOnceAdaptiveHybrid,
    AdaptiveEmulates.compose_toWriteOnceAdaptiveHybrid
  ]
  review := .recorded
  scope := "Library-original single-session adaptive composition and projection laws in this \
    library's statistical, call-bounded, fixed-`n`-party, pull-only adaptive UC port model (not \
    Canetti 2020 Theorem 3, Theorem 22, or Section 7.1.1's PPT ITM model). Projection and \
    `.erasing` equivalence laws hold as exact `ProbComp Bool` equalities with no \
    `ViewStableOnCorrupt` hypotheses. Concrete `AdaptiveEnvWithin` (unconditional via \
    `absorbAdaptiveCheckBound` and `distMachineBound`, and under `CorruptSync` via the \
    init/step-separated `distAbsorbBound`), polynomial (`AdaptiveEmulatesDummyWithin`, \
    `AdaptiveEmulatesWithin`), and asymptotic (`AdaptiveEmulates`) composition theorems hold for \
    both `mem = .erasing` and `mem = .nonErasing` and both `CorruptionMode`s without any \
    `ViewStableOnCorrupt` premise on `ρ` (even for state-mutating `ρ.onCorrupt`), retaining \
    `ViewStableOnCorrupt` on arbitrary subroutines `π` and `φ` (discharged automatically by \
    `DistributedProtocol.toWriteOnceAdaptive_viewStableOnCorrupt` for write-once distributed \
    subroutines and by `.of_erasing` for `.erasing` functionalities). Local computation is \
    unbounded; no strict-PPT runtime bound or multi-session dynamic creation is proved."
