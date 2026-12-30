/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.RouterBurst
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.StaticBridge

/-!
# Collected results: snapshot adaptive pull bridge and corruption routing in `UC.TypedPush`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-pull-bridge" where
  title := "Typed-push pull bridge and corruption provenance for snapshot adaptive UC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    support_runFrom_adaptiveProtoComp_mono,
    support_runFull_adaptiveProtoComp_corrupted,
    eval_run_adaptiveTypedPushSystem,
    eval_exec_adaptiveTypedPushSystem,
    eval_run_adaptiveTypedPushSystem_none_eq_zero,
    eval_exec_adaptiveTypedPushSystem_of_polyBounded
  ]
  review := .recorded
  scope := "Library-original infrastructure in the statistical, unbounded-local-computation, \
    call-bounded, fixed-n-party, snapshot adaptive-corruption UC model (UC.Adaptive) embedded into \
    the statically typed single-token three-role push runtime (UC.TypedPush.execSystem over \
    PushRole). Corruption-set monotonicity, snapshot trace-prefix monotonicity, static-mode \
    freeze, and adversary wire-log provenance hold for arbitrary native push adversaries and \
    environments. Exact output-distribution equality with UC.adaptiveExec and zero timeout mass \
    hold for embedded pull-model wrappers (adaptiveAdvComp, adaptiveEnvComp) once scheduler fuel \
    meets ucPullBridgeFuel bZ tA = 2 * bZ * (tA + 1) + 1. Does not cover PPT/Word-RAM running \
    times, arbitrary native push participants in the pull-bridge equivalences, security lifts, \
    hybrid composition, or write-once ITM storage beyond caller-supplied AdaptiveProtocol.view \
    snapshots."

register_result "uc-typedpush-adaptive-static-bridge" where
  title := "Unconditional all-fuel mode independence and static-bridge agreement in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt,
    eval_run_adaptiveTypedPushSystem_ofStatic
  ]
  corollaries := [
    eval_exec_adaptiveTypedPushSystem_static_eq_adaptive_of_noCorrupt,
    eval_exec_adaptiveTypedPushSystem_ofStatic
  ]
  review := .recorded
  scope := "Library-original unconditional all-fuel lockstep simulation lemmas for \
    adaptiveTypedPushSystem in the statistical, unbounded-local-computation, snapshot \
    adaptive-corruption model (UC.Adaptive). Under A.NoNewCorrupt, .static and .adaptive runs \
    agree identically at every fuel : Nat, including the timeout mass at none. For any \
    CorruptionMode, lifting a static adversary via UC.AdaptiveAdversary.ofStatic and a static \
    environment via UC.Environment.toAdaptive agrees identically with \
    ucTypedPushSystem P.toStatic A (C κ) Z κ at every fuel : Nat, again including timeout mass. \
    No query-budget or fuel-threshold hypotheses; no PPT/Word-RAM running-time bounds."

register_result "uc-typedpush-adaptive-router" where
  title := "Modular adaptive corruption router and exact (1, 3) burst decomposition in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isBounded_adaptiveRouterComp,
    support_runFrom_plugSystem_adaptiveRouter_mono,
    support_runFull_plugSystem_adaptiveRouter_corrupted
  ]
  corollaries := [
    plugSystem_adaptiveRouter_indistinguishableWithin,
    isBounded_adaptiveInnerComp,
    exists_init_coupling_plugSystem_adaptiveRouter,
    eval_run_plugSystem_adaptiveRouter_eq_adaptiveExec,
    adaptiveRouter_runBurst_two_exit_none
  ]
  review := .recorded
  scope := "Library-original modular adaptive corruption router (adaptiveRouterCtx, zero sampling \
    calls) in UC.TypedPush's statistical, call-bounded, single-token push runtime. For arbitrary \
    native AmbientContext and inner SubSystem, adaptiveRouterFreshCorruptions is duplicate-free \
    (List.Nodup), disjoint from C₀, empty in .static mode, and equals the exact set of newly \
    corrupted parties. Coupled inner subsystems substitute inside plugSystem at fuel factor \
    max 1 b₂ when inner₁.EntersNode (with standalone SubBurstCoupling congruence at \
    (b₁ + 2, b₂ + 2) via subBurstCouplingAdaptiveRouterCtx). Separating adaptiveRouterCtx from \
    adaptiveInnerSub preserves sampling-call budgets, gives a factor-3 StepBurstSim in every \
    AmbientContext, and yields exact UC.adaptiveExec equality at fuel at least \
    3 * ucPullBridgeFuel bZ tA; budget 2 fails to exit on every honest party query. Snapshot \
    corruption model only; no PPT/Word-RAM running-time bounds."
