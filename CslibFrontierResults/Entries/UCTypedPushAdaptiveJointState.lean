/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.JointState
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.JointState.ExecCut

/-!
# Collected results: adaptive joint-state UC composition in `UC.TypedPush`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-joint-state" where
  title := "Adaptive joint-state UC composition against native push adversaries in the \
    call-bounded model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PushEmulatesWithin.composeAdaptive_toJoint,
    PushEmulates.composeAdaptive_toJoint,
    pushEmulatesWithin_composeMultiAdaptive_iff,
    eval_run_execSystem_composeAdaptive_toJoint_multiSession
  ]
  corollaries := [
    PushEmulates.composeAdaptive_toJoint_trans,
    pushEmulates_composeMultiAdaptive_iff,
    eval_run_execSystem_composeMultiAdaptive_toJoint,
    pushEmulatesWithin_toJoint_multiSession,
    pushEmulatesWithin_multiSession_toJoint
  ]
  review := .recorded
  scope := "Library-original independent formulation (not the PPT ITM theorem of Canetti and \
    Rabin) in the statistical, unbounded-local-computation, call-bounded, single-token push \
    runtime and the snapshot adaptive-corruption model UC.Adaptive, for both corruption modes and \
    all native push adversaries and environments. If one protocol push-emulates the multi-session \
    extension of an ideal functionality at one initial corruption schedule, then an adaptive \
    hybrid calling it push-emulates the hybrid calling m independent sessions at that schedule. \
    The simulator budget and error are those of single-subroutine composition, with no factor m. \
    One corruption query corrupts a party in the hybrid and in every session. Requires a \
    polynomially call-bounded hybrid and ViewStableOnCorrupt for the hybrid and the realization \
    (vacuous for erasing protocols). Exact equality of the two ideal executions holds from fuel \
    pushExecFuel on and is not claimed below it. Fixed numbers of parties and sessions; no dynamic \
    session creation, write-once storage enforcement, or running-time bound."

register_result "uc-typedpush-adaptive-joint-state-execcut" where
  title := "Concrete and execution-capped adaptive joint-state UC for embedded pull participants"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveTypedPush_toJoint_execCut_of_corruptSync,
    adaptiveTypedPush_toJoint_advantage_le_of_corruptSync,
    isPPT_adaptiveTypedPush_toJoint
  ]
  corollaries := [
    eval_run_adaptiveTypedPushSystem_toJoint_multiSession
  ]
  review := .recorded
  scope := "Library-original independent formulation in the snapshot adaptive-corruption model \
    UC.Adaptive for pull-model adversaries and environments embedded in the push runtime by \
    adaptiveTypedPushSystem, not for native push participants. Covers a statistical bound at \
    arbitrary call budgets with no factor m, computational closeness under \
    AdaptiveProfile.execCut, and closed strict-PPT output laws. Every composition theorem assumes \
    a dummy-adversary simulator that satisfies CorruptSync. The execCut theorems also assume \
    erasing, reachably reply-bounded protocols, and closeness assumes a steady outer adversary. \
    The assumed subroutine closeness is stated for pull executions. Scheduler fuel and \
    network-call bounds are explicit hypotheses, sufficient and not claimed minimal. Closeness \
    ranges over uniform strict-PPT auxiliary-input samplers. Output laws do not bound the \
    scheduler's running time. Not the PPT ITM theorem of Canetti and Rabin."
