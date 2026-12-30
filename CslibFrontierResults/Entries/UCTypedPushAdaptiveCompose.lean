/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Compose
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Emulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.Separation

/-!
# Collected results: adaptive UC emulation and composition in `UC.TypedPush`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-native-bridge" where
  title := "Native push executions of snapshot adaptive protocols as call-bounded pull executions"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_execSystem_eq_adaptiveExec
  ]
  corollaries := [
    eval_pushExec_eq_adaptiveExec,
    pushToPullEnv_pullToPushEnv,
    eval_adaptiveExec_pushToPullAdv_pullToPushAdv,
    eval_adaptiveExec_pushToPullAdv_dummy,
    eval_run_plugSystem_adaptiveRouter_eq_execSystem
  ]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token push runtime and the snapshot \
    adaptive-corruption model UC.Adaptive. Every native push adversary with at most t reply rounds \
    per cascade and every native push environment with at most m emissions, including yielding and \
    halting ones, run against the routed protocol with exactly the Option Bool law of \
    UC.adaptiveExec on their pull views, once fuel reaches pushExecFuel m t. Translating a \
    call-bounded pull participant into a native one and back preserves its pull executions. \
    Counts scheduler steps, not Word-RAM or Turing-machine time; no write-once storage \
    enforcement and no PPT ITM claim."

register_result "uc-typedpush-adaptive-emulation" where
  title := "Snapshot adaptive UC emulation as native push emulation in the call-bounded model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveEmulates_iff_pushEmulates,
    adaptiveEmulates_iff_pushEmulatesDummy
  ]
  corollaries := [
    pushEmulatesWithin_of_adaptiveEmulatesWithin,
    adaptiveAdvantage_pushToPullAdv,
    adaptiveEmulatesDummyWithin_of_pushEmulatesDummyWithin,
    exists_pushAdvantage_eq_one_of_initial_ne
  ]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token push runtime and the snapshot \
    adaptive-corruption model UC.Adaptive, for both corruption modes. Pull adaptive emulation \
    holds exactly when native push emulation, equivalently its dummy-adversary form, holds for \
    every initial corruption schedule, over all polynomially call-bounded native adversaries, \
    simulators, and environments. If the initial corruption schedules of the two protocols \
    differ, one environment with a single emission has advantage exactly 1 against every native \
    simulator. Local computation, state, and message sizes are unbounded; this is not Canetti's \
    PPT ITM model."

register_result "uc-typedpush-adaptive-separation" where
  title := "Static versus adaptive push emulation and exact fuel in the call-bounded model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pushEmulates_static_and_not_adaptive_sepAdapt,
    exists_eval_run_none_eq_ite_pushExecFuel
  ]
  corollaries := [
    pushAdvantage_sepAdapt_eq_half
  ]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token push runtime and the snapshot \
    adaptive-corruption model UC.Adaptive. A fixed one-party erasing pair push-emulates under \
    static corruption for every initial corruption schedule but not under adaptive corruption, \
    where every polynomially call-bounded native simulator has advantage exactly 1/2 against one \
    explicit environment. For every adaptive protocol with a nonempty network-query type \
    (given an explicit query witness in UC.AdaptiveNetQ n In NetQ), pushExecFuel m t is the exact \
    fuel threshold: some deterministic participants within the budgets time out with probability 1 \
    below it and with probability 0 from there on. Fuel counts scheduler steps, not Word-RAM or \
    Turing-machine time."

register_result "uc-typedpush-adaptive-composition" where
  title := "Single-subroutine adaptive UC composition in call-bounded statistical push semantics"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PushEmulatesWithin.composeAdaptive,
    PushEmulates.composeAdaptive
  ]
  corollaries := [
    PushEmulates.composeAdaptive_trans
  ]
  review := .recorded
  scope := "Library-original independent formulation (not Canetti's PPT ITM composition theorem) \
    in the statistical, unbounded-local-computation, call-bounded, single-token push runtime and \
    the snapshot adaptive-corruption model UC.Adaptive. If a subroutine push-emulates another at \
    one initial corruption schedule, so do the hybrids built from them by UC.composeAdaptive at \
    that same schedule, where one corruption query corrupts a party in the hybrid and in its \
    subroutine together. \
    Requires a polynomially call-bounded adaptive hybrid and ViewStableOnCorrupt for the hybrid \
    and both subroutines (vacuous for erasing protocols). One subroutine instance; no dynamic \
    spawning, multi-session replacement, write-once storage enforcement, or Word-RAM time bounds."
