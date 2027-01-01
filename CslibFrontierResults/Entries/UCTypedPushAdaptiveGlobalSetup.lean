/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.GlobalSetup.Emulation

/-!
# Collected results: push-semantics adaptive UC composition with a shared global setup
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-adaptive-global-setup-budgets" where
  title := "Open adaptive router factorization and setup-query budgets for push-semantics adaptive \
    UC with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [adaptiveRouter_close_handle_eq, isExtQueryBounded_adaptiveGCompose]
  corollaries := [applyInitialCorruptions_close, isExtQueryBounded_adaptiveGOpenRouter,
    cascadeBounded_adaptiveGProtoComp, gPushExecFuel_zero_right,
    gPushExecFuel_succ_right, gPushExecFuel_eq_ucGPullBridgeFuel]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, fixed-n-party, single-token four-role push runtime \
    (gExecSystem) and UC.AdaptiveGlobalSetup. Factors UC.adaptiveRouter on P.close G through \
    adaptiveGOpenRouter and G, bounds external setup queries and protocol reply cascades \
    (including adaptiveGComposeQueryBound), and relates gPushExecFuel to pushExecFuel, \
    gReactiveBurstFuel, and ucGPullBridgeFuel. Counts calls and steps, not Word-RAM or TM time."

register_result "uc-typedpush-adaptive-global-setup-bridge" where
  title := "Native four-role push-to-pull bridge for adaptive UC with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [eval_run_gExecSystem_eq_adaptiveGExec]
  corollaries := [eval_gPushExec_eq_adaptiveGExec, eval_run_gExecSystem_adaptiveG_none_eq_zero,
    pushToPullGEnv_pullToPushGEnv, eval_adaptiveGExec_pushToPullGAdv_pullToPushGAdv,
    eval_adaptiveGExec_pushToPullGAdv_dummy, pushToPullGAdv_polyBounded,
    pushToPullGEnv_polyBounded, pullToPushGAdv_polyBounded, pullToPushGEnv_polyBounded]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, fixed-n-party, single-token four-role push runtime \
    and UC.AdaptiveGlobalSetup. Equates every native four-role push run (including yielding, \
    halting, and direct setup queries) with UC.adaptiveGExec at gPushExecFuel m tA qP with no \
    query bound on G; round trips preserve pull environments, executions, and the dummy adversary \
    using pushPullAdvPoly and pushPullEnvPoly. No PPT ITM GUC/EUC or Word-RAM/TM time claim."

register_result "uc-typedpush-adaptive-global-setup-emulation" where
  title := "Bidirectional push-semantics adaptive UC emulation and empty-setup recovery with a \
    shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [adaptiveGEmulates_iff_pushGEmulates, adaptiveGEmulates_iff_pushGEmulatesDummy,
    pushGEmulates_adaptiveG_iff_dummy, forall_pushGEmulates_empty_iff]
  corollaries := [eval_gPushExec_pullToPushGEnv, pushGEmulatesWithin_of_adaptiveGEmulatesWithin,
    pushGEmulates_of_adaptiveGEmulates, adaptiveGEmulatesDummyWithin_of_pushGEmulatesDummyWithin,
    PushGEmulatesDummyWithin.pushGEmulatesWithin_adaptiveG, PushGEmulates.trans_adaptiveG,
    exists_gPushAdvantage_eq_one_of_initial_ne]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, fixed-n-party, single-token four-role push runtime \
    and UC.AdaptiveGlobalSetup, for protocols with per-activation external setup-query bounds qP, \
    qQ. Pull UC.AdaptiveGEmulates holds iff native PushGEmulates (or PushGEmulatesDummy) holds at \
    every initial corruption schedule C0; single-schedule dummy completeness and asymptotic \
    transitivity hold, empty-setup matches three-role PushEmulates, and distinct initial \
    corruption sets give advantage 1 against any native simulator at fuel >= 3. Not PPT ITM."

register_result "uc-typedpush-adaptive-global-setup-composition" where
  title := "Push-semantics single-subroutine adaptive UC composition with a shared global setup \
    (call-bounded statistical model)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [PushGEmulatesWithin.composeAdaptiveG, PushGEmulates.composeAdaptiveG]
  corollaries := [PushGEmulates.composeAdaptiveG_trans]
  review := .recorded
  scope := "Library-original independent formulation (not the PPT ITM composition theorems of \
    CanettiDPW2007 or Canetti2020) in the statistical, unbounded-local-computation, call-bounded, \
    fixed-n-party, single-token four-role push runtime and UC.AdaptiveGlobalSetup. Replacing one \
    subroutine session inside a polynomially call-bounded UC.AdaptiveGlobalHybridProtocol \
    preserves concrete and asymptotic four-role push emulation at the same single initial \
    corruption schedule C0 (via UC.exists_adaptiveGCompose_dummy_sim) while Z, A/S, caller, and \
    subroutine share one live non-programmable setup G. Requires external setup-query bounds on \
    both subroutines (none on G) and ViewStableOnCorrupt on the caller and both closed \
    subroutines. Caller-oblivious setup not notified of corruptions; caller setup calls are \
    party-tagged and refused once corrupted; no dynamic spawning or Word-RAM/TM time bounds."

register_result "uc-typedpush-adaptive-global-setup-separation" where
  title := "Exact four-role fuel sharpness and stateful non-programmability separation for \
    push-semantics adaptive UC with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [exists_eval_run_none_eq_ite_gPushExecFuel,
    advantage_gExecSystem_latch_active_eq_one, not_pushGEmulates_adaptiveLatch_empty]
  corollaries := [pushEmulates_adaptiveLatch_close, pushGEmulates_adaptiveLatch_corrupt]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token four-role push runtime and \
    UC.AdaptiveGlobalSetup. Given a setup-query witness g0, gPushExecFuel m tA qP is the exact \
    timeout threshold (probability 1 below, 0 at and above). Over UC.flagSetup true, \
    activeLatchEnv queries honest party 0, activates any (even unbounded) native PushComponent \
    simulator, then queries the latch directly, achieving advantage 1 at real fuel >= 9 and all \
    ideal fuels and refuting PushGEmulates at C0 = empty. The same pair satisfies three-role \
    PushEmulates with private latch copies and four-role PushGEmulates at C0 = {0}."
