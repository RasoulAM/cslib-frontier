/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup

/-!
# Collected results: typed-push shared non-programmable global setup
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-global-setup-wiring" where
  title := "Call-bounded typed-push global-setup wiring, isolation, and reactive termination"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    support_gPushWiring_setup_query_origin, support_gPushWiring_env_globalReply_from_setup,
    support_gPushWiring_proto_globalReply_from_setup, support_runFull_output_isSome_gExecSystem,
    eval_run_none_eq_zero_gExecSystem, eval_run_gExecSystem_eq_plugSystem_gSetupCtx,
    outerExitsWithin_gSetupCtx, cascadeBounded_ucGProtoComp, cascadeBounded_ucGAdvComp,
    emitBounded_ucGEnvComp
  ]
  review := .recorded
  scope := "Original formulation in the statistical, unbounded-local-computation, call-bounded, \
    single-token typed-push runtime (UC.TypedPush) with static wiring; Canetti2020 and \
    CanettiDPW2007 (ePrint 2006/432) are background only (not PPT ITM GUC/EUC or UC, Word-RAM \
    time, import tokens, or dynamic SIDs). Covers four-role direct wiring (Z, P, A on dedicated \
    GCaller ports of shared live G), multi-step wire-log provenance (neither A nor P can forge or \
    intercept Z <-> G traffic; A cannot spoof P's G replies), reactive termination at \
    reactiveGlobalFuel m (gReactiveBurstFuel tA tP), plugging into gSetupCtx/gSessionSub, outer \
    exit at 2 * m + 2, and CascadeBounded/EmitBounded bounds for UC.GlobalSetup pull wrappers \
    (noncomputable solely to compare Sigma GSpec reply tags without DecidableEq)."

register_result "uc-typedpush-global-setup-compose" where
  title := "Call-bounded typed-push global-setup burst-coupling lifts and single-slot composition"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_gExecSystem_le_of_subBurstCoupling, eval_exec_gExecSystem_eq_of_subBurstCoupling,
    gExecSystem_indistinguishableWithin_of_subBurstCoupling,
    gSetupCtx_compose_indistinguishableWithin_of_subBurstCoupling,
    gExecSystem_indistinguishableWithin_of_shared_subBurstCoupling,
    outerExitsWithin_gSlotCtx, eval_run_none_eq_zero_gSlot, runFrom_gSlot_env_globalQuery,
    eval_run_gSlot_eq_absorbEnv, advantage_gSlot_le_of_reactive
  ]
  review := .recorded
  scope := "Original formulation in the statistical, unbounded-local-computation, call-bounded, \
    single-token typed-push runtime with static wiring; not the PPT ITM GUC/EUC composition \
    theorem of CanettiDPW2007 (Theorem 2.3) or Canetti2020 (Theorem 3 or Theorem 22). Covers \
    session-level, nested-SubContext, and fixed-G gSharedSub SubBurstCoupling lifts at fuel \
    factor max 1 b2 (plus zero-timeout equality), and native single-slot composition via gSlotCtx \
    and AmbientContext.absorbEnv. In gSlotCtx, Z, rho, and A share G's .env port through the \
    fixed deterministic zero-sampling gCallerMuxComp (identical for caller-oblivious G such as \
    ucGSetupComp; caller-distinguishing G sees rho and A tagged .env), with 3-step Z -> G -> Z \
    non-interposition for synchronous G, outer exit at gSlotOuterFuel m tA (no cascade bound on \
    rho), same-fuel absorption (no F * k_out inflation), and reactive transfer at budget \
    gSlotOuterFuel m tA * t."

register_result "uc-typedpush-global-setup-bridge" where
  title := "Call-bounded typed-push UC.GlobalExec bridge and active non-programmability separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_ucGTypedPushSystem, eval_exec_ucGTypedPushSystem,
    eval_run_ucGTypedPushSystem_none_eq_zero, typedPush_of_gEmulatesWithin,
    half_le_advantage_gExecSystem_coinSetup_active
  ]
  review := .recorded
  scope := "Original formulation in the statistical, unbounded-local-computation, call-bounded, \
    fixed-n-party, static-corruption, single-token typed-push runtime with static wiring; not the \
    PPT ITM GUC/EUC model of CanettiDPW2007 or UC of Canetti2020. Equates ucGTypedPushSystem with \
    UC.GlobalExec for arbitrary dependent GSpec (no query bound on G) at ucGPullBridgeFuel bZ tA \
    tP = 2 * bZ * (max tP (tA * (tP + 1)) + 1) + 1 (external queries only; equals \
    ucPullBridgeFuel at tP = 0), and lifts UC.GEmulatesWithin over embedded pull-model wrappers \
    only (not arbitrary native push components; reachable-state sampling \
    bounds for continuation wrappers are left to a separate layer, as in PullBridge.lean). The \
    separation holds against every native PushComponent simulator S (unbounded) for UC.coinSetup: \
    advantage >= 1 / 2 for activeCoinDistinguisherEnv (fuel1 >= 11, all fuel2) even when S is \
    activated first (and may query UC.indepCoinFunc's backdoor and UC.coinSetup)."
