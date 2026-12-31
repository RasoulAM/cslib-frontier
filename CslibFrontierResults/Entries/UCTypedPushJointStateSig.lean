/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of joint-state signatures
-/

register_result "uc-typedpush-joint-state-sig" where
  title := "Embedded UC.TypedPush pull-bridge lift of static-corruption fsig-hybrid joint-state \
    signatures with exact simulator query budgets, Profile.execCut bounds, honest-run completion, \
    and sharp fuel lower bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigSim_isBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigSim_isExtQueryBounded_iff,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_jucSig_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_multiSig_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_multiSig_compSim_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_jucSig_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_jucSig_compSim_typedPush_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_jucSig_pushMultiSession_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_compSim_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_compose_toJoint_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_typedPush_of_polyBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_typedPush_indistinguishable,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_exec_jucSig_typedPush_of_cost,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_execCut_dummy_typedPush_concrete,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_execCut_typedPush_concrete,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_execCut_dummy_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_execCut_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_jucSig_honest_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_typedPush_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSig_typedPush_ideal_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.TypedPush.not_jucSig_typedPush_indistinguishableWithin_of_lt_fuel
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed and no hardness assumption used) lifting the fsig-hybrid joint-state signature \
    protocol jucSigProtocol m realizing (fsig.multiSession (Fin m)).toProtocol via jucSigSim m and \
    compSim (jucSigSim m) A into the statically typed three-role pull-bridge embedding \
    ucTypedPushSystem. Covers: (1) exact 0-call budget for jucSigProtocol m, exact three-regime \
    per-activation budget jucSigSimBudget m C (0 if m = 0, 1 if m > 0 and 0 in C, 2 if m > 0 and \
    0 not in C) for jucSigSim m with an iff tightness characterization on \
    Machine.IsExtQueryBounded, reachable-run sampling budgets (no protocol-side overhead for \
    either jucSigProtocol m or fsig.multiSession (Fin m)), and zero ideal-side timeout probability \
    for compSim (jucSigSim m) A at ucPullBridgeFuel bZ (tA * jucSigSimBudget m C) (real-side zero \
    timeout at ucPullBridgeFuel bZ tA follows directly from \
    eval_run_ucTypedPushSystem_none_eq_zero); (2) exact zero-error Option Bool run equality \
    (including compatibility with ucUntagJointProto (pushMultiSession (Fin m) (ucProtoComp \
    fsig.toProtocol k C))), concrete Game.IndistinguishableWithin bounds with per-test \
    external-query budgets, zero-error joint-state multi-session composition of UC.compose \
    rho.toJoint (jucSigProtocol m) against UC.composeMulti rho fsig.toProtocol via jointDemux \
    (compSim (hybridSim (jucSigSim m)) A) with external-query budget \
    tA * max 1 (jucSigSimBudget m C) and no call bound on rho, and polynomial-call-bounded and \
    asymptotic Game.Indistinguishable lifts; (3) for [NeZero m], execution-capped \
    (Computational.Profile.execCut) concrete RuntimeBudget lifts (jucSigExecCutRuntimeSource to \
    jucSigExecCutRuntimeTarget, query and fuel bounds only on sampler support), asymptotic \
    Computational.Close lifts (jucSigExecCutSource to jucSigExecCutTarget, extracting a \
    polynomial-time-computable bZ from the requestCost bound in the dummy lift), and \
    steadiness-free closed IsPPT encBool output laws (requiring AdversaryRequestCostBounded and a \
    PolyBounded requestCost bound, certified via pull equivalence eval_exec_ucTypedPushSystem \
    rather than a Turing machine running TypedPush); (4) honest-run completion \
    (eval_run_jucSig_honest_typedPush) at C = empty for all j0, j1 : Fin m and pk, msg, sig, \
    verifying shared-key reuse without a second deliverKeyGen, signing, completeness on j0, and \
    cross-session rejection on j1 when j0 != j1 at fuels ucPullBridgeFuel 20 1 = 81 and \
    ucPullBridgeFuel 20 2 = 121; and (5) sharp fuel lower bounds: on repeatPushProbeEnv with \
    pollSign, ucPullBridgeFuel bZ 1 = 4 * bZ + 1 is single-step sharp on the real side and \
    ucPullBridgeFuel bZ 0 = 2 * bZ + 1 on the ideal side (exact for m = 0), giving advantage 1 on \
    2 * bZ + 1 <= f < 4 * bZ + 1 and 0 at 4 * bZ + 1; on repeatPushProbeEnv with JucNetQ.key j \
    (m > 0), ucPullBridgeFuel bZ 1 is single-step sharp on the ideal side (exact when 0 in C); and \
    under-fueling either side refutes ucWithinCalls bounds below 1. For m > 0 and 0 not in C, \
    jucSigSimBudget m C = 2 is the exact per-activation IsExtQueryBounded bound (attained in a \
    reachable simulator state with vk = some []), while ucPullBridgeFuel bZ 2 = 6 * bZ + 1 is \
    sufficient and not claimed tight from initialization. Model boundaries: embedded pull-model \
    components only (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent \
    adversaries or EnvComponent environments; runtime i in C checks remain inside \
    UC.corruptRouter; fixed two parties (Fin 2), fixed session count m (m >= 1 for word-port \
    theorems), static corruption shared across all sessions, adversary-scheduled pull exchanges \
    with untagged outputs and no automatic ssid notifications, and one shared ideal fsig (the \
    plain-model EUF-CMA layer JointStateSignature/Composed/ is separate and not lifted here); \
    jucSigExecCutSource retains JucSigAdversaryAdmissible (including .steady and .sends) on \
    general A and a polynomial-time-computable requestCost bound on Z, Computational.Close \
    quantifies over uniform strict-PPT auxiliary-input samplers, and general-adversary lifts take \
    an explicit request-uniform Machine.IsExtQueryBounded bound tA; no equivalence with \
    interactive Turing machine UC (Canetti2020, CanettiRabin2003) is claimed."
