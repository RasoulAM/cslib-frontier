/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.JointStateTypedPush

/-!
# Collected results: `UC.TypedPush` pull-bridge lift for joint-state `SyncSig`
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-syncsig-jointstate-budgets" where
  title := "UC.TypedPush amortized potential budgets and pull-to-push bridges for \
    fixed-m shared-key joint-state SyncSig (wrapper-only)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    extPotBound_jucMultiSyncSigSim,
    not_isExtQueryBounded_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_compSim_jucMultiSyncSigSim,
    eval_run_jucMultiSyncSig_pushMultiSession_eq,
    eval_run_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim
  ]
  corollaries := [
    isExtQueryBounded_jucMultiSyncSigSim_of_inactive,
    isBounded_jucMultiSyncSigSim_of_inactive,
    isQueryBounded_run_jucMultiSyncSigSim_of_inactive,
    eval_exec_ucTypedPushSystem_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_jucMultiSyncSigSim_none_eq_zero,
    eval_exec_ucTypedPushSystem_compSim_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_compSim_jucMultiSyncSigSim_none_eq_zero,
    eval_exec_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_hybridSim_jucMultiSyncSigSim_none_eq_zero,
    eval_exec_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim,
    eval_run_ucTypedPushSystem_composeMulti_jucMultiSyncSigSim_none_eq_zero
  ]
  review := .recorded
  scope := "Wrapper-only static-corruption single-token UC.TypedPush pull-bridge budgets for \
    fixed-m shared-key joint-state SyncSig (jucMultiSyncSigSim, compSim, hybridSim, and \
    jointDemuxRelay over opaque round-0 rogue-key-capable fMultiSyncNet). Does not claim ITM JUC \
    [CanettiRabin2003], ITM UC [Canetti2020], or standalone native-push realization. Reuses \
    UC.TypedPush.Potential and multiSyncSigSimPot/extPotBound_multiSyncSigSim from \
    SyncSig.MultiWordTypedPush. Gives amortized linear fuel via bufferedCount conservation \
    (factor multiSyncSigSimQueryFactor n (m * cap kappa) rounds C for jucMultiSyncSigSim and \
    max 1 of that factor for hybridSim and jointDemuxRelay) despite \
    not_isExtQueryBounded_jucMultiSyncSigSim, plus inactive zero/sampling budgets and \
    ucUntagJointProto (pushMultiSession ...) compatibility."

open Cslib.Crypto.Protocols.UC in
register_result "uc-typedpush-syncsig-jointstate" where
  title := "UC.TypedPush pull-bridge security, composed execCut EUF-CMA, and fuel sharpness for \
    fixed-m shared-key joint-state SyncSig (wrapper-only)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    jucMultiSyncSig_exact_dummy_typedPush_indistinguishableWithin,
    jucMultiSyncSigCompose_exact_typedPush_indistinguishableWithin,
    advantage_jucMultiSyncSig_typedPush_le_eufCma,
    advantage_jucMultiSyncSigCompose_typedPush_le_eufCma,
    jucMultiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction,
    jucMultiSyncSigCompose_typedPush_indistinguishableWithin_of_eufCma_reduction,
    jucMultiSyncSig_execCut_dummy_typedPush_close,
    jucMultiSyncSig_execCut_admissible_typedPush_close,
    jucMultiSyncSigCompose_execCut_admissible_typedPush_close,
    isPPT_exec_jucMultiSyncSigCompose_typedPush_of_cost,
    jucMultiSyncSigFuelEnv_real_typedPush_fuel_sharp,
    jucMultiSyncSigFuelEnv_sim_typedPush_fuel_sharp,
    advantage_jucMultiSyncSigFuelEnv_real_vs_sim_eq_one
  ]
  corollaries := [
    eval_exec_jucMultiSyncSig_of_exact,
    eval_exec_jucMultiSyncSigCompose_of_exact,
    isQueryBounded_jucMultiSyncSigFuelEnv
  ]
  review := .recorded
  scope := "Wrapper-only static-corruption single-token UC.TypedPush pull-bridge lift of \
    fixed-m shared-key joint-state SyncSig (jucMultiSyncSigProtocol, \
    compose rho.toJoint jucMultiSyncSigProtocol, and composeMulti rho fMultiSyncSigWord) \
    over opaque round-0 rogue-key-capable fMultiSyncNet. Does not claim ITM JUC \
    [CanettiRabin2003], ITM UC [Canetti2020], or standalone native-push realization. \
    Concrete (n - C.card)-loss EUF-CMA bounds have factor 1 in m and cap and require query/fuel \
    bounds only on sampler support. ExecCut closeness inherits SteadyMultiHybrid, \
    SteadyAdversaryAdmissible, HasPolyRequestCost, and direct per-run query bounds bZ; the closed \
    IsPPT output-law theorem (isPPT_exec_jucMultiSyncSigCompose_typedPush_of_cost, covering real, \
    hybrid, and ideal conjuncts) requires neither S.EUFCMA nor SteadyAdversaryAdmissible and keeps \
    tight real-only fuel ucPullBridgeFuel (bZ kappa z) (tA kappa). Fuel sharpness achieves exact \
    advantage 1 at both ucPullBridgeFuel bZ 1 and ucPullBridgeFuel bZ (n + 1). The \
    *_typedPush_indistinguishableWithin_of_eufCma_reduction theorems are conditional algebraic \
    transfer steps taking caller-supplied reduction membership hMap outside \
    IsExactMultiSyncSigRegime."
