/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.MultiWordTypedPush

/-!
# Collected results: `UC.TypedPush` pull-bridge lift for multi-word synchronous signatures
-/

register_result "uc-typedpush-multiword-syncsig" where
  title := "UC.TypedPush pull-bridge lift for multi-word synchronous signatures \
    (amortized linear fuel, concrete/execCut EUF-CMA, and fuel sharpness; wrapper-only)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_multiSyncSigSim,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_compSim_multiSyncSigSim,
    Cslib.Crypto.Protocols.UC.multiSyncSig_exact_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.multiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction,
    Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_dummy_typedPush_close,
    Cslib.Crypto.Protocols.UC.multiSyncSig_execCut_admissible_typedPush_close,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_multiSyncSig_execCut_typedPush,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_multiSyncSig_execCut_typedPush,
    Cslib.Crypto.Protocols.UC.multiSyncSigFuelEnv_real_typedPush_fuel_sharp,
    Cslib.Crypto.Protocols.UC.multiSyncSigFuelEnv_sim_typedPush_fuel_sharp,
    Cslib.Crypto.Protocols.UC.advantage_multiSyncSigFuelEnv_real_vs_sim_eq_one
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_multiSyncSigSim,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_multiSyncSigSim_none_eq_zero,
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_compSim_multiSyncSigSim,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_multiSyncSigSim_of_inactive
  ]
  review := .recorded
  scope := "Wrapper-only static-corruption single-token UC.TypedPush pull-bridge lift of \
    multiSyncSigProtocol (fixed n, rounds, opaque fMultiSyncNet, exponential-in-(n * rounds) \
    padding) against DolevStrong.fMultiSyncSigWord; does not claim ITM UC [Canetti2020] or \
    standalone TypedPush realization (#5285). ExecCut closeness theorems inherit \
    SteadyAdversaryAdmissible (#5293), HasPolyRequestCost, and direct per-run environment query \
    bounds; multiSyncSig_typedPush_indistinguishableWithin_of_eufCma_reduction is a \
    conditional algebraic transfer step taking caller-supplied reduction membership hMap outside \
    IsExactMultiSyncSigRegime. Uses buffered-packet potential conservation to achieve linear \
    amortized simulator fuel ucPullBridgeFuel bZ \
    (multiSyncSigSimQueryFactor n (cap kappa) rounds C) (n + 1 active, exact zero bound \
    inactive) despite not_isExtQueryBounded_multiSyncSigSim, while keeping tight real-only \
    fuel on real-side IsPPT bounds, with exact advantage-1 sharpness at both thresholds. All \
    computational security theorems rest solely on WordSignatureScheme.EUFCMA."
