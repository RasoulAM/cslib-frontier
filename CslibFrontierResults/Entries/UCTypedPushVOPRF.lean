/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of verifiable `2HashDH` UC VOPRF
-/

register_result "uc-typedpush-voprf" where
  title := "Typed-push (UC.TypedPush pull-bridge) realization of static-corruption verifiable \
    2HashDH UC VOPRF with concrete budgets, a GapCDH Profile.execCut lift, and fuel sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_voprfReal_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_fvoprf_voprfSim_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.not_isBounded_voprfRealSampled,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvoprf_voprfSimSampled_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fvoprf_voprfSim_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.closeTo_run_voprf_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.closeTo_run_voprfSampled_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.closeTo_run_voprfSampled_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.voprfSampled_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.voprfSampled_typedPush_corrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.voprf_typedPush_prePublishPK_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.voprf_typedPush_honestTest_eq_pure_true,
    Cslib.Crypto.Protocols.UC.TypedPush.voprfSampled_typedPush_execCut_of_gapCDH,
    Cslib.Crypto.Protocols.UC.TypedPush.voprfSampled_typedPush_real_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.TypedPush.voprfSampled_typedPush_ideal_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.TypedPush.not_voprfSampled_typedPush_indistinguishableWithin_lowFuel
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) lifting verifiable 2HashDH UC VOPRF (fair-coin voprfRealSampled and exact voprfReal \
    realizing fvoprf with voprfSimSampled and voprfSim) into the statically typed three-role \
    pull-bridge embedding ucTypedPushSystem. Covers: (1) unconditional unifSpec-call budgets for \
    exact voprfReal and (fvoprf, compSim voprfSim A), and impossibility of state-uniform \
    Machine.IsBounded for voprfRealSampled (voprfROSampled stores secParam in RandomOracleState; \
    total fair-coin run budgets for voprfRealSampled and voprfSimSampled require a k-fixed and \
    descriptor-clamped proxy); (2) unconditional ideal-side zero-timeout completion at \
    ucPullBridgeFuel bZ (tA * 2) for both composed simulators (real-side completion at \
    ucPullBridgeFuel bZ tA comes directly from eval_run_ucTypedPushSystem_none_eq_zero), \
    independent of private coin draws and group orders; (3) concrete CloseTo and \
    Game.IndistinguishableWithin bounds across all static \
    corruption sets C : Finset (Fin 2) (exposing explicit voprfGapCDHRed and voprfOMGapDHRed \
    success probabilities via voprfPushError and voprfDHError with no hardness or \
    reduction-admissibility premises; only the reply-windowed reductions voprfGapCDHRedCut and \
    voprfOMGapDHRedCut carry IsOraclePPTOn), unconditional corrupted-server and exact \
    pre-publishPK bounds, and exact honest-run correctness on voprfHonestTest; (4) the \
    execution-capped Computational.Profile.execCut lift voprfSampled_typedPush_execCut_of_gapCDH \
    from voprfExecCutSource under GapCDH alone when {1} is excluded (the four \
    OneMoreGapDH-conditional lifts \
    close_voprfSampled_typedPush_of_gapCDH_oneMoreGapDH_of_cost, \
    voprfSampled_typedPush_execCut_of_gapCDH_oneMoreGapDH, \
    voprfSampled_typedPush_execCut_of_oneMoreGapDH, and \
    voprfSampled_typedPush_dummy_execCut_of_gapCDH_oneMoreGapDH stay proved and documented in \
    UCVOPRF/TypedPush.lean and are omitted here because \
    DecodablePrimeOrderGroupFamily.OneMoreGapDH is classified novel in assumptions.md); and (5) \
    exact one-query fuel-timeout sharpness on voprfProbeEnv: real \
    timeout 1 at fuel 4 vs 0 at 5 = ucPullBridgeFuel 1 1 (all C), ideal timeout 1 at fuel 6 vs 0 \
    at 7 = ucPullBridgeFuel 1 2 (0 not in C, including equal fuel 6), each giving advantage 1 and \
    refuting every one-call bound below 1 whenever one side is under-fueled while the other meets \
    its threshold. Model boundaries: embedded pull-model components only \
    (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native push adversaries or environments; \
    fixed two-party, single-session, single-pending-slot, static corruption, local programmable \
    random oracle fro, implicit trusted setup and authenticated honest-sender channels, shared \
    write-once pubKey, and RFC 9497 mode 0x01 deviations of UCVOPRF.Protocol; general execCut \
    lifts require an explicit query-uniform per-activation bound tA on A and explicit bZ on Z; \
    Protocol.IsPPT for voprfRealSampled/fvoprf and Computational.BoundedEmulation are not proved; \
    fuel sharpness is for bZ = 1 only; no equivalence with polynomial-time ITM UC (Canetti2020) \
    is claimed."
