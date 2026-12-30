/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.TypedPush

/-!
# Collected results: embedded typed-push (`UC.TypedPush`) lift of random-oracle UC commitment
-/

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-ro-commitment" where
  title := "Embedded typed-push (UC.TypedPush pull-bridge) lift of static-corruption local \
    random-oracle UC bit commitment, with tight query/fuel budgets and fuel sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    roCommitProtocol_isBounded,
    roCommitSim_isExtQueryBounded_iff,
    isExtQueryBounded_compSim_roCommitSim,
    isQueryBounded_run_roCommit_typedPush,
    isQueryBounded_run_fcom_roCommitSim_typedPush,
    isQueryBounded_run_fcom_roCommit_typedPush,
    eval_run_fcom_roCommitSim_typedPush_none_eq_zero,
    eval_run_fcom_roCommit_typedPush_none_eq_zero,
    roCommit_typedPush_corruptBoth_dummy_indistinguishableWithin,
    roCommit_typedPush_corruptBoth_indistinguishableWithin,
    roCommit_typedPush_honestCommitter_dummy_indistinguishableWithin,
    roCommit_typedPush_corruptCommitter_dummy_indistinguishableWithin,
    roCommit_typedPush_dummy_indistinguishableWithin,
    roCommit_typedPush_indistinguishableWithin,
    roCommit_typedPush_execCut_dummy_runtime,
    roCommit_typedPush_callBounded,
    roCommit_typedPush_dummy_close,
    roCommit_typedPush_admissible_close,
    roCommit_typedPush_dummy_execCut,
    roCommit_typedPush_admissible_execCut,
    isPPT_real_exec_roCommit_typedPush_of_cost,
    isPPT_ideal_exec_roCommit_typedPush_of_cost,
    isPPT_real_exec_roCommit_typedPush_execCut,
    isPPT_ideal_exec_roCommit_typedPush_execCut,
    isPPT_ideal_exec_roCommitSim_typedPush_execCut,
    roCommitProbeEnv_isQueryBounded,
    roCommit_typedPush_real_fuel_sharpness,
    roCommit_typedPush_ideal_fuel_sharpness,
    not_roCommit_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption) lifting roCommitProtocol realizing fcom into \
    the statically typed three-role pull-bridge embedding ucTypedPushSystem. Wrapper-only scope: \
    quantifies strictly over embedded pull-model wrappers \
    (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent adversaries or \
    EnvComponent environments; no equivalence with interactive Turing machine UC (Canetti2020) is \
    claimed. Inherits the fixed two-party, single-session, static-corruption (C : Finset (Fin 2)) \
    model, built-in authenticated 0-to-1 channel, and local simulator-programmable random oracle \
    froDyadic (not global setup, CanettiDPW2007). Covers: (1) tightened 2-call per-activation \
    bound for roCommitProtocol, exact corruption-indexed external-query characterization \
    roCommitSimExtQueries (0 for {0, 1}, 1 for {1}, 2 for empty and {0}), reachable-run sampling \
    budgets, and zero-timeout completion; (2) concrete Game.IndistinguishableWithin lifts across \
    all corruption regimes (external-query-only at C = {0, 1}; total-call ucWithinCalls/IsBounded \
    inherited from ROCommitment.Concrete elsewhere) and the fixed-dummy RuntimeBudget lift (which \
    bounds (Z, draw) and roCommitReplyCap without arbitrary-adversary description-size bounds, \
    #5285); (3) asymptotic call-bounded, uncapped roCommitSource, and Profile.execCut \
    (fcomExecCutTarget) lifts for dummy and SteadyAdversaryAdmissible adversaries with \
    explicit external-query bounds and separate real/ideal ucPullBridgeFuel schedules, plus \
    closed strict-PPT IsPPT encBool output laws (real-only fuel on real runs; minimal \
    AdversaryRequestCostBounded and roCommitExecCutSource variants); and (4) exact \
    one-query (bZ = 1) fuel-timeout sharpness attaining advantage 1 at real threshold 5 (all C) \
    and ideal threshold ucPullBridgeFuel 1 (roCommitSimExtQueries C) for every nonempty C (3, 5, \
    7; at C = empty a single query from idle fcom cannot trigger the second query, and for \
    bZ >= 2 ucPullBridgeFuel bZ 2 is a sufficient per-activation bound rather than sharp)."
