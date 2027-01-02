/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.TypedPush.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.TypedPush.Sharpness

/-!
# Collected results: typed-push (`UC.TypedPush`) lift of multi-session UC DHKE
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-dhke-multisession-budgets" where
  title := "External-query budgets and pre-state tightness for the multi-session UC DHKE \
    simulator in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    dhMultiSim_isExtQueryBounded,
    dhMultiSim_isExtQueryBounded_three,
    dhMultiSim_isExtQueryBounded_iff
  ]
  review := .recorded
  scope := "Independent formulation characterizing exact \
    per-activation external-query budgets dhMultiSimExtQueries for dhMultiSim F SID (1 when both \
    parties are corrupted, 3 otherwise; private dhResolveExps coin draws uncharged) and sharp \
    pre-state tightness via dhMultiSim_isExtQueryBounded_iff across all four static corruption \
    sets (not 0 on .inr (.inl ()) from [], and not 2 on leak from explicit pre-states for \
    single-party and empty corruption). Background literature: Canetti2020, CanettiRabin2003. \
    Model boundaries: pull-model simulator dhMultiSim F SID (supplying the IsExtQueryBounded \
    inputs for ucTypedPushSystem in uc-typedpush-dhke-multisession), fixed Fin 2, static \
    corruption C : Finset (Fin 2); Machine.IsExtQueryBounded quantifies over all simulator \
    pre-states and untruncated replies; no equivalence with polynomial-time ITM UC."

register_result "uc-typedpush-dhke-multisession-sharpness" where
  title := "Fuel-timeout sharpness thresholds for multi-session UC DHKE in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    dhMulti_typedPush_party_fuel_sharpness,
    dhMulti_typedPush_params_fuel_sharpness,
    dhMultiCorruptReleaseEnv_isQueryBounded,
    dhMulti_typedPush_corruptRelease_fuel_sharpness,
    not_dhMulti_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Independent formulation proving exact asymmetric \
    repeatPushProbeEnv (.inl p) thresholds (ideal ucPullBridgeFuel bZ 0 vs. real \
    ucPullBridgeFuel bZ 1, advantage 1 at equal fuel 4 * bZ for bZ >= 1), symmetric \
    .inr (.inl ()) thresholds (ucPullBridgeFuel bZ 1), a reachable 2-query C = {0} release probe \
    dhMultiCorruptReleaseEnv reaching the 3-query flush path from [] (ideal 12 vs. 13, real 9, \
    advantage 1 at equal fuels 9..12), and fuel-deficit refutation of epsilon < 1 bounds. \
    Background literature: Canetti2020. \
    Model boundaries: embedded pull-model wrappers in ucTypedPushSystem only; fuel-deficit gaps \
    reflect scheduler timeout alone, not protocol attacks; no equivalence with ITM UC."

register_result "uc-typedpush-dhke-multisession" where
  title := "Typed-push (UC.TypedPush pull-bridge) lift of static-corruption multi-session UC \
    Diffie-Hellman key exchange with DDH upper bounds and Profile.execCut lifts"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_dhMulti_dummy_typedPush_eq_of_nonempty,
    eval_exec_dhMulti_typedPush_eq_of_nonempty,
    dhMulti_corrupt_dummy_typedPush_indistinguishableWithin,
    dhMulti_corrupt_typedPush_indistinguishableWithin,
    advantage_dhMulti_dummy_typedPush_le_of_queryBounded,
    advantage_dhMulti_typedPush_le_of_queryBounded,
    dhMulti_dummy_typedPush_indistinguishableWithin_of_ddh_of_reduction_within,
    dhMulti_typedPush_indistinguishableWithin_of_ddh_of_reduction_within,
    exists_withinDDHControl_dhMulti_typedPush_le,
    exists_withinDDHControl_dhMulti_dummy_typedPush_le,
    dhMulti_typedPush_dummy_execCut_of_ddh,
    dhMulti_typedPush_execCut_of_ddh,
    isPPT_real_exec_dhMulti_typedPush_execCut,
    isPPT_ideal_exec_dhMulti_corrupt_typedPush_execCut,
    not_dhMulti_typedPush_indistinguishableWithin_ucWithinCalls
  ]
  review := .recorded
  scope := "Independent formulation lifting multi-session \
    Diffie-Hellman key exchange (dhMultiReal F gen SID, (fkeGroupMulti F gen SID).toProtocol, \
    dhMultiSim F SID, and compSim (dhMultiSim F SID) A) into ucTypedPushSystem. Background \
    literature: Canetti2020, CanettiRabin2003, BonehShoup2023. Covers: exact zero-error \
    corrupted-session (C.Nonempty) PMF equality and Game.IndistinguishableWithin transfers; \
    pointwise concrete factor-1 DDH upper bounds for dummy and general adversaries, conditional \
    Game.IndistinguishableWithin transfers, and uniform finite-control WithinDDHControl \
    reductions over ucTypedPushSampled (hoisting (Q, B) ahead of gen, epsilonDDH, kappa, query \
    bounds, and fuel schedules); Profile.execCut Computational.Close lifts under DDH with query \
    bounds and fuel schedules strictly inside Computational.Close (never gating target \
    eligibility or test admission); DDH-free closed IsPPT encBool output-law transfers (via \
    eval_exec_ucTypedPushSystem, not a TM simulating the push scheduler directly); and the \
    7-query ucWithinCalls impossibility separation for every simulator S and every ideal fuel \
    fuelI (no IsExtQueryBounded or ideal-fuel bound). \
    Model boundaries: embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp) only, not \
    arbitrary native PushComponent or EnvComponent participants; fixed Fin 2, one static \
    corruption set C : Finset (Fin 2) across all SID sessions; general Profile.execCut lifts \
    inherit DhMultiAdversaryAdmissible (SteadyAdversaryAdmissible) and HasPolyRequestCost; \
    conditional Game.IndistinguishableWithin transfers inherit hMap (WithinDDH) (plus \
    Machine.IsBounded and ucWithinCalls for ucAbsorbBound in the general version); uniform \
    finite-control reductions extract (Q, B) from uniform strict-PPT certificates rather than a \
    single-kappa budget compiler; no equivalence with polynomial-time ITM UC is claimed."
