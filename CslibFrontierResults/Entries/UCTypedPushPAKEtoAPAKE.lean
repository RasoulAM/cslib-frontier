/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.TypedPushGlobal
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.TypedPushSeparations

/-!
# Collected results: embedded typed-push (`UC.TypedPush`) lift of salted-hash `PAKE-to-aPAKE`
-/

section
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-pake-to-apake" where
  title := "Embedded UC.TypedPush pull-bridge realizations of two-party static-corruption \
    local-RO salted-hash PAKE-to-aPAKE: tight budgets, concrete and execCut lifts, strict-PPT \
    output laws, and honest completion"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pakeToApakeLocal_isBounded_three,
    pakeToApakeSim_isExtQueryBounded_iff,
    pakeToApakeSimClean_isBounded_seven,
    pakeToApakeSimClean_isExtQueryBounded_iff,
    isQueryBounded_run_pakeToApakeLocal_typedPush,
    isQueryBounded_run_selectFapake_sim_typedPush,
    isQueryBounded_run_selectFapake_compSim_typedPush,
    eval_run_selectFapake_sim_typedPush_none_eq_zero,
    eval_run_selectFapake_compSim_typedPush_none_eq_zero,
    eval_run_pakeToApakeSimClean_typedPush_eq,
    pakeToApakeStatic_typedPush_dummy_indistinguishableWithin,
    pakeToApakeLocal_typedPush_noCompromise_dummy_indistinguishableWithin,
    pakeToApakeStatic_typedPush_indistinguishableWithin_ext,
    pakeToApakeStatic_typedPush_indistinguishableWithin,
    pakeToApake_typedPush_corruptBoth_indistinguishableWithin,
    pakeToApakeLocal_typedPush_serverCorrupt_indistinguishableWithin,
    pakeToApakeHonestCompleteEnv_isQueryBounded,
    pakeToApakeLocal_typedPush_honest_complete,
    pakeToApakeStatic_typedPush_callBounded,
    pakeToApakeStatic_typedPush_dummy_execCut,
    pakeToApakeStatic_typedPush_execCut,
    pakeToApakeLocal_typedPush_corruptServer_dummy_execCut,
    pakeToApakeLocal_typedPush_corruptServer_execCut,
    isPPT_ideal_exec_selectFapake_typedPush_of_cost,
    isPPT_real_exec_pakeToApake_typedPush_of_cost,
    isPPT_ideal_exec_pakeToApake_typedPush_of_cost,
    isPPT_ideal_exec_pakeToApakeSim_dummy_typedPush_of_cost
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    Canetti2020, CanettiDPW2007, JareckiKrawczykXu2018 cited in the module as background only) \
    lifting local programmable-RO (fpakeBundle, froBits)-hybrid results for fixed two-party \
    (server 0, client 1), static-corruption (C : Finset (Fin 2)), multi-user/multi-session (within \
    one instance) salted-hash PAKE-to-aPAKE into ucTypedPushSystem. Wrapper-only scope: embedded \
    pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp) only, not native PushComponent or \
    EnvComponent participants; no ITM UC equivalence is claimed. Covers: (1) 3-call per-activation \
    sampling bound for the composed local protocol (down from 27), exact IsExtQueryBounded q <-> \
    3 <= q for pakeToApakeSim and pakeToApakeSimClean across all C (over all states, including \
    unreachable ones, as corruption flags live in PAKEtoAPAKESimState), 7-call total bound for \
    pakeToApakeSimClean, reachable-run sampling budgets, ideal zero-timeout completion, and exact \
    PMF (Option Bool) equality of composed pakeToApakeSimClean and pakeToApakeSim runs; \
    (2) concrete ucTypedPushGame Game.IndistinguishableWithin lifts with separate ucPullBridgeFuel \
    schedules (ideal fuel scaled by 3, not 7) for pakeToApakeStaticProtocol vs. \
    fapakeStaticUniform (dummy, external-query-only, and total-call), zero-error C = {0, 1} (both \
    modes), and pakeToApakeLocalProtocol vs. fapakeUniform on 0 in C and NoCompromiseLocalEnv, \
    plus 14-call pakeToApakeHonestCompleteEnv completion at C = empty for fuel >= 47 (tightening \
    57; fuel <= 46 timeout in uc-typedpush-pake-to-apake-separations); (3) asymptotic call-bounded \
    lift (budget pA * 8 + 7), Profile.execCut lifts via pakeToApakeSimClean (static all C; \
    corrupt-server 0 in C) keeping SteadyAdversaryAdmissible and HasPolyRequestCost (no \
    Computational.BoundedEmulation, no keyLen lower bound), and steadiness-free strict-PPT IsPPT \
    encBool output laws (no scheduler runtime certificate; query and fuel bounds are explicit \
    hypotheses). Excludes unmodified fapakeUniform for 0 not in C with compromiseFile enabled."

register_result "uc-typedpush-pake-to-apake-separations" where
  title := "Embedded UC.TypedPush pull-bridge stolen-verifier, offline-budget, and exact \
    fuel-timeout separations for two-party static-corruption salted-hash PAKE-to-aPAKE"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pakeToApakeLocal_typedPush_honest_complete_eq_none,
    stolenVerifierImpersonateEnv_isExtQueryBounded,
    eval_run_pakeToApake_typedPush_stolenVerifier,
    advantage_pakeToApakeLocal_typedPush_stolenVerifier_sim_eq_one,
    eval_exec_fapake_typedPush_stolenVerifier_le_of_isBounded,
    advantage_pakeToApakeLocal_typedPush_stolenVerifier_ge_of_isBounded,
    not_indistinguishableWithin_pakeToApakeLocal_fapake_typedPush,
    eval_exec_fapake_typedPush_stolenVerifierGuessSim,
    pakeToApake_typedPush_real_fuel_sharpness,
    pakeToApake_typedPush_ideal_oneQuery_fuel_sharpness,
    pakeToApakeSaltProbeEnv_isQueryBounded,
    pakeToApake_typedPush_saltProbe_fuel_sharpness,
    pakeToApakeSim_typedPush_activation_fuel_sharpness,
    not_pakeToApake_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    Canetti2020, JareckiKrawczykXu2018 cited in the module as background only) in the statistical, \
    unbounded-local-computation, fixed two-party, static-corruption pull-bridge embedding \
    ucTypedPushSystem (embedded wrappers ucProtoComp, ucAdvComp, ucEnvComp only, not native \
    PushComponent/EnvComponent; no ITM UC equivalence claimed). Since TypedPush.exec maps none to \
    false, stolen-verifier ideal upper bounds and advantage lower bounds hold for every fuel2, \
    with explicit zero-timeout clauses. Covers: (1) exact fuel <= 46 timeout for \
    pakeToApakeHonestCompleteEnv at C = empty; (2) stolen-verifier separation of \
    pakeToApakeLocalProtocol vs. fapakeUniform via 8-external-query (9-call) \
    stolenVerifierImpersonateEnv (exact real threshold 24 vs. 25 for allowEnvCompromise = true and \
    0 not in C, tightening 33), advantage 1 vs. pakeToApakeSim for 0 not in C (zero ideal timeout \
    at 41 <= fuel2), pointwise C = {1} ideal bound 4 * qS / 2 ^ kappa and advantage lower bound \
    (zero timeout at 8 * qS + 17 <= fuel2), generic-Within refutation, and exact sharpness \
    min qS (2 ^ kappa) / 2 ^ kappa via stolenVerifierGuessSim at 8 * max qS 1 + 17 <= fuel2; \
    (3) fuel-timeout sharpness: 1-query real (4 vs. 5, ideal at 3) and ideal (4 vs. 5) via \
    pushProbeEnv, 3-query from-idle pakeToApakeSaltProbeEnv (9 real vs. 11 ideal for 0 not in C), \
    single-activation runFrom sharpness of ucPullBridgeFuel 1 3 = 9 (8 vs. 9 on \
    deliverServerConfirm), and ucWithinCalls refutations. From idle selectFapake, 1 query triggers \
    at most 1 ideal query, so ucPullBridgeFuel bZ 3 is sufficient rather than tight at every bZ."

register_result "uc-typedpush-pake-to-apake-global-ro" where
  title := "Embedded UC.TypedPush global-setup pull-bridge impossibility and qS = 0 sharpness for \
    two-party static-corruption salted-hash PAKE-to-aPAKE under gRO and authenticated goroSetup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pakeToApakeGROProtocol_isExtQueryBounded_one,
    pakeToApakeGOROProtocol_isExtQueryBounded_one,
    globalOfflineCheckEnv_isExtQueryBounded,
    goroOfflineCheckEnv_isExtQueryBounded,
    eval_run_pakeToApakeGRO_typedPush_offlineCheck,
    advantage_pakeToApakeGRO_typedPush_offlineCheck_ge,
    not_negligible_pakeToApakeGRO_typedPush_offlineCheck,
    exists_sim_gro_typedPush_offlineCheck_zero_eval_eq,
    eval_run_pakeToApakeGORO_typedPush_offlineCheck,
    advantage_pakeToApakeGORO_typedPush_offlineCheck_ge,
    not_negligible_pakeToApakeGORO_typedPush_offlineCheck,
    exists_scopedSim_goro_typedPush_offlineCheck_zero_eval_eq
  ]
  review := .recorded
  scope := "Original library result (no external theorem claimed; no hardness assumption; \
    Canetti2020, CanettiDPW2007, JareckiKrawczykXu2018 cited in the module as background only) in \
    the statistical, unbounded-local-computation, fixed two-party, static-corruption (C = {0}) \
    four-role pull-bridge embedding ucGTypedPushSystem (embedded wrappers ucGSetupComp, \
    ucGProtoComp, ucGAdvComp, ucGEnvComp only, not native PushComponent/EnvComponent; no ITM UC \
    or GUC equivalence claimed). Covers: (1) 1-external-query global-RO bounds for \
    pakeToApakeGROProtocol and pakeToApakeGOROProtocol (down from 19 total calls), and \
    4-external-query bounds for globalOfflineCheckEnv and .environment-stamped goroOfflineCheckEnv \
    (5 total calls including the password sample); (2) C = {0} offline-check separations vs. \
    fapakeUniform at real fuel ucGPullBridgeFuel 4 1 1 = 25 (down from 211), ideal bound \
    2 * qS / 2 ^ kappa + 1 / 2 ^ bits and advantage lower bound for every fuel2 (exec maps none to \
    false), zero ideal timeout at ucPullBridgeFuel 4 qS <= fuel2 (goroSetup covers both compromise \
    modes and raw unstamped simulators on GOROSpec outBits); (3) asymptotic non-negligibility vs. \
    every PolyBounded embedded simulator (eventually 1 <= outLen kappa for gRO; 1 <= outBits for \
    goroSetup); (4) exact qS = 0 digest-width sharpness (including ScopedAdv for goroSetup) at \
    ucPullBridgeFuel 4 0 = 9 with zero timeout. No qS >= 1 dictionary-scan witness is given."

end
