/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ConcreteTypedPush

/-!
# Collected results: embedded `UC.TypedPush` concrete security for `fAuthGMW`-hybrid malicious GMW
-/

section
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-otc-concrete" where
  title := "Embedded UC.TypedPush pull-bridge lift of fAuthGMW-hybrid malicious GMW concrete \
    security, modular composition, honest completion, and sharp fuel/abort separations \
    (static corruption, unbounded local computation)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    maliciousGMWAuthProtocol_isBounded_zero,
    maliciousGMWAuthSim_isBounded,
    isQueryBounded_run_maliciousGMWAuth_typedPush,
    isQueryBounded_run_fsfe_maliciousGMWAuth_typedPush,
    eval_run_maliciousGMWAuth_typedPush_none_eq_zero,
    eval_run_maliciousGMWAuth_dummy_typedPush_eq,
    eval_run_maliciousGMWAuth_compSim_typedPush_eq,
    maliciousGMWAuth_dummy_typedPush_indistinguishableWithin,
    maliciousGMWAuth_typedPush_indistinguishableWithin,
    maliciousGMWAuth_typedPush_of_polyBounded,
    maliciousGMWAuth_compose_auth_dummy_typedPush_indistinguishableWithin,
    maliciousGMWAuth_compose_auth_typedPush_indistinguishableWithin,
    maliciousGMWAuth_compose_typedPush_indistinguishableWithin,
    maliciousGMWAuth_composeDyn_dummy_typedPush_indistinguishableWithin,
    maliciousGMWAuth_composeDyn_typedPush_indistinguishableWithin,
    eval_run_maliciousGMWAuthHonestEnv_typedPush,
    advantage_maliciousGMWAuth_wrongSFE_typedPush_eq_one,
    not_indistinguishableWithin_maliciousGMWAuth_wrongSFE_typedPush,
    eval_run_gmwAbortEnv_real_typedPush_sharp,
    advantage_gmwAbortEnv_zeroCall_typedPush_eq_one,
    not_indistinguishableWithin_maliciousGMWAuth_zeroCall_typedPush,
    maliciousGMWAuth_typedPush_fuel_sharpness
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := []; no external source \
    theorem claimed; Canetti2020, BonehShoup2023, and Goldreich2004 are cited in the defining \
    module as background context only). Lifts the concrete UC security bounds, modular \
    inner/outer single-session and dynamic multi-session composition transfers, honest-execution \
    completeness, and concrete separations of OTCompleteness/Concrete.lean for the fAuthGMW-hybrid \
    malicious n-party Boolean-circuit GMW protocol maliciousGMWAuthProtocol into the statically \
    typed three-role single-token push runtime UC.TypedPush via the pull-bridge embedding \
    ucTypedPushSystem (ucProtoComp, ucAdvComp, ucEnvComp). Establishes: (1) tightened \
    deterministic zero-sampling protocol bound maliciousGMWAuthProtocol_isBounded_zero (yielding \
    circuit-size-independent reachable-run sampling budget tA + fuel * max tZ tA), \
    coalition-indexed simulator bound gmwAuthSimExtBound Cset (0 for Finset.univ, Cset.card + 2 \
    otherwise; 2 on honest Cset = ∅, independent of n, and ≤ n + 2 overall), ideal reachable-run \
    sampling budgets, and zero-timeout completion at ucPullBridgeFuel; (2) exact PMF (Option Bool) \
    equality, zero-error Game.IndistinguishableWithin on ucTypedPushGame against both \
    dummyAdversary and arbitrary external-query-bounded adversaries A via compSim, and \
    polynomial-call-bounded typed-push realization with simulator overhead \
    Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2); (3) concrete inner fAuthGMW \
    subroutine substitution (against dummyAdversary and general qA-bounded A with absorbed \
    hybrid budget gmwHybridBudget and tightened external-query simulator fuel), unconditional \
    0-error outer single-session UC.compose transfer (no call budget on ρ), and dynamic \
    multi-session composeDyn transfers over [DecidableEq SID] (dummy under StaticDynRouterWithin \
    without a call budget on ρ, and general A under ucWithinCalls with tightened external-query \
    budget qA κ * max 1 (gmwAuthSimExtBound Cset) for dynHybridSim); (4) honest-run completion \
    of maliciousGMWAuthHonestEnv to PMF.pure (some true) on both real (ucPullBridgeFuel _ 1) and \
    ideal (ucPullBridgeFuel _ 2, independent of n) runs, plus exact advantage = 1 wrong-circuit \
    separation against every simulator (with no query-bound assumption) and arbitrary ideal fuel \
    schedule fuel₂; and (5) exact single-step fuel sharpness of gmwAbortEnv (timeout for fuel ≤ 6, \
    completion to PMF.pure (some true) for fuel ≥ 7), advantage = 1 separation against every \
    0-external-query simulator at fuel₁ ≥ 7 and arbitrary ideal fuel₂, and exact all-bZ real-side \
    sharpness of ucPullBridgeFuel bZ 1 = 4 * bZ + 1 via repeatPushProbeEnv. Model boundary and \
    limitations: quantifies strictly over embedded pull-model wrappers in ucTypedPushSystem, not \
    arbitrary native PushComponent adversaries or EnvComponent environments, and claims no \
    equivalence with polynomial-time interactive Turing machine UC; fixed n-party, static \
    corruption (relying on runtime i ∈ Cset checks in corruptRouter), unbounded local computation \
    and message lengths, explicit external-query and scheduler fuel budgets, and ideal fAuthGMW \
    hybrid (realizing fAuthGMW from OT is outside this module)."

end
