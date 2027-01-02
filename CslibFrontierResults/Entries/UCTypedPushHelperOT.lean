/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) lift for three-party helper-assisted OT
-/

register_result "uc-typedpush-helper-ot" where
  title := "Typed-push (UC.TypedPush pull-bridge) honest-helper realization of three-party \
    helper-assisted 1-out-of-2 OT with tight fuel/query budgets, corrupted-helper separation, \
    honest-run completion, and sharp fuel lower bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.HelperOT.isExtQueryBounded_compSim_helperOTSim,
    Cslib.Crypto.Protocols.UC.HelperOT.isExtQueryBounded_hybridSim_helperOTSim,
    Cslib.Crypto.Protocols.UC.HelperOT.eval_exec_helperOT_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.HelperOT.eval_exec_helperOT_compSim_typedPush_eq,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_dummy_typedPush_indistinguishableWithin_of_honest,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_compSim_typedPush_indistinguishableWithin_of_honest,
    Cslib.Crypto.Protocols.UC.HelperOT.compose_dummy_typedPush_indistinguishableWithin_of_honest,
    Cslib.Crypto.Protocols.UC.HelperOT.compose_typedPush_indistinguishableWithin_of_honest,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_typedPush_callBounded_of_helperHonest,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_execCut_typedPush_of_helperHonest,
    Cslib.Crypto.Protocols.UC.HelperOT.isPPT_real_exec_helperOT_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.HelperOT.isPPT_ideal_exec_helperOT_typedPush_execCut,
    Cslib.Crypto.Protocols.UC.HelperOT.isPPT_ideal_exec_helperOTSim_typedPush,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_typedPush_corruptHelper_advantage_sum,
    Cslib.Crypto.Protocols.UC.HelperOT.not_helperOT_typedPush_indistinguishableWithin_corruptHelper,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOTHonestEnv_isQueryBounded,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_typedPush_honest_run_complete,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_typedPush_real_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.HelperOT.helperOT_typedPush_ideal_abort_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.HelperOT.not_helperOT_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) lifting three-party \
    helper-assisted 1-out-of-2 oblivious transfer (helperOTProtocol M realizing HelperOT.fot M \
    via helperOTSim M and compSim (helperOTSim M) A, over a finite additive commutative group M) \
    into this library's statically typed three-role pull-to-push bridge ucTypedPushSystem \
    (TypedPush/PullBridge.lean, PullBridgeConcrete.lean, Concrete.lean), with zero computational \
    hardness assumptions. Covers: (1) using the exact per-activation external-query budget \
    helperOTSimExtQueries C (1 when 0 and 1 are in C, 3 when only 1 of {0, 1} is in C, and 2 \
    otherwise, strictly below the total-call bound 4; proved tight via the interface lemma \
    helperOTSim_handle_extCostBounded_iff in HelperOT.lean), compSim (tA * helperOTSimExtQueries \
    C) and hybridSim (helperOTSim M, reusing UC.hybridSim_isExtQueryBounded with budget \
    helperOTSimExtQueries C and zero + 1 overhead) external-query bounds (reachable-run sampling \
    budgets and zero-timeout completion reuse TypedPush.isQueryBounded_run_ucTypedPushSystem and \
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero directly without wrapper aliases); \
    (2) dyadic-free honest-helper (2 not in C) exact zero-error PMF Bool equality, concrete \
    Game.IndistinguishableWithin lifts (per-test external-query bounds, separate real/ideal fuel \
    schedules), single-session UC.compose transfers (no call bound on the outer hybrid), and a \
    polynomial-call-bounded lift with simulator budget pA * 5 + 4; (3) fixed-dyadic (card M = 2^k, \
    not uniform in card M, #5285) Profile.execCut transfer and all-corruption (including 2 in C) \
    closed uniform strict-PPT IsPPT encBool output laws (transferred via \
    eval_exec_ucTypedPushSystem, not a Turing machine executing the push scheduler directly, and \
    taking explicit external-query and fuel schedules since strict-PPT eligibility supplies none); \
    (4) dyadic-free corrupted-helper (C = {2}) 5-call separation (2 party, 3 network) giving \
    advantage sum at least 1 and refuting error < 1 / 2 for every simulator S (no query bound on \
    S) and every ideal fuel fuelI once 17 <= fuelR (below ucPullBridgeFuel 5 1 = 21); (5) \
    honest-run \
    completion and correctness (C = empty) on the 7-query helperOTHonestEnv (3 party, 4 network), \
    timing out below 23 and outputting some true (delivering msgs.select b) for all real fuel >= \
    23 (below ucPullBridgeFuel 7 1 = 29 since party queries bypass the adversary) and all ideal \
    fuel >= 31 (weighted step cost 3 * 2 + 4 * 6 + 1, below ucPullBridgeFuel 7 2 = 43); and (6) \
    exact all-bZ fuel-timeout sharpness via TypedPush.repeatPushProbeEnv (complementing the \
    generic single-query bZ = 1 real-side 4-vs-5 timeout against pull-model ucGame in \
    uc-typedpush-pullbridge-fuel-sharpness / pushProbeEnv by covering all bZ and both fueled \
    ucTypedPushSystem runs): for deliverH2S, real threshold is ucPullBridgeFuel bZ 1 = 4 * bZ + 1 \
    and ideal threshold is ucPullBridgeFuel bZ 0 = 2 * bZ + 1 (advantage 1 at every equal fuel \
    2 * bZ + 1 <= fuel <= 4 * bZ); for abort, ideal threshold is 4 * bZ + 1, matching \
    ucPullBridgeFuel bZ (helperOTSimExtQueries C) whenever 0 and 1 are both in C (for other C, \
    helperOTSimExtQueries C is tight per activation while multi-query ucPullBridgeFuel is \
    sufficient rather than claimed exact from initialization); plus under-fueled refutations of \
    error < 1. \
    Model boundaries: applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, \
    ucEnvComp) in ucTypedPushSystem, not arbitrary native PushComponent adversaries or \
    EnvComponent environments; fixed three-party (Fin 3), single-session, static corruption, \
    private authenticated helper channels, public authenticated sender/receiver channels, \
    adversary-scheduled delivery, and explicit abort; no equivalence with polynomial-time ITM UC \
    (Canetti2020) is claimed."
