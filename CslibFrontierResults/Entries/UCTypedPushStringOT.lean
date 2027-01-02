/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.TypedPush.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.TypedPush.Sharpness

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of UC fixed-length string OT
-/

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-string-ot-budgets" where
  title := "Tightened sampling budgets, exact simulator external-query counts, and run \
    equivalences for fixed-party static-corruption string OT in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    stringOTProtocol_isBounded,
    stringOTWordProtocol_isBounded,
    dynStringOTWordProtocol_isBounded,
    stringOTSim_isExtQueryBounded_iff,
    stringOTSimWord_isExtQueryBounded_iff,
    eval_run_stringOTWord_typedPush_eq,
    eval_run_stringOTSimWord_typedPush_eq,
    eval_run_compSim_stringOTSimWord_typedPush_eq
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: BrassardCrepeauRobert1987, Crepeau1988, Canetti2020) for \
    the fixed-party (Fin 2), static-corruption bit-OT-to-string-OT constructions in the embedded \
    pull-to-push bridge ucTypedPushSystem. Covers constant 2-call per-activation sampling budgets \
    for stringOTProtocol, stringOTWordProtocol, and dynStringOTWordProtocol (down from \
    8 * len k + 3 * k + 6 and 48 * len k + 18 * k + 38), exact per-activation external-query \
    counts stringOTSimExtQueries (0 for {0, 1}, 2 for empty, 3 for {0}, 1 for {1} at length 0, \
    4 for {1} at positive length, all below total-call bound 8) over all simulator states for \
    both noncomputable stringOTSim and computable stringOTSimWord, every-fuel run equality \
    between stringOTWordProtocol and stringOTProtocol, and sufficient-fuel run equality between \
    stringOTSimWord and stringOTSim (and compSim). \
    Applies strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not \
    arbitrary native PushComponent or EnvComponent participants or ITM UC (Canetti2020)."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-string-ot" where
  title := "Statically typed pull-bridge push-semantics (UC.TypedPush) realization, composition, \
    execution-capped PPT lifts, honest completion, and impossibility for UC string OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_stringOT_dummy_typedPush_eq_of_not_corruptReceiver,
    eval_exec_stringOT_typedPush_eq_of_not_corruptReceiver,
    stringOT_exact_dummy_typedPush_indistinguishableWithin,
    stringOT_exact_typedPush_indistinguishableWithin,
    stringOT_dummy_typedPush_indistinguishableWithin,
    stringOT_typedPush_indistinguishableWithin,
    stringOT_exact_compose_typedPush_indistinguishableWithin,
    stringOT_compose_typedPush_indistinguishableWithin,
    stringOT_exact_composeDyn_dummy_typedPush_indistinguishableWithin,
    stringOT_composeDyn_dummy_typedPush_indistinguishableWithin,
    stringOT_composeDyn_typedPush_indistinguishableWithin,
    eval_exec_dynStringOTWord_multiSession_dummy_typedPush_eq_of_not_corruptReceiver,
    dynStringOTWord_multiSession_dummy_typedPush_indistinguishableWithin,
    stringOT_typedPush_callBounded,
    stringOTWord_typedPush_dummy_execCut,
    stringOTWord_typedPush_admissible_execCut,
    isPPT_real_exec_stringOTWord_typedPush_execCut,
    isPPT_ideal_exec_stringOTSimWord_typedPush_execCut,
    isPPT_ideal_exec_stringOTWord_typedPush_execCut,
    dynStringOTWord_typedPush_admissible_execCut,
    dynStringOTWord_multiSession_typedPush_admissible_execCut,
    eval_run_stringOTHonestEnv_typedPush,
    not_stringOT_corruptReceiver_typedPush_indistinguishableWithin_of_lt,
    not_stringOT_typedPush_indistinguishableWithin_of_fuel_lt
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: BrassardCrepeauRobert1987, Crepeau1988, Canetti2020, \
    CanettiRabin2003) lifting the unconditional two-party static-corruption bit-OT-to-string-OT \
    constructions (stringOTProtocol, stringOTWordProtocol, and dynStringOTWordProtocol, with \
    simulators stringOTSim, stringOTSimWord, dynHybridSimWord, and dynStringOTWordSim) into \
    ucTypedPushSystem and ucTypedPushGame. Covers exact zero-error (0 in C or 1 not in C) and \
    concrete statistical (2^(-(k + 1))) single-session, UC.compose, composeDyn, and \
    dynStringOTWordProtocol lifts with separate real and ideal ucPullBridgeFuel schedules \
    (external-query bounds only for single-session and UC.compose; ucWithinCalls and \
    Machine.IsBounded inherited for ucAbsorbBound in composeDyn and dynStringOTWord statistical \
    lifts; published 35-call bound used for non-exposed dynStringOTWordSim), asymptotic \
    call-bounded lift (compSim budget pA * 9 + 8), single-session and dynamic multi-session \
    Profile.execCut lifts, closed uniform strict-PPT IsPPT output-law transfers (via \
    eval_exec_ucTypedPushSystem, not a Turing machine executing the push scheduler directly), \
    honest-run completion on stringOTHonestEnv at sufficient (not minimal) fuels \
    ucPullBridgeFuel (N + 5) 1 and ucPullBridgeFuel (N + 5) 2, universal corrupted-receiver \
    (1 / 3) * (3 / 4) ^ (3 * k + 9) lower bound at C = {1} for constant length 1, on any test \
    class containing two explicit tests of at most 9 * k + 37 calls at one auxiliary input, and \
    fuel-deficit refutation of non-trivial ucTypedPushGame bounds. Model boundaries: \
    strictly embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary \
    native PushComponent or EnvComponent participants; fixed \
    Fin 2, static corruption C : Finset (Fin 2), dynamic-SID ideal fot Bool hybrid with inline \
    authenticated 0 -> 1 ciphertext channel (not factored over fauth) and Unit outer network port \
    on dynStringOTForward; stringOTSim is noncomputable while stringOTSimWord is computable and \
    strict PPT for unary polytime len; general-adversary Profile.execCut lifts retain \
    AdversaryRequestCostBounded and HasPolyRequestCost (the single-session dummy lift admits \
    every strict-PPT environment) and Computational.Close quantifies over uniform strict-PPT \
    auxiliary-input samplers; no equivalence with polynomial-time ITM UC (Canetti2020) is claimed."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-string-ot-sharpness" where
  title := "Exact arbitrary-query scheduler-fuel timeout sharpness for embedded UC.TypedPush \
    fixed-length string OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    stringOT_typedPush_real_fuel_sharpness,
    stringOT_typedPush_ideal_fuel_sharpness
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := [], zero computational hardness \
    assumptions; background literature: Canetti2020) proving exact bZ-query scheduler-fuel timeout \
    thresholds and maximal advantage-1 truncation separations for stringOTProtocol against \
    fotFixedLen (with both stringOTSim and stringOTSimWord) in ucTypedPushSystem for every bZ via \
    the protocol-independent repeatPushProbeEnv. On a probe repeating one routed party query, the \
    ideal threshold is ucPullBridgeFuel bZ 0 while the real run needs ucPullBridgeFuel bZ 1 steps, \
    for all C, giving advantage 1 whenever fuelR < ucPullBridgeFuel bZ 1 and \
    fuelI >= ucPullBridgeFuel bZ 0 (including equal fuel 4 * bZ for bZ >= 1). On the sub 0 query \
    probe, whenever 0 not in C or 1 not in C, the ideal threshold is ucPullBridgeFuel bZ 1 \
    (matching stringOTSimExtQueries at C = {1} and length 0), \
    giving advantage 1 against any real run with fuelR >= ucPullBridgeFuel bZ 1 whenever \
    fuelI < ucPullBridgeFuel bZ 1. For C in {empty, {0}} and (C = {1}, length > 0), higher \
    stringOTSimExtQueries thresholds remain sufficient rather than tight from the initial state. \
    Applies strictly to embedded pull-model wrappers in ucTypedPushSystem, not native push \
    components or ITM UC (Canetti2020)."
