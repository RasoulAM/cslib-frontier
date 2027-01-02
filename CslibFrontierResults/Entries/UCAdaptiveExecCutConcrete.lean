/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete.Core
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCutConcrete.Separations

/-!
# Collected results: concrete runtime-budget execution-capped adaptive UC
-/

open Cslib.Crypto.Protocols.UC.Computational in
register_result "uc-adaptive-execcut-concrete-core" where
  title := "Runtime-budget reflexivity, transitivity, and asymptotic recovery for \
    execution-capped adaptive UC in the pull-only snapshot word model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    AdaptiveBoundedEmulation.refl,
    AdaptiveBoundedEmulation.trans,
    AdaptiveBoundedEmulation.of_runtime,
    AdaptiveConcreteWitness.toAdaptiveWitness_runtime
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []) in this library's \
    fixed-n, single-session, pull-only, word-port snapshot adaptive-corruption UC model (not \
    Canetti's ITM UC model and not Section 7.1.1 write-once non-erasing storage, coin exposure, \
    or per-party activation granularity; all auxiliary-input samplers are uniform strict PPT, not \
    non-uniform advice). Covers reflexivity and transitivity of AdaptiveBoundedEmulation plus \
    asymptotic recovery from RuntimeBudget-indexed AdaptiveConcreteWitness and \
    AdaptiveConcreteEmulates at matched AdaptiveProfile.execCut profiles (where \
    AdaptiveConcreteProfile.ofRuntime bounds (Z, draw) via finite-control WithinAdaptiveRuntime, \
    leaving adversary concrete bounds explicit)."

open Cslib.Crypto.Protocols.UC.Computational in
register_result "uc-adaptive-execcut-concrete" where
  title := "Concrete runtime-budget execution-capped dummy-adversary and single-session \
    composition theorems in the pull-only snapshot adaptive UC word model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveConcreteWitness_of_dummy_execCut_runtime_of_erasing,
    adaptiveConcreteEmulates_steadyExecCut_runtime_of_dummy,
    adaptiveConcreteEmulates_execCut_runtime_of_dummy_boundedState,
    adaptiveConcreteWitness_dummy_of_steadyExecCut_runtime,
    adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_boundedState,
    adaptiveBoundedEmulation_of_dummy_adaptiveEnvWithin_subsingleton,
    composeAdaptive_execCut_runtime_of_erasing,
    composeAdaptive_execCut_runtime_of_corruptSync,
    composeAdaptive_universal_execCut_runtime,
    composeAdaptive_trans_execCut_runtime,
    composeAdaptive_steadyExecCut_of_adaptiveEnvWithin,
    composeAdaptive_execCut_of_adaptiveEnvWithin_boundedState
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []) in this library's \
    fixed-n, single-session, pull-only, word-port snapshot adaptive-corruption UC model (not \
    Canetti's ITM UC model and not Section 7.1.1 write-once non-erasing storage, coin exposure, \
    or per-party activation granularity; uniform strict-PPT samplers only). Covers concrete \
    RuntimeBudget dummy-adversary lifts (per-adversary and uniform over IsSteady or \
    HasBoundedStatePPT reply-bounded simulators, plus converse dummy projection), call-bound-free \
    AdaptiveEnvWithin-to-AdaptiveBoundedEmulation lifts, concrete RuntimeBudget single-session \
    composeAdaptive composition for .erasing reachably reply-bounded components (with and without \
    CorruptSync), universal composition against an outer AdaptiveConcreteEmulates premise with \
    explicit epsilon_1 + epsilon_2 error sum, two-step sequential composition with nested \
    adaptiveCompSimBound overhead, and asymptotic execCut lifts paired with closed untruncated \
    IsPPT encBool execution laws (generic (composeAdaptive rho sigma).IsPPT is neither assumed \
    nor proved). AdaptiveConcreteProfile.ofRuntime bounds (Z, draw) only; adversary call/reply \
    bounds stay explicit on the profile."

open Cslib.Crypto.Protocols.UC.Computational in
register_result "uc-adaptive-execcut-concrete-separations" where
  title := "Runtime-budget echo-doubling, non-erasing trace-doubling, zero-call, and composition \
    sharpness separations in the pull-only snapshot adaptive UC word model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_adaptive_dummy_echoDouble_runtime_separation,
    exists_adaptive_control_echoDouble_runtime_separation,
    exists_adaptive_nonErasing_traceDouble_runtime_separation,
    exists_adaptive_runtime_dummy_zeroCall_separation,
    exists_adaptive_runtime_compose_factor_sharpness,
    exists_adaptive_runtime_compose_threshold_sharpness
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := []) in this library's \
    fixed-n, single-session, pull-only, word-port snapshot adaptive-corruption UC model (not \
    Canetti's ITM UC model). Lifts into AdaptiveConcreteProfile.execCutRuntime the dummy and \
    control-port echo-doubling separations (2^(kappa+1)+2 and 2^(kappa+1)), the .nonErasing \
    trace-doubling separation (.adaptive rejected vs .static and .erasing accepted), the \
    corruptProbeEnv zero-call simulator separation (advantage 1 in .adaptive when i not in C_0 \
    kappa vs 0 in .static), the joint concrete upper bound and exact 1 - (1 - 1 / 2^L)^k \
    k-factor sharpness (refuting c < k), and the linear >= k absorbed-budget threshold sharpness \
    over askOnceEnv.toAdaptive (for 1 <= k, zero subroutine error below k calls, refuting any \
    witness charging if qSub kappa b < k then 0 else 1 whenever qSub 0 (budget 0) < k)."
