/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.DistributedWriteOnceExecCut.Separations

/-!
# Collected results: execution-capped computational adaptive UC for write-once distributed hybrids
-/

open Cslib.Crypto.Protocols.UC.Computational

register_result "uc-distributed-write-once-execcut" where
  title := "Execution-capped computational adaptive UC for fixed-n per-party write-once \
    distributed hybrid composition"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    adaptiveExecCap_compose_toWriteOnce_of_requestCost,
    distWriteOnceComposeDummy_execCut_of_cuts,
    distWriteOnceCompose_steady_execCut_of_erasing,
    distWriteOnceCompose_steady_execCut_of_requestCost,
    distWriteOnceComposeDummy_withinAuxLen_execCut_of_cuts,
    distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_erasing,
    distWriteOnceCompose_steady_execCut_indistinguishableWithin_of_requestCost
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's fixed-n \
    (n ≥ 1), single-session, pull-only, snapshot adaptive-corruption, uniform strict-PPT word-port \
    UC model (uniform strict-PPT aux samplers). Canetti2020 is background context only; no \
    equivalence is claimed to ITM UC (or Section 7.1.1 write-once worktapes), static Realizes / \
    BoundedEmulation, AdaptiveBoundedEmulation, AdaptiveProfile.all, or call-budget UC.Adaptive. \
    Targets AdaptiveProfile.execCut / steadyExecCut (and withRequestCost) for composeAdaptive \
    (ρ.toWriteOnceAdaptiveHybrid mem) in .erasing and .nonErasing modes: only outer initParty and \
    onInput ProbComp.unifFin draws are logged, shared NetState is unexposed and unisolated, and \
    router memory is .erasing (history = none, no ViewStableOnCorrupt on ρ). Uses coin-logged \
    IsWriteOncePPT (lifting to IsErasingRouterPPT, no state-independent view_le), S_D.CorruptSync, \
    and outer IsSteady (#5293) for steady theorems; cuts come from IsReachableReplyBounded \
    (.erasing) or request-cost bounds (both modes)."

register_result "uc-distributed-write-once-execcut-separations" where
  title := "Separations for execution-capped computational adaptive UC of fixed-n per-party \
    write-once distributed hybrids"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    not_isPPT_toWriteOnceAdaptiveHybrid_nonErasing,
    not_isPPT_toWriteOnceAdaptive_nonErasing,
    exists_distWriteOnce_outer_echoDouble_separation,
    exists_distWriteOnce_erasing_vs_nonErasing_execCut_separation
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in the same fixed-n (n ≥ 1), \
    single-session, pull-only, snapshot adaptive-corruption, uniform strict-PPT word-port UC model \
    (AdaptiveProfile.execCut / steadyExecCut / withRequestCost, not Realizes / BoundedEmulation / \
    AdaptiveBoundedEmulation / AdaptiveProfile.all; no ITM UC equivalence). Shows .nonErasing \
    unconditionally refutes IsPPT, outer-network echo-doubling has exact threshold \
    2 ^ (κ + 1) + 3 ≤ L (refuting AdaptiveParentCap, AdaptiveHasPolyRequestCost, \
    AdaptiveProtocolCap, and execCut.Tests), and two Subsingleton-PartyState hybrids emulate in \
    .erasing execCut yet separate at advantage ≥ 1 / 2 in .nonErasing .adaptive mode (refuting \
    WithinAuxLen < 1 / 2, steadyExecCut.withRequestCost → all, and execCut → execCut)."
