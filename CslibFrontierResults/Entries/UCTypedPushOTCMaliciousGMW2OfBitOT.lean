/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2TypedPushOfBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2TypedPushOfBitOT.Sharpness

/-!
# Collected results: `UC.TypedPush` two-party malicious GMW over bit OT
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-typedpush-otc-maliciousgmw2-bitot-budgets" where
  title := "Per-activation external-query budgets and subroutine-query collapse for the \
    two-party malicious GMW simulator over local ideal bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isQueryBounded_maliciousGMW2WordDummySimOfBitOT_sub_zero,
    isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT,
    maliciousGMW2OfBitOT_handle_outer
  ]
  review := .recorded
  scope := "Original library result, with no computational hardness assumptions, for the \
    pull-based static-corruption two-party simulator maliciousGMW2WordDummySimOfBitOT \
    (arbitrary wIn, wOut, C, kappa, and Cset). Reuses isCostBounded_comp_run and \
    isCostBounded_liftSubNet_of_cost from UC.ComposeStepConcrete. Proves zero external queries \
    on every nested commitment, committed-AND, committed-multiplication, string-OT, or bit-OT \
    subroutine activation (without unfolding hComMulSimWord or lower subroutine simulators), \
    per-activation external-query budget maliciousGMW2SimOfBitOTExtBound wOut Cset (0 at \
    Cset = univ, 2 at Cset = empty, 5 at singleton Cset with wOut = 0, and 6 at singleton Cset \
    with 0 < wOut; independent of wIn, C, and kappa), and the outer scheduling reduction \
    maliciousGMW2OfBitOT_handle_outer. Total sampling-call Machine.IsBounded bounds are omitted \
    because hComMulSimWord and lower subroutine simulators are not bounded here."

register_result "uc-typedpush-otc-maliciousgmw2-bitot-sharpness" where
  title := "Pre-state sharpness of the external-query budget for the two-party malicious GMW \
    simulator over local ideal bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff
  ]
  review := .recorded
  scope := "Original library result, with no computational hardness assumptions, proving sharp \
    lower bounds over arbitrary simulator pre-states for maliciousGMW2WordDummySimOfBitOT at \
    every non-full static corruption set Cset (refuting 1 at empty via finalizeOpen, 4 at \
    singleton with wOut = 0 via sendOpen on gmwZeroBarrier, and 5 at singleton with 0 < wOut \
    via sendOpen on gmwOutWire), yielding the exact characterization \
    isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff. Pre-state reachability from init is \
    not claimed."

register_result "uc-typedpush-otc-maliciousgmw2-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional realization of fixed-circuit two-party malicious Boolean \
    SFE with abort over local ideal bit OT, with advantage upper bounds and asymmetric fuel \
    thresholds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    ucTypedPush_maliciousGMW2WordOfBitOT_concrete_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_indistinguishableWithin_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_exact_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_indist_of_iff_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_callSource_bound_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_source_witness_of_syncBarrier,
    ucTypedPush_maliciousGMW2WordOfBitOT_execCut_witness_of_syncBarrier,
    isPPT_real_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut,
    isPPT_ideal_exec_ucTypedPushSystem_maliciousGMW2WordOfBitOT_execCut,
    eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_univ_probe_threshold,
    eval_run_ucTypedPushSystem_maliciousGMW2WordOfBitOT_abort_threshold
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, sources := []), with no computational \
    hardness assumptions, in this library's statically typed three-role pull-to-push embedding \
    ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, and not Canetti's ITM UC model). \
    Two parties, fixed circuit (wIn, wOut, C) (no runtime uniform in |C|), single session, \
    static corruption Cset : Finset (Fin 2), local (non-global) ideal 1-out-of-2 bit OT fot Bool \
    (including (fot Bool).embedPair 1 0 _; no OT reversal), inheriting authGMW2HybridWord's \
    monolithic AGMWNetQ.finalizeWire synchronous barrier, Cset.Nonempty-gated AGMWNetQ.abort, \
    and inline authenticated channels. Uses the simulator external-query budgets from \
    uc-typedpush-otc-maliciousgmw2-bitot-budgets (separate real and ideal fuels \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * maliciousGMW2SimOfBitOTExtBound wOut \
    Cset); total sampling-call Machine.IsBounded bounds are omitted). Covers: (1) pointwise \
    zero-timeout and coin-free external-query advantage upper bounds \
    maliciousGMW2WordOfBitOTErr (tightening to authGMW2OfBitOTErr for 0 in Cset or 1 notin Cset, \
    and mulExtCap (authGMW2MulCap (gmwCap 2 wIn wOut C)) kappa * 2^-kappa for 0 in Cset iff 1 in \
    Cset; all strictly positive, no exact zero-error claim) and Game.IndistinguishableWithin \
    transfers; (2) call-indexed (maliciousGMW2WordOfBitOTCallSource, bounds only on sampler \
    support), uncapped (maliciousGMW2WordOfBitOTSource), and Profile.execCut \
    (maliciousGMW2WordOfBitOTExecCutSource to maliciousGMWAuthExecCutTarget, with \
    SteadyAdversaryAdmissible adversaries, HasPolyRequestCost environments over all reply \
    sequences, uniform strict-PPT samplers, pull-model ExecCap, and adversary query/fuel bounds \
    kept strictly inside Computational.Close without gating Tests) transfers, plus steadiness-free \
    IsPPT encBool output laws transferred by equality of output distributions rather than a Turing \
    machine running the push scheduler; and (3) asymmetric initial-state fuel-timeout separations \
    reusing TypedPush.pushProbeEnv (ideal 2 vs. 3 against real 4 vs. 5 at Cset = univ, and ideal \
    6 vs. 7 against real 5 on .abort for every singleton Cset)."

end
