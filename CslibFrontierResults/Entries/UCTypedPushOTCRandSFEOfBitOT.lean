/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBitOT

/-!
# Collected results: `UC.TypedPush` randomized circuit-family SFE over local ideal bit OT
-/

register_result "uc-typedpush-otc-randsfe-of-bitot-budgets" where
  title := "Exact per-activation external-query budgets, subroutine-query collapse, and \
    pre-state sharpness for the randomized circuit-family SFE simulator over local ideal bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEOfBitOT_midSim,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFESimOfBitOT_sub_zero,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBitOT,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_empty_one,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_pred
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []) supporting #1212 and #5285, \
    with no computational hardness assumptions, for the pull-based static-corruption simulator \
    randSFESimOfBitOT (all n including 0, arbitrary widths and circuit families). Proves zero \
    external queries on every nested commitment, multiplication, or bit-OT subroutine activation \
    (without unfolding multiHComSimWord or lower subroutine simulators), per-activation \
    external-query budget randSFESimOfBitOTExtBound Cset (0 when Cset = univ, 2 when Cset = empty \
    and n >= 1, 2 * |Cset| + 4 under partial corruption, independent of kappa, widths, and the \
    circuit) for randSFESimOfBitOT and (when Cset != univ) its intermediate hybridSim, and \
    sharpness over arbitrary simulator pre-states at n = 1, Cset = empty (refuting 1) and at \
    every nonempty proper Cset when 0 < wOut kappa (refuting 2 * |Cset| + 3; pre-state \
    reachability from init is not claimed, and when wOut kappa = 0 the final queryOpen poll is \
    absent). Total sampling-call Machine.IsBounded bounds are omitted because multiHComSimWord is \
    not exposed and exports no public IsBounded lemma. (The forwarding and one-backdoor-query \
    reductions randSFEOfBitOT_honest_handle_outer and randSFEOfBitOT_honest_handle_back are \
    interface lemmas consumed by TypedPushOfBitOT.)"

register_result "uc-typedpush-otc-randsfe-of-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional realization of fixed-party single-session randomized \
    Boolean circuit-family SFE with abort over local ideal bit OT, with fuel thresholds and a \
    single-party honest run"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_concrete_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_indistinguishableWithin_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_indist_of_exact_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_hybrid_hop_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_callSource_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_source_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_randSFEOfBitOT_execCut_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPushSystem_randSFEOfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_univ_probe_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_abort_threshold,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFEOfBitOTHonestEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_randSFEOfBitOT_honest,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFEOfBitOT_honest_threshold
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212, #5285, and #5293 (original := true, \
    sources := []), with no computational hardness assumptions, in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, and not Canetti's ITM UC model). \
    Fixed constant party count n, single session, static corruption Cset, local (non-global) ideal \
    bit OT fot Bool in nested dynamic sessions in both directions per unordered pair (no OT \
    reversal), inheriting the monolithic synchronous barriers and abort activations, implicit \
    non-equivocating authenticated broadcast, and inline authenticated point-to-point channels of \
    maliciousGMWCircuitFamilyProtocolOfBitOT. Uses the simulator external-query budgets from \
    uc-typedpush-otc-randsfe-of-bitot-budgets (separate real and ideal fuels \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * randSFESimOfBitOTExtBound Cset); total \
    sampling-call Machine.IsBounded bounds are omitted). Covers: (1) pointwise zero-timeout, \
    coin-free external-query advantage bound randSFEOfBitOTErr, call-independent \
    authGMWOfBitOTBaseErr for downward-closed Cset, exact equality for Cset = univ or n <= 1, \
    Game.IndistinguishableWithin transfers, and the modular coin-sharing hybrid hop through \
    randSFEProtocol (all n, including 0); (2) for n >= 1 and uniform wIn, wRand, and circuit \
    code, call-indexed (randSFEOfBitOTCallSource, bounds only on sampler support), uncapped \
    (randSFEOfBitOTSource), and Profile.execCut (randSFEOfBitOTExecCutSource to \
    randSFEExecCutTarget, with SteadyAdversaryAdmissible adversaries, HasPolyRequestCost \
    environments over all reply sequences, uniform strict-PPT samplers, and pull-model ExecCap) \
    transfers, plus steadiness-free IsPPT encBool output laws transferred by equality of output \
    distributions rather than a Turing machine running the push scheduler; (3) asymmetric \
    initial-state fuel-timeout separations reusing TypedPush.pushProbeEnv (complementing the \
    generic 4-vs-5 real-side threshold registered as uc-typedpush-pullbridge-fuel-sharpness): \
    ideal 2 vs. 3 against real 4 vs. 5 at Cset = univ, and ideal 6 vs. 7 against real 5 on .abort \
    for every nonempty proper Cset; and (4) an 18-query single-party honest completion witness \
    (n = 1, wIn = 1, wRand = 0, wOut = 1, Cset = empty, 1-bit identity circuit) with exact real \
    threshold 68 vs. 69 and ideal completion from 101 on (pairCount 1 = 0 and wRand = 0, so \
    pairwise bit-OT traffic, random-tape XORing, and AND-gate sacrifice are not exercised)."
