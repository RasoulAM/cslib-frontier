/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Sharpness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Thresholds

/-!
# Collected results: `UC.TypedPush` two-party randomized polynomial-time SFE
-/

register_result "uc-typedpush-otc-randsfe-polytime-twoparty-budgets" where
  title := "Exact per-activation external-query budgets and subroutine-query collapse for all \
    three two-party randomized SFE simulators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfBitOT_midSim,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHCom2_midSim,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHComAnd_midSim,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfBitOT_sub_zero,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHCom2_sub_zero,
    Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHComAnd_sub_zero,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfBitOT,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHCom2,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHComAnd
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions, for the three fixed-party (n = 2), \
    single-session, static-corruption, pull-based simulators randSFE2SimOfBitOT, \
    randSFE2SimOfHCom2, and randSFE2SimOfHComAnd (arbitrary widths and circuit families). Proves \
    zero external queries on every nested subroutine activation (without unfolding lower \
    subroutine simulators) and per-activation external-query budget randSFE2SimExtBound Cset (0 at \
    univ, 2 at empty, 6 at {0} and {1}, independent of kappa, widths, and the circuit) for each \
    simulator and (when Cset != univ) its intermediate hybridSim. Total sampling-call \
    Machine.IsBounded bounds are omitted because eval_exec_ucTypedPushSystem requires only \
    external-query bounds. (The outer-query reductions randSFE2Of*_exists_outer_handle and \
    two-query .abort reductions randSFE2Of*_honest_handle_abort are interface lemmas consumed by \
    TypedPushPolyTimeTwoParty.Sharpness and TypedPushPolyTimeTwoParty.Thresholds.)"

register_result "uc-typedpush-otc-randsfe-polytime-twoparty-sharpness" where
  title := "Pre-state external-query sharpness for all three two-party randomized SFE simulators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_empty_one,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_empty_one,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_empty_one,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_five,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_five,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_five
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions, matching the upper bounds in \
    uc-typedpush-otc-randsfe-polytime-twoparty-budgets over arbitrary simulator pre-states: \
    refutes bound 1 at Cset = empty via finalizeOpen on gmwZeroBarrier 2, and refutes bound 5 at \
    {0} and {1} whenever 0 < wOut kappa via sendOpen on the first masked output wire (pre-state \
    reachability from init is not claimed, and when wOut kappa = 0 the final queryOpen poll is \
    absent)."

register_result "uc-typedpush-otc-randsfe-polytime-twoparty-thresholds" where
  title := "Asymmetric initial-state fuel-timeout thresholds and shared-tape honest completion \
    witness for two-party randomized polynomial-time SFE in ucTypedPushSystem"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_univ_probe_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_univ_probe_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_univ_probe_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfBitOT_abort_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHCom2_abort_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_randSFE2OfHComAnd_abort_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_fsfeRandPolyTime_honest_threshold
  ]
  review := .recorded
  scope := "Original library result (original := true, sources := []), \
    with no computational hardness assumptions, inside ucTypedPushSystem for n = 2 and static \
    corruption Cset (timeout separations reflect fuel exhaustion, not cryptographic attacks): \
    (1) asymmetric fuel-timeout separations reusing TypedPush.repeatPushProbeEnv (ideal 2*bZ+1 \
    vs. real 4*bZ+1 at univ for all bZ) and TypedPush.pushProbeEnv (ideal 6 vs. 7 against real \
    4 vs. 5 on .abort under partial corruption); and (2) a 6-query two-party shared-tape honest \
    completion witness on fsfeRandPolyTime (wIn = wRand = wOut = 1, Cset = empty, exact threshold \
    16 vs. 17; end-to-end two-party honest runs through hComMulSimWord and dynStringOTWordSim \
    are outside this module)."

register_result "uc-typedpush-otc-randsfe-polytime-twoparty" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional lift of two-party randomized polynomial-time SFE \
    (fsfeRandPolyTime) over bit OT, (fHCom2Word, fMulOTWord), and (fHComAndWord, fMulOTWord)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfBitOT_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfHCom2_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.exists_ucTypedPush_randSFE2OfHComAnd_fsfeRandPolyTime_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.eval_exec_ucTypedPushSystem_fsfeRandPolyTime_eq_fsfePolyTime
  ]
  review := .recorded
  scope := "Original intermediate UC.TypedPush pull-bridge step (original := true, \
    sources := []), with no computational hardness assumptions, in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, not \
    Computational.Realizes or Computational.BoundedEmulation, and not Canetti's ITM UC model). \
    Fixed party count n = 2, single session, static corruption Cset, uniform-tape one-shot \
    polynomial-time functions fsfeRandPolyTime 2 wIn wRand wOut F, inheriting the monolithic \
    synchronous barriers and abort activations, implicit non-equivocating authenticated broadcast, \
    inline authenticated point-to-point channels, and adversary-supplied challenge bit lists of \
    RandSFE.TwoParty over local fot Bool, (fHCom2Word, fMulOTWord), or (fHComAndWord, \
    fMulOTWord). Uses randSFE2SimExtBound from \
    uc-typedpush-otc-randsfe-polytime-twoparty-budgets (separate real and ideal fuels \
    ucPullBridgeFuel bZ tA and ucPullBridgeFuel bZ (tA * randSFE2SimExtBound Cset); total \
    sampling-call Machine.IsBounded bounds are omitted). Covers: (1) pointwise zero-timeout \
    bounds (coin-free external-query counting for bit OT, call-independent bounds for OfHCom2 and \
    OfHComAnd, equal-corruption-status refinements including exact equality for OfHComAnd, and \
    exact equality at Finset.univ); (2) Game.IndistinguishableWithin transfers over arbitrary \
    resource types; (3) direct dummyAdversary Profile.execCut witnesses, concrete \
    (ucTypedPushSampled) and asymptotic Profile.execCut transfers with SteadyAdversaryAdmissible \
    adversaries, HasPolyRequestCost environments over all reply sequences, uniform strict-PPT \
    samplers, and pull-model ExecCap (reply-cap floor 0 for OfHCom2 and OfHComAnd); (4) \
    steadiness-free IsPPT encBool output laws transferred via equality of output distributions \
    rather than a Turing machine running the push scheduler; and (5) exact zero-tape recovery of \
    fsfePolyTime for every party count n : Nat (including n = 0)."
