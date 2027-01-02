/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfBCBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfDolevStrong

/-!
# Collected results: randomized reactive SFE over explicit broadcast + bit OT and Dolev-Strong
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-rand-sfe-of-bc-bitot" where
  title := "Synchronous-barrier intermediate step: randomized multi-round reactive n-party SFE \
    over explicit broadcast and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_reactiveRandOfBCBitOT_eq_of_univ,
    eval_exec_reactiveRandOfBCBitOT_eq_of_le_one,
    advantage_reactiveRandOfBCBitOT_compSim_le,
    advantage_reactiveRandOfBCBitOT_compSim_le_of_exact,
    advantage_reactiveRandOfBCBitOT_compSim_le_of_empty,
    reactiveRandProtocolOfBCBitOT_isPPT,
    reactiveRandSimOfBCBitOT_isPPT,
    execCap_and_isPPT_exec_reactiveRandOfBCBitOT_of_cost,
    reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier,
    reactiveRandOfBCBitOT_concreteEmulates_of_syncBarrier,
    reactiveRandOfBCBitOT_emulatesOn_of_syncBarrier,
    reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier,
    reactiveRandOfBCBitOT_emulatesOn_execCut_of_syncBarrier,
    exists_reactiveRandSFEOfBCBitOT_emulatesOn_of_syncBarrier
  ]
  review := .recorded
  scope := "Original library composition (synchronous-barrier intermediate step; no external \
    source-endpoint claim) in this library's constant-party, single-session, static-corruption, \
    pull-based, monolithic-state, uniform strict-PPT word-port UC model with zero computational \
    hardness assumptions. Neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation nor equivalence with interactive Turing machine UC \
    (Canetti2020, cited as background alongside BrassardCrepeauRobert1987, Goldreich2004, and \
    GoldreichMicaliWigderson1987) is claimed. Composes reactiveRandHybrid with \
    reactiveSFEProtocolOfBCBitOT on reactiveRandDetCfg cfg wRand via reactiveRandCompose* to \
    emulate fReactiveRandSFE n cfg wRand F (fresh exact fixed-length uniform tapes \
    BitString.uniformBits (wRand kappa) per completed round; other distributions are not treated) \
    for every static corruption set with no corruption threshold. Remaining ideal subroutines are \
    two separate local (non-global, simulator-emulated, not joint-state-merged) 1-bit-payload \
    instances of explicit broadcast fMultiBCWord and local bidirectional pairwise fot Bool (no \
    shared broadcast transcript, no OT reversal, inline authenticated point-to-point channels). \
    Retained synchronous barriers: AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort. Pointwise bounds (zero extra external-call \
    overhead under ProbOracleComp.IsQueryBounded) and exact simulation at Finset.univ (all n, no \
    hCeval) and n <= 1 hold for all n : Nat; Cset = empty retains pairCount n committed-AND terms \
    for n >= 2. Strict-PPT, execution-cap, output-law, and emulation theorems require fixed \
    n >= 1 (NeZero n) and unary-to-unary polynomial-time maxRounds, wState, wIn, and wRand (plus \
    wOut and F for single-compilation exists_reactiveRandSFEOfBCBitOT_emulatesOn_of_syncBarrier). \
    Source profiles restrict general adversaries to SteadyAdversaryAdmissible (dummyAdversary is \
    eligible); uncapped Profile.all / reactiveSFECallTarget sources require downward-closed Cset \
    or an external-call bound, while reactiveRandComposeExecCutSource uses HasPolyRequestCost \
    over all reply sequences into reactiveRandExecCutTarget (Profile.execCut). Real-side ExecCap \
    and closed IsPPT encBool output laws drop steadiness. Computational.Close quantifies over \
    uniform strict-PPT auxiliary-input samplers. reactiveRandProtocolOfBCBitOT, \
    reactiveRandSimOfBCBitOT, and reactiveRandOfBCBitOTCallSource are computable."

register_result "uc-reactive-rand-sfe-of-dolevstrong" where
  title := "Synchronous-barrier intermediate step: broadcast-free randomized multi-round reactive \
    n-party SFE over threshold Dolev-Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_reactiveRandProtocolOfDolevStrong_eq_compose,
    eval_exec_reactiveRandOfDolevStrong_eq_of_univ,
    advantage_reactiveRandOfDolevStrong_compSim_le,
    eval_exec_reactiveRandOfDolevStrong_eq_of_empty,
    eval_exec_reactiveRandOfDolevStrong_eq_of_le_one,
    reactiveRandProtocolOfDolevStrong_isPPT,
    reactiveRandSimOfDolevStrong_isPPT,
    execCap_and_isPPT_exec_reactiveRandOfDolevStrong_of_cost,
    reactiveRandOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_execCut_dummy_witness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le,
    exists_reactiveRandSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le
  ]
  review := .recorded
  scope := "Original library composition (synchronous-barrier intermediate step; no external \
    source-endpoint claim) in this library's constant-party, single-session, static-corruption, \
    pull-based, monolithic-state, uniform strict-PPT word-port UC model with zero computational \
    hardness assumptions. Neither unrestricted Computational.Realizes nor \
    Computational.BoundedEmulation nor equivalence with interactive Turing machine UC \
    (Canetti2020, cited as background alongside DolevStrong1983, Goldreich2004, and \
    GoldreichMicaliWigderson1987) is claimed. Composes reactiveRandHybrid with \
    reactiveSFEProtocolOfDolevStrong on reactiveRandDetCfg cfg wRand via reactiveRandCompose* to \
    emulate fReactiveRandSFE n cfg wRand F (fresh exact fixed-length uniform tapes \
    BitString.uniformBits (wRand kappa) per completed round; other distributions are not treated). \
    Subroutines and retained barriers: no fMultiBCWord or shared broadcast transcript remains; \
    eval_exec_reactiveRandProtocolOfDolevStrong_eq_compose leaves only local (non-global, \
    simulator-emulated) DolevStrong.fMultiSyncSigWord (t + 1 synchronous rounds, 1-bit payload \
    cap), fMultiHComWord (Finset.Nonempty-gated abort), and pairwise fHComMulWord. Retained \
    synchronous barriers: AuthGMWNetQ.finalizeWire and Finset.Nonempty-gated AuthGMWNetQ.abort. \
    Fixed constants n and t : Nat (implicit strict-PPT constants can be exponential in \
    n * (t + 2) via DolevStrong.dsGrowthConst). Closeness and emulation require \
    Cset.card <= t or Cset = Finset.univ (t = n - 1 covers every subset for n >= 1), with \
    call-independent error authGMWWordErr and RuntimeBudget-indexed concrete emulation (reply-cap \
    floor 0, bounding only (Z, draw)). Slot-0 expansion, pointwise bounds, and exact simulation at \
    Finset.univ (no hCeval), empty, and n <= 1 hold for all n : Nat. Protocol strict PPT requires \
    only binary-output cfg.maxRounds; simulator strict PPT, execution caps, output laws, and \
    emulation require fixed n >= 1 (NeZero n) and unary-output cfg.maxRounds, wState, wIn, and \
    wRand. Both threshold source profiles require SteadyAdversaryAdmissible (dummyAdversary is \
    eligible) and Cset.card <= t or Cset = Finset.univ; the execCut profile adds \
    HasPolyRequestCost over all reply sequences into reactiveRandExecCutTarget (Profile.execCut). \
    Real-side ExecCap and closed IsPPT encBool output laws drop both steadiness and threshold. \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers. \
    reactiveRandProtocolOfDolevStrong and reactiveRandSimOfDolevStrong are computable; \
    exists_reactiveRandSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le compiles F once \
    across all t."

end
