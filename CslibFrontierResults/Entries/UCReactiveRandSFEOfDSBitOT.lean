/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfDolevStrongBitOT

/-!
# Collected results: broadcast-free randomized reactive SFE over Dolev-Strong and bit OT
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-reactive-rand-sfe-of-ds-bitot" where
  title := "Synchronous-barrier intermediate step: broadcast-free randomized reactive n-party SFE \
    emulation over fSyncSig and bit OT (threshold Cset.card <= t)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveRandProtocolOfDolevStrongBitOT_isPPT,
    reactiveRandSimOfDolevStrongBitOT_isPPT,
    eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose,
    eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_univ,
    advantage_reactiveRandOfDolevStrongBitOT_compSim_le,
    advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_exact,
    advantage_reactiveRandOfDolevStrongBitOT_compSim_le_of_empty,
    eval_exec_reactiveRandOfDolevStrongBitOT_eq_of_le_one,
    negligible_reactiveRandOfDolevStrongBitOTErr,
    reactiveRandOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le,
    execCap_reactiveRandProtocolOfDolevStrongBitOT_of_cost,
    reactiveRandOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrongBitOT_execCut_admissible_witness_of_syncBarrier_of_card_le,
    reactiveRandOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le,
    isPPT_real_exec_reactiveRandOfDolevStrongBitOT_of_cost,
    isPPT_ideal_exec_reactiveRandOfDolevStrongBitOT_of_cost,
    exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, sources := []) toward #1212, #5285, and \
    #10521, composing reactiveRandHybrid with reactiveSFEProtocolOfDolevStrongBitOT for \
    reactiveRandDetF n cfg wRand F. Falls short of unrestricted Computational.Realizes, \
    Computational.BoundedEmulation, a point-to-point-channel realization, and interactive Turing \
    machine UC (Canetti2020, cited as background alongside BrassardCrepeauRobert1987, \
    DolevStrong1983, Goldreich2004, and GoldreichMicaliWigderson1987). \
    Model: constant party count n ([NeZero n] for word ports, strict PPT, execution caps, output \
    laws, and emulation; all n : Nat including 0 for dual-slot expansion, pointwise bounds, \
    Finset.univ and n <= 1 exactness, and negligibility), fixed threshold t, single session, \
    static corruption, exact per-round uniform tapes BitString.uniformBits (wRand kappa), \
    corruption-gated abort, pull-based monolithic-state uniform strict-PPT word-port UC, zero \
    computational hardness assumptions, and uniform strict-PPT auxiliary-input samplers for \
    Computational.Close. \
    Subroutines and retained barriers: no fMultiBCWord, shared broadcast transcript, fAuthGMWWord, \
    fMultiHComWord, fHComMulWord, fHComAndWord, fHCom2Word, or fMulOTWord remains; \
    eval_exec_reactiveRandProtocolOfDolevStrongBitOT_eq_compose leaves only two separate local \
    (non-global, simulator-emulated) instances of DolevStrong.fMultiSyncSigWord (t + 1 rounds, \
    1-bit payload cap) and local bidirectional pairwise fot Bool (inline authenticated channels). \
    Retained synchronous barriers: AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort. \
    Threshold, boundaries, and profiles: closeness requires Cset.card <= t or Cset = Finset.univ \
    (t = n - 1 covers all subsets); implicit strict-PPT constants can be exponential in \
    n * (t + 2) via DolevStrong.dsGrowthConst. reactiveRandHybrid adds zero external-call \
    overhead under ProbOracleComp.IsQueryBounded, and fullCorruptionSim gives exact simulation at \
    Cset = Finset.univ for all n without hCeval (Cset = empty retains pairCount n committed-AND \
    terms; n <= 1 is exact). Source profiles require SteadyAdversaryAdmissible (dummyAdversary is \
    eligible); uncapped Profile.all / reactiveSFECallTarget sources require downward-closed Cset \
    or an external-call bound, while reactiveRandOfDolevStrongBitOTExecCutSource uses \
    HasPolyRequestCost and targets Profile.execCut (reactiveRandExecCutTarget). Real-side ExecCap \
    and both closed IsPPT encBool output laws drop steadiness and the threshold premise. \
    reactiveRandProtocolOfDolevStrongBitOT, reactiveRandSimOfDolevStrongBitOT, and \
    reactiveRandOfDolevStrongBitOTCallSource are computable; ports, error, and Profiles are \
    noncomputable. exists_reactiveRandSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le \
    compiles F once before quantifying over t, ctl, A, Cset, Z, and draw."
