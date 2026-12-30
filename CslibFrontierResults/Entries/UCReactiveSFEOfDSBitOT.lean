/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfDolevStrongBitOT

/-!
# Collected results: broadcast-free reactive `n`-party SFE over Dolev-Strong and bit OT
-/

open Cslib.Crypto.Protocols.UC in
register_result "uc-reactive-sfe-of-ds-bitot-1212" where
  title := "Synchronous-barrier intermediate step: broadcast-free reactive n-party SFE emulation \
    over fSyncSig and bit OT (threshold Cset.card <= t)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveSFEProtocolOfDolevStrongBitOT_isPPT,
    reactiveSFESimOfDolevStrongBitOT_isPPT,
    isPPT_compSim_reactiveSFESimOfDolevStrongBitOT,
    eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose,
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le,
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_exact,
    advantage_reactiveSFEOfDolevStrongBitOT_compSim_le_of_empty_or_univ,
    eval_exec_reactiveSFEOfDolevStrongBitOT_eq_of_le_one,
    negligible_reactiveSFEOfDolevStrongBitOTErr,
    reactiveSFEOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le,
    execCap_reactiveSFEProtocolOfDolevStrongBitOT_of_cost,
    reactiveSFEOfDolevStrongBitOT_emulatesOn_execCut_admissible_of_syncBarrier_of_card_le,
    isPPT_ideal_exec_reactiveSFEOfDolevStrongBitOT_of_cost,
    isPPT_real_exec_reactiveSFEOfDolevStrongBitOT_of_cost,
    exists_reactiveSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
  ]
  review := .recorded
  scope := "Original intermediate step (original := true, sources := []) toward #1212, #5285, and \
    #10521, composing reactiveSFEHybrid with authGMWWordProtocolOfDolevStrongBitOT at \
    reactiveSFECap n cfg C. Falls short of unrestricted Computational.Realizes, \
    Computational.BoundedEmulation, a point-to-point-channel realization, and interactive Turing \
    machine UC (Canetti2020, cited in the module docstring as background context alongside \
    DolevStrong1983, BrassardCrepeauRobert1987, and GoldreichMicaliWigderson1987). \
    Model: constant fixed party count n (with [NeZero n] for word ports, strict PPT, execution \
    caps, output laws, and emulation; all n : Nat including 0 for dual-slot expansion, pointwise \
    bounds, n <= 1 exactness, and negligibility), fixed threshold parameter t, single session, \
    static corruption, deterministic polynomial-time transition F, corruption-gated abort \
    (Finset.Nonempty), pull-based monolithic-state uniform strict-PPT word-port UC, zero \
    computational hardness assumptions, and uniform strict-PPT auxiliary-input samplers for \
    Computational.Close (pointwise bounds hold for every z : List Bool). \
    Subroutines and retained barriers: no fMultiBCWord, shared broadcast transcript, fAuthGMWWord, \
    fMultiHComWord, fHComMulWord, fHComAndWord, fHCom2Word, or fMulOTWord remains; \
    eval_exec_reactiveSFEProtocolOfDolevStrongBitOT_eq_compose leaves only two separate local \
    (non-global, simulator-emulated, not joint-state-merged) instances of \
    DolevStrong.fMultiSyncSigWord (t + 1 synchronous rounds, 1-bit payload cap) and local \
    bidirectional pairwise fot Bool (no OT reversal). Authenticated point-to-point channels in \
    hComHybrid0Word, stringOTHybrid, and comAndHybridWord are modeled inline, and challenge \
    deliveries accept adversary-supplied bit lists. Retained synchronous barriers inherited from \
    AuthGMWWordOfDolevStrongBitOT are monolithic AuthGMWNetQ.finalizeWire (direct i in Cset \
    branching, implicit mpGMWPairLinIn relay, setReadyAll), Finset.Nonempty-gated \
    AuthGMWNetQ.abort, \
    and slot-1 MultiHComNetQ.abort. \
    Threshold and boundary cases: closeness requires Cset.card <= t or Cset = Finset.univ (at \
    t = n - 1 for n >= 1, this covers all subsets); implicit strict-PPT constants can be \
    exponential in n * (t + 2) via DolevStrong.dsGrowthConst (no quadratic communication bound \
    claimed). For downward-closed Cset within threshold, the error drops to authGMWOfBitOTBaseErr \
    with no call bound. For Cset = empty or Cset = Finset.univ, no threshold or call bound is \
    needed, leaving pairCount n copies of the committed-AND term (exact simulation for n <= 1; \
    not claimed for n >= 2). \
    Source vs target profiles: all three source profiles restrict general adversaries to \
    SteadyAdversaryAdmissible (dummyAdversary is eligible). reactiveSFEOfDolevStrongBitOTSource \
    adds a z-uniform polynomial external-call bound (ProbOracleComp.IsQueryBounded, private coins \
    uncharged) on absorbAdversary Cset A Z when Cset is not downward closed, and \
    reactiveSFEOfDolevStrongBitOTCallSource indexes that call count by q : Nat; both target \
    uncapped profiles (Profile.all and reactiveSFECallTarget) with no Computational.ExecCap. \
    reactiveSFEOfDolevStrongBitOTExecCutSource replaces the call bound by HasPolyRequestCost over \
    all reply sequences (excluding reply-feedback environments, admitting call counts growing \
    polynomially with z.length) and targets Computational.Profile.execCut. Real-side ExecCap and \
    both untruncated closed IsPPT encBool output laws drop both SteadyAdversaryAdmissible and the \
    corruption threshold, requiring only A.IsPPT and AdversaryRequestCostBounded. \
    Computability: reactiveSFEProtocolOfDolevStrongBitOT, reactiveSFESimOfDolevStrongBitOT, and \
    reactiveSFEOfDolevStrongBitOTCallSource are computable; the port, error bound, and \
    two Profile definitions are noncomputable. Single outermost compilation via \
    exists_reactiveSFECircuitFamily covers fReactiveSFE n cfg F and specializes to \
    fReactiveSFECircuitFamily n cfg C via eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE."
