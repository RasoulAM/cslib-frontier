/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfDolevStrong

/-!
# Collected results: broadcast-free reactive `n`-party SFE over threshold Dolev–Strong
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-sfe-of-dolevstrong" where
  title := "Synchronous-barrier intermediate step: broadcast-free reactive n-party SFE emulation \
    over fMultiSyncSigWord, fMultiHComWord, and pairwise fHComMulWord (threshold Cset.card ≤ t \
    or full corruption)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveSFEProtocolOfDolevStrong_isPPT,
    reactiveSFESimOfDolevStrong_isPPT,
    eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose,
    advantage_reactiveSFEOfDolevStrong_compSim_le,
    eval_exec_reactiveSFEOfDolevStrong_eq_of_empty_or_univ,
    eval_exec_reactiveSFEOfDolevStrong_eq_of_le_one,
    execCap_reactiveSFEProtocolOfDolevStrong_of_cost,
    execCap_ideal_reactiveSFEOfDolevStrong_of_cost,
    isPPT_real_exec_reactiveSFEOfDolevStrong_of_cost,
    isPPT_ideal_exec_reactiveSFEOfDolevStrong_of_cost,
    reactiveSFEOfDolevStrong_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le,
    reactiveSFEOfDolevStrong_execCut_concreteEmulates_of_syncBarrier_of_card_le,
    reactiveSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le,
    exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le
  ]
  review := .recorded
  scope := "Original intermediate step toward #1212, #5285, and #10521 (original := true, \
    sources := []; #1212, #5285, #5293, and #10521 remain open; Canetti2020, DolevStrong1983, \
    Goldreich2004, and GoldreichMicaliWigderson1987 are cited in the module docstring as \
    background context only, with no external theorem correspondence claimed). Falls short of \
    unrestricted Computational.Realizes, Computational.BoundedEmulation, an OT-only or \
    point-to-point-channel realization, and interactive Turing machine UC. Holds in this library's \
    constant-party, single-session, static-corruption, pull-based, monolithic-state, uniform \
    strict-PPT word-port UC model with zero computational hardness assumptions relative to the \
    three local ideal hybrids below. \
    Composes reactiveSFEHybrid with authGMWWordProtocolOfDolevStrong at reactiveSFECap n cfg C \
    (computable reactiveSFEProtocolOfDolevStrong and straight-line reactiveSFESimOfDolevStrong) to \
    emulate fReactiveSFE n cfg F (and fReactiveSFECircuitFamily n cfg C definitionally via \
    reactiveSFECircuitFamily_eval_eq). \
    Subroutines and retained barriers: neither fMultiBCWord nor AuthGMWWordState.HybridState.pub \
    remains; eval_exec_reactiveSFEProtocolOfDolevStrong_eq_compose expands slot 0 \
    (DolevStrong.multiDSWordProtocol) into DolevStrong.multiDSHybrid over local (non-global, \
    simulator-emulated) DolevStrong.fMultiSyncSigWord (t + 1 synchronous rounds, 1-bit payload \
    cap, multiplexing fSyncSigWord state), leaving local ideal fMultiHComWord at slot 1 \
    (Finset.Nonempty-gated abort) and pairCount n local ideal pairwise-embedded fHComMulWord \
    sessions at slots e + 2. Realizing these hybrids from signatures/PKI, bit OT, or explicit \
    point-to-point channels is out of scope. Monolithic synchronous AuthGMWNetQ.finalizeWire \
    (direct i ∈ Cset branching, implicit input-owner mpGMWPairLinIn relay, setReadyAll) and \
    Finset.Nonempty-gated synchronous AuthGMWNetQ.abort (setAbortAll, no-op when Cset = ∅) remain; \
    fReactiveSFE also has corruption-gated abort (delivered outputs persist) and \
    round-prefix-gated delivery. \
    Parameters, error, and boundaries: transitions are deterministic; n and t are fixed constants \
    (not functions of κ), and implicit strict-PPT constants can be exponential in n * (t + 2) via \
    DolevStrong.dsGrowthConst (no O(n²) communication bound is claimed). Closeness and emulation \
    require Cset.card ≤ t ∨ Cset = Finset.univ (covering all Cset at t = n - 1 for n ≥ 1). Because \
    fMultiHComWord and fHComMulWord remain ideal, the pointwise statistical error \
    reactiveSFECap n cfg C κ * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1) and global \
    bound authGMWWordErr n (reactiveSFECap n cfg C) κ (negligible via negligible_authGMWWordErr \
    whenever PolynomiallyBounded (reactiveSFECap n cfg C)) \
    are call-independent (no query-bound premise). Slot-0 expansion, the pointwise bound, and \
    exact ProbComp.eval simulation (for Cset = ∅ ∨ Cset = Finset.univ, hence all n ≤ 1, at every \
    t) hold for all n : ℕ (including n = 0), arbitrary circuit families, arbitrary unbounded A and \
    Z, and every z : List Bool. Word ports, profiles, strict-PPT certificates, execution caps, \
    closed output laws, and emulation require [NeZero n]. \
    Source vs. target profiles and efficiency: both source profiles restrict general adversaries \
    to SteadyAdversaryAdmissible (dummyAdversary is eligible) and Cset to \
    Cset.card ≤ t ∨ Cset = Finset.univ; reactiveSFEOfDolevStrongExecCutThresholdSource \
    additionally restricts environments by HasPolyRequestCost over all reply sequences (excluding \
    reply-feedback environments). Neither target restricts ideal adversaries beyond \
    Adversary.IsPPT or restricts Cset: Computational.Profile.all is uncapped, while \
    Computational.Profile.execCut requires ideal-side Computational.ExecCap (derived from \
    HasPolyRequestCost). Concrete emulation is Computational.RuntimeBudget-indexed via \
    Computational.ConcreteProfile.ofRuntime (reply-cap floor 0, bounding only (Z, draw), identity \
    budget map). Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers, \
    not non-uniform advice. Real-side and ideal-side Computational.ExecCap and both untruncated \
    closed IsPPT encBool output laws drop both SteadyAdversaryAdmissible and the corruption \
    threshold, needing only Adversary.IsPPT and AdversaryRequestCostBounded on the adversary, \
    alongside [NeZero n], HasPolyRequestCost on the environment, and the polynomial-time parameter \
    and circuit-code premises below (plus Environment.IsPPT for closed output laws and pointwise \
    circuit correctness for the ideal output law). Real-side strict PPT, real ExecCap, and real \
    closed IsPPT require only \
    binary-output cfg.maxRounds (encUnary to encNat); simulator strict PPT, ideal ExecCap, ideal \
    closed IsPPT, and emulation require unary-output cfg.maxRounds (for DenseAuthState). \
    exists_reactiveSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le additionally takes unary \
    cfg.wOut and polynomial-time F, compiling one circuit family C before t, ctl, A, Cset, Z, and \
    draw (with strict-PPT certificates quantified per fixed t). Both \
    reactiveSFEProtocolOfDolevStrong and reactiveSFESimOfDolevStrong are computable; \
    the routed port, both source profiles, and authGMWWordErr are noncomputable."

end
