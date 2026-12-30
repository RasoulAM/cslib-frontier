/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfEUFCMA
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTimeEUFCMA

/-!
# Collected results: randomized SFE from EUF-CMA signatures and bit OT

Independent-formulation registry entries for all terminal public theorems of
`randSFEProtocolOfEUFCMA` and its polynomial-time lift to `fsfeRandPolyTime` (and zero-tape
`fsfePolyTime`) in this library's static-corruption, uniform strict-PPT word-port UC model:
concrete two-forger EUF-CMA advantage bounds and exact full-corruption simulation, execution-capped
uniform strict-PPT witness and emulation theorems, assumption-free efficiency and execution-cap
certificates, and uniform circuit compilation for randomized (and zero-tape deterministic)
polynomial-time functions. Background literature cited in the defining modules is Boneh–Shoup
(2023), Canetti (2020), Dolev–Strong (1983), Goldreich (2004), and Goldwasser–Micali–Rivest (1988);
these entries claim no historical novelty or external source-endpoint coverage.
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-rand-sfe-of-euf-cma-concrete" where
  title := "Synchronous-barrier intermediate step: concrete two-forger EUF-CMA advantage bounds \
    and exact full-corruption simulation for n-party randomized circuit-family SFE over \
    signature-based broadcast and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_randSFEOfEUFCMA_compSim_le_eufCma_add,
    advantage_randSFEOfEUFCMA_compSim_le_eufCma,
    eval_exec_randSFEOfEUFCMA_eq_of_univ
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage). The defining module cites Canetti2020, \
    DolevStrong1983, Goldreich2004, and GoldwasserMicaliRivest1988 as background context only \
    (background issues #1212, #5285, #10521). Holds for every WordSignatureScheme S (bundling \
    strict-PPT key generation and signing, deterministic polynomial-time verification, and \
    perfect completeness on arbitrary List Bool messages), every n and t : ℕ (including n = 0; no \
    [NeZero n]), every wIn wRand wOut : ℕ → ℕ, every Boolean circuit family C of input width \
    n * wIn κ + wRand κ and output width n * wOut κ, every unbounded adversary A and unbounded \
    environment Z, every κ : ℕ, and every fixed auxiliary word z : List Bool, without assuming \
    S.EUFCMA or efficiency/uniformity on A, Z, wIn, wRand, wOut, or C. The computable protocol \
    randSFEProtocolOfEUFCMA composes the coin-sharing hybrid randSFEHybrid with \
    maliciousGMWCircuitFamilyProtocolOfEUFCMA on xorRandCircuit. Its only ideal subroutines are \
    two separate local (non-global, simulator-emulated) instances of fMultiSyncNet (opaque-packet \
    synchronous network with per-session round-0 first-write-wins, rogue-key-capable key \
    registration, independent honest key tables across the authenticated-GMW and commitment \
    broadcast layers, no joint-state merging, and 1-bit payload caps multiBCBitMsgCap and \
    multiHComBCMsgCap) and local bidirectional fot Bool (nested dynamic-SID sessions per unordered \
    pair, no OT reversal, inline authenticated point-to-point channels). No fMultiBCWord, shared \
    broadcast transcript, DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord, \
    fHComAndWord, fHCom2Word, or fMulOTWord remains. The monolithic synchronous barriers \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort remain. The \
    computable straight-line simulator randSFESimOfEUFCMA is fixed before A, Cset, Z, and z, \
    wrapping randSFEHonestSim over maliciousGMWCircuitFamilySimOfEUFCMA in fullCorruptionSim. \
    (1) For Cset.card ≤ t ∨ Cset = Finset.univ, advantage_randSFEOfEUFCMA_compSim_le_eufCma_add \
    bounds the advantage against (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol by \
    authGMWEufCmaErr (sum of two explicit multiSyncSigForger success probabilities in \
    S.eufCmaGame, round parameter t + 1, constant sampler fun _ => pure z, each scaled by \
    n - Cset.card, on the absorbed maliciousGMWCircuitFamilyHybrid, randSFEHybrid, and A) plus the \
    remaining advantage of maliciousGMWCircuitFamilyProtocolOfBCBitOT against fsfeCircuitFamily \
    for xorRandCircuit, with no query bound. \
    (2) Whenever absorbAdversary Cset A Z κ z satisfies ProbOracleComp.IsQueryBounded with bound q \
    (private coins uncharged), advantage_randSFEOfEUFCMA_compSim_le_eufCma replaces that remaining \
    gap by randSFEOfBCBitOTErr n wIn wRand wOut C κ (2 * q) (zero external-call overhead from \
    randSFEHybrid; factor of 2 from maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA). \
    (3) eval_exec_randSFEOfEUFCMA_eq_of_univ proves exact ProbComp.eval equality (advantage 0) at \
    Cset = Finset.univ for every n (including n = 0 and n ≥ 2) and every t via fullCorruptionSim. \
    Exactness at Cset = ∅ is not proved here. These are pointwise bounds, not \
    Computational.ConcreteEmulates statements, and attach no explicit finite-control runtime \
    bounds to the two forgers; neither Computational.Realizes, nor \
    Computational.BoundedEmulation, nor a PKI-free/OT-only realization, nor ITM UC (Canetti2020) \
    is claimed."

register_result "uc-rand-sfe-of-euf-cma-emulation" where
  title := "Synchronous-barrier intermediate step: execution-capped uniform strict-PPT UC \
    emulation of randomized circuit-family SFE from EUF-CMA signatures and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    randSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma,
    randSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's single-session, \
    static-corruption, pull-based, adversary-scheduled, uniform strict-PPT word-port UC model. \
    Background context: Canetti2020, DolevStrong1983, Goldreich2004, GoldwasserMicaliRivest1988 \
    (#1212, #5285, #10521). For any WordSignatureScheme S satisfying S.EUFCMA (standard \
    unrestricted-message EUF-CMA against uniform strict oracle-PPT forgers), fixed n ≥ 1 \
    ([NeZero n]) and t : ℕ (not uniform in n or t; implicit polynomial degrees and constants may \
    grow with n and t), unary-to-unary polynomial-time widths wIn and wRand, Boolean circuit \
    family C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ) with \
    ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode (no separate \
    computability premise on wOut), and control port ctl : WordPort AdvQ AdvR, proves \
    Computational.Witness (with explicit straight-line composed simulator compSim \
    (randSFESimOfEUFCMA S n t wIn wRand wOut C) A, where randSFESimOfEUFCMA is fixed before ctl, \
    A, Cset, Z, and the sampler) and Computational.EmulatesOn (quantifying the simulator after A) \
    for randSFEProtocolOfEUFCMA S n t wIn wRand wOut C emulating \
    (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol into randSFEExecCutTarget n wIn wRand \
    wOut C ctl (built via Computational.Profile.execCut, admitting only tests whose untruncated \
    ideal execution satisfies Computational.ExecCap). The remaining ideal subroutines are two \
    separate local fMultiSyncNet instances (per-session round-0 first-write-wins, \
    rogue-key-capable key registration, independent honest keys, no joint-state merging, 1-bit \
    payload caps) and local bidirectional fot Bool (no OT reversal, inline authenticated \
    point-to-point channels); no fMultiBCWord, shared broadcast transcript, \
    DolevStrong.fMultiSyncSigWord, fMultiHComWord, fHComMulWord, fHComAndWord, fHCom2Word, or \
    fMulOTWord remains. The monolithic synchronous barriers AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort remain (recorded by _of_syncBarrier). The \
    source profile randSFEOfEUFCMAThresholdSource n t ctl restricts to strict-PPT \
    SteadyAdversaryAdmissible adversaries (#5293), strict-PPT environments satisfying \
    HasPolyRequestCost over every reply sequence (#10521), and static corruption sets \
    Cset : Finset (Fin n) with Cset.card ≤ t ∨ Cset = Finset.univ (at t = n - 1, all subsets are \
    covered). Indistinguishability is Computational.Close over uniform strict-PPT auxiliary-input \
    samplers (not non-uniform advice). Neither Computational.Realizes, nor \
    Computational.BoundedEmulation, nor Computational.ConcreteEmulates, nor a PKI-free/OT-only \
    realization, nor equivalence with interactive Turing machine UC (Canetti2020) is claimed. \
    Profile non-vacuity, threshold-boundary, and #10521 echo-doubling separation checks (reusing \
    dynDoublingAdv, dynFeedbackEnv, and not_adversaryCap_dynFeedbackEnv) appear only as inline \
    private examples in the defining module."

register_result "uc-rand-sfe-of-euf-cma-ppt" where
  title := "Synchronous-barrier intermediate step: strict-PPT certificates, real execution cap, \
    and closed execution output laws for signature-based randomized circuit-family SFE (without \
    EUF-CMA)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    randSFEProtocolOfEUFCMA_isPPT,
    randSFESimOfEUFCMA_isPPT,
    execCap_randSFEProtocolOfEUFCMA_of_cost,
    isPPT_real_exec_randSFEOfEUFCMA_of_cost,
    isPPT_ideal_exec_randSFEOfEUFCMA_of_cost
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's uniform strict-PPT word-port \
    UC model. Background context: Canetti2020, DolevStrong1983, Goldreich2004, \
    GoldwasserMicaliRivest1988. For every WordSignatureScheme S (using its bundled strict-PPT key \
    generation and signing and deterministic polynomial-time verification, without assuming \
    S.EUFCMA), fixed n ≥ 1 ([NeZero n]) and t : ℕ (not uniform in n or t), unary-to-unary \
    polynomial-time widths wIn and wRand, and Boolean circuit family C of input width \
    n * wIn κ + wRand κ and output width n * wOut κ with ComputableInPolyTime \
    (fun κ => (C κ).code) encUnary Boolean.encCode (no separate premise on wOut): \
    (1) randSFEProtocolOfEUFCMA_isPPT and randSFESimOfEUFCMA_isPPT certify uniform strict PPT of \
    the protocol (over two local fMultiSyncNet instances and local bidirectional fot Bool) and \
    its straight-line simulator; \
    (2) for any control port ctl : WordPort AdvQ AdvR, strict-PPT adversary A satisfying \
    AdversaryRequestCostBounded (without SteadyAdversaryAdmissible), arbitrary static corruption \
    set Cset : Finset (Fin n) (no Cset.card ≤ t threshold), and environment Z satisfying \
    HasPolyRequestCost (without Environment.IsPPT), execCap_randSFEProtocolOfEUFCMA_of_cost \
    proves Computational.ExecCap for the real execution; and \
    (3) additionally assuming Z.IsPPT (sfeFamilyPartyPort n) ctl, \
    isPPT_real_exec_randSFEOfEUFCMA_of_cost and isPPT_ideal_exec_randSFEOfEUFCMA_of_cost prove \
    IsPPT encBool for the untruncated real execution (with A) and untruncated ideal execution of \
    (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol (with compSim \
    (randSFESimOfEUFCMA S n t wIn wRand wOut C) A). These five theorems establish efficiency and \
    execution-cap bounds only, not security; they rely on the explicit request-cost bounds on A \
    and Z (#10521) and retain the synchronous barriers AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort. Neither Computational.Realizes nor ITM UC \
    (Canetti2020) is claimed."

register_result "uc-rand-sfe-poly-time-of-euf-cma" where
  title := "Synchronous-barrier intermediate step: execution-capped uniform strict-PPT UC \
    emulation of randomized and zero-tape deterministic polynomial-time SFE from EUF-CMA \
    signatures and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma,
    exists_randSFEOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's single-session, \
    static-corruption, pull-based, adversary-scheduled, uniform strict-PPT word-port UC model. \
    Background context: BonehShoup2023 (v0.6, §23.5.3), Canetti2020, DolevStrong1983, \
    Goldreich2004, and GoldwasserMicaliRivest1988 (#1212, #5285, #10521). For any \
    WordSignatureScheme S satisfying S.EUFCMA, fixed n ≥ 1 ([NeZero n]) and t : ℕ (not uniform in \
    n or t), unary-to-unary polynomial-time widths wIn, wRand, and wOut, and deterministic \
    F : ℕ × List Bool → List Bool with ComputableInPolyTime F (encProd encUnary encBits) encBits \
    (evaluated once on (κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r) with an exact uniform wRand κ-bit tape r; reactive \
    functionalities and non-dyadic distributions are not covered): \
    (1) exists_randSFEOfEUFCMA_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_eufCma compiles F \
    once to a uniform Boolean circuit family C (quantified after S, n, t and before ctl, A, Cset, \
    Z, and the auxiliary-input sampler) computing the false-padded output bits of F, such that \
    randSFEProtocolOfEUFCMA S n t wIn wRand wOut C is uniform strict PPT, satisfies the concrete \
    two-forger EUF-CMA bound (at 2 * q external calls, for Cset.card ≤ t ∨ Cset = Finset.univ) \
    and exact ProbComp.eval equality at Cset = Finset.univ against fsfeRandPolyTime, admits a \
    direct dummyAdversary Computational.Witness (with simulator randSFESimOfEUFCMA) and, for \
    every control port ctl, Computational.EmulatesOn and explicit-simulator Computational.Witness \
    (with compSim (randSFESimOfEUFCMA …) A) from randSFEOfEUFCMAThresholdSource n t ctl into \
    Computational.Profile.execCut of fsfeRandPolyTime, and satisfies real-side \
    Computational.ExecCap and both untruncated closed IsPPT encBool output laws for every Cset \
    without SteadyAdversaryAdmissible (S.EUFCMA is a top-level premise of the bundled theorem, \
    used only by the witness and emulation conjuncts; the assumption-free circuit-family theorems \
    are registered separately in uc-rand-sfe-of-euf-cma-concrete and uc-rand-sfe-of-euf-cma-ppt). \
    (2) exists_randSFEOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma specializes to \
    ∀ κ, wRand κ = 0 (dropping the separate computability premise on wRand), yielding \
    Computational.EmulatesOn and explicit-simulator Computational.Witness into \
    Computational.Profile.execCut of deterministic fsfePolyTime n wIn wOut F. \
    Same model boundary as uc-rand-sfe-of-euf-cma-emulation: two separate local fMultiSyncNet \
    instances (per-session round-0 rogue-key-capable key registration, independent honest keys, \
    1-bit payload caps) and local bidirectional fot Bool (no fMultiBCWord, \
    DolevStrong.fMultiSyncSigWord, or fHCom2Word); retained monolithic synchronous barriers \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort; static \
    corruption Cset.card ≤ t ∨ Cset = Finset.univ; SteadyAdversaryAdmissible (#5293) and \
    HasPolyRequestCost (#10521); uniform strict-PPT auxiliary-input samplers; and no claim of \
    Computational.Realizes, Computational.BoundedEmulation, Computational.ConcreteEmulates, a \
    PKI-free/OT-only realization, or ITM UC (Canetti2020)."

end
