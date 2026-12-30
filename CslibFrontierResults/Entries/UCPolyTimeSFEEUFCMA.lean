/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEEUFCMA

/-!
# Collected results: polynomial-time secure evaluation from EUF-CMA signatures and bit OT
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-polytime-sfe-eufcma" where
  title := "Synchronous-barrier intermediate step: uniform deterministic static-corruption \
    SFE emulation from EUF-CMA signatures over local fMultiSyncNet and bit OT \
    (threshold Cset.card ≤ t or full corruption, profile-restricted)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    exists_maliciousGMWOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation and synchronous-barrier intermediate step (original := true, \
    sources := []; no claim of historical novelty or external source-endpoint coverage; background \
    context: #1212, #5285, #5293, and #10521; DolevStrong1983, GoldwasserMicaliRivest1988, \
    Canetti2020, Goldreich2004, BonehShoup2023, BrassardCrepeauRobert1987, and \
    GoldreichMicaliWigderson1987 are cited in the defining module as background context only). \
    Falls short of unrestricted Computational.Realizes, Computational.BoundedEmulation, \
    Computational.ConcreteEmulates (and Computational.ConcreteWitness), a PKI-free, \
    point-to-point-channel, or OT-only realization, and interactive Turing machine UC \
    (Canetti2020). \
    For fixed n ≥ 1 ([NeZero n]), any WordSignatureScheme S (bundling strict-PPT key generation \
    and signing, deterministic polynomial-time verification, and perfect completeness on arbitrary \
    List Bool messages) satisfying WordSignatureScheme.EUFCMA (standard unrestricted-message \
    adaptive EUF-CMA against uniform strict oracle-PPT forgers; BonehShoup2023 v0.6 §13.1 Attack \
    Game 13.1 and Definition 13.2, pp. 529–530), and any deterministic polynomial-time \
    F : ℕ × List Bool → List Bool with unary-computable widths wIn, wOut (allowed to grow with κ), \
    compiles F once via exists_circuitFamily_eval_exec_eq_fsfePolyTime into a single uniform \
    Boolean circuit family C (chosen in the statement after S and before t, ctl, A, Cset, Z, and \
    draw; the proof builds C from n, wIn, wOut, and F alone) to lift \
    maliciousGMWCircuitFamilyProtocolOfEUFCMA directly to fsfePolyTime n wIn wOut F. \
    Establishes: (1) uniform polynomial-time circuit codes and exact output correctness of C \
    (padded with false or truncated to n * wOut κ); (2) negligibility of the t-independent \
    ideal-broadcast statistical error authGMWOfBCBitOTErr at gmwCircuitFamilyCap and \
    maliciousGMWCircuitFamilyComposeCalls evaluated at 2 * q κ for every polynomially bounded call \
    schedule q; and, for every fixed t : ℕ, (3) uniform strict PPT of both computable \
    maliciousGMWCircuitFamilyProtocolOfEUFCMA and computable straight-line \
    maliciousGMWCircuitFamilySimOfEUFCMA (implicit polynomial degrees and constants may grow with \
    n and t; not uniform in n or t; no O(n²) Dolev–Strong communication bound); (4) both concrete \
    pointwise two-forger bounds against fsfePolyTime for unbounded A, Z, every κ and z, and every \
    Cset with Cset.card ≤ t ∨ Cset = Finset.univ (authGMWEufCmaErr plus the remaining \
    maliciousGMWCircuitFamilyProtocolOfBCBitOT advantage against fsfePolyTime, and \
    authGMWEufCmaErr plus the statistical error at 2 * q whenever absorbAdversary Cset A Z κ z \
    satisfies ProbOracleComp.IsQueryBounded with bound q, private coins uncharged; each of the two \
    broadcastEufCmaErr terms scales an explicit multiSyncSigForger success probability by \
    n - Cset.card, with no explicit finite-control runtime bounds attached to the forgers); \
    (5) a direct dummyAdversary Computational.Witness (with simulator D itself) into \
    Computational.Profile.execCut of fsfePolyTime; (6) over every control port ctl, \
    Computational.EmulatesOn (quantifying the simulator after A) and an explicit \
    Computational.Witness pinning compSim D A for every eligible A, from \
    maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl into Computational.Profile.execCut of \
    fsfePolyTime; and (7) for every strict-PPT AdversaryRequestCostBounded adversary A, every \
    static corruption set Cset (including above threshold), and every HasPolyRequestCost \
    environment Z (dropping SteadyAdversaryAdmissible and any call bound), both real-side and \
    ideal-side Computational.ExecCap (without Environment.IsPPT) and, assuming Environment.IsPPT, \
    uniform strict-PPT untruncated real and ideal IsPPT encBool output laws. \
    Only items (5) and (6) use WordSignatureScheme.EUFCMA; items (1)–(4) (including n = 0 for (4)) \
    and (7) hold without it directly from exists_circuitFamily_eval_exec_eq_fsfePolyTime and \
    MaliciousGMWCircuitFamilyOfEUFCMA (plus Computational.adversaryCap_compSim_of_cost, \
    Computational.protocolCap_of_eval_exec_eq, and fsfeCircuitFamily_replyCap for ideal-side \
    ExecCap), so no separate wrapper theorems are exported. \
    Model boundary: constant-party, single-session, static-corruption, pull-based, \
    adversary-scheduled, monolithic-state, uniform strict-PPT word-port UC model. Neither \
    fAuthGMWWord, fMultiBCWord, shared broadcast transcripts, DolevStrong.fMultiSyncSigWord, \
    fMultiHComWord, fHComMulWord, fHComAndWord, fHCom2Word, nor fMulOTWord remains. The only \
    remaining ideal subroutines are two separate local (non-global, simulator-emulated, not \
    joint-state-merged) instances of fMultiSyncNet (t + 1 synchronous rounds, opaque packets, \
    per-session round-0 first-write-wins rogue-key-capable key registration, independent n-party \
    honest key tables; constant 1-bit payload caps multiBCBitMsgCap and multiHComBCMsgCap are \
    enforced at the honest boundary of multiSyncSigHybrid, not inside fMultiSyncNet) and local \
    bidirectional fot Bool in \
    nested dynamic-SID sessions per unordered pair (no OT reversal), with inline authenticated \
    point-to-point channels and adversary-supplied challenge bit lists in the pairwise \
    subprotocols. Monolithic synchronous AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 Finset.Nonempty-gated MultiHComNetQ.abort remain; in \
    fsfePolyTime, SFEBackdoor.abort is unconditional and preserves already-delivered outputs. \
    The source profile restricts to strict-PPT SteadyAdversaryAdmissible adversaries \
    (dummyAdversary is eligible), strict-PPT HasPolyRequestCost environments over all reply \
    sequences, and Cset.card ≤ t ∨ Cset = Finset.univ (all subsets at t = n - 1 via \
    DolevStrong.card_le_pred_or_eq_univ); the target Computational.Profile.execCut restricts ideal \
    adversaries only to Adversary.IsPPT and requires ideal-side Computational.ExecCap. \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers, not \
    non-uniform advice. Exact zero-advantage simulation is not claimed for n ≥ 2 or for Cset = ∅ \
    at n ≥ 1. Boundary checks (n = 0, n = 1 at Finset.univ and t = 0, n = 3 threshold sharpness, \
    assumption-free efficiency, and full-corruption call-free bound, wIn/wOut sensitivity, \
    conditional n = 3 single compilation, and the #10521 echo-doubling separation) appear only as \
    inline private examples. authGMWOfEUFCMARealNetPort, \
    maliciousGMWCircuitFamilyOfEUFCMARealNetPort, \
    maliciousGMWCircuitFamilyOfEUFCMAThresholdSource, authGMWEufCmaErr, and authGMWOfBCBitOTErr \
    are noncomputable."

end
