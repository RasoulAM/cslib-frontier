/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfEUFCMA

/-!
# Collected results: multi-round reactive SFE from EUF-CMA signatures and bit OT

Independent-formulation registry entries for the terminal public theorems of
`reactiveSFEProtocolOfEUFCMA` in this library's static-corruption word-port UC model: concrete
two-forger EUF-CMA advantage bounds, execution-capped uniform strict-PPT witness, emulation, and
existential polynomial-time transition compilation theorems (synchronous-barrier intermediate step),
and efficiency/execution-cap certificates (without EUF-CMA). Background literature cited in the
defining module is Boneh–Shoup (2023), Brassard–Crépeau–Robert (1987), Canetti (2020),
Dolev–Strong (1983), Goldreich–Micali–Wigderson (1987), and Goldwasser–Micali–Rivest (1988); these
entries claim no historical novelty or external source-endpoint coverage.
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-reactive-sfe-of-euf-cma-concrete" where
  title := "Synchronous-barrier intermediate step: concrete two-forger EUF-CMA advantage bounds \
    for multi-round reactive n-party SFE over local fMultiSyncNet and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add,
    advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage). Background citations in the defining module: \
    BonehShoup2023, BrassardCrepeauRobert1987, Canetti2020, DolevStrong1983, \
    GoldreichMicaliWigderson1987, and GoldwasserMicaliRivest1988. Holds for every \
    WordSignatureScheme S (bundling strict-PPT key generation and signing, deterministic \
    polynomial-time verification, and perfect completeness on arbitrary List Bool messages), \
    every n and t : ℕ (including n = 0; no [NeZero n]), every ReactiveSFEParams cfg, every \
    (possibly non-uniform) ReactiveSFECircuitFamily n cfg C, every deterministic transition \
    F : ℕ × List Bool → List Bool whose padded output bits at κ agree with (C κ).eval \
    Boolean.interpretation (specialized to fReactiveSFECircuitFamily via \
    reactiveSFECircuitFamily_eval_eq), every static corruption set Cset : Finset (Fin n) with \
    Cset.card ≤ t ∨ Cset = Finset.univ, every unbounded adversary A and environment Z, every \
    security parameter κ : ℕ, and every fixed auxiliary word z : List Bool, without assuming \
    S.EUFCMA or efficiency/uniformity bounds on A, Z, cfg, C, or F. reactiveSFEProtocolOfEUFCMA \
    composes reactiveSFEHybrid with authGMWWordProtocolOfEUFCMA at capacity \
    reactiveSFECap n cfg C. Its only remaining ideal subroutines are local (non-global): local \
    bidirectional 1-out-of-2 bit OT fot Bool (nested dynamic-SID sessions per unordered pair, no \
    OT reversal) and two separate local instances of fMultiSyncNet (opaque-packet multi-session \
    synchronous authenticated-round channel with per-session round-0 first-write-wins, \
    rogue-key-capable PKI, t + 1 rounds, independent honest n-party key tables with no joint-state \
    merging, and constant 1-bit payload caps multiBCBitMsgCap and multiHComBCMsgCap enforced at \
    the honest boundary of multiSyncSigHybrid). No fMultiBCWord, shared broadcast transcript, \
    fMultiSyncSigWord, fMultiHComWord, fHComMulWord, fHComAndWord, fHCom2Word, or fMulOTWord \
    remains. Authenticated point-to-point channels in the pairwise subprotocols are modeled \
    inline, and the three monolithic synchronous barriers AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and MultiHComNetQ.abort remain. The simulator reactiveSFESimOfEUFCMA is \
    computable, straight-line, and fixed before F, A, Cset, Z, and z. \
    (1) advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add bounds the advantage against \
    (fReactiveSFE n cfg F).toProtocol with compSim (reactiveSFESimOfEUFCMA S n t cfg C) A by \
    authGMWEufCmaErr (sum of two explicit multiSyncSigForger S.eufCmaGame success probabilities, \
    each scaled by n - Cset.card, vanishing at Cset = Finset.univ) plus the remaining advantage of \
    authGMWWordProtocolOfBCBitOT against fAuthGMWWord on the absorbed environment \
    absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z) with adversary \
    hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t (reactiveSFECap n cfg C)), with no query \
    bound. (2) advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma replaces that remaining gap by \
    authGMWOfBCBitOTErr n (reactiveSFECap n cfg C) κ \
    (2 * ((reactiveSFEHybridBudget n cfg C κ + 1) * q)) whenever absorbAdversary Cset A Z κ z \
    satisfies ProbOracleComp.IsQueryBounded with bound q (external calls only, private coins \
    uncharged; equals 0 at q = 0 and 2 * q when cfg.maxRounds κ = 0). These are pointwise forger \
    bounds, not Computational.ConcreteEmulates statements, and attach no explicit finite-control \
    runtime bounds to the two forgers. Exact zero-advantage simulation for n ≤ 1 at \
    Cset = Finset.univ is checked only as an inline private example."

register_result "uc-reactive-sfe-of-euf-cma-emulation" where
  title := "Synchronous-barrier intermediate step: execution-capped UC emulation of multi-round \
    reactive polynomial-time n-party SFE from EUF-CMA signatures, local fMultiSyncNet, and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma,
    reactiveSFEOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma,
    reactiveSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma,
    exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's constant-party, \
    single-session, static-corruption, pull-based, monolithic-state, uniform strict-PPT word-port \
    UC model. Background citations in the defining module: BonehShoup2023 (Attack Game 13.1 and \
    Definition 13.2, pp. 529–530, for WordSignatureScheme.EUFCMA), BrassardCrepeauRobert1987, \
    Canetti2020, DolevStrong1983, GoldreichMicaliWigderson1987, and GoldwasserMicaliRivest1988. \
    Assumes a WordSignatureScheme S satisfying S.EUFCMA (standard unrestricted-message EUF-CMA \
    against uniform strict oracle-PPT forgers), fixed n ≥ 1 ([NeZero n]) and t : ℕ (not uniform in \
    n or t), and unary-to-unary polynomial-time cfg.maxRounds, cfg.wState, and cfg.wIn. For any \
    ReactiveSFECircuitFamily n cfg C with ComputableInPolyTime (fun κ => (C κ).code) encUnary \
    Boolean.encCode (no separate wOut premise) computing the padded output bits of a deterministic \
    transition F : ℕ × List Bool → List Bool, proves: (1) explicit Computational.Witness pairing \
    every eligible A with compSim (reactiveSFESimOfEUFCMA S n t cfg C) A (where \
    reactiveSFESimOfEUFCMA is fixed before F, ctl, A, Cset, Z, and the sampler); (2) direct \
    Computational.Witness pairing dummyAdversary with reactiveSFESimOfEUFCMA (using interface \
    lemma reactiveSFEOfEUFCMAThresholdSource_eligible_dummy, no SteadyAdversaryAdmissible \
    premise); and (3) profile-restricted Computational.EmulatesOn of \
    (fReactiveSFE n cfg F).toProtocol into Computational.Profile.execCut (admitting only tests \
    whose untruncated ideal execution satisfies Computational.ExecCap). (4) \
    exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma additionally assumes \
    unary-to-unary polynomial-time cfg.wOut and ComputableInPolyTime F (encProd encUnary encBits) \
    encBits, and compiles (via exists_reactiveSFECircuitFamily) a uniform C quantified before ctl, \
    A, Cset, Z, and the sampler that computes F's padded output bits and yields protocol strict \
    PPT, the direct dummy witness, and for every control port ctl, EmulatesOn, the explicit \
    compSim witness for every eligible A, and closed strict-PPT real and ideal output laws on \
    every admitted test. The source profile reactiveSFEOfEUFCMAThresholdSource n t ctl restricts \
    to strict-PPT SteadyAdversaryAdmissible adversaries (#5293), strict-PPT environments \
    satisfying HasPolyRequestCost over every reply sequence (#10521), and static corruption sets \
    with Cset.card ≤ t ∨ Cset = Finset.univ (t = n - 1 covers all corruption sets). \
    Indistinguishability is Computational.Close (uniform strict-PPT auxiliary-input samplers, not \
    non-uniform advice). Exact remaining local hybrids: local bidirectional fot Bool and two \
    separate local fMultiSyncNet instances (per-session round-0 rogue-key-capable PKI, independent \
    honest keys, no joint-state merging; no fMultiBCWord, fMultiSyncSigWord, or fHCom2Word \
    remains). Model boundaries and non-claims: monolithic synchronous barriers \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and MultiHComNetQ.abort remain; inline \
    authenticated point-to-point channels remain; fReactiveSFE has deterministic transitions and \
    corruption-gated abort (no-op when Cset = ∅); no O(n²) communication bound is claimed; and \
    neither Computational.Realizes, nor Computational.BoundedEmulation, nor \
    Computational.ConcreteEmulates, nor randomized transitions, nor adaptive corruption, nor \
    equivalence with interactive Turing machine UC (Canetti2020) is proved. Non-vacuity, threshold \
    (n = 3, t = 1 and t = 2), echo-doubling (#10521, reusing \
    DynamicMultiSessionExecCut.Separations), and stateful-transition (w.reverse) checks appear \
    only as inline private examples in the defining module."

register_result "uc-reactive-sfe-of-euf-cma-ppt" where
  title := "Synchronous-barrier intermediate step: strict-PPT certificates, real execution cap, \
    and closed execution output laws for signature-based multi-round reactive SFE (without EUF-CMA)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    reactiveSFEProtocolOfEUFCMA_isPPT,
    reactiveSFESimOfEUFCMA_isPPT,
    execCap_reactiveSFEProtocolOfEUFCMA_of_cost,
    isPPT_real_exec_reactiveSFEOfEUFCMA_of_cost,
    isPPT_ideal_exec_reactiveSFEOfEUFCMA_of_cost
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's uniform strict-PPT word-port \
    UC model. For every WordSignatureScheme S (using its bundled strict-PPT key generation and \
    signing and deterministic polynomial-time verification, without assuming S.EUFCMA), fixed \
    n ≥ 1 ([NeZero n]) and t : ℕ (not uniform in n or t), unary-to-unary polynomial-time \
    cfg.maxRounds, cfg.wState, and cfg.wIn, and ReactiveSFECircuitFamily n cfg C with \
    ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode (no separate wOut \
    premise): (1) reactiveSFEProtocolOfEUFCMA_isPPT and reactiveSFESimOfEUFCMA_isPPT certify \
    uniform strict PPT of the computable protocol and its computable straight-line simulator; \
    (2) for any control port ctl, adversary A satisfying A.IsPPT and AdversaryRequestCostBounded \
    (without SteadyAdversaryAdmissible), arbitrary static corruption set Cset : Finset (Fin n) (no \
    Cset.card ≤ t threshold), and environment Z satisfying HasPolyRequestCost (without Z.IsPPT), \
    execCap_reactiveSFEProtocolOfEUFCMA_of_cost proves real-side Computational.ExecCap; and \
    (3) additionally assuming Z.IsPPT (and, for the ideal law, pointwise circuit correctness \
    hCeval against F, with no separate F computability premise), \
    isPPT_real_exec_reactiveSFEOfEUFCMA_of_cost and isPPT_ideal_exec_reactiveSFEOfEUFCMA_of_cost \
    prove IsPPT encBool for the untruncated real execution (with A) and untruncated ideal \
    execution of (fReactiveSFE n cfg F).toProtocol (with compSim \
    (reactiveSFESimOfEUFCMA S n t cfg C) A). These five theorems establish efficiency and \
    execution-cap bounds only, not security; they rely on the explicit request-cost bounds on A \
    and Z (#10521), leave the local fot Bool and two local fMultiSyncNet hybrids in place (no \
    fHCom2Word, fMultiBCWord, or fMultiSyncSigWord), and do not remove the monolithic synchronous \
    barriers AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and MultiHComNetQ.abort. Neither \
    Computational.Realizes nor equivalence with interactive Turing machine UC (Canetti2020) is \
    claimed."

end
