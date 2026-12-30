/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFEBCBitOT

/-!
# Collected results: polynomial-time secure evaluation over explicit broadcast and bit OT
-/

register_result "uc-polytime-sfe-bc-bitot" where
  title := "Synchronous-barrier intermediate step: uniform deterministic static-corruption \
    SFE emulation over local broadcast and bit OT (profile-restricted)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.exists_maliciousGMWOfBCBitOT_emulatesOn_fsfePolyTime_of_syncBarrier
  ]
  review := .recorded
  scope := "Original intermediate library composition (original := true, sources := []). \
    Lifts the threshold-free uniform circuit-family protocol \
    maliciousGMWCircuitFamilyProtocolOfBCBitOT directly to arbitrary deterministic \
    polynomial-time multiparty functions fsfePolyTime n wIn wOut F (unary-computable widths \
    wIn, wOut allowed to grow with kappa), compiling F once via \
    exists_circuitFamily_eval_exec_eq_fsfePolyTime before choosing the control port, adversary, \
    corruption set, environment, or sampler. \
    For fixed n >= 1 ([NeZero n]), establishes uniform polynomial-time circuit codes and exact \
    output correctness of C (padded/truncated to n * wOut kappa), uniform strict PPT for both the \
    protocol and maliciousGMWCircuitFamilySimOfBCBitOT, negligibility of authGMWOfBCBitOTErr at \
    gmwCircuitFamilyCap and maliciousGMWCircuitFamilyComposeCalls under every polynomially \
    bounded call schedule, a direct dummyAdversary Computational.Witness into \
    Computational.Profile.execCut of fsfePolyTime, asymptotic Computational.EmulatesOn in both \
    maliciousGMWCircuitFamilyOfBCBitOTSource and maliciousGMWCircuitFamilyOfBCBitOTExecCutSource, \
    external-call-indexed Computational.ConcreteWitness bounds into both the uncapped \
    maliciousGMWCircuitFamilyCallTarget and the Computational.Profile.execCut call-indexed target \
    of fsfePolyTime, and steadiness-free uniform strict-PPT untruncated real and ideal output \
    laws for strict-PPT AdversaryRequestCostBounded adversaries and strict-PPT HasPolyRequestCost \
    environments. \
    All four source profiles restrict general adversaries to SteadyAdversaryAdmissible \
    (dummyAdversary is eligible and receives a direct witness without that premise, whereas the \
    untruncated output laws are steadiness-free). When Cset is not downward closed, the uncapped \
    asymptotic source profile maliciousGMWCircuitFamilyOfBCBitOTSource requires a z-uniform \
    polynomial external-call bound (ProbOracleComp.IsQueryBounded on absorbAdversary Cset A Z, \
    private coins uncharged), and both call-indexed source profiles \
    (maliciousGMWCircuitFamilyOfBCBitOTCallSource and \
    maliciousGMWCircuitFamilyOfBCBitOTExecCutCallSource) enforce a q-bound over the sampler's \
    support. The execution-capped asymptotic source profile \
    maliciousGMWCircuitFamilyOfBCBitOTExecCutSource instead requires HasPolyRequestCost (total \
    request cost over all reply sequences, with no separate call-bound clause). \
    Computational.Close quantifies over uniform strict-PPT auxiliary-input samplers rather than \
    non-uniform advice. \
    (Exact ProbComp.eval equality for n <= 1 and call-free bounds for empty_or_univ corruption \
    sets follow from MaliciousGMWCircuitFamilyOfBCBitOT and PolyTimeSFE and are exercised inline \
    as private examples, alongside a call-indexed witness on the non-downward-closed set {1} from \
    the headline theorem, rather than re-exported as separate theorems; exact simulation is not \
    claimed for n >= 2.) \
    Model boundary: constant-party, single-session, static-corruption, pull-based, \
    monolithic-state, uniform strict-PPT word-port UC model with zero computational hardness \
    assumptions; retains synchronous AuthGMWNetQ.finalizeWire, Finset.Nonempty-gated \
    AuthGMWNetQ.abort, and slot-1 MultiHComNetQ.abort barriers, two separate local instances of \
    fMultiBCWord (1-bit payload caps), local bidirectional fot Bool in nested dynamic-SID \
    sessions, inline authenticated channels, and adversary-supplied challenge bit lists. \
    Does not prove Computational.Realizes, Computational.BoundedEmulation, a \
    point-to-point-channel or OT-only realization, or ITM UC [Canetti2020]."
