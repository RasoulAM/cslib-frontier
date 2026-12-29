/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfEUFCMA

/-!
# Collected results: circuit-family malicious GMW from EUF-CMA signatures and bit OT

Independent-formulation registry entries for all terminal public theorems of
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` in this library's static-corruption word-port UC model:
concrete two-forger advantage bounds, execution-capped uniform strict-PPT witness and emulation
theorems, and efficiency certificates (without EUF-CMA). Background literature cited in the
defining module is Dolev–Strong (1983), Goldwasser–Micali–Rivest (1988), and Canetti (2020); these
entries claim no historical novelty or external source-endpoint coverage.
-/

section
open Cslib.Crypto.Protocols.UC

register_result "uc-malicious-gmw-circuit-family-of-euf-cma-concrete" where
  title := "Concrete two-forger EUF-CMA advantage bounds for n-party circuit-family malicious GMW \
    over signature-based broadcast and bit OT"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add,
    advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage). The defining module cites DolevStrong1983, \
    GoldwasserMicaliRivest1988, and Canetti2020 as background context only. Holds for every \
    WordSignatureScheme S (bundling strict-PPT key generation and signing, deterministic \
    polynomial-time verification, and perfect completeness on arbitrary List Bool messages), \
    every n and t : ℕ (no [NeZero n]), every static corruption set D : Finset (Fin n) with \
    D.card ≤ t ∨ D = Finset.univ, every wIn wOut : ℕ → ℕ, every Boolean circuit family C of input \
    width n * wIn κ and output width n * wOut κ, every unbounded adversary A and unbounded \
    environment Z, every security parameter κ : ℕ, and every fixed auxiliary word z : List Bool, \
    without assuming S.EUFCMA or efficiency/uniformity bounds on A, Z, wIn, wOut, or C. Both ideal \
    broadcasts fMultiBCWord of maliciousGMWCircuitFamilyProtocolOfBCBitOT are replaced by separate \
    instances of DolevStrong.multiDSWordProtocolOfEUFCMA over the synchronous network with \
    per-session round-0 key registration, leaving local ideal bit OT fot Bool (and neither \
    fMultiBCWord nor fMultiSyncSigWord). The two broadcast instances use independent honest keys \
    (no joint-state merging across them), and the synchronous barriers AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and MultiHComNetQ.abort remain. The error term authGMWEufCmaErr sums two \
    broadcastEufCmaErr terms (the authenticated-layer and commitment-layer broadcast slots), each \
    equal to (n - D.card) (i.e. n - |D|, the number of honest parties, vanishing at \
    D = Finset.univ) times the S.eufCmaGame success probability of an explicit multiSyncSigForger \
    (round parameter t + 1, constant auxiliary-input sampler fun _ => pure z). \
    (1) advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add bounds the advantage of \
    maliciousGMWCircuitFamilyProtocolOfEUFCMA against \
    (fsfeCircuitFamily n wIn wOut C).toProtocol with straight-line simulator compSim \
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A (where \
    maliciousGMWCircuitFamilySimOfEUFCMA is fixed as an ExecAdversary before A, D, Z, and z) by \
    authGMWEufCmaErr (at gmwCircuitFamilyCap n wIn wOut C on the absorbed outer hybrid and \
    adversary) plus the remaining advantage of maliciousGMWCircuitFamilyProtocolOfBCBitOT against \
    (fsfeCircuitFamily n wIn wOut C).toProtocol for B := compSim \
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A and simulator compSim \
    (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) B, with no query bound. \
    (2) advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma replaces that remaining \
    ideal-broadcast gap by authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ \
    (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ (2 * q)) whenever \
    absorbAdversary D A Z κ z satisfies ProbOracleComp.IsQueryBounded with bound q (external \
    calls of A and Z alone, private coins uncharged; the factor of 2 discharges the broadcast \
    simulator's overhead of at most two external calls per activation). \
    These are pointwise forger bounds, not Computational.ConcreteEmulates statements, and attach \
    no explicit finite-control runtime bounds to the two forgers. Exact zero-advantage simulation \
    at n = 1, D = Finset.univ is checked only as an inline private example in the defining \
    module and is not an exported theorem."

register_result "uc-malicious-gmw-circuit-family-of-euf-cma-emulation" where
  title := "Execution-capped uniform strict-PPT UC emulation of circuit-family SFE by n-party \
    malicious GMW from EUF-CMA signatures and bit OT (with synchronous barriers)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma,
    maliciousGMWCircuitFamilyOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's static-corruption, uniform \
    strict-PPT word-port UC model. Background context in the defining module: DolevStrong1983, \
    GoldwasserMicaliRivest1988, and Canetti2020. For any WordSignatureScheme S satisfying \
    S.EUFCMA (standard unrestricted-message EUF-CMA against uniform strict oracle-PPT forgers), \
    fixed n ≥ 1 ([NeZero n]) and t : ℕ, input width wIn with ComputableInPolyTime wIn encUnary \
    encUnary, Boolean circuit family C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) \
    (n * wOut κ) with ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode (no \
    separate computability premise on wOut), and control port ctl : WordPort Q R, proves \
    Computational.Witness (with the explicit straight-line composed simulator compSim \
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A, where \
    maliciousGMWCircuitFamilySimOfEUFCMA is fixed as an ExecAdversary before A, D, Z, and the \
    auxiliary-input sampler) and Computational.EmulatesOn (quantifying the simulator after A) for \
    maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C emulating \
    (fsfeCircuitFamily n wIn wOut C).toProtocol over local ideal bit OT fot Bool and a \
    synchronous network with per-session round-0 key registration, with independent honest keys \
    for the two Dolev–Strong broadcast instances (no joint-state merging). The source profile \
    maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl restricts to strict-PPT \
    SteadyAdversaryAdmissible adversaries (#5293), strict-PPT environments satisfying \
    HasPolyRequestCost over every reply sequence (#10521), and static corruption sets \
    D : Finset (Fin n) with D.card ≤ t ∨ D = Finset.univ; indistinguishability is \
    Computational.Close (negligible advantage for every uniform strict-PPT auxiliary-input \
    sampler). Both theorems target maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl (built \
    via Computational.Profile.execCut), admitting only tests whose untruncated ideal execution \
    satisfies Computational.ExecCap. Model boundaries: the synchronous barriers \
    AuthGMWNetQ.finalizeWire, AuthGMWNetQ.abort, and MultiHComNetQ.abort remain (recorded by \
    _of_syncBarrier); n and t are fixed (not uniform in n or t); corruption is static; and \
    neither Computational.Realizes, nor Computational.BoundedEmulation, nor \
    Computational.ConcreteEmulates, nor equivalence with interactive Turing machine UC \
    (Canetti2020) is proved. Positive (n = 3, t = 1) and negative (two-call reply-echoing \
    environment violating HasPolyRequestCost, and two-of-three corruption exceeding t = 1) \
    boundary checks appear only as inline private examples in the defining module."

register_result "uc-malicious-gmw-circuit-family-of-euf-cma-ppt" where
  title := "Strict-PPT certificates, real execution cap, and closed execution output laws for \
    signature-based circuit-family malicious GMW (without EUF-CMA)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT,
    maliciousGMWCircuitFamilySimOfEUFCMA_isPPT,
    execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []; no claim of historical \
    novelty or external source-endpoint coverage) in this library's uniform strict-PPT word-port \
    UC model. Background context in the defining module: DolevStrong1983, \
    GoldwasserMicaliRivest1988, and Canetti2020. For every WordSignatureScheme S (using its \
    bundled strict-PPT key generation and signing and deterministic polynomial-time \
    verification, without assuming S.EUFCMA), fixed n ≥ 1 ([NeZero n]) and t : ℕ (not uniform in \
    n or t), input width wIn with ComputableInPolyTime wIn encUnary encUnary, and Boolean circuit \
    family C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ) with \
    ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode: \
    (1) maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT and \
    maliciousGMWCircuitFamilySimOfEUFCMA_isPPT certify uniform strict PPT of the protocol and \
    its straight-line simulator (the two underlying broadcast layers use constant 1-bit payload \
    caps multiBCBitMsgCap and multiHComBCMsgCap); \
    (2) for any control port ctl : WordPort Q R, strict-PPT adversary A satisfying \
    AdversaryRequestCostBounded (without SteadyAdversaryAdmissible), arbitrary static corruption \
    set D : Finset (Fin n) (no D.card ≤ t threshold), and environment Z satisfying \
    HasPolyRequestCost (without Z.IsPPT), \
    execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost proves Computational.ExecCap for \
    the real execution; and \
    (3) additionally assuming Z.IsPPT (sfeFamilyPartyPort n) ctl, \
    isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost and \
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost prove IsPPT encBool for the \
    untruncated real execution (with A) and untruncated ideal execution of \
    (fsfeCircuitFamily n wIn wOut C).toProtocol (with compSim \
    (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) A). \
    These five theorems establish efficiency and execution-cap bounds only, not security; the \
    execution-cap and closed-execution theorems rely on the explicit request-cost bounds on A and \
    Z (#10521), and none of them remove the synchronous barriers AuthGMWNetQ.finalizeWire, \
    AuthGMWNetQ.abort, and MultiHComNetQ.abort."

end
