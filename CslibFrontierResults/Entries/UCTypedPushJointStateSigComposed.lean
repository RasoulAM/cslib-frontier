/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) lift of plain-model joint-state signatures
-/

register_result "uc-typedpush-joint-state-sig-composed" where
  title := "Embedded UC.TypedPush pull-bridge lift of plain-model joint-state signatures under \
    EUF-CMA, with exact simulator query budgets, concrete joint-state composition, and \
    Profile.execCut closeness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlainDummySim_isExtQueryBounded_iff,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlainDummySim_isBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlainProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_jucSigPlain_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isExtQueryBounded_compSim_jucSigPlainDummySim,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_jucSigPlain_typedPush_eq_of_mem,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_typedPush_advantage_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_compose_toJoint_typedPush_advantage_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_execCut_dummy_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_execCut_typedPush_close,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_execCut_typedPush_concrete,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_exec_jucSigPlain_typedPush_of_cost
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) lifting JointStateSignature.Composed (jucSigPlainProtocol m S, i.e. m signature \
    sessions over one copy of sigProtocol S, against fsig.multiSession (Fin m)) to typed-push \
    runs. Statements concern the embedded pull bridge ucTypedPushSystem only (ucProtoComp, \
    ucAdvComp, ucEnvComp), not native push components, with two parties (signer 0, verifier 1), a \
    fixed session count m, static corruption shared by all sessions, and adversary-scheduled \
    exchanges; no equivalence with interactive Turing machine UC (CanettiRabin2003, Canetti2020) \
    is claimed. Covers: (1) the exact external-query budget jucSigSimBudget m C of \
    jucSigPlainDummySim m S (0 if m = 0, 1 if the signer is corrupted, 2 otherwise) and sampling- \
    call budgets given per-call bounds on S.keyGen and S.sign; (2) for every scheme S, exact \
    equality of runs when 0 in C, an advantage bound by the EUF-CMA success of the explicit \
    forger ucForger for every C, and the same bound when one shared jucSigPlainProtocol m S \
    replaces m independent copies of fsig in an arbitrary m-session hybrid; (3) under S.EUFCMA, \
    Computational.Close for jucSigPlainExecCutSource tests carried into jucSigExecCutTarget, a \
    RuntimeBudget version without S.EUFCMA, and strict-PPT output laws obtained by equality of \
    output laws rather than by running the scheduler on a Turing machine. External-query bounds \
    on Z and A and separate real and ideal fuels are explicit hypotheses. For 0 in C the key pair \
    stays sealed in sigResource S (a corrupted signer neither learns sk nor chooses pk). The \
    composition theorem is a concrete reduction with no running-time bound on the forger, not an \
    asymptotic emulation statement."

register_result "uc-typedpush-joint-state-sig-composed-converse" where
  title := "Necessity of session-tagged unforgeability for typed-push plain-model joint-state \
    signatures, and fuel thresholds of the ideal run"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_typedPush_advantage_jucPlainForgerEnv_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eufCmaOnTagged_of_jucSigPlain_typedPush_dummy,
    Cslib.Crypto.Protocols.UC.TypedPush.not_jucSigPlain_typedPush_indistinguishableWithin_dyadic,
    Cslib.Crypto.Protocols.UC.TypedPush.jucSigPlain_typedPush_ideal_fuel_threshold,
    Cslib.Crypto.Protocols.UC.TypedPush.not_jucSigPlain_typedPush_indistinguishableWithin_of_lt_fuel
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed). Statements concern the embedded pull bridge ucTypedPushSystem only (ucProtoComp, \
    ucAdvComp, ucEnvComp), not native push components, with two parties (signer 0, verifier 1), a \
    fixed session count m, static corruption shared by all sessions, and adversary-scheduled \
    exchanges; no equivalence with interactive Turing machine UC (CanettiRabin2003, Canetti2020) \
    is claimed. Covers: (1) at C = empty, the advantage of jucPlainForgerEnv equals the EUF-CMA \
    success of tagForger j forger, against every simulator and every ideal fuel, given a query \
    bound on the forger and sufficient real fuel; hence closeness on these environments makes \
    every oracle-PPT session-j forger negligible, and the scheme dyadicBrokenSig S b num admits \
    no error below min(2^b, num) / 2^b. The necessity statement covers only forgers whose signing \
    queries and forgery carry the tag of one session j, not untagged or cross-session \
    unforgeability. (2) Exact ideal fuel thresholds on repeated probes: ucPullBridgeFuel bZ 0 = 2 \
    * bZ + 1 on tickKeyGen and ucPullBridgeFuel bZ 1 = 4 * bZ + 1 on party-routed queries; under- \
    fueling one side while the other finishes refutes every ucWithinCalls bound below 1. These \
    separations are scheduler timeouts, not attacks. For m > 0 and 0 not in C the ideal fuel \
    ucPullBridgeFuel bZ 2 is sufficient and not claimed minimal."
