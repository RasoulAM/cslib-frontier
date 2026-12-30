/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.JointStateExecCut

/-!
# Collected results: execution-capped computational joint-state UC composition
-/

register_result "uc-joint-state-execcut-composition" where
  title := "Execution-capped computational joint-state UC composition and reply-cap separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.protocolCap_multiSessionProtocol_iff,
    Cslib.Crypto.Protocols.UC.protocolCap_composeMulti_of_replyBounded,
    Cslib.Crypto.Protocols.UC.protocolCap_compose_toJoint_multiSession_iff,
    Cslib.Crypto.Protocols.UC.emulatesOn_execCut_toJoint_multiSession,
    Cslib.Crypto.Protocols.UC.emulatesOn_execCut_compose_toJoint_of_replyBounded,
    Cslib.Crypto.Protocols.UC.concreteWitness_execCut_compose_toJoint_pptBudget,
    Cslib.Crypto.Protocols.UC.concreteWitness_execCut_compose_toJoint_runtime_of_calls,
    Cslib.Crypto.Protocols.UC.isPPT_exec_compose_toJoint_multiSession_of_execCut,
    Cslib.Crypto.Protocols.UC.juc_echoDoubling_execCut_separation,
    Cslib.Crypto.Protocols.UC.juc_nonReplyBounded_protocolCap_separation
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n ≥ 1), static-corruption, pull-only, untagged-output, uniform strict-PPT \
    word-port UC model. References CanettiRabin2003, Canetti2020, and BonehShoup2023 in the module \
    docstring as background context only; no equivalence with interactive Turing machine UC or \
    external endpoint coverage is claimed, and dynamic session creation, adaptive corruptions, and \
    push-model adversary notifications are out of scope. \
    Covers: (1) protocolCap_multiSessionProtocol_iff — exact Computational.ProtocolCap invariance \
    between F.multiSessionProtocol SSID and (F.multiSession SSID).toProtocol for any n : ℕ and any \
    SSID with DecidableEq; \
    (2) protocolCap_composeMulti_of_replyBounded — unconditional Computational.ProtocolCap for \
    composeMulti ρ F.toProtocol from global Machine.IsReplyBounded on ρ and F.toProtocol, for \
    every fixed session count m : ℕ (including m = 0); \
    (3) protocolCap_compose_toJoint_multiSession_iff and emulatesOn_execCut_toJoint_multiSession — \
    for fixed m ≥ 1, exact ProtocolCap equivalence and matched Computational.Profile.execCut \
    relabelling from compose ρ.toJoint (F.multiSession (Fin m)).toProtocol to \
    composeMulti ρ F.toProtocol via the exposed stateless relay jointDemuxRelay, with no \
    hypotheses on ρ or F; \
    (4) emulatesOn_execCut_compose_toJoint_of_replyBounded, \
    concreteWitness_execCut_compose_toJoint_pptBudget, and \
    concreteWitness_execCut_compose_toJoint_runtime_of_calls — for fixed m ≥ 1, asymptotic and \
    factor-1 (no multiplicative m loss) concrete PPTEnvBudget and RuntimeBudget Profile.execCut \
    joint-state composition from a dummy-adversary witness or ucWithinCalls realization, assuming \
    AdversaryRequestCostBounded and Adversary.IsPPT on the outer adversary, Adversary.IsPPT and \
    global Machine.IsReplyBounded on the dummy simulator, and global Machine.IsReplyBounded on ρ \
    and F.toProtocol (plus ρ.IsPPT, polynomial-time party-index decoding, and ρHat reply-bounded \
    for the asymptotic and PPTEnvBudget theorems, outer-adversary Machine.IsReplyBounded for \
    PPTEnvBudget, and call bounds on ρ and A plus ExecReplyBoundedOn bounds on both endpoints — \
    with no call bound on the dummy simulator — for RuntimeBudget); \
    (5) isPPT_exec_compose_toJoint_multiSession_of_execCut — untruncated closed strict-PPT output \
    laws (IsPPT encBool) on both endpoints from Computational.ExecCap, a steady-growth \
    PPTCertificate and request-cost budget on ρ, and F.IsPPT, without requiring a global reply \
    bound on F; and \
    (6) juc_echoDoubling_execCut_separation and juc_nonReplyBounded_protocolCap_separation — for \
    all m, n ≥ 1 and every corruption set C, witnesses passing uncapped Computational.Profile.all \
    while refuting AdversaryCap/Profile.execCut (for arbitrary ρ and F) and \
    Machine.IsReplyBounded/ProtocolCap (for a strict-PPT echoing F) on both endpoints."
