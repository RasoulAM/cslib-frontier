/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.JointStateExecCut

/-!
# Collected results: execution-capped joint-state UC composition for `SyncSig`
-/

register_result "uc-joint-state-execcut-syncsig" where
  title := "Execution-capped fixed-m joint-state UC composition for shared-key SyncSig under \
    EUF-CMA in the static-corruption pull-only word-port model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.execCap_jucMultiSyncSigHybrid_of_cost,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSigCompose_execCut_admissible_witness,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSigCompose_emulatesOn_execCut_admissible,
    Cslib.Crypto.Protocols.UC.isPPT_exec_jucMultiSyncSigCompose_of_cost,
    Cslib.Crypto.Protocols.UC.advantage_jucMultiSyncSigCompose_le_eufCma,
    Cslib.Crypto.Protocols.UC.isOraclePPT_jucMultiSyncSigComposeCutForger,
    Cslib.Crypto.Protocols.UC.eval_exec_jucMultiSyncSigCompose_of_empty,
    Cslib.Crypto.Protocols.UC.eval_exec_jucMultiSyncSigCompose_of_univ,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSigCompose_trivialC_concreteEmulates_ppt,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSigCompose_trivialC_concreteEmulates_runtime,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_fMultiSyncSigWord,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_multiSessionProtocol_fSyncSigWord,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_multiSessionProtocol_fMultiSyncSigWord,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_multiSyncSigProtocol,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_jucMultiSyncSigProtocol,
    Cslib.Crypto.Protocols.UC.not_isReplyBounded_multiSyncSigSim
  ]
  review := .recorded
  scope := "Independent instantiation (original := true, sources := []) in this library's \
    fixed-session (m ≥ 1), fixed-party (n ≥ 1), fixed-round (rounds : ℕ), static-corruption \
    (C : Finset (Fin n)), pull-only, untagged-output, uniform strict-PPT word-port UC model over \
    the shared fMultiSyncNet hybrid (per-session round-0 rogue-key-capable PKI). References \
    CanettiRabin2003 and Canetti2020 only as background context; no equivalence with interactive \
    Turing machine JUC, interactive Turing machine UC, Computational.Realizes, or \
    Computational.BoundedEmulation is claimed, and dynamic session creation, adaptive corruptions, \
    push-model notifications, and adversary-budgeted ConcreteProfile.ofFullRuntime are out of \
    scope. \
    Covers: (1) jucMultiSyncSigProtocol — packs Fin m × {sid < cap κ} onto {sid < m * cap κ} over \
    a single shared-key multiSyncSigProtocol instance and realizes \
    (fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m) and composed \
    composeMulti ρ (fMultiSyncSigWord n rounds cap msgCap).toProtocol at \
    Computational.Profile.execCut for every SteadyMultiHybrid parent ρ under \
    WordSignatureScheme.EUFCMA, restricting outer adversaries to SteadyAdversaryAdmissible and \
    environments to HasPolyRequestCost (while ProtocolCap, ExecCap, closed IsPPT encBool output \
    laws via isPPT_exec_of_cost and isPPT_exec_compose_toJoint_multiSession_of_execCut, concrete \
    (n - C.card)-loss EUF-CMA advantage with no multiplicative m or cap loss, and exact 0-error \
    endpoints at C = ∅ and C = Finset.univ require neither S.EUFCMA nor \
    SteadyAdversaryAdmissible); plus zero-error ConcreteEmulates over ConcreteProfile.ofPPTBudget \
    and ConcreteProfile.ofRuntime when C = ∅ ∨ C = Finset.univ; \
    (2) sharp universal-state ¬ Machine.IsReplyBounded obstructions for fMultiSyncSigWord, \
    fSyncSigWord.multiSessionProtocol, fMultiSyncSigWord.multiSessionProtocol, \
    multiSyncSigProtocol, jucMultiSyncSigProtocol, and multiSyncSigSim (explaining why \
    emulatesOn_execCut_compose_toJoint_of_replyBounded and \
    concreteWitness_execCut_compose_toJoint_{pptBudget,runtime_of_calls} do not apply verbatim)."

register_result "uc-joint-state-execcut-syncsig-subroutine" where
  title := "Standalone fixed-m shared-key SyncSig subroutine realization at Profile.execCut under \
    EUF-CMA in the static-corruption pull-only word-port model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.jucMultiSyncSig_execCut_dummy_witness,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSig_execCut_admissible_witness,
    Cslib.Crypto.Protocols.UC.jucMultiSyncSig_emulatesOn_execCut_admissible,
    Cslib.Crypto.Protocols.UC.advantage_jucMultiSyncSig_le_eufCma,
    Cslib.Crypto.Protocols.UC.isOraclePPT_jucMultiSyncSigCutForger
  ]
  review := .recorded
  scope := "Standalone subroutine layer (original := true, sources := []) in the same fixed-m \
    (m ≥ 1), fixed-party (n ≥ 1), fixed-round (rounds : ℕ), static-corruption, pull-only \
    word-port UC model over fMultiSyncNet. Packs Fin m × {sid < cap κ} onto {sid < m * cap κ} \
    over one multiSyncSigProtocol instance and proves the Profile.execCut dummy and admissible \
    witnesses and EmulatesOn against (fMultiSyncSigWord n rounds cap msgCap).multiSession (Fin m) \
    under WordSignatureScheme.EUFCMA (SteadyAdversaryAdmissible adversaries, HasPolyRequestCost \
    environments), plus the unconditional (n - C.card)-loss concrete EUF-CMA advantage bound and \
    strict IsOraclePPT certificate for multiSyncSigCutForger. Not ITM JUC [CanettiRabin2003], \
    ITM UC [Canetti2020], or Computational.Realizes."

register_result "uc-joint-state-execcut-steady" where
  title := "Steady-growth cost-based transport for fixed-m execution-capped joint-state UC \
    composition in the static-corruption pull-only word-port model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.SteadyMultiHybrid.isPPT_compose_toJoint,
    Cslib.Crypto.Protocols.UC.SteadyMultiHybrid.hasPolyRequestCost_innerTester,
    Cslib.Crypto.Protocols.UC.SteadyMultiHybrid.isPPT_innerTester,
    Cslib.Crypto.Protocols.UC.adversaryRequestCostBounded_jointDemuxRelay
  ]
  review := .recorded
  scope := "Generic transport layer (original := true, sources := []) in this library's \
    fixed-session (m ≥ 1), fixed-party (n ≥ 1), static-corruption, pull-only, uniform strict-PPT \
    word-port UC model. Bundles steady-growth PPTCertificate and per-activation request-cost \
    budgets in SteadyMultiHybrid, preserves strict PPT under compose ρ.toJoint σ, lifts \
    HasPolyRequestCost and Environment.IsPPT into Computational.innerTester, and certifies \
    AdversaryRequestCostBounded for jointDemuxRelay. Not ITM JUC [CanettiRabin2003] or ITM UC \
    [Canetti2020]."
