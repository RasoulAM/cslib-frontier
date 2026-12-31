/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Certificates
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveGlobalSetupExecCut.Execution

/-!
# Collected results: strict-PPT and reachable reply-bound layer for adaptive global-setup UC
-/

open Cslib.Crypto.Protocols.UC

register_result "uc-adaptive-global-setup-ppt-core" where
  title := "Open-router factorization and composed-simulator call budget for fixed-party snapshot \
    adaptive UC with a shared global setup"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    run_adaptiveGRouter_eq_openRouter,
    adaptiveGExec_eq_run_openRouter,
    adaptiveGHybridSim_isBounded_at
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party, single-session, pull-based, untagged-output, snapshot adaptive-corruption \
    shared-setup UC model (AdaptiveGlobalSetup.Defs). CanettiDPW2007 and Canetti2020 are cited in \
    the Core module docstring as model context only; no equivalence with ITM GUC/EUC or Section \
    7.1.1 write-once storage and coin exposure is claimed. Proves exact three-link factorization \
    of adaptiveGRouter and adaptiveGExec through the setup-open router adaptiveGOpenRouter and the \
    live setup G (for all n, both CorruptionModes, and both PartyMemory settings), plus the \
    pointwise qS + 1 Machine.IsBounded bound for the computable composed simulator \
    adaptiveGHybridSim, which never intercepts the environment's direct setup port. Does not \
    include composition regrouping, emulation profiles, or separations."

register_result "uc-adaptive-global-setup-ppt-certificates" where
  title := "Strict-PPT and erasing reachable reply-bound lifts for the open router and absorbed \
    hybrid parent in snapshot adaptive global-setup UC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    AdaptiveGlobalProtocol.IsPPT.adaptiveGOpenRouter,
    AdaptiveGlobalProtocol.IsReachableReplyBounded.adaptiveGOpenRouter,
    AdaptiveGlobalHybridProtocol.IsPPT.absorbAdaptiveGMachine,
    AdaptiveGlobalHybridProtocol.IsReachableReplyBounded.absorbAdaptiveGMachine
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1 whenever a party WordPort is supplied, since its total decoder yields a \
    Fin n), single-session, pull-based, untagged-output, uniform strict-PPT, snapshot \
    adaptive-corruption word-port UC model with a non-programmable shared global setup \
    (CanettiDPW2007 and Canetti2020 are background context only; no ITM GUC/EUC equivalence is \
    claimed). Covers arbitrary shared setup interfaces iG : WordInterface GSpec (including \
    WordInterface.empty and multi-channel dependent setups) and both CorruptionModes (.static and \
    .adaptive): uniform strict-PPT preservation for adaptiveGOpenRouter and absorbAdaptiveGMachine \
    (both .erasing and .nonErasing PartyMemory, given polynomial-time initial corruption schedule \
    C0 and polynomial-time party-index decoding, lowering hybrid parents through the non-echoing \
    adaptiveGSubSpec and WordInterface.adaptiveGSub with one-bit Option overhead), plus \
    Machine.IsReachableReplyBounded preservation restricted to .erasing PartyMemory. Does not \
    build a standalone PPTCertificate for adaptiveGCompose or cover .nonErasing reachable reply \
    bounds."

register_result "uc-adaptive-global-setup-ppt-execution" where
  title := "Composed-simulator and adversary closure, untruncated strict-PPT execution under \
    reachable reply caps, and empty-setup PPT bridges for snapshot adaptive global-setup UC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    AdaptiveGlobalAdversary.IsPPT.adaptiveGHybridSim,
    AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGHybridSim,
    AdaptiveGlobalAdversary.isPPT_dummy,
    AdaptiveGlobalAdversary.isSteady_dummy,
    AdaptiveGlobalAdversary.isReachableReplyBounded_dummy,
    AdaptiveGlobalAdversary.IsPPT.adaptiveGLift,
    AdaptiveGlobalAdversary.IsReachableReplyBounded.adaptiveGLift,
    AdaptiveGlobalAdversary.IsSteady.isPPT_adaptiveGCompSim,
    AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorb_of_reachable,
    AdaptiveGlobalEnvironment.IsPPT.adaptiveGAbsorbHybrid_of_reachable,
    isPPT_adaptiveGExec_of_reachable,
    isPPT_emptySetup,
    adaptiveAdversary_toGlobal_isPPT_empty_iff,
    adaptiveEnvironment_toGlobal_isPPT_empty_iff,
    adaptiveGlobalProtocol_close_empty_isPPT_iff
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1 whenever a party WordPort is supplied), single-session, pull-based, \
    untagged-output, uniform strict-PPT, snapshot adaptive-corruption word-port UC model with a \
    non-programmable shared global setup (CanettiDPW2007 and Canetti2020 are background context \
    only; no ITM GUC/EUC equivalence is claimed). Covers arbitrary shared setup interfaces \
    iG : WordInterface GSpec (including WordInterface.empty and multi-channel dependent setups): \
    (1) strict-PPT (given polynomial-time C0) and reachable reply-bound preservation for \
    adaptiveGHybridSim; (2) dummy-adversary strict-PPT, steadiness, and reachable reply bounds, \
    adaptiveGLift closure, and adaptiveGCompSim strict-PPT closure requiring \
    AdaptiveGlobalAdversary.IsSteady (GlobalSteadyAdversary, #5293) on the outer adversary; \
    (3) reachable-cap (Computational.ReplyCapOn) environment absorption for adaptiveGAbsorb and \
    adaptiveGAbsorbHybrid; (4) uniform strict-PPT (IsPPT encBool) of the untruncated closed \
    execution adaptiveGExec in (1^kappa, z) under polynomial-time A.initial, polynomial-time \
    party-index decoding, and three explicit Computational.ReplyCapOn link cuts (adversary, open \
    router, and setup; no steadiness or Machine.IsReplyBounded required); and (5) exact \
    empty-setup (OracleSpec.empty / WordInterface.empty) strict-PPT bridges for \
    Ambient.emptySetup, AdaptiveAdversary.toGlobal, AdaptiveEnvironment.toGlobal, and \
    AdaptiveGlobalProtocol.close. Does not include composition regrouping, execution-capped \
    emulation profiles (AdaptiveProfile.execCut analogues), or echo-doubling/non-programmability \
    separations."
