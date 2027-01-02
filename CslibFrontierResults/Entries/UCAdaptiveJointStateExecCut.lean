/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveJointStateExecCut.Separations

/-!
# Collected results: execution-capped computational adaptive joint-state UC composition
-/

register_result "uc-adaptive-joint-state-ppt-lifts" where
  title := "Strict-PPT, steadiness, and reply-bound lifts for fixed-session snapshot adaptive \
    joint-state UC relabelling"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT.adaptiveJointDemux,
    Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT.adaptiveJointMux,
    Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsSteady.adaptiveJointDemux,
    Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsReachableReplyBounded.adaptiveJointDemux,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveAdversaryCap_adaptiveJointDemux_iff,
    Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsPPT.toJoint,
    Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsReachableReplyBounded.toJoint
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1), fixed-session (m >= 1), pull-only, untagged-output, uniform strict-PPT, \
    snapshot adaptive-corruption word-port UC model. References CanettiRabin2003 and Canetti2020 \
    in module docstrings as background context only; no equivalence with ITM JUC/UC or Section \
    7.1.1 write-once storage and coin exposure is claimed. Covers strict-PPT, steadiness, \
    reachable reply-bound, and exact AdaptiveAdversaryCap invariance for the exposed \
    adaptiveJointDemux and adaptiveJointMux query translators over jointHybridNetPort and \
    jointMultiNetPort (preserving encoded query lengths and reply decoders identically), plus \
    strict-PPT and IsReachableReplyBounded preservation for AdaptiveMultiHybridProtocol.toJoint. \
    Supports AdaptiveProfile.execCut (not static Realizes or BoundedEmulation); dynamic session \
    creation is out of scope."

register_result "uc-adaptive-multi-session-ppt" where
  title := "Strict-PPT and reachable reply-bound preservation for lazy fixed-session snapshot \
    adaptive multi-session functionalities"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isReachableReplyBounded,
    Cslib.Crypto.Protocols.UC.AdaptiveIdealFunctionality.multiSession_isPPT
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1), fixed-session (m >= 1), pull-only, untagged-output, uniform strict-PPT, \
    snapshot adaptive-corruption word-port UC model (no ITM JUC/UC equivalence or Section 7.1.1 \
    write-once storage/coin exposure; CanettiRabin2003 and Canetti2020 are background context \
    only). Proves IsReachableReplyBounded and AdaptiveProtocol.IsPPT preservation for lazy \
    AdaptiveIdealFunctionality.multiSession (Fin m) (stated on toProtocol) over \
    encAdaptiveMultiView and adaptiveMultiViewDecoder, using a unary-reserve state codec \
    (encWithReserve) to amortize chronological corruptLog replay across all (including \
    unreachable) states without requiring F.onCorrupt to commute or F to be reply-bounded. \
    Unactivated sub-sessions report none; fixed finite m and n only; no standalone \
    AdaptiveProtocol.IsPPT certificate for composeAdaptive or composeMultiAdaptive."

register_result "uc-adaptive-joint-state-execcut-composition" where
  title := "Execution-capped computational adaptive joint-state UC composition \
    (AdaptiveProfile.execCut) in the fixed-session snapshot model"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.Computational.adaptiveProtocolCap_compose_toJoint_multiSession_iff,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveExecCap_compose_toJoint_multiSession_iff,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveProtocolCap_composeMultiAdaptive_of_erasing,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_execCut_toJoint_multiSession,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveEmulatesOn_execCut_multiSession_toJoint,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_toJoint_execCut_of_cuts,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveComposeDummy_toJoint_execCut_of_erasing,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_steady_execCut_of_erasing,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_execCut_sampled_of_corruptSync,
    Cslib.Crypto.Protocols.UC.Computational.adaptiveCompose_toJoint_execCut_within_of_calls,
    Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_compose_toJoint_multiSession_of_cuts,
    Cslib.Crypto.Protocols.UC.Computational.isPPT_adaptiveExec_composeMultiAdaptive_sim_of_cuts
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1), fixed-session (m >= 1 where Fin m sub-session ports are decoded; all \
    m : Nat including m = 0 for adaptiveProtocolCap_composeMultiAdaptive_of_erasing), pull-only, \
    untagged-output, uniform strict-PPT, snapshot adaptive-corruption word-port UC model. \
    CanettiRabin2003 and Canetti2020 are background context only; no equivalence with ITM JUC/UC \
    ([CanettiRabin2003] Theorem 1, [Canetti2020] Theorem 3) or Section 7.1.1 write-once storage \
    and coin exposure is claimed, and dynamic session creation, non-uniform advice, and push-model \
    notifications are out of scope. Operates at Computational.AdaptiveProfile.execCut (requiring \
    polynomial-time A.initial and AdaptiveExecCap on both links) and \
    AdaptiveProfile.steadyExecCut, producing AdaptiveWitness and AdaptiveEmulatesOn over uniform \
    strict-PPT auxiliary-input samplers -- not static Realizes or BoundedEmulation, and not \
    AdaptiveBoundedEmulation (standalone AdaptiveProtocol.IsPPT certificates for composeAdaptive \
    and composeMultiAdaptive are not built here; closed untruncated IsPPT encBool output laws are \
    proved via absorbed-environment regrouping and multiSession_isPPT without Machine.comp \
    certificates or steadiness). Covers: (1) exact AdaptiveProtocolCap/AdaptiveExecCap \
    equivalences and bidirectional matched execCut relabelling between composeAdaptive rho.toJoint \
    (F.multiSession (Fin m)).toProtocol and composeMultiAdaptive rho F (no steadiness, no \
    hypotheses on rho or F), plus unconditional AdaptiveProtocolCap for composeMultiAdaptive for \
    all m : Nat from erasing reachable reply bounds; (2) asymptotic dummy-adversary (explicit-cuts \
    for erasing/non-erasing ViewStableOnCorrupt protocols, and erasing reachable-reply-bounded) \
    and steady-outer-adversary (steadyExecCut -> execCut) composition under \
    AdaptiveAdversary.CorruptSync for any subroutine target profile with matching network port; \
    (3) concrete factor-1 (no m factor) results: exact pointwise Computational.sampled advantage \
    equality under CorruptSync for each fixed execCut-admitted environment (with explicit \
    execCut-admitted adaptiveInnerTester reduction) and every Sampler and kappa, and \
    CorruptSync-free information-theoretic (query-bounded) AdaptiveEnvWithin composition \
    (absorbAdaptiveCheckBound) paired with execCut simulator eligibility, call budget, and tester \
    carry (AdaptiveEnvWithin is intentionally not intersected with execCut.Tests inside a \
    fixed-kappa Game.IndistinguishableWithin bound to avoid unbounded-control collapse, and \
    dedicated adaptive RuntimeBudget or PPTEnvBudget profiles are not introduced); and (4) closed \
    untruncated IsPPT encBool execution laws for both endpoints and the composed ideal simulator \
    execution."

register_result "uc-adaptive-joint-state-execcut-separations" where
  title := "Sharp echo-doubling separations for AdaptiveProfile.execCut on fixed-session snapshot \
    adaptive joint-state UC endpoints"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.adaptiveJUC_echoDoubling_execCut_separation,
    Cslib.Crypto.Protocols.UC.adaptiveJUC_backdoor_echoDoubling_separation
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-party (n >= 1), fixed-session (m >= 1), pull-only, untagged-output, uniform strict-PPT, \
    snapshot adaptive-corruption word-port UC model (no ITM JUC/UC equivalence; \
    AdaptiveProfile.execCut, not static Realizes or BoundedEmulation). Proves for all m, n >= 1, \
    both CorruptionModes, and every polynomial-time initial corruption schedule C0: (1) a \
    universal control-port echo-doubling separation (exact 2 ^ (kappa + 1) <= L threshold) for \
    arbitrary rho and F passing steadyExecCut eligibility, AdaptiveProfile.all, and \
    AdaptiveProtocolCap while failing AdaptiveAdversaryCap and AdaptiveProfile.execCut on both \
    endpoints; and (2) a sub-session backdoor echo-doubling separation (exact \
    2 ^ (kappa + 1) + 4 <= L threshold on the joint endpoint) under adaptiveDummyAdversary for a \
    strict-PPT stateless F (with strict-PPT F.multiSession (Fin m)) and strict-PPT erasing \
    reachably reply-bounded rho, passing AdaptiveProfile.all.withAdversaryCap while refuting \
    IsReachableReplyBounded, AdaptiveProtocolCap, and AdaptiveProfile.execCut on both endpoints."
