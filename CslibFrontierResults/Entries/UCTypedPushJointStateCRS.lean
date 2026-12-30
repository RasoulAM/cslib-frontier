/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of joint-state shared-CRS commitment
-/

open Cslib.Crypto.Protocols.UC.JointStateCRS

register_result "uc-typedpush-joint-state-crs" where
  title := "Typed-push (UC.TypedPush pull-bridge) realization of fixed-arity single-committer \
    static-corruption joint-state shared-CRS commitment with concrete, Profile.execCut, and sharp \
    fuel bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    jucCRSSim_isExtQueryBounded,
    jucCRSSim_isExtQueryBounded_of_corruptBoth,
    jointDemux_hybridSim_jucCRSSim_isExtQueryBounded,
    honestJucCRSEnv_isQueryBounded,
    isQueryBounded_run_jucCRS_typedPush,
    isQueryBounded_run_fcomMultiSession_jucCRSSim_typedPush,
    isQueryBounded_run_fcomMultiSession_compSim_typedPush,
    eval_run_fcomMultiSession_jucCRSSim_typedPush_none_eq_zero,
    eval_run_fcomMultiSession_compSim_typedPush_none_eq_zero,
    eval_run_jucCRS_honestEnv_typedPush,
    eval_exec_jucCRS_corruptBoth_dummy_typedPush_eq,
    eval_exec_jucCRS_corruptBoth_compSim_typedPush_eq,
    jucCRS_corruptCommitter_typedPush_indistinguishableWithin,
    jucCRS_corruptCommitter_compSim_typedPush_indistinguishableWithin,
    jucCRS_corruptCommitter_compose_toJoint_typedPush_indistinguishableWithin,
    jucCRS_corruptCommitter_compose_toJoint_compSim_typedPush_indistinguishableWithin,
    advantage_jucCRS_dummy_typedPush_le,
    advantage_jucCRS_compSim_typedPush_le,
    jucCRS_honestCommitter_typedPush_advantage_ge,
    close_jucCRS_dummy_typedPush_of_ddh,
    close_jucCRS_typedPush_of_profileExecCut_ddh,
    close_jucCRS_typedPush_of_execCutSource_ddh,
    isPPT_ideal_exec_jucCRS_typedPush_dummy,
    isPPT_ideal_exec_jucCRS_typedPush_compSim,
    jucCRS_typedPush_readCRS_fuel_sharpness,
    jucCRS_typedPush_deliverCommit_fuel_sharpness
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) lifting the m-session \
    joint-state Dual-Mode DDH bit-commitment protocol jucCRSProtocol F d m (sharing one local \
    fcrs 2 (crsSample F d) instance across Fin m) realizing (fcom.multiSession (Fin m)).toProtocol \
    via jucCRSSim F d m and compSim (jucCRSSim F d m) A into the statically typed three-role \
    pull-bridge embedding TypedPush.ucTypedPushSystem (TypedPush/PullBridge.lean, \
    PullBridgeConcrete.lean, Concrete.lean). CanettiRabin2003, CanettiFischlin2001, Canetti2020, \
    and BonehShoup2023 are background context only. \
    Covers: (1) tight external-query budgets (2 for jucCRSSim in general, 0 when 0 and 1 are both \
    corrupted, 2 for jointDemux (hybridSim (jucCRSSim F d m)), and 8 * m total calls for \
    honestJucCRSEnv), sufficient m-independent reachable-run sampling budgets (linear 3 * w for \
    jucCRSProtocol where w = kappa + |encNat (F.order (d kappa))|, and jucCRSSimBound F d kappa \
    for jucCRSSim), ideal zero-timeout completion, and two-phase honest-run completion \
    (PMF.pure (some true)) at sufficient weighted-cost fuel 24 * m + 1 via \
    eval_run_ucTypedPushSystem_of_cost (charging 2 per party query and 4 per adversary query, \
    down from ucPullBridgeFuel (8 * m) 1 = 32 * m + 1; no matching 24 * m lower bound is proved); \
    (2) exact zero-error PMF Bool equality \
    when both parties are corrupted at ideal fuel \
    ucPullBridgeFuel bZ 0, unconditional corrupted-committer bounds (F.order (d kappa))^-1 + \
    1 / 2 ^ kappa (dummy and compSim), and factor-1 concrete joint-state composition through \
    UC.compose rho.toJoint vs. UC.composeMulti rho fcom.toProtocol (dummy at ideal fuel \
    ucPullBridgeFuel bZ 2, general A at 2 * tA, no call budget on rho); (3) unified \
    sampled-auxiliary-input concrete DDH advantage reductions across all four static corruption \
    sets (dummy and compSim, additive (2 * m + 5) / 2 ^ kappa for honest committer 0) and the \
    1-call unbounded-local-computation honest-committer statistical separation at all sufficient \
    fuels; (4) for m >= 1 ([NeZero m]) and polynomial-time computable d, \
    Computational.Profile.execCut-hardened Computational.Close lifts under the standard assumption \
    PrimeOrderGroupFamily.DDH (dummy, matched Profile.execCut, and jucCRSExecCutSource extracting \
    a polynomial-time computable unary query bound B from WordInterface.requestCost; all three \
    also carry jucCRSExecCutTarget eligibility and test admission) plus DDH-free closed uniform \
    strict-PPT ideal output-distribution laws (IsPPT encBool, via equality with pull-model \
    UC.exec, not a polynomial bound on fuel or a TM simulation of the push scheduler); and \
    (5) sharp fuel lower bounds and advantage-1 truncation separations: \
    TypedPush.repeatPushProbeEnv (.inr (.inr (.inr ()))) k \
    gives real timeout 1 for all f <= 4 * k vs. completion at ucPullBridgeFuel k 1 = 4 * k + 1, \
    ideal timeout 1 for all f <= 2 * k vs. completion at ucPullBridgeFuel k 0 = 2 * k + 1, and \
    advantage 1 at fuel 4 * k for all k >= 1 and all C; TypedPush.pushProbeEnv delivering an empty \
    commitment { c1 := [], c2 := [] } on j : Fin m at \
    C = {0} gives ideal timeout 1 for all f <= 6 vs. completion at ucPullBridgeFuel 1 2 = 7, \
    real completion at 5, advantage 1 at fuel 6, and refutes IsExtQueryBounded 1 for jucCRSSim. \
    Model boundaries: embedded pull-model components only (ucProtoComp, ucAdvComp, ucEnvComp), not \
    arbitrary native PushComponent adversaries or EnvComponent environments; fixed two-party \
    (Fin 2), fixed session count m, single committer 0 to receiver 1, one static corruption set \
    C : Finset (Fin 2) shared across all m sessions, one shared local (non-global) fcrs, \
    selected-slot authenticated channel guards, approximate exponent sampling (sampleExp), \
    malleable commitment (no multi-committer, bidirectional, adaptive-corruption, dynamic-session, \
    or GUC/EUC claims), uniform strict-PPT auxiliary-input samplers (not non-uniform advice), no \
    Protocol.IsPPT certificate for jucCRSProtocol (not BoundedEmulation), and no equivalence with \
    polynomial-time ITM UC or ITM JUC."
