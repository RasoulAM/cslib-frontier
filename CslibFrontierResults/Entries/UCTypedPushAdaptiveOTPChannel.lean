/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.TypedPush
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.TypedPush.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.TypedPush.Composition
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete

/-!
# Collected results: adaptive pull-bridge sampling budgets and statically typed push-semantics
(`UC.TypedPush`) lift of the sampled erasing DH-OTP channel
-/

register_result "uc-typedpush-adaptive-pull-bridge-concrete" where
  title := "Concrete component, single-step, and all-fuel reachable-run sampling-call budgets for \
    adaptiveTypedPushSystem in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_adaptiveEnvComp_handle,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_adaptiveAdvComp_handle,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_step_adaptiveTypedPushSystem,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_adaptiveTypedPushSystem
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) providing protocol-generic \
    sampling-call budgets for the statically typed three-role snapshot-adaptive pull-to-push \
    embedding adaptiveTypedPushSystem (fixed-n-party UC.Adaptive in UC.TypedPush), mirroring the \
    static-corruption PullBridgeConcrete layer. Applies strictly to embedded pull-model wrappers \
    (adaptiveProtoComp, adaptiveAdvComp, adaptiveEnvComp), not arbitrary native PushComponent \
    adversaries or EnvComponent environments, and not Canetti's ITM UC model. Given total-call \
    budgets (Machine.IsBounded and OracleComp.IsQueryBounded, charging 1 per private sampling call \
    and 1 per external query) tP, tA, and tZ on P.machine kappa, A.machine kappa, and Z kappa z, \
    proves single-activation continuation-budget preservation for adaptiveEnvComp and \
    adaptiveAdvComp, single-step invariant preservation with step budget max tZ (max tA tP), and \
    the all-fuel reachable-run sampling-call budget tA + tP + fuel * max tZ (max tA tP) in every \
    CorruptionMode, for every PartyMemory discipline, and for every fuel : Nat (including partial \
    fuel below ucPullBridgeFuel). Zero-timeout completion \
    (eval_run_adaptiveTypedPushSystem_none_eq_zero) is registered separately under \
    uc-typedpush-adaptive-pull-bridge. No PPT or Word-RAM runtime bound is claimed."

register_result "uc-typedpush-adaptive-otp-budgets" where
  title := "Tight query and all-fuel sampling-call budgets for the sampled erasing DH-OTP channel \
    in embedded UC.TypedPush (adaptiveTypedPushSystem)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isBounded_bhOTPChannelSampled,
    Cslib.Crypto.Protocols.UC.isBounded_fsmtGroupAdaptive,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_bhOTPSimSampled,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_four_bhOTPSimSampled,
    Cslib.Crypto.Protocols.UC.isBounded_bhOTPSimSampled,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_adaptiveHybridSim_bhOTPSimSampled,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_adaptiveTypedPushSystem_bhOTPChannelSampled,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_adaptiveTypedPushSystem_compose_bhOTPSampled
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    fixed-two-party (Fin 2), single-session, snapshot erasing adaptive UC model and its statically \
    typed three-role pull-to-push embedding adaptiveTypedPushSystem (embedded pull-model wrappers \
    only; not arbitrary native PushComponent adversaries or EnvComponent environments, and not \
    Canetti's ITM UC model). Establishes total-call budgets \
    L = kappa + |encNat (F.order (d kappa))| for bhOTPChannelSampled, 0 for fsmtGroupAdaptive, and \
    3 * L + 4 for bhOTPSimSampled (counting both fair-coin draws and external queries), the tight \
    all-states per-activation external-query budget 5 for bhOTPSimSampled (private coins free; \
    refuted at 4 on the explicit BHSimState with corrupted = {0} and \
    recvKey = some (F.encode (d kappa) 0), without claiming reachability from arbitrary C0), the \
    all-states external-query budget 5 (rather than 6) for \
    adaptiveHybridSim mode C0 (bhOTPSimSampled F d C0) in every CorruptionMode (since .corrupt \
    queries use at most 4 inner external queries), and all-fuel reachable-run sampling-call \
    budgets for both standalone and monolithically composed adaptiveTypedPushSystem runs in every \
    CorruptionMode (including partial fuel below ucPullBridgeFuel). No PPT or Word-RAM runtime \
    bound is claimed in this entry."

register_result "uc-typedpush-adaptive-otp-channel" where
  title := "Statically typed pull-bridge (adaptiveTypedPushSystem and modular adaptiveRouterCtx) \
    lift of the sampled erasing DH-OTP channel from DDH with explicit fuel budgets \
    (single-session snapshot erasing adaptive UC model, AdaptiveProfile.execCut)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_advantage_le,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_concrete_bound,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPSampled_nonempty_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_close_of_nonempty,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_execCut_concrete_ddh,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_close_of_ddh,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveTypedPush_bhOTPChannelSampled,
    Cslib.Crypto.Protocols.UC.plugSystem_adaptiveRouter_bhOTPChannelSampled_concrete_bound,
    Cslib.Crypto.Protocols.UC.plugSystem_adaptiveRouter_bhOTPChannelSampled_close_of_ddh,
    Cslib.Crypto.Protocols.UC.eval_run_adaptiveTypedPushSystem_bhOTPChannelSampled_honest_complete,
    Cslib.Crypto.Protocols.UC.eval_run_plugSystem_bhOTPChannelSampled_honest_complete,
    Cslib.Crypto.Protocols.UC.eval_run_adaptiveTypedPushSystem_bhOTP_corruptProbe_threshold,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_bhOTPChannelSampled_static_separation
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) in this library's \
    statically typed three-role snapshot-adaptive pull-to-push embedding adaptiveTypedPushSystem \
    and modularly routed plugSystem (adaptiveRouterCtx + adaptiveInnerSub inside protoHoleCtx), \
    quantifying strictly over embedded pull-model wrappers (not arbitrary native PushComponent \
    adversaries or EnvComponent environments, and not Canetti's ITM UC model or Section 7.1.1 \
    write-once non-erasing storage and coin exposure). Inherits the fixed-two-party (Fin 2), \
    single-session, single-message, snapshot erasing adaptive-corruption, uniform strict-PPT \
    word-port model over a DecodablePrimeOrderGroupFamily with deterministic schedule \
    d : Nat -> F.Desc, inlined authenticated slots, and fair-coin exponent sampling \
    (PrimeOrderGroupFamily.sampleExp). Covers: (1) standalone CorruptionMode.adaptive \
    zero-timeout completion and concrete fixed- and sampled-auxiliary-input bounds at \
    ucPullBridgeFuel bZ tA (real) and ucPullBridgeFuel bZ (5 * tA) (ideal), giving \
    DDH + 5 / 2 ^ kappa when A.initial kappa = empty and DDH-free 4 / 2 ^ kappa otherwise \
    (requiring budgets only on (draw kappa).eval.support for sampled runs); (2) DDH-free \
    Game.IndistinguishableWithin and Computational.Close when A.initial is always nonempty; \
    (3) AdaptiveProfile.execCut concrete DDH reduction and bundled asymptotic realization from \
    PrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)) for polynomial-time computable d (no \
    AdaptiveAdversary.IsSteady or request-cost restriction), plus standalone Computational.Close \
    from strict-PPT absorbAdaptiveAdversary A Z without assuming computability of d or A.initial; \
    (4) DDH-free closed IsPPT encBool output laws in every CorruptionMode (output laws only, not \
    TypedPush scheduler runtime); (5) factor-3 modularly routed plugSystem concrete and asymptotic \
    lifts; and (6) exact probability-1 honest completion on bhHonestEnv (10 queries; fuel 41/121 \
    monolithic, 123/363 modular), exact scheduler-fuel thresholds on 1-query bhCorruptProbeEnv for \
    i not in C0 kappa (4 < 5 = ucPullBridgeFuel 1 1 real, 6 < 7 ideal with compAdaptiveSim, giving \
    timeout-induced advantage 1 when fuel1 <= 4 or fuel2 <= 6, including shared fuel 5; \
    ucPullBridgeFuel 1 5 = 13 is a sufficient worst-case bound, not a per-instance minimum), and \
    CorruptionMode.static separation (advantage 1 at fuel1 >= 5, fuel2 >= 7). External-query \
    budgets are explicit hypotheses (not derived from strict PPT), Computational.Close quantifies \
    over uniform strict-PPT auxiliary-input samplers (not non-uniform advice), \
    AdaptiveProfile.execCut is not static Realizes/BoundedEmulation or AdaptiveBoundedEmulation, \
    and no concrete runtime-indexed DDH transfer is claimed."

register_result "uc-typedpush-adaptive-otp-composition" where
  title := "Single-session erasing adaptive composition of the sampled erasing DH-OTP channel in \
    embedded UC.TypedPush (monolithic composeAdaptive node, AdaptiveProfile.execCut)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_advantage_le,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_concrete_ddh,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_close_of_ddh,
    Cslib.Crypto.Protocols.UC.adaptiveTypedPush_compose_bhOTPChannelSampled_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.isPPT_adaptiveTypedPush_compose_bhOTPChannelSampled
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) lifting single-session \
    composeAdaptive of bhOTPChannelSampled vs. fsmtGroupAdaptive into \
    UC.TypedPush.adaptiveTypedPushSystem in CorruptionMode.adaptive, embedding composeAdaptive as \
    one monolithic adaptiveProtoComp node (not a multi-node push-level subroutine split, not \
    arbitrary native PushComponent adversaries/environments, and not Canetti's ITM UC model or \
    Theorem 3). Uses unmodified bhOTPSimSampled (no all-states CorruptSync) at ideal-side fuel \
    ucPullBridgeFuel bZ (5 * tA) (real ucPullBridgeFuel bZ tA); outer-caller internal subroutine \
    calls occur inside one .proto activation and do not inflate ucPullBridgeFuel. Covers pointwise \
    zero-timeout completion and unified DDH + 5 / 2 ^ kappa / 4 / 2 ^ kappa bounds for view-stable \
    callers, AdaptiveProfile.execCut concrete DDH reduction (fixed and sampled auxiliary input, \
    budgets on (draw kappa).eval.support), bundled asymptotic realization under \
    PrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)), and DDH-free closed IsPPT encBool output \
    laws (output laws only, not scheduler runtime) for erasing strict-PPT reachably reply-bounded \
    callers with polynomial-time computable d and no AdaptiveAdversary.IsSteady restriction, plus \
    Computational.Close without computability of d or A.initial for globally reply-bounded \
    callers. External-query budgets are explicit hypotheses, Computational.Close quantifies over \
    uniform strict-PPT auxiliary-input samplers (not non-uniform advice), and no concrete \
    runtime-indexed DDH transfer, multi-session composition, or non-erasing security is claimed."
