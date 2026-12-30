/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.PortRouter
import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.Defs
import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState

/-!
# Collected results: push-semantics multi-session and joint-state multiplexing for `UC.TypedPush`
-/

register_result "uc-typedpush-port-router-laws" where
  title := "Stateless bidirectional port-router round-trip and burst-exit laws"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_portRouter_roundtrip_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.outerExitsWithin_portRouterEnvCtx,
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_absorbEnv_portRouterEnvCtx
  ]
  review := .recorded
  scope := "Independent library-original infrastructure in UC.TypedPush's statistical, \
    unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime (motivated \
    by Canetti-Rabin 2003 Section 3 and Canetti 2020 Section 3.1.2; not PPT ITM JUC). Stateless \
    one-node portRouterContext (instantiated downstream as pushJointMux and pushJointDemux; zero \
    sampling calls via the interface lemma isBounded_portRouterContext) cancels on round-trip for \
    any subsystem (with no standalone burst-exit assumption, proved via a direct factor-5 \
    StepBurstSim matching each step in 1, 3, or 5 steps) whenever both plugged runs have zero \
    timeout mass. Its environment-closed portRouterEnvCtx satisfies OuterExitsWithin at bound 3 \
    with a sufficient (not minimal) 3 * t absorbed-environment sampling-call budget via \
    isBounded_absorbEnv. No Turing-machine, Word-RAM, PPT, import-token, or adaptive-corruption \
    claims are made."

register_result "uc-typedpush-joint-state-budgets-and-couplings" where
  title := "Push-semantics multi-session budgets, isolation, and burst-coupling witnesses"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushMultiSession,
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_pushMultiSessionEager,
    Cslib.Crypto.Protocols.UC.TypedPush.support_pushMultiSession_handle_isolation
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_parToMux,
    Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_eagerToDemux,
    Cslib.Crypto.Protocols.UC.TypedPush.exists_init_coupling_parOfJointCoupling
  ]
  review := .recorded
  scope := "Independent library-original infrastructure in UC.TypedPush's statistical, \
    unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime (motivated \
    by Canetti-Rabin 2003 Section 3 and Canetti 2020 Section 3.1.2; not PPT ITM JUC). Lazy \
    pushMultiSession has 2 * t sampling-call budget independent of I and per-session tag, state, \
    and halt isolation for arbitrary [DecidableEq I], emitting on at most one port per activation \
    with no automatic simultaneous ssid notification to the adversary. Eager \
    pushMultiSessionEager has budget FinEnum.card I * t over finite [FinEnum I] and backs the \
    factor-3 StepBurstSim couplings with parSessionSubSystem (and additive b + 2 lifts of (1, b) \
    joint-state SubBurstCouplings). No Turing-machine, Word-RAM, PPT, import-token, or \
    adaptive-corruption claims are made."

register_result "uc-typedpush-joint-state-composition-and-pull-bridge" where
  title := "Push-semantics joint-state equivalence, factor-1 composition, and pull-to-push bridge"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushMultiSession_eq_eager,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointMux_le,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointMux_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointDemux_le,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointDemux_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushMultiSession_congr,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_burstSim_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_plugSystem_pushJointMux_le,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_indistinguishableWithin_tail,
    Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_ucProtoComp_multiSessionProtocol,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_ucUntagJointProto_pushMultiSession,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_pushMultiSession_eq_ucExec,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_compose_toJoint,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_composeMulti_toJoint
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_pushJointMux_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_pushJointDemux_eq
  ]
  review := .recorded
  scope := "Independent library-original equivalence, composition, and bridge theorems in \
    UC.TypedPush's statistical, unbounded-local-computation, call-bounded, finite-fuel, \
    single-token push runtime (not Canetti-Rabin 2003 Theorem 1 for PPT ITMs). Over finite \
    [FinEnum I], lazy pushMultiSession matches pushMultiSessionEager at every fuel, and matches \
    independent I-node parSessionSubSystem through pushJointMux and pushJointDemux with zero \
    statistical loss at sufficient fuel f_par * 3 and f_joint * 3 (not per-instance minima). For \
    any outer-burst-bounded AmbientContext (OuterExitsWithin at k_out), replacing \
    parSessionSubSystem I F with (pushJointMux I sig).plugSub piHat at sufficient (not minimal) \
    fuels at least n * (3 * k_out) via two-stage absorption through portRouterEnvCtx transfers \
    standalone subSystemGame advantage against lazy pushMultiSession I F \
    with factor 1 (no |I| factor) plus the max of the two absorbed timeout probabilities (zero \
    extra loss when both vanish); BurstSim lifts with fuel factor 3 * k. Both piHat and \
    pushMultiSession share boundary signature jointPortSig I sig with no built-in \
    protocol/adversary/simulator split, and joint state is internal to piHat (not GUC/EUC global \
    setup). Single-session (1, 1) congruence and the ucUntagJointProto pull-to-push bridges \
    (dropping outgoing ssid tags to match the untagged pull reply API) hold for arbitrary \
    [DecidableEq I] and arbitrary native push A and Z at every fuel, lift to UC.exec at \
    ucPullBridgeFuel bZ tA <= fuel, and lift UC.exec_compose_toJoint_multiSession and \
    UC.exec_composeMulti_toJoint (fixed Fin m, static corruptions, per-activation external-query \
    bound tA on A at the fixed corruption set C) into ucTypedPushSystem at \
    ucPullBridgeFuel bZ tA <= fuel."
