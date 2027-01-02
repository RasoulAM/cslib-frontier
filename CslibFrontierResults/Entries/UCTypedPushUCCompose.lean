/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose
import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Budgets

/-!
# Collected results: push-semantics UC composition and pull-to-push lifting
-/

register_result "uc-typedpush-hybrid-budgets" where
  title :=
    "Burst-exit, sampling-call, and polynomial budget bounds for push-semantics hybrid combinators"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isBounded_composePush,
    Cslib.Crypto.Protocols.UC.TypedPush.composeProtoSub_exits,
    Cslib.Crypto.Protocols.UC.TypedPush.hybridPushSimComp_cascadeBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.hybridPushSim_polyBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.hybridAbsorbCtx_outerExits_and_emitBounded,
    Cslib.Crypto.Protocols.UC.TypedPush.absorbPushHybrid_polyBounded
  ]
  review := .recorded
  scope := "Library-original independent formulation in the statistical, \
    unbounded-local-computation, call-bounded, single-token typed-push runtime (not Canetti's PPT \
    ITM UC model). Proves per-activation sampling-call budget preservation for composePush, \
    internal burst-exit (2 * tρ + 5) for composeProtoSub, cascade-budget preservation for \
    hybridPushSimComp, outer burst-exit (4 * m + 3) and emission bound (m * (tρ + 1) + tρ) for \
    hybridAbsorbCtx, and polynomial budget preservation for hybridPushSim (zero polynomial \
    overhead) and absorbPushHybrid. Bounds count only sampling calls, reply-cascade rounds, and \
    environment emissions, not Turing-machine or Word-RAM runtime, state size, or message length."

register_result "uc-typedpush-pull-lift-dummy" where
  title := "Pull-to-push dummy-adversary lifting from UC.EmulatesDummy"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesDummy_of_ucEmulatesDummy
  ]
  review := .recorded
  scope := "Library-original independent formulation lifting call-bounded statistical pull-model \
    UC.EmulatesDummy (vocabulary in assumptions.md, equivalent to UC.Emulates via \
    UC.emulates_iff_emulatesDummy) to native PushEmulatesDummy on ucPushProtocol for every fixed \
    static corruption set C, quantifying over all native polynomially bounded PushEnvironment \
    families via ucTypedPushSystem and eval_exec_ucTypedPushSystem. The companion public adapters \
    pushEmulatesDummyWithin_of_ucEmulatesWithin (concrete overhead g.comp (X + 1) and error \
    ε 1 (pushPullEnvPoly pZ), independent of C) and pushEmulatesDummy_of_ucEmulates stay \
    documented in PullLift.lean rather than registered here because Protocols.UC.EmulatesWithin \
    and Protocols.UC.Emulates are classified novel in assumptions.md. Statistical, \
    unbounded-local-computation, call-bounded, single-token push runtime only; strict-PPT \
    UC.Computational.EmulatesOn and Canetti's PPT ITM UC are not covered."

register_result "uc-typedpush-uc-composition" where
  title := "Single-subroutine UC composition in call-bounded statistical push semantics"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_hybridPlugSystem_eq_composePush,
    Cslib.Crypto.Protocols.UC.TypedPush.hybridPlugSystem_indistinguishableWithin_of_sub,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesDummyWithin.compose,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulatesWithin.compose,
    Cslib.Crypto.Protocols.UC.TypedPush.PushEmulates.compose
  ]
  review := .recorded
  scope := "Library-original independent formulation (not Canetti's PPT ITM UC composition \
    theorem) in the statistical, unbounded-local-computation, call-bounded, single-token \
    typed-push runtime with fixed static wiring and a single subroutine slot. Proves exact \
    zero-truncation agreement between uncollapsed hybridPlugSystem (via plugSystem and \
    SubContext.plugSub) and collapsed composePush at sufficient fuel, concrete \
    Game.IndistinguishableWithin transfer via typedPush_plugSystem_indistinguishableWithin_of_sub, \
    and concrete (dummy and general) plus asymptotic single-subroutine composition for \
    polynomially bounded PushHybridProtocol families (proved via \
    advantage_plugSystem_le_of_absorbEnv and the push-semantics dummy-adversary lemma). Local \
    computation, state size, and message sizes are unbounded; there are no Word-RAM/TM runtime \
    bounds, cumulative import tokens, dynamic ITI spawning, or multi-session replacement."

register_result "uc-typedpush-pull-lift" where
  title := "Full native pull-to-push UC emulation lifting for fixed static corruption sets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.pushEmulates_of_ucEmulatesDummy
  ]
  review := .recorded
  scope := "Library-original independent formulation combining dummy-adversary pull-to-push \
    lifting with the push-semantics dummy-adversary lemma to lift call-bounded statistical \
    UC.EmulatesDummy to full native PushEmulates on ucPushProtocol for every fixed static \
    corruption set C, quantifying over all native polynomially bounded PushAdversary families \
    (including ones that yield or halt) and all native polynomially bounded PushEnvironment \
    families. The companion public adapters pushEmulatesWithin_of_ucEmulatesWithin (with concrete \
    overhead and error independent of C) and pushEmulates_of_ucEmulates stay documented in \
    UCCompose.lean rather than registered here because Protocols.UC.EmulatesWithin and \
    Protocols.UC.Emulates are classified novel in assumptions.md. Statistical, \
    unbounded-local-computation, call-bounded, single-token push runtime only; strict-PPT \
    UC.Computational.EmulatesOn and Canetti's PPT ITM UC are not covered."
