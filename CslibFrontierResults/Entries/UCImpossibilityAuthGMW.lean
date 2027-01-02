/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthGMW.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fAuthGMW`
-/

open Cslib.Crypto.Protocols.UC.AuthGMWImpossibility in
register_result "uc-impossibility-authgmw" where
  title := "Plain-model unauthenticated-network UC impossibility and quantitative MITM \
    trade-offs for fAuthGMW"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_forgeEnv_eq_acceptProb,
    advantage_mitmEnv_equiv_eq_mul,
    not_emulatesDummyWithin_fAuthGMW_forge,
    not_realizesWithin_fAuthGMW_forge,
    not_realizes_fAuthGMW_forge,
    not_emulatesDummyWithin_fAuthGMW_equiv,
    not_realizesWithin_fAuthGMW_equiv,
    not_realizes_fAuthGMW_equiv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, Goldreich2004 Section 7.5.2.3) targeting fAuthGMW n cap over an unauthenticated \
    point-to-point network without setup via the polymorphic plain-model multi-party engine \
    (MultiPartyPlain/Defs.lean, Real.lean, Ideal.lean: independent per-party initMap, empty \
    initial network state, unauthenticated step/deliver queries, honest party outputs never \
    overwritten, no local-I/O backdoors, arbitrary final poll : AuthGMWInput n). Proves exact \
    quantitative advantage identities (P.acceptProb for single-session impersonation; \
    P.acceptProb A * P.acceptProb B for two-session MITM wire-bit equivocation), concrete \
    single-k refutations (EmulatesDummyWithin, RealizesWithin), and sharp asymptotic \
    impossibilities (Realizes, requiring only non-negligible completeness and eventual \
    call/scenario bounds with no bounds on unused parties or empty schedules), backed by exact \
    real-world execution laws (MultiPartyPlain/Real.lean) and exact ideal PMF.pure false laws \
    reusing execMachine_fAuthGMW_inv from AuthGMWConcrete.lean (AuthGMW/Ideal.lean). Includes \
    closed private witnesses for both non-degenerate ideal runs of fAuthGMW (PMF.pure true on \
    queryOpen and queryWire polls) and real protocols (n = 2, n = 3, fractional 1/2, rejecting 0, \
    and two-phase random-mask handshake)."

open Cslib.Crypto.Protocols.UC.AuthGMWImpossibility.TypedPush in
register_result "uc-impossibility-authgmw-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC fAuthGMW \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    not_plainAuthGMW_forge_typedPush_indistinguishableWithin_of_lt,
    not_plainAuthGMW_equiv_typedPush_indistinguishableWithin_of_lt,
    not_plainAuthGMW_forge_typedPush_negligible,
    not_plainAuthGMW_equiv_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility for \
    PlainAuthGMWProtocol.toProtocol against fAuthGMW n cap into the embedded three-role \
    pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame via MultiPartyPlain.TypedPush. \
    Covers unconditional concrete ucTypedPushGame refutations for arbitrary unbounded simulators \
    Sim and arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false) and sharp asymptotic per-(C, Z) \
    impossibilities with non-negligible completeness and eventual bounds (paired with the \
    polymorphic real completion laws in MultiPartyPlain/TypedPush.lean). Applies strictly to \
    embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native \
    PushComponent or EnvComponent participants or ITM UC (Canetti2020); ucPullBridgeFuel bounds \
    are sufficient rather than per-instance minimal."
