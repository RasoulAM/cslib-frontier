/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.RealExec
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.SyncSig
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncSig.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fsyncSig`
-/

open Cslib.Crypto.Protocols.UC.SyncSig in
register_result "uc-impossibility-syncsig-defs" where
  title := "Plain-model unauthenticated-network multi-party SyncSig protocol budgets and \
    impersonation/MITM environment budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainSyncSigProtocol.toProtocol_isBounded,
    PlainSyncSigProtocol.toProtocol_polyBounded,
    isExtQueryBounded_honestSyncSigEnv,
    isExtQueryBounded_forgeSyncSigEnv,
    isExtQueryBounded_mitmSyncSigEnv,
    isQueryBounded_forgeSyncSigEnv,
    isQueryBounded_mitmSyncSigEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    DolevStrong1983 Section 4, Canetti2020) defining the plain-model n-party \
    unauthenticated-network protocol wrapper PlainSyncSigProtocol.toProtocol (independent \
    per-party initialization over Vector S n with O(1) indexed updates and no Function.update \
    closure chaining, stateless unauthenticated point-to-point network, no PKI/CRS/setup, honest \
    outputs never overwritten) matching the (SyncSigIn n M, SyncSigOut n M) interface of fsyncSig, \
    together with its protocol call budgets, the external query budgets of honestSyncSigEnv, \
    forgeSyncSigEnv, and mitmSyncSigEnv, and total call budgets of forgeSyncSigEnv and \
    mitmSyncSigEnv (requiring peer call budgets only for simulated peers i != recv)."

open Cslib.Crypto.Protocols.UC.SyncSig in
register_result "uc-impossibility-syncsig-realexec" where
  title := "Exact real-world execution laws for passive, impersonating, and active MITM \
    schedules against PlainSyncSigProtocol"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_honestSyncSigEnv,
    eval_exec_real_forgeSyncSigEnv,
    eval_exec_real_mitmSyncSigEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    DolevStrong1983 Section 4, Canetti2020) proving exact real-world distribution equality with \
    PlainSyncSigProtocol.acceptGame for passive honest execution (honestSyncSigEnv at C = empty), \
    and, at every corruption set C with recv notin C, for active peer impersonation \
    (forgeSyncSigEnv, never activating any party i != recv) and active MITM message substitution \
    (mitmSyncSigEnv, activating the honest input ports of sender with m0 and peers i notin \
    {sender, recv} with empty before running a locally simulated peer schedule for m1)."

open Cslib.Crypto.Protocols.UC.SyncSig in
register_result "uc-impossibility-syncsig" where
  title := "Plain-model unauthenticated-network UC impossibility and quantitative forgery/MITM \
    trade-off for fsyncSig"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fsyncSig_forgeSyncSigEnv_eq_pure_false,
    eval_exec_fsyncSig_mitmSyncSigEnv_eq_pure_false,
    advantage_forgeSyncSigEnv_eq_acceptProb,
    advantage_mitmSyncSigEnv_eq_acceptProb,
    not_emulatesDummyWithin_fsyncSig,
    not_realizesWithin_fsyncSig,
    not_realizes_fsyncSig
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    DolevStrong1983 Section 4, Canetti2020) proving exact ideal PMF.pure false against fsyncSig \
    for every unbounded simulator Sim whenever sender notin C (both under peer \
    impersonation forgeSyncSigEnv and under active MITM substitution mitmSyncSigEnv with m0 != m1 \
    where honest peers submit round 0 so fsyncSig can legitimately advance rounds), reusing \
    fsyncSigMonitor, exec_fsyncSigMonitor_eq, and syncSigEventGame_eq_pure_false from \
    SyncSigConcrete.lean without duplicating invariants; exact quantitative advantage identities \
    advantage = P.acceptProb; and concrete/asymptotic statistical call-bounded UC impossibility \
    (EmulatesDummyWithin, RealizesWithin, and sharp non-negligible completeness Realizes in \
    not_realizes_fsyncSig). Contrasts with EUF-CMA + fSyncNet \
    realization syncSig_emulatesOn_fsyncSig_admissible in UC/Constructions/SyncSig/Realize.lean. \
    Includes closed non-vacuous private witnesses (3-party 2-hop relay with acceptProb = 1, \
    fractional 2-party protocol with 0 < 1/2 < 1 and active MITM witness, rejecting protocol with \
    acceptProb = 0, and random-nonce handshake with self-relay boundary)."

open Cslib.Crypto.Protocols.UC.SyncSig.TypedPush in
register_result "uc-impossibility-syncsig-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC fsyncSig \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestSyncSigEnv_real_typedPush,
    eval_run_forgeSyncSigEnv_real_typedPush,
    eval_run_mitmSyncSigEnv_real_typedPush,
    eval_run_forgeSyncSigEnv_ideal_typedPush_eq,
    eval_run_mitmSyncSigEnv_ideal_typedPush_eq,
    not_plainSyncSig_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncSig_mitm_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncSig_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    DolevStrong1983 Section 4, Canetti2020) lifting the plain-model unauthenticated-network UC \
    impossibility and active MITM trade-offs for PlainSyncSigProtocol.toProtocol against fsyncSig \
    into the embedded three-role pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. Covers \
    sufficient-fuel (ucPullBridgeFuel) run equivalences for honestSyncSigEnv, forgeSyncSigEnv, \
    mitmSyncSigEnv, and ideal fsyncSig runs (PMF.pure (some false), requiring simulator \
    external-query bound tS and ideal fuel because run distinguishes timeout none from some \
    false), concrete ucTypedPushGame refutations \
    not_plainSyncSig_typedPush_indistinguishableWithin_of_lt and \
    not_plainSyncSig_mitm_typedPush_indistinguishableWithin_of_lt for arbitrary unbounded \
    simulators Sim and arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false), and sharp non-negligible \
    asymptotic per-(C, Z) impossibility not_plainSyncSig_typedPush_negligible. Applies strictly \
    to embedded pull-model \
    wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent or \
    EnvComponent participants or ITM UC (Canetti2020); ucPullBridgeFuel bounds are sufficient \
    rather than per-instance minimal."
