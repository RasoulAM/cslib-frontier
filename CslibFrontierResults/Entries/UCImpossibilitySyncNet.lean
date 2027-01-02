/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Real
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.Ideal
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet
import CslibFrontier.Crypto.Protocols.UC.Impossibility.SyncNet.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fSyncNet`
-/

open Cslib.Crypto.Protocols.UC.SyncNetImpossibility in
register_result "uc-impossibility-syncnet-defs" where
  title := "Plain-model unauthenticated-network fSyncNet protocol budgets and MITM \
    environment budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainSyncNetProtocol.toProtocol_polyBounded,
    isExtQueryBounded_honestEnv,
    isExtQueryBounded_forgeEnv,
    isExtQueryBounded_mitmEnv,
    isQueryBounded_forgeEnv,
    isQueryBounded_mitmEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, DolevStrong1983) defining the plain-model n-party unauthenticated-network \
    protocol wrapper PlainSyncNetProtocol.toProtocol (independent per-party initMap, empty initial \
    network state, unauthenticated step/deliver queries, honest party outputs never overwritten, \
    no local-I/O backdoors) matching the pull-port (SyncNetIn W, SyncNetOut n W) interface of \
    fSyncNet n rounds W, together with its protocol call budgets and the external/total call \
    budgets of honestEnv, forgeEnv, and mitmEnv."

open Cslib.Crypto.Protocols.UC.SyncNetImpossibility in
register_result "uc-impossibility-syncnet-real" where
  title := "Exact real-world execution laws for honestEnv, forgeEnv, and two-session mitmEnv \
    against plain-model fSyncNet protocols"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_honestEnv,
    eval_exec_real_forgeEnv,
    eval_exec_real_mitmEnv,
    succProbability_exec_real_mitmEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, DolevStrong1983 Section 4) proving exact real-world execution laws against \
    PlainSyncNetProtocol.toProtocol and dummyAdversary at C = empty: honestEnv and forgeEnv both \
    match acceptGame exactly, and two-session mitmEnv matches the independent conjunction of two \
    sessions (with success probability acceptProb A * acceptProb B)."

open Cslib.Crypto.Protocols.UC.SyncNetImpossibility in
register_result "uc-impossibility-syncnet-ideal" where
  title := "Ideal-world PMF.pure false refutations against fSyncNet for single-session and \
    two-session MITM environments"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fSyncNet_forgeEnv_pkt_eq_pure_false,
    eval_exec_fSyncNet_forgeEnv_pki_eq_pure_false,
    eval_exec_fSyncNet_mitmEnv_subst_eq_pure_false,
    eval_exec_fSyncNet_mitmEnv_pki_eq_pure_false
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, DolevStrong1983 Section 4) proving that every simulator S (even unbounded) \
    paired with fSyncNet n rounds W at C = empty outputs PMF.pure false against forgeEnv (packet \
    and PKI impersonation) and two-session mitmEnv (packet substitution and PKI equivocation), \
    via execMachine_ideal_invariant_of_mem_support_runFrom."

open Cslib.Crypto.Protocols.UC.SyncNetImpossibility in
register_result "uc-impossibility-syncnet" where
  title := "Plain-model unauthenticated-network UC impossibility and quantitative MITM trade-offs \
    for fSyncNet"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    advantage_forgeEnv_pkt_eq_acceptProb,
    advantage_forgeEnv_pki_eq_acceptProb,
    advantage_mitmEnv_subst_eq_mul,
    advantage_mitmEnv_pki_eq_mul,
    not_emulatesDummyWithin_fSyncNet_pkt,
    not_realizesWithin_fSyncNet_pkt,
    not_realizes_fSyncNet_pkt,
    not_emulatesDummyWithin_fSyncNet_pki,
    not_realizes_fSyncNet_pki,
    not_emulatesDummyWithin_fSyncNet_subst,
    not_emulatesDummyWithin_fSyncNet_pki_equiv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, DolevStrong1983 Section 4) proving exact advantage identities (acceptProb for \
    single-session packet and PKI impersonation; acceptProb A * acceptProb B for two-session MITM \
    packet substitution and PKI equivocation) and concrete and asymptotic statistical call-bounded \
    UC impossibility (EmulatesDummyWithin, RealizesWithin, Realizes). Formalized in the \
    statistical call-bounded UC model (simulators S k C are fixed before Z); also includes closed \
    private witnesses for deterministic forwarding (acceptProb = 1 for n = 2 and n = 3), \
    half-forwarding (0 < acceptProb = 1/2 < 1, MITM advantage 1/4), rejecting (acceptProb = 0), \
    and two-phase random-mask handshake (acceptProb = 1) protocols."

open Cslib.Crypto.Protocols.UC.SyncNetImpossibility.TypedPush in
register_result "uc-impossibility-syncnet-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC fSyncNet \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestEnv_real_typedPush,
    eval_run_forgeEnv_real_typedPush,
    eval_run_mitmEnv_real_typedPush,
    not_plainSyncNet_pkt_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncNet_pki_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncNet_subst_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncNet_pki_equiv_typedPush_indistinguishableWithin_of_lt,
    not_plainSyncNet_pkt_typedPush_negligible,
    not_plainSyncNet_subst_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility for \
    PlainSyncNetProtocol.toProtocol against fSyncNet n rounds W into the embedded three-role \
    pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. Covers sufficient-fuel \
    (ucPullBridgeFuel) real run equivalences for honestEnv, forgeEnv, and mitmEnv, concrete \
    ucTypedPushGame refutations for arbitrary unbounded simulators S and arbitrary ideal fuel \
    schedules fuelI (using eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false), and \
    asymptotic per-(C, Z) impossibilities not_plainSyncNet_pkt_typedPush_negligible and \
    not_plainSyncNet_subst_typedPush_negligible. Applies strictly to embedded pull-model wrappers \
    (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent or EnvComponent \
    participants or ITM UC (Canetti2020); ucPullBridgeFuel bounds are sufficient rather than \
    per-instance minimal."
