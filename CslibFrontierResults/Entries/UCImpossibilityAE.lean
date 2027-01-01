/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption
import CslibFrontier.Crypto.Protocols.UC.Impossibility.AuthenticatedEncryption.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fae`
-/

open Cslib.Crypto.Protocols.UC.AE in
register_result "uc-impossibility-ae-defs" where
  title := "Plain-model unauthenticated-network AE protocol budgets and impersonation \
    environment budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    PlainAEProtocol.toProtocol_isBounded,
    PlainAEProtocol.toProtocol_polyBounded,
    isExtQueryBounded_honestAEEnv,
    isExtQueryBounded_forgeAEEnv,
    isQueryBounded_forgeAEEnv
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) defining the plain-model two-party unauthenticated-network protocol wrapper \
    PlainAEProtocol.toProtocol (independent per-party init0/init1, empty initial network state, \
    no pre-shared key/PKI/CRS/authenticated channel, honest party outputs never overwritten) \
    matching the pull-port (AEInput, AEOutput) interface of fae and faeFixedLen, together with \
    its protocol call budgets and the external/total call budgets of honestAEEnv and forgeAEEnv \
    (external query budget |preSched| + |postSched| + 1 under ProbOracleComp.IsQueryBounded; \
    total call budget t0 + (|preSched| + |postSched| + 1) * (tStep + 1) under \
    OracleComp.IsQueryBounded)."

open Cslib.Crypto.Protocols.UC.AE in
register_result "uc-impossibility-ae" where
  title := "Plain-model unauthenticated-network UC impossibility and quantitative trade-off for \
    ideal symmetric authenticated encryption (fae)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_real_honestAEEnv,
    eval_exec_real_forgeAEEnv,
    eval_exec_fae_forgeAEEnv_eq_pure_false,
    advantage_forgeAEEnv_eq_acceptProb,
    not_emulatesDummyWithin_fae,
    not_realizesWithin_fae,
    not_realizes_fae
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, KatzLindell2020 Section 5.2.1 Definition 5.4) proving exact real-world equality \
    between passive honest relaying (honestAEEnv) and active sender impersonation (forgeAEEnv, \
    which never activates party 0 and simulates sender 0 locally against receiver 1 over \
    step1To0/deliverTo1), exact ideal PMF.pure false against fae validMsg for every simulator S \
    (even unbounded), the exact advantage identity advantage = P.acceptProb, and \
    concrete/asymptotic statistical call-bounded UC impossibility (EmulatesDummyWithin, \
    RealizesWithin, Realizes). Contrasts with pre-shared-key computational realization \
    emulatesOn_aeProtocol in UC/Constructions/UCSymmetricAE.lean. Formalized in the statistical \
    call-bounded UC model (simulators S k C are fixed before Z). Includes closed non-vacuous \
    private witnesses (acceptProb = 1 against faeFixedLen, 0 < acceptProb = 1/2 < 1, a rejecting \
    protocol with acceptProb = 0, and a two-phase random-mask handshake protocol)."

open Cslib.Crypto.Protocols.UC.AE.TypedPush in
register_result "uc-impossibility-ae-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC AE impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestAEEnv_real_typedPush,
    eval_run_forgeAEEnv_real_typedPush,
    eval_run_forgeAEEnv_ideal_typedPush_eq,
    not_plainAE_typedPush_indistinguishableWithin_of_lt,
    not_plainAE_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility for \
    PlainAEProtocol.toProtocol against fae / faeFixedLen into the embedded three-role \
    pull-to-push wrapper ucTypedPushSystem / ucTypedPushGame. Covers sufficient-fuel \
    (ucPullBridgeFuel) run equivalences for honestAEEnv, forgeAEEnv, and ideal fae runs \
    (PMF.pure (some false), requiring simulator external-query bound tS and ideal fuel \
    ucPullBridgeFuel (|pre| + |post| + 1) tS because run distinguishes timeout none from some \
    false), concrete ucTypedPushGame refutation \
    not_plainAE_typedPush_indistinguishableWithin_of_lt for arbitrary unbounded simulators S and \
    arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false), and asymptotic per-(C, Z) \
    impossibility not_plainAE_typedPush_negligible (requiring sender call budgets p0, pStep for \
    Z.PolyBounded and eventual real fuel ucPullBridgeFuel (|pre| + |post| + 1) 1 at []). Applies \
    strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary \
    native PushComponent or EnvComponent participants or ITM UC (Canetti2020); ucPullBridgeFuel \
    bounds are sufficient rather than per-instance minimal."
