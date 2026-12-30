/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.TypedPush
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PartyOnly

/-!
# Collected results: typed-push (`UC.TypedPush`) lift of VOLE-ACT anonymous credit tokens
-/

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-party-only-environments" where
  title := "Party-port-only environments in typed-push execution (UC.TypedPush): the push and pull \
    output laws agree against every native adversary component"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_execSystem_of_liftParty,
    eval_exec_execSystem_of_liftParty,
    eval_run_execSystem_of_partyOnly,
    eval_exec_execSystem_of_partyOnly,
    eval_run_execSystem_party_eq_none,
    eval_run_execSystem_party_party_eq_none
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption). For an embedded pull environment that queries \
    only the party port, at most b times, the push run of an embedded protocol (ucProtoComp) \
    against any native PushComponent adversary, with no query bound on it, has the output law of \
    the pull execution once 2 * b + 1 scheduler steps are available. The cross-port UC.liftParty \
    form lets the pull adversary live over any adversary port (such as (Unit, Unit)), requiring no \
    nonemptiness assumption on the push adversary's reply type; the same-port QueriesSatisfy form \
    follows by stripping the unused adversary port. The threshold is shown tight \
    for environments opening with one or two party queries (undecided with probability 1 below 3, \
    respectively 5, steps). Environments are embedded, not native EnvComponent participants; no \
    equivalence with interactive Turing machine UC (Canetti2020) is claimed."

open Cslib.Crypto.Protocols.UC.TypedPush in
register_result "uc-typedpush-anonymous-credit-token" where
  title := "Typed-push (UC.TypedPush) lift of static-corruption VOLE-ACT anonymous credit tokens: \
    push-native spend-authorization soundness, and separation from the ideal functionality fact \
    against every native push simulator"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    mem_support_runFull_voleACTPushSystem_inv,
    voleACTPushSystem_pollPendingSpend_authorized,
    voleACT_typedPush_spendAuthSoundness_succWithin,
    voleACT_typedPush_spendAuthSoundness_execCut,
    isQueryBounded_run_voleACT_typedPush,
    isQueryBounded_run_fact_typedPush,
    isPPT_real_exec_voleACT_typedPush_execCut,
    isPPT_ideal_exec_fact_typedPush_of_cost,
    isPPT_ideal_exec_fact_typedPush_execCut,
    ucTypedPushGame_factSpendOrderEnv,
    fact_typedPush_spendOrderSwap_indistinguishableWithin,
    advantage_voleACT_fact_typedPush_immediateIssue,
    advantage_voleACT_fact_typedPush_stmtBound,
    not_voleACT_fact_typedPush_immediateIssue_indistinguishableWithin_lt,
    not_voleACT_fact_typedPush_stmtBound_indistinguishableWithin_lt,
    not_voleACTPushEmulatesFactOn_mono,
    not_voleACTPushEmulatesFactOn_execCut_immediateIssue,
    not_voleACTPushEmulatesFactOn_execCut_stmtBound
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed; no computational hardness assumption) lifting the VOLE-ACT protocol voleACTProtocol \
    and the ideal functionality fact into the statically typed three-role push runtime. Fixed \
    n + 1 parties, single session, static corruption (C : Finset (Fin (n + 1))); the protocol and \
    functionality are embedded pull components (ucProtoComp), and no equivalence with interactive \
    Turing machine UC (Canetti2020) is claimed. Covers: (1) the execution \
    invariant VOLEACTFullInv and 0-error (V4) spend authorization against every native push \
    adversary and environment, with no query or fuel hypothesis, and its Profile.execCut form with \
    zero timeout and a closed strict-PPT output law; (2) sampling budgets and closed strict-PPT \
    output laws for embedded adversaries, simulators, and environments with explicit \
    external-query bounds and ucPullBridgeFuel step budgets; (3) 0-error immediate spend-order \
    anonymity of fact started from a given state, for FactPollSpendOnly suffixes only; and (4) \
    separation of voleACTProtocol from fact by a two-query environment (the issuer sees issuance \
    requests immediately in fact but only after delivery in the protocol) and a one-query \
    environment (cfg.stmtBound rejects a request fact admits): exact advantage 1 from ideal fuel \
    5, respectively 3, and 0 below, against every native simulator and over every control port \
    (no nonemptiness assumption on the control reply type), hence unconditional non-emulation on \
    the ExecCap-restricted source profile (voleACTExecCutSource n control).andTester (ExecCap ...) \
    with no computability or PPT hypothesis on cfg (subsuming voleACTExecCutSource, \
    voleACTExecCutTarget, and Profile.all via not_voleACTPushEmulatesFactOn_mono). \
    The separations concern this formulation of fact and are not attacks on the published \
    VOLE-ACT protocol; no simulator and no UC realization of fact is claimed."
