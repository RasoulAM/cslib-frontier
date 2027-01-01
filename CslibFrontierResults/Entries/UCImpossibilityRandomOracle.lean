/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Impossibility.RandomOracle.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fro`
-/

open Cslib.Crypto.Protocols.UC.RO in
register_result "uc-impossibility-ro" where
  title := "Plain-model unauthenticated-network UC impossibility and consistency-vs-\
    unpredictability trade-off for ideal local random oracle (fro)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    one_sub_le_advantage_splitViewROEnv_add_predictROEnv,
    not_emulatesDummyWithin_fro,
    not_realizesWithin_fro,
    not_realizes_fro,
    not_realizes_froDyadic
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, CanettiDPW2007) proving the completeness-free quantitative trade-off 1 - pMax \
    <= adv(splitViewROEnv) + adv(predictROEnv) against fro 2 sample for every unbounded \
    simulator S at C = empty, concrete single-kappa and asymptotic statistical call-bounded UC \
    impossibility (EmulatesDummyWithin, RealizesWithin, Realizes whenever fun kappa => 1 - \
    pMax kappa is non-negligible, with no protocol call-budget hypotheses via zero-coin 2-query \
    directSplitROEnv and 1-query classical-mode guessROEnv), and the sharp threshold 1 <= bits \
    kappa infinitely often for froDyadic 2 Query bits. Formalized in the statistical call-bounded \
    UC model at static corruption set C = empty with simulators S kappa C fixed before the \
    environment Z (does not cover environment-dependent simulators or computational ITM UC). \
    Includes closed non-vacuous private witnesses (honest-consistent uniform relay protocol, \
    constZeroROProtocol, rejecting protocol, halfConstROProtocol with splitAgreeProb = 1/4, and \
    two-phase random-mask handshake protocol with non-trivial recv0)."

open Cslib.Crypto.Protocols.UC.RO.TypedPush in
register_result "uc-impossibility-ro-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC random-oracle \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    one_sub_le_advantage_typedPush_splitView_add_predict,
    not_plainRO_typedPush_indistinguishableWithin_of_lt,
    not_plainRO_typedPush_negligible,
    not_plainRO_typedPush_negligible_froDyadic
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility and 1 - pMax \
    consistency-vs-unpredictability trade-off for TwoPartyPlainProtocol.toProtocol against fro / \
    froDyadic into the embedded three-role pull-to-push wrapper ucTypedPushSystem / \
    ucTypedPushGame. Covers the unconditional concrete ucTypedPushGame trade-off, concrete \
    IndistinguishableWithin refutation, and asymptotic statistical impossibility at static \
    corruption set C = empty with simulators S and ideal fuel schedules fuelI fixed before \
    (C, Z) (for every S, not for all C, Z ...; arbitrary unbounded S and arbitrary fuelI using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false and \
    eval_run_ucTypedPushSystem_some_le, with no protocol call-budget, simulator query-bound, or \
    ideal fuel assumptions, for non-negligible 1 - pMax and sharp 1 <= bits kappa infinitely \
    often for froDyadic). Does not cover environment-dependent simulators, arbitrary native \
    PushComponent or EnvComponent participants outside the pull bridge, or ITM UC (Canetti2020); \
    ucPullBridgeFuel bounds (from Machine.IsExtQueryBounded) are sufficient rather than \
    per-instance minimal."
