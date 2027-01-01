/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Attestation.TypedPush

/-!
# Collected results: plain-model unauthenticated-network UC impossibility for `fplatQuoteWith`
-/

open Cslib.Crypto.Protocols.UC.Attestation in
register_result "uc-impossibility-attestation" where
  title := "Plain-model unauthenticated-network UC impossibility and quantitative forgery/MITM \
    trade-off for ideal platform attestation (fplatQuoteWith)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_fplatQuoteWith_forgeAttestEnv_eq_pure_false,
    advantage_forgeAttestEnv_eq_forgeProb,
    not_emulatesDummyWithin_fplatQuoteWith,
    not_realizesWithin_fplatQuoteWith,
    not_realizes_fplatQuoteWith
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020, Pass-Shi-Tramer EUROCRYPT 2017) proving exact real-world execution laws at \
    C = empty for PlainAttestProtocol.toProtocol (independent per-party init0/init1 without \
    trusted hardware/PKI/CRS setup, O(1) pair state, honest outputs never overwritten), two-party \
    transcript factorization with zero-loss Bayes-optimal deterministic host-state reconstruction \
    optimalHostState (P.acceptProb <= P.forgeProb), exact ideal PMF.pure false against \
    fplatQuoteWith checkEpoch (both fplatQuote and fplatQuoteNoCounter) for every unbounded \
    simulator S via AttestState.verdict_of_unquoted, exact advantage identity, concrete \
    single-kappa refutations (EmulatesDummyWithin, RealizesWithin), and \
    sharp asymptotic impossibility not_realizes_fplatQuoteWith under non-negligible completeness \
    (not Negligible) and eventual query/schedule bounds (dropping unused send0/recv0 bounds on \
    empty schedules). Contrasts with computational EUF-CMA realization platQuote_close in \
    UC/Constructions/UCAttestation/Realize.lean. Formalized in the statistical call-bounded UC \
    model (local computation unbounded; simulators S k C fixed before Z). Includes closed \
    non-vacuous private witnesses (non-interactive acceptProb = 1, fractional 0 < 1/2 < 1, \
    always-rejecting acceptProb = 0, and three-phase interactive handshake acceptProb = 1)."

open Cslib.Crypto.Protocols.UC.Attestation.TypedPush in
register_result "uc-impossibility-attestation-typedpush" where
  title := "Statically typed pull-bridge (UC.TypedPush) lift of plain-model UC attestation \
    impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_run_honestAttestEnv_real_typedPush,
    eval_run_forgeAttestEnv_real_typedPush,
    eval_run_forgeAttestEnv_ideal_typedPush_eq,
    not_plainAttest_typedPush_indistinguishableWithin_of_lt,
    not_plainAttest_typedPush_negligible
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []; background context: \
    Canetti2020) lifting the plain-model unauthenticated-network UC impossibility for \
    PlainAttestProtocol.toProtocol against fplatQuoteWith checkEpoch (fplatQuote and \
    fplatQuoteNoCounter) into the embedded three-role pull-to-push wrapper ucTypedPushSystem / \
    ucTypedPushGame. Covers sufficient-fuel (ucPullBridgeFuel) run equivalences for \
    honestAttestEnv, forgeAttestEnv, and ideal fplatQuoteWith runs (PMF.pure (some false), \
    requiring Machine.IsExtQueryBounded tS and ideal fuel because run distinguishes timeout none \
    from some false), concrete ucTypedPushGame refutation \
    not_plainAttest_typedPush_indistinguishableWithin_of_lt for arbitrary unbounded simulators S \
    and arbitrary ideal fuel schedules fuelI (using \
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false), and sharp asymptotic per-(C, Z) \
    impossibility not_plainAttest_typedPush_negligible under non-negligible completeness (not \
    Negligible) and eventual query/schedule/real-fuel bounds. Applies strictly to embedded \
    pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent \
    or EnvComponent participants or ITM UC (Canetti2020); ucPullBridgeFuel bounds are sufficient \
    rather than per-instance minimal."
