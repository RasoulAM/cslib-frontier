/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.TypedPush
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete

/-!
# Collected results: typed-push realizations of `syncSigProtocol` and pull-bridge fuel sharpness
-/

register_result "uc-typedpush-syncsig" where
  title := "Typed-push realizations of syncSigProtocol in the pull-embedded UC port model, with \
    concrete and asymptotic EUF-CMA security"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.bufferedCount_syncSigSim_step_le,
    Cslib.Crypto.Protocols.UC.absorbAdversary_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSigCapSim,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_syncSig_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_syncSigPush_of_exact,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_syncSigPush_fsyncSig_le_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_indistinguishableWithin_of_reduction_within,
    Cslib.Crypto.Protocols.UC.TypedPush.syncSigPush_close_of_eufCma,
    Cslib.Crypto.Protocols.UC.TypedPush.isPPT_syncSigPush
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) in the fixed-party, fixed-round, single-session, static-corruption UC port model. The \
    typed-push systems embed pull-model components only: native push components are out of scope \
    and no equivalence with interactive Turing machine UC is claimed. Budgets count external \
    queries, with private coins free, and are explicit hypotheses (SyncSigPushBudget), not \
    consequences of strict PPT. Covers: (1) syncSigCapSim, which cuts syncSigSim at B κ buffered \
    injections, with budget n + 1 + B κ per activation and program equality after absorption for \
    environments making at most B κ external queries, so the simulator depends on that bound; \
    (2) equality with the pull-model output law for the capped ideal run under SyncSigPushBudget \
    (and for syncSigPushReal at the cap-free real-side budget ucPullBridgeFuel qZ qA via \
    eval_syncSigPushReal) and timeout probability 0 for both runs; (3) advantage at most \
    (n - C.card) times the EUF-CMA success of the explicit forger syncSigForger against \
    fSyncSigWord and fsyncSig (with SyncSigPushBudget required only on (draw κ).eval.support), \
    error 0 on IsExactSyncSigRegime, and a conditional resource form whose reduction admissibility \
    is supplied by the caller; (4) computational closeness under WordSignatureScheme.EUFCMA \
    directly from (absorbAdversary C A Z).IsPPT and Computational.ProtocolCap (without \
    SteadyAdversaryAdmissible or HasPolyRequestCost), and strict-PPT output laws without EUF-CMA \
    on syncSigExecCutSource tests (output laws only, no scheduler or capped-simulator running-time \
    certificate). Protocol-generic fuel sharpness at ucPullBridgeFuel 1 1 = 5 is recorded \
    separately in uc-typedpush-pullbridge-fuel-sharpness."

register_result "uc-typedpush-pullbridge-fuel-sharpness" where
  title := "Sharpness of the one-query scheduler-step threshold ucPullBridgeFuel 1 1 = 5 for \
    pull-embedded UC.TypedPush systems"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_pushProbeEnv_four,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_typedPush_pushProbeEnv_five,
    Cslib.Crypto.Protocols.UC.TypedPush.advantage_ucTypedPushGame_pushProbeEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.not_ucTypedPushGame_indistinguishableWithin_four
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) in the pull-embedded, static-corruption, single-token UC.TypedPush model; no \
    equivalence with interactive Turing machine UC is claimed. For every protocol, the one-query \
    environment pushProbeEnv, and the dummy adversary, the typed-push run times out with \
    probability 1 at 4 scheduler steps and completes with output true from \
    5 = ucPullBridgeFuel 1 1 steps on, giving distinguishing advantage 1 at 4 steps and 0 at 5 \
    steps against every pull-model ideal execution and refuting every error below 1 on any test \
    class admitting pushProbeEnv. The gap is a scheduler timeout, not a protocol attack, and \
    sharpness is shown at the (1, 1) dummy-adversary instance only."
