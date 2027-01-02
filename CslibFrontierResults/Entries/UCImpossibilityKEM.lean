/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.KEM.TypedPush

/-!
# Collected results: statistical call-bounded UC KEM impossibility trade-offs
-/

register_result "uc-impossibility-kem-plain" where
  title := "Statistical call-bounded UC impossibility trade-offs against \
    ideal KEM (fkem) at C = empty"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.correctProb_le_maxAtom_add_advantage,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fkem,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fkem,
    Cslib.Crypto.Protocols.UC.not_realizes_fkem,
    Cslib.Crypto.Protocols.UC.not_realizes_fkemUniform
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.PlainKEMScheme.toProtocol_polyBounded,
    Cslib.Crypto.Protocols.UC.eval_exec_honestKEMEnv_toProtocol,
    Cslib.Crypto.Protocols.UC.isQueryBounded_kemSessionGuessEnv,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_kemSessionGuessEnv,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fkem_sessionGuess_le,
    Cslib.Crypto.Protocols.UC.succProbability_exec_fkemUniform_sessionGuess_le,
    Cslib.Crypto.Protocols.UC.isQueryBounded_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.eval_exec_real_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.exists_mapPredictor
  ]
  review := .recorded
  scope := "Library-original statistical (unbounded-local-computation) call-bounded UC \
    lower bounds \
    and impossibility theorems for the PlainKEMScheme.toProtocol wrapper against the pull-port \
    ideal UC KEM functionality fkem at static corruption set C = empty (no corrupted parties) in \
    the statistical call-bounded UC execution model (UC.EmulatesWithin, UC.RealizesWithin, \
    UC.Realizes; static simulators fixed before the environment; unbounded local computation). \
    In PlainKEMScheme.toProtocol, deliverKeyGen ignores its parameter so receiver 0 always outputs \
    its own sampled pk0; the constant-budget (6 queries, 0 private samples) MAP predictor \
    keyPredictEnv gives correctProb kappa <= maxAtom + advantage (statistical impossibility only, \
    distinct from computational PPT IND-CCA realization, because environment forwarding of pk0 to \
    1.encap pk0 acts as an authenticated key channel). Closed witnesses in KEM.lean instantiate \
    echoKEMScheme (correctProb = 1 vs maxAtom = 1/4) and randKEMScheme (threshold-boundary witness \
    with correctProb = maxAtom = 1/4; does not claim Game.advantage = 0 or realization of \
    fkemUniform)."

register_result "uc-impossibility-kem-typedpush" where
  title := "UC.TypedPush lift and 16-step low-fuel lower bound for UC KEM impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.correctProb_le_maxAtom_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_keyPredictEnv_lowFuel
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPush_sessionGuess,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_ucTypedPush_sessionGuess_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_ucTypedPush_keyPredictEnv,
    Cslib.Crypto.Protocols.UC.TypedPush.hasMinDummyStepsFor_keyPredictEnv
  ]
  review := .recorded
  scope := "Lifts the statistical call-bounded UC KEM quantitative lower bound for \
    PlainKEMScheme.toProtocol into the statically typed three-role push embedding \
    UC.TypedPush.ucTypedPushSystem over embedded pull-model wrappers (ucAdvComp, ucEnvComp) only; \
    arbitrary native push components are out of scope. Certifies exact output equivalence and zero \
    timeout at sufficient fuel kemDummyFuel = ucPullBridgeFuel 6 1 = 25 (since private draws \
    inside setup and guess cost 0 external queries), reachable-run sampling-call budgets, and a \
    16-step low-fuel lower bound (matching the exact HasMinDummyStepsFor count) with zero timeout \
    at kemDummyFuel = 25 under UC.dummyAdversary for keyPredictEnv."
