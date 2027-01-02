/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.Commitment
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentBinding
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentLaws

/-!
# Collected results: Canetti-Fischlin plain-model impossibility in `UC.TypedPush`
-/

open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-impossibility-commitment-defs" where
  title := "Native push simulator adapter and environments for UC commitment impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pullOfPushSim_polyBounded,
    pushCorruptReceiverEnv_polyBounded,
    pushCorruptCommitterEnv_polyBounded
  ]
  review := .recorded
  scope := "Original library adaptation (original := true, sources := []) supporting the \
    UC.TypedPush lift of UC/Impossibility/Commitment.lean (background context: \
    CanettiFischlin2001 Theorem 6 and Canetti2020; not the full source theorem). Covers the \
    bounded cascade-unrolling adapter pullOfPushSim with polynomial overhead \
    pushSimToPullPoly pS = (pS + 2) * (pS + 1) and the native four-emission environments \
    pushCorruptReceiverEnv (C = {1}) and pushCorruptCommitterEnv (C = {0}), together with their \
    polynomial call/cascade/emission budgets. Model boundaries: single-commit single-open \
    PlainCommitmentScheme; statistical, unbounded-local-computation, call- and cascade-bounded \
    single-token push runtime (not PPT ITM UC)."

register_result "uc-typedpush-impossibility-commitment-laws" where
  title := "Exact execution laws for native UC.TypedPush commitment impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_pushExec_real_pushCorruptReceiverEnv,
    eval_pushExec_fcom_pushCorruptReceiverEnv,
    eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom
  ]
  review := .recorded
  scope := "Original library adaptation (original := true, sources := []) proving exact real, \
    ideal, and man-in-the-middle equivocation execution laws in pushExec for \
    pushCorruptReceiverEnv (C = {1}) and pushCorruptCommitterEnv (C = {0}) over arbitrary \
    cascade-bounded native PushAdversary simulators (including yielding, halting, and \
    multi-round cascading simulators). Model boundaries: single-commit single-open \
    PlainCommitmentScheme; statistical, unbounded-local-computation, call- and cascade-bounded \
    single-token push runtime (not PPT ITM UC); scheduler fuel must meet pushExecFuel 4 (t1 k) \
    (and pushExecFuel 4 0 for the real C = {1} and C = {0} executions)."

register_result "uc-typedpush-impossibility-commitment-binding" where
  title := "Ideal-world binding for arbitrary native UC.TypedPush adversaries against fcom"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one
  ]
  review := .recorded
  scope := "Original library adaptation (original := true, sources := []) proving ideal-world \
    equivocation binding for pushCorruptCommitterEnv against ucPushProtocol fcom.toProtocol {0} \
    over every native PushCommitmentSim S0 (no call, cascade, or halting restriction) and every \
    scheduler fuel. Model boundaries: single-commit single-open PlainCommitmentScheme; \
    statistical, unbounded-local-computation, call- and cascade-bounded single-token push runtime \
    (not PPT ITM UC)."

register_result "uc-typedpush-impossibility-commitment" where
  title := "Canetti-Fischlin plain-model UC bit-commitment impossibility lifted to UC.TypedPush \
    (pull-bridge concrete trade-off and native PushEmulates impossibility)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin,
    acceptProb_add_le_one_add_pushAdvantage,
    not_pushEmulatesDummyWithin_fcom,
    not_pushEmulatesWithin_fcom,
    not_pushEmulates_fcom,
    not_pushEmulates_fcom_of_perfectlyComplete
  ]
  review := .recorded
  scope := "Original library adaptation (original := true, sources := []) lifting \
    UC/Impossibility/Commitment.lean and UC/Impossibility/CommitmentConcrete.lean into \
    UC.TypedPush (background context: CanettiFischlin2001 Theorem 6 and Canetti2020; not the \
    full source theorem). Covers (1) the concrete ucTypedPushGame trade-off \
    acceptProb_add_le_of_ucTypedPushGame_indistinguishableWithin when the four scheduler fuels \
    meet ucPullBridgeFuel 4 _, and (2) native push-semantics impossibility for ucPushProtocol \
    scheme.toProtocol C vs. ucPushProtocol fcom.toProtocol C over arbitrary native PushAdversary \
    simulators (even allowing independent simulators S1 for C = {1} and S0 for C = {0}): \
    quantitative trade-off acceptProb_add_le_one_add_pushAdvantage, and concrete and asymptotic \
    impossibility theorems not_pushEmulatesDummyWithin_fcom, not_pushEmulatesWithin_fcom, \
    not_pushEmulates_fcom, and not_pushEmulates_fcom_of_perfectlyComplete. Model boundaries: \
    single-commit single-open PlainCommitmentScheme; statistical, unbounded-local-computation, \
    call- and cascade-bounded single-token push runtime (not PPT ITM UC); simulators fixed before \
    the environment (not environment-dependent simulators); asymptotic theorem assumes eventual \
    completeness sum at least 1 + c for a constant c > 0; computational UC commitment and general \
    bilateral protocols are out of scope."
