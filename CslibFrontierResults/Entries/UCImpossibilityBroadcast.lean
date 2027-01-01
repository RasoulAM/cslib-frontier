/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Impossibility.Broadcast.TypedPush

/-!
# Collected results: Plain-model impossibility of 3-party UC Byzantine broadcast
-/

register_result "uc-impossibility-broadcast-hexagon" where
  title := "Plain-model 3-party broadcast hexagon coupling and cut environment budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.closeEval_runCutRounds_eq_hexRoundsFrom,
    Cslib.Crypto.Protocols.UC.eval_exec_real_bcastEnvs
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_bcastEnvs,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_bcastEnvs
  ]
  review := .recorded
  scope := "Defines R-round plain-model 3-party synchronous broadcast protocols \
    (PlainBroadcastProtocol, arbitrary finite round count rounds kappa, independent per-party \
    private coins, pairwise private authenticated point-to-point synchronous channels, no PKI, \
    CRS, or shared setup) and their UC protocol embedding PlainBroadcastProtocol.toProtocol. \
    Constructs the 6-node Fischer-Lynch-Merritt hexagon ring execution (hexExec) and three \
    hexagon-cut environments bcastAgr0Env (C = {0}), bcastVal1Env (C = {1}), and bcastVal2Env \
    (C = {2}) with uniform total-call budget 4 * qInit + R * (4 * qUpd + 3) + 2 and uniform \
    external-query budget 3 * R + 2, and proves exact real-world distribution coupling to the \
    three marginals of the single probability space hexExec."

register_result "uc-impossibility-broadcast-psl" where
  title := "Plain-model impossibility of 3-party UC Byzantine broadcast (n = 3, t = 1)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.eval_exec_fbc_bcastEnvs,
    Cslib.Crypto.Protocols.UC.hexTerm_add_le_one_add_advantage,
    Cslib.Crypto.Protocols.UC.hexTerm_add_le_of_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_fbc,
    Cslib.Crypto.Protocols.UC.not_realizesWithin_fbc,
    Cslib.Crypto.Protocols.UC.not_realizes_fbc
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.not_realizes_fbc_of_terminating
  ]
  review := .recorded
  scope := "Original UC formalization of the Pease-Shostak-Lamport (1980) and \
    Fischer-Lynch-Merritt (1986) plain-model impossibility of 3-party single-sender Byzantine \
    broadcast tolerating 1 static corruption targeting fbc 3 0 Bool. Proves unconditional \
    ideal-world zero acceptance for all three hexagon-cut environments against arbitrary (even \
    unbounded and environment-dependent) simulators S0, S1, S2, the tight quantitative trade-off \
    hexTermOne + hexTermTwo <= 1 + adv0 + adv1 + adv2, the concrete Game.IndistinguishableWithin \
    trade-off under pointwise call budgets, and concrete (EmulatesDummyWithin, RealizesWithin) \
    and asymptotic (Realizes) impossibility in the library's call-bounded statistical UC model \
    (oracle calls and private samples bounded rather than Turing-machine runtime; protocols \
    restricted to synchronous finite-round PlainBroadcastProtocol without PKI or setup)."

register_result "uc-impossibility-broadcast-typedpush" where
  title := "UC.TypedPush lift of plain-model 3-party UC Byzantine broadcast impossibility"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_real_bcastEnvs,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_fbc_bcastEnvs,
    Cslib.Crypto.Protocols.UC.TypedPush.hexTerm_add_le_one_add_typedPush_advantage,
    Cslib.Crypto.Protocols.UC.TypedPush.hexTerm_add_le_of_typedPush_indistinguishableWithin
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_fbc_of_terminating
  ]
  review := .recorded
  scope := "Lifts the plain-model 3-party UC Byzantine broadcast impossibility trade-off into \
    UC.TypedPush's statically typed three-role push runtime (ucTypedPushSystem, ucTypedPushGame). \
    Real-world pull-to-push equality holds at sufficient scheduler fuel \
    bcastTypedPushFuel R = ucPullBridgeFuel (3 * R + 2) 1 = 12 * R + 9 independent of local \
    sampling bounds, while ideal-world zero acceptance against fbc 3 0 Bool holds unconditionally \
    at every fuel with no simulator query-bound hypothesis. Applies strictly to embedded \
    pull-model wrappers (ucEnvComp, ucAdvComp, ucProtoComp), not arbitrary native PushComponent \
    adversaries or EnvComponent environments; ucTypedPushGame theorems fix one simulator family S \
    receiving the static corruption set C inside UCTest."
