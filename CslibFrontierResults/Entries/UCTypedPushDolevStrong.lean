/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.TypedPush

/-!
# Collected results: `UC.TypedPush` pull-bridge lift of Dolev–Strong broadcast
-/

register_result "uc-typedpush-dolevstrong" where
  title := "Statically typed pull-to-push bridge lift of UC Dolev–Strong broadcast (fixed n, t)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsProtocol_eq_ideal,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_dummy_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_of_realizesWithin_dolevStrong,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsWordProtocol_eq_ideal_adv,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_stepProbe_sharp,
    Cslib.Crypto.Protocols.UC.DolevStrong.typedPush_dsProtocol_pollProbe_sharp
  ]
  corollaries := [
    Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_ideal_exec_dsWord_execCut_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.DolevStrong.isPPT_real_exec_dsWord_execCut_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsProtocol_honest_complete,
    Cslib.Crypto.Protocols.UC.DolevStrong.eval_exec_ucTypedPushSystem_dsWordProtocol_honest_complete
  ]
  review := .recorded
  scope := "Independent library-original pull-to-push bridge lifts of Dolev-Strong authenticated \
    broadcast over the ideal fsyncSig and fSyncSigWord hybrids into UC.TypedPush's statically \
    typed three-role push wrapper model (ucEnvComp, ucAdvComp, ucProtoComp only; not arbitrary \
    native PushComponent adversaries or EnvComponent environments, and not ITM UC equivalence \
    [Canetti2020]). Fixed n and t with static corruptions; omits the two-value relay cap and \
    O(n^2) communication bound of [DolevStrong1983] Theorem 3. Concrete \
    Game.IndistinguishableWithin bounds hold at error 0 for arbitrary thresholds C.card <= t or \
    C = Finset.univ and dishonest majority t = n - 1 under per-test external-query bounds \
    ProbOracleComp.IsQueryBounded on the environment (the threshold-t general-adversary lift takes \
    a per-activation external-query bound tA k with ideal fuel ucPullBridgeFuel b (tA k * 2), and \
    dishonest-majority typedPush_dsProtocol_indistinguishableWithin retains \
    Machine.IsBounded (qA k) to also certify the composed simulator's total-call bound \
    ucCompSimBound 2 (qA k) with ideal fuel ucPullBridgeFuel b (qA k * 2)), plus dynamic \
    multi-session composition under ucWithinCalls at ideal fuel ucPullBridgeFuel qZ 2 (since \
    dynHybridSim makes at most 2 external queries per activation, sampling per-session initial \
    state privately). Honest completeness on honestBroadcastEnv holds unconditionally at \
    ucPullBridgeFuel ((t + 3) * n + t + 2) 1 via honestBroadcastEnv_isQueryBounded. Word-state \
    dummy and general-adversary simulations hold as exact .eval equalities (Computational.Close \
    follows directly via Computational.Close.of_eval_eq without Profile.execCut hypotheses). \
    Word-state Profile.execCut strict-PPT lifts inherit SteadyAdversaryAdmissible (#5293); dummy \
    execCut strict-PPT lifts take a per-run external-query bound bZ and need no extra adversary \
    query bound (ucPullBridgeFuel (bZ k z) 2 for ideal and tight real-only fuel \
    ucPullBridgeFuel (bZ k z) 1 for real), while general-adversary execCut strict-PPT lifts take \
    an explicit per-activation external-query bound tA k. Sharpness proves exact 4-vs-5 timeout \
    separation attaining ucPullBridgeFuel 1 1 = 5 (dsStepProbeEnv) and exact 2-vs-3 party-port \
    separation (dsPollProbeEnv) for every C (single-query dummy-adversary probes, not arbitrary \
    (bZ, tA))."
