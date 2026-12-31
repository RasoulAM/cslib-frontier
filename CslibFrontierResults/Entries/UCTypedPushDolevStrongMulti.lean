/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiTypedPush

/-!
# Collected results: `UC.TypedPush` pull-bridge lift of multi-session Dolev-Strong broadcast
-/

open Cslib.Crypto.Protocols.UC.DolevStrong in
register_result "uc-typedpush-dolevstrong-multi" where
  title := "Statically typed pull-to-push bridge lift of multi-session word-state Dolev-Strong"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal,
    eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_adv,
    eval_exec_ucTypedPushSystem_multiDSWordProtocol_eq_ideal_of_cap_zero_or_univ,
    typedPush_multiDSWord_dummy_indistinguishableWithin_of_card_le,
    typedPush_multiDSWord_indistinguishableWithin_of_card_le,
    typedPush_multiDSWord_compose_indistinguishableWithin_of_card_le,
    typedPush_multiDSWord_dummy_indistinguishableWithin,
    typedPush_multiDSWord_indistinguishableWithin,
    typedPush_multiDSWord_indistinguishableWithin_of_cap_zero_or_univ,
    not_typedPush_multiDSWord_indistinguishableWithin_of_lt_card,
    typedPush_multiDSWord_broadcastStepProbe_sharp
  ]
  corollaries := [
    isPPT_real_exec_multiDS_execCut_dummy_typedPush,
    isPPT_ideal_exec_multiDS_execCut_dummy_typedPush,
    isPPT_real_exec_multiDS_execCut_typedPush,
    isPPT_ideal_exec_multiDS_execCut_typedPush
  ]
  review := .recorded
  scope := "Independent library-original pull-to-push bridge lifts of multi-session, \
    multi-sender, bounded-payload word-state Dolev-Strong broadcast (multiDSWordProtocol over the \
    local ideal fMultiSyncSigWord hybrid, without the OfEUFCMA modules) into UC.TypedPush's \
    statically typed three-role push wrapper model (ucEnvComp, ucAdvComp, ucProtoComp only; \
    arbitrary native PushComponent adversaries and EnvComponent environments are out of scope, \
    and no equivalence with ITM UC [Canetti2020] is claimed). Fixed n and t with static \
    corruptions; omits the two-value relay cap and O(n^2) communication bound of \
    [DolevStrong1983] Theorem 3. Exact .eval equalities hold at error 0 for C.card <= t or \
    C = Finset.univ with separate real/ideal fuel budgets (Computational.Close follows directly \
    via Computational.Close.of_eval_eq), and for general adversaries A drop ideal fuel to \
    ucPullBridgeFuel bZ 0 (keeping real fuel ucPullBridgeFuel bZ tA) when cap k = 0 or \
    C = Finset.univ because multiDSWordSim is 0-bounded there. Concrete \
    Game.IndistinguishableWithin realizations cover threshold-t dummy and general adversaries, \
    the explicit UC.compose form, dishonest majority (t = n - 1), and the general-adversary \
    0-query ideal-fuel cap-zero-or-univ branch under per-test external-query bounds \
    ProbOracleComp.IsQueryBounded on Z (dishonest-majority general adversaries require \
    Machine.IsBounded (qA k) to also certify ucCompSimBound 2 (qA k)). Profile.execCut strict-PPT \
    lifts transfer closed uniform strict-PPT output laws (arbitrary t and C) on real and ideal \
    executions, inheriting SteadyAdversaryAdmissible and HasPolyRequestCost from \
    CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/MultiExecCut.lean while \
    taking explicit external-query bounds bZ and tA for the pull-to-push bridge (dummy-adversary \
    strict-PPT laws need no extra adversary query bound, with tight real-only fuel \
    ucPullBridgeFuel (bZ k z) 1 on isPPT_real_exec_multiDS_execCut_dummy_typedPush and \
    ucPullBridgeFuel (bZ k z) 2 on isPPT_ideal_exec_multiDS_execCut_dummy_typedPush). Per-C \
    threshold sharpness lifts multiDSEquivTest into ucTypedPushGame (refuting every unbounded \
    simulator Sim at every ideal fuel schedule f2 when t < C.card, C.card + 2 <= n, 0 < cap k, \
    and real fuel meets ucPullBridgeFuel ((t + 1) * (n - C.card + 1) + 5) 1, even at \
    msgCap k = 0). multiDSBroadcastStepProbeEnv proves exact 6-vs-7 real and 8-vs-9 ideal fuel \
    separation (advantage 1 at (7, 8), 0 at (7, 9)), witnessing multiDSWordSim spending 2 \
    external queries in a reachable activation (also at msgCap k = 0)."
