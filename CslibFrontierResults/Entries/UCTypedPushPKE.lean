/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.TypedPush

/-!
# Collected results: lifting `UCPKE` to the `UC.TypedPush` pull bridge
-/

section
open Cslib.Crypto.Protocols.UC.TypedPush

register_result "uc-typedpush-pke" where
  title := "Budgets, IND-CCA2/ExecCut lifts, and fuel-timeout separation for UCPKE in UC.TypedPush"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    pkeProtocol_isBounded,
    pkeSim_isExtQueryBounded,
    not_isExtQueryBounded_one_pkeSim,
    typedPush_advantage_pkeProtocol_eq_cca2,
    typedPush_pkeProtocol_corruptDecryptor_eq,
    typedPush_pkeProtocol_corruptDecryptor_indistinguishableWithin,
    typedPush_pkeProtocol_indistinguishableWithin_of_reduction_within,
    typedPush_pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within,
    typedPush_of_pkeProtocol_execCut_dummy,
    typedPush_of_pkeProtocol_execCut,
    typedPush_of_pkeProtocol_boundedEmulation,
    eval_run_ucTypedPushSystem_pkeKeyGenEnv_real,
    eval_run_ucTypedPushSystem_pkeKeyGenEnv_separation
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) lifting UCPKE (pkeProtocol, fpke, pkeSim, compSim) into the statically typed \
    single-token UC.TypedPush pull bridge (PullBridge, PullBridgeConcrete, Concrete). Applies \
    strictly to embedded pull-model wrappers (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary \
    native PushComponent adversaries or EnvComponent environments, with no ITM UC equivalence \
    claim and no IND-CPA theorem (UCPKE proves INDCCA2On and WordINDCCA2 realizations; concrete \
    scheme witnesses compose directly with typedPush_of_witness in PullBridge). Inherits fpke's \
    single-session pull-port differences from Canetti-Herzog Appendix B.2 Figure 14, sealed-coin \
    black-box port corruption for 0 in C and C = {1}, \
    AdversaryRequestCostBounded/HasPolyRequestCost restrictions on pkeExecCutSource, and \
    PKESavedCoinWithin's conditional algebraic transfer caveat on the _of_reduction_within \
    theorems (not standalone concrete security theorems; #5293). \
    Covers: (1) valid-message-guarded total-call bound max tK tE for pkeProtocol and exact \
    per-activation external-query bound 2 (refuting 1) for pkeSim independent of E's coin-draw \
    cost; (2) the lifted exact 1CCA identity typedPush_advantage_pkeProtocol_eq_cca2 under \
    PKETypedPushFuelWithin; (3) unconditional 0-error corrupt-decryptor (0 in C) and conditional \
    _of_reduction_within concrete bounds (general and WordINDCCA2/fpkeWord); (4) general \
    pkeExecCutSource/pkeExecCutTarget (dummy and compSim) and matched Profile.execCut \
    bounded-emulation transfers with strict-PPT output-law certificates via typedPush_of_witness; \
    and (5) the pkeKeyGenEnv real-vs-ideal fuel-timeout separation for 0 not in C (advantage 1 at \
    fuel 10, collapsing to 0 at fuel 11). Protocol-generic ucPullBridgeFuel 1 1 = 5 sharpness is \
    registered separately in uc-typedpush-pullbridge-fuel-sharpness."

end
