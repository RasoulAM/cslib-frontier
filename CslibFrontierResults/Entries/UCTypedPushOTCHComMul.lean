/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMul.TypedPush

/-!
# Collected results: statically typed push-semantics (`UC.TypedPush`) committed multiplication
-/

register_result "uc-typedpush-otc-hcom-mul" where
  title := "Statically typed pull-bridge (ucTypedPushSystem) unconditional realization of \
    two-party XOR-homomorphic commitment with committed multiplication over ideal committed-AND \
    and string OT, with explicit fuel budgets and an exact homomorphic-opening fuel threshold"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_hComMulSim,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_hComMulSimWord,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_hComMulSim_three,
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_hComMul,
    Cslib.Crypto.Protocols.UC.ucTypedPush_hComMul_concrete_bound,
    Cslib.Crypto.Protocols.UC.ucTypedPush_hComMul_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.ucTypedPush_hComMulWord_execCut_concrete_bound,
    Cslib.Crypto.Protocols.UC.ucTypedPush_hComMulWord_execCut_witness,
    Cslib.Crypto.Protocols.UC.isPPT_exec_ucTypedPushSystem_hComMulWord_execCut,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_hComMul_xorOpen_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_hComMulWord_xorOpen_threshold
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) in this library's statically \
    typed three-role pull-to-push embedding ucTypedPushSystem (not native PushComponent \
    adversaries or EnvComponent environments, not adaptive corruptions, and not Canetti's ITM UC \
    model). Two parties, one outer session, static corruption across all four sets, over ideal \
    fHComAnd (mulExtCap cap) and (fotFixedLen mulOTLen).multiSession MulOTSID or their word-state \
    versions; the bit-OT instantiation hComMulProtocolOfFot is not lifted. No hardness \
    assumption. Covers: (1) external-query budget 4 per activation for hComMulSim and \
    hComMulSimWord, with budget 3 refuted for hComMulSim; (2) sampling-call budgets of real and \
    ideal runs at every fuel; (3) zero timeout probability at fuel ucPullBridgeFuel bZ tA (real) \
    and ucPullBridgeFuel bZ (4 * tA) (ideal), advantage at most \
    cap kappa * (kappa + 2) * 2^-(kappa + 1), and exact equality when both parties are honest or \
    both corrupted; (4) RuntimeBudget-indexed and asymptotic transfers for hComMulWordProtocol \
    from hComMulExecCutSource (SteadyAdversaryAdmissible adversaries, environments with a \
    polynomial-time computable unary request-cost bound, uniform auxiliary-input samplers) into \
    the Profile.execCut target hComMulExecCutTarget, where ExecCap is certified for the \
    pull-model execution; (5) strict-PPT output laws transferred through equality of output \
    distributions; and (6) for the five-query honest environment hComMulXorOpenEnv at C = empty \
    and 2 <= cap kappa, timeout with probability 1 at every fuel up to 12 and acceptance with \
    probability 1 from fuel 13 on. The honest run in (6) covers two commitments and the opening \
    of their XOR, not a multiplication session."
