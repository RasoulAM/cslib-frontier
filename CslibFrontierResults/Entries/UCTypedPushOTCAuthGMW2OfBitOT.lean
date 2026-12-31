/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.AuthGMW2TypedPushOfBitOT

/-!
# Collected results: `UC.TypedPush` two-party authenticated GMW over bit OT
-/

register_result "uc-typedpush-otc-authgmw2-of-bitot" where
  title := "Synchronous-barrier intermediate step: statically typed pull-bridge \
    (ucTypedPushSystem) unconditional realization of two-party fAuthGMWWord 2 over ideal bit OT \
    alone, with sharp simulator external-query budgets and asymmetric fuel thresholds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_authGMW2WordSimOfBitOT_sub_zero,
    Cslib.Crypto.Protocols.UC.isExtQueryBounded_authGMW2WordSimOfBitOT,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_authGMW2WordSimOfBitOT_empty_zero,
    Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_authGMW2WordSimOfBitOT_singleton_two,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_concrete_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_indist_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_indist_of_exact_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_callSource_bound_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_source_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.ucTypedPush_authGMW2OfBitOT_execCut_witness_of_syncBarrier,
    Cslib.Crypto.Protocols.UC.isPPT_real_exec_ucTypedPush_authGMW2OfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_ucTypedPush_authGMW2OfBitOT_of_cost,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_authGMW2OfBitOT_univ_threshold,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPush_authGMW2OfBitOT_finalize_threshold
  ]
  review := .recorded
  scope := "Original intermediate step, with no \
    computational hardness assumptions, in this library's statically typed three-role pull-to-push \
    embedding ucTypedPushSystem (not native PushComponent adversaries or EnvComponent \
    environments, not adaptive corruptions, not Computational.Realizes or \
    Computational.BoundedEmulation, and not Canetti's ITM UC model). Covers two parties, one \
    session, static corruption C : Finset (Fin 2), ideal fot Bool alone (including \
    (fot Bool).embedPair 1 0 _ for 1 -> 0 bit OT; no OT reversal), inline authenticated channels, \
    adversary-supplied challenge-delivery bit lists, and the monolithic finalizeWire synchronous \
    barrier and Finset.Nonempty-gated abort inherited from authGMW2HybridWord. Covers: (1) zero \
    external queries on every nested subroutine activation (without unfolding \
    hComMulWordSimOfBitOT), per-activation external-query budget \
    authGMW2WordSimOfBitOTExtBound C (0 for univ, 1 for empty, 3 for singleton, independent of \
    kappa and cap), and pre-state sharpness refutations at empty (refuting 0 via startWire) and \
    singleton C (refuting 2 via an explicit sendOpen pre-state; reachability from init not \
    claimed) whenever 0 < cap kappa (at cap kappa = 0 all wire guards fail, yielding 0 at empty \
    and at most 1 on abort at singleton C); total sampling-call Machine.IsBounded bounds are \
    omitted; (2) pointwise zero-timeout and advantage upper bounds (authGMW2OfBitOTTotalErr at \
    coin-free count max tA 1 * bZ, authGMW2OfBitOTErr when C != {1}, and committed-AND soundness \
    alone when (0 : Fin 2) in C <-> (1 : Fin 2) in C) with separate real/ideal fuels, plus \
    Game.IndistinguishableWithin transfers; (3) call-indexed (authGMW2OfBitOTCallSource, bounds \
    only on sampler support), uncapped (authGMW2OfBitOTSource), and Profile.execCut \
    (authGMW2WordOfBitOTExecCutSource to authGMWExecCutTarget) transfers inheriting \
    ComputableInPolyTime cap encUnary encUnary, SteadyAdversaryAdmissible, uniform unary \
    WordInterface.requestCost bounds over all reply sequences, uniform strict-PPT samplers, and \
    pull-model ExecCap, with external-query bounds kept strictly inside Computational.Close rather \
    than gating target Tests, plus steadiness-free IsPPT encBool output laws transferred via \
    equality of output distributions rather than a Turing machine running the push scheduler; and \
    (4) asymmetric fuel-timeout separations: ideal 2 vs. 3 against real 4 vs. 5 at C = univ on \
    pushProbeEnv, and ideal 8 vs. 9 against real 10 vs. 11 at C = {1 - i} with 0 < cap kappa on \
    the 3-query authGMW2FinalizeProbeEnv i (ideal run stated against (fAuthGMW 2 cap).toProtocol \
    since fAuthGMWWord is not @[expose]; eval_exec_fAuthGMWWord_eq equates the pull-model runs; \
    finalizeWire returns without querying because agmwSimFinalizeOkWord requires a peer hComMul \
    opening of slot 1; timeout gaps, not protocol attacks)."
