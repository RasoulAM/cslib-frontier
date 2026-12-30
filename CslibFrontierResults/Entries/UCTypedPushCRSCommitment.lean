/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of UC commitment in the CRS model
-/

register_result "uc-typedpush-crs-commitment" where
  title := "Typed-push (UC.TypedPush pull-bridge) realization of static-corruption UC commitment \
    in the CRS model, with concrete fuel and query budgets and fuel sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_crsCommit_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_fcom_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fcom_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.closeTo_run_crsCommit_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.crsCommit_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.crsCommit_typedPush_corrupt_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.crsCommit_typedPush_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.TypedPush.crsCommit_typedPush_dummy_execCut_of_ddh,
    Cslib.Crypto.Protocols.UC.TypedPush.crsCommit_typedPush_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.TypedPush.not_crsCommit_typedPush_indistinguishableWithin_four
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []; no external theorem \
    claimed) lifting the CRS-hybrid dual-mode DDH commitment crsCommitProtocol realizing fcom into \
    the statically typed three-role pull-bridge embedding ucTypedPushSystem. Covers: (1) \
    reachable-run sampling budgets, from a budget of 3 * crsCommitExpCoins calls per activation of \
    the protocol and of crsCommitSim, and zero ideal-side timeout probability at fuel \
    ucPullBridgeFuel bZ (tA * 2) (real-side zero timeout at ucPullBridgeFuel bZ tA follows \
    directly from eval_run_ucTypedPushSystem_none_eq_zero); (2) total-variation and \
    Game.IndistinguishableWithin bounds at every static corruption set C : Finset (Fin 2): 0 for \
    {0, 1}, 1/q + 2^-k for {0} with q the group order, and the DDH advantage of the \
    explicit distinguisher fixedCRSRun plus 7 * 2^-k for the empty set and {1}, with its supremum \
    over admitted tests (crsCommitDDHError) in the uniform bound (a reduction bound without a \
    hardness hypothesis; no running-time bound for fixedCRSRun is derived there); (3) \
    computational closeness under the DDH assumption with a deterministic polynomial-time \
    group-description setup d (from the unary security parameter) for strict-PPT adversaries, \
    environments, and auxiliary-input samplers, with crsCommitSource requiring \
    Computational.AdversaryCap on tests for general adversaries (automatic for dummyAdversary), \
    and admission into the Computational.Profile.execCut target \
    fcomExecCutTarget; and (4) fuel sharpness on a one-query probe with the dummy adversary: \
    timeout probability 1 at fuel 4 and 0 at fuel 5 = ucPullBridgeFuel 1 1, with real-vs-ideal \
    advantage 1 at real fuel 4. Model boundaries: embedded pull-model components only (ucEnvComp, \
    ucAdvComp, ucProtoComp), not arbitrary native push adversaries or environments; fixed two \
    parties, single session, static corruption, local non-global fcrs, authenticated 0 to 1 \
    channel, approximate exponent sampling; scheduler fuel and external-query bounds are explicit \
    hypotheses, since strict-PPT eligibility alone does not supply query bounds; no equivalence \
    with interactive Turing machine UC (Canetti2020) is claimed."
