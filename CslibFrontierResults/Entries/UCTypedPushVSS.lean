/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVSS.TypedPush

/-!
# Collected results: statically typed pull-to-push (`UC.TypedPush`) lift for Feldman VSS
-/

register_result "uc-typedpush-vss" where
  title := "Embedded UC.TypedPush pull-bridge lift and fuel sharpness for Feldman VSS"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.UCVSS.isQueryBounded_run_vssProtocol_typedPush,
    Cslib.Crypto.Protocols.UC.UCVSS.isQueryBounded_run_fvss_typedPush,
    Cslib.Crypto.Protocols.UC.UCVSS.eval_exec_vssProtocol_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.UCVSS.eval_exec_vssProtocol_compSim_typedPush_eq,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compSim_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_compose_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_threshold_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_typedPush_of_polyBounded,
    Cslib.Crypto.Protocols.UC.UCVSS.vssProtocol_typedPush_indistinguishable,
    Cslib.Crypto.Protocols.UC.UCVSS.isPPT_exec_vss_typedPush,
    Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_dummy_typedPush_concrete,
    Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_typedPush_concrete,
    Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_dummy_typedPush_close,
    Cslib.Crypto.Protocols.UC.UCVSS.vss_execCut_typedPush_close,
    Cslib.Crypto.Protocols.UC.UCVSS.advantage_vssProtocol_fvssHiding_typedPush_commitLeakTest,
    Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_fvssHiding_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.UCVSS.not_vssProtocol_fvssHiding_typedPush_close,
    Cslib.Crypto.Protocols.UC.UCVSS.vss_typedPush_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.UCVSS.not_vssSim_isExtQueryBounded_one
  ]
  review := .recorded
  scope := "Independent library formulation (original := true, sources := []) lifting the \
    n-party (fsmt, fbc)-hybrid Feldman VSS protocol vssProtocol, ideal fvss (fvssCommitted and \
    fvssHiding), 2-call simulator vssSim, and compSim into the statically typed three-role \
    single-token push bridge TypedPush.ucTypedPushSystem. Applies strictly to embedded pull-model \
    components (ucProtoComp, ucAdvComp, ucEnvComp), not arbitrary native PushComponent or \
    EnvComponent machines; no equivalence with interactive Turing machine UC or external source \
    endpoint is claimed. Fixed-instance (n, dealer, F, G, params, g, codec), single-session, \
    static-corruption, adversary-scheduled model with explicit scheduler fuel ucPullBridgeFuel \
    and query/sampling budgets (and runtime i ∈ C checks inside corruptRouter). Positive \
    realization of fvssCommitted assumes g ≠ 0 and VSSCorruptAdmissible (honest dealer: \
    C.card ≤ params.threshold; corrupt dealer: params.threshold + C.card < n), excluding \
    Finset.univ and over-threshold coalitions, so unrestricted UC.Realizes and \
    Computational.Realizes are not claimed. fvssCommitted leaks s • g (determining s when g ≠ 0 \
    in the unbounded-computation model, and in constant time for fixed finite F, G) and unlocks \
    openedSecret on the first single honest openReq after deliverDeal (weaker on partial openings \
    when C.card < params.threshold). Execution-capped vssExecCutSource / vssExecCutTarget \
    (Profile.execCut) and closed IsPPT encBool lifts additionally require [NeZero n], [Finite G], \
    polynomial-time codec.dec, exact dyadic sampling (∃ k, Fintype.card F ^ params.threshold = \
    2 ^ k), HasPolyRequestCost on Z, uniform strict-PPT auxiliary-input samplers in \
    Computational.Close, SteadyAdversaryAdmissible on general A (dropped in \
    isPPT_exec_vss_typedPush, which certifies output laws via pull equivalence \
    (eval_exec_ucTypedPushSystem) rather than a Turing machine running TypedPush), and an explicit \
    request-uniform Machine.IsExtQueryBounded bound tA on general A (deriving compSim's tA * 2 \
    bound internally, and tA * 2 for compSim (hybridSim (vssSim ...)) A in \
    vssProtocol_compose_typedPush_indistinguishableWithin since hybridSim makes max 1 2 = 2 \
    external queries per activation; for dummyAdversary, vss_execCut_dummy_typedPush_close \
    extracts a polynomial-time-computable bZ from HasPolyRequestCost). Against fvssHiding, \
    commitLeakEnv (C = ∅, 3 external queries plus 1 coin draw) achieves exact advantage 1 / 2 for \
    any Machine.IsExtQueryBounded simulator at sufficient real and ideal fuel, and refutes both \
    Game.IndistinguishableWithin (at sufficient real fuel) and Computational.Close (at eventually \
    sufficient real fuel) for arbitrary simulators (with no Machine.IsExtQueryBounded hypothesis) \
    and arbitrary ideal fuel schedules. \
    vss_typedPush_fuel_sharpness proves exact single-step sharpness of the real-side threshold \
    ucPullBridgeFuel bZ 1 = 4 * bZ + 1 on repeatPushProbeEnv (commitB poll) and advantage 1 \
    against (fvssCommitted, vssSim) for all 2 * bZ + 1 ≤ fuel < 4 * bZ + 1 (0 at 4 * bZ + 1); \
    the ideal-side sufficient bound ucPullBridgeFuel bZ 2 is not claimed tight from init, while \
    not_vssSim_isExtQueryBounded_one shows vssSim's per-activation bound 2 is tight whenever \
    some party is honest."
