/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.TypedPush

/-!
# Collected results: statically typed push-semantics (`UC.TypedPush`) PVW08 dual-mode OT
-/

register_result "uc-typedpush-oblivious-transfer" where
  title := "Statically typed pull-bridge (ucTypedPushSystem) PVW08 dual-mode OT realization \
    from DDH across all four static corruption sets with explicit fuel and sampling budgets"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.isQueryBounded_run_ucTypedPushSystem_pvwOT,
    Cslib.Crypto.Protocols.UC.ucTypedPush_pvwOT_concrete_bound,
    Cslib.Crypto.Protocols.UC.ucTypedPush_pvwOT_corruptSender_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.ucTypedPush_pvwOT_close_of_ddh,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_pvwOT_honest_complete,
    Cslib.Crypto.Protocols.UC.eval_run_ucTypedPushSystem_pvwOT_abort_threshold
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) in this library's \
    statically typed three-role pull-to-push embedding ucTypedPushSystem over PushRole and \
    ucWiring (not arbitrary native PushComponent adversaries or environments, and not \
    Canetti's ITM UC model). Covers two-party, single-session, fixed-party static corruption \
    across all four corruption patterns (C = empty, {0}, {1}, {0, 1}) for the fcrs-hybrid \
    fair-coin sanitized protocol pvwOTProtocol F d against fot Bool with simulator \
    compSim (pvwOTSim F d) A under explicit per-run environment query bounds bZ, per-activation \
    adversary external-query bounds tA, and sufficient scheduler fuel ucPullBridgeFuel bZ tA \
    (real) and ucPullBridgeFuel bZ (4 * tA) (ideal): (1) reachable-run sampling-call budgets \
    for both real and simulated ideal ucTypedPushSystem runs for all fuel (given total-call \
    bounds (A kappa C).IsBounded qA and OracleComp.IsQueryBounded (Z kappa z) qZ, using the \
    tight simulator budget 6 * (kappa + |encNat (F.order (d kappa))|) + 1); (2) concrete \
    zero-timeout completion and TV-distance (Game.advantage) bounds of 0 (C = {0, 1}), \
    (F.order (d kappa))⁻¹ + 6 / 2 ^ kappa (C = {0}), and ddhAdv(pvwDDHDistinguisherSampled) \
    + 6 * (F.order (d kappa))⁻¹ + 25 / 2 ^ kappa (0 ∉ C); (3) unconditional statistical \
    Game.IndistinguishableWithin over ucTypedPushGame when sender 0 ∈ C; (4) asymptotic \
    Computational.Close in UC.TypedPush (at shared fuel >= ucPullBridgeFuel (bZ kappa z) \
    (4 * tA kappa)) from PrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)) for strict-PPT \
    adversaries A.IsPPT pvwOTRealNetPort control and environments admitted by \
    (pvwOTSource control).Tests fotBoolPartyPort control A C Z (strict-PPT Z satisfying the \
    reply cap Computational.AdversaryCap), quantifying over uniform strict-PPT auxiliary-input \
    samplers (not non-uniform advice), without assuming ComputableInPolyTime d encUnary F.encDesc \
    (strict-PPT certification of compSim (pvwOTSim F d) A is separate via isPPT_compSim_pvwOTSim \
    when d is polynomial-time computable); and (5) exact honest completeness on honestPVWOTEnv \
    (ucPullBridgeFuel 7 1 = 29) together with a sharp 10 < 11 <= ucPullBridgeFuel 4 1 = 17 \
    timeout and advantage-1 separation on abortPVWOTEnv (C = empty), comparing pvwOTProtocol F d \
    under dummyAdversary directly against (fot Bool).toProtocol with pvwOTSim F d (not wrapped in \
    compSim) at ideal fuel >= ucPullBridgeFuel 4 4."
