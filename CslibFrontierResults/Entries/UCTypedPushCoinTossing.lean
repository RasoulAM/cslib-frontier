/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.TypedPush

/-!
# Collected results: typed-push (`UC.TypedPush`) realization of commitment-hybrid coin tossing
-/

register_result "uc-typedpush-cointossing" where
  title := "Typed-push (UC.TypedPush pull-bridge) realization of commitment-hybrid Blum coin \
    tossing with concrete fuel/query budgets and fuel-timeout sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_coinToss_dummy_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_fcoin_sim_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_coinToss_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.isQueryBounded_run_fcoin_compSim_typedPush,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_coinToss_dummy_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fcoin_sim_typedPush_none_eq_zero,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_coinToss_dummy_typedPush_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_coinToss_compSim_typedPush_eq,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_compSim_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_compose_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_compose_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_roCommit_dummy_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_roCommit_typedPush_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_typedPush_of_emulatesWithin,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_typedPush_of_emulates,
    Cslib.Crypto.Protocols.UC.TypedPush.coinToss_typedPush_fuel_sharpness
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []) lifting commitment-hybrid \
    Blum coin tossing (coinTossProtocol, CoinTossing/Concrete.lean, Certificates.lean) into this \
    library's statically typed three-role pull-bridge embedding ucTypedPushSystem \
    (TypedPush/PullBridge.lean, PullBridgeConcrete.lean, Concrete.lean). \
    Covers: (1) reachable-run sampling budgets and zero-timeout completion at sufficient scheduler \
    fuel ucPullBridgeFuel for dummy, coinTossSim, arbitrary qA-bounded, and compSim executions; \
    (2) exact zero-error PMF equality (taking only external-query bounds \
    Machine.IsExtQueryBounded qA and 4 * qA on compSim coinTossSim A; sampled \
    UC.Computational.Close follows immediately via Close.of_eval_eq) and \
    Game.IndistinguishableWithin realization of fcoin from fcom across all static corruption sets \
    C : Finset (Fin 2) under external-query environment bounds ProbOracleComp.IsQueryBounded; \
    (3) concrete vertical composition through coinTossHybrid (including end-to-end \
    ROCommitment -> CoinTossing over the local programmable froDyadic oracle); (4) call-bounded \
    lifts (typedPush_of_emulatesWithin, typedPush_of_emulates; \
    coinToss_compose_typedPush_of_emulates stays documented in TypedPush.lean rather than listed \
    here because Protocols.UC.Emulates is classified novel in assumptions.md); and \
    (5) coinToss_typedPush_fuel_sharpness, showing on coinTossProbeEnv (bZ = 1, tA = 1, \
    ucPullBridgeFuel 1 1 = 5) at C = {1} that fuel = 4 gives timeout probability 1 and \
    real-vs-ideal advantage 1 whereas fuel = 5 gives timeout probability 0. \
    Model boundaries: applies only to embedded pull-model components (ucEnvComp, ucAdvComp, \
    ucProtoComp), not arbitrary native PushComponent adversaries or EnvComponent environments; \
    fixed two-party, single-session, static corruption C : Finset (Fin 2) over ideal fcom with \
    selective delivery/abort and explicit scheduler fuel and query/sampling budgets; no \
    equivalence with polynomial-time ITM UC (Canetti2020) is claimed."
