/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.TypedPush

/-!
# Collected results: push-semantics (`UC.TypedPush`) lift and active separation for two-party GMW
-/

register_result "uc-typedpush-gmw2pc" where
  title := "Fixed-circuit, static-corruption, pull-bridge `UC.TypedPush` realization of \
    passive-OT two-party GMW, active-OT separation against arbitrary push simulators, and \
    single-step fuel-timeout sharpness"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.GMW2PC.gmwFotProtocol_isBounded,
    Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim_isBounded_tight,
    Cslib.Crypto.Protocols.UC.GMW2PC.isQueryBounded_run_ucTypedPushSystem_fsfe_compSim,
    Cslib.Crypto.Protocols.UC.GMW2PC.eval_run_ucTypedPushSystem_gmwPassiveProtocol_eq,
    Cslib.Crypto.Protocols.UC.GMW2PC.eval_run_ucTypedPushSystem_gmwPassiveProtocol_dummy_eq,
    Cslib.Crypto.Protocols.UC.GMW2PC.ucTypedPushGame_gmwPassiveProtocol_indistinguishableWithin,
    Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_ucTypedPushSystem_gmwPassive_execCut,
    Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_ucTypedPushSystem_gmwPassive_of_cost,
    Cslib.Crypto.Protocols.UC.GMW2PC.isPPT_ucTypedPushSystem_gmwPassive_dummy,
    Cslib.Crypto.Protocols.UC.GMW2PC.eval_exec_execSystem_fsfe_maliciousAndEnv_eq_false,
    Cslib.Crypto.Protocols.UC.GMW2PC.advantage_execSystem_gmwFot_andCircuit_eq_one,
    Cslib.Crypto.Protocols.UC.GMW2PC.not_indistinguishableWithin_ucTypedPushGame_gmwFot_andCircuit,
    Cslib.Crypto.Protocols.UC.GMW2PC.ucTypedPushSystem_gmwPassiveProtocol_readView_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.GMW2PC.ucTypedPushSystem_gmwPassiveProtocol_abort_fuel_sharpness,
    Cslib.Crypto.Protocols.UC.GMW2PC.ucTypedPushSystem_gmwPassiveProtocol_deliver_fuel_sharpness
  ]
  review := .recorded
  scope := "Original library formalization (original := true, sources := [], zero cryptographic \
    hardness assumptions) lifting fixed-circuit two-party GMW in the `fot Bool`-hybrid model into \
    `UC.TypedPush`. All parameters `(n, k, C_circ)` are fixed outside every statement (no \
    `poly(n, k, C_circ.size)` uniformity across growing circuit families). The positive \
    realization and `Profile.execCut` strict-PPT theorems cover `gmwPassiveProtocol C_circ` \
    (semi-honest / passive-OT corruption with honest local `gmwHybrid` steps and hardcoded \
    `sessionRouter ∅` / `(fot Bool).toProtocol κ ∅`, which cannot plug into \
    `UC.Realizes.composeMulti` for `C ≠ ∅`, while matching `gmwFotProtocol C_circ` definitionally \
    at `C = ∅`) inside the embedded three-role pull-to-push system \
    `UC.TypedPush.ucTypedPushSystem` over `ucAdvComp` and `ucEnvComp` (not arbitrary native \
    `PushComponent` or `EnvComponent` environments/adversaries, and not Canetti's \
    cumulative-import ITM UC model), with explicit external-query \
    (`ProbOracleComp.IsQueryBounded`, \
    `Machine.IsExtQueryBounded`) and scheduler fuel (`ucPullBridgeFuel`) budgets. Covers: \
    (1) sharp-constant `Machine.IsBounded 2` upper bounds for `gmwPassiveProtocol` and \
    `gmwFotProtocol` (reached on multiplication gates) after discharging deterministic `fot Bool` \
    queries, `Machine.IsBounded (if C = ∅ then 1 else 2)` for `gmwPassiveSim` (improving the \
    uniform `2` bound when `C = ∅`), and the ideal reachable-run sampling budget; (2) exact \
    `PMF (Option Bool)` output-distribution equality for both `compSim (gmwPassiveSim C_circ) A` \
    and direct `dummyAdversary` vs. `gmwPassiveSim C_circ` (from which `TypedPush.exec` equality, \
    `CloseTo.refl`, and `UC.Computational.Close.of_eval_eq` follow directly), plus concrete \
    `0`-error `Game.IndistinguishableWithin` on `ucTypedPushGame`; (3) closed uniform strict-PPT \
    output laws (`IsPPT encBool`) transferred from `GMW2PC.ExecCut` via pull-equivalence \
    (`TypedPush.eval_exec_ucTypedPushSystem`, rather than constructing a TM that executes \
    `TypedPush`), including a steadiness-free `WordInterface.requestCost` variant requiring no \
    separate query-bound hypothesis and a direct \
    dummy-adversary variant; (4) active-OT separation at `C = {0}` on `andCircuit` ruling out \
    every native `PushComponent` simulator on `ucAdvSig` (and hence every pull simulator `S` with \
    no `IsExtQueryBounded` assumption) at every ideal fuel `fuel₂ : ℕ` once real fuel meets \
    `ucPullBridgeFuel 13 1 = 53`; and (5) exact single-step \
    (`fuel - 1` vs. `fuel`) timeout sharpness on `gmwSingleNetEnv` (`.readView 0` from initial \
    state: `4/5` real vs. `2/3` ideal, advantage `1` at `3` and `4`; `.abort` from initial state: \
    `4/5` on both sides; `.deliverOutput i` for `i ∈ C` via `runFrom` from an explicit \
    post-sharing `gateDone = C_circ.size` ready state: `4/5` real vs. `6/7 = ucPullBridgeFuel 1 2` \
    ideal, advantage `1` at `5` and `6`, together with \
    `¬ (gmwPassiveSim C_circ κ C).IsExtQueryBounded 1`)."
