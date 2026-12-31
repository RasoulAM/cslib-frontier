/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Probability.PMF.Bind

/-!
# Push-Semantics (`UC.TypedPush`) Lift of Receiver-Output AND

Lifts the static-corruption, single-session, two-party (`Fin 2`), pull-based receiver-output AND
realization (`compose inOT (fot Bool).toProtocol` realizing `functionality.toProtocol` via
`simulator` and `compSim simulator A`) into the statically typed three-role pull-to-push bridge
`UC.TypedPush.ucTypedPushSystem`. All definitions and theorems are original library results built
additively on `ReceiverAnd`, `ReceiverAnd.ExecCut`, `ReceiverAnd.MaskConcrete`,
`ComposeStepConcrete`, `TypedPush.PullBridge`, `TypedPush.PullBridgeConcrete`, and
`TypedPush.Concrete` (no cited quantitative theorem; background context in [BonehShoup2023]
Sections 23.5.3 and 23.5.7 and [Canetti2020] Section 4).

## Model and scope

* **Statically typed pull-bridge embedding (not ITM UC):** statements quantify over embedded
  pull-model wrappers (`ucEnvComp`, `ucAdvComp`, `ucProtoComp`) inside `ucTypedPushSystem`,
  retaining the two-party (`Fin 2`), single-session, static-corruption (`C : Finset (Fin 2)`),
  pull-based, zero-hardness-assumption model over local ideal `fot Bool` (or a substituted bit-OT
  protocol `pi` in the composition-transfer lift). Native `PushComponent` adversaries, native
  `EnvComponent` environments, adaptive corruptions, and [Canetti2020] ITM UC equivalence are out
  of scope.
* **Tight `1:1` query and fuel budgets:** `functionality.toProtocol` and
  `compose inOT (fot Bool).toProtocol` are deterministic and make `0` calls per activation
  (`Machine.IsBounded 0`), `simulator` makes at most `1` external query per activation
  (`simulator_extQueryBounded`, tight by `not_simulator_extQueryBounded_zero`; total-call bounds of
  `1` on `inOT` and `simulator` come from `inOT_polyBounded` and `simulator_polyBounded`), and
  `compSim simulator A` preserves both `Machine.IsBounded tA` and `Machine.IsExtQueryBounded tA`
  with factor `1`. Both real and ideal runs therefore finish with zero timeout mass at the same
  scheduler fuel threshold `ucPullBridgeFuel bZ tA`.
* **Honest-run completion and sharp fuel lower bounds:** for every `(a, b)` at `C = ∅`,
  `honestEnv a b` (4 external queries) times out with prob `1` at `fuel = 10` and completes with
  timeout prob `0` and output `some true` (delivering `a && b` to receiver `1`) for all
  `fuel >= 11` in both real and ideal runs. On `receiverAndProbeEnv` (`bZ = 1`, `tA = 1`,
  `ucPullBridgeFuel 1 1 = 5`), real execution with `dummyAdversary` times out with prob `1` at
  `fuel = 4` and times out with prob `0` at `fuel = 5`, while `simulator` answers the raw unit
  query in `3` steps (advantage `1` at `fuel = 4` for every `C`, vs pull-model advantage `0`).
* **Unmasked-receiver boundary separation:** lifting `noRecvMaskSepEnv` from
  `ReceiverAnd.MaskConcrete` separates `compose inOTNoRecvMask (fot Bool).toProtocol` from
  `functionality.toProtocol` with advantage `1` at `C = {0}` against every external-query-bounded
  simulator once both sides meet `ucPullBridgeFuel`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ReceiverAnd.honestEnv`,
  `Cslib.Crypto.Protocols.UC.ReceiverAnd.receiverAndProbeEnv`: 4-query honest delivery environment
  and 1-query `.inr (.inr (.inl ()))` fuel-sharpness probe environment.

## Main results

* Tight call/query budgets: `functionality_isBounded`, `compose_inOT_fot_isBounded`,
  `simulator_extQueryBounded`, `not_simulator_extQueryBounded_zero`, `compSim_simulator_isBounded`,
  `compSim_simulator_extQueryBounded`.
* Sampling budgets and completion: `isQueryBounded_run_inOT_fot_dummy_typedPush`,
  `isQueryBounded_run_functionality_sim_typedPush`, `isQueryBounded_run_inOT_fot_typedPush`,
  `isQueryBounded_run_functionality_compSim_typedPush`,
  `eval_run_inOT_fot_dummy_typedPush_none_eq_zero`,
  `eval_run_functionality_sim_typedPush_none_eq_zero`,
  `eval_run_functionality_compSim_typedPush_none_eq_zero`.
* Exact equality and concrete bounds: `eval_exec_inOT_fot_dummy_typedPush_eq`,
  `eval_exec_inOT_fot_compSim_typedPush_eq` (sampled `UC.Computational.Close` follows immediately
  via `Computational.Close.of_eval_eq`), `inOT_fot_dummy_typedPush_indistinguishableWithin`,
  `inOT_fot_compSim_typedPush_indistinguishableWithin`.
* `Profile.execCut` and `RuntimeBudget` lifts: `concrete_execCut_inOT_fot_typedPush`,
  `close_compose_inOT_execCut_dummy_typedPush_of_fot`.
* Completion, sharpness, and separation: `receiverAnd_honest_typedPush_completion`,
  `receiverAnd_typedPush_fuel_sharpness`, `advantage_noRecvMask_typedPush_eq_one`,
  `not_inOTNoRecvMask_typedPush_indistinguishableWithin`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6,
  Sections 23.5.3 (pp. 1043-1044) and 23.5.7 (p. 1056).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

open Cslib.Crypto Cslib.Probability
open scoped NNReal

open TypedPush (ucTypedPushSystem ucPullBridgeFuel ucTypedPushGame
  eval_init_ucTypedPush_pure runFrom_party_round runFrom_adv_round)

/-! ### 1. Tight call and external-query budgets -/

/-- `functionality.toProtocol` is deterministic and makes zero calls per activation. -/
theorem functionality_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (functionality.toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | b
  · fin_cases i <;> cases x <;>
      dsimp only [IdealFunctionality.toProtocol, functionality, Gate.ideal, Gate.submit,
        Gate.poll, Gate.Receiver, fsfe, SFEState.input, StateT.run] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0
  · cases b <;>
      dsimp only [IdealFunctionality.toProtocol, functionality, Gate.ideal, Gate.status,
        Gate.deliver, Gate.abort, Gate.Receiver, fsfe, SFEState.backdoor, StateT.run] <;>
      (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- The composed OT-hybrid protocol `compose inOT (fot Bool).toProtocol` is deterministic and
makes zero oracle or sampling calls per activation. -/
theorem compose_inOT_fot_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (compose inOT (fot Bool).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  obtain ⟨v, hv⟩ := exists_pure_compose_inOT_fot_handle κ C q s
  exact hv.symm ▸ OracleComp.IsCostBounded.pure v 0

private theorem simulator_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (simulator κ C).IsBounded 1 := by
  simpa only [Polynomial.eval_one] using simulator_polyBounded κ C

/-- `simulator` makes at most one external ideal query per activation. -/
theorem simulator_extQueryBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (simulator κ C).IsExtQueryBounded 1 :=
  (simulator_isBounded κ C).isExtQueryBounded

/-- Sharpness of the simulator query budget: `simulator` is not `0`-query-bounded. -/
theorem not_simulator_extQueryBounded_zero (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ (simulator κ C).IsExtQueryBounded 0 := by
  intro h
  have hq := h (.inr (.inr (.inr .query))) {}
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp hq).1
  simp at hle

/-- Tight `1:1` total-call bound for `compSim simulator A`: since `simulator.init = pure {}` and
every activation of `simulator` makes at most `1` call, composing with `simulator` preserves any
per-activation total-call budget `tA` on `A`. -/
theorem compSim_simulator_isBounded {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    {κ tA : ℕ} (C : Finset (Fin 2)) (hA : (A κ C).IsBounded tA) :
    (compSim simulator A κ C).IsBounded tA := by
  have hS := simulator_isBounded κ C
  refine ⟨?_, fun q ⟨sA, sS⟩ => ?_⟩
  · change ((A κ C).init >>= fun a => (simulator κ C).init >>= fun s => pure (a, s)).IsQueryBounded
      tA
    simpa only [simulator, pure_bind, Nat.add_zero] using
      hA.1.bind fun _ => OracleComp.IsCostBounded.pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    exact OracleComp.IsCostBounded.run_interpret
      (fun
        | .inl k, st => by
          dsimp only [Machine.handler, OracleComp.sumHandler, StateT.run_lift]
          rw [ProbOracleComp.sample_unifFin]
          exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inl k)).bind
            fun _ => .pure _ 0
        | .inr rq, st => hS.2 rq st)
      (hA.2 q sA) sS

/-- Tight `1:1` external-query bound for `compSim simulator A`. -/
theorem compSim_simulator_extQueryBounded {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    {κ tA : ℕ} (C : Finset (Fin 2)) (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim simulator A κ C).IsExtQueryBounded tA := by
  simpa only [compSim, Nat.mul_one] using hA.comp (simulator_extQueryBounded κ C)

/-! ### 2. Reachable-run sampling budgets and zero-timeout completion -/

/-- Reachable-run sampling budget for real `compose inOT (fot Bool).toProtocol` with
`dummyAdversary` inside `ucTypedPushSystem`. -/
theorem isQueryBounded_run_inOT_fot_dummy_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool)
    {tZ : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C Z κ) z fuel).IsQueryBounded (1 + fuel * max tZ 1) := by
  simpa only [Nat.add_zero, Nat.max_zero] using
    TypedPush.isQueryBounded_run_ucTypedPushSystem (compose_inOT_fot_isBounded κ C)
      (Machine.isBounded_id _) hZ fuel

/-- Reachable-run sampling budget for ideal `functionality.toProtocol` with `simulator` inside
`ucTypedPushSystem`. -/
theorem isQueryBounded_run_functionality_sim_typedPush (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool)
    {tZ : ℕ} (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem functionality.toProtocol simulator C Z κ)
      z fuel).IsQueryBounded (1 + fuel * max tZ 1) := by
  simpa only [Nat.add_zero, Nat.max_zero] using
    TypedPush.isQueryBounded_run_ucTypedPushSystem (functionality_isBounded κ C)
      (simulator_isBounded κ C) hZ fuel

/-- Reachable-run sampling budget for real `compose inOT (fot Bool).toProtocol` with any
`tA`-call-bounded adversary `A`. -/
theorem isQueryBounded_run_inOT_fot_typedPush {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (κ : ℕ) (z : List Bool) {tA tZ : ℕ}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol) A C Z κ)
      z fuel).IsQueryBounded (tA + fuel * max tZ tA) := by
  simpa only [Nat.add_zero, Nat.max_zero] using
    TypedPush.isQueryBounded_run_ucTypedPushSystem (compose_inOT_fot_isBounded κ C) hA hZ fuel

/-- Reachable-run sampling budget for ideal `functionality.toProtocol` with `compSim simulator A`
for any `tA`-call-bounded adversary `A` (tight `1:1` budget via `compSim_simulator_isBounded`). -/
theorem isQueryBounded_run_functionality_compSim_typedPush {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (κ : ℕ) (z : List Bool) {tA tZ : ℕ}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (TypedPush.ucTypedPushSystem functionality.toProtocol (compSim simulator A)
      C Z κ) z fuel).IsQueryBounded (tA + fuel * max tZ tA) := by
  simpa only [Nat.add_zero, Nat.max_zero] using
    TypedPush.isQueryBounded_run_ucTypedPushSystem (functionality_isBounded κ C)
      (compSim_simulator_isBounded A C hA) hZ fuel

/-- Zero timeout probability for real `compose inOT (fot Bool).toProtocol` with `dummyAdversary`
once `ucPullBridgeFuel bZ 1 <= fuel`. -/
theorem eval_run_inOT_fot_dummy_typedPush_none_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool)
    {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : TypedPush.ucPullBridgeFuel bZ 1 ≤ fuel) :
    (TypedPush.run (TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C Z κ) z fuel).eval none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero (compose inOT (fot Bool).toProtocol)
    (dummyAdversary 2 NetQ NetR) C Z κ z hZ (Machine.isExtQueryBounded_id _) hfuel

/-- Zero timeout probability for ideal `functionality.toProtocol` with `simulator` once
`ucPullBridgeFuel bZ 1 <= fuel`. -/
theorem eval_run_functionality_sim_typedPush_none_eq_zero (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool)
    {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuel : TypedPush.ucPullBridgeFuel bZ 1 ≤ fuel) :
    (TypedPush.run (TypedPush.ucTypedPushSystem functionality.toProtocol simulator C Z κ)
      z fuel).eval none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero functionality.toProtocol simulator
    C Z κ z hZ (simulator_extQueryBounded κ C) hfuel

/-- Zero timeout probability for ideal `functionality.toProtocol` with `compSim simulator A`
once `ucPullBridgeFuel bZ tA <= fuel`. -/
theorem eval_run_functionality_compSim_typedPush_none_eq_zero {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (TypedPush.run (ucTypedPushSystem functionality.toProtocol (compSim simulator A)
      C Z κ) z fuel).eval none = 0 :=
  TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (compSim_simulator_extQueryBounded A C hA) hfuel

/-! ### 3. Exact zero-error pull-bridge equality and concrete bounds -/

/-- Exact zero-error `PMF Bool` equality between `compose inOT (fot Bool).toProtocol` with
`dummyAdversary` and `functionality.toProtocol` with `simulator` in `ucTypedPushSystem`, across
every static corruption set `C : Finset (Fin 2)` once both fuels meet `ucPullBridgeFuel bZ 1`. -/
theorem eval_exec_inOT_fot_dummy_typedPush_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool)
    {bZ fuelR fuelI : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ 1 ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem functionality.toProtocol simulator C Z κ)
        z fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
        (dummyAdversary 2 NetQ NetR) C Z κ z hZ (Machine.isExtQueryBounded_id _) hfuelR,
      TypedPush.eval_exec_ucTypedPushSystem functionality.toProtocol simulator C Z κ z hZ
        (simulator_extQueryBounded κ C) hfuelI,
      exec_inOT_eq C Z κ z]

/-- Exact zero-error `PMF Bool` equality for any adversary `A` issuing at most `tA` external
queries per activation paired with `compSim simulator A` inside `ucTypedPushSystem`, once both
fuels meet `ucPullBridgeFuel bZ tA`. -/
theorem eval_exec_inOT_fot_compSim_typedPush_eq {Q R : Type}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ tA ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (compose inOT (fot Bool).toProtocol) A C Z κ)
      z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem functionality.toProtocol (compSim simulator A) C Z κ)
        z fuelI).eval := by
  rw [TypedPush.eval_exec_ucTypedPushSystem _ _ C Z κ z hZ hA hfuelR,
      TypedPush.eval_exec_ucTypedPushSystem _ _ C Z κ z hZ
        (compSim_simulator_extQueryBounded A C hA) hfuelI,
      exec_eq_exec_dummy _ A C Z κ z, exec_compSim _ simulator A C Z κ z,
      exec_inOT_eq C (absorbAdversary C A Z) κ z]

/-- Concrete zero-error `Game.IndistinguishableWithin` realization of `functionality.toProtocol`
by `compose inOT (fot Bool).toProtocol` against `dummyAdversary` in `ucTypedPushGame` over
arbitrary `{Resource : Type*}` and `Within`, using only external-query bounds on `test.env`. -/
theorem inOT_fot_dummy_typedPush_indistinguishableWithin {Resource : Type*}
    {Within : ℕ → Resource → UCTest 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose inOT (fot Bool).toProtocol) (dummyAdversary 2 NetQ NetR) fuelR)
      (ucTypedPushGame functionality.toProtocol simulator fuelI) Within (fun _ _ => 0) := by
  intro κ r test hw
  have heq := eval_exec_inOT_fot_dummy_typedPush_eq test.corrupted test.env κ test.aux
    (hZ κ r test hw) (hfuelR κ r test hw) (hfuelI κ r test hw)
  simp only [ucTypedPushGame, TypedPush.typedPushGame, heq, Game.advantage_self, le_rfl]

/-- Concrete zero-error `Game.IndistinguishableWithin` realization of `functionality.toProtocol`
by `compose inOT (fot Bool).toProtocol` against any `tA`-external-query-bounded adversary `A` with
`compSim simulator A` in `ucTypedPushGame`, over arbitrary `{Resource : Type*}` and `Within`. -/
theorem inOT_fot_compSim_typedPush_indistinguishableWithin {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 (SFEInput Bool) (SFEOutput Bool) Q R → Prop}
    {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (bZ κ r))
    (hfuelR : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ test.aux)
    (hfuelI : ∀ κ r test, Within κ r test → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (compose inOT (fot Bool).toProtocol) A fuelR)
      (ucTypedPushGame functionality.toProtocol (compSim simulator A) fuelI)
      Within (fun _ _ => 0) := by
  intro κ r test hw
  have heq := eval_exec_inOT_fot_compSim_typedPush_eq A test.corrupted test.env κ test.aux
    (hZ κ r test hw) (hA κ test.corrupted) (hfuelR κ r test hw) (hfuelI κ r test hw)
  simp only [ucTypedPushGame, TypedPush.typedPushGame, heq, Game.advantage_self, le_rfl]

/-! ### 4. Concrete and `Profile.execCut` emulation lifts -/

/-- Concrete `RuntimeBudget` `execCut` lift: every admitted test carries from
`execCutRuntimeSource` to `execCutRuntimeTarget` at the exact same budget `r` (without requiring
adversary `Eligible` / strict-PPT on `A`), and its sampled `ucTypedPushSystem` executions have
distinguishing advantage `0` once both fuels meet `ucPullBridgeFuel (bZ z) tA`. -/
theorem concrete_execCut_inOT_fot_typedPush {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (realNet : WordPort ProtocolNetQ ProtocolNetR) (back : WordPort OTBackdoor OTBackdoorReply)
    (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Q R} {κ : ℕ}
    {r : Computational.RuntimeBudget} {C : Finset (Fin 2)}
    {Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R} {draw : Computational.Sampler}
    (hT : (execCutRuntimeSource party realNet ctl).tester κ r A C Z draw)
    {bZ : List Bool → ℕ} {tA : ℕ} {fuelR fuelI : List Bool → ℕ}
    (hZq : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAq : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelI z) :
    (execCutRuntimeTarget party back ctl).tester κ r (compSim simulator A) C Z draw ∧
      Game.advantage
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (compose inOT (fot Bool).toProtocol) A C Z κ)
            z (fuelR z)).eval)
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem functionality.toProtocol (compSim simulator A) C Z κ)
            z (fuelI z)).eval) = 0 := by
  rcases hT with ⟨⟨_, hcapA⟩, hrt⟩
  have hcarry : (execCutRuntimeTarget party back ctl).tester κ r (compSim simulator A) C Z draw :=
    ⟨⟨Computational.adversaryCap_compSim
        (simulator_isReplyBounded (WordPort.sum party back) (WordPort.sum party realNet)) hcapA,
      protocolCap_functionality party back _ C Z⟩, hrt⟩
  have hEq := PMF.bind_congr_on_support (draw κ).eval _ _ fun z hz =>
    eval_exec_inOT_fot_compSim_typedPush_eq A C Z κ z (hZq z hz) hAq (hfuelR z hz) (hfuelI z hz)
  exact ⟨hcarry, by rw [hEq, Game.advantage_self]⟩

/-- Composition-transfer `UC.Computational.Close` lift of `close_compose_inOT_execCut_dummy_of_fot`
into `ucTypedPushSystem`: substituting any strict-PPT bit-OT realization `pi` (with a witness into
an arbitrary child target profile `pf`; only `child.close` is used) whose dummy simulator `S`
satisfies `(S κ C).IsExtQueryBounded (tS κ)` yields `UC.Computational.Close` once `fuel` meets
`ucPullBridgeFuel (bZ κ z) (max (tS κ) 1)`. -/
theorem close_compose_inOT_execCut_dummy_typedPush_of_fot {NQ NR : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (raw : WordPort Unit Unit)
    (otParty : WordPort (Fin 2 × OTInput Bool) (Option (OTOutput Bool)))
    (subNet : WordPort NQ NR)
    {pi : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    {S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hpi : pi.IsPPT otParty subNet)
    (child : Computational.Witness otParty (WordPort.sum otParty subNet)
      (Computational.Profile.execCut otParty subNet (WordPort.sum otParty subNet) pi) pf
      pi (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool)
      (RoutedNetQ 2 (SFEInput Bool) (Unit ⊕ RoutedNetQ 2 (OTInput Bool) NQ))
      (RoutedNetR (SFEOutput Bool) (Unit ⊕ RoutedNetR (OTOutput Bool) NR)))
    (hZ : (composedExecCutSource party raw otParty subNet
        (Computational.outerNetPort party raw otParty subNet)).Tests party
      (Computational.outerNetPort party raw otParty subNet) (dummyAdversary 2 _ _) C Z)
    {bZ : ℕ → List Bool → ℕ} {tS : ℕ → ℕ} {fuel : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hSq : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel : ∀ κ z, TypedPush.ucPullBridgeFuel (bZ κ z) (max (tS κ) 1) ≤ fuel κ z) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (compose inOT pi)
        (dummyAdversary 2 _ _) C Z κ) z (fuel κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem functionality.toProtocol
        (compSim simulator (hybridSim S)) C Z κ) z (fuel κ z)) := by
  have hc := close_compose_inOT_execCut_dummy_of_fot party raw otParty subNet hpi child C Z hZ
  refine TypedPush.typedPush_of_close hc hZq
    (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => compSim_simulator_extQueryBounded (hybridSim S) C
      (hybridSim_isExtQueryBounded (hSq κ)))
    (fun κ z => (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ κ z)
      (Nat.add_le_add_right (le_max_right (tS κ) 1) 1)) 1).trans (hfuel κ z))
    hfuel

/-! ### 5. Honest-run completion and sharp fuel lower bounds -/

/-- Deterministic 4-query honest execution environment: party `0` inputs `a`, party `1` inputs `b`,
the adversary delivers the OT/AND output, and party `1` polls and checks `a && b`. -/
@[expose] def honestEnv (a b : Bool) :
    Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (0, .input a))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .input b))
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
      (.inr (.inr (.inr (.inr .deliver))))
    let out ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inl (1, .query))
    return decide (out = some (.output (a && b)))

/-- `honestEnv a b` makes at most `4` calls (and `4` external queries) per run. -/
theorem honestEnv_isQueryBounded (a b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestEnv a b κ z) 4 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0

private theorem eval_run_honest_steps {NQ NR : Type}
    {π : Protocol 2 (SFEInput Bool) (SFEOutput Bool) NQ NR}
    {A : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) NQ NR NetQ NetR}
    {a b : Bool} {κ : ℕ} {z : List Bool} {s0 s1 s2 s3 : (π κ ∅).State} {sA : (A κ ∅).State}
    {rq : RoutedNetQ 2 (SFEInput Bool) NQ} {rr : RoutedNetR (SFEOutput Bool) NR}
    {k : RoutedNetR (SFEOutput Bool) NR →
      ProbOracleComp (netSpec (RoutedNetQ 2 (SFEInput Bool) NQ) (RoutedNetR (SFEOutput Bool) NR))
        (NetR × (A κ ∅).State)}
    (hinit : (TypedPush.initSystem (ucTypedPushSystem π A ∅ (honestEnv a b) κ)).eval =
      PMF.pure ⟨none, fun i => TypedPush.PushRole.casesOn i (.idle sA) s0⟩)
    (h1 : ((corruptRouter ∅ (π κ ∅)).handle (.inl (0, .input a))).run s0 = pure (none, s1))
    (h2 : ((corruptRouter ∅ (π κ ∅)).handle (.inl (1, .input b))).run s1 = pure (none, s2))
    (hA1 : ((A κ ∅).handle (.inr (.inr (.inr .deliver)))).run sA =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr rq)) k)
    (h3 : ((corruptRouter ∅ (π κ ∅)).handle (.inr rq)).run s2 = pure (rr, s3))
    (hA2 : k rr = pure (.inr (.inr (.inr .ack)), sA))
    (h4 : ((corruptRouter ∅ (π κ ∅)).handle (.inl (1, .query))).run s3 =
      pure (some (.output (a && b)), s3)) :
    let S := ucTypedPushSystem π A ∅ (honestEnv a b) κ
    (TypedPush.run S z 10).eval none = 1 ∧
      (∀ fuel, 11 ≤ fuel → (TypedPush.run S z fuel).eval = PMF.pure (some true)) := by
  intro S
  let W := TypedPush.ucWiring 2 (SFEInput Bool) (SFEOutput Bool) NQ NR NetQ NetR
  let ts := (TypedPush.SchedulerState.initial z)
    |>.stepEnv W (.emit .partyQuery (0, .input a))
    |>.stepNode W .proto (.emit .partyReply none)
    |>.stepEnv W (.emit .partyQuery (1, .input b))
    |>.stepNode W .proto (.emit .partyReply none)
    |>.stepEnv W (.emit .advQuery (.inr (.inr (.inr .deliver))))
    |>.stepNode W .adv (.emit .netQuery rq)
    |>.stepNode W .proto (.emit .netReply rr)
    |>.stepNode W .adv (.emit .advReply (.inr (.inr (.inr .ack))))
    |>.stepEnv W (.emit .partyQuery (1, .query))
    |>.stepNode W .proto (.emit .partyReply (some (.output (a && b))))
  have hstep (f : ℕ) : (TypedPush.run S z (f + 10)).eval =
      ((fun x => x.1.output) <$> TypedPush.runFrom S f ts
        ⟨some ⟨.inl (1, .query), fun out => pure (decide (out = some (.output (a && b))))⟩,
          fun i => TypedPush.PushRole.casesOn i (.idle sA) s3⟩).eval := by
    rw [TypedPush.eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map,
      show f + 10 = f + 8 + 2 by omega,
      runFrom_party_round (f := f + 8) rfl rfl rfl rfl h1,
      runFrom_party_round (f := f + 6) rfl rfl rfl rfl h2,
      runFrom_adv_round (f := f + 2) (r := Sum.inr (Sum.inr (Sum.inr OTBackdoorReply.ack)))
        (sA' := sA) rfl rfl rfl rfl rfl hA1 h3 hA2,
      runFrom_party_round (f := f) rfl rfl rfl rfl h4]
    refine congrArg (fun st : TypedPush.SystemState S =>
      ((fun x => x.1.output) <$> TypedPush.runFrom S f ts st).eval) ?_
    refine congrArg₂ TypedPush.SystemState.mk ?_ (funext fun i => by cases i <;> rfl)
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
    rfl
  refine ⟨?_, fun fuel hfuel => ?_⟩
  · rw [show (10 : ℕ) = 0 + 10 from rfl, hstep 0, TypedPush.runFrom_zero, map_pure,
      ProbComp.eval_pure]
    simp [ts, W, TypedPush.SchedulerState.initial]
  · obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 + 10 := ⟨fuel - 11, by omega⟩
    have hdec : S.env.handle (.deliver ⟨.partyReply, some (.output (a && b))⟩)
        (some ⟨.inl (1, .query), fun out => pure (decide (out = some (.output (a && b))))⟩) =
        pure (.decide true, none) := by
      dsimp only [S, TypedPush.ucTypedPushSystem, TypedPush.execSystem, TypedPush.ucEnvComp]
      rw [advance_pure, map_pure]
      simp [TypedPush.ucEnvAction]
    rw [hstep (m + 1), TypedPush.runFrom_succ_env_of_pure S m rfl rfl hdec,
      TypedPush.runFrom_of_output_isSome S m (by simp), map_pure, ProbComp.eval_pure]
    rfl

private theorem honest_real_typedPush_completion (a b : Bool) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) ∅ (honestEnv a b) κ
    (TypedPush.run SR z 10).eval none = 1 ∧
      (∀ fuel, 11 ≤ fuel → (TypedPush.run SR z fuel).eval = PMF.pure (some true)) := by
  intro SR
  let sR0 : (SR.comp .proto).State := (none, ({} : OTState Bool))
  let sR1 : (SR.comp .proto).State := (none, { senderMsgs := some ⟨false, a⟩ })
  let sR2 : (SR.comp .proto).State := (some b, ⟨some ⟨false, a⟩, some b, false, false⟩)
  let sR3 : (SR.comp .proto).State := (some b, ⟨some ⟨false, a⟩, some b, true, false⟩)
  have hR1 : ((corruptRouter ∅ (compose inOT (fot Bool).toProtocol κ ∅)).handle
      (.inl (0, .input a))).run sR0 = pure (none, sR1) := by
    simp [sR0, sR1, corruptRouter, compose, hybridWrap, Machine.comp, inOT, fot,
      IdealFunctionality.toProtocol, StateT.run, liftParty,
      Machine.runFrom_map, Machine.runFrom_query]
    rfl
  have hR2 : ((corruptRouter ∅ (compose inOT (fot Bool).toProtocol κ ∅)).handle
      (.inl (1, .input b))).run sR1 = pure (none, sR2) := by
    simp [sR1, sR2, corruptRouter, compose, hybridWrap, Machine.comp, inOT, fot,
      IdealFunctionality.toProtocol, StateT.run, liftParty,
      Machine.runFrom_map, Machine.runFrom_query]
    rfl
  have hR3 : ((corruptRouter ∅ (compose inOT (fot Bool).toProtocol κ ∅)).handle
      (.inr (.inr (.inr (.inr .deliver))))).run sR2 = pure (.inr (.inr (.inr .ack)), sR3) := by
    simp only [corruptRouter, compose, hybridWrap, Machine.comp, inOT, fot,
      IdealFunctionality.toProtocol, StateT.run, StateT.lift, queryAdv, routeNet,
      Functor.map, StateT.map, sR2, sR3]
    rfl
  have hR4 : ((corruptRouter ∅ (compose inOT (fot Bool).toProtocol κ ∅)).handle
      (.inl (1, .query))).run sR3 = pure (some (.output (a && b)), sR3) := by
    simp [sR3, corruptRouter, compose, hybridWrap, Machine.comp, inOT, fot,
      IdealFunctionality.toProtocol, OTState.receiverOutput, StateT.run]
    cases a <;> cases b <;> rfl
  dsimp only [SR]
  exact eval_run_honest_steps (π := compose inOT (fot Bool).toProtocol)
    (A := dummyAdversary 2 NetQ NetR) (z := z) (s0 := sR0) (s1 := sR1) (s2 := sR2) (s3 := sR3)
    (rq := .inr (.inr (.inr .deliver))) (rr := .inr (.inr (.inr .ack)))
    (sA := PUnit.unit) (k := fun rr => pure (rr, PUnit.unit))
    (eval_init_ucTypedPush_pure rfl rfl) hR1 hR2 rfl hR3 rfl hR4

/-- **Honest-run completion and exact step threshold (`10` vs `11`)**: for every input pair
`(a, b)` at `C = ∅`, `honestEnv a b` (4 external queries) times out with probability `1` at
`fuel = 10` and completes with timeout probability `0` and output `some true` (confirming receiver
`1` gets `a && b`) at every `fuel >= 11`, in both real and ideal `ucTypedPushSystem` runs. -/
theorem receiverAnd_honest_typedPush_completion (a b : Bool) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) ∅ (honestEnv a b) κ
    let SI := ucTypedPushSystem functionality.toProtocol simulator ∅ (honestEnv a b) κ
    (TypedPush.run SR z 10).eval none = 1 ∧
      (∀ fuel, 11 ≤ fuel → (TypedPush.run SR z fuel).eval = PMF.pure (some true)) ∧
      (TypedPush.run SI z 10).eval none = 1 ∧
      (∀ fuel, 11 ≤ fuel → (TypedPush.run SI z fuel).eval = PMF.pure (some true)) := by
  intro SR SI
  let outR : Option (SFEOutput Bool) := some (.output (a && b))
  let sI0 : (SI.comp .proto).State := {}
  let sI1 : (SI.comp .proto).State := { inputs := Function.update (fun _ => none) 0 (some a) }
  let sI2 : (SI.comp .proto).State := { inputs := fun i => if i = 0 then some a else some b }
  let sI3 : (SI.comp .proto).State :=
    { inputs := sI2.inputs, delivered := fun i => decide (i = 1), aborted := false }
  have hI2 : ((corruptRouter ∅ (functionality.toProtocol κ ∅)).handle
      (.inl (1, .input b))).run sI1 = pure (none, sI2) := by
    have hu : Function.update sI1.inputs 1 (some b) = sI2.inputs :=
      funext fun i => by fin_cases i <;> rfl
    simp [corruptRouter, functionality, Gate.ideal, Gate.submit, fsfe, SFEState.input,
      sI1, sI2, hu, IdealFunctionality.toProtocol, StateT.run]
    rfl
  have hI3 : ((corruptRouter ∅ (functionality.toProtocol κ ∅)).handle
      (.inr (.inr .deliver))).run sI2 = pure (.inr .ack, sI3) := by
    have hd : Function.update sI2.delivered 1 true = sI3.delivered :=
      funext fun i => by fin_cases i <;> rfl
    simp [corruptRouter, functionality, Gate.ideal, Gate.deliver, fsfe, SFEState.backdoor,
      sI2, sI3, IdealFunctionality.toProtocol, StateT.run, Functor.map, StateT.map, hd]
    rfl
  have hI4 : ((corruptRouter ∅ (functionality.toProtocol κ ∅)).handle
      (.inl (1, .query))).run sI3 = pure (outR, sI3) := by
    simp [corruptRouter, functionality, Gate.ideal, Gate.poll, fsfe, outR, SFEState.input,
      SFEState.partyOutput, SFEState.eval?, sI2, sI3, IdealFunctionality.toProtocol, StateT.run]
    rfl
  obtain ⟨hR10, hR11⟩ := honest_real_typedPush_completion a b κ z
  obtain ⟨hI10, hI11⟩ :=
    eval_run_honest_steps (π := functionality.toProtocol) (A := simulator) (z := z)
      (s0 := sI0) (s1 := sI1) (s2 := sI2) (s3 := sI3)
      (rq := .inr .deliver) (rr := .inr .ack) (sA := ({} : SimState))
      (k := fun rr => pure (.inr (.inr (.inr (match rr with
        | .inr reply => reply | _ => .ack))), ({} : SimState)))
      (eval_init_ucTypedPush_pure rfl rfl) rfl hI2 rfl hI3 rfl hI4
  dsimp only [SR, SI]
  exact ⟨hR10, hR11, hI10, hI11⟩

/-- Single-query probe environment issuing `.inr (.inr (.inl ()))` on the routed network port and
returning `true`. -/
@[expose] def receiverAndProbeEnv :
    Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (.inr (.inr (.inl ())))
    pure true

/-- `receiverAndProbeEnv` makes at most `1` call (and `1` external query) per run. -/
theorem receiverAndProbeEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (receiverAndProbeEnv κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure true 0

/-- **Exact fuel-timeout sharpness (`4` vs `5` at `ucPullBridgeFuel 1 1 = 5`)**: on
`receiverAndProbeEnv` across every static corruption set `C : Finset (Fin 2)`:
1. real `compose inOT (fot Bool).toProtocol` with `dummyAdversary` times out with probability `1`
   at `fuel = 4`, and finishes with timeout probability `0` and output `PMF.pure true` at
   `fuel = 5`,
2. ideal `functionality.toProtocol` with `simulator` answers `.inr (.inr (.inl ()))` with zero
   network hops and outputs `PMF.pure true` already at `fuel = 3`,
3. real and ideal are therefore separated with maximal advantage `1` at `fuel = 4`, even though
   pull-model advantage is identically `0`. -/
theorem receiverAnd_typedPush_fuel_sharpness (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let SR := TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C receiverAndProbeEnv κ
    let SI := TypedPush.ucTypedPushSystem functionality.toProtocol simulator C receiverAndProbeEnv
      κ
    ProbOracleComp.IsQueryBounded (receiverAndProbeEnv κ z) 1 ∧
      TypedPush.ucPullBridgeFuel 1 1 = 5 ∧
      (TypedPush.run SR z 4).eval none = 1 ∧
      (TypedPush.run SR z 5).eval none = 0 ∧
      (TypedPush.exec SR z 5).eval = PMF.pure true ∧
      (TypedPush.exec SI z 3).eval = PMF.pure true ∧
      Game.advantage (TypedPush.exec SR z 4).eval (TypedPush.exec SI z 4).eval = 1 := by
  intro SR SI
  have hQ : ProbOracleComp.IsQueryBounded (receiverAndProbeEnv κ z) 1 :=
    (receiverAndProbeEnv_isQueryBounded κ z).of_le fun q => by cases q <;> simp
  have hinitR : (TypedPush.initSystem SR).eval = PMF.pure ⟨none,
      fun i => TypedPush.PushRole.casesOn i (.idle PUnit.unit) (none, ({} : OTState Bool))⟩ :=
    eval_init_ucTypedPush_pure rfl rfl
  have hinitI : (TypedPush.initSystem SI).eval = PMF.pure ⟨none,
      fun i => TypedPush.PushRole.casesOn i (.idle ({} : SimState)) ({} : SFEState 2 Bool)⟩ :=
    eval_init_ucTypedPush_pure rfl rfl
  have hRstep : ∀ f, (TypedPush.run SR z (f + 4)).eval =
      ((fun x => x.1.output) <$> TypedPush.runFrom SR f
        ((((TypedPush.SchedulerState.initial z).stepEnv SR.wiring (.emit .advQuery (.inr (.inl
            ()))))
          |>.stepNode SR.wiring .adv (.emit .netQuery (.inr (.inl ()))))
          |>.stepNode SR.wiring .proto (.emit .netReply (.inr (.inl ())))
          |>.stepNode SR.wiring .adv (.emit .advReply (.inr (.inl ()))))
        ⟨some ⟨.inr (.inr (.inl ())), fun _ => pure true⟩,
          fun i => TypedPush.PushRole.casesOn i (.idle PUnit.unit)
            (none, ({} : OTState Bool))⟩).eval := fun f => by
    rw [TypedPush.eval_run, hinitR, PMF.pure_bind, ← ProbComp.eval_map,
      runFrom_adv_round (f := f) (rr := Sum.inr (Sum.inl ())) (r := Sum.inr (Sum.inl ()))
        (sA := PUnit.unit) (sA' := PUnit.unit) (k := fun rr => pure (rr, PUnit.unit))
        rfl rfl rfl rfl rfl rfl rfl rfl]
    let tsR := (TypedPush.SchedulerState.initial z)
      |>.stepEnv SR.wiring (.emit .advQuery (.inr (.inl ())))
      |>.stepNode SR.wiring .adv (.emit .netQuery (.inr (.inl ())))
      |>.stepNode SR.wiring .proto (.emit .netReply (.inr (.inl ())))
      |>.stepNode SR.wiring .adv (.emit .advReply (.inr (.inl ())))
    refine congrArg (fun st : TypedPush.SystemState SR =>
      ((fun x => x.1.output) <$> TypedPush.runFrom SR f tsR st).eval) ?_
    refine congrArg₂ TypedPush.SystemState.mk ?_ (funext fun i => by cases i <;> rfl)
    dsimp only [TypedPush.SystemState.updateNode]
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
    rfl
  have hR4 : (TypedPush.run SR z 4).eval = PMF.pure none := by
    rw [show (4 : ℕ) = 0 + 4 from rfl, hRstep 0, TypedPush.runFrom_zero, map_pure,
      ProbComp.eval_pure]
    rfl
  have hR5 : (TypedPush.run SR z 5).eval = PMF.pure (some true) := by
    rw [show (5 : ℕ) = 1 + 4 from rfl, hRstep 1,
      TypedPush.runFrom_succ_env_of_pure SR 0 rfl rfl rfl,
      TypedPush.runFrom_zero, map_pure, ProbComp.eval_pure]
    rfl
  have hIge : ∀ m, (TypedPush.run SI z (m + 3)).eval = PMF.pure (some true) := fun m => by
    rw [TypedPush.eval_run, hinitI, PMF.pure_bind, ← ProbComp.eval_map,
      TypedPush.runFrom_succ_env_of_pure SI (m + 2) rfl rfl rfl,
      TypedPush.runFrom_succ_node_of_pure SI (m + 1) rfl rfl
        (by simp [TypedPush.SchedulerState.initial]) rfl,
      TypedPush.runFrom_succ_env_of_pure SI m rfl rfl rfl,
      TypedPush.runFrom_of_output_isSome SI m (by simp), map_pure, ProbComp.eval_pure]
    rfl
  refine ⟨hQ, rfl, by simp [hR4], by simp [hR5],
    (TypedPush.eval_exec SR z 5).trans ((congrArg (PMF.map _) hR5).trans (PMF.pure_map _ _)),
    (TypedPush.eval_exec SI z 3).trans ((congrArg (PMF.map _) (hIge 0)).trans (PMF.pure_map _ _)),
    ?_⟩
  rw [TypedPush.eval_exec, TypedPush.eval_exec, hR4, hIge 1, PMF.pure_map, PMF.pure_map]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Unmasked-receiver concrete separation lifted into `ucTypedPushSystem`: at `C = {0}`,
`noRecvMaskSepEnv` separates `compose inOTNoRecvMask (fot Bool).toProtocol` (with `dummyAdversary`)
from `functionality.toProtocol` (with any `tS`-external-query-bounded simulator `S`) with maximal
advantage `1` once `fuelR >= ucPullBridgeFuel 4 1` and `fuelI >= ucPullBridgeFuel 4 tS`. -/
theorem advantage_noRecvMask_typedPush_eq_one
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) (z : List Bool) {tS fuelR fuelI : ℕ}
    (hS : (S κ {0}).IsExtQueryBounded tS)
    (hfuelR : TypedPush.ucPullBridgeFuel 4 1 ≤ fuelR)
    (hfuelI : TypedPush.ucPullBridgeFuel 4 tS ≤ fuelI) :
    Game.advantage
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (compose inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 NetQ NetR) {0} noRecvMaskSepEnv κ) z fuelR).eval
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem functionality.toProtocol S {0} noRecvMaskSepEnv κ)
        z fuelI).eval = 1 := by
  have hZ := noRecvMaskSepEnv_isQueryBounded κ z
  rw [TypedPush.eval_exec_ucTypedPushSystem (compose inOTNoRecvMask (fot Bool).toProtocol)
        (dummyAdversary 2 NetQ NetR) {0} noRecvMaskSepEnv κ z hZ (Machine.isExtQueryBounded_id _)
        hfuelR,
      TypedPush.eval_exec_ucTypedPushSystem functionality.toProtocol S {0} noRecvMaskSepEnv κ z hZ
        hS hfuelI]
  exact advantage_noRecvMask_eq_one S κ z

/-- Concrete impossibility in `ucTypedPushGame`: `compose inOTNoRecvMask (fot Bool).toProtocol`
cannot achieve `Game.IndistinguishableWithin` against `functionality.toProtocol` and any
simulator `S` with `(S κ {0}).IsExtQueryBounded tS` at error `ε κ 4 < 1` once `fuelR κ []` and
`fuelI κ []` meet `ucPullBridgeFuel`. -/
theorem not_inOTNoRecvMask_typedPush_indistinguishableWithin
    (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply NetQ NetR)
    (κ : ℕ) {tS : ℕ} (hS : (S κ {0}).IsExtQueryBounded tS)
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hfuelR : TypedPush.ucPullBridgeFuel 4 1 ≤ fuelR κ [])
    (hfuelI : TypedPush.ucPullBridgeFuel 4 tS ≤ fuelI κ [])
    (ε : ℕ → ℕ → ℝ≥0) (hε : ε κ 4 < 1) :
    ¬ Game.IndistinguishableWithin
        (TypedPush.ucTypedPushGame (compose inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 NetQ NetR) fuelR)
        (TypedPush.ucTypedPushGame functionality.toProtocol S fuelI)
        (fun k q test => test.corrupted = {0} ∧
          ProbOracleComp.IsQueryBounded (test.env k test.aux) q)
        ε := by
  intro h
  have h1 := h κ 4 ⟨{0}, noRecvMaskSepEnv, []⟩ ⟨rfl, noRecvMaskSepEnv_isQueryBounded κ []⟩
  have heq := advantage_noRecvMask_typedPush_eq_one S κ [] hS hfuelR hfuelI
  simp only [TypedPush.ucTypedPushGame, TypedPush.typedPushGame, heq] at h1
  exact absurd h1 (not_le_of_gt hε)

/-! ### 6. Inline closed non-vacuity and sharpness witnesses -/

-- Non-vacuity: across all static corruption sets `C`, `receiverAndProbeEnv` has zero timeout,
-- exact real-vs-ideal equality at `ucPullBridgeFuel 1 1 = 5`, and sampling budget `6`.
private example (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let SR := TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C receiverAndProbeEnv κ
    let SI := TypedPush.ucTypedPushSystem functionality.toProtocol simulator C receiverAndProbeEnv
      κ
    (TypedPush.run SR z 5).eval none = 0 ∧
      (TypedPush.exec SR z 5).eval = (TypedPush.exec SI z 5).eval ∧
      (TypedPush.run SR z 5).IsQueryBounded 6 := by
  intro SR SI
  have hZ := receiverAndProbeEnv_isQueryBounded κ z
  have hZext : ProbOracleComp.IsQueryBounded (receiverAndProbeEnv κ z) 1 :=
    hZ.of_le fun q => by cases q <;> simp
  exact ⟨eval_run_inOT_fot_dummy_typedPush_none_eq_zero C receiverAndProbeEnv κ z hZext le_rfl,
    eval_exec_inOT_fot_dummy_typedPush_eq C receiverAndProbeEnv κ z hZext le_rfl le_rfl,
    (by have h := isQueryBounded_run_inOT_fot_dummy_typedPush C receiverAndProbeEnv κ z hZ 5
        simpa only [Nat.max_self, Nat.mul_one, Nat.reduceAdd] using h)⟩

-- Honest-run completion and sharpness witness across all input bits `(a, b)`.
private example (a b : Bool) (κ : ℕ) (z : List Bool) :
    (TypedPush.run (ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) ∅ (honestEnv a b) κ) z 10).eval none = 1 ∧
      (TypedPush.run (ucTypedPushSystem functionality.toProtocol simulator ∅ (honestEnv a b) κ)
        z 10).eval none = 1 ∧
      (TypedPush.exec (ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
        (dummyAdversary 2 NetQ NetR) ∅ (honestEnv a b) κ) z 11).eval = PMF.pure true ∧
      (TypedPush.exec (ucTypedPushSystem functionality.toProtocol simulator ∅ (honestEnv a b) κ)
        z 11).eval = PMF.pure true := by
  obtain ⟨hR10, hR11, hI10, hI11⟩ := receiverAnd_honest_typedPush_completion a b κ z
  exact ⟨hR10, hI10,
    (TypedPush.eval_exec _ z 11).trans
      ((congrArg (PMF.map _) (hR11 11 le_rfl)).trans (PMF.pure_map _ _)),
    (TypedPush.eval_exec _ z 11).trans
      ((congrArg (PMF.map _) (hI11 11 le_rfl)).trans (PMF.pure_map _ _))⟩

-- Fuel sharpness: `fuel = 4` gives advantage `1`, whereas `fuel = 5` gives advantage `0`.
private example (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let SR := TypedPush.ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
      (dummyAdversary 2 NetQ NetR) C receiverAndProbeEnv κ
    let SI := TypedPush.ucTypedPushSystem functionality.toProtocol simulator C receiverAndProbeEnv
      κ
    Game.advantage (TypedPush.exec SR z 4).eval (TypedPush.exec SI z 4).eval = 1 ∧
      Game.advantage (TypedPush.exec SR z 5).eval (TypedPush.exec SI z 5).eval = 0 := by
  intro SR SI
  obtain ⟨hQ, _, _, _, _, _, hsep⟩ := receiverAnd_typedPush_fuel_sharpness C κ z
  have heq := eval_exec_inOT_fot_dummy_typedPush_eq C receiverAndProbeEnv κ z hQ
    (by decide : TypedPush.ucPullBridgeFuel 1 1 ≤ 5)
    (by decide : TypedPush.ucPullBridgeFuel 1 1 ≤ 5)
  exact ⟨hsep, by rw [heq, Game.advantage_self]⟩

-- Unmasked-receiver concrete separation at `C = {0}`, `fuelR = fuelI = ucPullBridgeFuel 4 1 = 17`.
private example (κ : ℕ) (z : List Bool) :
    Game.advantage
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem (compose inOTNoRecvMask (fot Bool).toProtocol)
          (dummyAdversary 2 NetQ NetR) {0} noRecvMaskSepEnv κ) z 17).eval
      (TypedPush.exec
        (TypedPush.ucTypedPushSystem functionality.toProtocol simulator {0} noRecvMaskSepEnv κ)
        z 17).eval = 1 :=
  advantage_noRecvMask_typedPush_eq_one simulator κ z (simulator_extQueryBounded κ {0})
    (by decide : TypedPush.ucPullBridgeFuel 4 1 ≤ 17)
    (by decide : TypedPush.ucPullBridgeFuel 4 1 ≤ 17)

-- Sampled `Computational.Close` follows directly from `eval_exec_inOT_fot_compSim_typedPush_eq`
-- via `Computational.Close.of_eval_eq` with no `WordPort` or `execCut` premises.
private example (C : Finset (Fin 2)) :
    Computational.Close
      (fun κ z => TypedPush.exec (ucTypedPushSystem (compose inOT (fot Bool).toProtocol)
        (dummyAdversary 2 NetQ NetR) C receiverAndProbeEnv κ) z 5)
      (fun κ z => TypedPush.exec (ucTypedPushSystem functionality.toProtocol
        (compSim simulator (dummyAdversary 2 NetQ NetR)) C receiverAndProbeEnv κ) z 5) :=
  Computational.Close.of_eval_eq fun κ z =>
    eval_exec_inOT_fot_compSim_typedPush_eq (dummyAdversary 2 NetQ NetR) C receiverAndProbeEnv κ z
      ((receiverAndProbeEnv_isQueryBounded κ z).of_le fun q => by cases q <;> simp)
      (Machine.isExtQueryBounded_id _)
      (by decide : ucPullBridgeFuel 1 1 ≤ 5) (by decide : ucPullBridgeFuel 1 1 ≤ 5)

end Cslib.Crypto.Protocols.UC.ReceiverAnd

end
