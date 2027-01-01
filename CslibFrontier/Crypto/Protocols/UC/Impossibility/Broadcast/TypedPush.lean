/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Broadcast
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval

/-!
# `UC.TypedPush` Lift of Plain-Model 3-Party UC Broadcast Impossibility

This module lifts the Pease-Shostak-Lamport / Fischer-Lynch-Merritt concrete impossibility trade-off
of `CslibFrontier/Crypto/Protocols/UC/Impossibility/Broadcast.lean` into the statically typed
three-role push execution model `TypedPush.ucTypedPushSystem`
(`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`,
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean`).

## Key features

1. **Tight real-world fuel (`bcastTypedPushFuel`):** each hexagon-cut environment makes at most
   `bcastExtBudget (pi.rounds k) = 3 * pi.rounds k + 2` external queries
   (`ProbOracleComp.IsQueryBounded`, private samples free) and `dummyAdversary` makes `1` external
   query per activation, so `ucPullBridgeFuel (bcastExtBudget (pi.rounds k)) 1`
   (`12 * pi.rounds k + 9`) scheduler steps suffice for exact pull-to-push distribution equality on
   all three real-world runs (`eval_exec_ucTypedPushSystem_real_bcastEnvs`), independent of the
   protocol's local sampling complexity.
2. **Unconditional ideal-world zero acceptance at every fuel:** because the pull-model ideal runs
   against `fbc 3 0 Bool` equal `PMF.pure false` for arbitrary simulators,
   `eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false` transfers `PMF.pure false` to
   `ucTypedPushSystem (fbc 3 0 Bool).toProtocol S C Z k` at **every** `fuel : Nat` with **no**
   simulator query-bound hypothesis (`eval_exec_ucTypedPushSystem_fbc_bcastEnvs`).
3. **Concrete `UC.TypedPush` trade-off and impossibility:** combining both gives the unconditional
   `TypedPush` trade-off `hexTerm_add_le_one_add_typedPush_advantage` (for arbitrary ideal fuels
   and simulators `S0, S1, S2`), the `ucTypedPushGame` `Game.IndistinguishableWithin` lower bound
   `hexTerm_add_le_of_typedPush_indistinguishableWithin` under `ucWithinCalls`, and the terminating
   protocol impossibility `not_typedPush_fbc_of_terminating`.

## Scope and caveats

- As in `CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`, all results apply to
  embedded pull-model components (`ucTypedPushSystem`, `ucEnvComp`, `ucAdvComp`, `ucProtoComp`) and
  do not govern arbitrary native `PushComponent` adversaries or `EnvComponent` environments.
- `hexTerm_add_le_one_add_typedPush_advantage` holds for arbitrary, even unbounded and
  environment-dependent simulators `S0, S1, S2`;
  `hexTerm_add_le_of_typedPush_indistinguishableWithin` and `not_typedPush_fbc_of_terminating`
  specialize to a single simulator family `S` receiving the static corruption set `C` inside
  `UCTest`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.bcastTypedPushFuel`: sufficient real-world scheduler step
  budget `ucPullBridgeFuel (bcastExtBudget R) 1 = 12 * R + 9`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_real_bcastEnvs`: exact real
  pull-to-push equality on all three hexagon-cut environments from `bcastTypedPushFuel` steps on.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_fbc_bcastEnvs`: unconditional
  ideal `PMF.pure false` equality at every fuel for arbitrary simulators.
* `Cslib.Crypto.Protocols.UC.TypedPush.hexTerm_add_le_one_add_typedPush_advantage`: unconditional
  quantitative trade-off in `ucTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.hexTerm_add_le_of_typedPush_indistinguishableWithin`:
  concrete `Game.IndistinguishableWithin` trade-off for `ucTypedPushGame` under `ucWithinCalls`.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_fbc_of_terminating`: concrete `UC.TypedPush`
  impossibility for terminating plain-model broadcast protocols whenever `3 * eps k q < 1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

section TypedPushBroadcast

variable {State Msg : Type}

/-- Sufficient real-world scheduler step budget `ucPullBridgeFuel (bcastExtBudget R) 1` for all
three hexagon-cut environments against `dummyAdversary` (independent of local sampling bounds). -/
@[expose] def bcastTypedPushFuel (R : ℕ) : ℕ :=
  ucPullBridgeFuel (bcastExtBudget R) 1

private theorem dummyAdversary_extQueryBounded (n : ℕ) (NetQ NetR : Type) (κ : ℕ)
    (C : Finset (Fin n)) (q : NetQ) (s : (dummyAdversary n NetQ NetR κ C).State) :
    ProbOracleComp.IsQueryBounded (((dummyAdversary n NetQ NetR κ C).handle q).run s) 1 := by
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q)

/-- **Real-world pull-to-push equality on all three hexagon-cut environments:** once `fuel` meets
`bcastTypedPushFuel (pi.rounds k)`, every real `ucTypedPushSystem` run under `dummyAdversary` has
the exact same Boolean output distribution as pull-model `UC.exec` (and hence the corresponding
marginal of `hexExec pi k`). -/
theorem eval_exec_ucTypedPushSystem_real_bcastEnvs (π : PlainBroadcastProtocol State Msg)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : bcastTypedPushFuel (π.rounds κ) ≤ fuel) :
    (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {0} (bcastAgr0Env π) κ) z
        fuel).eval =
      (UC.exec π.toProtocol (dummyAdversary 3 _ _) {0} (bcastAgr0Env π) κ z).eval ∧
    (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {1} (bcastVal1Env π) κ) z
        fuel).eval =
      (UC.exec π.toProtocol (dummyAdversary 3 _ _) {1} (bcastVal1Env π) κ z).eval ∧
    (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {2} (bcastVal2Env π) κ) z
        fuel).eval =
      (UC.exec π.toProtocol (dummyAdversary 3 _ _) {2} (bcastVal2Env π) κ z).eval := by
  obtain ⟨h0, h1, h2⟩ := isExtQueryBounded_bcastEnvs π κ z
  exact ⟨eval_exec_ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {0} (bcastAgr0Env π) κ z
      h0 (dummyAdversary_extQueryBounded 3 _ _ κ {0}) hf,
    eval_exec_ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {1} (bcastVal1Env π) κ z
      h1 (dummyAdversary_extQueryBounded 3 _ _ κ {1}) hf,
    eval_exec_ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {2} (bcastVal2Env π) κ z
      h2 (dummyAdversary_extQueryBounded 3 _ _ κ {2}) hf⟩

/-- **Unconditional ideal-world zero acceptance in `UC.TypedPush`:** at **every** scheduler budget
`fuel0, fuel1, fuel2 : Nat` and for arbitrary simulators `S0, S1, S2` (with no simulator query-bound
hypotheses), all three ideal `ucTypedPushSystem` runs against `fbc 3 0 Bool` equal
`PMF.pure false`. -/
theorem eval_exec_ucTypedPushSystem_fbc_bcastEnvs (π : PlainBroadcastProtocol State Msg)
    (S0 S1 S2 : PlainBroadcastSim Msg) (κ : ℕ) (z0 z1 z2 : List Bool)
    (fuel0 fuel1 fuel2 : ℕ) :
    (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S0 {0} (bcastAgr0Env π) κ) z0
        fuel0).eval = PMF.pure false ∧
    (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S1 {1} (bcastVal1Env π) κ) z1
        fuel1).eval = PMF.pure false ∧
    (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S2 {2} (bcastVal2Env π) κ) z2
        fuel2).eval = PMF.pure false := by
  obtain ⟨hi0, hi1, hi2⟩ := eval_exec_fbc_bcastEnvs π S0 S1 S2 κ z0 z1 z2
  exact ⟨eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ S0 {0} _ κ z0 hi0 fuel0,
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ S1 {1} _ κ z1 hi1 fuel1,
    eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false _ S2 {2} _ κ z2 hi2 fuel2⟩

/-- **Unconditional `UC.TypedPush` quantitative trade-off:** whenever `fuelReal` meets
`bcastTypedPushFuel (pi.rounds k)`, for **every** choice of ideal fuels `fuel0, fuel1, fuel2` and
arbitrary simulators `S0, S1, S2`, the hexagon termination probabilities satisfy
`pi.hexTermOne k + pi.hexTermTwo k <= 1 + adv0 + adv1 + adv2` in `ucTypedPushSystem`. -/
theorem hexTerm_add_le_one_add_typedPush_advantage (π : PlainBroadcastProtocol State Msg)
    (S0 S1 S2 : PlainBroadcastSim Msg) (κ : ℕ) (z0 z1 z2 : List Bool)
    {fuelReal : ℕ} (hf : bcastTypedPushFuel (π.rounds κ) ≤ fuelReal)
    (fuel0 fuel1 fuel2 : ℕ) :
    π.hexTermOne κ + π.hexTermTwo κ ≤
      1 +
      Game.advantage
        (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {0} (bcastAgr0Env π) κ) z0
          fuelReal).eval
        (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S0 {0} (bcastAgr0Env π) κ) z0
          fuel0).eval +
      Game.advantage
        (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {1} (bcastVal1Env π) κ) z1
          fuelReal).eval
        (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S1 {1} (bcastVal1Env π) κ) z1
          fuel1).eval +
      Game.advantage
        (exec (ucTypedPushSystem π.toProtocol (dummyAdversary 3 _ _) {2} (bcastVal2Env π) κ) z2
          fuelReal).eval
        (exec (ucTypedPushSystem (fbc 3 0 Bool).toProtocol S2 {2} (bcastVal2Env π) κ) z2
          fuel2).eval := by
  have hr0 := (eval_exec_ucTypedPushSystem_real_bcastEnvs π κ z0 hf).1
  have hr1 := (eval_exec_ucTypedPushSystem_real_bcastEnvs π κ z1 hf).2.1
  have hr2 := (eval_exec_ucTypedPushSystem_real_bcastEnvs π κ z2 hf).2.2
  obtain ⟨hp0, hp1, hp2⟩ := eval_exec_ucTypedPushSystem_fbc_bcastEnvs π S0 S1 S2 κ z0 z1 z2
    fuel0 fuel1 fuel2
  obtain ⟨hi0, hi1, hi2⟩ := eval_exec_fbc_bcastEnvs π S0 S1 S2 κ z0 z1 z2
  rw [hr0, hr1, hr2, hp0.trans hi0.symm, hp1.trans hi1.symm, hp2.trans hi2.symm]
  exact hexTerm_add_le_one_add_advantage π S0 S1 S2 κ z0 z1 z2

/-- **Concrete `UC.TypedPush` `Game.IndistinguishableWithin` trade-off:** under `ucWithinCalls`,
for any simulator `S` (fixed before the environment, receiving static corruption set `C`), any
real fuel schedule meeting `bcastTypedPushFuel (pi.rounds k)` on `z`, and **any** ideal fuel
schedule `fuelIdeal` (no simulator query bound required),
`pi.hexTermOne k + pi.hexTermTwo k <= 1 + 3 * eps k (bcastCallBudget (pi.rounds k) qInit qUpd)`. -/
theorem hexTerm_add_le_of_typedPush_indistinguishableWithin
    {π : PlainBroadcastProtocol State Msg} {S : PlainBroadcastSim Msg}
    {κ qInit qUpd : ℕ} (z : List Bool)
    (hI : ∀ i x, (π.init κ i x).IsQueryBounded qInit)
    (hU : ∀ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded qUpd)
    {fuelReal fuelIdeal : ℕ → List Bool → ℕ}
    (hf : bcastTypedPushFuel (π.rounds κ) ≤ fuelReal κ z)
    {ε : ℕ → ℕ → ℝ≥0}
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 3 _ _) fuelReal)
      (ucTypedPushGame (fbc 3 0 Bool).toProtocol S fuelIdeal) ucWithinCalls ε) :
    π.hexTermOne κ + π.hexTermTwo κ ≤
      1 + 3 * ε κ (bcastCallBudget (π.rounds κ) qInit qUpd) := by
  obtain ⟨hb0, hb1, hb2⟩ := isQueryBounded_bcastEnvs hI hU z
  have htr := hexTerm_add_le_one_add_typedPush_advantage π S S S κ z z z hf
    (fuelIdeal κ z) (fuelIdeal κ z) (fuelIdeal κ z)
  have h0 := hInd κ (bcastCallBudget (π.rounds κ) qInit qUpd) ⟨{0}, bcastAgr0Env π, z⟩ hb0
  have h1 := hInd κ (bcastCallBudget (π.rounds κ) qInit qUpd) ⟨{1}, bcastVal1Env π, z⟩ hb1
  have h2 := hInd κ (bcastCallBudget (π.rounds κ) qInit qUpd) ⟨{2}, bcastVal2Env π, z⟩ hb2
  dsimp only [ucTypedPushGame, typedPushGame] at h0 h1 h2
  grw [htr, h0, h1, h2]
  exact le_of_eq (by ring)

/-- **Concrete `UC.TypedPush` impossibility for terminating protocols:** no terminating plain-model
3-party broadcast protocol with sampling budgets `qInit, qUpd` at `k` can achieve
`Game.IndistinguishableWithin` in `ucTypedPushGame` against `fbc 3 0 Bool` under `ucWithinCalls`
with error `3 * eps k (bcastCallBudget (pi.rounds k) qInit qUpd) < 1`, once real fuel meets
`bcastTypedPushFuel (pi.rounds k)` (for any simulator `S` and any ideal fuel schedule). -/
theorem not_typedPush_fbc_of_terminating
    {π : PlainBroadcastProtocol State Msg} {S : PlainBroadcastSim Msg}
    {κ qInit qUpd : ℕ} (z : List Bool)
    (hI : ∀ i x, (π.init κ i x).IsQueryBounded qInit)
    (hU : ∀ i r st m1 m2, (π.update κ i r st m1 m2).IsQueryBounded qUpd)
    (hterm : π.Terminating)
    {fuelReal fuelIdeal : ℕ → List Bool → ℕ}
    (hf : bcastTypedPushFuel (π.rounds κ) ≤ fuelReal κ z)
    {ε : ℕ → ℕ → ℝ≥0}
    (hε : 3 * ε κ (bcastCallBudget (π.rounds κ) qInit qUpd) < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame π.toProtocol (dummyAdversary 3 _ _) fuelReal)
      (ucTypedPushGame (fbc 3 0 Bool).toProtocol S fuelIdeal) ucWithinCalls ε := by
  intro hInd
  have htr := hexTerm_add_le_of_typedPush_indistinguishableWithin z hI hU hf hInd
  have h1 : π.hexTermOne κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermOne, show (fun x : Fin 6 → State =>
      (π.decideOut κ 1 (x 1)).isSome) = Function.const _ true from funext fun x => hterm κ 1 (x 1),
      PMF.map_const, Game.succProbability_pure_true]
  have h2 : π.hexTermTwo κ = 1 := by
    rw [PlainBroadcastProtocol.hexTermTwo, show (fun x : Fin 6 → State =>
      (π.decideOut κ 2 (x 2)).isSome) = Function.const _ true from funext fun x => hterm κ 2 (x 2),
      PMF.map_const, Game.succProbability_pure_true]
  rw [h1, h2] at htr
  rw [← NNReal.coe_le_coe] at htr
  rw [← NNReal.coe_lt_coe] at hε
  push_cast at htr hε
  linarith

end TypedPushBroadcast

/-! ### Closed non-vacuous witness -/

section Witnesses

private def detEchoBcast : PlainBroadcastProtocol (Option Bool) (Option Bool) where
  rounds := fun _ => 1
  init := fun _ _ x => pure x
  sendNext := fun _ _ _ st => st
  sendPrev := fun _ _ _ st => st
  update := fun _ i _ st fromPrev fromNext =>
    match i with
    | 0 => pure st
    | 1 => pure fromPrev
    | 2 => pure fromNext
  decideOut := fun _ _ st => some st

private example (S : PlainBroadcastSim (Option Bool)) (fuelIdeal : ℕ → List Bool → ℕ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame detEchoBcast.toProtocol (dummyAdversary 3 _ _) fun _ _ => 21)
      (ucTypedPushGame (fbc 3 0 Bool).toProtocol S fuelIdeal)
      ucWithinCalls (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_typedPush_fbc_of_terminating (κ := 0) (qInit := 0) (qUpd := 0) []
    (fun _ _ => .pure _ 0)
    (fun i _ _ _ _ => by fin_cases i <;> exact .pure _ 0)
    (fun _ _ _ => rfl)
    (by decide)
    (by norm_num)

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush

end
