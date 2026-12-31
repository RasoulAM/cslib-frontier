/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Iteration.Absorbing
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics (`UC.TypedPush`) Lift and Active Separation for Two-Party GMW

Original lift of fixed-circuit two-party GMW (`fot Bool`-hybrid) into `UC.TypedPush`: passive-OT
realization (`gmwPassiveProtocol`), `Profile.execCut` strict-PPT output laws, active-OT separation
(`gmwFotProtocol andCircuit`, `C = {0}`), and exact single-step fuel-timeout sharpness
(`original := true`, `sources := []`; background: [Canetti2020], [Goldreich2004], [BonehShoup2023]).

## Model and scope

* **Fixed-circuit passive-OT:** `(n, k, C_circ)` is fixed. `gmwPassiveProtocol C_circ` keeps
  `gmwHybrid` honest and hardcodes `sessionRouter ∅` / `(fot Bool).toProtocol κ ∅` (cannot plug into
  `UC.Realizes.composeMulti` for `C ≠ ∅`); at `C = ∅`, `gmwPassiveProtocol_empty` is `rfl`
  (applying to `gmwFotProtocol`, `tS = 1`).
* **Pull-bridge vs. native push:** positive lifts quantify over `ucAdvComp` / `ucEnvComp` in
  `ucTypedPushSystem` (not arbitrary native components or [Canetti2020]'s ITM UC model), and the
  `IsPPT encBool` laws transfer via `TypedPush.eval_exec_ucTypedPushSystem` rather than building a
  TM executing `TypedPush`. Active-OT separation rules out **every** native `PushComponent`
  simulator on `ucAdvSig` (hence every pull `ucAdvComp S κ {0}`) at **every** `fuel₂ : ℕ` with no
  `IsExtQueryBounded` on `S`.
* **Exact equality & budgets:** with zero cryptographic assumptions, realization gives exact
  `PMF (Option Bool)` equality; `TypedPush.exec` (`TypedPush.eval_exec`), `CloseTo ... 0`
  (`CloseTo.refl`), and `UC.Computational.Close` (`Computational.Close.of_eval_eq`) follow directly.
  Discharging `0`-call `fot Bool` gives `Machine.IsBounded 2` for `gmwPassiveProtocol` and
  `gmwFotProtocol` (pair with `TypedPush.isQueryBounded_run_ucTypedPushSystem`); `gmwPassiveSim` has
  `Machine.IsBounded (if C = ∅ then 1 else 2)`. On `gmwSingleNetEnv`, `.readView 0` (init) gives
  `4/5` real vs. `2/3` ideal, `.abort` (init) gives `4/5` both sides, and `.deliverOutput i`
  (`i ∈ C`, `runFrom` ready state) gives `4/5` real vs. `6/7 = ucPullBridgeFuel 1 2` ideal.

## Main definitions

* `gmwSingleNetEnv`: single-query outer-network environment for single-step fuel-timeout sharpness.

## Main results

* `gmwPassiveProtocol_isBounded`, `gmwFotProtocol_isBounded`, `gmwPassiveSim_isBounded_tight`,
  `isQueryBounded_run_ucTypedPushSystem_fsfe_compSim`: sharp-constant call upper bounds and ideal
  reachable-run sampling budget.
* `eval_run_ucTypedPushSystem_gmwPassiveProtocol_eq`,
  `eval_run_ucTypedPushSystem_gmwPassiveProtocol_dummy_eq`,
  `ucTypedPushGame_gmwPassiveProtocol_indistinguishableWithin`: exact `PMF (Option Bool)` equality
  and concrete `0`-error `Game.IndistinguishableWithin` transfer.
* `isPPT_ucTypedPushSystem_gmwPassive_execCut`, `isPPT_ucTypedPushSystem_gmwPassive_of_cost`,
  `isPPT_ucTypedPushSystem_gmwPassive_dummy`: closed strict-PPT output laws (`IsPPT encBool`).
* `eval_exec_execSystem_fsfe_maliciousAndEnv_eq_false`,
  `advantage_execSystem_gmwFot_andCircuit_eq_one`,
  `not_indistinguishableWithin_ucTypedPushGame_gmwFot_andCircuit`: active-OT separation against
  every native `PushComponent` (and unbounded pull) simulator at every ideal fuel `fuel₂`.
* `ucTypedPushSystem_gmwPassiveProtocol_readView_fuel_sharpness`,
  `ucTypedPushSystem_gmwPassiveProtocol_abort_fuel_sharpness`,
  `ucTypedPushSystem_gmwPassiveProtocol_deliver_fuel_sharpness`: single-step timeout sharpness.

## References

* [BonehShoup2023], v0.6, §§23.5.3, 23.5.7, Ex. 23.4–23.5; [Canetti2020], §§3.1.2, 4;
  [Goldreich2004], §7.3.4 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open TypedPush (ActiveToken EnvDelivery EnvOutcome PortInput PortSig PushComponent PushOutcome
  PushRole SchedulerState SystemState TypedSystem UCEnvCont UCAdvState execSystem pushWiring
  ucAdvAction ucAdvComp ucAdvSig ucEnvAction ucEnvComp ucEnvSig ucNodeSig ucProtoComp
  ucPullBridgeFuel ucTypedPushGame ucTypedPushSystem)
open scoped ENNReal NNReal

/-! ### 1. Call upper bounds and reachable-run sampling budget -/

private theorem pmf_eq_pure {α : Type*} {p : PMF α} {a : α} (h : p a = 1) : p = PMF.pure a := by
  have hs : p.support = {a} := (PMF.apply_eq_one_iff p a).mp h
  ext x
  by_cases hx : x = a
  · simp [hx, h]
  · simp [hx, (PMF.apply_eq_zero_iff p x).mpr (by simpa [hs] using hx)]
private theorem isSampleBounded_sample {ι α : Type} {I : ι → Type} {p : ProbComp α} {m : ℕ}
    (hp : p.IsQueryBounded m) : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ : ι => 0)
      (ProbOracleComp.sample (spec := I) p) m := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
  exact OracleComp.IsCostBounded.interpret (fun _ => OracleComp.IsCostBounded.query _) hp
private theorem isBounded_comp_zero {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} {A : Machine J E} {P : Machine I J} {u : ℕ} (hAi : A.init.IsQueryBounded u)
    (hAh : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ : ιJ => 0)
      ((A.handle q).run s) u) (hP : P.IsBounded 0) : (A.comp P).IsBounded u :=
  ⟨(hP.1.bind fun _ => hAi.bind fun _ => .pure _ 0).mono (by omega), fun q s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr <| OracleComp.IsCostBounded.run_interpret
      (fun | .inl k, _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
                (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query k))
           | .inr j, sP => (hP.2 j sP).mono (by omega)) (hAh q s.1) s.2⟩

section Positive

variable {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))

private theorem isBounded_gmwComposed (κ : ℕ) (C C' : Finset (Fin 2)) :
    ((multiHybridWrap (gmwHybrid C_circ κ C)).comp
      (sessionRouter C' fun (_ : Fin (2 * C_circ.size)) => (fot Bool).toProtocol κ C')).IsBounded
      2 := by
  let J := multiPartySpec (2 * C_circ.size) 2 (OTInput Bool) (OTOutput Bool)
  let c0 := Sum.elim (fun _ : ℕ => 1) fun _ : SubSessionCall (2 * C_circ.size) 2 (OTInput Bool) => 0
  have hP : (sessionRouter C' fun (_ : Fin (2 * C_circ.size)) =>
      (fot Bool).toProtocol κ C').IsBounded 0 := Nat.mul_zero (2 * C_circ.size) ▸
    SSP.isBounded_parFinDep fun _ => isBounded_routeCorrupt C' (fot_isBounded Bool κ C')
  have hlift {α : Type} {p : ProbOracleComp J α} (hp : OracleComp.IsCostBounded c0 p 2) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 0) (liftMultiParty
        (NQ := RoutedNetQ 2 (OTInput Bool) OTBackdoor)
        (NR := RoutedNetR (OTOutput Bool) OTBackdoorReply) p) 2 :=
    hp.interpret fun | .inl _ => .query _ | .inr _ => .query _
  have hS1 {α β : Type} [Fintype α] [Nonempty α] {k : α → ProbOracleComp J β} {m : ℕ}
      (hk : ∀ x, OracleComp.IsCostBounded c0 (k x) m) :=
    ((isSampleBounded_sample (ProbComp.isQueryBounded_uniform α)).bind hk).mono
      (by omega : 1 + m ≤ m + 1)
  have hQ0 {β : Type} (j : Fin (2 * C_circ.size)) (i : Fin 2) (x : OTInput Bool)
      {k : Option (OTOutput Bool) → ProbOracleComp J β} {m : ℕ}
      (hk : ∀ r, OracleComp.IsCostBounded c0 (k r) m) :
      OracleComp.IsCostBounded c0 (queryOT j i x >>= k) m :=
    Nat.zero_add m ▸ (OracleComp.IsCostBounded.query (cost := c0) (q := Sum.inr ⟨j, i, x⟩)).bind hk
  have hhyb : ∀ q s, OracleComp.IsCostBounded c0 (((gmwHybrid C_circ κ C).handle q).run s) 2 := by
    rintro (⟨_, _ | _⟩ | gq) s
    · dsimp only [gmwHybrid, StateT.run]
      split_ifs <;> exact .pure _ 2
    · exact .pure _ 2
    · cases gq <;> dsimp only [gmwHybrid, StateT.run, handlePrepMulGate, handleFinishMulGate] <;>
        repeat first
          | exact .pure _ _ | refine hS1 fun _ => ?_ | refine hQ0 _ _ _ fun _ => ?_ | split
  refine isBounded_comp_zero (OracleComp.IsCostBounded.pure _ 2) (fun q s => ?_) hP
  rcases q with p | outer | ⟨j, sq⟩
  · exact hlift (hhyb (.inl p) s)
  · rw [show _ = _ from multiHybridWrap_handle_inr_outer (gmwHybrid C_circ κ C) outer s]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hlift (hhyb (.inr outer) s))
  · rw [show _ = _ from multiHybridWrap_handle_inr_sub (gmwHybrid C_circ κ C) j sq s]
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _)
      fun _ => .pure _ 2).mono (by simp only [Sum.elim_inr, Nat.zero_add, le_rfl])

/-- Sharp-constant `2`-call upper bound for `gmwPassiveProtocol C_circ` (reached on multiplication
gates) after discharging `0`-call `fot Bool` queries; pair with
`TypedPush.isQueryBounded_run_ucTypedPushSystem` on the real side. -/
theorem gmwPassiveProtocol_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwPassiveProtocol C_circ κ C).IsBounded 2 := isBounded_gmwComposed C_circ κ C ∅

/-- Sharp-constant `2`-call upper bound for `gmwFotProtocol C_circ` (reached on multiplication
gates) after discharging `0`-call `fot Bool` queries. -/
theorem gmwFotProtocol_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwFotProtocol C_circ κ C).IsBounded 2 := isBounded_gmwComposed C_circ κ C C

/-- Sharp-constant per-activation upper bound for `gmwPassiveSim C_circ`: `1` when `C = ∅`
(improving the uniform `2` bound) and `2` when `C.Nonempty`. Apply
`Machine.IsBounded.isExtQueryBounded` for the matching external-query bound. -/
theorem gmwPassiveSim_isBounded_tight (κ : ℕ) (C : Finset (Fin 2)) :
    (gmwPassiveSim C_circ κ C).IsBounded (if C = ∅ then 1 else 2) := by
  by_cases hC : C = ∅
  · subst hC
    refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q s => ?_⟩
    rcases q with ⟨_, _⟩ | gq | ⟨_, sq⟩
    · exact OracleComp.IsCostBounded.liftBind _ _ 0 fun r => by cases r <;> exact .pure _ 0
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      change OracleComp.IsQueryBounded (simHandleOuter C_circ ∅ gq s) 1
      cases gq <;> dsimp only [simHandleOuter, simStepPrepMulGate, simStepFinishMulGate,
          simStepDeliverOutput] <;> (try simp only [Finset.notMem_empty, or_self, ↓reduceIte]) <;>
        repeat first
          | exact .pure _ _ | cases r | split
          | refine OracleComp.IsCostBounded.liftBind _ _ 0 fun r => ?_
    · cases sq <;> exact .pure _ 1
  · simp only [hC, ↓reduceIte, gmwPassiveSim_isBounded]

/-- Ideal reachable-run sampling budget under `compSim (gmwPassiveSim C_circ) A`, combining
`fsfe_isBounded` (`tP = 0`), `gmwPassiveSim_isBounded_tight`, and `ucCompSimBound`. -/
theorem isQueryBounded_run_ucTypedPushSystem_fsfe_compSim {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R)
    {κ tA tZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded tA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    (TypedPush.run (ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) C Z κ) z fuel).IsQueryBounded
      (ucCompSimBound (if C = ∅ then 1 else 2) tA +
        fuel * max tZ (ucCompSimBound (if C = ∅ then 1 else 2) tA)) := by
  simpa only [Nat.add_zero, Nat.max_zero] using TypedPush.isQueryBounded_run_ucTypedPushSystem
    (fsfe_isBounded (circuitFunctionality 2 n k C_circ) κ C)
    (hA.comp (gmwPassiveSim_isBounded_tight C_circ κ C)) hZ fuel

/-! ### 2. Exact pull-to-push transfer and concrete `Game.IndistinguishableWithin` -/

/-- Exact `PMF (Option Bool)` equality (`gmwPassiveProtocol` vs. `fsfe` + `compSim`).
`TypedPush.exec`, `CloseTo.refl`, and `Computational.Close.of_eval_eq` follow; `C = ∅` is `rfl`. -/
theorem eval_run_ucTypedPushSystem_gmwPassiveProtocol_eq {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (tA * if C = ∅ then 1 else 2) ≤ fuelI) :
    (TypedPush.run (ucTypedPushSystem (gmwPassiveProtocol C_circ) A C Z κ) z fuelR).eval =
      (TypedPush.run (ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) C Z κ) z fuelI).eval := by
  have hS := hA.comp (gmwPassiveSim_isBounded_tight C_circ κ C).isExtQueryBounded
  rw [TypedPush.eval_run_ucTypedPushSystem (gmwPassiveProtocol C_circ) A C Z κ z hZ hA hfuelR,
    TypedPush.eval_run_ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (compSim (gmwPassiveSim C_circ) A) C Z κ z hZ hS hfuelI,
    exec_eq_exec_dummy (gmwPassiveProtocol C_circ) A C Z κ z,
    exec_compSim (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) A C Z κ z, exec_gmwPassiveProtocol_eq]

/-- Direct dummy-adversary `PMF (Option Bool)` equality against `gmwPassiveSim C_circ` (`tA = 1`,
`tS = if C = ∅ then 1 else 2`); `TypedPush.exec` and `Close.of_eval_eq` follow directly. -/
theorem eval_run_ucTypedPushSystem_gmwPassiveProtocol_dummy_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
    (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR)
    (hfuelI : ucPullBridgeFuel bZ (if C = ∅ then 1 else 2) ≤ fuelI) :
    (TypedPush.run (ucTypedPushSystem (gmwPassiveProtocol C_circ)
      (dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
      C Z κ) z fuelR).eval =
      (TypedPush.run (ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) C Z κ) z fuelI).eval := by
  rw [TypedPush.eval_run_ucTypedPushSystem (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) C Z κ
      z hZ (Machine.isExtQueryBounded_id _) hfuelR,
    TypedPush.eval_run_ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) C Z κ z hZ
      (gmwPassiveSim_isBounded_tight C_circ κ C).isExtQueryBounded hfuelI,
    exec_gmwPassiveProtocol_eq]

/-- Concrete `0`-error `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and
`Within` using `ProbOracleComp.IsQueryBounded` and `Machine.IsExtQueryBounded` directly. -/
theorem ucTypedPushGame_gmwPassiveProtocol_indistinguishableWithin {Q R : Type} {Resource : Type*}
    (A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R)
    {Within : ℕ → Resource →
      UCTest 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R → Prop}
    {fuelR fuelI : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ tA, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        (A κ test.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuelR κ test.aux ∧
        ucPullBridgeFuel bZ (tA * if test.corrupted = ∅ then 1 else 2) ≤ fuelI κ test.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (gmwPassiveProtocol C_circ) A fuelR)
      (ucTypedPushGame (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (compSim (gmwPassiveSim C_circ) A) fuelI) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, tA, hZ, hA, hfR, hfI⟩ := hsuff κ r test hw
  simp only [ucTypedPushGame, TypedPush.typedPushGame, TypedPush.eval_exec,
    eval_run_ucTypedPushSystem_gmwPassiveProtocol_eq C_circ A test.corrupted test.env κ test.aux
      hZ hA hfR hfI, Game.advantage_self, le_rfl]

/-! ### 3. `Profile.execCut` closed uniform strict-PPT output laws -/

/-- Closed uniform strict-PPT output laws (`IsPPT encBool`) for real and ideal `compSim`
`ucTypedPushSystem` runs under `gmwPassiveExecCutSource` (fixed `(n, k, C_circ)`). -/
theorem isPPT_ucTypedPushSystem_gmwPassive_execCut {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : (gmwPassiveExecCutSource n k C_circ.size ctl).Eligible ctl A) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : (gmwPassiveExecCutSource n k C_circ.size ctl).Tests (sfePartyPort 2 n k) ctl A C Z)
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * if C = ∅ then 1 else 2) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z =>
      TypedPush.exec (ucTypedPushSystem (gmwPassiveProtocol C_circ) A C Z κ) z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z =>
        TypedPush.exec (ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
          (compSim (gmwPassiveSim C_circ) A) C Z κ) z (fuelI κ z)) := by
  have hreal := (isPPT_real_exec_gmwPassive_execCut C_circ ctl hA C hZ).congr fun κ z =>
    (TypedPush.eval_exec_ucTypedPushSystem (gmwPassiveProtocol C_circ) A C Z κ z
      (hZq κ z) (hAq κ) (hfuelR κ z)).symm
  exact ⟨hreal, hreal.congr fun κ z => by
    rw [TypedPush.eval_exec, TypedPush.eval_exec,
      eval_run_ucTypedPushSystem_gmwPassiveProtocol_eq C_circ A C Z κ z
        (hZq κ z) (hAq κ) (hfuelR κ z) (hfuelI κ z)]⟩

/-- Steadiness-free closed strict-PPT output laws under a `PolyBounded` `WordInterface.requestCost`
bound `B` on `Z`; `hcost` supplies `ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z))` directly. -/
theorem isPPT_ucTypedPushSystem_gmwPassive_of_cost {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveCompNetQ C_circ.size) (GMWPassiveCompNetR n k C_circ.size) Q R}
    (hA : A.IsPPT (gmwPassiveRealNetPort n k C_circ.size) ctl) (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k)) Q R}
    (hZ : Z.IsPPT (sfePartyPort 2 n k) ctl) {B : ℕ × List Bool → ℕ}
    (hB : PolyBounded (fun p : ℕ × List Bool => p.1 + p.2.length) B)
    (hcost : ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort 2 n k) ctl).requestCost (Z κ z) (B (κ, z)))
    {tA : ℕ → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (B (κ, z)) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (B (κ, z)) (tA κ * if C = ∅ then 1 else 2) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z =>
      TypedPush.exec (ucTypedPushSystem (gmwPassiveProtocol C_circ) A C Z κ) z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z =>
        TypedPush.exec (ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
          (compSim (gmwPassiveSim C_circ) A) C Z κ) z (fuelI κ z)) :=
  isPPT_ucTypedPushSystem_gmwPassive_execCut C_circ ctl ⟨hA, trivial⟩ C
    ⟨hZ, trivial, (execCap_gmwPassiveProtocol_of_cost C_circ ctl hA C hB hcost).1⟩
    (fun κ z => (hcost κ z).of_le fun | .inl _ => le_rfl | .inr _ => Nat.succ_pos _)
    hAq hfuelR hfuelI

/-- Direct dummy-adversary closed strict-PPT output laws pairing `dummyAdversary` with
`gmwPassiveSim C_circ` (without `compSim`) for every uniform strict-PPT environment `Z`. -/
theorem isPPT_ucTypedPushSystem_gmwPassive_dummy (C : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)}
    (hZ : Z.IsPPT (sfePartyPort 2 n k) (gmwPassiveRealNetPort n k C_circ.size))
    {bZ fuelR fuelI : ℕ → List Bool → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (if C = ∅ then 1 else 2) ≤ fuelI κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem (gmwPassiveProtocol C_circ)
      (dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
      C Z κ) z (fuelR κ z)) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
        (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) C Z κ) z (fuelI κ z)) := by
  let D := dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
  have hreal := (isPPT_real_exec_gmwPassive_execCut C_circ (gmwPassiveRealNetPort n k C_circ.size)
    (gmwPassiveExecCutSource_eligible_dummy n k C_circ.size) C
    (gmwPassiveExecCutSource_tests_dummy n k C_circ.size C hZ)).congr fun κ z =>
    (TypedPush.eval_exec_ucTypedPushSystem (gmwPassiveProtocol C_circ) D C Z κ z
      (hZq κ z) (Machine.isExtQueryBounded_id _) (hfuelR κ z)).symm
  exact ⟨hreal, hreal.congr fun κ z => by
    rw [TypedPush.eval_exec, TypedPush.eval_exec,
      eval_run_ucTypedPushSystem_gmwPassiveProtocol_dummy_eq C_circ C Z κ z
        (hZq κ z) (hfuelR κ z) (hfuelI κ z)]⟩

end Positive

/-! ### 4. Active-OT separation against arbitrary native `PushComponent` simulators -/

private abbrev andFsfe := fsfe (circuitFunctionality 2 1 1 andCircuit)

private def SafeAndComp : ProbOracleComp (execSpec 2 (SFEInput (BitString 1))
    (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR) Bool → Prop
  | .pure b => b ≠ true
  | .liftBind (.inl _) _ => False
  | .liftBind (.inr (.inl _)) c => ∀ r, r ≠ some (.output fun _ => true) → SafeAndComp (c r)
  | .liftBind (.inr (.inr _)) c => ∀ r, SafeAndComp (c r)

private theorem runFrom_safeAndComp {κ : ℕ} {S} (m : ℕ) :
    ∀ {ts st y}, y ∈ (TypedPush.runFrom (execSystem (ucProtoComp andFsfe.toProtocol κ {0}) S
      (ucEnvComp maliciousAndEnv κ)) m ts st).eval.support →
    (st.node .proto).inputs 1 = some (fun _ => false) → (∀ w, ts.token ≠ .env (.start w)) →
    ts.output ≠ some true → ts.token ≠ .env (.deliver ⟨.partyReply, some (.output fun _ => true)⟩) →
    (∀ x c, st.env = some ⟨.inl x, c⟩ → ∀ r, r ≠ some (.output fun _ => true) → SafeAndComp (c r)) →
    (∀ q c, st.env = some ⟨.inr q, c⟩ → ∀ r, SafeAndComp (c r)) → y.1.output ≠ some true := by
  induction m with
  | zero => exact fun hy _ _ hout _ _ _ => by simp_all [TypedPush.runFrom_zero]
  | succ m ih =>
    intro ts st y hy hlock hns hout hnb he1 he2
    supp_cases hy [TypedPush.runFrom_succ] with ⟨x, hx, hy'⟩
    rcases ho : ts.output with _ | _
    · rcases ht : ts.token with d | ⟨i, inp⟩
      · supp_cases hx [TypedPush.step, ho, ht] with ⟨⟨o, e'⟩, hsup, rfl⟩
        have hadv {p} (hp : SafeAndComp p) (h : (o, e') ∈ (ucEnvAction <$> advance p).eval.support)
            : y.1.output ≠ some true := by
          rcases p with b | ⟨_ | _ | _, c⟩
          case liftBind.inl => exact hp.elim
          all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
          · exact ih hy' hlock hns (fun h => hp (Option.some.inj h)) hnb nofun nofun
          · exact ih hy' hlock nofun hout nofun (fun | _, _, rfl => hp) nofun
          · exact ih hy' hlock nofun hout nofun nofun (fun | _, _, rfl => hp)
        rcases d with w | ⟨_ | _, r⟩ | _ <;> rcases he : st.env with _ | ⟨_ | _, _⟩ <;>
          (try exact absurd ht (hns w)) <;> rw [he] at hsup
        case deliver.partyReply.some.inl => exact hadv (he1 _ _ he r fun hr => hnb (hr ▸ ht)) hsup
        case deliver.advReply.some.inr => exact hadv (he2 _ _ he r) hsup
        all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
        all_goals exact ih hy' hlock hns (by simp) hnb (he ▸ he1) (he ▸ he2)
      · by_cases hh : i ∈ ts.halted
        · supp_cases hx [TypedPush.step, ho, ht, hh]
          exact ih hy' hlock nofun nofun nofun he1 he2
        · supp_cases hx [TypedPush.step, ho, ht, hh] with ⟨⟨o, s'⟩, hsup, rfl⟩
          rcases i with _ | _
          · rcases o with ⟨_ | _, _⟩ | _ | _ <;> exact ih hy' hlock nofun hout nofun he1 he2
          · rcases inp with ⟨_ | _, q⟩ <;>
              supp_cases hsup [execSystem, ucProtoComp, bind_pure_comp] with ⟨⟨r, sP'⟩, hm, heq⟩ <;>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            · rcases q with ⟨p, q⟩
              fin_cases p <;> simp only [corruptRouter, Finset.mem_singleton, Fin.mk_zero,
                Fin.mk_one, IdealFunctionality.toProtocol, andFsfe, fsfe, StateT.run,
                ProbOracleComp.sample_pure, ↓reduceIte, one_ne_zero] at hm <;>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
              · exact ih hy' (by simpa using hlock) nofun hout nofun he1 he2
              · refine ih hy' (by cases q <;> simp [SFEState.input, hlock]) nofun hout ?_ he1 he2
                rcases q with _ | _ <;> intro htr <;> simp only [SchedulerState.stepNode_emit,
                  execSystem, pushWiring, ActiveToken.ofDest, SFEState.input, SFEState.partyOutput,
                  SFEState.eval?] at htr
                · simp [hlock] at htr
                · split_ifs at htr with _ hall _
                  · have h0 : _ && ((st.node .proto).inputs 1).get (hall 1) 0 = true :=
                      congrFun (by simpa using htr : _ = fun _ : Fin 1 => true) 0
                    simp [Option.some.inj ((Option.some_get (hall 1)).trans hlock)] at h0
                  all_goals simp at htr
            · exact ih hy' ((SystemState.updateNode_node_self st .proto sP').symm ▸
                (SFEState.monotone_of_mem_support_runFrom _ κ {0} _ _ <| (Machine.runFrom_query _
                  (Sum.inr q) _).symm ▸ hm).inputs_lock 1 _ hlock) nofun hout nofun he1 he2
    · supp_cases hx [TypedPush.step, ho]
      exact ih hy' hlock hns hout hnb he1 he2

/-- Ideal-world rejection against every native `PushComponent` simulator `S` at every `fuel : ℕ`
for `maliciousAndEnv` against `fsfe (circuitFunctionality 2 1 1 andCircuit)` at `C = {0}`. -/
theorem eval_exec_execSystem_fsfe_maliciousAndEnv_eq_false (κ : ℕ)
    (S : PushComponent (ucAdvSig 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)) (fuel : ℕ) (z : List Bool) :
    (TypedPush.exec (execSystem
      (ucProtoComp (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol κ {0})
      S (ucEnvComp maliciousAndEnv κ)) z fuel).eval = PMF.pure false := by
  let S0 := execSystem (ucProtoComp andFsfe.toProtocol κ {0}) S (ucEnvComp maliciousAndEnv κ)
  have hnt : true ∉ (TypedPush.exec S0 z fuel).eval.support := fun ht => by
    supp_cases ht [TypedPush.eval_exec, TypedPush.eval_run] with
      ⟨_ | _ | _, ⟨_, hinit, ⟨ts, st⟩, hrun, hts⟩, ho⟩ <;> cases ho
    supp_cases hinit [S0, TypedPush.eval_initSystem_execSystem] with ⟨_, hsE, sS, _, _, hsF, rfl⟩
    supp_cases hsE [ucEnvComp]
    supp_cases hsF [ucProtoComp, IdealFunctionality.toProtocol, andFsfe, fsfe]
    obtain ⟨k₁, h1, hk₁⟩ : ∃ k₁, S0.env.handle (.start z) none = pure (.emit .partyQuery
        (1, .input fun _ => false), some ⟨.inl (1, .input fun _ => false), k₁⟩) ∧
        ∀ r, r ≠ some (SFEOutput.output fun _ => true) → SafeAndComp (k₁ r) :=
      ⟨_, rfl, fun _ _ _ _ _ _ vr => match extractAttackPair vr with
        | (_, _) => fun _ _ _ _ _ _ _ h => decide_eq_true_iff.not.mpr h⟩
    have h2 : (S0.comp .proto).handle ⟨.partyQuery, (1, .input fun _ => false)⟩ {} = pure (.emit
        .partyReply none, { inputs := Function.update (fun _ => none) 1 (some fun _ => false) }) :=
      by simp [S0, execSystem, ucProtoComp, corruptRouter, IdealFunctionality.toProtocol, andFsfe,
        fsfe, StateT.run, SFEState.input]
    rcases fuel with _ | _ | m
    case succ.succ =>
      rw [TypedPush.runFrom_succ_env_of_pure S0 (m + 1) rfl rfl h1,
        TypedPush.runFrom_succ_node_of_pure S0 m rfl rfl (Finset.notMem_empty _) h2] at hrun
      exact runFrom_safeAndComp m hrun (by simp [S0, SystemState.updateNode, Function.update])
        nofun nofun nofun (fun | _, _, rfl => hk₁) nofun hts
    all_goals try rw [TypedPush.runFrom_succ_env_of_pure S0 0 rfl rfl h1] at hrun
    all_goals simp_all [TypedPush.runFrom_zero, SchedulerState.initial]
  have hsum := (TypedPush.exec S0 z fuel).eval.tsum_coe
  exact pmf_eq_pure (by rwa [tsum_bool, (PMF.apply_eq_zero_iff _ _).mpr hnt, add_zero] at hsum)

private theorem isQueryBounded_maliciousAndEnv (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (maliciousAndEnv κ z) 13 :=
  (show OracleComp.IsQueryBounded (maliciousAndEnv κ z) 13 by
    simpa only [Polynomial.eval_C] using maliciousAndEnv_polyBounded κ z).of_le
    fun q => by cases q <;> simp

/-- Active-OT distinguishing advantage `1` at `C = {0}` on `andCircuit` for every native
`PushComponent` simulator `S` (no `IsExtQueryBounded`) and every ideal fuel `fuel₂ : ℕ`, once
`ucPullBridgeFuel 13 1 ≤ fuel₁` (`53`). -/
theorem advantage_execSystem_gmwFot_andCircuit_eq_one (κ : ℕ) (z : List Bool)
    (S : PushComponent (ucAdvSig 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR))
    {fuel₁ : ℕ} (hfuel₁ : ucPullBridgeFuel 13 1 ≤ fuel₁) (fuel₂ : ℕ) :
    Game.advantage
      (TypedPush.exec (ucTypedPushSystem (gmwFotProtocol andCircuit)
        (dummyAdversary 2 ActiveNetQ ActiveNetR) {0} maliciousAndEnv κ) z fuel₁).eval
      (TypedPush.exec (execSystem
        (ucProtoComp (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol κ {0})
        S (ucEnvComp maliciousAndEnv κ)) z fuel₂).eval = 1 := by
  let S₀ : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (SFEBackdoor 2)
      (SFEBackdoorReply 2) ActiveNetQ ActiveNetR :=
    fun _ _ => { State := PUnit, init := pure (), handle := fun _ s => pure (.inl none, s) }
  have hS₀ : (exec (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      S₀ {0} maliciousAndEnv κ z).eval = PMF.pure false :=
    (TypedPush.eval_exec_ucTypedPushSystem (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
      S₀ {0} maliciousAndEnv κ z (isQueryBounded_maliciousAndEnv κ z)
      (fun _ _ => OracleComp.IsCostBounded.pure _ 0) (fuel := ucPullBridgeFuel 13 0)
      le_rfl).symm.trans (eval_exec_execSystem_fsfe_maliciousAndEnv_eq_false κ (ucAdvComp S₀ κ {0})
      (ucPullBridgeFuel 13 0) z)
  have hR := TypedPush.eval_exec_ucTypedPushSystem (gmwFotProtocol andCircuit)
    (dummyAdversary 2 ActiveNetQ ActiveNetR) {0} maliciousAndEnv κ z
    (isQueryBounded_maliciousAndEnv κ z) (Machine.isExtQueryBounded_id _) hfuel₁
  have hgoal := advantage_gmwFot_andCircuit_eq_one S₀ κ z
  rwa [advantage, ← hR, hS₀, ← eval_exec_execSystem_fsfe_maliciousAndEnv_eq_false κ S fuel₂ z]
    at hgoal

/-- Concrete `Game.IndistinguishableWithin` refutation: no pull simulator `S` (unbounded) and no
`fuel₂` achieve `ε`-indistinguishability when `⟨{0}, maliciousAndEnv, aux⟩` is admissible with
`ucPullBridgeFuel 13 1 ≤ fuel₁ κ aux` and `ε κ r < 1`. -/
theorem not_indistinguishableWithin_ucTypedPushGame_gmwFot_andCircuit {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) ActiveNetQ ActiveNetR → Prop}
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    {fuel₁ fuel₂ : ℕ → List Bool → ℕ} {ε : ℕ → Resource → ℝ≥0}
    (hw : ∃ κ r aux, Within κ r ⟨{0}, maliciousAndEnv, aux⟩ ∧
      ucPullBridgeFuel 13 1 ≤ fuel₁ κ aux ∧ ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (gmwFotProtocol andCircuit) (dummyAdversary 2 ActiveNetQ ActiveNetR) fuel₁)
      (ucTypedPushGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S fuel₂)
      Within ε := by
  rintro hInd
  obtain ⟨κ, r, aux, hadm, hf₁, hlt⟩ := hw
  exact Game.IndistinguishableWithin.not_of_lt κ r ⟨{0}, maliciousAndEnv, aux⟩ hadm (by
    simpa only [ucTypedPushGame, TypedPush.typedPushGame, ucTypedPushSystem] using
      (advantage_execSystem_gmwFot_andCircuit_eq_one κ aux (ucAdvComp S κ {0}) hf₁ _).symm ▸ hlt)
    hInd

/-! ### 5. Exact single-step fuel-timeout sharpness (real and ideal sides) -/

/-- Single-query outer-network environment issuing `gq : GMWNetQ` behind the adversary port and
deciding `true` on reply. -/
@[expose] def gmwSingleNetEnv (n k gCount : ℕ) (gq : GMWNetQ) :
    Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n gCount) (GMWPassiveNetR n k gCount) :=
  fun _ _ => queryAdv (.inr (.outer gq)) >>= fun _ => pure true

section RunOut

variable {eSig : PortSig} {nSig : PushRole → PortSig} (S : TypedSystem eSig nSig)

private noncomputable abbrev runOut (f : ℕ) (ts : SchedulerState eSig nSig) (st : SystemState S) :
    PMF (Option Bool) :=
  (TypedPush.runFrom S f ts st).eval.map fun x => x.1.output
private theorem runOut_succ_env {f : ℕ} {ts : SchedulerState eSig nSig}
    {d : EnvDelivery eSig} {st : SystemState S} {o : EnvOutcome eSig} {e' : S.env.State}
    (ho : ts.output = none) (ht : ts.token = .env d) (h : S.env.handle d st.env = pure (o, e')) :
    runOut S (f + 1) ts st = runOut S f (ts.stepEnv S.wiring o) { st with env := e' } := by
  simp only [runOut, TypedPush.runFrom_succ_env_of_pure S f ho ht h]
private theorem runOut_pure_node (i : PushRole) {f : ℕ} {ts : SchedulerState eSig nSig}
    {inp : PortInput (nSig i)} {st : SystemState S} {o : PushOutcome (nSig i)}
    {s' : (S.comp i).State} (ho : ts.output = none) (ht : ts.token = .node i inp)
    (hh : ts.halted = ∅) (h : (S.comp i).handle inp (st.node i) = pure (o, s')) :
    runOut S (f + 1) ts st = runOut S f (ts.stepNode S.wiring i o) (st.updateNode i s') := by
  simp only [runOut, TypedPush.runFrom_succ_node_of_pure S f ho ht (by simp [hh]) h]
private theorem runOut_none_of_succ {f : ℕ} {ts : SchedulerState eSig nSig} {st : SystemState S}
    (h : runOut S (f + 1) ts st = PMF.pure none) : runOut S f ts st = PMF.pure none :=
  pmf_eq_pure <| le_antisymm (PMF.coe_le_one _ _) <| by
    have hsub := ProbComp.eval_iterate_none_antitone
      (step := fun y : SchedulerState _ _ × SystemState S => TypedPush.step S y.1 y.2)
      (output := fun y => y.1.output)
      (fun y _ hy => TypedPush.step_of_output_isSome S (by simp only [hy, Option.isSome_some]) y.2)
      (pure (ts, st)) (Nat.le_succ f)
    have h1 : runOut S (f + 1) ts st none = 1 := by simp only [h, PMF.pure_apply_self]
    simp only [pure_bind, ProbComp.eval_map] at hsub
    exact h1.symm.trans_le hsub
private theorem runOut_map_getD {f : ℕ} {ts : SchedulerState eSig nSig} {st : SystemState S}
    {o : Option Bool} (h : runOut S f ts st = PMF.pure o) :
    (TypedPush.runFrom S f ts st).eval.map (fun y => y.1.output.getD false) =
      PMF.pure (o.getD false) := by
  simpa only [runOut, PMF.map_comp, Function.comp_def, PMF.pure_map] using
    congrArg (PMF.map fun x : Option Bool => x.getD false) h

end RunOut

private theorem runOut_decide_end {m : ℕ} {PI PO NQ NR Q R : Type} {π : Protocol m PI PO NQ NR}
    {A : ExecAdversary m PI PO NQ NR Q R} {C : Finset (Fin m)} {Z : Environment m PI PO Q R}
    {κ f : ℕ} {ts : SchedulerState (ucEnvSig m PI PO Q R) (ucNodeSig m PI PO NQ NR Q R)}
    {st : SystemState (ucTypedPushSystem π A C Z κ)} {q : Q} {r : R} (ho : ts.output = none)
    (ht : ts.token = .env (.deliver ⟨TypedPush.PushEnvIn.advReply, r⟩))
    (he : st.env = some ⟨.inr q, fun _ => pure true⟩) (hf : f = 0 ∨ f = 1) :
    runOut (ucTypedPushSystem π A C Z κ) f ts st =
      if f = 0 then PMF.pure none else PMF.pure (some true) := by
  rcases hf with rfl | rfl
  · simp [runOut, TypedPush.runFrom_zero, ho]
  · rw [runOut_succ_env (ucTypedPushSystem π A C Z κ) ho ht (o := .decide true) (e' := none)
      (he ▸ rfl)]
    simp [runOut, TypedPush.runFrom_zero]

private theorem runOut_singleNet_real {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2)) (gq : GMWNetQ)
    (κ : ℕ) (z : List Bool) (sG sG' : GMWState n C_circ.size)
    (sOT : (sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) => (fot Bool).toProtocol κ ∅).State)
    (r : GMWNetR n k C_circ.size)
    (h : ((gmwHybrid C_circ κ C).handle (.inr gq)).run sG = pure (r, sG')) :
    let SR := ucTypedPushSystem (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) C
      (gmwSingleNetEnv n k C_circ.size gq) κ
    let st₀ : SystemState SR := ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle ()) (sG, sOT)⟩
    runOut SR 4 (.initial z) st₀ = PMF.pure none ∧
      runOut SR 5 (.initial z) st₀ = PMF.pure (some true) := by
  intro SR st₀
  let R := sessionRouter ∅ fun (_ : Fin (2 * C_circ.size)) => (fot Bool).toProtocol κ ∅
  have hc : Machine.closeEval (((gmwPassiveProtocol C_circ κ C).handle
      (.inr (.outer gq))).run (sG, sOT)) = PMF.pure (.inl r, (sG', sOT)) := by
    refine (Machine.closeEval_comp_handle (multiHybridWrap (gmwHybrid C_circ κ C)) R
      (.inr (.outer gq)) sG sOT).trans ?_
    rw [show _ = _ from multiHybridWrap_handle_inr_outer (gmwHybrid C_circ κ C) gq sG, h]
    dsimp only [liftMultiParty, liftHetMultiParty]
    change PMF.map _ (Machine.closeEval (R.runFrom ((fun p => (Sum.inl p.1, p.2)) <$>
      pure (r, sG')) sOT)) = _
    rw [map_pure, Machine.runFrom_pure, Machine.closeEval_pure]
    exact PMF.pure_map _ _
  have hp : ((SR.comp .proto).handle ⟨.netQuery, .inr (.outer gq)⟩ (sG, sOT)).eval =
      PMF.pure (.emit .netReply (.inr (.inl r)), (sG', sOT)) := by
    simp only [SR, ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp, ProbComp.eval_map]
    exact (congrArg (PMF.map _) ((closeEval_corruptRouter_inr_inr C (gmwPassiveProtocol C_circ κ C)
      (.outer gq) (sG, sOT)).trans ((congrArg (PMF.map _) hc).trans (PMF.pure_map _ _)))).trans
      (PMF.pure_map _ _)
  have go (f : ℕ) (hf : f = 0 ∨ f = 1) : runOut SR (f + 4) (.initial z) st₀ =
      if f = 0 then PMF.pure none else PMF.pure (some true) := by
    rw [runOut_succ_env SR rfl rfl (o := .emit .advQuery (.inr (.outer gq)))
        (e' := some ⟨.inr (.inr (.outer gq)), fun _ => pure true⟩) rfl,
      runOut_pure_node SR .adv (o := .emit .netQuery (.inr (.outer gq)))
        (s' := .waiting fun rr => pure (rr, ())) rfl rfl rfl rfl]
    rw [runOut, TypedPush.runFrom_succ_node SR _ rfl rfl (Finset.notMem_empty _),
      ProbComp.eval_bind]
    refine (congrArg (PMF.map _) <|
      (congrArg (PMF.bind · _) hp).trans (PMF.pure_bind _ _)).trans ?_
    refine (runOut_pure_node SR .adv (o := .emit .advReply (.inr (.inl r))) (s' := .idle ())
      rfl rfl rfl rfl).trans ?_
    exact runOut_decide_end rfl rfl rfl hf
  exact ⟨go 0 (.inl rfl), go 1 (.inr rfl)⟩

private theorem eval_run_gmw_init {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (C : Finset (Fin 2)) (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
    (κ : ℕ) (z : List Bool) (f : ℕ) :
    let SR := ucTypedPushSystem (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) C Z κ
    let SI := ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) C Z κ
    (TypedPush.run SR z f).eval = runOut SR f (.initial z)
        ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle ()) ({}, fun _ => {})⟩ ∧
      (TypedPush.run SI z f).eval = runOut SI f (.initial z)
        ⟨none, fun i => PushRole.casesOn i
          (UCAdvState.idle ({} : GMWPassiveSimState n k C_circ.size))
          ({} : SFEState 2 (BitString n))⟩ := by
  intro SR SI
  let sP₀ : (gmwPassiveProtocol C_circ κ C).State := ({}, fun _ => {})
  have hpi : (gmwPassiveProtocol C_circ κ C).init.eval = PMF.pure sP₀ := by
    dsimp only [Machine.init, gmwPassiveProtocol, Machine.comp, multiHybridWrap, pkgMultiHybridWrap,
      gmwHybrid, sessionRouter, hetSessionRouter, SSP.parFinDep, IdealFunctionality.toProtocol, fot,
      corruptRouter, sP₀]
    simp only [ProbComp.eval_bind, ProbComp.eval_pi_pure, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨?_, ?_⟩
  · rw [TypedPush.eval_run, show (TypedPush.initSystem SR).eval =
        PMF.pure ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle ()) sP₀⟩ by
      rw [TypedPush.eval_init_ucTypedPushSystem, hpi]
      simp only [dummyAdversary, Machine.id, ProbComp.eval_pure, PMF.pure_bind]
      exact PMF.pure_map _ sP₀, PMF.pure_bind]
  · rw [TypedPush.eval_run, TypedPush.eval_initSystem_of_pure SI
      ⟨none, fun i => PushRole.casesOn i (UCAdvState.idle ({} : GMWPassiveSimState n k C_circ.size))
        ({} : SFEState 2 (BitString n))⟩ rfl (fun | .adv => rfl | .proto => rfl), PMF.pure_bind]

private theorem adv_eq_one_of_pure {p q : PMF Bool} (hp : p = PMF.pure true)
    (hq : q = PMF.pure false) : Game.advantage p q = 1 := by
  rw [hp, hq, Game.advantage]
  simp [Game.succProbability]
private theorem isQueryBounded_gmwSingleNetEnv (n k gCount : ℕ) (gq : GMWNetQ) (κ : ℕ)
    (z : List Bool) : ProbOracleComp.IsQueryBounded (gmwSingleNetEnv n k gCount gq κ z) 1 :=
  (ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1)
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
private theorem sfeProto_backdoor {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (C : Finset (Fin 2)) (κ : ℕ) (q : SFEBackdoor 2) {s s' : SFEState 2 (BitString n)}
    (r : SFEBackdoorReply 2) (h : s.backdoor q = (r, s')) :
    (ucProtoComp (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol κ C).handle
      ⟨.netQuery, .inr q⟩ s = pure (.emit .netReply (.inr r), s') := by
  simp only [ucProtoComp, corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fsfe,
    StateT.run, ProbOracleComp.sample_pure, Functor.map, StateT.map, h]
  rfl

private def gmwDeliverCont {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (i : Fin 2) (a₁ : GMWPassiveSimState n k C_circ.size)
    (r : RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)) : ProbOracleComp
      (netSpec (RoutedNetQ 2 (SFEInput (BitString n)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (BitString k)) (SFEBackdoorReply 2)))
      (GMWPassiveNetR n k C_circ.size × GMWPassiveSimState n k C_circ.size) :=
  (match r with
    | .inl (some (.output y)) =>
      if i = 0 then pure (Sum.inl .ack, { a₁ with peerOut0 := some (fun j =>
          xor (a₁.wireShare0 (C_circ.outputs (finProdFinEquiv (0, j)))) (y j)) })
      else pure (Sum.inl .ack, { a₁ with peerOut1 := some (fun j =>
          xor (y j) (a₁.wireShare1 (C_circ.outputs (finProdFinEquiv (1, j))))) })
    | _ => pure (Sum.inl .ack, a₁)) >>= fun p => pure (Sum.inr p.1, p.2)

section Sharpness

variable {n k : ℕ} (C_circ : Circuit Boolean.signature (2 * n) (2 * k))

/-- Sharpness on `.readView 0` (init): `4/5` real vs. `2/3` ideal (advantage `1` at `3, 4`). -/
theorem ucTypedPushSystem_gmwPassiveProtocol_readView_fuel_sharpness (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
    let Z := gmwSingleNetEnv n k C_circ.size (.readView 0)
    let SR := ucTypedPushSystem (gmwPassiveProtocol C_circ) D C Z κ
    let SI := ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) 1 ∧ ucPullBridgeFuel 1 1 = 5 ∧
      (TypedPush.run SR z 4).eval none = 1 ∧ (TypedPush.run SR z 5).eval = PMF.pure (some true) ∧
      (TypedPush.run SI z 2).eval none = 1 ∧ (TypedPush.run SI z 3).eval = PMF.pure (some true) ∧
      Game.advantage (TypedPush.exec SR z 3).eval (TypedPush.exec SI z 3).eval = 1 ∧
      Game.advantage (TypedPush.exec SR z 4).eval (TypedPush.exec SI z 4).eval = 1 := by
  intro D Z SR SI
  let rR : GMWNetR n k C_circ.size := if (0 : Fin 2) ∈ C then
    .view (some (({} : GMWState n C_circ.size).extractView C_circ 0)) else .view none
  let rI : GMWNetR n k C_circ.size := if (0 : Fin 2) ∈ C then
    .view (some (({} : GMWPassiveSimState n k C_circ.size).extractView 0)) else .view none
  obtain ⟨hR4, hR5⟩ := runOut_singleNet_real C_circ C (.readView 0) κ z {} {} (fun _ => {}) rR (by
    dsimp only [gmwHybrid, StateT.run, rR]
    split_ifs <;> rfl)
  rw [← (eval_run_gmw_init C_circ C Z κ z 4).1] at hR4
  rw [← (eval_run_gmw_init C_circ C Z κ z 5).1] at hR5
  have hI (f : ℕ) (hf : f = 0 ∨ f = 1) : (TypedPush.run SI z (f + 2)).eval =
      if f = 0 then PMF.pure none else PMF.pure (some true) :=
    ((eval_run_gmw_init C_circ C Z κ z (f + 2)).2.trans <|
      (runOut_succ_env SI rfl rfl rfl).trans <| (runOut_pure_node SI .adv
        (o := .emit .advReply (.inr (.inl rI))) (s' := .idle {}) rfl rfl rfl (by
          dsimp only [SI, ucTypedPushSystem, execSystem, ucAdvComp, gmwPassiveSim, simHandleOuter,
            StateT.run, rI]
          split_ifs <;> rfl)).trans (runOut_decide_end rfl rfl rfl hf))
  have hR3 : (TypedPush.run SR z 3).eval = PMF.pure none := (eval_run_gmw_init C_circ C Z κ z 3).1
    |>.trans (runOut_none_of_succ SR ((eval_run_gmw_init C_circ C Z κ z 4).1.symm.trans hR4))
  have hI4 := (TypedPush.eval_run_eq_of_none_eq_zero SI z
    (by simp [hI 1 (.inr rfl)]) (by omega : 3 ≤ 4)).trans (hI 1 (.inr rfl))
  refine ⟨isQueryBounded_gmwSingleNetEnv n k C_circ.size (.readView 0) κ z, rfl,
    (congrArg (· none) hR4).trans (PMF.pure_apply_self none), hR5,
    (congrArg (· none) (hI 0 (.inl rfl))).trans (PMF.pure_apply_self none), hI 1 (.inr rfl),
    (Game.advantage_comm _ _).trans (adv_eq_one_of_pure
      (by simp [TypedPush.eval_exec, hI 1 (.inr rfl)]) (by simp [TypedPush.eval_exec, hR3])),
    (Game.advantage_comm _ _).trans (adv_eq_one_of_pure (by simp [TypedPush.eval_exec, hI4])
      ((TypedPush.eval_exec SR z 4).trans ((congrArg (PMF.map _) hR4).trans (PMF.pure_map _ _))))⟩

/-- Simultaneous sharpness of `ucPullBridgeFuel 1 1 = 5` on `.abort`: `4/5` on both sides. -/
theorem ucTypedPushSystem_gmwPassiveProtocol_abort_fuel_sharpness (C : Finset (Fin 2))
    (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
    let Z := gmwSingleNetEnv n k C_circ.size .abort
    let SR := ucTypedPushSystem (gmwPassiveProtocol C_circ) D C Z κ
    let SI := ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) C Z κ
    ProbOracleComp.IsQueryBounded (Z κ z) 1 ∧ ucPullBridgeFuel 1 1 = 5 ∧
      (TypedPush.run SR z 4).eval none = 1 ∧ (TypedPush.run SR z 5).eval = PMF.pure (some true) ∧
      (TypedPush.run SI z 4).eval none = 1 ∧
      (TypedPush.run SI z 5).eval = PMF.pure (some true) := by
  intro D Z SR SI
  obtain ⟨hR4, hR5⟩ := runOut_singleNet_real C_circ C .abort κ z {} { ctrl := { aborted := true } }
    (fun _ => {}) .ack rfl
  rw [← (eval_run_gmw_init C_circ C Z κ z 4).1] at hR4
  rw [← (eval_run_gmw_init C_circ C Z κ z 5).1] at hR5
  have hI (f : ℕ) (hf : f = 0 ∨ f = 1) : (TypedPush.run SI z (f + 4)).eval =
      if f = 0 then PMF.pure none else PMF.pure (some true) := by
    rw [(eval_run_gmw_init C_circ C Z κ z (f + 4)).2, runOut_succ_env SI rfl rfl rfl,
      runOut_pure_node SI .adv (o := .emit .netQuery (.inr .abort)) rfl rfl rfl rfl,
      runOut_pure_node SI .proto (o := .emit .netReply (.inr .ack))
        (s' := ({ aborted := true } : SFEState 2 _)) rfl rfl rfl
        (sfeProto_backdoor C_circ C κ .abort .ack rfl),
      runOut_pure_node SI .adv (o := .emit .advReply (.inr (.inl .ack)))
        (s' := .idle ({ aborted := true } : GMWPassiveSimState n k C_circ.size)) rfl rfl rfl rfl]
    exact runOut_decide_end rfl rfl rfl hf
  exact ⟨isQueryBounded_gmwSingleNetEnv n k C_circ.size .abort κ z, rfl,
    (congrArg (· none) hR4).trans (PMF.pure_apply_self none), hR5,
    by simp [hI 0 (.inl rfl)], hI 1 (.inr rfl)⟩

/-- Exact sharpness on `.deliverOutput i` (`i ∈ C`, `runFrom` from a post-sharing ready state):
real gives `4/5`, ideal gives `6/7 = ucPullBridgeFuel 1 2` (advantage `1` at `5, 6`), and
`¬ (gmwPassiveSim C_circ κ C).IsExtQueryBounded 1`. -/
theorem ucTypedPushSystem_gmwPassiveProtocol_deliver_fuel_sharpness {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size)
    let Z := gmwSingleNetEnv n k C_circ.size (.deliverOutput i)
    let SR := ucTypedPushSystem (gmwPassiveProtocol C_circ) D C Z κ
    let SI := ucTypedPushSystem (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) C Z κ
    let x : Fin 2 → BitString n := fun p j => if p = 0 then z.getD j.val false else false
    let sR₀ : SystemState SR := ⟨none, fun r => PushRole.casesOn r (.idle ())
      ({ ctrl := { inMask := fun _ => some (fun _ => false), gateDone := C_circ.size },
         inputs := fun p => some (x p) }, fun _ => {})⟩
    let sI₀ : SystemState SI := ⟨none, fun r => PushRole.casesOn r
      (.idle { hasMask := fun _ => true, gateDone := C_circ.size })
      { inputs := fun p => some (x p) }⟩
    ¬ (gmwPassiveSim C_circ κ C).IsExtQueryBounded 1 ∧ ucPullBridgeFuel 1 2 = 7 ∧
      ((TypedPush.runFrom SR 4 (.initial z) sR₀).eval.map (·.1.output)) none = 1 ∧
      ((TypedPush.runFrom SR 5 (.initial z) sR₀).eval.map (·.1.output)) = PMF.pure (some true) ∧
      ((TypedPush.runFrom SI 6 (.initial z) sI₀).eval.map (·.1.output)) none = 1 ∧
      ((TypedPush.runFrom SI 7 (.initial z) sI₀).eval.map (·.1.output)) = PMF.pure (some true) ∧
      Game.advantage ((TypedPush.runFrom SR 5 (.initial z) sR₀).eval.map (·.1.output.getD false))
        ((TypedPush.runFrom SI 5 (.initial z) sI₀).eval.map (·.1.output.getD false)) = 1 ∧
      Game.advantage ((TypedPush.runFrom SR 6 (.initial z) sR₀).eval.map (·.1.output.getD false))
        ((TypedPush.runFrom SI 6 (.initial z) sI₀).eval.map (·.1.output.getD false)) = 1 := by
  intro D Z SR SI x sR₀ sI₀
  let a₀ : GMWPassiveSimState n k C_circ.size :=
    { hasMask := fun _ => true, gateDone := C_circ.size }
  have hcd : a₀.canDeliver = true := by
    simp [a₀, GMWPassiveSimState.canDeliver, GMWPassiveSimState.inputsShared]
  have hnb : ¬ (gmwPassiveSim C_circ κ C).IsExtQueryBounded 1 := fun hb => by
    have hq := (OracleComp.isCostBounded_map_iff _ _ _).mp
      (hb (.inr (.outer (.deliverOutput i))) a₀)
    simp only [simHandleOuter, simStepDeliverOutput, hcd, hi, ↓reduceIte] at hq
    exact absurd ((OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 (.inr .ack))).1) (by simp)
  let g₀ : GMWState n C_circ.size := { ctrl :=
    { inMask := fun _ => some (fun _ => false), gateDone := C_circ.size }, inputs := (some <| x ·) }
  obtain ⟨hR4, hR5⟩ := runOut_singleNet_real C_circ C (.deliverOutput i) κ z g₀
    { g₀ with ctrl := { g₀.ctrl with delivered := Function.update g₀.ctrl.delivered i true } }
    (fun _ => {}) .ack (by
      simp [gmwHybrid, StateT.run, g₀, GMWControl.canDeliver, GMWControl.inputsShared])
  let f₁ : SFEState 2 (BitString n) :=
    { inputs := (some <| x ·), delivered := Function.update (fun _ => false) i true }
  let a₁ := { a₀ with delivered := Function.update a₀.delivered i true }
  let yO := f₁.partyOutput (circuitFunctionality 2 n k C_circ) i
  have hI (f : ℕ) (hf : f = 0 ∨ f = 1) : runOut SI (f + 6) (.initial z) sI₀ =
      if f = 0 then PMF.pure none else PMF.pure (some true) := by
    let k1 := gmwDeliverCont C_circ i a₁
    rw [runOut_succ_env SI rfl rfl rfl,
      runOut_pure_node SI .adv (o := .emit .netQuery (.inr (.deliver i)))
        (s' := .waiting fun _ => ProbOracleComp.query (.inl (i, .query)) >>= k1) rfl rfl rfl (by
        change (SI.comp .adv).handle ⟨.advQuery, .inr (.outer (.deliverOutput i))⟩ (.idle a₀) = _
        simp only [SI, ucTypedPushSystem, execSystem, ucAdvComp, gmwPassiveSim, simHandleOuter,
          simStepDeliverOutput, StateT.run, hcd, hi, ↓reduceIte, bind_assoc, map_eq_bind_pure_comp,
          a₁, k1, ProbOracleComp.query]
        rw [← map_eq_bind_pure_comp, ← PFunctor.FreeM.bind_eq_bind, advance_query, map_pure]
        simp only [ucAdvAction, Function.comp_def, PFunctor.FreeM.bind_eq_bind]
        exact congrArg (fun k => pure (PushOutcome.emit _ _, UCAdvState.waiting k)) (funext fun _ =>
          congrArg _ (funext fun r => by rcases r with (_ | _ | _) | _ <;> rfl))),
      runOut_pure_node SI .proto (o := .emit .netReply (.inr .ack)) (s' := f₁) rfl rfl rfl
        (sfeProto_backdoor C_circ C κ (.deliver i) .ack rfl),
      runOut_pure_node SI .adv (o := .emit .netQuery (.inl (i, .query))) (s' := .waiting k1)
        rfl rfl rfl rfl,
      runOut_pure_node SI .proto (o := .emit .netReply (.inl yO)) (s' := f₁) rfl rfl rfl (by
        simp only [sI₀, SI, ucTypedPushSystem, execSystem, ucProtoComp, StateT.run, Functor.map,
          StateT.map, corruptRouter_handle_inr_inl_of_mem _ _ hi, IdealFunctionality.toProtocol,
          fsfe, SFEState.input, ProbOracleComp.sample_pure, yO]
        rfl)]
    obtain ⟨sA2, ha3⟩ : ∃ sA2, (SI.comp .adv).handle ⟨.netReply, .inl yO⟩ (.waiting k1) =
        pure (.emit .advReply (.inr (.inl .ack)), sA2) := by
      rcases yO with _ | ⟨_⟩ | _ <;> try exact ⟨_, rfl⟩
      fin_cases i <;> exact ⟨_, rfl⟩
    exact (runOut_pure_node SI .adv rfl rfl rfl ha3).trans (runOut_decide_end rfl rfl rfl hf)
  have hR6 := pmf_eq_pure <| le_antisymm (PMF.coe_le_one _ _) <| ((congrArg (· (some true))
    hR5).trans (PMF.pure_apply_self _)).symm.trans_le
    (TypedPush.eval_runFrom_some_mono SR (by omega : 5 ≤ 6) (.initial z) sR₀ true)
  exact ⟨hnb, rfl, (congrArg (· none) hR4).trans (PMF.pure_apply_self none), hR5,
    (congrArg (· none) (hI 0 (.inl rfl))).trans (PMF.pure_apply_self none), hI 1 (.inr rfl),
    adv_eq_one_of_pure (runOut_map_getD SR hR5)
      (runOut_map_getD SI (runOut_none_of_succ SI (hI 0 (.inl rfl)))),
    adv_eq_one_of_pure (runOut_map_getD SR hR6) (runOut_map_getD SI (hI 0 (.inl rfl)))⟩

end Sharpness

/-! ### 6. Concise closed inline witnesses -/

private example (C : Finset (Fin 2)) (κ : ℕ) :
    let D := dummyAdversary 2 ActiveNetQ ActiveNetR
    let Z := gmwSingleNetEnv 1 1 andCircuit.size .abort
    let draw : Computational.Sampler := fun m => (List.replicate m ·) <$> $ᵗ Bool
    let fI := ucPullBridgeFuel 1 (if C = ∅ then 1 else 2)
    (gmwPassiveProtocol andCircuit κ C).IsBounded 2 ∧
      (TypedPush.run (ucTypedPushSystem andFsfe.toProtocol
        (compSim (gmwPassiveSim andCircuit) D) C Z κ) [] fI).IsQueryBounded
        (ucCompSimBound (if C = ∅ then 1 else 2) 1 +
          fI * max 1 (ucCompSimBound (if C = ∅ then 1 else 2) 1)) ∧
      ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem
        (gmwPassiveProtocol andCircuit) D C Z κ) z (ucPullBridgeFuel 1 1)).eval) =
      ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem andFsfe.toProtocol
        (gmwPassiveSim andCircuit) C Z κ) z fI).eval) :=
  ⟨gmwPassiveProtocol_isBounded andCircuit κ C,
    isQueryBounded_run_ucTypedPushSystem_fsfe_compSim andCircuit _ C _ (Machine.isBounded_id _)
      ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0) _,
    PMF.bind_congr_on_support _ _ _ fun z _ => by
      rw [TypedPush.eval_exec, TypedPush.eval_exec,
        eval_run_ucTypedPushSystem_gmwPassiveProtocol_dummy_eq andCircuit C _ κ z
          (isQueryBounded_gmwSingleNetEnv 1 1 andCircuit.size .abort κ z) le_rfl le_rfl]⟩

private example (κ : ℕ) (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR) (fuel₂ : ℕ → List Bool → ℕ) :
    (gmwFotProtocol andCircuit κ {0}).IsBounded 2 ∧ ¬ Game.IndistinguishableWithin
      (ucTypedPushGame (gmwFotProtocol andCircuit) (dummyAdversary 2 ActiveNetQ ActiveNetR)
        fun _ _ => 53) (ucTypedPushGame andFsfe.toProtocol S fuel₂)
      (fun m (b : ℕ) test => ProbOracleComp.IsQueryBounded (test.env m test.aux) b)
      (fun _ _ => 0) :=
  ⟨gmwFotProtocol_isBounded andCircuit κ {0},
    not_indistinguishableWithin_ucTypedPushGame_gmwFot_andCircuit S
      ⟨κ, 13, List.replicate κ true, isQueryBounded_maliciousAndEnv κ (List.replicate κ true),
        by decide, zero_lt_one⟩⟩

private example (κ : ℕ) (z : List Bool) :
    (TypedPush.run (ucTypedPushSystem (gmwPassiveProtocol andCircuit)
      (dummyAdversary 2 ActiveNetQ ActiveNetR) ∅
      (gmwSingleNetEnv 1 1 andCircuit.size (.readView 0)) κ) z 4).eval none = 1 ∧
      (TypedPush.run (ucTypedPushSystem andFsfe.toProtocol (gmwPassiveSim andCircuit) ∅
        (gmwSingleNetEnv 1 1 andCircuit.size .abort) κ) z 5).eval = PMF.pure (some true) ∧
      ¬ (gmwPassiveSim andCircuit κ {0}).IsExtQueryBounded 1 := by
  obtain ⟨_, _, hrv, _⟩ :=
    ucTypedPushSystem_gmwPassiveProtocol_readView_fuel_sharpness andCircuit ∅ κ z
  obtain ⟨_, _, _, _, _, hab⟩ :=
    ucTypedPushSystem_gmwPassiveProtocol_abort_fuel_sharpness andCircuit ∅ κ z
  exact ⟨hrv, hab, (ucTypedPushSystem_gmwPassiveProtocol_deliver_fuel_sharpness andCircuit
    (Finset.mem_singleton_self (0 : Fin 2)) κ z).1⟩

end Cslib.Crypto.Protocols.UC.GMW2PC

end
