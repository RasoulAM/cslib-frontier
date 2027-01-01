/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TwoParty
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.HonestSimBudgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFETwoParty.Budgets

/-!
# External-Query Budgets and Outer Reductions for Two-Party Randomized SFE Simulators

Proves the exact worst-case per-activation external-query budget of `randSFE2SimOfBitOT`,
`randSFE2SimOfHCom2`, and `randSFE2SimOfHComAnd`, with intermediate `hybridSim` budgets,
subroutine-query collapse, and outer-query / `.abort` reductions for
`RandSFE.TypedPushPolyTimeTwoParty`, `.Sharpness`, and `.Thresholds`.

## Model and scope

Original library infrastructure for the fixed-`n` (`n = 2`), single-session, static-corruption,
pull-based simulators of `RandSFE.TwoParty` (no hardness assumptions). `authGMW2SimWord` answers
every `.inr (.inr subQ)` query locally (`0` external queries), preserved across every lower
`hybridSim` layer without unfolding subroutine simulators. `randSFE2SimExtBound Cset` equals `0` at
`Finset.univ`, `2` at `∅`, and `6` at `{0}`/`{1}`, independent of `κ`, widths, and `C` (sharpness:
`.Sharpness`). Total sampling-call `Machine.IsBounded` bounds are omitted
(`eval_exec_ucTypedPushSystem` needs only `Machine.IsExtQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFE2SimExtBound`: per-activation external-query budget.
* `Cslib.Crypto.Protocols.UC.randSFE2OuterQ`: outer `AGMWNetQ` query embedding.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfBitOT_midSim`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHCom2_midSim`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2OfHComAnd_midSim`: intermediate budgets.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfBitOT_sub_zero`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHCom2_sub_zero`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFE2SimOfHComAnd_sub_zero`: zero subroutine cost.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHCom2`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFE2SimOfHComAnd`: full simulator budgets.
* `Cslib.Crypto.Protocols.UC.randSFE2OfBitOT_exists_outer_handle`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2_exists_outer_handle`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAnd_exists_outer_handle`: outer-query reductions.
* `Cslib.Crypto.Protocols.UC.randSFE2OfBitOT_honest_handle_abort`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHCom2_honest_handle_abort`,
  `Cslib.Crypto.Protocols.UC.randSFE2OfHComAnd_honest_handle_abort`: `.abort` reductions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### External-query budget and outer-query embedding -/

/-- Worst-case per-activation external-query budget of `randSFE2SimOfBitOT`, `randSFE2SimOfHCom2`,
and `randSFE2SimOfHComAnd` for static corruption set `Cset : Finset (Fin 2)`: `0` under full
corruption, `2` when both parties are honest, and `6` when one party is corrupted. Independent of
`κ`, widths, and the circuit. -/
@[expose] def randSFE2SimExtBound (Cset : Finset (Fin 2)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 6

/-- Embed an outer `AGMWNetQ` scheduling query into the routed real-network port shared by all
three two-party randomized SFE protocols. -/
@[expose] def randSFE2OuterQ {NQ : Type} (nq : AGMWNetQ) :
    RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ NQ))) :=
  .inr (.inr (.inr (.inr (.inr (.inl nq)))))

/-! ### Shared cost models and parametric `hybridSim` combinators -/

private abbrev LiftAGMW {SubIn SubOut SubQ SubR α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 SubIn SubQ) (RoutedNetR SubOut SubR)) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev AGMW2SimT (SubQ SubR : Type) :=
  Adversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ))
    (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))
    (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

private abbrev OuterProto2 (SubQ SubR : Type) :=
  Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ)))
    (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)))

private abbrev GMW2Sim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) :=
  maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)

private abbrev HonSim2 {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) :=
  compSim (randSFEHonestSim 2 wIn wRand)
    (hybridSim (compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)))

private theorem isCostBounded_runFrom_liftSubNet_zero {n : ℕ}
    {In Out NQ NR SubIn SubOut SubQ SubR Q₂ R₂ α : Type}
    (M : Machine (netSpec Q₂ R₂) (netSpec (RoutedNetQ n In (NQ ⊕ RoutedNetQ n SubIn SubQ))
      (RoutedNetR Out (NR ⊕ RoutedNetR SubOut SubR)))) (c : Q₂ → ℕ)
    (hM : ∀ sq s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      ((M.handle (.inr (.inr sq))).run s) 0)
    (p : ProbOracleComp (netSpec (RoutedNetQ n SubIn SubQ) (RoutedNetR SubOut SubR)) α)
    (s : M.State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      (M.runFrom (liftSubNet (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) p) s) 0 := by
  induction p using OracleComp.induction generalizing s with
  | pure a => exact .pure _ 0
  | query_bind u k ih =>
    cases u with
    | inl m => exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun a => ih a s⟩
    | inr q => exact (hM q s).bind fun p => ih (subReply p.1) p.2

private theorem isSubQueryZero_comp_hybridSim {SubQ₁ SubR₁ SubQ₂ SubR₂ : Type}
    {S : AGMW2SimT (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁)}
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    {κ : ℕ} {Cset : Finset (Fin 2)}
    (hS : ∀ sq s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((S κ Cset).handle (.inr (.inr sq))).run s) 0) :
    ∀ sq s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      ((((compSim S (hybridSim M)) κ Cset).handle (.inr (.inr sq))).run s) 0 := fun sq s =>
  (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    isCostBounded_runFrom_liftSubNet_zero (S κ Cset) (authGMWIdealCost Cset) hS
      (((fun r => Sum.inr (Sum.inr r)) <$> (M κ Cset).handle sq).run s.1) s.2

private theorem isExtQueryBounded_midSim_of_gmw {SubQ SubR : Type}
    {S : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ SubQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ SubR))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))}
    {κ : ℕ} {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    (hS : (S κ Cset).IsExtQueryBounded (maliciousGMW2SimExtBound Cset)) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) S κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) := by
  refine (hybridSim_isExtQueryBounded hS).mono ?_
  simp only [maliciousGMW2SimExtBound, randSFE2SimExtBound, hneU, ↓reduceIte]
  split_ifs <;> omega

private theorem isQueryBounded_sub_zero_of_zero {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR)
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : SubQ)
    (hS : ∀ sq s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((S κ Cset).handle (.inr (.inr sq))).run s) 0)
    (s : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · rw [show fullCorruptionSim π _ κ Cset = localSim π κ Cset from ite_eq_left hC]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hC]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have hg : ProbOracleComp.IsQueryBounded
        (((compSim (GMW2Sim wIn wRand wOut C) (hybridSim S) κ Cset).handle
          (.inr (.inr (.inr (.inr sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (isCostBounded_gmwFamilySim _ wOut _ κ Cset)
        (isCostBounded_liftSubNet_of_cost (c₁ := authGMWIdealCost Cset)
          (fun _ => by simp [gmwFamilyRealCost, hC]) ((hS sq sA).bind fun _ => .pure _ 0)) sD
    exact isCostBounded_comp_run (isExtQueryBounded_randSFEHonestSim 2 wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet (hg.bind fun _ => .pure _ 0)) sH

private theorem isExtQueryBounded_sim_of_mid {SubQ SubR : Type} (wIn wRand : ℕ → ℕ)
    (π : OuterProto2 SubQ SubR) (M : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool))
      (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ)))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))) (κ : ℕ) (Cset : Finset (Fin 2))
    (hM : Cset ≠ Finset.univ → (hybridSim (In := SFEInput (List Bool))
      (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit) M κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset)) :
    (fullCorruptionSim π (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim M)) κ
      Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) := by
  dsimp only [fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFE2SimExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((hM hC).comp (isExtQueryBounded_randSFEHonestSim 2 wIn wRand κ Cset)).mono
      (Nat.mul_one _).le

/-! ### Outer-query and `.abort` reductions via `AGMW2OuterForwards` -/

private theorem exists_outer_handle_of_forwards {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR) (κ : ℕ) {Cset : Finset (Fin 2)}
    (hneU : Cset ≠ Finset.univ)
    (hF : AGMW2OuterForwards S κ (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C) κ) Cset)
    (nq : AGMWNetQ) (sAG : AGMWSimWordState) (sD : DenseAuthState 2) :
    ∃ (s : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).State), ∃ f,
      ((fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).handle
        (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
          (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit := by
  rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hneU]
  obtain ⟨s0⟩ := exists_sub_states (S κ Cset)
  obtain ⟨mk, -, -, hmk⟩ := hF s0
  let M := compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)
  let sD₀ : (GMW2Sim wIn wRand wOut C κ Cset).State := sD
  let sM : (M κ Cset).State := (mk sAG, sD₀)
  let wrapR : RoutedNetR (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)) →
      RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))) := fun r => .inr (.inr r)
  refine ⟨(sM, PUnit.unit), fun x => (wrapR (.inr (.inr (.inr (.inl AGMWNetR.ack)))),
      ((mk x.1.1, x.1.2), x.2)), ?_⟩
  have hM : ((wrapR <$> (M κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run sM) =
      (fun y => (wrapR (.inr (.inr (.inr (.inl AGMWNetR.ack)))), (mk y.1, y.2))) <$>
        (GMW2Sim wIn wRand wOut C κ Cset).runFrom
        (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD₀ :=
    (StateT.run_map wrapR _ sM).trans ((congrArg _ (maliciousGMW2FamilySim_outer nq sAG
      (hmk nq sAG) sD₀)).trans (Functor.map_map _ _ _))
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
    (liftSubNet p) PUnit.unit) hM).trans ?_
  exact (congrArg _ (runFrom_liftSubNet_map (randSFEHonestSim 2 wIn wRand κ Cset) _ _ _)).trans
    (Functor.map_map _ _ _)

private theorem randSFE2_handle_abort_of_forwards {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) {κ : ℕ} {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (hF : AGMW2OuterForwards S κ (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C) κ) Cset)
    (s : (HonSim2 wIn wRand wOut C S κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) := by
  rcases s with ⟨sM, ⟨⟩⟩
  obtain ⟨kM, hM⟩ := maliciousGMW2FamilySim_abort _ wOut _ hF hne0.ne_empty hneU sM
  let M := compSim (GMW2Sim wIn wRand wOut C) (hybridSim S)
  let wrapR : RoutedNetR (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR)) →
      RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))) := fun r => .inr (.inr r)
  have hrun : ((wrapR <$> (M κ Cset).handle (.inr (.inr (.inr (.inl .abort))))).run sM) =
      (fun p => (wrapR p.1, p.2)) <$> (queryNet (.inr .query) >>= fun r =>
        queryNet (.inr .abort) >>= fun _ =>
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))), kM r)) :=
    (StateT.run_map wrapR _ sM).trans (congrArg _ hM)
  refine ⟨fun r => (kM (subReply (randSFESimReply (.inr (.inr (.inr .query))) r)), PUnit.unit), ?_⟩
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
    (liftSubNet p) PUnit.unit) hrun).trans ?_
  refine ((congrArg _ (runFrom_liftSubNet_map (randSFEHonestSim 2 wIn wRand κ Cset) _ _ _)).trans
    (Functor.map_map _ _ _)).trans ?_
  rw [runFrom_randSFEHonestSim_query_bind, map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [runFrom_randSFEHonestSim_query_bind, map_bind]
  exact congrArg _ (funext fun _ => rfl)

/-! ### Specialized budgets, outer reductions, and `.abort` reductions -/

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfBitOT`. -/
theorem isExtQueryBounded_randSFE2OfBitOT_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_gmw hneU
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfBitOT _ wOut _ κ Cset)

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfHCom2`. -/
theorem isExtQueryBounded_randSFE2OfHCom2_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_gmw hneU
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHCom2 _ wOut _ κ Cset)

/-- Intermediate `hybridSim` external-query budget for `randSFE2ProtocolOfHComAnd`. -/
theorem isExtQueryBounded_randSFE2OfHComAnd_midSim (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
      (NetR := Unit) (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_midSim_of_gmw hneU
    (isExtQueryBounded_maliciousGMW2CircuitFamilyDummySimOfHComAnd _ wOut _ κ Cset)

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfBitOT`. -/
theorem isQueryBounded_randSFE2SimOfBitOT_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : HComMulOfBitOTRealQ)
    (s : (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfBitOT wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_zero wIn wRand wOut C _ _ κ Cset sq
    (isSubQueryZero_comp_hybridSim _ (fun _ _ => .pure _ 0)) s

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfHCom2`. -/
theorem isQueryBounded_randSFE2SimOfHCom2_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : HComMulOfHCom2RealQ)
    (s : (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_zero wIn wRand wOut C _ _ κ Cset sq
    (isSubQueryZero_comp_hybridSim _ (isSubQueryZero_comp_hybridSim _ (fun _ _ => .pure _ 0))) s

/-- Zero external queries on every nested subroutine activation of `randSFE2SimOfHComAnd`. -/
theorem isQueryBounded_randSFE2SimOfHComAnd_sub_zero (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (s : (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.inr sq))))))).run s) 0 :=
  isQueryBounded_sub_zero_of_zero wIn wRand wOut C _ _ κ Cset sq
    (isSubQueryZero_comp_hybridSim _ (fun _ _ => .pure _ 0)) s

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfBitOT`. -/
theorem isExtQueryBounded_randSFE2SimOfBitOT (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_mid wIn wRand _ _ κ Cset
    (isExtQueryBounded_randSFE2OfBitOT_midSim wIn wRand wOut C κ)

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfHCom2`. -/
theorem isExtQueryBounded_randSFE2SimOfHCom2 (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_mid wIn wRand _ _ κ Cset
    (isExtQueryBounded_randSFE2OfHCom2_midSim wIn wRand wOut C κ)

/-- Per-activation external-query budget `randSFE2SimExtBound Cset` for `randSFE2SimOfHComAnd`. -/
theorem isExtQueryBounded_randSFE2SimOfHComAnd (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).IsExtQueryBounded (randSFE2SimExtBound Cset) :=
  isExtQueryBounded_sim_of_mid wIn wRand _ _ κ Cset
    (isExtQueryBounded_randSFE2OfHComAnd_midSim wIn wRand wOut C κ)

/-- Outer-query reduction for `randSFE2SimOfBitOT` on `randSFE2OuterQ nq` when `Cset ≠ Finset.univ`,
realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfBitOT_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) :
    ∃ (s : (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).State), ∃ f,
      ((randSFE2SimOfBitOT wIn wRand wOut C κ Cset).handle (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom (liftSubNet (In := SFEInput (List Bool))
        (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit)
        ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom (liftSubNet
            (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
            (NetR := Unit) (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  exists_outer_handle_of_forwards wIn wRand wOut C _ _ κ hneU
    ((agmw2OuterForwards_simWord _ κ Cset).comp _) nq sAG sD

/-- Outer-query reduction for `randSFE2SimOfHCom2` on `randSFE2OuterQ nq` when `Cset ≠ Finset.univ`,
realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfHCom2_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) :
    ∃ (s : (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).State), ∃ f,
      ((randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).handle (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom (liftSubNet (In := SFEInput (List Bool))
        (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit)
        ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom (liftSubNet
            (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
            (NetR := Unit) (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  exists_outer_handle_of_forwards wIn wRand wOut C _ _ κ hneU
    (((agmw2OuterForwards_simWord _ κ Cset).comp _).comp _) nq sAG sD

/-- Outer-query reduction for `randSFE2SimOfHComAnd` on `randSFE2OuterQ nq` when
`Cset ≠ Finset.univ`, realizing any chosen `(sAG, sD)` shadow state pair. -/
theorem randSFE2OfHComAnd_exists_outer_handle (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) :
    ∃ (s : (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).State), ∃ f,
      ((randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).handle (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom (liftSubNet (In := SFEInput (List Bool))
        (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit)
        ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom (liftSubNet
            (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
            (NetR := Unit) (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit :=
  exists_outer_handle_of_forwards wIn wRand wOut C _ _ κ hneU
    ((agmw2OuterForwards_simWord _ κ Cset).comp _) nq sAG sD

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfBitOT` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfBitOT_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim
      (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand) (hybridSim (maliciousGMW2CircuitFamilyDummySimOfBitOT
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
        (randSFE2OuterQ .abort)).run s = queryNet (.inr .query) >>= fun r => queryNet (.inr .abort)
        >>= fun _ => pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) :=
  randSFE2_handle_abort_of_forwards wIn wRand wOut C _ hne0 hneU
    ((agmw2OuterForwards_simWord _ κ Cset).comp _) s

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfHCom2` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfHCom2_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim
      (maliciousGMW2CircuitFamilyDummySimOfHCom2 (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand) (hybridSim (maliciousGMW2CircuitFamilyDummySimOfHCom2
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle
        (randSFE2OuterQ .abort)).run s = queryNet (.inr .query) >>= fun r => queryNet (.inr .abort)
        >>= fun _ =>
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) :=
  randSFE2_handle_abort_of_forwards wIn wRand wOut C _ hne0 hneU
    (((agmw2OuterForwards_simWord _ κ Cset).comp _).comp _) s

/-- Two-query (`.query` then `.abort`) reduction of the honest-branch simulator of
`randSFE2SimOfHComAnd` on `randSFE2OuterQ .abort` under partial corruption. -/
theorem randSFE2OfHComAnd_honest_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim 2 wIn wRand) (hybridSim
      (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((compSim (randSFEHonestSim 2 wIn wRand) (hybridSim
        (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C))) κ Cset).handle (randSFE2OuterQ .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) :=
  randSFE2_handle_abort_of_forwards wIn wRand wOut C _ hne0 hneU
    ((agmw2OuterForwards_simWord _ κ Cset).comp _) s

end Cslib.Crypto.Protocols.UC
