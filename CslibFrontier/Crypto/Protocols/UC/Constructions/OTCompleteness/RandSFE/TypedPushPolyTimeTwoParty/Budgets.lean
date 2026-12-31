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

private abbrev OuterAck (SubR : Type) : RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR) :=
  .inr (.inl .ack)

private theorem isQueryBounded_runFrom_zero {Q₁ R₁ Q₂ R₂ α : Type}
    (M : Machine (netSpec Q₂ R₂) (netSpec Q₁ R₁))
    {p : ProbOracleComp (netSpec Q₁ R₁) α} (hp : ProbOracleComp.IsQueryBounded p 0) (s : M.State) :
    ProbOracleComp.IsQueryBounded (M.runFrom p s) 0 := by
  induction p using OracleComp.induction generalizing s with
  | pure a => exact .pure _ 0
  | query_bind u k ih =>
    cases u with
    | inl m =>
      exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨le_rfl, fun a =>
        ih a ((OracleComp.IsCostBounded.liftBind_iff.mp hp).2 a) s⟩
    | inr q => exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp hp).1 (by simp)

private theorem isQueryBounded_runFrom_liftSubNet_zero {n : ℕ}
    {In Out NQ NR SubIn SubOut SubQ SubR Q₂ R₂ α : Type}
    (M : Machine (netSpec Q₂ R₂) (netSpec (RoutedNetQ n In (NQ ⊕ RoutedNetQ n SubIn SubQ))
      (RoutedNetR Out (NR ⊕ RoutedNetR SubOut SubR))))
    (hM : ∀ sq s, ProbOracleComp.IsQueryBounded ((M.handle (.inr (.inr sq))).run s) 0)
    (p : ProbOracleComp (netSpec (RoutedNetQ n SubIn SubQ) (RoutedNetR SubOut SubR)) α)
    (s : M.State) :
    ProbOracleComp.IsQueryBounded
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
    (hS : ∀ sq s, ProbOracleComp.IsQueryBounded (((S κ Cset).handle (.inr (.inr sq))).run s) 0) :
    ∀ sq s, ProbOracleComp.IsQueryBounded
      ((((compSim S (hybridSim M)) κ Cset).handle (.inr (.inr sq))).run s) 0 := fun sq s =>
  (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    isQueryBounded_runFrom_liftSubNet_zero (S κ Cset) hS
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
    (hS : ∀ sq s, ProbOracleComp.IsQueryBounded (((S κ Cset).handle (.inr (.inr sq))).run s) 0)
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
      (OracleComp.isCostBounded_map_iff _ _ _).mpr <| isQueryBounded_runFrom_zero _
        (isExtQueryBounded_liftSubNet ((hS sq sA).bind fun _ => .pure _ 0)) sD
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <| isQueryBounded_runFrom_zero _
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

/-! ### Outer-query reductions -/

private theorem agmw2_outer_comp_hybridSim {SubQ₁ SubR₁ SubQ₂ SubR₂ : Type}
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2))
    (S : AGMW2SimT (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput SubQ₁) (RoutedNetR HComMulOutput SubR₁))
    (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ nq sS, ((S κ Cset).handle (.inr (.inl nq))).run sS =
      (fun sAG' => (Sum.inr (Sum.inl .ack), put sS sAG')) <$>
        agmwSimNetWord (cap κ) Cset nq (proj sS))
    (nq : AGMWNetQ) (s : (hybridSim M κ Cset).State × (S κ Cset).State) :
    (((compSim S (hybridSim M)) κ Cset).handle (.inr (.inl nq))).run s =
      (fun sAG' => (OuterAck (RoutedNetR HComMulOutput SubR₂), (s.1, put s.2 sAG'))) <$>
        agmwSimNetWord (cap κ) Cset nq (proj s.2) := by
  change Equiv.prodAssoc _ _ _ <$> (S κ Cset).runFrom
    ((fun r => (outerReply r, s.1)) <$> ProbOracleComp.query (.inr (.inl nq))) s.2 = _
  simp only [Machine.runFrom_map, Machine.runFrom_query, hS, Functor.map_map]
  rfl

private theorem randSFE2_honest_handle_outer_gen {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ)
    (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$>
        agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (sS : (S κ Cset).State) (sD : DenseAuthState 2) :
    ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ nq)).run ((sS, sD), PUnit.unit) =
      (fun ⟨⟨sAG', sD'⟩, sH'⟩ =>
        (.inr (.inr (.inr (.inr (.inr (.inl .ack))))), ((put sS sAG', sD'), sH'))) <$>
        (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
          (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
            (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq (proj sS))) sD)) PUnit.unit := by
  let GA := GMW2Sim wIn wRand wOut C
  let SH := hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) S
  have hM : ((compSim GA SH κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run (sS, sD) =
      (fun ⟨sAG', sD'⟩ => (.inr (.inr (.inr (.inl AGMWNetR.ack))), (put sS sAG', sD'))) <$>
        (GA κ Cset).runFrom (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2
          (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C) κ)
          Cset nq (proj sS))) sD := by
    change Equiv.prodAssoc _ _ _ <$> (GA κ Cset).runFrom (LiftAGMW
      (((fun r => Sum.inr (Sum.inr r)) <$> (S κ Cset).handle (.inr (.inl nq))).run sS)) sD = _
    rw [StateT.run_map, hS]
    simp only [LiftAGMW, liftSubNet, Functor.map_map, OracleComp.interpret_map]
    exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (Machine.runFrom_map (GA κ Cset) _ _ sD)).trans (Functor.map_map _ _ _)
  let sSD : (compSim GA SH κ Cset).State := (sS, sD)
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (compSim GA SH κ Cset).handle (.inr (.inr (.inr (.inl nq))))).run sSD)) PUnit.unit = _
  rw [StateT.run_map, show ((compSim GA SH κ Cset).handle
      (.inr (.inr (.inr (.inl nq))))).run sSD = _ from hM]
  simp only [LiftAGMW, liftSubNet, Functor.map_map, OracleComp.interpret_map]
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (Machine.runFrom_map _ _ _ _)).trans
    (Functor.map_map _ _ _)

private theorem gmw2FamilySim_handle_abort (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) {κ : ℕ}
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (sD : DenseAuthState 2) :
    ∃ stOf : GMWCircuitFamilyIdealR 2 → DenseAuthState 2,
      (GMW2Sim wIn wRand wOut C κ Cset).runFrom (LiftAGMW (queryNet (.inr .abort))) sD =
        queryNet (Sum.inr SFEBackdoor.query) >>= fun r =>
          queryNet (Sum.inr SFEBackdoor.abort) >>= fun _ =>
            pure ((.inr AuthGMWBackR.ack : RoutedNetR AuthGMWOutput (AuthGMWBackR 2)), stOf r) := by
  let subOf : GMWCircuitFamilyIdealR 2 → Fin 2 → Bool := fun
    | .inr (.status st) => st.submitted
    | _ => fun _ => false
  let M := gmwCodeCap 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code
  refine ⟨fun r => { (sD.normalizeCap M).syncHonest M (wIn κ + wRand κ)
      (gmwCodeWireSpec 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code)
      (gmwCodePartyOpenWires 2 (wIn κ + wRand κ) (xorRandCircuit 2 wIn wRand wOut C κ).code)
      Cset (subOf r) with aborted := true }, ?_⟩
  simp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_query,
    OracleComp.sumHandler]
  refine ((Machine.runFrom_map (GMW2Sim wIn wRand wOut C κ Cset) subReply
      (ProbOracleComp.query (.inr (.inr (.inr AuthGMWBackQ.abort)))) sD).trans
    (congrArg (Prod.map subReply id <$> ·) (Machine.runFrom_query (GMW2Sim wIn wRand wOut C κ Cset)
        (.inr (.inr (.inr AuthGMWBackQ.abort))) sD))).trans ?_
  change Prod.map subReply id <$> (maliciousGMWCircuitFamilySimHandle 2 (fun κ => wIn κ + wRand κ)
    wOut (xorRandCircuit 2 wIn wRand wOut C) κ Cset (.inr (.inr (.inr .abort)))).run sD = _
  dsimp only [maliciousGMWCircuitFamilySimHandle, StateT.run, gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU]
  simp only [hne0, ↓reduceIte, map_bind, map_pure, bind_assoc]
  exact congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.query)) >>= ·) (funext fun r => by
    rcases r with _ | (_ | _) <;> exact congrArg
      (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.abort)) >>= ·) (funext fun _ => rfl))

private theorem randSFE2_honest_handle_back_abort {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : AGMW2SimT SubQ SubR) {κ : ℕ} {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$> agmwSimNetWord
        (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (sS : (S κ Cset).State) (sD : DenseAuthState 2) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((HonSim2 wIn wRand wOut C S κ Cset).handle (randSFE2OuterQ .abort)).run
        ((sS, sD), PUnit.unit) =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (.inr (.inr (.inr (.inr (.inr (.inl .ack))))), k r) := by
  have hab : ((0 : Fin 2) ∈ Cset ∨ (1 : Fin 2) ∈ Cset) ∧
      ¬ ((0 : Fin 2) ∈ Cset ∧ (1 : Fin 2) ∈ Cset) :=
    (by decide : ∀ T : Finset (Fin 2), T.Nonempty → T ≠ Finset.univ →
      ((0 : Fin 2) ∈ T ∨ (1 : Fin 2) ∈ T) ∧ ¬ ((0 : Fin 2) ∈ T ∧ (1 : Fin 2) ∈ T)) Cset hne0 hneU
  have hnet : agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C) κ) Cset .abort (proj sS) =
      queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ =>
        pure (AGMWSimWordState.mk (agmwSetAbortWord Cset (proj sS).parties) (proj sS).hm) := by
    dsimp only [agmwSimNetWord, agmwSimAbortWord, qAGMWIdealBack]
    rw [ite_eq_left hab.1, ite_eq_right hab.2, bind_assoc]
    exact congrArg (queryNet (Sum.inr AuthGMWBackQ.abort) >>= ·) (funext fun r => by
      cases r <;> rfl)
  rw [randSFE2_honest_handle_outer_gen wIn wRand wOut C S κ Cset .abort proj put hS sS sD, hnet]
  let GA := GMW2Sim wIn wRand wOut C
  let outS : AGMWSimWordState :=
    AGMWSimWordState.mk (agmwSetAbortWord Cset (proj sS).parties) (proj sS).hm
  obtain ⟨stOf, hG⟩ := gmw2FamilySim_handle_abort wIn wRand wOut C (κ := κ) hne0 hneU sD
  have hinner : (GA κ Cset).runFrom (LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ =>
      pure outS)) sD = queryNet (Sum.inr SFEBackdoor.query) >>= fun r =>
      queryNet (Sum.inr SFEBackdoor.abort) >>= fun _ => pure (outS, stOf r) := by
    rw [show LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ => pure outS) =
      LiftAGMW (queryNet (Sum.inr AuthGMWBackQ.abort)) >>= fun _ => pure outS from
      OracleComp.interpret_bind _ _ _]
    refine (Machine.runFrom_bind (GA κ Cset) _ _ sD).trans ?_
    rw [hG]
    simp only [Machine.runFrom_pure]
    exact (bind_assoc _ _ _).trans <| congrArg _ <| funext fun _ =>
      (bind_assoc _ _ _).trans <| congrArg _ <| funext fun _ => pure_bind _ _
  rw [hinner]
  simp only [LiftAGMW, liftSubNet, queryNet, ProbOracleComp.query, randSFEHonestSim,
    randSFESimQuery]
  exact ⟨fun r => ((put sS outS, stOf (subReply (randSFESimReply (.inr (.inr (.inr .query)))
    r))), PUnit.unit), congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.query)) >>= ·)
      (funext fun _ => congrArg (OracleComp.query (Sum.inr (Sum.inr SFEBackdoor.abort)) >>= ·)
        (funext fun _ => rfl))⟩

/-! ### Specialized budgets, outer reductions, and `.abort` reductions -/

private theorem agmw2SimWord_handle_outer (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 2))
    (nq : AGMWNetQ) (sS : AGMWSimWordState) :
    ((authGMW2SimWord cap κ Cset).handle (.inr (.inl nq))).run sS =
      (fun sAG' => (Sum.inr (Sum.inl .ack), sAG')) <$>
        agmwSimNetWord (cap κ) Cset nq sS := rfl

private theorem ex_proj_comp {α β γ : Type} {μ : PMF α} (p : β → γ)
    (hp : ∀ c, ∃ b, p b = c) (c : γ) : ∃ x : α × β, p x.2 = c := by
  obtain ⟨a, _⟩ := μ.support_nonempty
  obtain ⟨b, hb⟩ := hp c
  exact ⟨(a, b), hb⟩

private theorem exists_outer_handle_of_agmw {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 SubQ SubR) (S : AGMW2SimT SubQ SubR) (κ : ℕ) {Cset : Finset (Fin 2)}
    (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ) (sAG : AGMWSimWordState) (sD : DenseAuthState 2)
    (proj : (S κ Cset).State → AGMWSimWordState)
    (put : (S κ Cset).State → AGMWSimWordState → (S κ Cset).State)
    (hS : ∀ q sS, ((S κ Cset).handle (.inr (.inl q))).run sS =
      (fun sAG' => (OuterAck SubR, put sS sAG')) <$>
        agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ) Cset q (proj sS))
    (hex : ∃ sS, proj sS = sAG) :
    ∃ (s : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).State), ∃ f,
      ((fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).handle
        (randSFE2OuterQ nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
        (LiftAGMW ((GMW2Sim wIn wRand wOut C κ Cset).runFrom
          (LiftAGMW (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit := by
  rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hneU]
  obtain ⟨sS, hproj⟩ := hex
  subst sAG
  exact ⟨((sS, sD), PUnit.unit), _,
    randSFE2_honest_handle_outer_gen wIn wRand wOut C S κ Cset nq proj put hS sS sD⟩

/-- Two-query reduction helper for `.abort` on a single-layer `hybridSim` wrapper. -/
private theorem randSFE2_single_handle_abort {SubQ₂ SubR₂ : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR))
    {κ : ℕ} {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (HonSim2 wIn wRand wOut C (compSim (authGMW2SimWord (gmwCircuitFamilyCap 2
      (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C)))
      (hybridSim M)) κ Cset).State) :
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2) → _,
      ((HonSim2 wIn wRand wOut C (compSim (authGMW2SimWord (gmwCircuitFamilyCap 2
        (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit 2 wIn wRand wOut C)))
        (hybridSim M)) κ Cset).handle
        (randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput SubQ₂) .abort)).run s =
      queryNet (.inr .query) >>= fun r => queryNet (.inr .abort) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) := by
  rcases s with ⟨⟨sS, sD⟩, ⟨⟩⟩
  exact randSFE2_honest_handle_back_abort wIn wRand wOut C
    (compSim (authGMW2SimWord _) (hybridSim M)) hne0 hneU Prod.snd (fun x a => (x.1, a))
    (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2SimWord _) M id (fun _ a => a)
      (agmw2SimWord_handle_outer _ κ Cset)) sS sD

private theorem randSFE2_single_outer_handle {SubQ₂ SubR₂ : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (π : OuterProto2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂))
    (M : Adversary 2 (RoutedNetQ 2 HComMulInput SubQ₂) (RoutedNetR HComMulOutput SubR₂)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR))
    (κ : ℕ) {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) (nq : AGMWNetQ)
    (sAG : AGMWSimWordState) (sD : DenseAuthState 2) :
    let gcap := gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit 2 wIn wRand wOut C)
    let S := compSim (authGMW2SimWord gcap) (hybridSim M)
    ∃ (s : (fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).State), ∃ f,
      ((fullCorruptionSim π (HonSim2 wIn wRand wOut C S) κ Cset).handle
        (randSFE2OuterQ (NQ := RoutedNetQ 2 HComMulInput SubQ₂) nq)).run s =
      f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom (LiftAGMW ((GMW2Sim wIn wRand wOut C κ
        Cset).runFrom (LiftAGMW (agmwSimNetWord (gcap κ) Cset nq sAG)) sD)) PUnit.unit :=
  exists_outer_handle_of_agmw (SubQ := RoutedNetQ 2 HComMulInput SubQ₂)
    (SubR := RoutedNetR HComMulOutput SubR₂) wIn wRand wOut C π _ κ hneU nq sAG sD Prod.snd
    (fun x a => (x.1, a)) (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2SimWord _) M id
      (fun _ a => a) (agmw2SimWord_handle_outer _ κ Cset))
    (ex_proj_comp (μ := (M κ Cset).init.eval) id (fun c => ⟨c, rfl⟩) sAG)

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
  randSFE2_single_outer_handle wIn wRand wOut C _ _ κ hneU nq sAG sD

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
  let cap := authGMW2MulCap (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C))
  exists_outer_handle_of_agmw wIn wRand wOut C _ _ κ hneU nq sAG sD (fun ⟨_, _, a⟩ => a)
    (fun ⟨x, y, _⟩ a => (x, (y, a))) (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2WordSimOfHComAnd
      _) (hComMulWordSlotSimOfHCom2 cap) Prod.snd (fun x a => (x.1, a))
      (agmw2_outer_comp_hybridSim _ κ Cset (authGMW2SimWord _) (hComMulSimWord cap) id
        (fun _ a => a) (agmw2SimWord_handle_outer _ κ Cset)))
    (ex_proj_comp (μ := (hComMulWordSlotSimOfHCom2 cap κ Cset).init.eval) Prod.snd
      (ex_proj_comp (μ := (hComMulSimWord cap κ Cset).init.eval) id fun c => ⟨c, rfl⟩) sAG)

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
  randSFE2_single_outer_handle wIn wRand wOut C _ _ κ hneU nq sAG sD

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
  randSFE2_single_handle_abort wIn wRand wOut C _ hne0 hneU s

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
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r) := by
  rcases s with ⟨⟨sS, sD⟩, ⟨⟩⟩
  let gcap := gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit 2 wIn wRand wOut C)
  exact randSFE2_honest_handle_back_abort wIn wRand wOut C (authGMW2WordSimOfHCom2 gcap)
    (κ := κ) hne0 hneU (fun ⟨_, _, a⟩ => a) (fun ⟨x, y, _⟩ a => (x, (y, a)))
    (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2WordSimOfHComAnd gcap)
      (hComMulWordSlotSimOfHCom2 (authGMW2MulCap gcap)) Prod.snd (fun x a => (x.1, a))
      (agmw2_outer_comp_hybridSim gcap κ Cset (authGMW2SimWord gcap)
        (hComMulSimWord (authGMW2MulCap gcap)) id (fun _ a => a)
        (agmw2SimWord_handle_outer gcap κ Cset))) sS sD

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
  randSFE2_single_handle_abort wIn wRand wOut C _ hne0 hneU s

end Cslib.Crypto.Protocols.UC
