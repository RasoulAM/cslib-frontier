/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeTwoParty.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.HonestSimBudgets

/-!
# Pre-State Sharpness of `randSFE2SimExtBound`

Proves that the per-activation external-query budget `randSFE2SimExtBound Cset` established in
`RandSFE.TypedPushPolyTimeTwoParty.Budgets` cannot be lowered over arbitrary simulator pre-states
(as quantified by `Machine.IsExtQueryBounded`) for any of the three two-party randomized SFE
simulators (`randSFE2SimOfBitOT`, `randSFE2SimOfHCom2`, and `randSFE2SimOfHComAnd`):

* At `Cset = ∅`, `randSFE2SimExtBound ∅ = 2` cannot be lowered to `1` (witnessed by
  `AGMWNetQ.finalizeOpen` on `gmwZeroBarrier 2`).
* At `Cset = {0}` or `Cset = {1}`, whenever `0 < wOut κ`, `randSFE2SimExtBound Cset = 6` cannot be
  lowered to `5` (witnessed by `AGMWNetQ.sendOpen` on the first masked output wire
  `gmwCodeOutBase 2`; when `wOut κ = 0`, no masked output wire exists, so the final `queryOpen`
  poll is absent).

These refutations construct explicit simulator pre-states and do not claim reachability from `init`.
All results are original library infrastructure with no computational hardness assumptions.

## Main results

* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_empty_one`: sharpness of
  `randSFE2SimExtBound ∅ = 2`.
* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfBitOT_five`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHCom2_five`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFE2SimOfHComAnd_five`: sharpness of
  `randSFE2SimExtBound Cset = 6` for partial corruption when `0 < wOut κ`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### Shared pre-state witnesses -/

private def witnessAGMWState (Cset : Finset (Fin 2)) (w : ℕ) (r : Fin 2) : AGMWSimWordState :=
  let mId := agmwMulPad w r
  let bk : HComWordState :=
    { cap := 6 * w + 7, openDelivered := [agmwLinOpen w r], opened := [(agmwLinOpen w r, false)] }
  let emptyBk : HComWordState := { cap := 6 * w + 7 }
  let hm0 : HComMulWordState :=
    { HComMulWordState.init (6 * w + 7) Cset with
      flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] }
      hcomAnd := { hcom := { bank0 := if r = 0 then emptyBk else bk
                             bank1 := if r = 0 then bk else emptyBk } } }
  let p : AGMWPartyWordState := { openStarted := [(w, r)] }
  { parties := { party0 := p, party1 := p }, hm := hm0 }

private theorem witnessAGMWState_mul_some (Cset : Finset (Fin 2)) (w : ℕ) (r i : Fin 2) :
    (agmwExtractMulShare ((witnessAGMWState Cset w r).hm.stepInput i
      (.queryMul (agmwMulPad w r))).1).isSome = true := by
  have h1 := congrArg Prod.fst
    (HComMulWordState.stepInput_toHComMulState i (.queryMul (agmwMulPad w r))
      (witnessAGMWState Cset w r).hm)
  have hm : agmwMulPad w r < 6 * w + 7 := by
    simp only [agmwMulPad]
    omega
  have hcase : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [h1]
  rcases hcase i with rfl | rfl <;> rcases hcase r with rfl | rfl <;>
    (simp only [HComMulState.stepInput, HComMulWordState.toHComMulState, HComMulWordState.mulSlot,
      HComMulState.cap, HComMulWordState.init, witnessAGMWState,
      HComAndWordState.toHComAndState_hcom, HCom2WordState.toHCom2State, HCom2WordState.bank,
      HComWordState.toHComState, mkBool2, agmwExtractMulShare, Fin.isValue, h10, ↓reduceIte]
     rw [ite_eq_left hm]
     simp only [List.contains_cons, List.lookup, beq_self_eq_true, Bool.true_or, ↓reduceIte]
     rfl)

private theorem witnessAGMWState_open_some (Cset : Finset (Fin 2)) (w : ℕ) (r : Fin 2) :
    (agmwExtractOpened ((witnessAGMWState Cset w r).hm.stepInput r
      (.queryOpen (agmwLinOpen w r))).1).isSome = true := by
  have h1 := congrArg Prod.fst
    (HComMulWordState.stepInput_toHComMulState r (.queryOpen (agmwLinOpen w r))
      (witnessAGMWState Cset w r).hm)
  have hm : ((agmwLinOpen w r).all fun x => decide (x < 6 * w + 7)) = true := by
    simp only [agmwLinOpen, agmwSlotShare, agmwSlotPad, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hcase : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have hsub0 : (1 - 0 : Fin 2) ≠ 0 := by decide
  have hsub1 : (1 - 1 : Fin 2) = 0 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [h1]
  rcases hcase r with rfl | rfl <;>
    (simp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepReceiver, HComMulWordState.toHComMulState,
      HComMulState.cap, HComAndWordState.toHComAndState_hcom,
      HCom2WordState.toHCom2State, HCom2WordState.bank, HComWordState.toHComState,
      witnessAGMWState, agmwExtractOpened, Fin.isValue,
      h10, hsub0, hsub1, ↓reduceIte]
     rw [ite_eq_left hm]
     simp only [List.contains_cons, List.lookup, beq_self_eq_true, Bool.true_or, ↓reduceIte,
       Option.map_some]
     rfl)

private abbrev OuterSim2 (SubQ SubR : Type) :=
  Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ 2 (SFEInput (List Bool))
    (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AGMWNetQ ⊕ SubQ))))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AGMWNetR ⊕ SubR))))
    (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
    (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))

private def OuterHandle {SubQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : OuterSim2 SubQ SubR) (κ : ℕ) (Cset : Finset (Fin 2)) : Prop :=
  ∀ nq sAG sD, ∃ (s : (S κ Cset).State), ∃ f, ((S κ Cset).handle (randSFE2OuterQ nq)).run s =
    f <$> (randSFEHonestSim 2 wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) ((maliciousGMWCircuitFamilySim 2 (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit 2 wIn wRand wOut C) κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
            (NetR := Unit) (agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit 2 wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit

private theorem not_isExtQueryBounded_empty_one_of_outer {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : OuterSim2 SubQ SubR) (κ : ℕ) (houter : OuterHandle wIn wRand wOut C S κ ∅) :
    ¬ (S κ ∅).IsExtQueryBounded 1 := by
  intro h
  let D := xorRandCircuit 2 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 2 wI (D κ).code
  let w := gmwZeroBarrier 2 wI
  have hw : w < M := by
    simp only [w, M, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  let sAG := witnessAGMWState ∅ w 0
  let opd : List (Fin 2 → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  obtain ⟨s, f, hs⟩ := houter (.finalizeOpen w 0) sAG (witnessDense M opd false)
  have h1 := (OracleComp.isCostBounded_map_iff _ _ _).mp
    (hs ▸ h (randSFE2OuterQ (.finalizeOpen w 0)) s)
  have hsim : agmwSimNetWord (gmwCircuitFamilyCap 2 (fun κ => wIn κ + wRand κ) wOut D κ) ∅
      (.finalizeOpen w 0) sAG =
      qAGMWIdealBack (.deliverOpen w 0) >>= fun _ =>
        pure ({ sAG with parties :=
          { sAG.parties with party0 := { openStarted := [(w, 0)], opened := [(w, false)] } } } :
          AGMWSimWordState) := by
    rw [gmwCircuitFamilyCap_eq_code]
    have hguard : agmwFinalizeOpenGuardWord M (sAG.parties.partyList 0) w 0 = true := by
      simp [sAG, witnessAGMWState, AGMW2HybridWordState.partyList, agmwFinalizeOpenGuardWord, hw]
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord]
    rw [hguard, witnessAGMWState_mul_some ∅ w 0 0, witnessAGMWState_open_some ∅ w 0]
    simp only [Finset.notMem_empty, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
      pure_bind, sAG, witnessAGMWState, AGMW2HybridWordState.setParty,
      AGMW2HybridWordState.partyList]
  rw [hsim] at h1
  have hdel : (decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) ||
      (gmwCodePartyOpenWires 2 wI (D κ).code 0).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) 0
          true)).toArray.getD u (fun _ => false) 0) = true := by
    simp only [Finset.notMem_empty, decide_false, Bool.false_or, List.all_eq_true]
    intro u hu
    have huM : u < M := by
      simp only [gmwCodePartyOpenWires, gmwOpenWires, List.mem_cons, List.mem_map,
        List.mem_range] at hu
      rcases hu with rfl | ⟨j, hj, rfl⟩
      · exact hw
      · simp only [M, gmwCodeCap] at hj ⊢
        omega
    by_cases huw : u = w
    · subst huw
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      exact DenseAuthState.setRow_update_getD_self (by simp [opd, huM]) 0
    · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]
  simp only [qAGMWIdealBack, bind_assoc] at h1
  have hle := (peel_randSFE_deliverOpen_witness hne (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) hdel _ h1).1
  simp at hle

private theorem not_isExtQueryBounded_five_of_outer {SubQ SubR : Type}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    (S : OuterSim2 SubQ SubR) {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (houter : OuterHandle wIn wRand wOut C S κ Cset) :
    ¬ (S κ Cset).IsExtQueryBounded 5 := by
  intro h
  obtain ⟨r, hr⟩ := hne0
  have hsn : (1 - r) ∉ Cset := fun hsr => hneU (Finset.eq_univ_of_forall fun i => by
    fin_cases r <;> fin_cases i <;> first | exact hr | exact hsr)
  have hc1 : Cset.card = 1 := by
    have : Cset = {r} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hr, fun i hi => by fin_cases r <;> fin_cases i <;> first | rfl | exact absurd hi hsn⟩
    simp [this]
  let D := xorRandCircuit 2 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 2 wI (D κ).code
  let w := gmwCodeOutBase 2 wI (D κ).code
  have hw : w < M := by
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hwz : w ≠ gmwZeroBarrier 2 wI := by
    simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  let sAG := witnessAGMWState Cset w r
  let opd : List (Fin 2 → Bool) := List.replicate M (fun _ => false)
  obtain ⟨s, f, hs⟩ := houter (.sendOpen w r) sAG (witnessDense M opd true)
  have h1 := (OracleComp.isCostBounded_map_iff _ _ _).mp (hs ▸ h (randSFE2OuterQ (.sendOpen w r)) s)
  have hguard : agmwSendOpenGuardWord M (sAG.parties.partyList (1 - r)) w r = true := by
    fin_cases r <;> simp [sAG, witnessAGMWState, AGMW2HybridWordState.partyList,
      agmwSendOpenGuardWord, hw]
  dsimp only [agmwSimNetWord, agmwSimSendOpenWord] at h1
  rw [gmwCircuitFamilyCap_eq_code, show decide ((1 - r) ∈ Cset) = false from decide_eq_false hsn,
    hguard, witnessAGMWState_mul_some Cset w r (1 - r)] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hr, qAGMWIdealParty, bind_assoc] at h1
  have h2 := peel_randSFE_gmw_poll (witnessDense_valid M (opd := opd) (by simp [opd]) true)
    (fun s₁ =>
      let (rep, s₂) := s₁.stepInput M r (.openTo w r)
      pure (.inr (.inr (.inl rep)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h1
  have hsi : (witnessDense M opd true).stepInput M r (.openTo w r) =
      (none, witnessDense M opd true) := by
    simp [DenseAuthState.stepInput, witnessDense, hw, List.getD_eq_getElem?_getD]
  rw [hsi, pure_bind] at h2
  simp only [qAGMWIdealBack, bind_assoc] at h2
  have h3 := (peel_randSFE_deliverOpen_witness hneU (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) (by simp [hr]) _ h2).2
  set opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  simp only [pure_bind] at h3
  have h4 := peel_randSFE_gmw_poll
    (witnessDense_valid M (opd := opd') (by simp [opd', DenseAuthState.setRow, opd]) true)
    (fun s₁ => gmwFamilyCorruptOpenReply wI (D κ).code s₁ r w >>=
      fun rep => pure (.inr (.inr (.inl rep)), s₁))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h3
  dsimp only [gmwFamilyCorruptOpenReply, witnessDense] at h4
  rw [show decide (w < gmwCodeCap 2 wI (D κ).code) = true from decide_eq_true hw,
    DenseAuthState.setRow_update_getD_self (by simp [opd, hw]) r, Bool.and_self, ite_eq_left rfl,
    ite_eq_right hwz, ite_eq_left (le_refl w)] at h4
  simp only [bind_assoc] at h4
  have hle := (peel_randSFEHonest_query h4).1
  omega

/-! ### Specialized sharpness theorems -/

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfBitOT`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfBitOT_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfBitOT wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ κ
    (randSFE2OfBitOT_exists_outer_handle wIn wRand wOut C κ (by decide))

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfHCom2`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHCom2_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfHCom2 wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ κ
    (randSFE2OfHCom2_exists_outer_handle wIn wRand wOut C κ (by decide))

/-- Pre-state sharpness at `Cset = ∅` for `randSFE2SimOfHComAnd`:
`randSFE2SimExtBound ∅ = 2` cannot be lowered to `1`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHComAnd_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ)) (κ : ℕ) :
    ¬ (randSFE2SimOfHComAnd wIn wRand wOut C κ ∅).IsExtQueryBounded 1 :=
  not_isExtQueryBounded_empty_one_of_outer wIn wRand wOut C _ κ
    (randSFE2OfHComAnd_exists_outer_handle wIn wRand wOut C κ (by decide))

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfBitOT` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfBitOT_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfBitOT wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ hwOut hne0 hneU
    (randSFE2OfBitOT_exists_outer_handle wIn wRand wOut C κ hneU)

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfHCom2` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHCom2_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfHCom2 wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ hwOut hne0 hneU
    (randSFE2OfHCom2_exists_outer_handle wIn wRand wOut C κ hneU)

/-- Pre-state sharpness at partial corruption (`{0}` or `{1}`) for `randSFE2SimOfHComAnd` whenever
`0 < wOut κ`: `randSFE2SimExtBound Cset = 6` cannot be lowered to `5`. -/
theorem not_isExtQueryBounded_randSFE2SimOfHComAnd_five (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (2 * wIn κ + wRand κ) (2 * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFE2SimOfHComAnd wIn wRand wOut C κ Cset).IsExtQueryBounded 5 :=
  not_isExtQueryBounded_five_of_outer wIn wRand wOut C _ hwOut hne0 hneU
    (randSFE2OfHComAnd_exists_outer_handle wIn wRand wOut C κ hneU)

end Cslib.Crypto.Protocols.UC
