/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2TypedPushOfBitOT.Budgets

/-!
# Pre-State Sharpness of `maliciousGMW2SimOfBitOTExtBound`

Shows that the per-activation external-query budget
`maliciousGMW2SimOfBitOTExtBound wOut Cset` proved in `MaliciousGMW2TypedPushOfBitOT.Budgets`
cannot be lowered over arbitrary simulator pre-states (as quantified by `Machine.IsExtQueryBounded`)
for any non-full corruption set `Cset ≠ Finset.univ`, yielding the exact characterization
`isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff`.

## Model and scope

Every refutation constructs an explicit simulator pre-state `(sMul, sAG, b)` and chooses oracle
replies realizing the worst-case query trace of `agmwSimNetWord` composed with
`maliciousGMWAuthSim`:

* **`Cset = ∅` (budget `2`, refuting `1`):** `finalizeOpen (gmwZeroBarrier 2 wIn) 0` triggers
  `deliverOpen` (status poll plus `deliver 0`, making `2` ideal queries).
* **Singleton `Cset = {r}`, `wOut = 0` (budget `5`, refuting `4`):**
  `sendOpen (gmwZeroBarrier 2 wIn) r` issues `openTo` (`1` query), `deliverOpen` (`1` poll, `1`
  corrupted-input flush, `1` `deliver`), and `queryOpen` (`1` poll, no output lookup since
  `wOut = 0`).
* **Singleton `Cset = {r}`, `0 < wOut` (budget `6`, refuting `5`):**
  `sendOpen (gmwOutWire 2 wIn wOut C r ⟨0, hwOut⟩) r` adds the ideal output lookup inside
  `gmwSimCorruptOpenReply` (`1 + 3 + 2 = 6` queries).

These proofs quantify over arbitrary simulator pre-states and do **not** claim that the witness
pre-states are reachable from `init`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff`: exact
  per-activation external-query characterization over arbitrary simulator pre-states.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### Shared pre-state and trace-peeling helpers -/

private abbrev IdealRun (wIn wOut : ℕ) {α : Type}
    (p : ProbOracleComp (netSpec (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut)) α) (n : ℕ) :
    Prop :=
  ProbOracleComp.IsQueryBounded p n

private theorem peel_ideal_query {wIn wOut : ℕ} {α : Type} {q : GMWAuthIdealQ 2 wIn}
    {k : GMWAuthIdealR 2 wOut →
      ProbOracleComp (netSpec (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut)) α}
    {n : ℕ} (h : IdealRun wIn wOut (ProbOracleComp.query q >>= k) n) :
    1 ≤ n ∧ ∀ r, IdealRun wIn wOut (k r) (n - 1) := by
  obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  exact ⟨by simpa only [Sum.elim_inr] using h1, fun r => by
    have h2' := h2 r
    simp only [Sum.elim_inr] at h2'
    exact (pure_bind r k) ▸ h2'⟩

private theorem witness_mul_word_state (w : ℕ) (r i : Fin 2) :
    let mId := agmwMulPad w r
    let s : Fin 2 := 1 - r
    let lin := agmwLinOpen w r
    let bk : HComWordState := {
      cap := 6 * w + 7
      opened := [(lin, false)]
      openDelivered := [lin] }
    let hm0 : HComMulWordState := {
      hcomAnd := { hcom := {
        bank0 := if s = 0 then bk else HComWordState.init (6 * w + 7)
        bank1 := if s = 1 then bk else HComWordState.init (6 * w + 7) } }
      flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }
    (agmwExtractMulShare (hm0.stepInput i (.queryMul mId)).1).isSome = true ∧
      (agmwExtractOpened (hm0.stepInput r (.queryOpen lin)).1).isSome = true := by
  intro mId s lin bk hm0
  have hmlt (j : Fin 2) : agmwMulPad w j < 6 * w + 7 := by
    have := j.isLt
    dsimp only [agmwMulPad]
    omega
  have hall (j : Fin 2) : ((agmwLinOpen w j).all fun x => decide (x < 6 * w + 7)) = true :=
    List.all_eq_true.mpr fun x hx => decide_eq_true (by
      have := j.isLt
      simp only [agmwLinOpen, agmwSlotShare, agmwSlotPad, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega)
  have hm := congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState i (.queryMul mId) hm0)
  have ho := congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState r (.queryOpen lin) hm0)
  rw [hm, ho]
  fin_cases r <;> fin_cases i <;>
    · simp only [hm0, bk, mId, s, lin, HComMulWordState.toHComMulState, HComMulWordState.mulSlot,
        HComAndWordState.toHComAndState_hcom, HCom2WordState.toHCom2State,
        HComWordState.toHComState, HCom2WordState.bank, HComMulState.stepInput,
        HComMulState.stepHComAnd, HComMulState.cap, HComAndState.stepInput, HCom2State.stepInput,
        HComState.stepReceiver, HComWordState.init, Fin.zero_eta, Fin.mk_one,
        show (1 - (0 : Fin 2) = 0) = False by decide,
        show (1 - (0 : Fin 2) = 1) = True by decide,
        show (1 - (1 : Fin 2) = 0) = True by decide,
        show (1 - (1 : Fin 2) = 1) = False by decide,
        eq_true (hmlt 0), eq_true (hmlt 1), hall 0, hall 1, mkBool2, agmwExtractMulShare,
        agmwExtractOpened, ↓reduceIte, Bool.true_or, List.lookup_cons, List.contains_cons,
        beq_self_eq_true, Option.map_some]
      exact ⟨rfl, rfl⟩

private theorem runFrom_liftSubNet_query_bind {wIn wOut : ℕ} {α : Type}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ) (Cset : Finset (Fin 2))
    (q : RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 2) → ProbOracleComp AGMWIdealNetSpec α)
    (b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)) :
    (maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) b =
      (((maliciousGMWAuthSim 2 wIn wOut C κ Cset).handle (.inr (.inr q))).run b >>= fun p =>
        (maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
          (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
            (NetQ := Unit) (NetR := Unit) (k (match p.1 with
              | .inr (.inr r) => r
              | _ => .inl none))) p.2) := by
  dsimp only [liftSubNet, queryNet, ProbOracleComp.query]
  rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rw [bind_map_left]
  refine (Machine.runFrom_bind (maliciousGMWAuthSim 2 wIn wOut C κ Cset)
    (ProbOracleComp.query (Sum.inr (Sum.inr q))) _ b).trans ?_
  refine (congrArg (fun t => t >>= fun p =>
      (maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => OracleComp.query (Sum.inl k)) fun q =>
            subReply <$> OracleComp.query (Sum.inr (Sum.inr (Sum.inr q))))
          (k (subReply p.1))) p.2)
    (Machine.runFrom_query (maliciousGMWAuthSim 2 wIn wOut C κ Cset)
      (Sum.inr (Sum.inr q)) b)).trans ?_
  congr 1
  funext p
  cases p.1 with
  | inl _ => simp only [subReply]
  | inr x =>
    cases x with
    | inl _ => simp only [subReply]
    | inr r => simp only [subReply]

private theorem peel_poll_status {wIn wOut : ℕ} {α : Type}
    {k : SFEStatus 2 → ProbOracleComp (netSpec (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut)) α}
    {n : ℕ} (h : IdealRun wIn wOut (gmwPollSFEStatus >>= k) n) :
    1 ≤ n ∧ IdealRun wIn wOut (k ⟨fun _ => true, fun _ => false, false⟩) (n - 1) := by
  dsimp only [gmwPollSFEStatus, queryNet] at h
  rw [bind_assoc] at h
  obtain ⟨hn1, h2⟩ := peel_ideal_query h
  have h3 := h2 (Sum.inr (SFEBackdoorReply.status ⟨fun _ => true, fun _ => false, false⟩))
  rw [pure_bind] at h3
  exact ⟨hn1, h3⟩

private theorem peel_openTo_trace {wIn wOut : ℕ} {α : Type}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ)
    {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    {w : ℕ} {r : Fin 2} (hr : r ∈ Cset)
    {b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)}
    {k : Option AuthGMWOutput → ProbOracleComp AGMWIdealNetSpec α}
    {n : ℕ}
    (h : IdealRun wIn wOut
      ((maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
          (NetQ := Unit) (NetR := Unit) (qAGMWIdealParty r (.openTo w r) >>= k)) b) n) :
    let b' := BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
      ((gmwSimSyncHonest C Cset (fun _ => true) b.toAuthState).onInput r (.openTo w r)).2
    1 ≤ n ∧ IdealRun wIn wOut
      ((maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
          (NetQ := Unit) (NetR := Unit) (k none)) b') (n - 1) := by
  intro b'
  simp only [qAGMWIdealParty, bind_assoc] at h
  rw [runFrom_liftSubNet_query_bind] at h
  dsimp only [maliciousGMWAuthSim, StateT.run] at h
  rw [ite_eq_right hneU, ite_eq_left hr, bind_assoc] at h
  obtain ⟨hn1, h2'⟩ := peel_poll_status h
  have hfst : ((gmwSimSyncHonest C Cset (fun _ => true) b.toAuthState).onInput r (.openTo w r)).1 =
      none := by
    dsimp only [AuthGMWState.onInput]
    split_ifs <;> rfl
  rw [hfst, pure_bind] at h2'
  exact ⟨hn1, h2'⟩

private theorem peel_flush_fin2 {wIn wOut : ℕ} {α : Type}
    (Cset : Finset (Fin 2)) (a₁ : AuthGMWState 2) (m : ℕ)
    {c : Unit → ProbOracleComp (netSpec (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut)) α}
    (hm : IdealRun wIn wOut (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a₁ >>= c) m) :
    Cset.card ≤ m ∧ IdealRun wIn wOut (c ()) (m - Cset.card) := by
  have hstep (x : Fin 2) (L : List (Fin 2)) (k : ℕ)
      (hk : IdealRun wIn wOut
        (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a₁ (x :: L) >>= c) k) :
      (if x ∈ Cset then 1 else 0) ≤ k ∧
        IdealRun wIn wOut (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a₁ L >>= c)
          (k - if x ∈ Cset then 1 else 0) := by
    simp only [gmwSimFlushCorruptAux] at hk ⊢
    by_cases hx : x ∈ Cset
    · simp only [hx, ↓reduceIte, bind_assoc] at hk ⊢
      exact ⟨(peel_ideal_query hk).1, (peel_ideal_query hk).2 (.inl none)⟩
    · simpa only [hx, ↓reduceIte, Nat.sub_zero] using And.intro (Nat.zero_le k) hk
  rw [gmwSimFlushCorrupt, show List.finRange 2 = [0, 1] by decide] at hm
  obtain ⟨h0, hm1⟩ := hstep 0 [1] m hm
  obtain ⟨h1, hm2⟩ := hstep 1 [] _ hm1
  simp only [gmwSimFlushCorruptAux, pure_bind] at hm2
  rw [show Cset.card = (Finset.univ.filter (· ∈ Cset)).card by simp,
    Finset.card_filter, Fin.sum_univ_two]
  exact ⟨by omega, by simpa only [Nat.sub_sub] using hm2⟩

private theorem peel_deliverOpen_trace {wIn wOut : ℕ} {α : Type}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ)
    {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ)
    {w : ℕ} {r : Fin 2} (hw : w < gmwCapVal 2 wIn wOut C)
    (hmem : w ∈ gmwPartyOpenWires 2 wIn wOut C r)
    {b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)}
    (hwires : b.wires ⟨w, hw⟩ = some false)
    (hopenVote : ∀ j : Fin 2, j ∈ Cset → b.openVote ⟨w, hw⟩ r j = true)
    (hopened : ∀ u : Fin (gmwCapVal 2 wIn wOut C), b.opened u r = decide (u.val ≠ w))
    (hab : b.aborted = false)
    {k : AuthGMWBackR 2 → ProbOracleComp AGMWIdealNetSpec α}
    {n : ℕ}
    (h : IdealRun wIn wOut
      ((maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
          (NetQ := Unit) (NetR := Unit) (qAGMWIdealBack (.deliverOpen w r) >>= k)) b) n) :
    let b' := BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
      ((gmwSimSyncHonest C Cset (fun _ => true) b.toAuthState).onBackdoor (.deliverOpen w r)).2
    Cset.card + 2 ≤ n ∧ b'.opened ⟨w, hw⟩ r = true ∧ b'.aborted = false ∧
      IdealRun wIn wOut
        ((maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
          (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
            (NetQ := Unit) (NetR := Unit) (k .ack)) b') (n - (Cset.card + 2)) := by
  intro b'
  simp only [qAGMWIdealBack, bind_assoc] at h
  rw [runFrom_liftSubNet_query_bind] at h
  dsimp only [maliciousGMWAuthSim, StateT.run] at h
  rw [ite_eq_right hneU, bind_assoc] at h
  obtain ⟨hn1, h3'⟩ := peel_poll_status h
  set a₁ := gmwSimSyncHonest C Cset (fun _ => true) b.toAuthState
  have hvote : ∀ i : Fin 2, a₁.openVote w r i = true := fun i => by
    dsimp only [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState]
    by_cases hi : i ∈ Cset
    · simp only [hi, not_true_eq_false, false_and, ↓reduceIte, hw, ↓reduceDIte, hopenVote i hi]
    · simp only [hi, not_false_eq_true, true_and, ↓reduceIte, decide_eq_true_eq, hmem]
  have ha2 : (a₁.onBackdoor (.deliverOpen w r)).2 =
      { a₁ with opened := fun w' r' => if w' = w ∧ r' = r then true else a₁.opened w' r' } := by
    simp only [AuthGMWState.onBackdoor, show w < a₁.cap from hw, show a₁.aborted = false from hab,
      Bool.not_false, show a₁.wires w = some false by
        simp [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState, hw, hwires],
      Option.isSome_some, hvote, implies_true, and_self, ↓reduceIte]
  rw [ha2] at h3'
  simp only [show a₁.opened w r = false by
    simp [a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState, hw, hopened ⟨w, hw⟩],
    Bool.not_false, and_self, Bool.and_self, ↓reduceIte, bind_assoc, pure_bind] at h3'
  obtain ⟨hfl_le, h4⟩ := peel_flush_fin2 Cset a₁ (n - 1) h3'
  have hor : r ∈ Cset ∨ (gmwPartyOpenWires 2 wIn wOut C r).all
      (fun u => if u = w ∧ True then true else a₁.opened u r) = true :=
    .inr (List.all_eq_true.mpr fun u hu => by
      by_cases huw : u = w
      · simp only [huw, and_self, ↓reduceIte]
      · simp [huw, a₁, gmwSimSyncHonest, BoundedAuthState.toAuthState, gmwPartyOpenWires_lt_cap hu,
          hopened ⟨u, gmwPartyOpenWires_lt_cap hu⟩])
  rw [ite_eq_left hor] at h4
  simp only [queryNet, bind_assoc, pure_bind] at h4
  obtain ⟨hn2, h5⟩ := peel_ideal_query h4
  have h5' := h5 (.inr .ack)
  rw [show n - 1 - Cset.card - 1 = n - (Cset.card + 2) by omega] at h5'
  have hb' : b' = BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
      { a₁ with opened := fun w' r' => if w' = w ∧ r' = r then true else a₁.opened w' r' } :=
    congrArg (BoundedAuthState.ofAuthState _) ha2
  exact ⟨by omega, hb' ▸ by simp [BoundedAuthState.ofAuthState], hb' ▸ hab,
    hb' ▸ by simpa only [maliciousGMWAuthSim, queryNet] using h5'⟩

private theorem run_outer_of_bound {wIn wOut : ℕ}
    {C : Circuit Boolean.signature (2 * wIn) (2 * wOut)} {κ k : ℕ}
    {Cset : Finset (Fin 2)}
    (h : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded k)
    (nq : AGMWNetQ) (sAG : AGMWSimWordState)
    (b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)) :
    IdealRun wIn wOut
      ((maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
          (NetQ := Unit) (NetR := Unit)
          ((fun sAG' =>
            ((Sum.inr (Sum.inl AGMWNetR.ack) :
              RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR)),
              sAG')) <$>
            agmwSimNetWord (gmwCapVal 2 wIn wOut C) Cset nq sAG)) b) k := by
  obtain ⟨sMul, _⟩ := (hComMulWordSimOfBitOT (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ
    Cset).init.eval.support_nonempty
  have h0 := h (maliciousGMW2OfBitOTOuterQ nq) ((sMul, sAG), b)
  rw [maliciousGMW2OfBitOT_handle_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

private def witnessSendOpenState (w : ℕ) (r : Fin 2) : AGMWSimWordState :=
  let mId := agmwMulPad w r
  let s : Fin 2 := 1 - r
  let lin := agmwLinOpen w r
  let bk : HComWordState := { cap := 6 * w + 7, opened := [(lin, false)], openDelivered := [lin] }
  let pS : AGMWPartyWordState := { openStarted := [(w, r)] }
  { parties := { party0 := if s = 0 then pS else {}, party1 := if s = 1 then pS else {} }
    hm := {
      hcomAnd := { hcom := {
        bank0 := if s = 0 then bk else HComWordState.init (6 * w + 7)
        bank1 := if s = 1 then bk else HComWordState.init (6 * w + 7) } }
      flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } } }

private theorem witness_sendOpen_sim_eq {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Cset : Finset (Fin 2)} {r : Fin 2} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ)
    {w : ℕ} (hw : w < gmwCapVal 2 wIn wOut C) :
    let sAG := witnessSendOpenState w r
    agmwSimNetWord (gmwCapVal 2 wIn wOut C) Cset (.sendOpen w r) sAG =
      qAGMWIdealParty r (.openTo w r) >>= fun _ =>
        qAGMWIdealBack (.deliverOpen w r) >>= fun _ =>
          qAGMWIdealParty r (.queryOpen w) >>= fun out =>
            pure (agmwSimSendOpenStateWord w r
              (agmwSimMaskedOpenWord sAG.hm w r (agmwOpenedBitOf out)) sAG) := by
  intro sAG
  have hs_not : (1 - r : Fin 2) ∉ Cset := fun hs => hneU <| Finset.eq_univ_of_forall fun i => by
    fin_cases r <;> fin_cases i <;> first | exact hr | exact hs
  obtain ⟨hpad, _⟩ := witness_mul_word_state w r (1 - r)
  have hps : sAG.parties.partyList (1 - r) = { openStarted := [(w, r)] } := by
    fin_cases r <;> rfl
  dsimp only [agmwSimNetWord, agmwSimSendOpenWord]
  rw [hps]
  have hmul : (agmwExtractMulShare (sAG.hm.stepInput (1 - r) (.queryMul (agmwMulPad w r))).1).isSome
      = true := by
    simpa only [sAG, witnessSendOpenState] using hpad
  simp only [hs_not, hr, decide_false, decide_eq_true hw, agmwSendOpenGuardWord, Bool.not_false,
    List.contains_cons, beq_self_eq_true, Bool.true_or, List.contains_nil, Bool.and_self,
    hmul, ↓reduceIte]

private theorem witness_sendOpen_run {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ)
    {Cset : Finset (Fin 2)} {r : Fin 2} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ)
    {w : ℕ} (hw : w < gmwCapVal 2 wIn wOut C) (hmem : w ∈ gmwPartyOpenWires 2 wIn wOut C r)
    {n : ℕ} (h : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded n) :
    5 ≤ n ∧
      (w ≠ gmwZeroBarrier 2 wIn → gmwOutBase 2 wIn C ≤ w → 6 ≤ n) := by
  let b0 : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C) := {
    wires := fun _ => some false
    openVote := fun _ _ _ => true
    opened := fun u _ => decide (u.val ≠ w)
    aborted := false
    canAbort := true }
  let b1 := BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
    ((gmwSimSyncHonest C Cset (fun _ => true) b0.toAuthState).onInput r (.openTo w r)).2
  let b2 := BoundedAuthState.ofAuthState (gmwCapVal 2 wIn wOut C)
    ((gmwSimSyncHonest C Cset (fun _ => true) b1.toAuthState).onBackdoor (.deliverOpen w r)).2
  have h0 := run_outer_of_bound h (.sendOpen w r) (witnessSendOpenState w r) b0
  rw [witness_sendOpen_sim_eq C hr hneU hw] at h0
  simp only [map_eq_bind_pure_comp, bind_assoc] at h0
  obtain ⟨h1n, h1⟩ := peel_openTo_trace C κ hneU hr h0
  have hb1_v : ∀ j : Fin 2, j ∈ Cset → b1.openVote ⟨w, hw⟩ r j = true := fun j hj => by
    simp only [b1, BoundedAuthState.ofAuthState, AuthGMWState.onInput,
      gmwSimSyncHonest, BoundedAuthState.toAuthState, b0, hj, not_true_eq_false, false_and,
      ↓reduceIte, hw, ↓reduceDIte, ite_self]
  have hb1_o : ∀ u : Fin (gmwCapVal 2 wIn wOut C), b1.opened u r = decide (u.val ≠ w) := fun u => by
    simp only [b1, BoundedAuthState.ofAuthState, AuthGMWState.onInput,
      gmwSimSyncHonest, BoundedAuthState.toAuthState, b0, hw, ↓reduceIte, u.isLt, ↓reduceDIte]
  have hb1_ab : b1.aborted = false := by
    simp only [b1, BoundedAuthState.ofAuthState, AuthGMWState.onInput,
      gmwSimSyncHonest, BoundedAuthState.toAuthState, b0, hw, ↓reduceIte]
  have hb1_w : b1.wires ⟨w, hw⟩ = some false := by
    simp only [b1, BoundedAuthState.ofAuthState, AuthGMWState.onInput,
      gmwSimSyncHonest, BoundedAuthState.toAuthState, b0, hw, ↓reduceIte, ↓reduceDIte]
  have hcard1 : Cset.card = 1 := by
    have hpos : 0 < Cset.card := Finset.card_pos.mpr ⟨r, hr⟩
    have hle : Cset.card ≤ 2 := by simpa only [Fintype.card_fin] using Finset.card_le_univ Cset
    have hne2 : Cset.card ≠ 2 := fun heq => hneU (Finset.eq_univ_of_card Cset heq)
    omega
  obtain ⟨h2n, hb2_op, _, h2⟩ := peel_deliverOpen_trace C κ hneU hw hmem hb1_w hb1_v hb1_o hb1_ab h1
  rw [hcard1] at h2n h2
  simp only [qAGMWIdealParty, bind_assoc, pure_bind] at h2
  rw [runFrom_liftSubNet_query_bind] at h2
  dsimp only [maliciousGMWAuthSim, StateT.run] at h2
  rw [ite_eq_right hneU, ite_eq_left hr, bind_assoc] at h2
  obtain ⟨h3n, h4''⟩ := peel_poll_status h2
  refine ⟨by omega, fun hwz hwb => ?_⟩
  have hop_sync : (gmwSimSyncHonest C Cset (fun _ => true) b2.toAuthState).opened w r = true := by
    simpa only [b2, gmwSimSyncHonest, BoundedAuthState.toAuthState, hw, ↓reduceDIte] using hb2_op
  dsimp only [gmwSimCorruptOpenReply] at h4''
  rw [ite_eq_left ⟨hw, hop_sync⟩, ite_eq_right hwz, dite_eq_left ⟨hwb, hw⟩] at h4''
  simp only [queryNet, bind_assoc, pure_bind] at h4''
  obtain ⟨h5n, _⟩ := peel_ideal_query h4''
  omega

/-! ### Pre-state sharpness helpers and characterization -/

/-- The budget `maliciousGMW2SimOfBitOTExtBound wOut ∅ = 2` is sharp over arbitrary simulator
pre-states for every `(wIn, wOut, C, κ)`: `finalizeOpen (gmwZeroBarrier 2 wIn) 0` triggers
`deliverOpen`, making `2` ideal queries (status poll and `deliver 0`). -/
private theorem not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_empty_one (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ) :
    ¬ (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ ∅).IsExtQueryBounded 1 := fun h => by
  let w := gmwZeroBarrier 2 wIn
  have hw : w < gmwCapVal 2 wIn wOut C := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    dsimp only [w, gmwZeroBarrier]
    omega
  obtain ⟨hpad, hopen⟩ := witness_mul_word_state w 0 0
  let mId := agmwMulPad w 0
  let lin := agmwLinOpen w 0
  let bk : HComWordState := { cap := 6 * w + 7, opened := [(lin, false)], openDelivered := [lin] }
  let hm0 : HComMulWordState := {
    hcomAnd := { hcom := { bank0 := HComWordState.init (6 * w + 7), bank1 := bk } }
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }
  let sAG : AGMWSimWordState := {
    parties := { party0 := { openStarted := [(w, 0)] }, party1 := {} }
    hm := hm0 }
  let b0 : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C) := {
    wires := fun _ => some false
    openVote := fun _ _ _ => true
    opened := fun u _ => decide (u.val ≠ w)
    aborted := false
    canAbort := false }
  let p0' : AGMWPartyWordState := { openStarted := [(w, 0)], opened := [(w, false)] }
  have hpad0 : (agmwExtractMulShare (hm0.stepInput 0 (.queryMul (agmwMulPad w 0))).1).isSome =
      true := by
    simpa only [hm0, show (1 - 0 : Fin 2) = 1 from rfl, one_ne_zero, ↓reduceIte] using hpad
  have hopen0 : (agmwExtractOpened (hm0.stepInput 0 (.queryOpen (agmwLinOpen w 0))).1).isSome =
      true := by
    simpa only [hm0, show (1 - 0 : Fin 2) = 1 from rfl, one_ne_zero, ↓reduceIte] using hopen
  have hsim : agmwSimNetWord (gmwCapVal 2 wIn wOut C) ∅ (.finalizeOpen w 0) sAG =
      qAGMWIdealBack (.deliverOpen w 0) >>= fun _ =>
        pure { sAG with parties := sAG.parties.setParty 0 p0' } := by
    simp only [agmwSimNetWord, agmwSimFinalizeOpenWord, sAG, p0', AGMW2HybridWordState.partyList,
      Finset.notMem_empty, decide_false, Bool.not_false, agmwFinalizeOpenGuardWord,
      decide_eq_true hw, List.contains_cons, beq_self_eq_true, Bool.true_or, List.lookup_nil,
      Option.isNone_none, hpad0, hopen0, Bool.and_self, ↓reduceIte, pure_bind]
  have h0 := run_outer_of_bound h (.finalizeOpen w 0) sAG b0
  rw [hsim] at h0
  simp only [map_eq_bind_pure_comp, bind_assoc] at h0
  have hmem : w ∈ gmwPartyOpenWires 2 wIn wOut C 0 := by
    rw [gmwPartyOpenWires_eq]
    exact List.mem_cons_self
  have hneU : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hle := (peel_deliverOpen_trace C κ hneU hw hmem rfl
    (fun _ hj => (Finset.notMem_empty _ hj).elim) (fun _ => rfl) rfl h0).1
  simp only [Finset.card_empty, Nat.zero_add] at hle
  omega

/-- The budget `maliciousGMW2SimOfBitOTExtBound 0 Cset = 5` is sharp over arbitrary simulator
pre-states for every singleton `Cset` and every `(wIn, C, κ)`: `sendOpen (gmwZeroBarrier 2 wIn) r`
issues `openTo`, `deliverOpen` (poll, flush, deliver), and `queryOpen` (poll only). -/
private theorem not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_singleton_zero (wIn : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * 0)) (κ : ℕ) {Cset : Finset (Fin 2)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (maliciousGMW2WordDummySimOfBitOT wIn 0 C κ Cset).IsExtQueryBounded 4 := fun h => by
  obtain ⟨r, hr⟩ := hne0
  have hw : gmwZeroBarrier 2 wIn < gmwCapVal 2 wIn 0 C := by
    rw [gmwCapVal_eq, gmwOutBase_eq, gmwZeroBarrier]
    omega
  have hmem : gmwZeroBarrier 2 wIn ∈ gmwPartyOpenWires 2 wIn 0 C r := by
    rw [gmwPartyOpenWires_eq]
    exact List.mem_cons_self
  have h5 := (witness_sendOpen_run C κ hr hneU hw hmem h).1
  omega

/-- The budget `maliciousGMW2SimOfBitOTExtBound wOut Cset = 6` is sharp over arbitrary simulator
pre-states for every singleton `Cset` and every `0 < wOut`:
`sendOpen (gmwOutWire 2 wIn wOut C r ⟨0, hwOut⟩) r` adds the ideal output lookup inside
`gmwSimCorruptOpenReply`. -/
private theorem not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_singleton_pos (wIn : ℕ)
    {wOut : ℕ} (hwOut : 0 < wOut) (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ)
    {Cset : Finset (Fin 2)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded 5 := fun h => by
  obtain ⟨r, hr⟩ := hne0
  let w := gmwOutWire 2 wIn wOut C r ⟨0, hwOut⟩
  obtain ⟨hwb, hw⟩ := gmwOutWire_bounds 2 wIn wOut C r ⟨0, hwOut⟩
  have hwz : w ≠ gmwZeroBarrier 2 wIn := by
    have : gmwZeroBarrier 2 wIn < gmwOutBase 2 wIn C := by
      rw [gmwOutBase_eq, gmwZeroBarrier]
      omega
    omega
  have hmem : w ∈ gmwPartyOpenWires 2 wIn wOut C r := by
    rw [gmwPartyOpenWires_eq]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨0, hwOut⟩, List.mem_finRange _, rfl⟩)
  have h6 := (witness_sendOpen_run C κ hr hneU hw hmem h).2 hwz hwb
  omega

/-- Unified pre-state sharpness: for every non-full corruption set `Cset ≠ Finset.univ`,
`maliciousGMW2SimOfBitOTExtBound wOut Cset` cannot be lowered by `1`. -/
private theorem not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_pred (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ)
    {Cset : Finset (Fin 2)} (hneU : Cset ≠ Finset.univ) :
    ¬ (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMW2SimOfBitOTExtBound wOut Cset - 1) := by
  by_cases hE : Cset = ∅
  · subst hE
    simpa only [maliciousGMW2SimOfBitOTExtBound, hneU, ↓reduceIte] using
      not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_empty_one wIn wOut C κ
  · have hne0 : Cset.Nonempty := Finset.ne_empty_iff_nonempty.mp hE
    by_cases hw : wOut = 0
    · subst hw
      simpa only [maliciousGMW2SimOfBitOTExtBound, hneU, hE, ↓reduceIte] using
        not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_singleton_zero wIn C κ hne0 hneU
    · simpa only [maliciousGMW2SimOfBitOTExtBound, hneU, hE, hw, ↓reduceIte] using
        not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_singleton_pos wIn
          (Nat.pos_of_ne_zero hw) C κ hne0 hneU

/-- Exact per-activation external-query characterization of `maliciousGMW2WordDummySimOfBitOT`
over arbitrary simulator pre-states (pre-state reachability from `init` is not claimed). -/
theorem isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_iff (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ) (Cset : Finset (Fin 2)) (b : ℕ) :
    (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded b ↔
      maliciousGMW2SimOfBitOTExtBound wOut Cset ≤ b := by
  refine ⟨fun h => ?_, fun hle => (isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT wIn wOut C κ
    Cset).mono hle⟩
  by_contra hlt
  have hneU : Cset ≠ Finset.univ := fun hU => by simp [maliciousGMW2SimOfBitOTExtBound, hU] at hlt
  exact not_isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT_pred wIn wOut C κ hneU
    (h.mono (by omega))

end Cslib.Crypto.Protocols.UC
