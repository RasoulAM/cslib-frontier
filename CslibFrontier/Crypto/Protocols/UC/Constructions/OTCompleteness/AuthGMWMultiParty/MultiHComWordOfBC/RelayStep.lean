/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayInvariant

/-!
# One Scheduling Query in Both Executions

Preservation of `MultiHComBCRelay.RelayInv` by the state updates of the relay, and the exact
agreement of one scheduling query of `multiHComWordProtocolOfBC n cap` with one activation of
`multiHComBCRelay n cap` against `multiHComWordProtocol n cap` (#1212).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.replay`: the state of the explicit-broadcast execution
  determined by a state of the relay execution.
* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.StepAgrees`: agreement on one scheduling query.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.stepAgrees`: agreement holds for every query.
* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.RelayInv.broadcast`,
  `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.LogInv.backdoor`: adversarial steps of the subroutine
  slots preserve the invariant.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability MultiHComProtocolWord MultiHComBroadcast

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : MultiHComBCRelayState n}
  {pub : MultiHComPubWordState n} {hm : PairBanks n}

/-! ### Preservation of the invariant -/

private theorem allAckMask_mono {pub pub' : MultiHComPubWordState n}
    (h : ∀ k b, pub.get k = some b → pub'.get k = some b) {ck : CheckKey n}
    (hr : pub.allAckMask ck = true) : pub'.allAckMask ck = true :=
  MultiHComPubWordState.allAckMask_iff.mpr fun j hj =>
    h _ _ (MultiHComPubWordState.allAckMask_iff.mp hr j hj)

private theorem get_update_record_of_some {view : Fin n → MultiHComPubWordState n} {i i' : Fin n}
    {c : ℕ} {key k : MultiHComBCKey n} {b b' : Bool} (hk : (view i').get k = some b') :
    (Function.update view i ((view i).record κ c key b) i').get k = some b' := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    exact MultiHComPubWordState.get_record_of_some hk
  · rwa [Function.update_of_ne hi]

private theorem get_update_record_cases {view : Fin n → MultiHComPubWordState n} {i i' : Fin n}
    {c : ℕ} {key k : MultiHComBCKey n} {b b' : Bool}
    (hk : (Function.update view i ((view i).record κ c key b) i').get k = some b') :
    (view i').get k = some b' ∨
      (i' = i ∧ k = key ∧ b' = b ∧ key.valid κ c = true ∧ (view i').ready key = true) := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self] at hk
    exact (MultiHComPubWordState.get_record_cases hk).imp_right
      fun ⟨h1, h2, h3, h4⟩ => ⟨rfl, h1, h2, h3, h4⟩
  · rw [Function.update_of_ne hi] at hk
    exact .inl hk

private theorem round_lt_of_valid {c : ℕ} {key : MultiHComBCKey n} (hv : key.valid κ c = true) :
    key.check.round < κ + 1 :=
  of_decide_eq_true (Bool.and_eq_true _ _ ▸ MultiHComBCKey.check_valid hv).2

/-- Broadcasting an established message preserves the invariant. -/
private theorem RelayInv.emit (h : RelayInv cap κ C s pub hm) {key : MultiHComBCKey n}
    (hi : key.sender ∉ C) {b : Bool} {pub' : MultiHComPubWordState n} {hm' : PairBanks n}
    (hs : SameDeliveries hm hm')
    (he : Established κ (cap κ) C (s.view key.sender) pub key (some b) pub') :
    RelayInv cap κ C (emit κ (cap κ) key b s) pub' hm' := by
  obtain ⟨hown, hv, hord⟩ := he.own b rfl
  have hself : (agreedBit C κ s.bc key).getD b = b := by
    cases ha : agreedBit C κ s.bc key with
    | none => rfl
    | some b' => exact Option.some.inj ((he.mono _ _ (h.honest key hv hi b' ha)).symm.trans hown)
  have ha : ∀ k : MultiHComBCKey n, k.valid κ (cap κ) = true →
      agreedBit C κ (MultiHComBCRelay.emit κ (cap κ) key b s).bc k =
        if k = key then some b else agreedBit C κ s.bc k := fun k hk =>
    (agreedBit_send h.bc hi (round_lt_of_valid hv) (MultiHComBCKey.index_lt_cap hv) b
      (round_lt_of_valid hk)).trans (by rw [hself])
  have hvself : ((MultiHComBCRelay.emit κ (cap κ) key b s).view key.sender).get key = some b := by
    dsimp only [MultiHComBCRelay.emit]
    rw [Function.update_self]
    rcases hord with hg | ⟨hr, had⟩
    · exact MultiHComPubWordState.get_record_of_some hg
    · refine MultiHComPubWordState.get_record_self hv hr had fun b' hb' => ?_
      exact Option.some.inj ((he.mono _ _ (h.view_shared hi hi hb')).symm.trans hown)
  refine ⟨h.bc.onInput _ _ fun m hx _ _ => ⟨b, (BroadcastInput.broadcast.inj hx).symm⟩,
    h.log.of_sameDeliveries hs, fun i hi' k b' hk => ?_, fun i hi' ck b' hk => ?_,
    fun k hk hsd b' hb' => ?_, fun k b' hc hk => ?_, fun vk hvk hj hb' j hC hne => ?_⟩
  · rcases get_update_record_cases hk with hk | ⟨_, rfl, rfl, _, _⟩
    · obtain ⟨h1, h2⟩ := h.view i hi' k b' hk
      exact ⟨h1, agreedBit_onInput_of_some _ _ h2⟩
    · exact ⟨hv, (ha _ hv).trans (ite_eq_left rfl)⟩
  · refine allAckMask_mono (fun _ _ => get_update_record_of_some) ?_
    rcases get_update_record_cases hk with hk | ⟨_, hke, _, _, hr⟩
    · exact h.order i hi' ck b' hk
    · rw [← hke] at hr
      exact hr
  · have hb := (ha k hk).symm.trans hb'
    split_ifs at hb with hke
    · obtain rfl := Option.some.inj hb
      exact hke ▸ hown
    · exact he.mono _ _ (h.honest k hk hsd b' hb)
  · have old : pub.get k = some b' → agreedBit C κ
        (MultiHComBCRelay.emit κ (cap κ) key b s).bc k = some b' ∧ (k.sender ∉ C →
          ((MultiHComBCRelay.emit κ (cap κ) key b s).view k.sender).get k = some b') := fun hp =>
      let ⟨h1, h2⟩ := h.shared k b' hc hp
      ⟨agreedBit_onInput_of_some _ _ h1, fun hsd => get_update_record_of_some (h2 hsd)⟩
    rcases he.new k b' hc hk with hk | hk | ⟨rfl, hbb⟩
    · exact old hk
    · exact ⟨agreedBit_onInput_of_some _ _ (h.view _ hi k b' hk).2,
        fun hsd => (old (h.view_shared hi hsd hk)).2 hsd⟩
    · obtain rfl := Option.some.inj hbb
      exact ⟨(ha _ hv).trans (ite_eq_left rfl), fun _ => hvself⟩
  · have hb := (ha _ hvk).symm.trans hb'
    split_ifs at hb with hke
    · exact he.peers vk hke.symm (by rw [Option.some.inj hb]) j hC hne
    · obtain ⟨h1, h2⟩ := h.peers vk hvk hj hb j hC hne
      exact ⟨he.mono _ _ h1, he.mono _ _ h2⟩

/-- Declining to broadcast preserves the invariant, even if the relay has written corrupted parties'
messages into the shared transcript. -/
private theorem RelayInv.decline (h : RelayInv cap κ C s pub hm) {key : MultiHComBCKey n}
    (hi : key.sender ∉ C) {pub' : MultiHComPubWordState n} {hm' : PairBanks n}
    (hs : SameDeliveries hm hm')
    (he : Established κ (cap κ) C (s.view key.sender) pub key none pub') :
    RelayInv cap κ C s pub' hm' := by
  refine ⟨h.bc, h.log.of_sameDeliveries hs, h.view, h.order,
    fun k hk hsd b hb => he.mono _ _ (h.honest k hk hsd b hb), fun k b hc hk => ?_,
    fun vk hvk hj hb j hC hne => ?_⟩
  · rcases he.new k b hc hk with hk | hk | ⟨_, hn⟩
    · exact h.shared k b hc hk
    · exact ⟨(h.view _ hi k b hk).2, fun hsd => (h.shared k b hc (h.view_shared hi hsd hk)).2 hsd⟩
    · cases hn
  · obtain ⟨h1, h2⟩ := h.peers vk hvk hj hb j hC hne
    exact ⟨he.mono _ _ h1, he.mono _ _ h2⟩

/-- Polling a broadcast session preserves the invariant (`record` enforces key validity). -/
private theorem RelayInv.receive (h : RelayInv cap κ C s pub hm) (i : Fin n)
    (key : MultiHComBCKey n) :
    RelayInv cap κ C (receive κ (cap κ) i key s) pub hm := by
  have ha : ∀ k, agreedBit C κ (MultiHComBCRelay.receive κ (cap κ) i key s).bc k =
      agreedBit C κ s.bc k := fun k => agreedBit_poll s.bc i (key.bcSid κ) k
  have hvcases : ∀ i' k b, ((MultiHComBCRelay.receive κ (cap κ) i key s).view i').get k = some b →
      (s.view i').get k = some b ∨ (i' = i ∧ k = key ∧ key.valid κ (cap κ) = true ∧
        agreedBit C κ s.bc key = some b ∧ (s.view i').ready key = true) := fun i' k b hk => by
    dsimp only [MultiHComBCRelay.receive] at hk
    cases hr : multiHComBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
    | none =>
      rw [hr] at hk
      exact .inl hk
    | some b₀ =>
      rw [hr, Option.elim_some] at hk
      exact (get_update_record_cases hk).imp_right
        fun ⟨h1, h2, h3, hv, h4⟩ => ⟨h1, h2, hv, h3 ▸ agreedBit_of_poll h.bc hr, h4⟩
  have hvmono : ∀ i' k b, (s.view i').get k = some b →
      ((MultiHComBCRelay.receive κ (cap κ) i key s).view i').get k = some b := fun i' k b hk => by
    dsimp only [MultiHComBCRelay.receive]
    cases multiHComBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
    | none => exact hk
    | some b₀ => exact get_update_record_of_some hk
  refine ⟨h.bc.onInput _ _ fun m hx => (nomatch hx), h.log, fun i' hi' k b hk => ?_,
    fun i' hi' ck b hk => ?_, fun k hk hsd b hb => h.honest k hk hsd b (ha k ▸ hb),
    fun k b hc hk => ?_, fun vk hvk hj hb => h.peers vk hvk hj (ha _ ▸ hb)⟩
  · rw [ha]
    rcases hvcases i' k b hk with hk | ⟨_, rfl, hv, hb, _⟩
    · exact h.view i' hi' k b hk
    · exact ⟨hv, hb⟩
  · refine allAckMask_mono (hvmono i') ?_
    rcases hvcases i' _ b hk with hk | ⟨_, hke, _, _, hr⟩
    · exact h.order i' hi' ck b hk
    · rw [← hke] at hr
      exact hr
  · rw [ha]
    obtain ⟨h1, h2⟩ := h.shared k b hc hk
    exact ⟨h1, fun hsd => hvmono _ k b (h2 hsd)⟩

/-- An adversarial step of the broadcast slot preserves the invariant. -/
theorem RelayInv.broadcast (h : RelayInv cap κ C s pub hm)
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) :
    RelayInv cap κ C (relayBroadcast C q s).2 pub hm := by
  have key : ∀ bc' : MultiBCState n, BroadcastInv C (multiHComBCCap n cap κ) bc' →
      (∀ k b, agreedBit C κ s.bc k = some b → agreedBit C κ bc' k = some b) →
      (∀ k : MultiHComBCKey n, k.sender ∉ C → agreedBit C κ bc' k = agreedBit C κ s.bc k) →
      RelayInv cap κ C { s with bc := bc' } pub hm := fun bc' hb hmono hhon =>
    ⟨hb, h.log, fun i hi k b hk => (h.view i hi k b hk).imp_right (hmono k b), h.order,
      fun k hk hsd b ha => h.honest k hk hsd b (hhon k hsd ▸ ha),
      fun k b hc hk => (h.shared k b hc hk).imp_left (hmono k b),
      fun vk hvk hj ha => h.peers vk hvk hj (hhon (.pubVer vk) hj ▸ ha)⟩
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [relayBroadcast]
    rw [routedPure_inl]
    split_ifs with hi
    · exact key _ (h.bc.onInput i x fun _ _ _ hi' => absurd hi hi')
        (fun k b hk => agreedBit_onInput_of_some i x hk)
        fun k hsd => agreedBit_onInput_of_ne_sender s.bc (fun _ he => hsd (he ▸ hi)) x
    · exact h
  · exact key _ (h.bc.onBackdoor bq) (fun k b hk => agreedBit_onBackdoor_of_some bq hk)
      fun k hsd => agreedBit_onBackdoor_of_honest s.bc bq hsd

/-- The invariant only depends on the banks through the delivery log. -/
theorem RelayInv.of_log (h : RelayInv cap κ C s pub hm)
    {log : List ((Fin n × Fin n) × HComBackdoor)} {hm' : PairBanks n} (hl : LogInv log hm') :
    RelayInv cap κ C { s with log := log } pub hm' :=
  ⟨h.bc, hl, h.view, h.order, h.honest, h.shared, h.peers⟩

private theorem pairLink_inj {e e' : Fin (pairCount n)} {role role' : Fin 2}
    (h : pairLink e role = pairLink e' role') : e = e' ∧ role = role' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have he : e = e' := by
    obtain ⟨_, hf, _⟩ := findPair_of_pairEmb e role
    obtain ⟨_, hf', _⟩ := findPair_of_pairEmb e' role'
    rw [← hf, ← hf']
    congr 1
  subst he
  exact ⟨rfl, (pairEmb _ _ _).injective h2⟩

private theorem bank_stepBackdoor_of_ne {e e' : Fin (pairCount n)} {role role' : Fin 2}
    {cmd : HComBackdoor} (hl : ¬pairLink e' role' = pairLink e role) :
    ((Function.update hm e ((hm e).setBank role
      (((hm e).bank role).stepBackdoor cmd).2) e').bank role') = (hm e').bank role' := by
  by_cases he : e' = e
  · subst he
    rw [Function.update_self, HCom2WordState.bank_setBank, ite_eq_right fun hr => hl (by rw [hr])]
  · rw [Function.update_of_ne he]

private theorem contains_cons_delivery {α : Type} [BEq α] [LawfulBEq α] {l : Fin n × Fin n}
    {log : List ((Fin n × Fin n) × HComBackdoor)} {f : α → HComBackdoor}
    (hf : Function.Injective f) {xs : List α}
    (h : ∀ a, log.contains (l, f a) = xs.contains a) (b a : α) :
    ((l, f b) :: log).contains (l, f a) = (b :: xs).contains a := by
  rw [List.contains_cons, List.contains_cons, h]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [hf.eq_iff]

/-- Forwarding a backdoor query, and logging it if it takes effect, keeps the log accurate. -/
theorem LogInv.backdoor {log : List ((Fin n × Fin n) × HComBackdoor)}
    (h : LogInv log hm) (e : Fin (pairCount n)) (bq : HCom2Backdoor) :
    LogInv (if takesEffect (log.contains (pairLink e bq.sender, .abort)) bq.cmd
        (.inr (((hm e).bank bq.sender).stepBackdoor (probe bq.cmd)).1) then
          (pairLink e bq.sender, bq.cmd) :: log else log)
      (Function.update hm e ((hm e).stepBackdoor bq).2) := by
  rcases bq with ⟨role, cmd⟩
  intro e' role'
  dsimp only [HCom2WordState.stepBackdoor]
  by_cases hl : pairLink e' role' = pairLink e role
  · obtain ⟨rfl, rfl⟩ := pairLink_inj hl
    obtain ⟨h1, h2, h3⟩ := h e' role'
    rw [Function.update_self, HCom2WordState.bank_setBank, ite_eq_left rfl, h3]
    generalize (hm e').bank role' = bk at *
    have hne : ∀ {cmd c : HComBackdoor}, c ≠ cmd → ((pairLink e' role', cmd) :: log).contains
        (pairLink e' role', c) = log.contains (pairLink e' role', c) := fun h => by
      rw [List.contains_cons]
      simp [h]
    rcases bk with ⟨slotCap, bits, com, opened, opn, ab⟩
    dsimp only at h1 h2 h3 ⊢
    cases cmd with
    | queryCommit _ | queryOpen _ => exact ⟨h1, h2, h3⟩
    | abort =>
      exact ⟨fun id => (hne (by simp)).trans (h1 id), fun ids => (hne (by simp)).trans (h2 ids),
        by simp [HComWordState.stepBackdoor, takesEffect]⟩
    | deliverCommit id =>
      dsimp only [HComWordState.stepBackdoor, probe]
      rcases Option.eq_none_or_eq_some (bits.lookup id) with hs | ⟨v, hs⟩ <;> cases ab <;>
        simp only [hs, takesEffect, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      case inr.false =>
        exact ⟨contains_cons_delivery (fun _ _ => HComBackdoor.deliverCommit.inj) h1 id,
          fun ids => (hne (by simp)).trans (h2 ids), (hne (by simp)).trans h3⟩
      all_goals exact ⟨h1, h2, h3⟩
    | deliverOpen ids =>
      dsimp only [HComWordState.stepBackdoor, probe]
      rcases Option.eq_none_or_eq_some (opened.lookup ids) with hs | ⟨v, hs⟩ <;> cases ab <;>
        simp only [hs, takesEffect, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      case inr.false =>
        exact ⟨fun id => (hne (by simp)).trans (h1 id),
          contains_cons_delivery (fun _ _ => HComBackdoor.deliverOpen.inj) h2 ids,
          (hne (by simp)).trans h3⟩
      all_goals exact ⟨h1, h2, h3⟩
  · rw [bank_stepBackdoor_of_ne hl]
    obtain ⟨h1, h2, h3⟩ := h e' role'
    have hc : ∀ c, (if takesEffect (log.contains (pairLink e role, .abort)) cmd
        (.inr (((hm e).bank role).stepBackdoor (probe cmd)).1) = true then
          (pairLink e role, cmd) :: log else log).contains (pairLink e' role', c) =
            log.contains (pairLink e' role', c) := fun c => by
      split_ifs
      · rw [List.contains_cons]
        simp [hl]
      · rfl
    exact ⟨fun id => (hc _).trans (h1 id), fun ids => (hc _).trans (h2 ids), (hc _).trans h3⟩

/-! ### One scheduling query -/

private theorem canDeliver_shared (h : RelayInv cap κ C s pub hm) {r sender : Fin n} {id : ℕ}
    (hr : r ∉ C) (hne : r ≠ sender) (hd : (s.view r).canDeliverCommit κ sender id = true) :
    pub.canDeliverCommit κ sender id = true := by
  have hd' := MultiHComPubWordState.canDeliverCommit_iff.mp hd
  refine MultiHComPubWordState.canDeliverCommit_iff.mpr fun j hj k hk t ht => ?_
  by_cases hC : j ∈ C
  · obtain ⟨_, hver⟩ := hd' r hne k hk t ht
    obtain ⟨h1, h2⟩ := h.view r hr _ _ hver
    exact h.peers ⟨r, ⟨sender, id, k, t⟩⟩ h1 hr h2 j hC hj
  · obtain ⟨h1, h2⟩ := hd' j hj k hk t ht
    exact ⟨h.view_shared hr (key := .ackMask ⟨j, ⟨sender, id, k, t⟩⟩) hC h1,
      h.view_shared hr (key := .pubVer ⟨j, ⟨sender, id, k, t⟩⟩) hC h2⟩

/-- State of the explicit-broadcast execution determined by a state of the relay execution. -/
@[expose] def replay (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (y : MultiHComBCRelayState n × (MultiHComHybridWordState n × PairBanks n)) :
    MultiHComBCWordState n × SlotStates cap κ C :=
  let (s, (st, hm)) := y
  (⟨st.party, s.view⟩, slots cap κ C s.bc hm)

/-- One scheduling query has the same effect in both executions and preserves the invariant. -/
@[expose] def StepAgrees (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (s : MultiHComBCRelayState n)
    (st : MultiHComHybridWordState n) (hm : PairBanks n) (q : MultiHComBCNetQ n) : Prop :=
  runSlots cap κ C (multiHComBCNetHandle κ (cap κ) C q (replay cap κ C (s, (st, hm))).1)
      (replay cap κ C (s, (st, hm))).2 =
    (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, hm)).map
      (fun y => ((.ack, (replay cap κ C y).1), (replay cap κ C y).2)) ∧
  ∀ s' st' hm', (s', (st', hm')) ∈
      (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, hm)).support →
    RelayInv cap κ C s' st'.pub hm'

private theorem stepAgrees_of_pure {st : MultiHComHybridWordState n} {q : MultiHComBCNetQ n}
    {s' : MultiHComBCRelayState n} (h : RelayInv cap κ C s' st.pub hm)
    (hl : runSlots cap κ C (multiHComBCNetHandle κ (cap κ) C q ⟨st.party, s.view⟩)
      (slots cap κ C s.bc hm) =
        PMF.pure ((.ack, ⟨st.party, s'.view⟩), slots cap κ C s'.bc hm))
    (hr : relayOuter κ (cap κ) C q s = pure s') : StepAgrees cap κ C s st hm q := by
  dsimp only [StepAgrees, replay]
  rw [hr, runRelay_pure, PMF.pure_map]
  refine ⟨hl, fun _ _ _ hy => ?_⟩
  cases (PMF.mem_support_pure_iff _ _).mp hy
  exact h

/-- `StepAgrees` for a query that broadcasts nothing. -/
private theorem stepAgrees_private {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) {q : MultiHComNetQ n} (hq : q.bcKey = none) :
    StepAgrees cap κ C s st hm (.step q) := by
  by_cases hf : forwardable κ (s.view q.actor) q = true
  · have hown := handle_private (κ := κ) (c := cap κ) (C := C) (p := st.party) (pub := st.pub)
      (pub' := st.pub) hq fun _ _ _ _ _ _ _ => rfl
    have hview := handle_private (κ := κ) (c := cap κ) (C := C) (p := st.party)
      (pub := s.view q.actor) (pub' := st.pub) hq fun r sd id hqe hr hne _ => by
        subst hqe
        exact hf.trans (canDeliver_shared h hr hne hf).symm
    have hrun : runRelay cap κ C (relayOuter κ (cap κ) C (.step q) s) (st, hm) =
        (runPairs cap κ C (netHandleWord κ (cap κ) C q st) hm).map
          fun y => (s, (y.1.2, y.2)) := by
      simp only [relayOuter, hq, hf, ↓reduceIte, runRelay_bind, runRelay_outer, PMF.bind_map]
      exact (congrArg (PMF.bind _) (funext fun y => runRelay_pure cap κ C _ _)).trans
        (PMF.bind_pure_comp _ _)
    refine ⟨?_, fun _ _ _ hy => ?_⟩
    · simp only [hrun, PMF.map_comp, replay, multiHComBCNetHandle, hq,
        MultiHComBCWordState.localState, runSlots_bind, runSlots_liftMultiHComPairs, hview,
        runPairs_map, PMF.map_comp, PMF.bind_map]
      exact (congrArg (PMF.bind _) (funext fun y => runSlots_pure cap κ C _ _)).trans
        (PMF.bind_pure_comp _ _)
    · rw [hrun] at hy
      obtain ⟨z, hz, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      have hpub : z.1.2.pub = st.pub := by
        rw [show netHandleWord κ (cap κ) C q st = _ from hown, runPairs_map] at hz
        obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
        rfl
      rw [hpub]
      exact h.of_log (h.log.of_sameDeliveries (sameDeliveries_of_mem_support cap κ C _ hm hz))
  · have hf' := Bool.eq_false_of_not_eq_true hf
    refine stepAgrees_of_pure h ?_ (by simp only [relayOuter, hq, hf', Bool.false_eq_true,
      ↓reduceIte])
    simp only [multiHComBCNetHandle, hq, MultiHComBCWordState.localState, handle_unready hf',
      runSlots_bind, runSlots_liftMultiHComPairs, runPairs_pure, PMF.pure_map, PMF.pure_bind,
      runSlots_pure]

/-- `StepAgrees` for a query asking for the broadcast `key`. -/
private theorem stepAgrees_broadcast {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) {q : MultiHComNetQ n} {key : MultiHComBCKey n}
    (hq : q.bcKey = some key) : StepAgrees cap κ C s st hm (.step q) := by
  by_cases hi : key.sender ∈ C
  · exact stepAgrees_of_pure h
      (by simp only [multiHComBCNetHandle, hq, hi, ↓reduceIte, runSlots_pure])
      (by simp only [relayOuter, hq, hi, ↓reduceIte])
  · obtain ⟨b, rfl⟩ := exists_eq_netQ hq
    obtain ⟨D, pub', hD, hrel, hsupp⟩ := exists_establish (p := st.party) h hi b
    have hrun : runRelay cap κ C (relayOuter κ (cap κ) C (.step (netQ key b)) s) (st, hm) =
        D.map fun y => (y.1.elim s fun b => emit κ (cap κ) key b s,
          (⟨st.party, pub' y.1⟩, y.2)) := by
      simp only [relayOuter, hq, hi, ↓reduceIte, runRelay_map]
      exact (congrArg (PMF.map _) hrel).trans (PMF.map_comp _ _ _)
    refine ⟨?_, fun _ _ _ hy => ?_⟩
    · simp only [hrun, PMF.map_comp, replay, multiHComBCNetHandle, hq, hi, ↓reduceIte,
        runSlots_bind, runSlots_liftMultiHComPairs, PMF.bind_map]
      refine (congrArg (PMF.bind _) (funext (fun y => ?_ :
          ∀ y : (MultiHComNetR × MultiHComHybridWordState n) × PairBanks n, _ =
            PMF.pure ((MultiHComNetR.ack, ⟨st.party, ((y.1.2.pub.get key).elim s fun b =>
              emit κ (cap κ) key b s).view⟩), slots cap κ C ((y.1.2.pub.get key).elim s
                fun b => emit κ (cap κ) key b s).bc y.2)))).trans
          ((PMF.bind_pure_comp _ _).trans ?_)
      · dsimp only [Function.comp_apply]
        cases y.1.2.pub.get key with
        | none => exact runSlots_pure cap κ C _ _
        | some b =>
          refine (runSlots_bind cap κ C _ _ _).trans ?_
          rw [runSlots_broadcast cap κ C hi, PMF.pure_bind]
          exact runSlots_pure cap κ C _ _
      · rw [← hD, PMF.map_comp]
        rfl
    · rw [hrun] at hy
      obtain ⟨⟨o, hm'⟩, hz, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      obtain ⟨hs, he⟩ := hsupp _ hz
      cases o with
      | some b => exact h.emit hi hs he
      | none => exact h.decline hi hs he

/-- `StepAgrees` for polling a broadcast session. -/
private theorem stepAgrees_recv {st : MultiHComHybridWordState n}
    (h : RelayInv cap κ C s st.pub hm) (i : Fin n) (key : MultiHComBCKey n) :
    StepAgrees cap κ C s st hm (.recv i key) := by
  by_cases hc : i ∉ C ∧ key.valid κ (cap κ) = true
  · refine stepAgrees_of_pure (h.receive i key) ?_ (by simp only [relayOuter, ite_eq_left hc])
    simp only [multiHComBCNetHandle, ite_eq_left hc, runSlots_bind,
      runSlots_broadcast cap κ C hc.1, PMF.pure_bind, receive]
    cases multiHComBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 <;>
      exact runSlots_pure cap κ C _ _
  · exact stepAgrees_of_pure h
      (by simp only [multiHComBCNetHandle, ite_eq_right hc, runSlots_pure])
      (by simp only [relayOuter, ite_eq_right hc])

/-- `StepAgrees` holds for every scheduling query. -/
theorem stepAgrees {st : MultiHComHybridWordState n} (h : RelayInv cap κ C s st.pub hm)
    (q : MultiHComBCNetQ n) : StepAgrees cap κ C s st hm q := by
  cases q with
  | step q =>
    cases hq : q.bcKey with
    | none => exact stepAgrees_private h hq
    | some key => exact stepAgrees_broadcast h hq
  | recv i key => exact stepAgrees_recv h i key

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
