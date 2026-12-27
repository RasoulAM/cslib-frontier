/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.AgreedBit
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayHandler

/-!
# Relay Invariant and Honest Broadcast Steps

The invariant `RelayInv` ties the relay's state (its own `fMultiBCWord` instance, the parties'
transcript views, and its delivery log) to the state of the shared-transcript protocol it attacks
(#1212), and `exists_establish` shows that an honest party's decision to broadcast a message is the
same random variable in both worlds: `MultiHComProtocolWord.netHandleWord` run on the party's view
and `relayEstablish` run against the shared-transcript protocol.

The central point is that the shared transcript may lag behind broadcast for corrupted parties but
never contradicts it: `RelayInv.shared` says every challenge and response it holds is the bit agreed
on in the corresponding broadcast session, and `RelayInv.honest` says it already holds every message
broadcast by an honest party.

`Established` relates the shared transcripts before and after such a decision, and `Agrees` is the
equality of the two worlds for every message kind.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBCRelay

open Cslib.Probability MultiHComProtocolWord MultiHComBroadcast

/-! ### Delivery log -/

/-- The log lists exactly the deliveries and aborts recorded in the pairwise banks. -/
@[expose] def LogInv {n : ℕ} (log : List ((Fin n × Fin n) × HComBackdoor)) (hm : PairBanks n) :
    Prop :=
  ∀ e role,
    (∀ id, log.contains (pairLink e role, .deliverCommit id) =
      ((hm e).bank role).comDelivered.contains id) ∧
    (∀ ids, log.contains (pairLink e role, .deliverOpen ids) =
      ((hm e).bank role).openDelivered.contains ids) ∧
    log.contains (pairLink e role, .abort) = ((hm e).bank role).aborted

/-- `LogInv` depends on the pairwise banks only through their delivery records and abort flags. -/
theorem LogInv.of_sameDeliveries {n : ℕ} {log : List ((Fin n × Fin n) × HComBackdoor)}
    {hm hm' : PairBanks n} (h : LogInv log hm) (hs : SameDeliveries hm hm') : LogInv log hm' := by
  intro e role
  obtain ⟨h1, h2, h3⟩ := h e role
  obtain ⟨s1, s2, s3⟩ := hs e role
  exact ⟨fun id => s1 ▸ h1 id, fun ids => s2 ▸ h2 ids, s3 ▸ h3⟩

private theorem pairLink_findPair {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairLink (findPair i j hne) (1 - pairRoleOf i j) = (i, j) := by
  have hr : 1 - (1 - pairRoleOf i j) = pairRoleOf i j := by
    generalize pairRoleOf i j = r
    fin_cases r <;> rfl
  exact Prod.ext ((congrArg _ hr).trans (pairEmb_findPair_self hne)) (pairEmb_findPair_other hne)

private theorem received_eq {n κ : ℕ} {log : List ((Fin n × Fin n) × HComBackdoor)}
    {hm : PairBanks n} (h : LogInv log hm) (vk : VerKey n) (hne : vk.verifier ≠ vk.check.sender) :
    received κ log vk = receivedAt κ hm vk hne := by
  have hl := (h (findPair vk.verifier vk.check.sender hne)
    (1 - pairRoleOf vk.verifier vk.check.sender)).1
  rw [pairLink_findPair hne] at hl
  dsimp only [received, receivedAt]
  rw [hl, hl]

private theorem contains_deliverOpen {n : ℕ} {log : List ((Fin n × Fin n) × HComBackdoor)}
    {hm : PairBanks n} (h : LogInv log hm) {i j : Fin n} (hne : i ≠ j) (ids : List ℕ) :
    log.contains ((i, j), .deliverOpen ids) =
      ((hm (findPair i j hne)).bank (1 - pairRoleOf i j)).openDelivered.contains ids := by
  have hl := (h (findPair i j hne) (1 - pairRoleOf i j)).2.1
  rw [pairLink_findPair hne] at hl
  exact hl ids

/-! ### The invariant -/

/-- Whether a message carries an arbitrary bit rather than a fixed confirmation. -/
@[expose] def carriesBit {n : ℕ} : MultiHComBCKey n → Prop
  | .challenge _ | .response _ => True
  | .ackMask _ | .pubVer _ => False

/-- Relation between the relay state `s`, the shared transcript `pub`, and the pairwise banks `hm`
of the protocol it attacks. -/
structure RelayInv {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (s : MultiHComBCRelayState n)
    (pub : MultiHComPubWordState n) (hm : PairBanks n) : Prop where
  /-- The relay's broadcast instance is well formed. -/
  bc : BroadcastInv C (multiHComBCCap n cap κ) s.bc
  /-- The log agrees with the banks. -/
  log : LogInv s.log hm
  /-- Honest views only hold valid messages agreed on in broadcast. -/
  view : ∀ i ∉ C, ∀ key b, (s.view i).get key = some b →
    key.valid κ (cap κ) = true ∧ agreedBit C κ s.bc key = some b
  /-- Honest views hold a challenge only after all acknowledgements of its round. -/
  order : ∀ i ∉ C, ∀ ck b, (s.view i).get (.challenge ck) = some b →
    (s.view i).allAckMask ck = true
  /-- The shared transcript holds every message broadcast by an honest party. -/
  honest : ∀ key : MultiHComBCKey n, key.valid κ (cap κ) = true → key.sender ∉ C → ∀ b,
    agreedBit C κ s.bc key = some b → pub.get key = some b
  /-- Challenges and responses in the shared transcript are agreed on in broadcast, and an honest
  sender has recorded its own. -/
  shared : ∀ key b, carriesBit key → pub.get key = some b →
    agreedBit C κ s.bc key = some b ∧ (key.sender ∉ C → (s.view key.sender).get key = some b)
  /-- Once an honest verifier confirms a round, the shared transcript holds all corrupted parties'
  verifier messages of that round. -/
  peers : ∀ vk : VerKey n, MultiHComBCKey.valid κ (cap κ) (.pubVer vk) = true → vk.verifier ∉ C →
    agreedBit C κ s.bc (.pubVer vk) = some true → ∀ j ∈ C, j ≠ vk.check.sender →
      pub.get (.ackMask ⟨j, vk.check⟩) = some true ∧ pub.get (.pubVer ⟨j, vk.check⟩) = some true

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : MultiHComBCRelayState n}
  {pub : MultiHComPubWordState n} {hm : PairBanks n}

/-- An honest sender's message seen by any honest party is in the shared transcript. -/
theorem RelayInv.view_shared (h : RelayInv cap κ C s pub hm) {i : Fin n} (hi : i ∉ C)
    {key : MultiHComBCKey n} (hs : key.sender ∉ C) {b : Bool} (hv : (s.view i).get key = some b) :
    pub.get key = some b :=
  let ⟨hval, ha⟩ := h.view i hi key b hv
  h.honest key hval hs b ha

/-- A bit seen by an honest party is never contradicted by the shared transcript. -/
private theorem RelayInv.shared_eq (h : RelayInv cap κ C s pub hm) {i : Fin n} (hi : i ∉ C)
    {key : MultiHComBCKey n} (hk : carriesBit key) {b b' : Bool}
    (hv : (s.view i).get key = some b) (hp : pub.get key = some b') : b' = b :=
  Option.some.inj ((h.shared key b' hk hp).1.symm.trans (h.view i hi key b hv).2)

/-! ### Writing corrupted parties' messages into the shared transcript -/

private theorem get_flag {n : ℕ} {pub : MultiHComPubWordState n} {key : MultiHComBCKey n} {b : Bool}
    (hk : ¬ carriesBit key) (h : pub.get key = some b) : b = true := by
  cases key <;> simp only [carriesBit, not_true_eq_false] at hk <;>
    simp only [MultiHComPubWordState.get] at h <;> split_ifs at h <;> exact (Option.some.inj h).symm

private theorem ready_mono {pub pub' : MultiHComPubWordState n}
    (h : ∀ k b, pub.get k = some b → pub'.get k = some b) {key : MultiHComBCKey n}
    (hr : pub.ready key = true) : pub'.ready key = true := by
  have hs : ∀ k, (pub.get k).isSome = true → (pub'.get k).isSome = true := fun k hk => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hk
    exact Option.isSome_iff_exists.mpr ⟨b, h k b hb⟩
  cases key with
  | ackMask _ => rfl
  | challenge ck =>
    exact MultiHComPubWordState.allAckMask_iff.mpr fun j hj =>
      h _ _ (MultiHComPubWordState.allAckMask_iff.mp hr j hj)
  | response ck => exact hs (.challenge ck) hr
  | pubVer vk =>
    simp only [MultiHComPubWordState.ready, Bool.and_eq_true] at hr ⊢
    exact ⟨hs (.challenge vk.check) hr.1, hs (.response vk.check) hr.2⟩

/-- Shared transcript after recording the confirmation `g j` of every corrupted party `j ∈ xs`. -/
private def syncPub (κ c : ℕ) (C : Finset (Fin n)) (g : Fin n → MultiHComBCKey n)
    (xs : List (Fin n)) (pub : MultiHComPubWordState n) : MultiHComPubWordState n :=
  xs.foldl (fun pub j => if j ∈ C then pub.record κ c (g j) true else pub) pub

private theorem syncPub_of_some {c : ℕ} {g : Fin n → MultiHComBCKey n} (xs : List (Fin n))
    {pub : MultiHComPubWordState n} {k : MultiHComBCKey n} {b : Bool} (h : pub.get k = some b) :
    (syncPub κ c C g xs pub).get k = some b := by
  induction xs generalizing pub with
  | nil => exact h
  | cons j xs ih =>
    refine ih ?_
    dsimp only
    split_ifs
    · exact MultiHComPubWordState.get_record_of_some h
    · exact h

private theorem syncPub_carriesBit {c : ℕ} {g : Fin n → MultiHComBCKey n}
    (hg : ∀ j, ¬ carriesBit (g j)) (xs : List (Fin n)) {pub : MultiHComPubWordState n}
    {k : MultiHComBCKey n} (hk : carriesBit k) {b : Bool}
    (h : (syncPub κ c C g xs pub).get k = some b) : pub.get k = some b := by
  induction xs generalizing pub with
  | nil => exact h
  | cons j xs ih =>
    have h' := ih h
    dsimp only at h'
    split_ifs at h'
    · rcases MultiHComPubWordState.get_record_cases h' with h'' | ⟨he, _⟩
      · exact h''
      · exact absurd (he ▸ hk) (hg j)
    · exact h'

private theorem syncPub_self {c : ℕ} {g : Fin n → MultiHComBCKey n}
    (hg : ∀ j, ¬ carriesBit (g j)) {j : Fin n} (hj : j ∈ C) (hv : (g j).valid κ c = true)
    {pub : MultiHComPubWordState n} (hr : pub.ready (g j) = true) {xs : List (Fin n)}
    (hx : j ∈ xs) : (syncPub κ c C g xs pub).get (g j) = some true := by
  induction xs generalizing pub with
  | nil => cases hx
  | cons j' xs ih =>
    have hadm : (g j).admits true = true := by cases g j <;> rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · refine syncPub_of_some xs ?_
      dsimp only
      rw [ite_eq_left hj]
      exact MultiHComPubWordState.get_record_self hv hr hadm fun b' hb => get_flag (hg j) hb
    · refine ih (ready_mono (fun k b hb => ?_) hr) hx
      dsimp only
      split_ifs
      · exact MultiHComPubWordState.get_record_of_some hb
      · exact hb

private theorem runRelay_call_pure {α : Type} {q : MultiHComNetQ n}
    {st st' : MultiHComHybridWordState n} {r : MultiHComNetR}
    (h : runPairs cap κ C (netHandleWord κ (cap κ) C q st) hm = PMF.pure ((r, st'), hm))
    (k : MultiHComCompNetR → ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relayCall (.outer q) >>= k) (st, hm) =
      runRelay cap κ C (k (.inl r)) (st', hm) := by
  rw [runRelay_bind, runRelay_outer, h, PMF.pure_map, PMF.pure_bind]

private theorem runRelay_external {α : Type} {p : Fin n → MultiHComPartyWordState n}
    {key : MultiHComBCKey n} {b : Bool} (hb : key.admits b = true)
    (h : key.sender ∈ C ∨ (pub.get key).isSome = true)
    (k : ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relayCall (.outer (netQ key b)) >>= fun _ => k) (⟨p, pub⟩, hm) =
      runRelay cap κ C k (⟨p, pub.record κ (cap κ) key b⟩, hm) := by
  obtain ⟨r, hr⟩ := handle_external (κ := κ) (c := cap κ) (p := p) hb h
  exact runRelay_call_pure (by rw [hr, runPairs_pure]) _

private theorem runRelay_syncPeers {α : Type} {p : Fin n → MultiHComPartyWordState n}
    {g : Fin n → MultiHComBCKey n} (hg : ∀ j, (g j).sender = j ∧ (g j).admits true = true)
    (k : ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relaySyncPeers C (fun j => netQ (g j) true) >>= fun _ => k)
        (⟨p, pub⟩, hm) =
      runRelay cap κ C k (⟨p, syncPub κ (cap κ) C g (List.finRange n) pub⟩, hm) := by
  dsimp only [relaySyncPeers]
  generalize List.finRange n = xs
  induction xs generalizing pub with
  | nil =>
    simp only [List.foldlM_nil, pure_bind]
    rfl
  | cons j xs ih =>
    rw [List.foldlM_cons, bind_assoc]
    by_cases hj : j ∈ C
    · simp only [hj, ↓reduceIte, bind_assoc, pure_bind]
      refine (runRelay_external (hg j).2 (.inl ((hg j).1.symm ▸ hj)) _).trans (ih.trans ?_)
      simp only [syncPub, List.foldl_cons, hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte, pure_bind]
      refine ih.trans ?_
      simp only [syncPub, List.foldl_cons, hj, ↓reduceIte]

/-! ### Honest broadcast decisions -/

/-- What is known about the shared transcript `pub'` after the relay decided that the honest party
with view `v` sends `key` with bit `o` (or nothing, if `o = none`). -/
structure Established (κ c : ℕ) (C : Finset (Fin n)) (v pub : MultiHComPubWordState n)
    (key : MultiHComBCKey n) (o : Option Bool) (pub' : MultiHComPubWordState n) : Prop where
  /-- Nothing is lost. -/
  mono : ∀ k b, pub.get k = some b → pub'.get k = some b
  /-- New bits were seen by the acting party or are its own message. -/
  new : ∀ k b, carriesBit k → pub'.get k = some b →
    pub.get k = some b ∨ v.get k = some b ∨ (k = key ∧ o = some b)
  /-- The message sent is in the shared transcript, valid, and in order. -/
  own : ∀ b, o = some b → pub'.get key = some b ∧ key.valid κ c = true ∧
    (v.get key = some b ∨ (v.ready key = true ∧ key.admits b = true))
  /-- A confirmation comes with all corrupted parties' verifier messages. -/
  peers : ∀ vk, key = .pubVer vk → o = some true → ∀ j ∈ C, j ≠ vk.check.sender →
    pub'.get (.ackMask ⟨j, vk.check⟩) = some true ∧ pub'.get (.pubVer ⟨j, vk.check⟩) = some true

private theorem Established.none (κ c : ℕ) (C : Finset (Fin n)) (v pub : MultiHComPubWordState n)
    (key : MultiHComBCKey n) : Established κ c C v pub key none pub :=
  ⟨fun _ _ h => h, fun _ _ _ h => .inl h, fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

private theorem Established.insert_bit {c : ℕ} {v pub pub₀ : MultiHComPubWordState n}
    {key : MultiHComBCKey n} {b : Bool} (hk : carriesBit key)
    (hmono : ∀ k b', pub.get k = some b' → pub₀.get k = some b')
    (hnew : ∀ k b', carriesBit k → pub₀.get k = some b' →
      pub.get k = some b' ∨ v.get k = some b')
    (hnone : pub₀.get key = Option.none) (hv : key.valid κ c = true)
    (hr : v.ready key = true) (ha : key.admits b = true) :
    Established κ c C v pub key (some b) (pub₀.insert key b) := by
  refine ⟨fun k b' h => ?_, fun k b' hc h => ?_, fun b' hb' => ?_,
    fun vk hvk => False.elim ((congrArg carriesBit hvk).mp hk)⟩
  · refine (MultiHComPubWordState.get_insert ha pub₀ k).trans ?_
    split_ifs with he
    · cases hnone.symm.trans (he ▸ hmono _ _ h)
    · exact hmono _ _ h
  · have hk' := (MultiHComPubWordState.get_insert ha pub₀ k).symm.trans h
    split_ifs at hk' with he
    · exact .inr (.inr ⟨he, hk'⟩)
    · exact (hnew _ _ hc hk').imp_right .inl
  · obtain rfl := Option.some.inj hb'
    exact ⟨MultiHComPubWordState.get_insert_self ha _, hv, .inr ⟨hr, ha⟩⟩

private theorem Established.record_flag {c : ℕ} {v pub pub₀ : MultiHComPubWordState n}
    {key : MultiHComBCKey n} (hc : ¬ carriesBit key) (hval : key.valid κ c = true)
    (hmono : ∀ k b, pub.get k = some b → pub₀.get k = some b)
    (hnew : ∀ k b, carriesBit k → pub₀.get k = some b → pub.get k = some b ∨ v.get k = some b)
    (hr₀ : pub₀.ready key = true) (hr : v.ready key = true) (had : key.admits true = true)
    (hpeers : ∀ vk, key = .pubVer vk → ∀ j ∈ C, j ≠ vk.check.sender →
      pub₀.get (.ackMask ⟨j, vk.check⟩) = some true ∧
      pub₀.get (.pubVer ⟨j, vk.check⟩) = some true) :
    Established κ c C v pub key (some true) (pub₀.record κ c key true) := by
  refine ⟨fun _ _ hk => MultiHComPubWordState.get_record_of_some (hmono _ _ hk),
    fun k b hc' hk => ?_, fun b hb => ?_, fun vk hk _ j hC hj => ?_⟩
  · rcases MultiHComPubWordState.get_record_cases hk with hk | ⟨rfl, _⟩
    · exact (hnew k b hc' hk).imp_right .inl
    · exact absurd hc' hc
  · obtain rfl := Option.some.inj hb
    exact ⟨MultiHComPubWordState.get_record_self hval hr₀ had fun b' hb' => get_flag hc hb',
      hval, .inr ⟨hr, had⟩⟩
  · exact (hpeers vk hk j hC hj).imp MultiHComPubWordState.get_record_of_some
      MultiHComPubWordState.get_record_of_some

/-- The two worlds agree on an honest broadcast decision for `key`: `D` is the joint distribution of
the bit sent and the resulting pairwise banks, both for the handler run on the party's view and for
the relay. -/
@[expose] def Agrees (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (s : MultiHComBCRelayState n)
    (p : Fin n → MultiHComPartyWordState n) (pub : MultiHComPubWordState n) (hm : PairBanks n)
    (key : MultiHComBCKey n) (b : Bool) : Prop :=
  ∃ (D : PMF (Option Bool × PairBanks n)) (pub' : Option Bool → MultiHComPubWordState n),
    (runPairs cap κ C (netHandleWord κ (cap κ) C (netQ key b) ⟨p, s.view key.sender⟩) hm).map
        (fun ((_, st'), hm') => (st'.pub.get key, hm')) = D ∧
      runRelay cap κ C (relayEstablish κ (cap κ) C key (s.view key.sender) s.log) (⟨p, pub⟩, hm) =
        D.map (fun y => (y.1, (⟨p, pub' y.1⟩, y.2))) ∧
      ∀ y ∈ D.support, SameDeliveries hm y.2 ∧
        Established κ (cap κ) C (s.view key.sender) pub key y.1 (pub' y.1)

private theorem sameDeliveries_refl (hm : PairBanks n) : SameDeliveries hm hm :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

variable {p : Fin n → MultiHComPartyWordState n}

private theorem map_eq_self {α : Type} {P : PMF α} {f : α → α} (h : ∀ a, f a = a) :
    P.map f = P := by
  rw [show f = _root_.id from funext h, PMF.map_id]

private theorem get_none_of_shared (h : RelayInv cap κ C s pub hm) {key : MultiHComBCKey n}
    (hc : carriesBit key) (hi : key.sender ∉ C) (hg : (s.view key.sender).get key = none)
    {pub₀ : MultiHComPubWordState n} (hsub : ∀ b, pub₀.get key = some b → pub.get key = some b) :
    pub₀.get key = none := by
  by_contra hn
  obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hn
  cases hg.symm.trans ((h.shared key b' hc (hsub b' hb')).2 hi)

private theorem Agrees.of_flag {key : MultiHComBCKey n} {b : Bool} (flag : Bool)
    {pub₀ : MultiHComPubWordState n} (had : key.admits true = true)
    (hg : (s.view key.sender).get key = none)
    (h1 : runPairs cap κ C (netHandleWord κ (cap κ) C (netQ key b) ⟨p, s.view key.sender⟩) hm =
      PMF.pure ((.ack, ⟨p,
        if flag then (s.view key.sender).insert key true else s.view key.sender⟩), hm))
    (h2 : runRelay cap κ C (relayEstablish κ (cap κ) C key (s.view key.sender) s.log)
        (⟨p, pub⟩, hm) =
      if flag then PMF.pure (some true, (⟨p, pub₀.record κ (cap κ) key true⟩, hm))
      else PMF.pure (none, (⟨p, pub⟩, hm)))
    (he : Established κ (cap κ) C (s.view key.sender) pub key (some true)
      (pub₀.record κ (cap κ) key true)) :
    Agrees cap κ C s p pub hm key b := by
  refine ⟨PMF.pure (if flag then some true else none, hm),
    fun o => o.elim pub fun _ => pub₀.record κ (cap κ) key true, ?_, ?_, fun y hy => ?_⟩
  · refine (congrArg (PMF.map _) h1).trans ((PMF.pure_map _ _).trans (congrArg PMF.pure
      (Prod.ext ?_ rfl)))
    dsimp only
    split_ifs
    · exact MultiHComPubWordState.get_insert_self had _
    · exact hg
  · rw [PMF.pure_map, h2]
    split_ifs <;> rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    refine ⟨sameDeliveries_refl hm, ?_⟩
    dsimp only
    split_ifs
    · exact he
    · exact .none ..

private theorem agrees_repeat (h : RelayInv cap κ C s pub hm) {key : MultiHComBCKey n}
    (hi : key.sender ∉ C) {b b₀ : Bool} (hb : key.admits b = true)
    (hg : (s.view key.sender).get key = some b₀) : Agrees cap κ C s p pub hm key b := by
  obtain ⟨hval, ha⟩ := h.view _ hi key b₀ hg
  have hp := h.view_shared hi hi hg
  obtain ⟨r, hr⟩ := handle_external (κ := κ) (c := cap κ) (C := C) (p := p)
    (pub := s.view key.sender) hb (.inr (Option.isSome_iff_exists.mpr ⟨b₀, hg⟩))
  refine ⟨PMF.pure (some b₀, hm), fun _ => pub, ?_, ?_, fun y hy => ?_⟩
  · rw [hr, runPairs_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext (MultiHComPubWordState.get_record_of_some hg) rfl)
  · dsimp only [relayEstablish]
    rw [hg, PMF.pure_map]
    exact runRelay_pure cap κ C _ _
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    refine ⟨sameDeliveries_refl hm, fun _ _ h => h, fun _ _ _ h => .inl h, fun b hbb => ?_,
      fun vk hk ho => ?_⟩
    · obtain rfl := Option.some.inj hbb
      exact ⟨hp, hval, .inl hg⟩
    · subst hk
      obtain rfl := Option.some.inj ho
      exact h.peers vk hval hi ha

private theorem agrees_idle {key : MultiHComBCKey n} (b : Bool)
    (hg : (s.view key.sender).get key = none)
    (hr : (key.valid κ (cap κ) && (s.view key.sender).ready key) = false) :
    Agrees cap κ C s p pub hm key b := by
  obtain ⟨r, hh⟩ := handle_idle (κ := κ) (c := cap κ) (C := C) (p := p)
    (pub := s.view key.sender) b hr
  refine ⟨PMF.pure (none, hm), fun _ => pub, ?_, ?_, fun y hy => ?_⟩
  · rw [hh, runPairs_pure, PMF.pure_map]
    exact congrArg PMF.pure (Prod.ext hg rfl)
  · dsimp only [relayEstablish]
    rw [hg, PMF.pure_map]
    simp only [hr, Bool.false_eq_true, ↓reduceIte]
    exact runRelay_pure cap κ C _ _
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨sameDeliveries_refl hm, .none ..⟩

/-- `Agrees` for an acknowledgement not yet sent. Only `LogInv` is required. -/
private theorem agrees_ackMask (h : LogInv s.log hm) {vk : VerKey n}
    (hi : vk.verifier ∉ C) (hg : (s.view vk.verifier).get (.ackMask vk) = none)
    (hv : MultiHComBCKey.valid κ (cap κ) (.ackMask vk) = true) (b : Bool) :
    Agrees cap κ C s p pub hm (.ackMask vk) b := by
  have hck := MultiHComBCKey.check_valid hv
  have hne : vk.verifier ≠ vk.check.sender := of_decide_eq_true ((Bool.and_eq_true _ _ ▸ hv).2)
  refine Agrees.of_flag (receivedAt κ hm vk hne) (pub₀ := pub) rfl hg
    (runPairs_ackMask cap hi hne hck hg hm) ?_ (.record_flag (fun c => c) hv (fun _ _ h => h)
      (fun _ _ _ h => .inl h) rfl rfl rfl fun _ hk => (nomatch hk))
  dsimp only [relayEstablish, MultiHComBCKey.sender]
  rw [hg]
  simp only [hv, MultiHComPubWordState.ready, Bool.and_self, ↓reduceIte, received_eq h vk hne]
  split_ifs with hr
  · have hcall : runPairs cap κ C (netHandleWord κ (cap κ) C (.ackMask vk) ⟨p, pub⟩) hm =
        PMF.pure ((.ack, ⟨p, pub.record κ (cap κ) (.ackMask vk) true⟩), hm) := by
      cases hp : pub.get (.ackMask vk) with
      | some b' =>
        rw [runPairs_repeat_ackMask cap hp]
        simp [MultiHComPubWordState.record, hp]
      | none =>
        rw [runPairs_ackMask cap hi hne hck hp hm]
        simp [MultiHComPubWordState.record, hp, hr, hv, MultiHComPubWordState.ready,
          MultiHComBCKey.admits]
    exact (runRelay_call_pure hcall _).trans (runRelay_pure cap κ C _ _)
  · exact runRelay_pure cap κ C _ _

/-- Acknowledgement keys of round `ck`. -/
private def ackKeys (ck : CheckKey n) (j : Fin n) : MultiHComBCKey n := .ackMask ⟨j, ck⟩

/-- Confirmation keys of round `ck`. -/
private def verKeys (ck : CheckKey n) (j : Fin n) : MultiHComBCKey n := .pubVer ⟨j, ck⟩

/-- Shared transcript after recording all corrupted acknowledgements of round `ck`. -/
private def ackPub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (pub : MultiHComPubWordState n) : MultiHComPubWordState n :=
  syncPub κ (cap κ) C (ackKeys ck) (List.finRange n) pub

private theorem valid_flag {ck : CheckKey n} (hv : ck.valid κ (cap κ) = true) {j : Fin n}
    (hj : j ≠ ck.sender) : (ackKeys ck j).valid κ (cap κ) = true ∧
      (verKeys ck j).valid κ (cap κ) = true := by
  simp [ackKeys, verKeys, MultiHComBCKey.valid, MultiHComBCKey.check, hv, hj]

private theorem ackPub_self {ck : CheckKey n} (hv : ck.valid κ (cap κ) = true) {j : Fin n}
    (hC : j ∈ C) (hj : j ≠ ck.sender) :
    (ackPub cap κ C ck pub).get (.ackMask ⟨j, ck⟩) = some true :=
  syncPub_self (g := ackKeys ck) (fun _ hc => hc) hC (valid_flag hv hj).1 rfl (List.mem_finRange j)

private theorem ackPub_allAckMask (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    (hv : ck.valid κ (cap κ) = true) {i : Fin n} (hi : i ∉ C)
    (ha : (s.view i).allAckMask ck = true) : (ackPub cap κ C ck pub).allAckMask ck = true := by
  refine MultiHComPubWordState.allAckMask_iff.mpr fun j hj => ?_
  by_cases hC : j ∈ C
  · exact ackPub_self hv hC hj
  · exact syncPub_of_some _ (h.view_shared hi (key := .ackMask ⟨j, ck⟩) hC
      (MultiHComPubWordState.allAckMask_iff.mp ha j hj))

/-- `Agrees` for a challenge not yet sent: both worlds sample it uniformly. -/
private theorem agrees_challenge (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    (hi : ck.challenger ∉ C) (hg : (s.view ck.challenger).get (.challenge ck) = none)
    (hr : (MultiHComBCKey.valid κ (cap κ) (.challenge ck) &&
      (s.view ck.challenger).ready (.challenge ck)) = true) (b : Bool) :
    Agrees cap κ C s p pub hm (.challenge ck) b := by
  have hv' : MultiHComBCKey.valid κ (cap κ) (.challenge ck) = true := (Bool.and_eq_true _ _ ▸ hr).1
  let pub₁ := ackPub cap κ C ck pub
  have hready : pub₁.ready (.challenge ck) = true :=
    ackPub_allAckMask h (MultiHComBCKey.check_valid hv') hi ((Bool.and_eq_true _ _ ▸ hr).2)
  have hnone := get_none_of_shared h (key := .challenge ck) trivial hi hg (pub₀ := pub₁)
    fun _ hb' => syncPub_carriesBit (g := ackKeys ck) (fun _ hc => hc) _ (k := .challenge ck)
      trivial hb'
  refine ⟨unifBool.eval.map fun ch => (some ch, hm),
    fun o => o.elim pub₁ fun ch => pub₁.insert (.challenge ck) ch, ?_, ?_, fun y hy => ?_⟩
  · dsimp only [netQ, MultiHComBCKey.sender]
    rw [handle_challenge hi b hg hr, runPairs_map, runPairs_sample, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ch => Prod.ext ?_ rfl)
    exact MultiHComPubWordState.get_insert_self (key := .challenge ck) (b := ch) rfl _
  · dsimp only [relayEstablish, MultiHComBCKey.sender]
    rw [hg]
    simp only [hr, ↓reduceIte]
    refine (runRelay_syncPeers (g := ackKeys ck) (fun _ => ⟨rfl, rfl⟩) _).trans ?_
    rw [runRelay_map, runRelay_outer]
    have hh := handle_challenge (κ := κ) (c := cap κ) (p := p) (pub := pub₁) hi false hnone
      (Bool.and_eq_true_iff.mpr ⟨hv', hready⟩)
    refine (congrArg (fun m => PMF.map _ (PMF.map _ (runPairs cap κ C m hm))) hh).trans ?_
    rw [runPairs_map, runPairs_sample]
    simp only [PMF.map_comp]
    rfl
  · obtain ⟨ch, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨sameDeliveries_refl hm, .insert_bit trivial (fun _ _ => syncPub_of_some _)
      (fun _ _ hc hk => .inl (syncPub_carriesBit (g := ackKeys ck) (fun _ hc => hc) _ hc hk))
      hnone hv' (Bool.and_eq_true _ _ ▸ hr).2 rfl⟩

/-- Shared transcript after additionally recording the challenge `ch` of round `ck`. -/
private def chalPub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (ck : CheckKey n) (ch : Bool)
    (pub : MultiHComPubWordState n) : MultiHComPubWordState n :=
  (ackPub cap κ C ck pub).record κ (cap κ) (.challenge ck) ch

private theorem chalPub_of_some {ck : CheckKey n} {ch : Bool} {k : MultiHComBCKey n} {b : Bool}
    (hk : pub.get k = some b) : (chalPub cap κ C ck ch pub).get k = some b :=
  MultiHComPubWordState.get_record_of_some (syncPub_of_some _ hk)

private theorem chalPub_cases {ck : CheckKey n} {ch : Bool} {k : MultiHComBCKey n}
    (hc : carriesBit k) {b : Bool} (hk : (chalPub cap κ C ck ch pub).get k = some b) :
    pub.get k = some b ∨ (k = .challenge ck ∧ b = ch) := by
  rcases MultiHComPubWordState.get_record_cases hk with hk | ⟨he, hb, _⟩
  · exact .inl (syncPub_carriesBit (g := ackKeys ck) (fun _ hc => hc) _ hc hk)
  · exact .inr ⟨he, hb⟩

private theorem chalPub_challenge (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    {i : Fin n} (hi : i ∉ C) {ch : Bool} (hch : (s.view i).get (.challenge ck) = some ch) :
    (chalPub cap κ C ck ch pub).get (.challenge ck) = some ch := by
  have hv' := (h.view i hi _ _ hch).1
  refine MultiHComPubWordState.get_record_self hv'
    (ackPub_allAckMask h (MultiHComBCKey.check_valid hv') hi (h.order i hi ck ch hch)) rfl
    fun b' hb' => ?_
  exact h.shared_eq (key := .challenge ck) hi trivial hch
    (syncPub_carriesBit (g := ackKeys ck) (fun _ hc => hc) _ (k := .challenge ck) trivial hb')

private theorem runRelay_chalPub {α : Type} (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    {i : Fin n} (hi : i ∉ C) {ch : Bool} (hch : (s.view i).get (.challenge ck) = some ch)
    (k : ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relaySyncPeers C (fun j => .ackMask ⟨j, ck⟩) >>= fun _ =>
        relayCall (.outer (.sampleChallenge ck ch)) >>= fun _ => k) (⟨p, pub⟩, hm) =
      runRelay cap κ C k (⟨p, chalPub cap κ C ck ch pub⟩, hm) := by
  refine (runRelay_syncPeers (g := ackKeys ck) (fun _ => ⟨rfl, rfl⟩) _).trans ?_
  refine runRelay_external (key := .challenge ck) (b := ch) rfl ?_ k
  by_cases hC : ck.challenger ∈ C
  · exact .inl hC
  · refine .inr ?_
    rw [syncPub_of_some (g := ackKeys ck) _ (h.view_shared hi (key := .challenge ck) hC hch)]
    rfl

/-- `Agrees` for a response not yet sent. -/
private theorem agrees_response (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    (hi : ck.sender ∉ C) (hg : (s.view ck.sender).get (.response ck) = none)
    (hr : (MultiHComBCKey.valid κ (cap κ) (.response ck) &&
      (s.view ck.sender).ready (.response ck)) = true) (b : Bool) :
    Agrees cap κ C s p pub hm (.response ck) b := by
  have hv' : MultiHComBCKey.valid κ (cap κ) (.response ck) = true := (Bool.and_eq_true _ _ ▸ hr).1
  have hv := MultiHComBCKey.check_valid hv'
  have hready := (Bool.and_eq_true _ _ ▸ hr).2
  obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp hready
  have hch' : (s.view ck.sender).get (.challenge ck) = some ch := hch
  let pub₂ := chalPub cap κ C ck ch pub
  have hnone := get_none_of_shared h (key := .response ck) trivial hi hg (pub₀ := pub₂)
    fun _ hb => (chalPub_cases (k := .response ck) trivial hb).resolve_right fun he =>
      nomatch he.1
  refine ⟨runPairs cap κ C (respondProg κ p ck ch) hm,
    fun o => o.elim pub₂ fun z => pub₂.insert (.response ck) z, ?_, ?_, fun y hy => ?_⟩
  · dsimp only [netQ, MultiHComBCKey.sender]
    rw [handle_response hi b hv hg hch', runPairs_map, PMF.map_comp]
    refine map_eq_self fun y => Prod.ext ?_ rfl
    rcases y with ⟨_ | z, _⟩
    · exact hg
    · exact MultiHComPubWordState.get_insert_self (key := .response ck) (b := z) rfl _
  · dsimp only [relayEstablish, MultiHComBCKey.sender]
    rw [hg]
    simp only [hr, ↓reduceIte, hch, Option.getD_some]
    refine (runRelay_chalPub h hi hch' _).trans ?_
    rw [runRelay_map, runRelay_outer]
    have hh := handle_response (κ := κ) (c := cap κ) (p := p) (pub := pub₂) hi false hv hnone
      (chalPub_challenge h hi hch')
    refine (congrArg (fun m => PMF.map _ (PMF.map _ (runPairs cap κ C m hm))) hh).trans ?_
    rw [runPairs_map]
    simp only [PMF.map_comp]
    rfl
  · refine ⟨sameDeliveries_of_mem_support cap κ C _ hm hy, ?_⟩
    rcases y with ⟨_ | z, _⟩
    · refine ⟨fun _ _ => chalPub_of_some, fun k b' hc hk => ?_, fun _ hb => (nomatch hb),
        fun _ hk => (nomatch hk)⟩
      exact (chalPub_cases hc hk).imp_right fun ⟨he, hb⟩ => .inl (he ▸ hb ▸ hch')
    · exact .insert_bit trivial (fun _ _ => chalPub_of_some)
        (fun _ _ hc hk => (chalPub_cases hc hk).imp_right fun ⟨he, hb⟩ => he ▸ hb ▸ hch')
        hnone hv' hready rfl

/-- A read-only backdoor query of the relay returns its reply and changes nothing. -/
theorem runRelay_probe {α : Type} {st : MultiHComHybridWordState n} (e : Fin (pairCount n))
    (role : Fin 2) {cmd : HComBackdoor} (hro : ∀ bk : HComWordState, (bk.stepBackdoor cmd).2 = bk)
    (k : MultiHComCompNetR → ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relayCall (.sub e (.inr ⟨role, cmd⟩)) >>= k) (st, hm) =
      runRelay cap κ C (k (.inr (.inr (((hm e).bank role).stepBackdoor cmd).1))) (st, hm) := by
  have hst : (pairStep C e (.inr ⟨role, cmd⟩) (hm e)) =
      (.inr (((hm e).bank role).stepBackdoor cmd).1, hm e) := by
    refine Prod.ext rfl ?_
    change (hm e).setBank role (((hm e).bank role).stepBackdoor cmd).2 = hm e
    rw [hro, HCom2WordState.setBank_self]
  rw [runRelay_bind, runRelay_sub, hst, PMF.pure_bind, Function.update_eq_self]

/-- Shared transcript after recording a round completely: corrupted acknowledgements, challenge,
response, and corrupted confirmations. -/
private def roundPub (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (ck : CheckKey n) (ch z : Bool)
    (pub : MultiHComPubWordState n) : MultiHComPubWordState n :=
  syncPub κ (cap κ) C (verKeys ck) (List.finRange n)
    ((chalPub cap κ C ck ch pub).record κ (cap κ) (.response ck) z)

private theorem roundPub_of_some {ck : CheckKey n} {ch z : Bool} {k : MultiHComBCKey n} {b : Bool}
    (hk : (chalPub cap κ C ck ch pub).get k = some b) :
    (roundPub cap κ C ck ch z pub).get k = some b :=
  syncPub_of_some _ (MultiHComPubWordState.get_record_of_some hk)

private theorem roundPub_cases {ck : CheckKey n} {ch z : Bool} {k : MultiHComBCKey n}
    (hc : carriesBit k) {b : Bool} (hk : (roundPub cap κ C ck ch z pub).get k = some b) :
    pub.get k = some b ∨ (k = .challenge ck ∧ b = ch) ∨ (k = .response ck ∧ b = z) := by
  have hk' := syncPub_carriesBit (g := verKeys ck) (fun _ hc => hc) _ hc hk
  rcases MultiHComPubWordState.get_record_cases hk' with hk' | ⟨he, hb, _⟩
  · exact (chalPub_cases hc hk').imp_right .inl
  · exact .inr (.inr ⟨he, hb⟩)

private theorem record_response (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    {i : Fin n} (hi : i ∉ C) {ch z : Bool}
    (hch : (s.view i).get (.challenge ck) = some ch)
    (hz : (s.view i).get (.response ck) = some z) :
    ((chalPub cap κ C ck ch pub).record κ (cap κ) (.response ck) z).get (.response ck) =
      some z := by
  refine MultiHComPubWordState.get_record_self (h.view i hi _ _ hz).1
    (Option.isSome_iff_exists.mpr ⟨ch, chalPub_challenge h hi hch⟩) rfl fun b' hb' => ?_
  rcases chalPub_cases (k := .response ck) trivial hb' with hp | ⟨he, _⟩
  · exact h.shared_eq (key := .response ck) hi trivial hz hp
  · cases he

private theorem ready_pubVer {v : MultiHComPubWordState n} {vk : VerKey n} {ch z : Bool}
    (hch : v.get (.challenge vk.check) = some ch) (hz : v.get (.response vk.check) = some z) :
    v.ready (.pubVer vk) = true :=
  Bool.and_eq_true_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨ch, hch⟩,
    Option.isSome_iff_exists.mpr ⟨z, hz⟩⟩

private theorem roundPub_peers (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    {i : Fin n} (hi : i ∉ C) {ch z : Bool}
    (hch : (s.view i).get (.challenge ck) = some ch)
    (hz : (s.view i).get (.response ck) = some z) {j : Fin n} (hC : j ∈ C)
    (hj : j ≠ ck.sender) :
    (roundPub cap κ C ck ch z pub).get (.ackMask ⟨j, ck⟩) = some true ∧
      (roundPub cap κ C ck ch z pub).get (.pubVer ⟨j, ck⟩) = some true := by
  have hv := MultiHComBCKey.check_valid (h.view i hi _ _ hch).1
  refine ⟨roundPub_of_some (MultiHComPubWordState.get_record_of_some (ackPub_self hv hC hj)),
    syncPub_self (g := verKeys ck) (fun _ hc => hc) hC (valid_flag hv hj).2 ?_
      (List.mem_finRange j)⟩
  exact ready_pubVer (vk := ⟨j, ck⟩)
    (MultiHComPubWordState.get_record_of_some (chalPub_challenge h hi hch))
    (record_response h hi hch hz)

private theorem runRelay_round {α : Type} (h : RelayInv cap κ C s pub hm) {ck : CheckKey n}
    {i : Fin n} (hi : i ∉ C) {ch z : Bool}
    (hch : (s.view i).get (.challenge ck) = some ch)
    (hz : (s.view i).get (.response ck) = some z) (k : ProbOracleComp (RelaySpec n) α) :
    runRelay cap κ C (relaySyncPeers C (fun j => .ackMask ⟨j, ck⟩) >>= fun _ =>
        relayCall (.outer (.sampleChallenge ck ch)) >>= fun _ =>
          relayCall (.outer (.respondCheck ck z)) >>= fun _ =>
            relaySyncPeers C (fun j => .verifyCheck ⟨j, ck⟩) >>= fun _ => k) (⟨p, pub⟩, hm) =
      runRelay cap κ C k (⟨p, roundPub cap κ C ck ch z pub⟩, hm) := by
  refine (runRelay_chalPub h hi hch _).trans ?_
  refine (runRelay_external (key := .response ck) (b := z) rfl ?_ _).trans ?_
  · by_cases hC : ck.sender ∈ C
    · exact .inl hC
    · refine .inr ?_
      rw [chalPub_of_some (h.view_shared hi (key := .response ck) hC hz)]
      rfl
  · exact runRelay_syncPeers (g := verKeys ck) (fun _ => ⟨rfl, rfl⟩) k

private theorem runPairs_confirm {vk : VerKey n} (hj : vk.verifier ∉ C)
    (hne : vk.verifier ≠ vk.check.sender)
    (hv : MultiHComBCKey.valid κ (cap κ) (.pubVer vk) = true) {ch z : Bool}
    (hch : pub.get (.challenge vk.check) = some ch) (hz : pub.get (.response vk.check) = some z)
    (ho : openedAt κ hm vk hne ch z = true) :
    runPairs cap κ C (netHandleWord κ (cap κ) C (.verifyCheck vk) ⟨p, pub⟩) hm =
      PMF.pure ((.ack, ⟨p, pub.record κ (cap κ) (.pubVer vk) true⟩), hm) := by
  cases hp : pub.get (.pubVer vk) with
  | some b' =>
    rw [runPairs_repeat_pubVer cap hp]
    simp [MultiHComPubWordState.record, hp]
  | none =>
    rw [runPairs_pubVer cap hj hne (MultiHComBCKey.check_valid hv) hp hch hz]
    dsimp only [MultiHComPubWordState.get] at hch hz
    simp [MultiHComPubWordState.record, hp, ho, hv, MultiHComPubWordState.ready,
      MultiHComBCKey.admits, hch, hz]

private theorem replySub_queryOpen (h : LogInv s.log hm) {vk : VerKey n}
    (hne : vk.verifier ≠ vk.check.sender) (ch z : Bool) :
    let ck := vk.check
    let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
    (s.log.contains ((vk.verifier, ck.sender), .deliverOpen ids) = true ∧
      replySub (.inr (.inr (((hm (findPair vk.verifier ck.sender hne)).bank
        (pairRoleOf ck.sender vk.verifier)).stepBackdoor (.queryOpen ids)).1)) =
          .inr (some (.openedLin ids z))) ↔ openedAt κ hm vk hne ch z = true := by
  intro ck ids
  rw [contains_deliverOpen h hne ids, pairRoleOf_comm hne]
  dsimp only [replySub, HComWordState.stepBackdoor, openedAt]
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  rcases Option.eq_none_or_eq_some (((hm (findPair vk.verifier vk.check.sender hne)).bank
    (1 - pairRoleOf vk.verifier vk.check.sender)).opened.lookup ids) with hl | ⟨v, hl⟩ <;>
    dsimp only [ck, ids] at hl ⊢ <;> rw [hl] <;> simp only [decide_eq_true_eq]
  · split_ifs <;> simp
  · simp

/-- `Agrees` for a confirmation not yet sent. -/
private theorem agrees_pubVer (h : RelayInv cap κ C s pub hm) {vk : VerKey n}
    (hi : vk.verifier ∉ C) (hg : (s.view vk.verifier).get (.pubVer vk) = none)
    (hr : (MultiHComBCKey.valid κ (cap κ) (.pubVer vk) &&
      (s.view vk.verifier).ready (.pubVer vk)) = true) (b : Bool) :
    Agrees cap κ C s p pub hm (.pubVer vk) b := by
  obtain ⟨hv, hready⟩ := Bool.and_eq_true _ _ ▸ hr
  have hne : vk.verifier ≠ vk.check.sender := of_decide_eq_true ((Bool.and_eq_true _ _ ▸ hv).2)
  simp only [MultiHComPubWordState.ready, Bool.and_eq_true, Option.isSome_iff_exists] at hready
  obtain ⟨⟨ch, hch⟩, ⟨z, hz⟩⟩ := hready
  let pub₄ := roundPub cap κ C vk.check ch z pub
  have h4c : pub₄.get (.challenge vk.check) = some ch :=
    roundPub_of_some (chalPub_challenge h hi hch)
  have h4z : pub₄.get (.response vk.check) = some z :=
    syncPub_of_some _ (record_response h hi hch hz)
  have hest : Established κ (cap κ) C (s.view vk.verifier) pub (.pubVer vk) (some true)
      (pub₄.record κ (cap κ) (.pubVer vk) true) := by
    refine .record_flag id hv (fun _ _ hk => roundPub_of_some (chalPub_of_some hk))
      (fun k b hc hk => ?_) (ready_pubVer h4c h4z) (ready_pubVer hch hz) rfl fun vk' hk => ?_
    · rcases roundPub_cases hc hk with hk | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl hk
      · exact .inr hch
      · exact .inr hz
    · obtain rfl := MultiHComBCKey.pubVer.inj hk
      exact fun j hC hj => roundPub_peers h hi hch hz hC hj
  refine Agrees.of_flag (openedAt κ hm vk hne ch z) (pub₀ := pub₄) rfl hg
    (runPairs_pubVer cap hi hne (MultiHComBCKey.check_valid hv) hg hch hz hm) ?_ hest
  have hiff := replySub_queryOpen (κ := κ) h.log hne ch z
  dsimp only [relayEstablish, MultiHComBCKey.sender]
  rw [hg]
  simp only [hr, ↓reduceIte, hch, hz, Option.getD_some, relayVerify, hne, ne_eq, not_false_eq_true,
    ↓reduceDIte]
  split_ifs with hl ho ho
  · refine (runRelay_probe _ _ (fun _ => rfl) _).trans ?_
    rw [ite_eq_left (hiff.mpr ho).2]
    refine (runRelay_round h hi hch hz _).trans ?_
    exact (runRelay_call_pure (runPairs_confirm hi hne hv h4c h4z ho) _).trans
      (runRelay_pure cap κ C _ _)
  · refine (runRelay_probe _ _ (fun _ => rfl) _).trans ?_
    rw [ite_eq_right fun hq => ho (hiff.mp ⟨hl, hq⟩)]
    exact runRelay_pure cap κ C _ _
  · exact absurd (hiff.mpr ho).1 hl
  · exact runRelay_pure cap κ C _ _

/-- An honest party's decision to broadcast `key` is the same in both worlds. -/
theorem exists_establish (h : RelayInv cap κ C s pub hm) {key : MultiHComBCKey n}
    (hi : key.sender ∉ C) (b : Bool) : Agrees cap κ C s p pub hm key b := by
  cases hg : (s.view key.sender).get key with
  | some b₀ =>
    cases key with
    | ackMask vk => exact agrees_repeat (b := true) h hi rfl hg
    | challenge ck => exact agrees_repeat h hi rfl hg
    | response ck => exact agrees_repeat h hi rfl hg
    | pubVer vk => exact agrees_repeat (b := true) h hi rfl hg
  | none =>
    cases hr : key.valid κ (cap κ) && (s.view key.sender).ready key with
    | false => exact agrees_idle b hg hr
    | true =>
      cases key with
      | ackMask vk => exact agrees_ackMask h.log hi hg ((Bool.and_eq_true _ _ ▸ hr).1) b
      | challenge ck => exact agrees_challenge h hi hg hr b
      | response ck => exact agrees_response h hi hg hr b
      | pubVer vk => exact agrees_pubVer h hi hg hr b

end Cslib.Crypto.Protocols.UC.MultiHComBCRelay

end
