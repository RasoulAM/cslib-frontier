/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.AgreedBit
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayHandler

/-!
# Simulation Invariant of `authGMWBCRelay`

Defines `AuthGMWBCRelay.RelayInv`, relating a relay state `s : AuthGMWBCRelayState n` to a
shared-transcript hybrid state `st : AuthGMWWordState.HybridState n` and abstract subroutine states
`sub : AuthGMWSubState n cap κ C`, reusing `MultiBroadcast.BroadcastInv` and
`AuthGMWBroadcast.ViewsAgree` directly (`#1212`). Because `authGMWBCRelay` requires no delivery log,
the invariant consists solely of broadcast-session consistency, local-view agreement,
honest/shared transcript agreement, honest `openStarted` ↔ `openReady`, and `PadReqInv`.

It also proves single-step preservation laws (shared by `RelayStep`, `RelayExec`, and `SimOneWrap`)
and the three pure lazy-push lemmas (`runRelay_pushChallenge`, `runRelay_pushRespond`,
`runRelay_syncOpenPeers`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv`: coupling invariant between the relay and
  shared-transcript executions.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.init`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.emit_repeat`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.emit_insert`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.emit_openReady`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.receive`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.broadcast`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.of_same`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.RelayInv.of_partyInput`: initialization and
  preservation.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_pushChallenge`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_pushRespond`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runRelay_syncOpenPeers`: lazy pushes of corrupted-party
  broadcasts into `st.pub`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState AuthGMWBroadcast
open MultiBroadcast (BroadcastInv)

/-- Coupling invariant between the relay state `s` and the underlying shared-transcript execution
state `(st, sub)` of `absOldProto n cap`. -/
structure RelayInv {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (s : AuthGMWBCRelayState n) (st : HybridState n)
    (sub : AuthGMWSubState n cap κ C) : Prop where
  /-- Well-formedness of the locally simulated `fMultiBCWord` state. -/
  bc : BroadcastInv C (authGMWBCCap n cap κ) s.bc
  /-- Every entry in an honest party's view is valid, causally ready, and equals `agreedBit`. -/
  view : ViewsAgree C κ (cap κ) s.view s.bc
  /-- Every valid honest-sender agreed bit is already recorded in `st.pub`. -/
  honest : ∀ key : AuthGMWBCKey n, key.valid κ (cap κ) = true → key.sender ∉ C → ∀ b,
    agreedBit C κ s.bc key = some b → st.pub.get key = some b
  /-- Every entry in `st.pub` equals `agreedBit` and, if its sender is honest, is in that sender's
  local view. -/
  shared : ∀ (key : AuthGMWBCKey n) (b : Bool), st.pub.get key = some b →
    agreedBit C κ s.bc key = some b ∧ (key.sender ∉ C → (s.view key.sender).get key = some b)
  /-- Every honest party's `openStarted` log matches its `openReady` entries in `st.pub`. -/
  openStarted : ∀ i ∉ C, ∀ (w : ℕ) (r : Fin n),
    (st.party i).openSt.openStarted.contains (w, r) = true ↔
      st.pub.get (.openReady i w r) = some true
  /-- Honest `openStarted` logs match pairwise `fHComMul` opening-pad `reqMul` slots. -/
  padReq : PadReqInv cap κ C st.party sub

namespace RelayInv

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : AuthGMWBCRelayState n}
  {st : HybridState n} {sub : AuthGMWSubState n cap κ C}

/-- `RelayInv` holds on the initial states. -/
theorem init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    RelayInv cap κ C { bc := MultiBCState.init (authGMWBCCap n cap κ) 1 C } {}
      (initSub cap κ C) where
  bc := .init C _
  view := .init C κ (cap κ) _
  honest key _ _ _ h := by
    rw [agreedBit_init] at h
    cases h
  shared key _ h := by cases key <;> cases h
  openStarted _ _ _ _ := by simp [PubState.get]
  padReq := .init cap κ C

/-- An honest-sender entry in any honest party's view is already in `st.pub`. -/
theorem view_shared (h : RelayInv cap κ C s st sub) {i : Fin n} (hi : i ∉ C)
    {key : AuthGMWBCKey n} (hsd : key.sender ∉ C) {b : Bool}
    (hg : (s.view i).get key = some b) : st.pub.get key = some b :=
  let ⟨hv, _, ha⟩ := h.view.entry i hi key b hg
  h.honest key hv hsd b ha

/-- Any entry in `st.pub` agrees with an entry at the same key in any honest party's view. -/
private theorem pub_eq_of_view (h : RelayInv cap κ C s st sub) {i : Fin n} (hi : i ∉ C)
    {key : AuthGMWBCKey n} {b b' : Bool} (hg : (s.view i).get key = some b)
    (hp : st.pub.get key = some b') : b' = b :=
  Option.some.inj ((h.shared key b' hp).1.symm.trans (h.view.entry i hi key b hg).2.2)

/-- If an honest sender has not recorded its own key locally, `st.pub` has not recorded it. -/
theorem pub_none_of_view_none (h : RelayInv cap κ C s st sub) {key : AuthGMWBCKey n}
    (hsd : key.sender ∉ C) (hg : (s.view key.sender).get key = none) :
    st.pub.get key = none := by
  cases hp : st.pub.get key with
  | none => rfl
  | some b =>
    have := (h.shared key b hp).2 hsd
    rw [hg] at this
    cases this

/-- `RelayInv` is preserved when `pub`, `openStarted`, and `SamePadReqs` are unchanged. -/
theorem of_same (h : RelayInv cap κ C s st sub) {st' : HybridState n}
    {sub' : AuthGMWSubState n cap κ C} (hpub : st'.pub = st.pub)
    (hos : ∀ i, (st'.party i).openSt.openStarted = (st.party i).openSt.openStarted)
    (hpad : SamePadReqs κ C sub sub') : RelayInv cap κ C s st' sub' where
  bc := h.bc
  view := h.view
  honest key hv hsd b ha := hpub.symm ▸ h.honest key hv hsd b ha
  shared key b hp := h.shared key b (hpub ▸ hp)
  openStarted i hi w r := by rw [hos i, hpub, h.openStarted i hi w r]
  padReq := h.padReq.of_same hos hpad

/-- `RelayInv` is preserved by an honest party-port step `PartyState.stepInput`. -/
theorem of_partyInput (h : RelayInv cap κ C s st sub) (i : Fin n) (x : AuthGMWInput n) :
    RelayInv cap κ C s (st.updParty i ((st.party i).stepInput (cap κ) i x).2) sub := by
  refine h.of_same rfl (fun j => ?_) (.refl sub)
  dsimp only [HybridState.updParty]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact (stepInput_frame (cap κ) j x (st.party j)).1
  · rw [Function.update_of_ne hj]

/-- Inserting an admissible, already-agreed corrupted-sender message into `st.pub` preserves
`RelayInv`. -/
private theorem insertCorrupt (h : RelayInv cap κ C s st sub) {key : AuthGMWBCKey n} {b : Bool}
    (hC : key.sender ∈ C) (hadm : key.admits b = true)
    (hag : agreedBit C κ s.bc key = some b) :
    RelayInv cap κ C s { st with pub := st.pub.insert key b } sub where
  bc := h.bc
  view := h.view
  honest k hk hsd b' ha := by
    dsimp only
    rw [PubState.get_insert hadm, ite_eq_right (fun he : k = key => hsd (he ▸ hC))]
    exact h.honest k hk hsd b' ha
  shared k b' hp := by
    dsimp only at hp
    rw [PubState.get_insert hadm] at hp
    split_ifs at hp with he
    · subst he
      obtain rfl := Option.some.inj hp
      exact ⟨hag, fun hsd => absurd hC hsd⟩
    · exact h.shared k b' hp
  openStarted i hi w r := by
    dsimp only
    have hne : AuthGMWBCKey.openReady i w r ≠ key := by
      rintro rfl
      exact hi hC
    rw [PubState.get_insert hadm, ite_eq_right hne]
    exact h.openStarted i hi w r
  padReq := h.padReq

private theorem get_update_record_of_some {view : Fin n → PubState n} {i i' : Fin n}
    {c : ℕ} {key k : AuthGMWBCKey n} {b b' : Bool} (hk : (view i').get k = some b') :
    (Function.update view i ((view i).record κ c key b) i').get k = some b' := by
  by_cases hi : i' = i
  · subst hi
    rw [Function.update_self]
    exact PubState.get_record_of_some hk
  · rwa [Function.update_of_ne hi]

/-- Broadcasting a valid, admissible, causally ready honest-sender bit `b` and advancing `(st, sub)`
to `(⟨p', pub'⟩, sub')` (where `pub'` adds at most `(key, b)`) preserves `RelayInv`. -/
private theorem emit (h : RelayInv cap κ C s st sub) {key : AuthGMWBCKey n} {b : Bool}
    {p' : Fin n → PartyState n} {pub' : PubState n} {sub' : AuthGMWSubState n cap κ C}
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true) (hadm : key.admits b = true)
    (hr : (s.view key.sender).ready key = true) (hown : pub'.get key = some b)
    (hmono : ∀ k b', st.pub.get k = some b' → pub'.get k = some b')
    (hnew : ∀ k b', pub'.get k = some b' → st.pub.get k = some b' ∨ (k = key ∧ b' = b))
    (hos : ∀ i ∉ C, ∀ w r,
      (p' i).openSt.openStarted.contains (w, r) = true ↔ pub'.get (.openReady i w r) = some true)
    (hpad : PadReqInv cap κ C p' sub') :
    RelayInv cap κ C (AuthGMWBCRelay.emit κ (cap κ) key b s) ⟨p', pub'⟩ sub' := by
  have hprev : ∀ b', agreedBit C κ s.bc key = some b' → b' = b := fun b' ha =>
    Option.some.inj ((hmono key b' (h.honest key hv hi b' ha)).symm.trans hown)
  have hself : (agreedBit C κ s.bc key).getD b = b := by
    cases ha : agreedBit C κ s.bc key with
    | none => rfl
    | some b' => exact hprev b' ha
  have ha : ∀ k : AuthGMWBCKey n, k.valid κ (cap κ) = true →
      agreedBit C κ (AuthGMWBCRelay.emit κ (cap κ) key b s).bc k =
        if k = key then some b else agreedBit C κ s.bc k := fun k hk =>
    (agreedBit_send h.bc hi (AuthGMWBCKey.inBounds_of_valid hv) (AuthGMWBCKey.index_lt_cap hv) b
      (AuthGMWBCKey.inBounds_of_valid hk)).trans (by rw [hself])
  have hvself : ((AuthGMWBCRelay.emit κ (cap κ) key b s).view key.sender).get key = some b := by
    dsimp only [AuthGMWBCRelay.emit]
    rw [Function.update_self]
    exact PubState.get_record_self hv hr hadm fun b' hb' =>
      Option.some.inj ((hmono key b' (h.view_shared hi hi hb')).symm.trans hown)
  refine ⟨h.bc.onInput _ _ fun _ hx _ _ => ⟨b, (BroadcastInput.broadcast.inj hx).symm⟩,
    h.view.recordAt_send (st := ⟨st.party, s.view⟩) h.bc (AuthGMWBCKey.index_lt_cap hv) hprev,
    fun k hk hsd b' hb' => ?_, fun k b' hp => ?_, hos, hpad⟩
  · have hb := (ha k hk).symm.trans hb'
    split_ifs at hb with hke
    · exact hke ▸ (Option.some.inj hb ▸ hown)
    · exact hmono k b' (h.honest k hk hsd b' hb)
  · rcases hnew k b' hp with hold | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := h.shared k b' hold
      exact ⟨agreedBit_onInput_of_some _ _ h1, fun hsd => get_update_record_of_some (h2 hsd)⟩
    · exact ⟨(ha _ hv).trans (ite_eq_left rfl), fun _ => hvself⟩

/-- Convenience specialization of `emit` when honest `key.sender` re-broadcasts an entry already
present in its local view. -/
theorem emit_repeat (h : RelayInv cap κ C s st sub) {key : AuthGMWBCKey n} {b : Bool}
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true)
    (hvg : (s.view key.sender).get key = some b) :
    RelayInv cap κ C (AuthGMWBCRelay.emit κ (cap κ) key b s) st sub :=
  h.emit hi hv (admits_of_get hvg) (h.view.entry key.sender hi key b hvg).2.1
    (h.view_shared hi hi hvg) (fun _ _ hk => hk) (fun _ _ hk => .inl hk) h.openStarted h.padReq

/-- Convenience specialization of `emit` for inserting a fresh `(key, b)` into `st.pub` without
modifying `st.party` or `openReady`. -/
theorem emit_insert (h : RelayInv cap κ C s st sub) {key : AuthGMWBCKey n} {b : Bool}
    {sub' : AuthGMWSubState n cap κ C} (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true)
    (hadm : key.admits b = true) (hr : (s.view key.sender).ready key = true)
    (hnone : st.pub.get key = none) (hnoOpen : ∀ i w r, key ≠ .openReady i w r)
    (hpad : SamePadReqs κ C sub sub') :
    RelayInv cap κ C (AuthGMWBCRelay.emit κ (cap κ) key b s)
      ⟨st.party, st.pub.insert key b⟩ sub' := by
  refine h.emit hi hv hadm hr (PubState.get_insert_self hadm st.pub)
    (fun k b' hk => ?_) (fun k b' hk => ?_) (fun i hi' w r => ?_)
    (h.padReq.of_same (fun _ => rfl) hpad)
  · rw [PubState.get_insert hadm]
    split_ifs with he
    · subst he
      rw [hnone] at hk
      cases hk
    · exact hk
  · rw [PubState.get_insert hadm] at hk
    split_ifs at hk with he
    · exact .inr ⟨he, (Option.some.inj hk).symm⟩
    · exact .inl hk
  · rw [PubState.get_insert hadm, ite_eq_right (fun he => hnoOpen i w r he.symm)]
    exact h.openStarted i hi' w r

/-- Convenience specialization of `emit` for a fresh honest `openReady i w r` insertion. -/
theorem emit_openReady (h : RelayInv cap κ C s st sub) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < cap κ) (r : Fin n) {sub' : AuthGMWSubState n cap κ C}
    (hnone : st.pub.get (.openReady i w r) = none)
    (hpad : PadReqInv cap κ C (markOpenStarted st.party i w r) sub') :
    RelayInv cap κ C (AuthGMWBCRelay.emit κ (cap κ) (.openReady i w r) true s)
      ⟨markOpenStarted st.party i w r, st.pub.insert (.openReady i w r) true⟩ sub' := by
  refine h.emit hi (decide_eq_true hw) rfl rfl (PubState.get_insert_self rfl st.pub)
    (fun k b' hk => ?_) (fun k b' hk => ?_) (fun i' hi' w' r' => ?_) hpad
  · rw [PubState.get_insert (b := true) rfl]
    split_ifs with he
    · subst he
      rw [hnone] at hk
      cases hk
    · exact hk
  · rw [PubState.get_insert (b := true) rfl] at hk
    split_ifs at hk with he
    · exact .inr ⟨he, (Option.some.inj hk).symm⟩
    · exact .inl hk
  · rw [markOpenStarted_contains, PubState.get_insert (b := true) rfl]
    by_cases hhit : i' = i ∧ w' = w ∧ r' = r
    · rcases hhit with ⟨rfl, rfl, rfl⟩
      simp
    · have hne : AuthGMWBCKey.openReady i' w' r' ≠ .openReady i w r := fun he =>
        hhit (AuthGMWBCKey.openReady.inj he)
      rw [ite_eq_right hhit, ite_eq_right hne]
      exact h.openStarted i' hi' w' r'

/-- Polling a broadcast session preserves `RelayInv`. -/
theorem receive (h : RelayInv cap κ C s st sub) (i : Fin n) (key : AuthGMWBCKey n) :
    RelayInv cap κ C (AuthGMWBCRelay.receive κ (cap κ) i key s) st sub := by
  have ha : ∀ k, agreedBit C κ (AuthGMWBCRelay.receive κ (cap κ) i key s).bc k =
      agreedBit C κ s.bc k := fun k => agreedBit_poll s.bc i (key.bcSid κ) k
  have hview : ViewsAgree C κ (cap κ) (AuthGMWBCRelay.receive κ (cap κ) i key s).view
      (AuthGMWBCRelay.receive κ (cap κ) i key s).bc := by
    dsimp only [AuthGMWBCRelay.receive]
    cases hr : multiBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
    | none => exact h.view.onInput i (key.bcSid κ, .poll)
    | some b => exact h.view.recordAt_poll (st := ⟨st.party, s.view⟩) h.bc hr
  refine ⟨(h.bc.onInput _ _ fun _ hx => nomatch hx), hview,
    fun k hk hsd b hb => h.honest k hk hsd b (ha k ▸ hb), fun k b hp => ?_,
    h.openStarted, h.padReq⟩
  obtain ⟨h1, h2⟩ := h.shared k b hp
  refine ⟨(ha k).trans h1, fun hsd => ?_⟩
  dsimp only [AuthGMWBCRelay.receive]
  cases multiBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 with
  | none => exact h2 hsd
  | some _ => exact get_update_record_of_some (h2 hsd)

/-- An adversarial step of the broadcast slot preserves `RelayInv`. -/
theorem broadcast (h : RelayInv cap κ C s st sub)
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) :
    RelayInv cap κ C (relayBroadcast C q s).2 st sub := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [relayBroadcast]
    rw [routedPure_inl]
    split_ifs with hi
    · refine ⟨h.bc.onInput i x fun _ _ _ hi' => absurd hi hi', h.view.onInput i x,
        fun k hk hsd b ha => h.honest k hk hsd b ?_,
        fun k b hp => (h.shared k b hp).imp_left (agreedBit_onInput_of_some i x),
        h.openStarted, h.padReq⟩
      rwa [agreedBit_onInput_of_ne_sender s.bc (fun _ he => hsd (he ▸ hi)) x] at ha
    · exact h
  · refine ⟨h.bc.onBackdoor bq, h.view.onBackdoor bq,
      fun k hk hsd b ha => h.honest k hk hsd b
        ((agreedBit_onBackdoor_of_honest s.bc bq hsd).symm.trans ha),
      fun k b hp => (h.shared k b hp).imp_left (agreedBit_onBackdoor_of_some bq),
      h.openStarted, h.padReq⟩

end RelayInv

/-! ### Lazy pushes of corrupted-party broadcasts -/

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : AuthGMWBCRelayState n}
  {st : HybridState n} {sub : AuthGMWSubState n cap κ C}

/-- Pushing a sync challenge seen in an honest party's view is pure, preserves `RelayInv`, and
records the challenge in `pub`. -/
theorem runRelay_pushChallenge (h : RelayInv cap κ C s st sub) {i : Fin n} (hi : i ∉ C)
    {sk : AuthGMWSyncKey n} {ch : Bool}
    (hg : (s.view i).syncChallenge.lookup sk = some ch) :
    ∃ r pub', runRelay cap κ C (relayCall (.outer (.syncChallenge sk ch))) (st, sub) =
        PMF.pure (.inl r, (⟨st.party, pub'⟩, sub)) ∧
      pub'.syncChallenge.lookup sk = some ch ∧
      RelayInv cap κ C s ⟨st.party, pub'⟩ sub := by
  obtain ⟨hv, _, ha⟩ := h.view.entry i hi (.syncChallenge sk) ch hg
  obtain ⟨r, pub', hstep, hget, hcase⟩ := handle_syncChallenge_push (p := st.party) hv
    (fun hsd => h.honest (.syncChallenge sk) hv hsd ch ha)
    (fun b' hp => h.pub_eq_of_view hi (key := .syncChallenge sk) hg hp)
  refine ⟨r, pub', ?_, hget, ?_⟩
  · rw [runRelay_outer, show st = ⟨st.party, st.pub⟩ from rfl, hstep, runSubs_pure, PMF.pure_map]
  · rcases hcase with rfl | ⟨hC, rfl⟩
    · exact h
    · exact h.insertCorrupt (key := .syncChallenge sk) hC rfl ha

/-- Pushing a sync response seen in an honest verifier's view (once its challenge is in `st.pub`) is
pure, preserves `RelayInv`, and records both the challenge and response in `pub`. -/
theorem runRelay_pushRespond (h : RelayInv cap κ C s st sub) {sk : AuthGMWSyncKey n}
    (hi : sk.verifier ∉ C) {ch z : Bool} (hch : st.pub.syncChallenge.lookup sk = some ch)
    (hz : (s.view sk.verifier).syncResponse.lookup sk = some z) :
    ∃ r pub', runRelay cap κ C (relayCall (.outer (.syncRespond sk z))) (st, sub) =
        PMF.pure (.inl r, (⟨st.party, pub'⟩, sub)) ∧
      pub'.syncChallenge.lookup sk = some ch ∧
      pub'.syncResponse.lookup sk = some z ∧
      RelayInv cap κ C s ⟨st.party, pub'⟩ sub := by
  obtain ⟨hv, _, ha⟩ := h.view.entry sk.verifier hi (.syncResponse sk) z hz
  obtain ⟨r, pub', hstep, hget, hcase⟩ := handle_syncRespond_push (p := st.party) hv hch
    (fun hsd => h.honest (.syncResponse sk) hv hsd z ha)
    (fun b' hp => h.pub_eq_of_view hi (key := .syncResponse sk) hz hp)
  refine ⟨r, pub', ?_, ?_, hget, ?_⟩
  · rw [runRelay_outer, show st = ⟨st.party, st.pub⟩ from rfl, hstep, runSubs_pure, PMF.pure_map]
  · rcases hcase with rfl | ⟨_, rfl⟩
    · exact hch
    · exact hch
  · rcases hcase with rfl | ⟨hC, rfl⟩
    · exact h
    · exact h.insertCorrupt (key := .syncResponse sk) hC rfl ha

/-- Pushing `startOpen j w r` for all corrupted `j ∈ C` once an honest party `sd` has
`allOpenStarted (s.view sd) w r = true` is pure, preserves `RelayInv`, and makes
`allOpenStarted pub' w r = true`. -/
theorem runRelay_syncOpenPeers (h : RelayInv cap κ C s st sub) {sd : Fin n} (hsd : sd ∉ C)
    {w : ℕ} {r : Fin n} (hall : allOpenStarted (s.view sd) w r = true) :
    ∃ pub', runRelay cap κ C (relaySyncPeers C fun j => .startOpen j w r) (st, sub) =
        PMF.pure ((), (⟨st.party, pub'⟩, sub)) ∧
      allOpenStarted pub' w r = true ∧
      RelayInv cap κ C s ⟨st.party, pub'⟩ sub := by
  have hview := PubState.allOpenStarted_iff.mp hall
  have hfold : ∀ (xs : List (Fin n)) (pub : PubState n),
      RelayInv cap κ C s ⟨st.party, pub⟩ sub →
      ∃ pub', runRelay cap κ C (xs.foldlM (fun _ j =>
          if j ∈ C then do
            let _ ← relayCall (.outer (.startOpen j w r))
            pure ()
          else pure ()) ()) (⟨st.party, pub⟩, sub) =
            PMF.pure ((), (⟨st.party, pub'⟩, sub)) ∧
        (∀ k, pub.get (.openReady k w r) = some true → pub'.get (.openReady k w r) = some true) ∧
        (∀ j ∈ xs, j ∈ C → pub'.get (.openReady j w r) = some true) ∧
        RelayInv cap κ C s ⟨st.party, pub'⟩ sub := by
    intro xs
    induction xs with
    | nil =>
      intro pub hp
      exact ⟨pub, runRelay_pure _ _ _ () _, fun _ hk => hk, (fun _ hm => by cases hm), hp⟩
    | cons j xs ih =>
      intro pub hp
      rw [List.foldlM_cons]
      by_cases hj : j ∈ C
      · obtain ⟨hv, _, ha⟩ := hp.view.entry sd hsd (.openReady j w r) true (hview j)
        obtain ⟨pub₁, hstep, hget₁, hcase⟩ :=
          handle_startOpen_corrupt (κ := κ) (p := st.party) (pub := pub) hj
            (of_decide_eq_true hv) r
        have hp₁ : RelayInv cap κ C s ⟨st.party, pub₁⟩ sub := by
          rcases hcase with rfl | rfl
          · exact hp
          · exact hp.insertCorrupt (key := .openReady j w r) hj rfl ha
        have hmono₁ : ∀ k, pub.get (.openReady k w r) = some true →
            pub₁.get (.openReady k w r) = some true := fun k hk => by
          rcases hcase with rfl | rfl
          · exact hk
          · rw [PubState.get_insert (b := true) rfl]
            split_ifs <;> first | rfl | exact hk
        obtain ⟨pub₂, hrun₂, hmono₂, hxs₂, hp₂⟩ := ih pub₁ hp₁
        refine ⟨pub₂, ?_, fun k hk => hmono₂ k (hmono₁ k hk), fun k hm hkC => ?_, hp₂⟩
        · rw [ite_eq_left hj, runRelay_bind, runRelay_bind, runRelay_outer, hstep, runSubs_pure,
            PMF.pure_map, PMF.pure_bind, runRelay_pure, PMF.pure_bind, hrun₂]
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact hmono₂ k hget₁
          · exact hxs₂ k hm hkC
      · obtain ⟨pub₂, hrun₂, hmono₂, hxs₂, hp₂⟩ := ih pub hp
        refine ⟨pub₂, ?_, hmono₂, fun k hm hkC => ?_, hp₂⟩
        · rw [ite_eq_right hj, runRelay_bind, runRelay_pure, PMF.pure_bind, hrun₂]
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact absurd hkC hj
          · exact hxs₂ k hm hkC
  obtain ⟨pub', hrun, hmono, hxs, hp'⟩ := hfold (List.finRange n) st.pub h
  refine ⟨pub', hrun, PubState.allOpenStarted_iff.mpr fun k => ?_, hp'⟩
  by_cases hk : k ∈ C
  · exact hxs k (List.mem_finRange k) hk
  · exact hmono k (h.view_shared hsd (key := .openReady k w r) hk (hview k))

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
