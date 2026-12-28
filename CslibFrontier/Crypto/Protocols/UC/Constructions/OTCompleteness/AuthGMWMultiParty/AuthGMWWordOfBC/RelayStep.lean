/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayInvariant

/-!
# One Scheduling Query in Both Executions

Proves that one outer scheduling query `q : AuthGMWBCNetQ n` of `absBCProto n cap` matches one
activation of `AuthGMWBCRelay.relayOuter` against `absOldProto n cap` and preserves
`AuthGMWBCRelay.RelayInv`, under the sharp boundary hypothesis `n = 1 → C.Nonempty ∨ cap κ = 0`
(`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.replay`: the `absBCProto` state projected from a relay
  execution state.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.StepAgrees`: single-query agreement and invariant
  preservation.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_recv`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_private_idle`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_private_eq`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.runSlots_broadcast_step`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.openStarted_false_of_view_none`: shared single-step
  `absBCProto` evaluation and opening-state laws (reused by `SimOneWrap`).
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.stepAgrees`: `StepAgrees` holds for every scheduling
  query whenever `n = 1 → C.Nonempty ∨ cap κ = 0`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState AuthGMWSim

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {s : AuthGMWBCRelayState n}
  {st : HybridState n} {sub : AuthGMWSubState n cap κ C}

/-- State of `absBCProto n cap` determined by a state of the relay execution. -/
@[expose] def replay (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (y : AuthGMWBCRelayState n × (HybridState n × AuthGMWSubState n cap κ C)) :
    AuthGMWBCWordState n × SlotStates cap κ C :=
  let (s, (st, sub)) := y
  (⟨st.party, s.view⟩, slots cap κ C s.bc sub)

/-- One outer scheduling query has the same distribution in both executions and preserves
`RelayInv`. -/
@[expose] def StepAgrees (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) (s : AuthGMWBCRelayState n)
    (st : HybridState n) (sub : AuthGMWSubState n cap κ C) (q : AuthGMWBCNetQ n) : Prop :=
  runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C q (replay cap κ C (s, (st, sub))).1)
      (replay cap κ C (s, (st, sub))).2 =
    (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, sub)).map
      (fun y => ((.ack, (replay cap κ C y).1), (replay cap κ C y).2)) ∧
  ∀ s' st' sub', (s', (st', sub')) ∈
      (runRelay cap κ C (relayOuter κ (cap κ) C q s) (st, sub)).support →
    RelayInv cap κ C s' st' sub'

private theorem stepAgrees_of_pure {q : AuthGMWBCNetQ n} {s' : AuthGMWBCRelayState n}
    (h : RelayInv cap κ C s' st sub)
    (hl : runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C q ⟨st.party, s.view⟩)
      (slots cap κ C s.bc sub) =
        PMF.pure ((.ack, ⟨st.party, s'.view⟩), slots cap κ C s'.bc sub))
    (hr : relayOuter κ (cap κ) C q s = pure s') : StepAgrees cap κ C s st sub q := by
  dsimp only [StepAgrees, replay]
  rw [hr, runRelay_pure, PMF.pure_map]
  refine ⟨hl, fun _ _ _ hy => ?_⟩
  cases (PMF.mem_support_pure_iff _ _).mp hy
  exact h

/-! ### Shared `runSlots` step laws (reused by `SimOneWrap`) -/

/-- Closed evaluation of a valid honest `AuthGMWBCNetQ.recv` step in `absBCProto`. -/
theorem runSlots_recv {i : Fin n} {key : AuthGMWBCKey n} (hi : i ∉ C)
    (hv : key.valid κ (cap κ) = true) (p : Fin n → PartyState n) (s : AuthGMWBCRelayState n)
    (sub : AuthGMWSubState n cap κ C) :
    runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C (.recv i key) ⟨p, s.view⟩)
        (slots cap κ C s.bc sub) =
      PMF.pure ((.ack, ⟨p, (receive κ (cap κ) i key s).view⟩),
        slots cap κ C (receive κ (cap κ) i key s).bc sub) := by
  simp only [authGMWBCNetHandle, ite_eq_left (And.intro hi hv), runSlots_bind,
    runSlots_broadcast cap κ C hi, PMF.pure_bind, receive]
  cases multiBCReadBit (s.bc.onInput i (key.bcSid κ, .poll)).1 <;>
    exact runSlots_pure cap κ C _ _

/-- Closed evaluation of a non-broadcasting step whose local handler is a no-op. -/
theorem runSlots_private_idle {q : AuthGMWNetQ n} (hq : q.bcKey = none)
    (p : Fin n → PartyState n) (s : AuthGMWBCRelayState n) (sub : AuthGMWSubState n cap κ C)
    (hidle : netHandleWord κ (cap κ) C q ⟨p, q.actor?.elim {} s.view⟩ =
      pure (.ack, ⟨p, q.actor?.elim {} s.view⟩)) :
    runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C (.step q) ⟨p, s.view⟩)
        (slots cap κ C s.bc sub) =
      PMF.pure ((.ack, ⟨p, s.view⟩), slots cap κ C s.bc sub) := by
  simp only [authGMWBCNetHandle, hq, AuthGMWBCWordState.localState, hidle, runSlots_bind,
    runSlots_liftAuthGMWSubs, runSubs_pure, PMF.pure_map, PMF.pure_bind, runSlots_pure]

/-- Closed evaluation of a non-broadcasting step whose transcript reads agree with `pub₁`. -/
theorem runSlots_private_eq {q : AuthGMWNetQ n} (hq : q.bcKey = none) (p : Fin n → PartyState n)
    (s : AuthGMWBCRelayState n) (pub₁ : PubState n) (sub : AuthGMWSubState n cap κ C)
    (hsync : ∀ sk, q = .syncVerify sk →
      (q.actor?.elim {} s.view).syncChallenge.lookup sk = pub₁.syncChallenge.lookup sk ∧
        (q.actor?.elim {} s.view).syncResponse.lookup sk = pub₁.syncResponse.lookup sk)
    (hopen : ∀ sd w r, q = .sendOpen sd w r →
      allOpenStarted (q.actor?.elim {} s.view) w r = allOpenStarted pub₁ w r) :
    runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C (.step q) ⟨p, s.view⟩)
        (slots cap κ C s.bc sub) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C q ⟨p, pub₁⟩) sub).map
        fun ((_, st'), sub') => ((.ack, ⟨st'.party, s.view⟩), slots cap κ C s.bc sub') := by
  have hview := handle_private (κ := κ) (c := cap κ) (C := C) (p := p)
    (pub := q.actor?.elim {} s.view) (pub' := pub₁) hq hsync hopen
  simp only [authGMWBCNetHandle, hq, AuthGMWBCWordState.localState, runSlots_bind,
    runSlots_liftAuthGMWSubs, hview, runSubs_map, PMF.map_comp, PMF.bind_map, Function.comp_def]
  exact (congrArg (PMF.bind _) (funext fun _ => runSlots_pure cap κ C _ _)).trans
    (PMF.bind_pure_comp _ _)

/-- Closed evaluation of a valid honest broadcasting step in `absBCProto`. -/
theorem runSlots_broadcast_step {key : AuthGMWBCKey n} {b : Bool}
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true) (p : Fin n → PartyState n)
    (s : AuthGMWBCRelayState n) (sub : AuthGMWSubState n cap κ C) :
    runSlots cap κ C (authGMWBCNetHandle κ (cap κ) C (.step (netQ key b)) ⟨p, s.view⟩)
        (slots cap κ C s.bc sub) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C (netQ key b) ⟨p, s.view key.sender⟩) sub).map
        fun ((_, st'), sub') =>
          let s' := (st'.pub.get key).elim s fun b' => emit κ (cap κ) key b' s
          ((.ack, ⟨st'.party, s'.view⟩), slots cap κ C s'.bc sub') := by
  have hq : (netQ key b).bcKey = some key := by cases key <;> rfl
  simp only [authGMWBCNetHandle, hq, ite_eq_left (And.intro hi hv),
    AuthGMWBCWordState.localState, Option.elim_some, runSlots_bind, runSlots_liftAuthGMWSubs,
    PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun ((_, st'), sub') => ?_)).trans
    (PMF.bind_pure_comp _ _)
  dsimp only [Function.comp_apply]
  cases st'.pub.get key with
  | none => exact runSlots_pure cap κ C _ _
  | some _ =>
    rw [runSlots_bind, runSlots_broadcast cap κ C hi, PMF.pure_bind, runSlots_pure]
    rfl

/-- Under `RelayInv`, if honest party `i` has no local `openReady i w r`, it has not started
opening `(w, r)`. -/
theorem openStarted_false_of_view_none (h : RelayInv cap κ C s st sub) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} {r : Fin n} (hvnone : (s.view i).get (.openReady i w r) = none) :
    (st.party i).openSt.openStarted.contains (w, r) = false :=
  Bool.eq_false_of_not_eq_true fun hs => by
    have hp := h.pub_none_of_view_none (key := .openReady i w r) hi hvnone
    simpa only [hp, reduceCtorEq] using (h.openStarted i hi w r).mp hs

/-! ### Non-broadcasting queries -/

private theorem stepAgrees_forward_private {q : AuthGMWNetQ n} (hq : q.bcKey = none)
    {pub₁ : PubState n} (h₁ : RelayInv cap κ C s ⟨st.party, pub₁⟩ sub)
    (hrel : runRelay cap κ C (relayOuter κ (cap κ) C (.step q) s) (st, sub) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C q ⟨st.party, pub₁⟩) sub).map
        fun y => (s, (y.1.2, y.2)))
    (hsync : ∀ sk, q = .syncVerify sk →
      (q.actor?.elim {} s.view).syncChallenge.lookup sk = pub₁.syncChallenge.lookup sk ∧
        (q.actor?.elim {} s.view).syncResponse.lookup sk = pub₁.syncResponse.lookup sk)
    (hopen : ∀ sd w r, q = .sendOpen sd w r →
      allOpenStarted (q.actor?.elim {} s.view) w r = allOpenStarted pub₁ w r) :
    StepAgrees cap κ C s st sub (.step q) := by
  refine ⟨?_, fun _ _ _ hy => ?_⟩
  · dsimp only [replay]
    rw [runSlots_private_eq hq st.party s pub₁ sub hsync hopen, hrel, PMF.map_comp]
    rfl
  · rw [hrel] at hy
    obtain ⟨z, hz, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hfr := partyFrame_private κ (cap κ) C hq ⟨st.party, pub₁⟩
      (mem_support_of_runSubs cap κ C _ sub hz)
    exact h₁.of_same hfr.pub hfr.openStarted
      (preservesPad_private κ (cap κ) C hq ⟨st.party, pub₁⟩ cap C sub z hz)

private theorem runRelay_outer_then_pure (q : AuthGMWNetQ n) (st₁ : HybridState n)
    (sub : AuthGMWSubState n cap κ C) (s : AuthGMWBCRelayState n) :
    runRelay cap κ C (relayCall (.outer q) >>= fun _ => pure s) (st₁, sub) =
      (runSubs cap κ C (netHandleWord κ (cap κ) C q st₁) sub).map
        fun y => (s, (y.1.2, y.2)) := by
  rw [runRelay_bind, runRelay_outer, PMF.bind_map]
  exact (congrArg (PMF.bind _) (funext fun _ => runRelay_pure cap κ C _ _)).trans
    (PMF.bind_pure_comp _ _)

private theorem stepAgrees_private_push {α : Type} {q : AuthGMWNetQ n} (hq : q.bcKey = none)
    {pub₁ : PubState n} {push : ProbOracleComp (RelaySpec n) α} {a : α}
    (h₁ : RelayInv cap κ C s ⟨st.party, pub₁⟩ sub)
    (hpush : runRelay cap κ C push (st, sub) = PMF.pure (a, (⟨st.party, pub₁⟩, sub)))
    (hr : relayPrivate C q s = push >>= fun _ => relayCall (.outer q) >>= fun _ => pure s)
    (hsync : ∀ sk, q = .syncVerify sk →
      (q.actor?.elim {} s.view).syncChallenge.lookup sk = pub₁.syncChallenge.lookup sk ∧
        (q.actor?.elim {} s.view).syncResponse.lookup sk = pub₁.syncResponse.lookup sk)
    (hopen : ∀ sd w r, q = .sendOpen sd w r →
      allOpenStarted (q.actor?.elim {} s.view) w r = allOpenStarted pub₁ w r) :
    StepAgrees cap κ C s st sub (.step q) :=
  stepAgrees_forward_private hq h₁ (by
    simp only [relayOuter, hq, hr]
    rw [runRelay_bind, hpush, PMF.pure_bind]
    exact runRelay_outer_then_pure q ⟨st.party, pub₁⟩ sub s) hsync hopen

private theorem stepAgrees_private_idle (h : RelayInv cap κ C s st sub) {q : AuthGMWNetQ n}
    (hq : q.bcKey = none)
    (hidle : netHandleWord κ (cap κ) C q ⟨st.party, q.actor?.elim {} s.view⟩ =
      pure (.ack, ⟨st.party, q.actor?.elim {} s.view⟩))
    (hr : relayPrivate C q s = pure s) : StepAgrees cap κ C s st sub (.step q) :=
  stepAgrees_of_pure h (runSlots_private_idle hq st.party s sub hidle)
    (by simp only [relayOuter, hq, hr])

private theorem stepAgrees_private (h : RelayInv cap κ C s st sub) {q : AuthGMWNetQ n}
    (hq : q.bcKey = none) : StepAgrees cap κ C s st sub (.step q) := by
  cases q with
  | syncVerify sk =>
    by_cases hv : sk.verifier ∈ C
    · exact stepAgrees_private_idle h hq (handle_syncVerify_idle (.inl hv))
        (by simp [relayPrivate, privateRead?, hv])
    · cases hch : (s.view sk.verifier).syncChallenge.lookup sk <;>
        cases hz : (s.view sk.verifier).syncResponse.lookup sk
      case some.some ch z =>
        obtain ⟨_, _, hpush, hch₁, hz₁, h₁⟩ :=
          runRelay_pushRespond h hv (h.view_shared hv (key := .syncChallenge sk) hv hch) hz
        exact stepAgrees_private_push hq h₁ hpush
          (by simp only [relayPrivate, privateRead?, hv, not_false_eq_true, ↓reduceIte, hch, hz])
          (fun _ he => AuthGMWNetQ.syncVerify.inj he ▸ ⟨hch.trans hch₁.symm, hz.trans hz₁.symm⟩)
          (fun _ _ _ he => by cases he)
      all_goals
        exact stepAgrees_private_idle h hq
          (handle_syncVerify_idle (by first | exact .inr (.inl hch) | exact .inr (.inr hz)))
          (by simp [relayPrivate, privateRead?, hv, hch, hz])
  | sendOpen sd w r =>
    by_cases hc : sd ∉ C ∧ allOpenStarted (s.view sd) w r = true
    · obtain ⟨_, hpush, hall₁, h₁⟩ := runRelay_syncOpenPeers h hc.1 hc.2
      exact stepAgrees_private_push hq h₁ hpush
        (by simp only [relayPrivate, privateRead?, ite_eq_left hc])
        (fun _ he => by cases he) fun _ _ _ he =>
          let ⟨_, hw, hr⟩ := AuthGMWNetQ.sendOpen.inj he
          hw ▸ hr ▸ hc.2.trans hall₁.symm
    · exact stepAgrees_private_idle h hq (handle_sendOpen_idle (or_iff_not_imp_left.mpr fun hsd =>
        Bool.eq_false_of_not_eq_true fun ha => hc ⟨hsd, ha⟩))
        (by simp only [relayPrivate, privateRead?, ite_eq_right hc])
  | _ =>
    exact stepAgrees_forward_private hq h (by
      simpa only [relayOuter, hq, relayPrivate, privateRead?] using
        runRelay_outer_then_pure _ st sub s)
      (fun _ he => by cases he) (fun _ _ _ he => by cases he)

/-! ### Broadcasting queries -/

private theorem stepAgrees_broadcast_of {key : AuthGMWBCKey n} {b : Bool}
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true)
    (D : PMF (Option Bool × (Fin n → PartyState n) × AuthGMWSubState n cap κ C))
    (pub' : Option Bool → PubState n)
    (hD : (runSubs cap κ C (netHandleWord κ (cap κ) C (netQ key b)
        ⟨st.party, s.view key.sender⟩) sub).map
        (fun y => (y.1.2.pub.get key, y.1.2.party, y.2)) = D)
    (hrel : runRelay cap κ C (relayEstablish κ key (s.view key.sender)) (st, sub) =
      D.map fun (o, p', sub') => (o, (⟨p', pub' o⟩, sub')))
    (hinv : ∀ o p' sub', (o, p', sub') ∈ D.support →
      RelayInv cap κ C (o.elim s fun b' => emit κ (cap κ) key b' s) ⟨p', pub' o⟩ sub') :
    StepAgrees cap κ C s st sub (.step (netQ key b)) := by
  have hq : (netQ key b).bcKey = some key := by cases key <;> rfl
  have hrun : runRelay cap κ C (relayOuter κ (cap κ) C (.step (netQ key b)) s) (st, sub) =
      D.map fun (o, p', sub') =>
        (o.elim s fun b' => emit κ (cap κ) key b' s, (⟨p', pub' o⟩, sub')) := by
    simp only [relayOuter, hq, ite_eq_left (And.intro hi hv), runRelay_map, hrel, PMF.map_comp]
    rfl
  refine ⟨?_, fun _ _ _ hy => ?_⟩
  · dsimp only [replay]
    rw [runSlots_broadcast_step hi hv st.party s sub, hrun, ← hD, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [hrun] at hy
    obtain ⟨⟨o, p', _⟩, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    cases he
    exact hinv o p' _ hz

private theorem stepAgrees_broadcast_pure {key : AuthGMWBCKey n} {b : Bool}
    {o : Option Bool} {p' : Fin n → PartyState n} {pubL pub' : PubState n}
    {sub' : AuthGMWSubState n cap κ C} {nr : AuthGMWNetR}
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true)
    (hloc : runSubs cap κ C (netHandleWord κ (cap κ) C (netQ key b)
        ⟨st.party, s.view key.sender⟩) sub = PMF.pure ((nr, ⟨p', pubL⟩), sub'))
    (hget : pubL.get key = o)
    (hrel : runRelay cap κ C (relayEstablish κ key (s.view key.sender)) (st, sub) =
      PMF.pure (o, (⟨p', pub'⟩, sub')))
    (hinv : RelayInv cap κ C (o.elim s fun b' => emit κ (cap κ) key b' s) ⟨p', pub'⟩ sub') :
    StepAgrees cap κ C s st sub (.step (netQ key b)) :=
  stepAgrees_broadcast_of hi hv (PMF.pure (o, p', sub')) (fun _ => pub')
    (by rw [hloc, PMF.pure_map, hget]) (by rw [hrel, PMF.pure_map]) fun _ _ _ hz => by
      cases (PMF.mem_support_pure_iff _ _).mp hz
      exact hinv

private theorem stepAgrees_sync_of {key : AuthGMWBCKey n} {b : Bool} {pub₁ : PubState n}
    (h₁ : RelayInv cap κ C s ⟨st.party, pub₁⟩ sub)
    (hi : key.sender ∉ C) (hv : key.valid κ (cap κ) = true)
    (hr : (s.view key.sender).ready key = true)
    (hadm : ∀ b', key.admits b' = true) (hnoOpen : ∀ i w r, key ≠ .openReady i w r)
    (hnone : pub₁.get key = none) (hvnone : (s.view key.sender).get key = none)
    (prog : ProbOracleComp (AuthGMWSubSpec n) (Option Bool)) (hpad : PreservesPad κ prog)
    (hloc : netHandleWord κ (cap κ) C (netQ key b) ⟨st.party, s.view key.sender⟩ =
      (fun o => (.pubBit o, ⟨st.party, o.elim (s.view key.sender)
        ((s.view key.sender).insert key)⟩)) <$> prog)
    (hpub : netHandleWord κ (cap κ) C (netQ key false) ⟨st.party, pub₁⟩ =
      (fun o => (.pubBit o, ⟨st.party, o.elim pub₁ (pub₁.insert key)⟩)) <$> prog)
    (hest : runRelay cap κ C (relayEstablish κ key (s.view key.sender)) (st, sub) =
      runRelay cap κ C (replyBit <$> relayCall (.outer (netQ key false))) (⟨st.party, pub₁⟩, sub)) :
    StepAgrees cap κ C s st sub (.step (netQ key b)) := by
  refine stepAgrees_broadcast_of hi hv
    ((runSubs cap κ C prog sub).map fun (o, sub') => (o, st.party, sub'))
    (fun o => o.elim pub₁ (pub₁.insert key)) ?_ ?_ ?_
  · rw [hloc, runSubs_map, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun (o, _) => ?_)
    cases o with
    | none => simp [hvnone]
    | some b' => simp [PubState.get_insert_self (hadm b')]
  · rw [hest, runRelay_map, runRelay_outer, hpub, runSubs_map, PMF.map_comp, PMF.map_comp,
      PMF.map_comp]
    rfl
  · intro o p' sub' hz
    obtain ⟨⟨o', sub''⟩, hmem, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    cases he
    have hs := hpad cap C sub (o, sub') hmem
    cases o with
    | none => exact h₁.of_same rfl (fun _ => rfl) hs
    | some b' => exact h₁.emit_insert hi hv (hadm b') hr hnone hnoOpen hs

private theorem stepAgrees_openReady_case {i r : Fin n} {w : ℕ} {b flag : Bool} {pr : OpenProbe n}
    {p' : Fin n → PartyState n} {upd : PubState n → PubState n}
    {sub' : AuthGMWSubState n cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (hvnone : (s.view i).get (.openReady i w r) = none)
    (hpr : openProbe? i r = some pr) (hpi : edgeParty pr.edge pr.iRole = i)
    (hpr' : edgeParty pr.edge pr.rRole = r) (hpad' : PadReqInv cap κ C p' sub')
    (hos : (p' i).openSt.openStarted.contains (w, r) = flag)
    (hinv : RelayInv cap κ C ((if flag then some true else none).elim s fun b' =>
      emit κ (cap κ) (.openReady i w r) b' s) ⟨p', upd st.pub⟩ sub')
    (hrun : ∀ pub, runSubs cap κ C (netHandleWord κ (cap κ) C (.startOpen i w r)
      ⟨st.party, pub⟩) sub = PMF.pure ((.ack, ⟨p', upd pub⟩), sub'))
    (hget : (upd (s.view i)).get (.openReady i w r) = if flag then some true else none) :
    StepAgrees cap κ C s st sub (.step (netQ (.openReady i w r) b)) := by
  have hcap : mpGMWMulId κ w (.pad pr.rRole) < (pairState sub' pr.edge).cap :=
    (hpad' pr.edge).1.symm ▸ mpGMWMulId_lt hw trivial
  have hreq := (hpad' pr.edge).2 pr.iRole pr.rRole w hw (hpi.symm ▸ hi)
  have hpub : runSubs cap κ C (netHandleWord κ (cap κ) C (.startOpen i w r) st) sub =
      PMF.pure ((.ack, ⟨p', upd st.pub⟩), sub') := hrun st.pub
  rw [hpi, hpr', hos] at hreq
  exact stepAgrees_broadcast_pure (key := .openReady i w r) hi (decide_eq_true hw)
    (hrun (s.view i)) hget
    (by simp only [relayEstablish, AuthGMWBCKey.sender, hvnone, PubState.ready, ↓reduceIte, hpr,
          runRelay_bind, runRelay_outer, hpub, PMF.pure_map, PMF.pure_bind,
          runRelay_queryMul cap κ C pr.edge _ sub' hcap, replySub_self, replyMulReq, hreq,
          runRelay_pure]) hinv

private theorem stepAgrees_openReady (h : RelayInv cap κ C s st sub)
    (hn : n = 1 → C.Nonempty ∨ cap κ = 0) {i : Fin n} (hi : i ∉ C) {w : ℕ} (hw : w < cap κ)
    (r : Fin n) (hvnone : (s.view i).get (.openReady i w r) = none) (b : Bool) :
    StepAgrees cap κ C s st sub (.step (netQ (.openReady i w r) b)) := by
  have hn2 : 2 ≤ n := by_contra fun hlt => (hn (Nat.le_antisymm (by omega) i.pos)).elim
    (fun ⟨j, hj⟩ => hi (Fin.ext (by omega : j.val = i.val) ▸ hj)) (fun _ => by omega)
  obtain ⟨pr, hpr, hpi, hpr'⟩ := exists_openProbe hn2 i r
  cases hg : startOpenGuard (cap κ) st.party i w r
  · exact stepAgrees_openReady_case (upd := id) hi hw hvnone hpr hpi hpr' h.padReq
      (openStarted_false_of_view_none h hi hvnone) h
      (fun pub => by simp [handle_startOpen_honest st.party pub hi w r, hg, runSubs_pure]) hvnone
  · obtain ⟨sub', hso, hpad'⟩ := runSubs_startOpenProg h.padReq hi hw r
    exact stepAgrees_openReady_case (flag := true)
      (upd := fun pub => pub.insert (.openReady i w r) true) hi hw hvnone hpr hpi hpr' hpad'
      (by rw [markOpenStarted_contains, ite_eq_left ⟨rfl, rfl, rfl⟩])
      (h.emit_openReady hi hw r (h.pub_none_of_view_none (key := .openReady i w r) hi hvnone) hpad')
      (fun pub => by simp [handle_startOpen_honest st.party pub hi w r, hg, runSubs_map, hso])
      (PubState.get_insert_self rfl (s.view i))

private theorem stepAgrees_broadcast (h : RelayInv cap κ C s st sub)
    (hn : n = 1 → C.Nonempty ∨ cap κ = 0) {q : AuthGMWNetQ n} {key : AuthGMWBCKey n}
    (hq : q.bcKey = some key) : StepAgrees cap κ C s st sub (.step q) := by
  by_cases hc : key.sender ∉ C ∧ key.valid κ (cap κ) = true
  · obtain ⟨⟨hi, hv⟩, b, rfl⟩ := And.intro hc (exists_eq_netQ hq)
    cases hvg : (s.view key.sender).get key with
    | some b₀ =>
      obtain ⟨_, hrep⟩ := handle_repeat (κ := κ) (c := cap κ) (p := st.party) hi hvg
        (fun i w r he => by
          subst he
          exact (h.openStarted i hi w r).mpr
            ((admits_of_get hvg : b₀ = true) ▸ h.view_shared hi hi hvg)) b
      exact stepAgrees_broadcast_pure hi hv (by rw [hrep, runSubs_pure]) hvg
        (by simp [relayEstablish, hvg, runRelay_pure]) (h.emit_repeat hi hv hvg)
    | none =>
      cases key with
      | syncChallenge sk =>
        exact stepAgrees_sync_of h hi hv rfl (fun _ => rfl) (fun _ _ _ he => by cases he)
          (h.pub_none_of_view_none (key := .syncChallenge sk) hi hvg) hvg _
          (preservesPad_challengeProg κ sk _) (handle_syncChallenge hv hi hvg b)
          (handle_syncChallenge hv hi (h.pub_none_of_view_none hi hvg) false)
          (by simp [relayEstablish, hvg, PubState.ready, netQ])
      | syncResponse sk =>
        dsimp only [AuthGMWBCKey.sender] at hvg hi
        cases hch : (s.view sk.sender).syncChallenge.lookup sk with
        | none =>
          exact stepAgrees_broadcast_pure (key := .syncResponse sk) hi hv
            (by simpa only [netQ, AuthGMWBCKey.sender, handle_unready_resp hvg hch b] using
              runSubs_pure cap κ C _ sub) hvg
            (by simp only [relayEstablish, AuthGMWBCKey.sender, hvg, PubState.ready, hch,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte, runRelay_pure]) h
        | some ch =>
          obtain ⟨_, _, hpush, hch₁, h₁⟩ := runRelay_pushChallenge h hi hch
          have hpnone := h₁.pub_none_of_view_none (key := .syncResponse sk) hi hvg
          exact stepAgrees_sync_of h₁ hi hv
            (by simp only [AuthGMWBCKey.sender, PubState.ready, hch, Option.isSome_some])
            (fun _ => rfl) (fun _ _ _ he => by cases he) hpnone hvg _
            (preservesPad_respondProg κ (cap κ) _ sk ch _)
            (handle_syncRespond hv hi hvg hch b) (handle_syncRespond hv hi hpnone hch₁ false)
            (by simp only [relayEstablish, AuthGMWBCKey.sender, hvg, PubState.ready, hch,
              Option.isSome_some, ↓reduceIte, Option.getD_some, runRelay_bind, hpush, PMF.pure_bind,
              netQ])
      | openReady i w r => exact stepAgrees_openReady h hn hi (of_decide_eq_true hv) r hvg b
  · exact stepAgrees_of_pure h (by simp only [authGMWBCNetHandle, hq, ite_eq_right hc,
      runSlots_pure]) (by simp only [relayOuter, hq, ite_eq_right hc])

/-- `StepAgrees` holds for every scheduling query whenever `n = 1 → C.Nonempty ∨ cap κ = 0`. -/
theorem stepAgrees (h : RelayInv cap κ C s st sub) (hn : n = 1 → C.Nonempty ∨ cap κ = 0)
    (q : AuthGMWBCNetQ n) : StepAgrees cap κ C s st sub q := by
  cases q with
  | step q =>
    cases hq : q.bcKey with
    | none => exact stepAgrees_private h hq
    | some _ => exact stepAgrees_broadcast h hn hq
  | recv i key =>
    by_cases hc : i ∉ C ∧ key.valid κ (cap κ) = true
    · exact stepAgrees_of_pure (h.receive i key) (runSlots_recv hc.1 hc.2 st.party s sub)
        (by simp only [relayOuter, ite_eq_left hc])
    · exact stepAgrees_of_pure h (by simp only [authGMWBCNetHandle, ite_eq_right hc,
        runSlots_pure]) (by simp only [relayOuter, ite_eq_right hc])

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
