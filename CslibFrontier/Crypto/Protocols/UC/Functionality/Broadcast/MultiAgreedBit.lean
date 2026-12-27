/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Agreed Broadcast Bits and One-Bit Helpers for `fMultiBCWord`

Shared one-bit broadcast payload cap (`multiBCBitMsgCap`), payload-bit reader (`multiBCReadBit`),
polynomial-time port helpers (`computable_multiBCReadBit`, `computable_multiBCInput`), session
invariants (`MultiBroadcast.SessionInv`, `MultiBroadcast.BroadcastInv`), and `MultiBCSid`-indexed
agreed-bit API (`MultiBroadcast.agreedBit`) for protocols built over `fMultiBCWord` (#1212).

For any `MultiBCSid n` session of `fMultiBCWord`, `MultiBroadcast.agreedBit` reads off the single
bit every party polling that session can receive: the submitted bit of an honest sender, or the
latched outcome of a corrupted one. The bit is write-once under every party and backdoor
activation, inputs of parties other than an honest sender and backdoor queries leave an honest
sender's agreed bit unchanged, every delivered bit equals `agreedBit`, and an honest send fixes its
session without altering any other `MultiBCSid n`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiBCBitMsgCap`, `Cslib.Crypto.Protocols.UC.multiBCReadBit`:
  one-bit payload length cap and delivered-bit reader.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.SessionInv`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.sessionPayload`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.BroadcastInv`: per-session and per-state invariants.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit`: the bit agreed on in a `MultiBCSid n`
  session.

## Main results

* `Cslib.Crypto.Protocols.UC.multiBCReadBit_eq_some`: characterization of a delivered one-bit reply.
* `Cslib.Crypto.Protocols.UC.computable_multiBCReadBit`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCInput`: polynomial-time bit reading and slot-`0`
  input construction.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.BroadcastInv.init`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.BroadcastInv.onInput`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.BroadcastInv.onBackdoor`: invariant preservation.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_init`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_onInput_of_some`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_onBackdoor_of_some`: initial emptiness and
  write-once persistence of agreed bits.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_onInput_of_ne_sender`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_onBackdoor_of_honest`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_poll`: non-interference under non-sender
  inputs, backdoor queries, and polls.
* `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_of_poll`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_send_self`,
  `Cslib.Crypto.Protocols.UC.MultiBroadcast.agreedBit_send`: delivery soundness and single-session
  honest send.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### One-bit payload cap, bit reader, and polynomial-time port helpers -/

/-- Payload length cap for one-bit `fMultiBCWord` sessions (`msgCap _ = 1`). -/
abbrev multiBCBitMsgCap : ℕ → ℕ := fun _ => 1

/-- The one-bit payload carried by a delivered broadcast; anything else reads as silence. -/
@[expose] def multiBCReadBit : Option (BroadcastOutput (List Bool)) → Option Bool
  | some (.delivered (some [b])) => some b
  | _ => none

/-- A delivered reply carries bit `b` iff its payload is `some [b]`. -/
theorem multiBCReadBit_eq_some {m : Option (List Bool)} {b : Bool} :
    multiBCReadBit (some (.delivered m)) = some b ↔ m = some [b] := by
  rcases m with _ | (_ | ⟨a, _ | _⟩) <;> simp [multiBCReadBit]

section PolyTime

open Turing.MultiTapeTM

variable {n : ℕ} {γ : Type} {enc : γ ↪ List Bool}

/-- The bit read from a broadcast reply is computable in polynomial time. -/
@[fun_prop]
theorem computable_multiBCReadBit {r : γ → Option (BroadcastOutput (List Bool))} [NeZero n]
    (hr : ComputableInPolyTime r enc (multiBCPartyPort n).reply) :
    ComputableInPolyTime (fun x => multiBCReadBit (r x)) enc (encSilentOption encBool) := by
  have hbody : ComputableInPolyTime
      (fun p : γ × BroadcastOutput (List Bool) => BroadcastOutput.equivOption (List Bool) p.2)
      (encProd enc (multiBCInputPort n).reply) (encSilentOption encBits) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun _ => rfl
  have hflat := ComputableInPolyTime.optionElimWithInput
    (body := fun _ o => BroadcastOutput.equivOption (List Bool) o) hr (.const none) hbody
  have hbit : ComputableInPolyTime (fun p : γ × List Bool =>
      if p.2 = [true] then some true else if p.2 = [false] then some false else none)
      (encProd enc encBits) (encSilentOption encBool) := by realize_ppt
  refine (ComputableInPolyTime.optionElimWithInput (body := fun _ m =>
    if m = [true] then some true else if m = [false] then some false else none)
    hflat (.const none) hbit).of_enc_eq fun x => ?_
  rcases r x with _ | ⟨_ | ⟨_ | ⟨_ | _, _ | _⟩⟩⟩ <;> rfl

/-- Addressing a broadcast session with a poll (`none`) or a payload (`some m`) is computable in
polynomial time. -/
theorem computable_multiBCInput [NeZero n] {i : γ → Fin n} {sid : γ → MultiBCSid n}
    {x : γ → Option (List Bool)} (hi : ComputableInPolyTime i enc (encFinEnum (Fin n)))
    (hsid : ComputableInPolyTime sid enc (encMultiBCSid n))
    (hx : ComputableInPolyTime x enc (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun a => (i a, (sid a, (BroadcastInput.equivOption (List Bool)).symm (x a)))) enc
      (multiBCPartyPort n).query := by
  have hx' : ComputableInPolyTime
      (fun a => (BroadcastInput.equivOption (List Bool)).symm (x a)) enc
      (broadcastInputPort Decoder.bits).query := hx.of_enc_eq fun a => by cases x a <;> rfl
  exact (hi.prod (hsid.prod hx')).of_enc_eq fun _ => rfl

end PolyTime

namespace MultiBroadcast

/-! ### One broadcast session -/

/-- Invariant of one broadcast session with sender status `corrupt`: the status is as declared, and
an honest sender's outcome is its submission, which carries one bit. -/
structure SessionInv {n : ℕ} (corrupt : Bool) (s : BroadcastState n (List Bool)) : Prop where
  /-- The recorded corruption status. -/
  status : s.senderCorrupt = corrupt
  /-- An honest sender's outcome is its submission. -/
  outcome : corrupt = false → ∀ o, s.outcome = some o → o.isSome = true ∧ s.submitted = o
  /-- Honest submissions carry one bit. -/
  oneBit : corrupt = false → ∀ m, s.submitted = some m → ∃ b, m = [b]

/-- The payload agreed on in a session: the submission of an honest sender, or the latched outcome
of a corrupted one. -/
@[expose] def sessionPayload {n : ℕ} (corrupt : Bool) (s : BroadcastState n (List Bool)) :
    Option (List Bool) :=
  if corrupt then s.outcome.join else s.submitted

private theorem SessionInv.onInput {n : ℕ} {corrupt : Bool} {s : BroadcastState n (List Bool)}
    (h : SessionInv corrupt s) (sender i : Fin n) (x : BroadcastInput (List Bool))
    (hx : ∀ m, x = .broadcast m → i = sender → corrupt = false → ∃ b, m = [b]) :
    SessionInv corrupt (s.onInput sender i x).2 := by
  cases x with
  | poll => dsimp only [BroadcastState.onInput]; split_ifs <;> exact h
  | broadcast m =>
    dsimp only [BroadcastState.onInput]
    split_ifs with hc
    · obtain ⟨hi, _, ho⟩ := hc
      refine ⟨h.status, fun _ o hs => ?_, fun hcor m' hm => ?_⟩
      · dsimp only at hs; rw [hs] at ho; cases ho
      · obtain rfl := Option.some.inj hm
        exact hx m rfl hi hcor
    · exact h

private theorem SessionInv.onBackdoor {n : ℕ} {corrupt : Bool} {s : BroadcastState n (List Bool)}
    (h : SessionInv corrupt s) (q : BroadcastBackQ n (List Bool)) :
    SessionInv corrupt (s.onBackdoor q).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases q with
  | poll => exact ⟨h1, h2, h3⟩
  | finalize =>
    dsimp only [BroadcastState.onBackdoor]
    cases hs : s.submitted with
    | none => exact ⟨h1, h2, h3⟩
    | some m =>
      dsimp only
      split_ifs
      · refine ⟨h1, fun _ o ho => ?_, fun hf m' hm => h3 hf m' (hs.trans hm)⟩
        obtain rfl := Option.some.inj ho
        exact ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3⟩
  | corruptBroadcast m =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs with hc
    · refine ⟨h1, fun hf => ?_, h3⟩
      rw [h1, hf] at hc
      cases hc.1
    · exact ⟨h1, h2, h3⟩
  | deliver i =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs <;> exact ⟨h1, h2, h3⟩

private theorem payload_of_stepRel {n : ℕ} {corrupt : Bool} {s₁ s₂ : BroadcastState n (List Bool)}
    (hrel : BroadcastStepRel s₁ s₂) {m : List Bool}
    (h : sessionPayload corrupt s₁ = some m) : sessionPayload corrupt s₂ = some m := by
  cases corrupt with
  | false =>
    simp only [sessionPayload, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hrel.submitted_mono m h
  | true =>
    simp only [sessionPayload, ↓reduceIte, Option.join_eq_some_iff] at h ⊢
    exact hrel.outcome_mono (some m) h

/-! ### All sessions of `fMultiBCWord` -/

/-- Invariant of the `fMultiBCWord` state at session-index cap `c` under corruption set `C`. -/
structure BroadcastInv {n : ℕ} (C : Finset (Fin n)) (c : ℕ) (s : MultiBCState n) : Prop where
  /-- The session-index cap is the initialized one. -/
  cap_eq : s.cap = c
  /-- Payloads carry at most one bit. -/
  msgCap_eq : s.msgCap = 1
  /-- Every session, touched or not, satisfies `SessionInv`. -/
  session : ∀ k : MultiBCSid n, SessionInv (decide (k.sender ∈ C)) (s.getSession k)

/-- The bit agreed on in broadcast session `sid`, if the agreed payload carries one bit. -/
@[expose] def agreedBit {n : ℕ} (C : Finset (Fin n)) (s : MultiBCState n)
    (sid : MultiBCSid n) : Option Bool :=
  multiBCReadBit
    (some (.delivered (sessionPayload (decide (sid.sender ∈ C)) (s.getSession sid))))

/-- The initial `fMultiBCWord` state satisfies the invariant. -/
theorem BroadcastInv.init {n : ℕ} (C : Finset (Fin n)) (c : ℕ) :
    BroadcastInv C c (MultiBCState.init c 1 C) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩⟩

/-- No bit is agreed on initially. -/
theorem agreedBit_init {n : ℕ} (C : Finset (Fin n)) (c : ℕ) (sid : MultiBCSid n) :
    agreedBit C (MultiBCState.init c 1 C) sid = none := by
  dsimp only [agreedBit, sessionPayload]
  split_ifs <;> rfl

private theorem fields_onInput {n : ℕ} (i : Fin n) (q : MultiBCInput n) (s : MultiBCState n) :
    (s.onInput i q).2.cap = s.cap ∧ (s.onInput i q).2.msgCap = s.msgCap := by
  dsimp only [MultiBCState.onInput]
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem fields_onBackdoor {n : ℕ} (q : MultiBCBackQ n) (s : MultiBCState n) :
    (s.onBackdoor q).2.cap = s.cap ∧ (s.onBackdoor q).2.msgCap = s.msgCap := by
  dsimp only [MultiBCState.onBackdoor]
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- Party inputs preserve the invariant, provided honest senders submit one bit. -/
theorem BroadcastInv.onInput {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (h : BroadcastInv C c s) (i : Fin n) (q : MultiBCInput n)
    (hq : ∀ m, q.2 = .broadcast m → i = q.1.sender → i ∉ C → ∃ b, m = [b]) :
    BroadcastInv C c (s.onInput i q).2 := by
  obtain ⟨hc, hm⟩ := fields_onInput i q s
  refine ⟨hc.trans h.cap_eq, hm.trans h.msgCap_eq, fun k => ?_⟩
  rw [MultiBCState.getSession_onInput i q.1 k q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    exact (h.session _).onInput _ i q.2 fun m hx hi hf =>
      hq m hx hi (hi ▸ of_decide_eq_false hf)
  · exact h.session k

/-- Backdoor queries preserve the invariant. -/
theorem BroadcastInv.onBackdoor {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (h : BroadcastInv C c s) (q : MultiBCBackQ n) : BroadcastInv C c (s.onBackdoor q).2 := by
  obtain ⟨hc, hm⟩ := fields_onBackdoor q s
  refine ⟨hc.trans h.cap_eq, hm.trans h.msgCap_eq, fun k => ?_⟩
  rw [MultiBCState.getSession_onBackdoor q.1 k q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    exact (h.session _).onBackdoor q.2
  · exact h.session k

/-- An agreed bit persists under every party input. -/
theorem agreedBit_onInput_of_some {n : ℕ} {C : Finset (Fin n)} {s : MultiBCState n} (i : Fin n)
    (q : MultiBCInput n) {sid : MultiBCSid n} {b : Bool} (h : agreedBit C s sid = some b) :
    agreedBit C (s.onInput i q).2 sid = some b := by
  rw [agreedBit, multiBCReadBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    exact payload_of_stepRel (broadcastStepRel_onInput _ i q.2 _) h
  · exact h

/-- An agreed bit persists under every backdoor query. -/
theorem agreedBit_onBackdoor_of_some {n : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (q : MultiBCBackQ n) {sid : MultiBCSid n} {b : Bool} (h : agreedBit C s sid = some b) :
    agreedBit C (s.onBackdoor q).2 sid = some b := by
  rw [agreedBit, multiBCReadBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    exact payload_of_stepRel (broadcastStepRel_onBackdoor q.2 _) h
  · exact h

/-- Inputs of any party other than an honest sender do not change the session's agreed bit. -/
theorem agreedBit_onInput_of_ne_sender {n : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    {sid : MultiBCSid n} {i : Fin n} (hi : sid.sender ∉ C → i ≠ sid.sender)
    (q : MultiBCInput n) : agreedBit C (s.onInput i q).2 sid = agreedBit C s sid := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    by_cases hsid : q.1.sender ∈ C
    · simp only [sessionPayload, hsid, decide_true, ↓reduceIte,
        BroadcastState.onInput_outcome_eq]
    · have hne : i ≠ q.1.sender := hi hsid
      simp only [sessionPayload, hsid, decide_false, Bool.false_eq_true, ↓reduceIte,
        BroadcastState.onInput_submitted_of_ne hne]
  · rfl

/-- Backdoor queries do not change the agreed bit of an honest sender. -/
theorem agreedBit_onBackdoor_of_honest {n : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    (q : MultiBCBackQ n) {sid : MultiBCSid n} (hsid : sid.sender ∉ C) :
    agreedBit C (s.onBackdoor q).2 sid = agreedBit C s sid := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · obtain ⟨_, _, rfl⟩ := hk
    simp only [sessionPayload, hsid, decide_false, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onBackdoor_submitted_eq]
  · rfl

/-- Polling changes no agreed bit. -/
theorem agreedBit_poll {n : ℕ} {C : Finset (Fin n)} (s : MultiBCState n) (i : Fin n)
    (k sid : MultiBCSid n) :
    agreedBit C (s.onInput i (k, .poll)).2 sid = agreedBit C s sid := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i k _ .poll s]
  split_ifs with hk
  · have hp : ((s.getSession k).onInput k.sender i .poll).2 = s.getSession k := by
      dsimp only [BroadcastState.onInput]; split_ifs <;> rfl
    rw [hp, hk.2.2]
  · rfl

/-- A bit delivered to any poll of `sid` is the agreed bit. -/
theorem agreedBit_of_poll {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {i : Fin n} {sid : MultiBCSid n} {b : Bool}
    (h : multiBCReadBit (s.onInput i (sid, .poll)).1 = some b) :
    agreedBit C s sid = some b := by
  dsimp only [MultiBCState.onInput] at h
  split_ifs at h with hk
  · dsimp only [BroadcastState.onInput] at h
    split_ifs at h with hi
    · cases ho : (s.getSession sid).outcome with
      | none => rw [ho] at h; cases h
      | some o =>
        rw [ho] at h
        obtain rfl : o = some [b] := multiBCReadBit_eq_some.mp h
        rw [agreedBit, multiBCReadBit_eq_some, sessionPayload]
        split_ifs with hc
        · rw [ho]; rfl
        · exact ((hs.session sid).outcome (Bool.eq_false_of_not_eq_true hc) _ ho).2
    · cases h
  · cases h

/-- An honest send in an in-cap session fixes its own agreed bit, unless one was agreed on before.
-/
theorem agreedBit_send_self {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {sid : MultiBCSid n} (hsid : sid.sender ∉ C)
    (hcap : sid.sid < c) (b : Bool) :
    agreedBit C (s.onInput sid.sender (sid, .broadcast [b])).2 sid =
      some ((agreedBit C s sid).getD b) := by
  cases ha : agreedBit C s sid with
  | some b' => exact agreedBit_onInput_of_some _ _ ha
  | none =>
    have hsub : (s.getSession sid).submitted = none := by
      cases hm : (s.getSession sid).submitted with
      | none => rfl
      | some m =>
        obtain ⟨b', rfl⟩ := (hs.session sid).oneBit (decide_eq_false hsid) m hm
        simp [agreedBit, sessionPayload, hsid, hm, multiBCReadBit] at ha
    have hout : (s.getSession sid).outcome = none := by
      cases ho : (s.getSession sid).outcome with
      | none => rfl
      | some o =>
        obtain ⟨h1, h2⟩ := (hs.session sid).outcome (decide_eq_false hsid) o ho
        rw [← h2, hsub] at h1
        cases h1
    rw [Option.getD_none, agreedBit, multiBCReadBit_eq_some,
      MultiBCState.getSession_onInput _ sid _ _ s]
    rw [ite_eq_left ⟨hs.cap_eq ▸ hcap, by simp [bcInputFits, hs.msgCap_eq], rfl⟩]
    simp only [sessionPayload, hsid, decide_false, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onInput]
    rw [ite_eq_left ⟨trivial, by rw [hsub]; rfl, by rw [hout]; rfl⟩]

/-- An honest send in an in-cap session fixes its own agreed bit (unless one was agreed on before)
and leaves every other session's agreed bit unchanged. -/
theorem agreedBit_send {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {sid : MultiBCSid n} (hsid : sid.sender ∉ C)
    (hcap : sid.sid < c) (b : Bool) (sid' : MultiBCSid n) :
    agreedBit C (s.onInput sid.sender (sid, .broadcast [b])).2 sid' =
      if sid' = sid then some ((agreedBit C s sid).getD b) else agreedBit C s sid' := by
  by_cases he : sid' = sid
  · subst he
    rw [ite_eq_left rfl]
    exact agreedBit_send_self hs hsid hcap b
  · simp only [agreedBit, MultiBCState.getSession_onInput, he, and_false, ↓reduceIte]

end MultiBroadcast

end Cslib.Crypto.Protocols.UC

end
