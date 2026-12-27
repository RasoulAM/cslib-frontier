/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Keys

/-!
# Agreed Broadcast Bits of `fMultiBCWord` Sessions

For each message key of `multiHComHybridWordOfBC` this module reads off, from the state of
`fMultiBCWord`, the one bit that every party polling the key's session will see (`agreedBit`): the
submitted bit of an honest sender, or the latched outcome of a corrupted one (#1212). The bit is
write-once under every activation, no activation by the adversary changes the bit of an honest
sender, and an honest send fixes it. These facts, together with the session invariant
`BroadcastInv`, are the agreement and validity properties of broadcast that a security proof of the
protocol uses.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.SessionInv`,
  `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.BroadcastInv`: per-session and per-state invariants.
* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit`: the bit agreed on in a key's session.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_onInput_of_some`,
  `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_onBackdoor_of_some`: agreed bits
  persist.
* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_onInput_of_ne_sender`,
  `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_onBackdoor_of_honest`: inputs of parties
  other than an honest sender, and backdoor queries, cannot change a session's agreed bit.
* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_send`: effect of an honest send.
* `Cslib.Crypto.Protocols.UC.MultiHComBroadcast.agreedBit_of_poll`: every delivered bit is the
  agreed bit.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComBroadcast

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

private theorem payload_onInput {n : ℕ} {corrupt : Bool} {s : BroadcastState n (List Bool)}
    (sender i : Fin n) (x : BroadcastInput (List Bool)) {m : List Bool}
    (h : sessionPayload corrupt s = some m) :
    sessionPayload corrupt (s.onInput sender i x).2 = some m := by
  cases x with
  | poll => dsimp only [BroadcastState.onInput]; split_ifs <;> exact h
  | broadcast m' =>
    dsimp only [BroadcastState.onInput]
    split_ifs with hc
    · cases corrupt
      · simp only [sessionPayload, Bool.false_eq_true, ↓reduceIte] at h
        rw [h] at hc
        cases hc.2.1
      · exact h
    · exact h

private theorem payload_onBackdoor {n : ℕ} {corrupt : Bool} {s : BroadcastState n (List Bool)}
    (q : BroadcastBackQ n (List Bool)) {m : List Bool}
    (h : sessionPayload corrupt s = some m) :
    sessionPayload corrupt (s.onBackdoor q).2 = some m := by
  cases corrupt with
  | false =>
    simp only [sessionPayload, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onBackdoor_submitted_eq] at h ⊢
    exact h
  | true =>
    simp only [sessionPayload, ↓reduceIte] at h ⊢
    have ho : s.outcome = some (some m) := Option.join_eq_some_iff.mp h
    cases q with
    | poll => exact h
    | finalize =>
      dsimp only [BroadcastState.onBackdoor]
      cases s.submitted <;> simp [ho]
    | corruptBroadcast _ | deliver _ => simp [BroadcastState.onBackdoor, ho]

/-! ### All sessions of `fMultiBCWord` -/

/-- Invariant of the `fMultiBCWord` state at session-index cap `c` under corruption set `C`. -/
structure BroadcastInv {n : ℕ} (C : Finset (Fin n)) (c : ℕ) (s : MultiBCState n) : Prop where
  /-- The session-index cap is the initialized one. -/
  cap_eq : s.cap = c
  /-- Payloads carry at most one bit. -/
  msgCap_eq : s.msgCap = 1
  /-- Every session, touched or not, satisfies `SessionInv`. -/
  session : ∀ k : MultiBCSid n, SessionInv (decide (k.sender ∈ C)) (s.getSession k)

/-- The bit agreed on in the broadcast session of `key`, if the agreed payload is one bit. -/
@[expose] def agreedBit {n : ℕ} (C : Finset (Fin n)) (κ : ℕ) (s : MultiBCState n)
    (key : MultiHComBCKey n) : Option Bool :=
  multiHComBCReadBit
    (some (.delivered (sessionPayload (decide (key.sender ∈ C)) (s.getSession (key.bcSid κ)))))

private theorem readBit_eq_some {m : Option (List Bool)} {b : Bool} :
    multiHComBCReadBit (some (.delivered m)) = some b ↔ m = some [b] := by
  rcases m with _ | (_ | ⟨a, _ | _⟩) <;> simp [multiHComBCReadBit]

/-- The initial `fMultiBCWord` state satisfies the invariant. -/
theorem BroadcastInv.init {n : ℕ} (C : Finset (Fin n)) (c : ℕ) :
    BroadcastInv C c (MultiBCState.init c 1 C) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩⟩

/-- No bit is agreed on initially. -/
theorem agreedBit_init {n : ℕ} (C : Finset (Fin n)) (κ c : ℕ) (key : MultiHComBCKey n) :
    agreedBit C κ (MultiBCState.init c 1 C) key = none := by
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
theorem agreedBit_onInput_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n} (i : Fin n)
    (q : MultiBCInput n) {key : MultiHComBCKey n} {b : Bool} (h : agreedBit C κ s key = some b) :
    agreedBit C κ (s.onInput i q).2 key = some b := by
  rw [agreedBit, readBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · rw [hk.2.2] at h
    exact payload_onInput _ i q.2 h
  · exact h

/-- An agreed bit persists under every backdoor query. -/
theorem agreedBit_onBackdoor_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (q : MultiBCBackQ n) {key : MultiHComBCKey n} {b : Bool}
    (h : agreedBit C κ s key = some b) : agreedBit C κ (s.onBackdoor q).2 key = some b := by
  rw [agreedBit, readBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · rw [← hk.2.2]
    exact payload_onBackdoor q.2 h
  · exact h

/-- Inputs of any party other than an honest sender do not change the session's agreed bit. -/
theorem agreedBit_onInput_of_ne_sender {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    {key : MultiHComBCKey n} {i : Fin n} (hi : key.sender ∉ C → i ≠ key.sender)
    (q : MultiBCInput n) : agreedBit C κ (s.onInput i q).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · by_cases hkey : key.sender ∈ C
    · simp only [sessionPayload, hkey, decide_true, ↓reduceIte,
        BroadcastState.onInput_outcome_eq, hk.2.2]
    · have hne : i ≠ q.1.sender := fun he =>
        hi hkey (he.trans (congrArg MultiBCSid.sender hk.2.2.symm))
      simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
        BroadcastState.onInput_submitted_of_ne hne, hk.2.2]
  · rfl

/-- Backdoor queries do not change the agreed bit of an honest sender. -/
theorem agreedBit_onBackdoor_of_honest {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    (q : MultiBCBackQ n) {key : MultiHComBCKey n} (hkey : key.sender ∉ C) :
    agreedBit C κ (s.onBackdoor q).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onBackdoor_submitted_eq, hk.2.2]
  · rfl

/-- Polling changes no agreed bit. -/
theorem agreedBit_poll {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n) (i : Fin n)
    (k : MultiBCSid n) (key : MultiHComBCKey n) :
    agreedBit C κ (s.onInput i (k, .poll)).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i k _ .poll s]
  split_ifs with hk
  · have hp : ((s.getSession k).onInput k.sender i .poll).2 = s.getSession k := by
      dsimp only [BroadcastState.onInput]; split_ifs <;> rfl
    rw [hp, hk.2.2]
  · rfl

/-- A bit delivered to any poll of the session of `key` is the agreed bit. -/
theorem agreedBit_of_poll {n κ c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {i : Fin n} {key : MultiHComBCKey n} {b : Bool}
    (h : multiHComBCReadBit (s.onInput i (key.bcSid κ, .poll)).1 = some b) :
    agreedBit C κ s key = some b := by
  dsimp only [MultiBCState.onInput] at h
  split_ifs at h with hk
  · dsimp only [BroadcastState.onInput] at h
    split_ifs at h with hi
    · cases ho : (s.getSession (key.bcSid κ)).outcome with
      | none => rw [ho] at h; cases h
      | some o =>
        rw [ho] at h
        have ho' : o = some [b] := readBit_eq_some.mp h
        subst ho'
        rw [agreedBit, readBit_eq_some, sessionPayload]
        split_ifs with hc
        · rw [ho]; rfl
        · exact ((hs.session (key.bcSid κ)).outcome (Bool.eq_false_of_not_eq_true hc) _ ho).2
    · cases h
  · cases h

/-- An honest send in the session of a key with an in-range round fixes its agreed bit, unless
one was agreed on before, and leaves the agreed bits of all other keys with in-range rounds
unchanged. -/
theorem agreedBit_send {n κ c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {key : MultiHComBCKey n} (hkey : key.sender ∉ C)
    (hr : key.check.round < κ + 1) (hcap : key.index κ < c) (b : Bool) {key' : MultiHComBCKey n}
    (hr' : key'.check.round < κ + 1) :
    agreedBit C κ (s.onInput key.sender (key.bcSid κ, .broadcast [b])).2 key' =
      if key' = key then some ((agreedBit C κ s key).getD b) else agreedBit C κ s key' := by
  by_cases he : key' = key
  · subst he
    rw [ite_eq_left rfl]
    cases ha : agreedBit C κ s key' with
    | some b' => exact agreedBit_onInput_of_some _ _ ha
    | none =>
      have hsub : (s.getSession (key'.bcSid κ)).submitted = none := by
        cases hm : (s.getSession (key'.bcSid κ)).submitted with
        | none => rfl
        | some m =>
          obtain ⟨b', rfl⟩ := (hs.session (key'.bcSid κ)).oneBit (decide_eq_false hkey) m hm
          simp [agreedBit, sessionPayload, hkey, hm, multiHComBCReadBit] at ha
      have hout : (s.getSession (key'.bcSid κ)).outcome = none := by
        cases ho : (s.getSession (key'.bcSid κ)).outcome with
        | none => rfl
        | some o =>
          obtain ⟨h1, h2⟩ := (hs.session (key'.bcSid κ)).outcome (decide_eq_false hkey) o ho
          rw [← h2, hsub] at h1
          cases h1
      rw [Option.getD_none, agreedBit, readBit_eq_some,
        MultiBCState.getSession_onInput _ (key'.bcSid κ) _ _ s]
      rw [ite_eq_left ⟨hs.cap_eq ▸ hcap, by simp [bcInputFits, hs.msgCap_eq], rfl⟩]
      simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
        BroadcastState.onInput]
      rw [ite_eq_left ⟨rfl, by rw [hsub]; rfl, by rw [hout]; rfl⟩]
  · have hne : key'.bcSid κ ≠ key.bcSid κ := fun h =>
      he (MultiHComBCKey.bcSid_injOn hr' hr h)
    simp only [agreedBit, MultiBCState.getSession_onInput, hne, and_false, ↓reduceIte, he]

end Cslib.Crypto.Protocols.UC.MultiHComBroadcast

end
