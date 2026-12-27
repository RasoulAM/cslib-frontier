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

For each message key of `multiHComHybridWordOfBC` this module specializes the shared `MultiBCSid`
agreed-bit API (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast/MultiAgreedBit.lean`)
and reads off, from the state of `fMultiBCWord`, the one bit that every party polling the key's
session will see (`agreedBit`): the submitted bit of an honest sender, or the latched outcome of a
corrupted one (#1212). The bit is write-once under every activation, no activation by the adversary
changes the bit of an honest sender, and an honest send fixes it. These facts, together with the
session invariant `BroadcastInv`, are the agreement and validity properties of broadcast that a
security proof of the protocol uses.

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

/-! ### One broadcast session and state invariant -/

/-- Invariant of one broadcast session with sender status `corrupt`: the status is as declared, and
an honest sender's outcome is its submission, which carries one bit. -/
abbrev SessionInv {n : ℕ} (corrupt : Bool) (s : BroadcastState n (List Bool)) : Prop :=
  MultiBroadcast.SessionInv corrupt s

/-- The payload agreed on in a session: the submission of an honest sender, or the latched outcome
of a corrupted one. -/
@[expose] def sessionPayload {n : ℕ} (corrupt : Bool) (s : BroadcastState n (List Bool)) :
    Option (List Bool) :=
  MultiBroadcast.sessionPayload corrupt s

/-- Invariant of the `fMultiBCWord` state at session-index cap `c` under corruption set `C`. -/
abbrev BroadcastInv {n : ℕ} (C : Finset (Fin n)) (c : ℕ) (s : MultiBCState n) : Prop :=
  MultiBroadcast.BroadcastInv C c s

/-- The bit agreed on in the broadcast session of `key`, if the agreed payload is one bit. -/
@[expose] def agreedBit {n : ℕ} (C : Finset (Fin n)) (κ : ℕ) (s : MultiBCState n)
    (key : MultiHComBCKey n) : Option Bool :=
  MultiBroadcast.agreedBit C s (key.bcSid κ)

/-- The initial `fMultiBCWord` state satisfies the invariant. -/
theorem BroadcastInv.init {n : ℕ} (C : Finset (Fin n)) (c : ℕ) :
    BroadcastInv C c (MultiBCState.init c 1 C) :=
  MultiBroadcast.BroadcastInv.init C c

/-- No bit is agreed on initially. -/
theorem agreedBit_init {n : ℕ} (C : Finset (Fin n)) (κ c : ℕ) (key : MultiHComBCKey n) :
    agreedBit C κ (MultiBCState.init c 1 C) key = none :=
  MultiBroadcast.agreedBit_init C c (key.bcSid κ)

/-- Party inputs preserve the invariant, provided honest senders submit one bit. -/
theorem BroadcastInv.onInput {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (h : BroadcastInv C c s) (i : Fin n) (q : MultiBCInput n)
    (hq : ∀ m, q.2 = .broadcast m → i = q.1.sender → i ∉ C → ∃ b, m = [b]) :
    BroadcastInv C c (s.onInput i q).2 :=
  MultiBroadcast.BroadcastInv.onInput h i q hq

/-- Backdoor queries preserve the invariant. -/
theorem BroadcastInv.onBackdoor {n c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (h : BroadcastInv C c s) (q : MultiBCBackQ n) : BroadcastInv C c (s.onBackdoor q).2 :=
  MultiBroadcast.BroadcastInv.onBackdoor h q

/-- An agreed bit persists under every party input. -/
theorem agreedBit_onInput_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n} (i : Fin n)
    (q : MultiBCInput n) {key : MultiHComBCKey n} {b : Bool} (h : agreedBit C κ s key = some b) :
    agreedBit C κ (s.onInput i q).2 key = some b :=
  MultiBroadcast.agreedBit_onInput_of_some i q h

/-- An agreed bit persists under every backdoor query. -/
theorem agreedBit_onBackdoor_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (q : MultiBCBackQ n) {key : MultiHComBCKey n} {b : Bool}
    (h : agreedBit C κ s key = some b) : agreedBit C κ (s.onBackdoor q).2 key = some b :=
  MultiBroadcast.agreedBit_onBackdoor_of_some q h

/-- Inputs of any party other than an honest sender do not change the session's agreed bit. -/
theorem agreedBit_onInput_of_ne_sender {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    {key : MultiHComBCKey n} {i : Fin n} (hi : key.sender ∉ C → i ≠ key.sender)
    (q : MultiBCInput n) : agreedBit C κ (s.onInput i q).2 key = agreedBit C κ s key :=
  MultiBroadcast.agreedBit_onInput_of_ne_sender s hi q

/-- Backdoor queries do not change the agreed bit of an honest sender. -/
theorem agreedBit_onBackdoor_of_honest {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    (q : MultiBCBackQ n) {key : MultiHComBCKey n} (hkey : key.sender ∉ C) :
    agreedBit C κ (s.onBackdoor q).2 key = agreedBit C κ s key :=
  MultiBroadcast.agreedBit_onBackdoor_of_honest s q hkey

/-- Polling changes no agreed bit. -/
theorem agreedBit_poll {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n) (i : Fin n)
    (k : MultiBCSid n) (key : MultiHComBCKey n) :
    agreedBit C κ (s.onInput i (k, .poll)).2 key = agreedBit C κ s key :=
  MultiBroadcast.agreedBit_poll s i k (key.bcSid κ)

/-- A bit delivered to any poll of the session of `key` is the agreed bit. -/
theorem agreedBit_of_poll {n κ c : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C c s) {i : Fin n} {key : MultiHComBCKey n} {b : Bool}
    (h : multiHComBCReadBit (s.onInput i (key.bcSid κ, .poll)).1 = some b) :
    agreedBit C κ s key = some b :=
  MultiBroadcast.agreedBit_of_poll hs h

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
    exact MultiBroadcast.agreedBit_send_self (sid := key'.bcSid κ) hs hkey hcap b
  · have hne : key'.bcSid κ ≠ key.bcSid κ := fun h => he (MultiHComBCKey.bcSid_injOn hr' hr h)
    rw [ite_eq_right he]
    exact (MultiBroadcast.agreedBit_send (sid := key.bcSid κ) hs hkey hcap b (key'.bcSid κ)).trans
      (ite_eq_right hne)

end Cslib.Crypto.Protocols.UC.MultiHComBroadcast

end
