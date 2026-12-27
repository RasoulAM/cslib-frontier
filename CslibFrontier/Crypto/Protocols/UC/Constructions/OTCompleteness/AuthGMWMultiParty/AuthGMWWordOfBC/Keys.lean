/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiAgreedBit
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Broadcast Keys and Local Transcript Views for `authGMWHybridWordOfBC`

Names the three kinds of broadcast message stored in `AuthGMWWordState.PubState` (sync challenges,
sync responses, and opening-readiness announcements), assigns each a session of `fMultiBCWord`, and
gives the pure read and record operations on one party's local copy of the broadcast transcript
(#1212). The transcript type `AuthGMWWordState.PubState n` is reused, but here it serves as a
*per-party view* filled only by that party's own broadcasts and by polls of `fMultiBCWord`, not a
globally shared state component. The one-bit payload reader `multiBCReadBit` and one-bit length
cap `multiBCBitMsgCap` are reused from `Functionality.Broadcast.MultiAgreedBit`.

## Session indices

`AuthGMWBCKey.index κ key = 3 * (mpGMWPairSlot κ key.wire key.pairSlot * n + key.peer.val) +
key.phase`, where `mpGMWPairSlot` is injective on `AuthGMWPairSlot.inBounds κ`
(`mpGMWPairSlot_inj`). The broadcaster itself is the `MultiBCSid.sender` component, and `peer`
carries the other endpoint (the sync sender for a challenge, the sync verifier for a response, and
the opening recipient for `openReady`). Hence keys satisfying `AuthGMWBCKey.inBounds κ` map
injectively to sessions (`AuthGMWBCKey.bcSid_injOn`), while valid keys have index strictly below
`authGMWBCCap n cap κ` (`AuthGMWBCKey.index_lt_cap`), which is polynomially bounded whenever `cap`
is.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCKey`: broadcast message kinds, with `AuthGMWBCKey.sender`,
  `AuthGMWBCKey.peer`, `AuthGMWBCKey.wire`, `AuthGMWBCKey.pairSlot`, `AuthGMWBCKey.phase`,
  `AuthGMWBCKey.index`, `AuthGMWBCKey.bcSid`, `AuthGMWBCKey.inBounds`, `AuthGMWBCKey.valid`, and
  `AuthGMWBCKey.admits`.
* `Cslib.Crypto.Protocols.UC.authGMWBCCap`: session-index cap of the `fMultiBCWord` slot (the
  one-bit payload length cap reuses `multiBCBitMsgCap` directly).
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.ready`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.insert`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.record`: reading and extending a local
  transcript view.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCKey.wire_lt_of_valid`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCKey.inBounds_of_valid`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCKey.index_lt_cap`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCKey.bcSid_injOn`: in-bounds keys use distinct broadcast
  sessions, and valid keys stay below the session cap.
* `Cslib.Crypto.Protocols.UC.authGMWBCCap_polynomiallyBounded`: polynomial cap growth.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get_insert`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get_insert_self`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get_record_of_some`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get_record_cases`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.get_record_self`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.ready_record`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWordState.PubState.allOpenStarted_iff`: write-once, causal
  ordering, and opening-readiness laws for local views.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Broadcast keys and session indices -/

/-- The three kinds of broadcast message replacing `AuthGMWWordState.PubState` in
`authGMWHybridWord`. -/
inductive AuthGMWBCKey (n : ℕ) : Type
  /-- `sk.verifier` announces the challenge bit of sync round `sk`. -/
  | syncChallenge (sk : AuthGMWSyncKey n)
  /-- `sk.sender` announces the masked opening response bit of sync round `sk`. -/
  | syncResponse (sk : AuthGMWSyncKey n)
  /-- Party `i` announces readiness to open wire `w` to recipient `r`. -/
  | openReady (i : Fin n) (w : ℕ) (r : Fin n)
  deriving DecidableEq, Repr

namespace AuthGMWBCKey

/-- The party that broadcasts the message named by a key. -/
@[expose] def sender {n : ℕ} : AuthGMWBCKey n → Fin n
  | syncChallenge sk => sk.verifier
  | syncResponse sk => sk.sender
  | openReady i _ _ => i

/-- The counterparty encoded in the session index alongside `sender`: the sync committer for a
challenge, the sync verifier for a response, and the recipient for `openReady`. -/
@[expose] def peer {n : ℕ} : AuthGMWBCKey n → Fin n
  | syncChallenge sk => sk.sender
  | syncResponse sk => sk.verifier
  | openReady _ _ r => r

/-- The logical wire index a broadcast key belongs to. -/
@[expose] def wire {n : ℕ} : AuthGMWBCKey n → ℕ
  | syncChallenge sk | syncResponse sk => sk.wire
  | openReady _ w _ => w

/-- The `AuthGMWPairSlot` role used to pack the non-party fields of a broadcast key via
`mpGMWPairSlot`. -/
@[expose] def pairSlot {n : ℕ} : AuthGMWBCKey n → AuthGMWPairSlot
  | syncChallenge sk | syncResponse sk => .mask sk.kind sk.round
  | openReady _ _ _ => .share

/-- Phase tag separating the three message kinds. -/
@[expose] def phase {n : ℕ} : AuthGMWBCKey n → ℕ
  | syncChallenge _ => 0
  | syncResponse _ => 1
  | openReady _ _ _ => 2

/-- Broadcast session index of a key at security parameter `κ`. -/
@[expose] def index {n : ℕ} (κ : ℕ) (key : AuthGMWBCKey n) : ℕ :=
  3 * (mpGMWPairSlot κ key.wire key.pairSlot * n + key.peer.val) + key.phase

/-- `fMultiBCWord` session of a key: its index together with its broadcaster. -/
@[expose] def bcSid {n : ℕ} (κ : ℕ) (key : AuthGMWBCKey n) : MultiBCSid n :=
  ⟨key.index κ, key.sender⟩

/-- Whether a key's round and sync-kind indices lie in range for `κ` (the minimal condition for
`bcSid` injectivity, independent of the wire cap and of `verifier ≠ sender`). -/
@[expose] def inBounds {n : ℕ} (κ : ℕ) (key : AuthGMWBCKey n) : Prop :=
  key.pairSlot.inBounds κ

/-- Whether a key names an in-range sync round (with distinct endpoints) or an in-range opening
wire. -/
@[expose] def valid {n : ℕ} (κ c : ℕ) : AuthGMWBCKey n → Bool
  | syncChallenge sk | syncResponse sk => sk.valid κ c
  | openReady _ w _ => decide (w < c)

/-- Whether bit `b` is an admissible payload: `openReady` announcements only ever carry `true`. -/
@[expose] def admits {n : ℕ} (b : Bool) : AuthGMWBCKey n → Bool
  | syncChallenge _ | syncResponse _ => true
  | openReady _ _ _ => b

private theorem phase_lt {n : ℕ} (key : AuthGMWBCKey n) : key.phase < 3 := by
  cases key <;> exact of_decide_eq_true rfl

private theorem syncKey_bounds {n κ c : ℕ} {sk : AuthGMWSyncKey n} (h : sk.valid κ c = true) :
    sk.wire < c ∧ sk.kind.inBounds κ ∧ sk.round < κ + 1 := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.2, ?_, h.1.2⟩
  cases hk : sk.kind <;> simp_all [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds]

/-- Every valid key targets a wire strictly below `c`. -/
theorem wire_lt_of_valid {n κ c : ℕ} {key : AuthGMWBCKey n} (h : key.valid κ c = true) :
    key.wire < c := by
  cases key with
  | syncChallenge _ | syncResponse _ => exact (syncKey_bounds h).1
  | openReady _ _ _ => exact of_decide_eq_true h

/-- Every valid key has in-bounds round and sync-kind indices for `κ`. -/
theorem inBounds_of_valid {n κ c : ℕ} {key : AuthGMWBCKey n} (h : key.valid κ c = true) :
    key.inBounds κ := by
  cases key with
  | syncChallenge _ | syncResponse _ => exact (syncKey_bounds h).2
  | openReady _ _ _ => trivial

private theorem eq_of_components {n : ℕ} {k₁ k₂ : AuthGMWBCKey n} (hph : k₁.phase = k₂.phase)
    (hs : k₁.sender = k₂.sender) (hp : k₁.peer = k₂.peer) (hw : k₁.wire = k₂.wire)
    (hsl : k₁.pairSlot = k₂.pairSlot) : k₁ = k₂ := by
  rcases k₁ with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases k₂ with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ <;>
    simp_all [phase, sender, peer, wire, pairSlot]

end AuthGMWBCKey

/-- Session-index cap of the `fMultiBCWord` slot of `authGMWHybridWordOfBC n cap`. -/
@[expose] def authGMWBCCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  3 * (authGMWPairCap cap κ * n)

/-- `authGMWBCCap n cap` is polynomially bounded whenever `cap` is. -/
theorem authGMWBCCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (authGMWBCCap n cap) :=
  (PolynomiallyBounded.const 3).mul
    ((authGMWPairCap_polynomiallyBounded hcap).mul (.const n))

namespace AuthGMWBCKey

/-- Every valid key has a session index strictly below `authGMWBCCap n cap κ`. -/
theorem index_lt_cap {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {key : AuthGMWBCKey n}
    (h : key.valid κ (cap κ) = true) : key.index κ < authGMWBCCap n cap κ := by
  have hslot : mpGMWPairSlot κ key.wire key.pairSlot < authGMWPairCap cap κ :=
    mpGMWPairSlot_lt (wire_lt_of_valid h) (inBounds_of_valid h)
  have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hslot)
  have hp := key.peer.isLt
  have hph := key.phase_lt
  rw [Nat.succ_mul] at hmul
  dsimp only [index, authGMWBCCap]
  omega

/-- Keys satisfying `inBounds κ` are broadcast in distinct `fMultiBCWord` sessions. -/
theorem bcSid_injOn {n κ : ℕ} {k₁ k₂ : AuthGMWBCKey n} (h₁ : k₁.inBounds κ)
    (h₂ : k₂.inBounds κ) (h : k₁.bcSid κ = k₂.bcSid κ) : k₁ = k₂ := by
  obtain ⟨hidx, hs⟩ := MultiBCSid.ext_iff.mp h
  have hph₁ := k₁.phase_lt
  have hph₂ := k₂.phase_lt
  dsimp only [bcSid, index] at hidx hs
  have hrest : mpGMWPairSlot κ k₁.wire k₁.pairSlot * n + k₁.peer.val =
      mpGMWPairSlot κ k₂.wire k₂.pairSlot * n + k₂.peer.val := by omega
  obtain ⟨hslot, hpeer⟩ := Nat.mul_add_inj_right k₁.peer.isLt k₂.peer.isLt hrest
  obtain ⟨hw, hsl⟩ := mpGMWPairSlot_inj h₁ h₂ hslot
  exact eq_of_components (by omega) hs (Fin.ext hpeer) hw hsl

end AuthGMWBCKey

/-! ### Reading and extending a local transcript view -/

namespace AuthGMWWordState.PubState

/-- The bit a transcript view records for `key`, if any (`some true` for `openReady`). -/
@[expose] def get {n : ℕ} (pub : PubState n) : AuthGMWBCKey n → Option Bool
  | .syncChallenge sk => pub.syncChallenge.lookup sk
  | .syncResponse sk => pub.syncResponse.lookup sk
  | .openReady i w r => if pub.openReady.contains (i, w, r) then some true else none

/-- Whether a view already contains every broadcast that must precede `key`: a sync response
follows its sync challenge; sync challenges and `openReady` announcements have no broadcast
prerequisite. -/
@[expose] def ready {n : ℕ} (pub : PubState n) : AuthGMWBCKey n → Bool
  | .syncChallenge _ | .openReady _ _ _ => true
  | .syncResponse sk => (pub.syncChallenge.lookup sk).isSome

/-- Prepend the message `(key, b)` to a view. -/
@[expose] def insert {n : ℕ} (key : AuthGMWBCKey n) (b : Bool) (pub : PubState n) : PubState n :=
  match key with
  | .syncChallenge sk => { pub with syncChallenge := (sk, b) :: pub.syncChallenge }
  | .syncResponse sk => { pub with syncResponse := (sk, b) :: pub.syncResponse }
  | .openReady i w r => { pub with openReady := (i, w, r) :: pub.openReady }

/-- Record the message `(key, b)` once, provided it is valid, admissible, and in order. -/
@[expose] def record {n : ℕ} (κ c : ℕ) (key : AuthGMWBCKey n) (b : Bool)
    (pub : PubState n) : PubState n :=
  if key.valid κ c && (pub.get key).isNone && pub.ready key && key.admits b then
    pub.insert key b
  else pub

/-- Reading after an admissible insertion returns the inserted bit at `key` and is unchanged
elsewhere. -/
theorem get_insert {n : ℕ} {key : AuthGMWBCKey n} {b : Bool} (hb : key.admits b = true)
    (pub : PubState n) (key' : AuthGMWBCKey n) :
    (pub.insert key b).get key' = if key' = key then some b else pub.get key' := by
  cases key <;> cases key' <;>
    simp only [insert, get, AuthGMWBCKey.admits, List.lookup_cons_eq_ite, reduceCtorEq,
      ↓reduceIte, List.contains_cons, AuthGMWBCKey.syncChallenge.injEq,
      AuthGMWBCKey.syncResponse.injEq, AuthGMWBCKey.openReady.injEq, Prod.mk.injEq,
      Bool.or_eq_true, beq_iff_eq] at hb ⊢ <;> split_ifs <;> simp_all

/-- An admissible inserted message can be read back. -/
theorem get_insert_self {n : ℕ} {key : AuthGMWBCKey n} {b : Bool} (hb : key.admits b = true)
    (pub : PubState n) : (pub.insert key b).get key = some b :=
  (get_insert hb pub key).trans (ite_eq_left rfl)

/-- Recording never overwrites or removes an entry. -/
theorem get_record_of_some {n κ c : ℕ} {key key' : AuthGMWBCKey n} {b b' : Bool}
    {pub : PubState n} (h : pub.get key' = some b') :
    (pub.record κ c key b).get key' = some b' := by
  dsimp only [record]
  split_ifs with hc
  · simp only [Bool.and_eq_true] at hc
    rw [get_insert hc.2]
    split_ifs with he
    · subst he; simp [h] at hc
    · exact h
  · exact h

/-- An entry present after recording `(key, b)` was already present or is `(key, b)` itself, which
is then valid, in order, and admissible. -/
theorem get_record_cases {n κ c : ℕ} {key key' : AuthGMWBCKey n} {b b' : Bool}
    {pub : PubState n} (h : (pub.record κ c key b).get key' = some b') :
    pub.get key' = some b' ∨
      (key' = key ∧ b' = b ∧ key.valid κ c = true ∧ pub.ready key = true ∧
        key.admits b = true) := by
  dsimp only [record] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc
    rw [get_insert hc.2] at h
    split_ifs at h with he
    · exact .inr ⟨he, (Option.some.inj h).symm, hc.1.1.1, hc.1.2, hc.2⟩
    · exact .inl h
  · exact .inl h

/-- Recording a valid, admissible, in-order message makes `some b` present at its key whenever no
conflicting bit was already recorded. -/
theorem get_record_self {n κ c : ℕ} {key : AuthGMWBCKey n} {b : Bool}
    {pub : PubState n} (hv : key.valid κ c = true) (hr : pub.ready key = true)
    (hb : key.admits b = true) (h : ∀ b', pub.get key = some b' → b' = b) :
    (pub.record κ c key b).get key = some b := by
  cases hg : pub.get key with
  | some b' => exact h b' hg ▸ get_record_of_some hg
  | none => simp [record, hv, hr, hb, hg, get_insert hb]

/-- Recording preserves causal readiness of every key. -/
theorem ready_record {n κ c : ℕ} {key key' : AuthGMWBCKey n} {b : Bool}
    {pub : PubState n} (h : pub.ready key' = true) :
    (pub.record κ c key b).ready key' = true := by
  cases key' with
  | syncChallenge _ | openReady _ _ _ => rfl
  | syncResponse sk =>
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr
      ⟨ch, get_record_of_some (key' := .syncChallenge sk) hch⟩

/-- All opening-readiness announcements for `(w, r)` are present iff every party's `openReady`
entry can be read from the view. -/
theorem allOpenStarted_iff {n : ℕ} {pub : PubState n} {w : ℕ} {r : Fin n} :
    allOpenStarted pub w r = true ↔ ∀ k : Fin n, pub.get (.openReady k w r) = some true := by
  simp [allOpenStarted, get]

end AuthGMWWordState.PubState

end Cslib.Crypto.Protocols.UC

end
