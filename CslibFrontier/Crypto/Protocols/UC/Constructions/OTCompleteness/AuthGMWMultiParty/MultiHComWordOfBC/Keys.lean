/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordState
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Broadcast Keys and Local Transcript Views for `multiHComHybridWordOfBC`

Names the four kinds of broadcast message in the consistency check of `multiHComHybridWord`
(mask acknowledgements, challenges, responses, and verifier confirmations), assigns each a session
of `fMultiBCWord`, and gives the pure read/record operations on one party's local copy of the
broadcast transcript (#1212). The transcript type `MultiHComPubWordState n` is reused, but here it
is a *per-party view* filled only by that party's own broadcasts and by polls of `fMultiBCWord`,
not a globally shared state component.

## Session indices

`MultiHComBCKey.index κ key = 4 * (maskSlot * n + sender) + phase`, where
`maskSlot = multiHComMaskSlot κ id challenger round` is injective on `round < κ + 1`. The
broadcaster itself is the `MultiBCSid.sender` component. Hence keys with `round < κ + 1` map
injectively to sessions (`MultiHComBCKey.bcSid_injOn`), while valid keys have index below
`multiHComBCCap n cap κ` (`MultiHComBCKey.index_lt_cap`), which is polynomially bounded and
polynomial-time computable whenever `cap` is.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBCKey`: broadcast message kinds, with
  `MultiHComBCKey.sender`, `MultiHComBCKey.check`, `MultiHComBCKey.valid`, and
  `MultiHComBCKey.bcSid`.
* `Cslib.Crypto.Protocols.UC.multiHComBCCap`, `Cslib.Crypto.Protocols.UC.multiHComBCMsgCap`:
  session-index cap and payload length cap of the `fMultiBCWord` slot.
* `Cslib.Crypto.Protocols.UC.MultiHComPubWordState.get`,
  `Cslib.Crypto.Protocols.UC.MultiHComPubWordState.ready`,
  `Cslib.Crypto.Protocols.UC.MultiHComPubWordState.record`: reading and extending a transcript view.
* `Cslib.Crypto.Protocols.UC.multiHComBCReadBit`: payload bit of a delivered broadcast.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComBCKey.bcSid_injOn`,
  `Cslib.Crypto.Protocols.UC.MultiHComBCKey.index_lt_cap`: keys with in-range rounds use distinct
  broadcast sessions, and valid keys stay below the session cap.
* `Cslib.Crypto.Protocols.UC.multiHComBCCap_polynomiallyBounded`: polynomial cap growth.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Broadcast keys and session indices -/

/-- The four kinds of broadcast message of the `multiHComHybridWord` consistency check. -/
inductive MultiHComBCKey (n : ℕ) : Type
  /-- `vk.verifier` received the data and mask commitments of round `vk.check`. -/
  | ackMask (vk : VerKey n)
  /-- `ck.challenger` announces the challenge bit of round `ck`. -/
  | challenge (ck : CheckKey n)
  /-- `ck.sender` announces the opened bit of round `ck`. -/
  | response (ck : CheckKey n)
  /-- `vk.verifier` confirms the opening of round `vk.check`. -/
  | pubVer (vk : VerKey n)
  deriving DecidableEq, Repr

namespace MultiHComBCKey

/-- The party that broadcasts the message named by a key. -/
@[expose] def sender {n : ℕ} : MultiHComBCKey n → Fin n
  | ackMask vk | pubVer vk => vk.verifier
  | challenge ck => ck.challenger
  | response ck => ck.sender

/-- The consistency-check round a key belongs to. -/
@[expose] def check {n : ℕ} : MultiHComBCKey n → CheckKey n
  | ackMask vk | pubVer vk => vk.check
  | challenge ck | response ck => ck

/-- Phase tag separating the four message kinds. -/
@[expose] def phase {n : ℕ} : MultiHComBCKey n → ℕ
  | ackMask _ => 0
  | challenge _ => 1
  | response _ => 2
  | pubVer _ => 3

/-- Broadcast session index of a key at security parameter `κ`. -/
@[expose] def index {n : ℕ} (κ : ℕ) (key : MultiHComBCKey n) : ℕ :=
  4 * (multiHComMaskSlot κ key.check.id key.check.challenger key.check.round * n +
    key.check.sender.val) + key.phase

/-- `fMultiBCWord` session of a key: its index together with its broadcaster. -/
@[expose] def bcSid {n : ℕ} (κ : ℕ) (key : MultiHComBCKey n) : MultiBCSid n :=
  ⟨key.index κ, key.sender⟩

/-- Whether a key names an in-range round and, for verifier messages, a verifier other than the
committer. -/
@[expose] def valid {n : ℕ} (κ c : ℕ) (key : MultiHComBCKey n) : Bool :=
  key.check.valid κ c &&
    match key with
    | ackMask vk | pubVer vk => decide (vk.verifier ≠ vk.check.sender)
    | challenge _ | response _ => true

/-- Whether bit `b` is an admissible payload: verifier messages only ever carry `true`. -/
@[expose] def admits {n : ℕ} (b : Bool) : MultiHComBCKey n → Bool
  | ackMask _ | pubVer _ => b
  | challenge _ | response _ => true

/-- A valid key names a round that is in range. -/
theorem check_valid {n κ c : ℕ} {key : MultiHComBCKey n} (h : key.valid κ c = true) :
    key.check.valid κ c = true :=
  (Bool.and_eq_true _ _ ▸ h).1

private theorem phase_lt {n : ℕ} (key : MultiHComBCKey n) : key.phase < 4 := by
  cases key <;> exact of_decide_eq_true rfl

private theorem eq_of_components {n : ℕ} {k₁ k₂ : MultiHComBCKey n} (hp : k₁.phase = k₂.phase)
    (hc : k₁.check = k₂.check) (hs : k₁.sender = k₂.sender) : k₁ = k₂ := by
  rcases k₁ with ⟨⟨_, _⟩⟩ | _ | _ | ⟨⟨_, _⟩⟩ <;> rcases k₂ with ⟨⟨_, _⟩⟩ | _ | _ | ⟨⟨_, _⟩⟩ <;>
    simp_all [phase, check, sender]

end MultiHComBCKey

/-- Session-index cap of the `fMultiBCWord` slot of `multiHComHybridWordOfBC n cap`. -/
@[expose] def multiHComBCCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  4 * (multiHComPairCap n cap κ * n)

/-- Payload length cap of the `fMultiBCWord` slot: every broadcast carries one bit. -/
@[expose] def multiHComBCMsgCap : ℕ → ℕ := fun _ => 1

/-- `multiHComBCCap n cap` is polynomially bounded whenever `cap` is. -/
theorem multiHComBCCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (multiHComBCCap n cap) :=
  (PolynomiallyBounded.const 4).mul
    ((multiHComPairCap_polynomiallyBounded n hcap).mul (.const n))

private theorem CheckKey.valid_iff {n κ c : ℕ} {ck : CheckKey n} :
    ck.valid κ c = true ↔ ck.id < c ∧ ck.challenger ≠ ck.sender ∧ ck.round < κ + 1 := by
  simp [CheckKey.valid, and_assoc]

namespace MultiHComBCKey

/-- Every valid key has a session index below `multiHComBCCap n cap κ`. -/
theorem index_lt_cap {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {key : MultiHComBCKey n}
    (h : key.valid κ (cap κ) = true) : key.index κ < multiHComBCCap n cap κ := by
  obtain ⟨hid, _, hr⟩ := CheckKey.valid_iff.mp (check_valid h)
  have hslot : multiHComMaskSlot κ key.check.id key.check.challenger key.check.round <
      multiHComPairCap n cap κ := multiHComMaskSlot_lt hid _ hr
  have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hslot)
  have hs := key.check.sender.isLt
  have hp := key.phase_lt
  rw [Nat.succ_mul] at hmul
  dsimp only [index, multiHComBCCap]
  omega

/-- Keys with in-range rounds (`round < κ + 1`) are broadcast in distinct `fMultiBCWord`
sessions. -/
theorem bcSid_injOn {n κ : ℕ} {k₁ k₂ : MultiHComBCKey n} (hr₁ : k₁.check.round < κ + 1)
    (hr₂ : k₂.check.round < κ + 1) (h : k₁.bcSid κ = k₂.bcSid κ) : k₁ = k₂ := by
  obtain ⟨hidx, hs⟩ := MultiBCSid.ext_iff.mp h
  have hp₁ := k₁.phase_lt
  have hp₂ := k₂.phase_lt
  dsimp only [bcSid, index] at hidx hs
  have hrest : multiHComMaskSlot κ k₁.check.id k₁.check.challenger k₁.check.round * n +
      k₁.check.sender.val = multiHComMaskSlot κ k₂.check.id k₂.check.challenger k₂.check.round * n +
        k₂.check.sender.val := by omega
  obtain ⟨hslot, hsd⟩ :=
    Nat.mul_add_inj_right k₁.check.sender.isLt k₂.check.sender.isLt hrest
  obtain ⟨hid, hk, ht⟩ := multiHComMaskSlot_inj hr₁ hr₂ hslot
  refine eq_of_components (by omega) ?_ hs
  generalize k₁.check = c₁ at *
  generalize k₂.check = c₂ at *
  rcases c₁ with ⟨_, _, _, _⟩
  rcases c₂ with ⟨_, _, _, _⟩
  rw [CheckKey.mk.injEq]
  exact ⟨Fin.ext hsd, hid, hk, ht⟩

end MultiHComBCKey

/-! ### Reading and extending a transcript view -/

namespace MultiHComPubWordState

/-- The bit a transcript view records for `key`, if any (`some true` for verifier messages). -/
@[expose] def get {n : ℕ} (pub : MultiHComPubWordState n) : MultiHComBCKey n → Option Bool
  | .ackMask vk => if pub.pubAckMask.contains vk then some true else none
  | .challenge ck => pub.challenge.lookup ck
  | .response ck => pub.response.lookup ck
  | .pubVer vk => if pub.pubVer.contains vk then some true else none

/-- Whether a view already contains everything that must precede the message `key`: challenges
follow all acknowledgements, responses follow the challenge, and confirmations follow both. -/
@[expose] def ready {n : ℕ} (pub : MultiHComPubWordState n) : MultiHComBCKey n → Bool
  | .ackMask _ => true
  | .challenge ck => pub.allAckMask ck
  | .response ck => (pub.challenge.lookup ck).isSome
  | .pubVer vk =>
    (pub.challenge.lookup vk.check).isSome && (pub.response.lookup vk.check).isSome

/-- Prepend the message `(key, b)` to a view. -/
@[expose] def insert {n : ℕ} (key : MultiHComBCKey n) (b : Bool) (pub : MultiHComPubWordState n) :
    MultiHComPubWordState n :=
  match key with
  | .ackMask vk => { pub with pubAckMask := vk :: pub.pubAckMask }
  | .challenge ck => { pub with challenge := (ck, b) :: pub.challenge }
  | .response ck => { pub with response := (ck, b) :: pub.response }
  | .pubVer vk => { pub with pubVer := vk :: pub.pubVer }

/-- Record the message `(key, b)` once, provided it is valid, admissible, and in order. -/
@[expose] def record {n : ℕ} (κ c : ℕ) (key : MultiHComBCKey n) (b : Bool)
    (pub : MultiHComPubWordState n) : MultiHComPubWordState n :=
  if key.valid κ c && (pub.get key).isNone && pub.ready key && key.admits b then
    pub.insert key b
  else pub

/-- Reading after an insertion returns the inserted bit at `key` and is unchanged elsewhere. -/
theorem get_insert {n : ℕ} {key : MultiHComBCKey n} {b : Bool} (hb : key.admits b = true)
    (pub : MultiHComPubWordState n) (key' : MultiHComBCKey n) :
    (pub.insert key b).get key' = if key' = key then some b else pub.get key' := by
  cases key <;> cases key' <;>
    simp only [insert, get, MultiHComBCKey.admits, List.lookup_cons_eq_ite, reduceCtorEq,
      ↓reduceIte, List.contains_cons, MultiHComBCKey.ackMask.injEq, MultiHComBCKey.challenge.injEq,
      MultiHComBCKey.response.injEq, MultiHComBCKey.pubVer.injEq, Bool.or_eq_true, beq_iff_eq]
      at hb ⊢ <;> split_ifs <;> simp_all

/-- An inserted message can be read back. -/
theorem get_insert_self {n : ℕ} {key : MultiHComBCKey n} {b : Bool} (hb : key.admits b = true)
    (pub : MultiHComPubWordState n) : (pub.insert key b).get key = some b :=
  (get_insert hb pub key).trans (ite_eq_left rfl)

/-- Recording never overwrites or removes an entry. -/
theorem get_record_of_some {n κ c : ℕ} {key key' : MultiHComBCKey n} {b b' : Bool}
    {pub : MultiHComPubWordState n} (h : pub.get key' = some b') :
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
is then valid, admissible, and in order. -/
theorem get_record_cases {n κ c : ℕ} {key key' : MultiHComBCKey n} {b b' : Bool}
    {pub : MultiHComPubWordState n} (h : (pub.record κ c key b).get key' = some b') :
    pub.get key' = some b' ∨
      (key' = key ∧ b' = b ∧ key.valid κ c = true ∧ pub.ready key = true) := by
  dsimp only [record] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc
    rw [get_insert hc.2] at h
    split_ifs at h with he
    · exact .inr ⟨he, (Option.some.inj h).symm, hc.1.1.1, hc.1.2⟩
    · exact .inl h
  · exact .inl h

/-- Recording a valid, admissible, in-order message makes some entry present at its key. -/
theorem get_record_self {n κ c : ℕ} {key : MultiHComBCKey n} {b : Bool}
    {pub : MultiHComPubWordState n} (hv : key.valid κ c = true) (hr : pub.ready key = true)
    (hb : key.admits b = true) (h : ∀ b', pub.get key = some b' → b' = b) :
    (pub.record κ c key b).get key = some b := by
  cases hg : pub.get key with
  | some b' => exact h b' hg ▸ get_record_of_some hg
  | none => simp [record, hv, hr, hb, hg, get_insert hb]

/-- All acknowledgements of round `ck` are present iff every peer's entry can be read. -/
theorem allAckMask_iff {n : ℕ} {pub : MultiHComPubWordState n} {ck : CheckKey n} :
    pub.allAckMask ck = true ↔
      ∀ j, j ≠ ck.sender → pub.get (.ackMask ⟨j, ck⟩) = some true := by
  simp only [allAckMask, get, List.all_eq_true, List.mem_finRange, true_implies]
  refine forall_congr' fun j => ?_
  by_cases hj : j = ck.sender <;> simp [hj]

/-- A commitment is deliverable iff every peer's acknowledgement and confirmation of every round
can be read. -/
theorem canDeliverCommit_iff {n κ : ℕ} {pub : MultiHComPubWordState n} {sender : Fin n} {id : ℕ} :
    pub.canDeliverCommit κ sender id = true ↔
      ∀ j, j ≠ sender → ∀ k, k ≠ sender → ∀ t < κ + 1,
        pub.get (.ackMask ⟨j, ⟨sender, id, k, t⟩⟩) = some true ∧
          pub.get (.pubVer ⟨j, ⟨sender, id, k, t⟩⟩) = some true := by
  simp only [canDeliverCommit, get, List.all_eq_true, List.mem_finRange, true_implies]
  refine forall_congr' fun j => ?_
  by_cases hj : j = sender
  · simp [hj]
  · simp only [hj, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies, ne_eq,
      not_false_eq_true]
    refine forall_congr' fun k => ?_
    by_cases hk : k = sender <;> simp [hk]

end MultiHComPubWordState

/-- The one-bit payload carried by a delivered broadcast; anything else reads as silence. -/
@[expose] def multiHComBCReadBit : Option (BroadcastOutput (List Bool)) → Option Bool
  | some (.delivered (some [b])) => some b
  | _ => none

end Cslib.Crypto.Protocols.UC

end
