/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Synchronous authenticated-round channel with public-key registration `fSyncNet`

This module defines the `n`-party synchronous authenticated-round packet-delivery and
first-write-wins public-key-registration hybrid functionality `fSyncNet`
(`Cslib.Crypto.Protocols.UC.fSyncNet`) for the static-corruption, pull-based UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`).

`fSyncNet n rounds W` is **parametric in an arbitrary opaque packet type `W`** (requiring only
`DecidableEq W`) and contains **no signature scheme, sender role, verification predicate, or
unforgeability ledger**. It serves as the minimal network-and-PKI setup beneath the cryptographic
realization of `fSyncSigWord` / `fsyncSig` (`#1212`).

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fSyncNet (n rounds : N) (W : Type)                         |
| Parties: i : Fin n. Captures corrupt := C at init.                             |
| State:   corrupt := C, currentRound := 0, pks := none, ready := false,         |
|          outbox := {}, injected := {}, prevHonest := {}, prevInjected := {}.   |
+--------------------------------------------------------------------------------+
| Party i -- SyncNetIn.registerKey pk / readInbox / sendRound r pkts:            |
|   registerKey pk:    if currentRound = 0 && pks i = none, set pks i := some pk.|
|                      Return some .ack. (First-write-wins; frozen for r > 0.)   |
|   readInbox:         return some (.inbox currentRound (ready i) pks prev)      |
|                      where prev is {} if currentRound = 0, else                |
|                      prevHonest union prevInjected i. (Non-consuming.)         |
|   sendRound r pkts:  if i not in corrupt && r = currentRound &&                |
|                      currentRound < rounds && !ready i: set ready i := true,   |
|                      outbox i := pkts. Return some .ack (else no-op).          |
+--------------------------------------------------------------------------------+
| Backdoor -- SyncNetBackQ.inspectKey i / inspectParty i / inject j pkt /        |
|             advanceRound:                                                      |
|   inspectKey i:      return .key (pks i).                                      |
|   inspectParty i:    return .partyView currentRound (ready i) (outbox i).      |
|   inject j pkt:      if corrupt != {} && currentRound < rounds, insert pkt     |
|                      into injected j and return .injected true; else           |
|                      return .injected false. (No validity check on pkt.)       |
|   advanceRound:      if currentRound < rounds && (forall i not in corrupt,     |
|                      ready i = true), set prevHonest := honestOutboxPkts       |
|                      corrupt outbox, prevInjected := injected, increment       |
|                      currentRound, reset ready/outbox/injected, return         |
|                      .advanced true; else return .advanced false.              |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics and scope

`fSyncNet` is original library infrastructure (no cited definition): it combines a synchronous
authenticated-round barrier with a round-`0` immutable public-key directory in one pull-based
`IdealFunctionality` (and stores only the split previous-round delivery `(prevHonest, prevInjected)`
so its state is directly word-encodable for word-encodable `W`).

* *No ideal signatures or unforgeability.* When `C` is nonempty, `inject` accepts
  **every** `pkt : W` without inspecting its contents, modeling a rushing adversary that may
  equivocate and send arbitrary malformed or forged packets on behalf of corrupted parties. When
  `C = ∅`, `inject` rejects (`SyncNetState.onBackdoor_inject_empty`), modeling authenticated
  point-to-point channels with no corrupted sender.
* *Rushing, rogue-key-capable round-`0` PKI.* Behind `corruptRouter C`, corrupted parties `i ∈ C`
  may call `registerKey pk` with any bit string `pk : List Bool` (including copying an honest
  party's key after calling `inspectKey`), once during round `0`. Registration is first-write-wins
  (`SyncNetState.registerKey_pks_mono`) and frozen once `currentRound > 0`
  (`SyncNetState.onInput_pks_of_pos`, `SyncNetState.onBackdoor_pks`), ensuring all parties observe
  one consistent directory in every round `r ≥ 1`. No proof of possession or key-validity check is
  imposed.
* *Adversary-scheduled barrier and call-bounded model.* Delivery is triggered by `advanceRound`
  (no built-in liveness guarantee). `fSyncNet_polyBounded` proves call budget `0` (counting oracle
  and coin calls only, not Turing-machine runtime). No equivalence with interactive Turing machine
  UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncNetIn`, `Cslib.Crypto.Protocols.UC.SyncNetOut`,
  `Cslib.Crypto.Protocols.UC.SyncNetBackQ`, `Cslib.Crypto.Protocols.UC.SyncNetBackR`: party and
  backdoor interface types of `fSyncNet`.
* `Cslib.Crypto.Protocols.UC.SyncNetState`, `Cslib.Crypto.Protocols.UC.honestOutboxPkts`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.prevInbox`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.registerKey`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.onInput`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.onBackdoor`: split-previous-round state and pure
  transitions of `fSyncNet`.
* `Cslib.Crypto.Protocols.UC.fSyncNet`: the synchronous authenticated-round and round-`0`
  key-registration ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncNetState.registerKey_pks_mono`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.registerKey_pks_of_pos`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.registerKey_pks_ne`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.registerKey_pks_self_of_or`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.onInput_pks_of_pos`,
  `Cslib.Crypto.Protocols.UC.SyncNetState.onBackdoor_pks`: first-write-wins monotonicity,
  slot stability, and post-round-`0` immutability of the public-key directory.
* `Cslib.Crypto.Protocols.UC.SyncNetState.onBackdoor_inject_empty`: `inject` rejects when `C = ∅`.
* `Cslib.Crypto.Protocols.UC.fSyncNet_polyBounded`: `fSyncNet` has polynomial call budget `0`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated-round broadcast context.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid
  functionalities and static corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- Party inputs to `fSyncNet n rounds W`: register an immutable public key in round `0`, read the
current round, own readiness, public-key directory, and previous-round inbox, or submit a round-`r`
batch of opaque packets. -/
inductive SyncNetIn (W : Type) : Type
  | registerKey (pk : List Bool)
  | readInbox
  | sendRound (r : ℕ) (pkts : Finset W)
  deriving DecidableEq

/-- Party outputs of `fSyncNet n rounds W`. -/
inductive SyncNetOut (n : ℕ) (W : Type) : Type
  | inbox (currentRound : ℕ) (ready : Bool) (pks : Fin n → Option (List Bool)) (pkts : Finset W)
  | ack
  deriving DecidableEq

/-- Backdoor queries of `fSyncNet n rounds W`: inspect a registered public key, inspect a party's
round status and raw packet outbox, inject an arbitrary opaque packet to `recipient`, or advance the
synchronous round barrier. -/
inductive SyncNetBackQ (n : ℕ) (W : Type) : Type
  | inspectKey (i : Fin n)
  | inspectParty (i : Fin n)
  | inject (recipient : Fin n) (pkt : W)
  | advanceRound
  deriving DecidableEq, Repr

/-- Backdoor replies of `fSyncNet n rounds W`. -/
inductive SyncNetBackR (W : Type) : Type
  | key (pk : Option (List Bool))
  | partyView (currentRound : ℕ) (ready : Bool) (outbox : Finset W)
  | injected (accepted : Bool)
  | advanced (ok : Bool)
  deriving DecidableEq

/-- Private state of `fSyncNet n rounds W`, retaining only the previous round's delivered packets
split into the shared honest union `prevHonest` and per-recipient `prevInjected`. -/
structure SyncNetState (n : ℕ) (W : Type) : Type where
  /-- Static corruption set, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- Number of completed communication rounds (`0 .. rounds`). -/
  currentRound : ℕ := 0
  /-- First-write-wins public-key directory, writable only while `currentRound = 0`. -/
  pks : Fin n → Option (List Bool) := fun _ => none
  /-- Whether each honest party has submitted its `currentRound` packet batch. -/
  ready : Fin n → Bool := fun _ => false
  /-- Opaque packets submitted by each honest party during `currentRound`. -/
  outbox : Fin n → Finset W := fun _ => ∅
  /-- Opaque packets injected by the rushing adversary to each recipient during `currentRound`. -/
  injected : Fin n → Finset W := fun _ => ∅
  /-- Union of honest outboxes from round `currentRound - 1` (empty in round `0`). -/
  prevHonest : Finset W := ∅
  /-- Recipient-specific adversary injections from round `currentRound - 1` (empty in round `0`). -/
  prevInjected : Fin n → Finset W := fun _ => ∅

/-- Union of all honest parties' current-round packet outboxes. -/
@[expose] def honestOutboxPkts {n : ℕ} {W : Type} [DecidableEq W] (C : Finset (Fin n))
    (outbox : Fin n → Finset W) : Finset W :=
  (Finset.univ.filter fun p => p ∉ C).biUnion outbox

/-- Reconstructed previous-round delivered packet inbox for party `i`. -/
@[expose] def SyncNetState.prevInbox {n : ℕ} {W : Type} [DecidableEq W]
    (s : SyncNetState n W) (i : Fin n) : Finset W :=
  s.prevHonest ∪ s.prevInjected i

/-- First-write-wins round-`0` public-key registration for party `i`. -/
@[expose] def SyncNetState.registerKey {n : ℕ} {W : Type}
    (i : Fin n) (pk : List Bool) (s : SyncNetState n W) : SyncNetState n W :=
  if s.currentRound = 0 ∧ s.pks i = none then
    { s with pks := Function.update s.pks i (some pk) }
  else s

/-- Pure party-port transition of `fSyncNet n rounds W`. -/
@[expose] def SyncNetState.onInput {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) (s : SyncNetState n W) :
    Option (SyncNetOut n W) × SyncNetState n W :=
  match x with
  | .registerKey pk => (some .ack, s.registerKey i pk)
  | .readInbox =>
    let prev := if s.currentRound = 0 then ∅ else s.prevInbox i
    (some (.inbox s.currentRound (s.ready i) s.pks prev), s)
  | .sendRound r pkts =>
    if i ∉ s.corrupt ∧ r = s.currentRound ∧ s.currentRound < rounds ∧ s.ready i = false then
      (some .ack,
        { s with
          ready := Function.update s.ready i true
          outbox := Function.update s.outbox i pkts })
    else (some .ack, s)

/-- Pure backdoor transition of `fSyncNet n rounds W`. `inject` performs no validity check on `pkt`,
accepting whenever `s.corrupt.Nonempty` and `s.currentRound < rounds`. -/
@[expose] def SyncNetState.onBackdoor {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetState n W) :
    SyncNetBackR W × SyncNetState n W :=
  match q with
  | .inspectKey i => (.key (s.pks i), s)
  | .inspectParty i => (.partyView s.currentRound (s.ready i) (s.outbox i), s)
  | .inject recipient pkt =>
    if s.corrupt.Nonempty ∧ s.currentRound < rounds then
      (.injected true,
        { s with
          injected := Function.update s.injected recipient (insert pkt (s.injected recipient)) })
    else (.injected false, s)
  | .advanceRound =>
    if s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true then
      (.advanced true,
        { s with
          currentRound := s.currentRound + 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          prevHonest := honestOutboxPkts s.corrupt s.outbox
          prevInjected := s.injected })
    else (.advanced false, s)

/-- The `n`-party synchronous authenticated-round and round-`0` public-key-registration ideal
functionality over opaque packets `W` (no ideal signatures or unforgeability). -/
@[expose] def fSyncNet (n rounds : ℕ) (W : Type) [DecidableEq W] :
    IdealFunctionality n (SyncNetIn W) (SyncNetOut n W)
      (SyncNetBackQ n W) (SyncNetBackR W) where
  State := SyncNetState n W
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput rounds i x)
  onBackdoor q s := pure (s.onBackdoor rounds q)

/-- Membership characterization for `honestOutboxPkts`. -/
theorem mem_honestOutboxPkts_iff {n : ℕ} {W : Type} [DecidableEq W] {C : Finset (Fin n)}
    {outbox : Fin n → Finset W} {pkt : W} :
    pkt ∈ honestOutboxPkts C outbox ↔ ∃ p : Fin n, p ∉ C ∧ pkt ∈ outbox p := by
  simp [honestOutboxPkts]

/-- `registerKey` leaves `corrupt` unchanged. -/
@[simp] theorem SyncNetState.registerKey_corrupt {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).corrupt = s.corrupt := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `currentRound` unchanged. -/
@[simp] theorem SyncNetState.registerKey_currentRound {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).currentRound = s.currentRound := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `ready` unchanged. -/
@[simp] theorem SyncNetState.registerKey_ready {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).ready = s.ready := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `outbox` unchanged. -/
@[simp] theorem SyncNetState.registerKey_outbox {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).outbox = s.outbox := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `injected` unchanged. -/
@[simp] theorem SyncNetState.registerKey_injected {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).injected = s.injected := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `prevHonest` unchanged. -/
@[simp] theorem SyncNetState.registerKey_prevHonest {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).prevHonest = s.prevHonest := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `prevInjected` unchanged. -/
@[simp] theorem SyncNetState.registerKey_prevInjected {n : ℕ} {W : Type}
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).prevInjected = s.prevInjected := by
  dsimp only [SyncNetState.registerKey]
  split_ifs <;> rfl

/-- `registerKey` leaves `pks` unchanged after round `0`. -/
theorem SyncNetState.registerKey_pks_of_pos {n : ℕ} {W : Type} {s : SyncNetState n W}
    (hr : 0 < s.currentRound) (i : Fin n) (pk : List Bool) :
    (s.registerKey i pk).pks = s.pks := by
  simp [SyncNetState.registerKey, Nat.ne_of_gt hr]

/-- `registerKey` leaves every other party's public-key entry unchanged. -/
theorem SyncNetState.registerKey_pks_ne {n : ℕ} {W : Type} (s : SyncNetState n W)
    {i j : Fin n} (hne : j ≠ i) (pk : List Bool) :
    (s.registerKey i pk).pks j = s.pks j := by
  dsimp only [SyncNetState.registerKey]
  split_ifs
  · exact Function.update_of_ne hne _ _
  · rfl

/-- Registering `pk` at `i` fixes `pks i = some pk` whenever `pks i` was unset or `pk`. -/
theorem SyncNetState.registerKey_pks_self_of_or {n : ℕ} {W : Type} {s : SyncNetState n W}
    {i : Fin n} {pk : List Bool} (hor : s.pks i = none ∨ s.pks i = some pk)
    (hpos : 0 < s.currentRound → s.pks i = some pk) : (s.registerKey i pk).pks i = some pk := by
  by_cases hr : s.currentRound = 0
  · rcases hor with h0 | h1
    · simp [SyncNetState.registerKey, hr, h0]
    · simp [SyncNetState.registerKey, hr, h1]
  · simpa [SyncNetState.registerKey_pks_of_pos (Nat.pos_of_ne_zero hr)] using
      hpos (Nat.pos_of_ne_zero hr)

/-- First-write-wins monotonicity: `registerKey` never overwrites an already-registered key. -/
theorem SyncNetState.registerKey_pks_mono {n : ℕ} {W : Type} (s : SyncNetState n W)
    (i j : Fin n) (pk pk₀ : List Bool) (h : s.pks j = some pk₀) :
    (s.registerKey i pk).pks j = some pk₀ := by
  dsimp only [SyncNetState.registerKey]
  split_ifs with hc
  · rcases eq_or_ne j i with rfl | hne
    · exact absurd (hc.2.symm.trans h) (by simp)
    · simpa only [Function.update_of_ne hne] using h
  · exact h

/-- Once `currentRound > 0`, no party input modifies the public-key directory. -/
theorem SyncNetState.onInput_pks_of_pos {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (i : Fin n) (x : SyncNetIn W) {s : SyncNetState n W}
    (hr : 0 < s.currentRound) :
    (s.onInput rounds i x).2.pks = s.pks := by
  cases x with
  | registerKey pk =>
    simp only [SyncNetState.onInput, SyncNetState.registerKey, Nat.ne_of_gt hr, false_and,
      ↓reduceIte]
  | readInbox => rfl
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs <;> rfl

/-- No backdoor query ever modifies the public-key directory. -/
theorem SyncNetState.onBackdoor_pks {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (q : SyncNetBackQ n W) (s : SyncNetState n W) :
    (s.onBackdoor rounds q).2.pks = s.pks := by
  cases q <;> dsimp only [SyncNetState.onBackdoor] <;> split_ifs <;> rfl

/-- With no corrupted parties (`s.corrupt = ∅`), `inject` unconditionally rejects. -/
theorem SyncNetState.onBackdoor_inject_empty {n : ℕ} {W : Type} [DecidableEq W]
    (rounds : ℕ) (recipient : Fin n) (pkt : W) {s : SyncNetState n W} (hC : s.corrupt = ∅) :
    s.onBackdoor rounds (.inject recipient pkt) = (.injected false, s) := by
  simp [SyncNetState.onBackdoor, hC]

/-- `fSyncNet` has polynomial call budget `0`. -/
theorem fSyncNet_polyBounded (n rounds : ℕ) (W : Type) [DecidableEq W] :
    (fSyncNet n rounds W).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

end Cslib.Crypto.Protocols.UC

end
