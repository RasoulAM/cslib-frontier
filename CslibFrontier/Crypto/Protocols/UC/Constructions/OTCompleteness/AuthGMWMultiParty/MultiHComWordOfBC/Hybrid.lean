/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Keys
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot

/-!
# Multi-Party Commitment Protocol over Explicit Broadcast

The multi-session hybrid protocol `multiHComHybridWordOfBC n cap` for `fMultiHComWord n cap`, whose
consistency-check messages travel through an explicit `fMultiBCWord` subroutine (#1212). It replaces
the globally shared transcript `MultiHComHybridWordState.pub` of `multiHComHybridWord`:

* **Slot `0`** is `fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap`, and slot `e.succ` is
  the pairwise `fHCom2Word` session `e : Fin (pairCount n)` (`multiHComBCSubFamily`), matching
  `singleSlotProto`, so the broadcast slot can be replaced through
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_singleSlot_le`.
* **Sending.** An honest party acts by running the handler `MultiHComProtocolWord.netHandleWord` on
  its own local state and its own transcript *view*. A message this establishes is broadcast, as
  that party, in the session `MultiHComBCKey.bcSid`, and recorded in the sender's view.
* **Receiving.** `MultiHComBCNetQ.recv i key` activates party `i` to poll session `key`; a delivered
  one-bit payload is recorded in party `i`'s view only. No party sees another party's view, and no
  honest party reads a message before the adversary has released its broadcast to that party.
* **Corrupted parties** broadcast through the subroutine's own ports, so the scheduling queries of
  a corrupted sender do nothing here.

## Limits

This module only defines the protocol; no security statement is made here.

`MultiHComNetQ.abort` still marks a sender aborted at every honest party at once
(`MultiHComHybridWordState.setAbortAll`). This synchronous abort is not derived from broadcast here.
The protocol is for static corruption, a fixed party count, and this library's pull-based word-port
UC model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBCSubIn`, `Cslib.Crypto.Protocols.UC.MultiHComBCSubOut`,
  `Cslib.Crypto.Protocols.UC.MultiHComBCSubBackQ`,
  `Cslib.Crypto.Protocols.UC.MultiHComBCSubBackR`, `Cslib.Crypto.Protocols.UC.multiHComBCSubFamily`:
  slot-indexed subroutine types and ideal subroutine family.
* `Cslib.Crypto.Protocols.UC.MultiHComBCWordState`, `Cslib.Crypto.Protocols.UC.MultiHComBCNetQ`:
  hybrid state (party states and per-party views) and scheduling queries.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWordOfBC`,
  `Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBC`: the hybrid protocol and its composition
  with the ideal subroutines.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Subroutine slots -/

/-- Party inputs of the subroutine slots: `fMultiBCWord` at `0`, pairwise `fHCom2Word` after it. -/
abbrev MultiHComBCSubIn (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiBCInput n) fun _ => HComInput

/-- Party outputs of the subroutine slots. -/
abbrev MultiHComBCSubOut (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (BroadcastOutput (List Bool)) fun _ => HComOutput

/-- Backdoor queries of the subroutine slots. -/
abbrev MultiHComBCSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiBCBackQ n) fun _ => HCom2Backdoor

/-- Backdoor replies of the subroutine slots. -/
abbrev MultiHComBCSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (BroadcastBackR n (List Bool)) fun _ => Option HComOutput

/-- Party-port oracle interface of the subroutine slots. -/
abbrev MultiHComBCSubSpec (n : ℕ) :=
  hetMultiPartySpec (pairCount n + 1) n (MultiHComBCSubIn n) (MultiHComBCSubOut n)

/-- Ideal subroutine family: `fMultiBCWord` at slot `0`, pairwise `fHCom2Word` at slots `e.succ`. -/
def multiHComBCSubFamily (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 1)) →
    Protocol n (MultiHComBCSubIn n j) (MultiHComBCSubOut n j)
      (MultiHComBCSubBackQ n j) (MultiHComBCSubBackR n j) :=
  singleSlotProto (SubIn := MultiHComBCSubIn n) (SubOut := MultiHComBCSubOut n)
    (fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
    (multiHComPairSubsWord n cap)

/-! ### State and scheduling queries -/

/-- State of `multiHComHybridWordOfBC n cap`: each party's private state, and each party's own view
of the broadcast transcript. There is no shared transcript component. -/
structure MultiHComBCWordState (n : ℕ) : Type where
  /-- Private state of each party. -/
  party : Fin n → MultiHComPartyWordState n := fun _ => {}
  /-- The broadcast messages each party has sent or has read from `fMultiBCWord`. -/
  view : Fin n → MultiHComPubWordState n := fun _ => {}
  deriving DecidableEq

/-- Scheduling queries of `multiHComHybridWordOfBC n cap`. -/
inductive MultiHComBCNetQ (n : ℕ) : Type
  /-- Activate the acting party of `q` to perform its next protocol step. The corrupted-bit fields
  of `q` are ignored: corrupted parties broadcast through the `fMultiBCWord` slot. -/
  | step (q : MultiHComNetQ n)
  /-- Activate party `i` to poll the broadcast session of `key`. -/
  | recv (i : Fin n) (key : MultiHComBCKey n)
  deriving DecidableEq, Repr

namespace MultiHComNetQ

/-- The party whose program a scheduling query activates. -/
def actor {n : ℕ} : MultiHComNetQ n → Fin n
  | commitData s _ | execOpen s _ | abort s => s
  | commitMask ck | respondCheck ck _ => ck.sender
  | sampleChallenge ck _ => ck.challenger
  | ackMask vk | verifyCheck vk => vk.verifier
  | deliverCommit r _ _ | deliverOpen r _ _ => r

/-- The broadcast message a scheduling query asks for, if any. -/
def bcKey {n : ℕ} : MultiHComNetQ n → Option (MultiHComBCKey n)
  | ackMask vk => some (.ackMask vk)
  | sampleChallenge ck _ => some (.challenge ck)
  | respondCheck ck _ => some (.response ck)
  | verifyCheck vk => some (.pubVer vk)
  | commitData _ _ | commitMask _ | deliverCommit _ _ _ | execOpen _ _ | deliverOpen _ _ _
  | abort _ => none

/-- A broadcast is requested from the party the query activates. -/
theorem sender_of_bcKey {n : ℕ} {q : MultiHComNetQ n} {key : MultiHComBCKey n}
    (h : q.bcKey = some key) : key.sender = q.actor := by
  cases q <;> cases h <;> rfl

/-- `(committer, index)` of a commitment delivery, if the query is one. -/
def deliverTarget? {n : ℕ} : MultiHComNetQ n → Option (Fin n × ℕ)
  | .deliverCommit _ sender id => some (sender, id)
  | _ => none

end MultiHComNetQ

namespace MultiHComBCWordState

/-- Party `i`'s local input to `MultiHComProtocolWord.netHandleWord`: the party states together
with its own view. The handler reads and writes the state of its acting party only, except for
`abort`. -/
def localState {n : ℕ} (st : MultiHComBCWordState n) (i : Fin n) : MultiHComHybridWordState n :=
  { party := st.party, pub := st.view i }

/-- Record the message `(key, b)` in party `i`'s view. -/
def recordAt {n : ℕ} (κ c : ℕ) (i : Fin n) (key : MultiHComBCKey n) (b : Bool)
    (st : MultiHComBCWordState n) : MultiHComBCWordState n :=
  { st with view := Function.update st.view i ((st.view i).record κ c key b) }

end MultiHComBCWordState

/-! ### Subroutine calls and the network handler -/

/-- Give input `x` to party `i` in the broadcast session `sid` of slot `0`. -/
def qMultiHComBC {n : ℕ} (i : Fin n) (sid : MultiBCSid n) (x : BroadcastInput (List Bool)) :
    ProbOracleComp (MultiHComBCSubSpec n) (Option (BroadcastOutput (List Bool))) :=
  ProbOracleComp.query (spec := MultiHComBCSubSpec n) ⟨0, i, (sid, x)⟩

/-- Redirect a program calling the pairwise sessions `e` to the slots `e.succ`. -/
def liftMultiHComPairs {n : ℕ} {α : Type} (prog : ProbOracleComp (MultiHComSubSpec n) α) :
    ProbOracleComp (MultiHComBCSubSpec n) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (MultiHComBCSubSpec n)) (.inl k))
      fun c : SubSessionCall (pairCount n) n HComInput =>
        ProbOracleComp.query (spec := MultiHComBCSubSpec n) ⟨c.session.succ, c.party, c.input⟩)
    prog

/-- Network handler of `multiHComHybridWordOfBC n cap`. Every reply is `.ack`: broadcast contents
are visible to the adversary at the `fMultiBCWord` slot. -/
def multiHComBCNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComBCNetQ n)
    (st : MultiHComBCWordState n) :
    ProbOracleComp (MultiHComBCSubSpec n) (MultiHComNetR × MultiHComBCWordState n) :=
  match q with
  | .step q =>
    match q.bcKey with
    | none => do
      let out ← liftMultiHComPairs
        (MultiHComProtocolWord.netHandleWord κ c C q (st.localState q.actor))
      pure (.ack, { st with party := out.2.party })
    | some key =>
      if key.sender ∈ C then pure (.ack, st)
      else do
        let out ← liftMultiHComPairs
          (MultiHComProtocolWord.netHandleWord κ c C q (st.localState key.sender))
        match out.2.pub.get key with
        | some b => do
          let _ ← qMultiHComBC key.sender (key.bcSid κ) (.broadcast [b])
          pure (.ack, st.recordAt κ c key.sender key b)
        | none => pure (.ack, st)
  | .recv i key =>
    if i ∉ C ∧ key.valid κ c = true then do
      let r ← qMultiHComBC i (key.bcSid κ) .poll
      match multiHComBCReadBit r with
      | some b => pure (.ack, st.recordAt κ c i key b)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-! ### Hybrid and composed protocols -/

/-- Multi-session hybrid protocol for `fMultiHComWord n cap` over an explicit `fMultiBCWord` slot
and pairwise `fHCom2Word` sessions. Unlike `multiHComHybridWord` it has no shared broadcast
transcript; the synchronous abort of `MultiHComNetQ.abort` remains. -/
def multiHComHybridWordOfBC (n : ℕ) (cap : ℕ → ℕ) :
    HetMultiHybridProtocol (pairCount n + 1) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCNetQ n) MultiHComNetR (MultiHComBCSubIn n) (MultiHComBCSubOut n) := fun κ C => {
  State := MultiHComBCWordState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).stepInput (cap κ) i x
        pure (res.1, { st with party := Function.update st.party i res.2 })
    | .inr q => multiHComBCNetHandle κ (cap κ) C q }

/-- Composed network queries of `multiHComWordProtocolOfBC n cap`. -/
abbrev MultiHComBCCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (MultiHComBCNetQ n) fun j =>
    RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j)

/-- Composed network replies of `multiHComWordProtocolOfBC n cap`. -/
abbrev MultiHComBCCompNetR (n : ℕ) : Type :=
  MultiHComNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j))

/-- Adversary queries to `multiHComWordProtocolOfBC n cap` behind static-corruption routing. -/
abbrev MultiHComBCRealQ (n : ℕ) : Type := RoutedNetQ n (MultiHComInput n) (MultiHComBCCompNetQ n)

/-- Adversary replies of `multiHComWordProtocolOfBC n cap` behind static-corruption routing. -/
abbrev MultiHComBCRealR (n : ℕ) : Type := RoutedNetR (MultiHComOutput n) (MultiHComBCCompNetR n)

/-- `multiHComHybridWordOfBC n cap` composed with its ideal subroutines: `fMultiBCWord` and the
pairwise `fHCom2Word` sessions. -/
def multiHComWordProtocolOfBC (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) :=
  composeHetFamily (multiHComHybridWordOfBC n cap) (multiHComBCSubFamily n cap)

end Cslib.Crypto.Protocols.UC

end
