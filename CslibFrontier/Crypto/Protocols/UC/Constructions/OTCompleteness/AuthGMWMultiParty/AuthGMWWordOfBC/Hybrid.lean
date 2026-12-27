/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Keys
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetSingleSlot

/-!
# Multi-Party Authenticated-GMW Protocol over Explicit Broadcast

The heterogeneous multi-session hybrid protocol `authGMWHybridWordOfBC n cap` for
`fAuthGMWWord n cap`, whose sync challenges, sync responses, and opening-readiness announcements
travel through an explicit `fMultiBCWord` subroutine (#1212). It replaces the globally shared
transcript `AuthGMWWordState.HybridState.pub` of `authGMWHybridWord`:

* **Slot `0`** is `fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap`, **slot `1`**
  (`(0 : Fin (pairCount n + 1)).succ`) is `fMultiHComWord n (authGMWMultiCap n cap)`, and slot
  `Fin.succ (Fin.succ e)` is the pairwise-embedded `fHComMulWord (authGMWPairCap cap)` session
  `e : Fin (pairCount n)` (`authGMWBCSubFamily`), constructed via `singleSlotProto` over
  `authGMWSubFamilyWord n cap` so slot `0` can be replaced through
  `Cslib.Crypto.Protocols.UC.advantage_composeHetFamily_singleSlot_le`.
* **Sending.** An honest party acts by running `AuthGMWWordState.netHandleWord` on the party states
  together with its own local transcript *view* (`AuthGMWBCWordState.localState`). For the three
  broadcasting queries (`syncChallenge`, `syncRespond`, `startOpen`), when the broadcaster is honest
  and the key is valid, any bit established at that key is broadcast as that party in session
  `AuthGMWBCKey.bcSid` and recorded in the broadcaster's own view only. Unlike
  `multiHComHybridWordOfBC`, `AuthGMWNetQ.startOpen` also updates the sender's private
  `AuthGMWWordState.OpenState.openStarted` log, so the updated `party` table is always retained.
* **Receiving.** `AuthGMWBCNetQ.recv i key` activates an honest party `i` to poll session `key`
  (when `key.valid κ c = true`); a delivered one-bit payload (decoded via `multiBCReadBit`) is
  recorded in party `i`'s view only. No party sees another party's view, and no honest party reads
  a message before the adversary releases its broadcast to that party and schedules `recv`.
* **Corrupted parties** broadcast through slot `0`'s own ports, so broadcasting scheduling queries
  of a corrupted sender do nothing here. Every outer reply is `AuthGMWNetR.ack` (reusing
  `AuthGMWNetR` directly): broadcast contents are visible to the adversary at slot `0`.

## Limits

This module only defines the protocol; no security or UC-realization statement is made here
(follow-up work under #1212).

Only the shared `AuthGMWWordState.PubState` transcript is lifted to `fMultiBCWord`. The remaining
intermediate idealizations of `authGMWHybridWord` stay in place as future work under #1212:
* `AuthGMWNetQ.finalizeWire` remains a monolithic synchronous barrier that checks every honest
  party and marks wire `w` ready at all honest parties at once
  (`AuthGMWWordState.HybridState.setReadyAll`), including the implicit relay of the input owner's
  `mpGMWPairLinIn` check (it does not read any broadcast view; `AuthGMWNetQ.actor?` is `none`).
* `AuthGMWNetQ.abort` remains a synchronous `Finset.Nonempty`-gated abort across all honest parties
  (`AuthGMWWordState.HybridState.setAbortAll`), not derived from broadcast here.
* Direct branching on the static corruption set `C` and ideal hybrid subroutines (`fMultiBCWord`,
  `fMultiHComWord`, and pairwise `fHComMulWord`) remain.
* At `n = 1` (`pairCount 1 = 0`), an honest `AuthGMWNetQ.startOpen` still broadcasts
  `AuthGMWBCKey.openReady` on slot `0` with no pairwise `HComMulInput.reqMul` side effect (for
  `n ≥ 2` it submits a pairwise `HComMulInput.reqMul` observable via `HComMulBackdoor.queryMul`;
  `fAuthGMW` exposes opening votes via `AuthGMWBackQ.queryOpen`).

The protocol is for static corruption, a fixed party count `n`, and this library's pull-based
word-port UC model; no equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCSubIn`, `Cslib.Crypto.Protocols.UC.AuthGMWBCSubOut`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCSubBackQ`, `Cslib.Crypto.Protocols.UC.AuthGMWBCSubBackR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCSubSpec`, `Cslib.Crypto.Protocols.UC.authGMWBCSubFamily`:
  slot-indexed subroutine types and ideal subroutine family over `Fin (pairCount n + 2)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCWordState`, `Cslib.Crypto.Protocols.UC.AuthGMWBCNetQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWNetQ.actor?`, `Cslib.Crypto.Protocols.UC.AuthGMWNetQ.bcKey`:
  hybrid state (party states and per-party views) and scheduling queries.
* `Cslib.Crypto.Protocols.UC.qAuthGMWBC`, `Cslib.Crypto.Protocols.UC.liftAuthGMWSubs`,
  `Cslib.Crypto.Protocols.UC.authGMWBCNetHandle`: slot-`0` call, tail-slot lift, and outer handler.
* `Cslib.Crypto.Protocols.UC.authGMWHybridWordOfBC`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCCompNetQ`, `Cslib.Crypto.Protocols.UC.AuthGMWBCCompNetR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRealQ`, `Cslib.Crypto.Protocols.UC.AuthGMWBCRealR`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBC`: the hybrid protocol, its composed wire
  types, and its composition with the ideal subroutines.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWNetQ.actor?_of_bcKey`: every broadcasting query activates its
  key's designated broadcaster.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Subroutine slots -/

/-- Party inputs of the subroutine slots: `fMultiBCWord` at `0`, `AuthGMWSubIn n` (`fMultiHComWord`
at `1` and pairwise `fHComMulWord` at `e.succ.succ`) after it. -/
abbrev AuthGMWBCSubIn (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiBCInput n) (AuthGMWSubIn n)

/-- Party outputs of the subroutine slots. -/
abbrev AuthGMWBCSubOut (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (BroadcastOutput (List Bool)) (AuthGMWSubOut n)

/-- Backdoor queries of the subroutine slots. -/
abbrev AuthGMWBCSubBackQ (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (MultiBCBackQ n) (AuthGMWSubBackQ n)

/-- Backdoor replies of the subroutine slots. -/
abbrev AuthGMWBCSubBackR (n : ℕ) : Fin (pairCount n + 2) → Type :=
  Fin.cases (BroadcastBackR n (List Bool)) (AuthGMWSubBackR n)

/-- Party-port oracle interface of the subroutine slots. -/
abbrev AuthGMWBCSubSpec (n : ℕ) :=
  hetMultiPartySpec (pairCount n + 2) n (AuthGMWBCSubIn n) (AuthGMWBCSubOut n)

/-- Ideal subroutine family: `fMultiBCWord` at slot `0`, `fMultiHComWord` at slot `1`, and
pairwise-embedded `fHComMulWord` at slots `e.succ.succ`. -/
def authGMWBCSubFamily (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 2)) →
    Protocol n (AuthGMWBCSubIn n j) (AuthGMWBCSubOut n j)
      (AuthGMWBCSubBackQ n j) (AuthGMWBCSubBackR n j) :=
  singleSlotProto (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
    (fMultiBCWord n (authGMWBCCap n cap) multiBCBitMsgCap).toProtocol
    (authGMWSubFamilyWord n cap)

/-! ### State and scheduling queries -/

/-- State of `authGMWHybridWordOfBC n cap`: each party's private word state and each party's own
local view of the broadcast transcript. There is no shared transcript component. -/
structure AuthGMWBCWordState (n : ℕ) : Type where
  /-- Private word state of each party. -/
  party : Fin n → AuthGMWWordState.PartyState n := fun _ => {}
  /-- Broadcast messages each party has sent or has read from `fMultiBCWord`. -/
  view : Fin n → AuthGMWWordState.PubState n := fun _ => {}
  deriving DecidableEq

/-- Scheduling queries of `authGMWHybridWordOfBC n cap`. -/
inductive AuthGMWBCNetQ (n : ℕ) : Type
  /-- Activate the acting party (or synchronous barrier) of `q` to perform its next protocol step.
  The corrupted-bit fields of `syncChallenge` and `syncRespond` are ignored: corrupted parties
  broadcast through the `fMultiBCWord` slot. -/
  | step (q : AuthGMWNetQ n)
  /-- Activate party `i` to poll the broadcast session of `key`. -/
  | recv (i : Fin n) (key : AuthGMWBCKey n)
  deriving DecidableEq, Repr

namespace AuthGMWNetQ

/-- The single party whose program a scheduling query activates, or `none` for the synchronous
barrier queries `finalizeWire` and `abort` (which read no broadcast view, keeping the definition
total even at `n = 0`). -/
def actor? {n : ℕ} : AuthGMWNetQ n → Option (Fin n)
  | .initZero i | .startWire i _ _ | .finishInputShare i _ | .finishAndShare i _
  | .sacStart i _ _ | .sacFinishProd i _ _ | .sacCommitCoin i _ _ | .sacOpenCoin i _ _
  | .sacOpenD i _ _ | .sacOpenV i _ _ | .sacVerify i _ _
  | .startOpen i _ _ | .sendOpen i _ _ => some i
  | .syncCommitMask sk | .syncRespond sk _ => some sk.sender
  | .syncChallenge sk _ | .syncVerify sk => some sk.verifier
  | .finalizeOpen _ r => some r
  | .finalizeWire _ _ | .abort => none

/-- The broadcast message a scheduling query may emit, if any. -/
def bcKey {n : ℕ} : AuthGMWNetQ n → Option (AuthGMWBCKey n)
  | .syncChallenge sk _ => some (.syncChallenge sk)
  | .syncRespond sk _ => some (.syncResponse sk)
  | .startOpen i w r => some (.openReady i w r)
  | _ => none

/-- A broadcast is requested from the party the query activates. -/
theorem actor?_of_bcKey {n : ℕ} {q : AuthGMWNetQ n} {key : AuthGMWBCKey n}
    (h : q.bcKey = some key) : q.actor? = some key.sender := by
  cases q <;> cases h <;> rfl

end AuthGMWNetQ

namespace AuthGMWBCWordState

/-- Local input to `AuthGMWWordState.netHandleWord` for optional actor `i?`: the party states
together with party `i`'s own view when `i? = some i`, or the empty view when `i? = none`. -/
def localState {n : ℕ} (st : AuthGMWBCWordState n) (i? : Option (Fin n)) :
    AuthGMWWordState.HybridState n :=
  { party := st.party, pub := i?.elim {} st.view }

/-- Record the message `(key, b)` in party `i`'s local view only. -/
def recordAt {n : ℕ} (κ c : ℕ) (i : Fin n) (key : AuthGMWBCKey n) (b : Bool)
    (st : AuthGMWBCWordState n) : AuthGMWBCWordState n :=
  { st with view := Function.update st.view i ((st.view i).record κ c key b) }

end AuthGMWBCWordState

/-! ### Subroutine calls and the network handler -/

/-- Give input `x` to party `i` in the broadcast session `sid` of slot `0`. -/
def qAuthGMWBC {n : ℕ} (i : Fin n) (sid : MultiBCSid n) (x : BroadcastInput (List Bool)) :
    ProbOracleComp (AuthGMWBCSubSpec n) (Option (BroadcastOutput (List Bool))) :=
  ProbOracleComp.query (spec := AuthGMWBCSubSpec n) ⟨0, i, (sid, x)⟩

/-- Redirect a program calling `AuthGMWSubSpec n` sessions `j` to the tail slots `j.succ` of
`AuthGMWBCSubSpec n` (`fMultiHComWord` at `1`, pairwise `fHComMulWord` at `e.succ.succ`). -/
def liftAuthGMWSubs {n : ℕ} {α : Type} (prog : ProbOracleComp (AuthGMWSubSpec n) α) :
    ProbOracleComp (AuthGMWBCSubSpec n) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => OracleComp.query (spec := probOracleSpec (AuthGMWBCSubSpec n)) (.inl k))
      fun c : HetSubSessionCall (pairCount n + 1) n (AuthGMWSubIn n) =>
        ProbOracleComp.query (spec := AuthGMWBCSubSpec n) ⟨c.session.succ, c.party, c.input⟩)
    prog

/-- Network handler of `authGMWHybridWordOfBC n cap`. Every reply is `AuthGMWNetR.ack`: broadcast
contents are visible to the adversary at the `fMultiBCWord` slot. Broadcasting steps guard on
`key.sender ∉ C ∧ key.valid κ c = true` (so even off-image states never emit broadcasts on invalid
keys) and retain `out.2.party` so `AuthGMWNetQ.startOpen` preserves `openStarted`. -/
def authGMWBCNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWBCNetQ n)
    (st : AuthGMWBCWordState n) :
    ProbOracleComp (AuthGMWBCSubSpec n) (AuthGMWNetR × AuthGMWBCWordState n) :=
  match q with
  | .step q =>
    match q.bcKey with
    | none => do
      let out ← liftAuthGMWSubs
        (AuthGMWWordState.netHandleWord κ c C q (st.localState q.actor?))
      pure (.ack, { st with party := out.2.party })
    | some key =>
      if key.sender ∉ C ∧ key.valid κ c = true then do
        let out ← liftAuthGMWSubs
          (AuthGMWWordState.netHandleWord κ c C q (st.localState (some key.sender)))
        let st' : AuthGMWBCWordState n := { st with party := out.2.party }
        match out.2.pub.get key with
        | some b => do
          let _ ← qAuthGMWBC key.sender (key.bcSid κ) (.broadcast [b])
          pure (.ack, st'.recordAt κ c key.sender key b)
        | none => pure (.ack, st')
      else pure (.ack, st)
  | .recv i key =>
    if i ∉ C ∧ key.valid κ c = true then do
      let r ← qAuthGMWBC i (key.bcSid κ) .poll
      match multiBCReadBit r with
      | some b => pure (.ack, st.recordAt κ c i key b)
      | none => pure (.ack, st)
    else pure (.ack, st)

/-! ### Hybrid and composed protocols -/

/-- Heterogeneous multi-session hybrid protocol for `fAuthGMWWord n cap` over an explicit
`fMultiBCWord` slot (`0`), `fMultiHComWord` (`1`), and pairwise `fHComMulWord` sessions
(`e.succ.succ`). Unlike `authGMWHybridWord` it has no shared broadcast transcript; the synchronous
`finalizeWire` (with implicit input-owner `mpGMWPairLinIn` relay) and `abort` barriers remain. -/
def authGMWHybridWordOfBC (n : ℕ) (cap : ℕ → ℕ) :
    HetMultiHybridProtocol (pairCount n + 2) n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCNetQ n) AuthGMWNetR (AuthGMWBCSubIn n) (AuthGMWBCSubOut n) := fun κ C => {
  State := AuthGMWBCWordState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).stepInput (cap κ) i x
        pure (res.1, { st with party := Function.update st.party i res.2 })
    | .inr q => authGMWBCNetHandle κ (cap κ) C q }

/-- Composed network queries of `authGMWWordProtocolOfBC n cap`. -/
abbrev AuthGMWBCCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
    RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j)

/-- Composed network replies of `authGMWWordProtocolOfBC n cap`. -/
abbrev AuthGMWBCCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 2)) ×
    RoutedNetR (AuthGMWBCSubOut n j) (AuthGMWBCSubBackR n j))

/-- Adversary queries to `authGMWWordProtocolOfBC n cap` behind static-corruption routing. -/
abbrev AuthGMWBCRealQ (n : ℕ) : Type := RoutedNetQ n (AuthGMWInput n) (AuthGMWBCCompNetQ n)

/-- Adversary replies of `authGMWWordProtocolOfBC n cap` behind static-corruption routing. -/
abbrev AuthGMWBCRealR (n : ℕ) : Type := RoutedNetR AuthGMWOutput (AuthGMWBCCompNetR n)

/-- `authGMWHybridWordOfBC n cap` composed with its ideal subroutines: `fMultiBCWord` (slot `0`),
`fMultiHComWord` (slot `1`), and pairwise-embedded `fHComMulWord` (slots `e.succ.succ`). -/
def authGMWWordProtocolOfBC (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBCCompNetQ n) (AuthGMWBCCompNetR n) :=
  composeHetFamily (authGMWHybridWordOfBC n cap) (authGMWBCSubFamily n cap)

end Cslib.Crypto.Protocols.UC

end
