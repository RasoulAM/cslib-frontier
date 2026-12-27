/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary

/-!
# Relay and Simulator for the Explicit-Broadcast Commitment Protocol

`multiHComBCRelay n cap` is an adversary against the shared-transcript protocol
`multiHComWordProtocol n cap` that presents to the environment the network of the
explicit-broadcast protocol `multiHComWordProtocolOfBC n cap` (intermediate step of #1212;
**definitions only** — exact execution equivalence, strict-PPT certificates, and emulation steps
live in `RelayExec`, `RelayPPT`, `RelayBounds`, `SimPPT`, and `MultiHComWordOfBC`). It runs
`fMultiBCWord` and every party's transcript view itself; everything else is forwarded. The simulator
`multiHComSimWordOfBC n cap` runs the existing simulator `multiHComSimWord n cap` underneath the
relay, so its statistical analysis is reused rather than repeated.

The relay receives no secret input: it sees only network replies of the protocol it attacks.

* Whether an honest verifier has received the commitments of a round depends only on which
  `fHCom2Word` deliveries the adversary has made. The relay keeps these in
  `MultiHComBCRelayState.log`, probing each bank before forwarding a delivery so that it logs
  exactly the deliveries that take effect.
* Challenge and response bits of honest parties are read off the replies of
  `multiHComWordProtocol`.
* Messages broadcast by corrupted parties are written into the shared transcript only when an honest
  party first uses them (`relaySyncPeers` and the corrupted-bit fields in `relayEstablish`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComBCRelayState`: relay state.
* `Cslib.Crypto.Protocols.UC.MultiHComBCRelay.relayEstablish`: decide whether an honest party can
  send a broadcast message, and with which bit.
* `Cslib.Crypto.Protocols.UC.multiHComBCRelay`: the relay.
* `Cslib.Crypto.Protocols.UC.multiHComSimWordOfBC`: the dummy-adversary simulator for
  `multiHComWordProtocolOfBC n cap` against `fMultiHComWord n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- State of `multiHComBCRelay n cap`. -/
structure MultiHComBCRelayState (n : ℕ) : Type where
  /-- The `fMultiBCWord` instance run by the relay. -/
  bc : MultiBCState n
  /-- Each party's view of the broadcast transcript. -/
  view : Fin n → MultiHComPubWordState n := fun _ => {}
  /-- Effective pairwise backdoor actions `((receiver, committer), action)`. -/
  log : List ((Fin n × Fin n) × HComBackdoor) := []
  deriving DecidableEq

namespace MultiHComBCRelay

/-- Oracle interface of the relay: the routed network of `multiHComWordProtocol n cap`. -/
abbrev RelaySpec (n : ℕ) := netSpec (MultiHComRealQ n) (MultiHComRealR n)

/-- Query the network of `multiHComWordProtocol n cap`. -/
def relayCall {n : ℕ} (q : MultiHComCompNetQ n) :
    ProbOracleComp (RelaySpec n) MultiHComCompNetR :=
  (fun
    | .inr r => r
    | .inl _ => .inl .ack) <$> queryNet (NetR := MultiHComRealR n) (.inr q)

/-- The public bit in a reply of the outer network, if any. -/
def replyBit : MultiHComCompNetR → Option Bool
  | .inl (.pubBit b) => b
  | _ => none

/-- The routed reply of a pairwise session, if any. -/
def replySub : MultiHComCompNetR → RoutedNetR HComOutput (Option HComOutput)
  | .inr r => r
  | _ => .inl none

/-- `(receiver, committer)` of bank `role` in the pairwise session `e`. -/
def pairLink {n : ℕ} (e : Fin (pairCount n)) (role : Fin 2) : Fin n × Fin n :=
  (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role),
    pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role)

/-- Read-only query revealing whether the delivery `cmd` would take effect. -/
def probe : HComBackdoor → HComBackdoor
  | .deliverCommit id => .queryCommit id
  | .deliverOpen ids => .queryOpen ids
  | .queryCommit _ | .queryOpen _ | .abort => .queryCommit 0

/-- Whether `cmd` takes effect on a bank whose abort flag is `aborted` and whose reply to
`probe cmd` is `r`. -/
def takesEffect (aborted : Bool) (cmd : HComBackdoor)
    (r : RoutedNetR HComOutput (Option HComOutput)) : Bool :=
  match cmd, r with
  | .deliverCommit _, .inr (some (.committed _)) => !aborted
  | .deliverOpen _, .inr (some (.openedLin _ _)) => !aborted
  | .abort, _ => true
  | _, _ => false

/-- Whether the data and mask commitments of round `vk.check` have been delivered to
`vk.verifier`. -/
def received {n : ℕ} (κ : ℕ) (log : List ((Fin n × Fin n) × HComBackdoor)) (vk : VerKey n) : Bool :=
  let ck := vk.check
  log.contains ((vk.verifier, ck.sender), .deliverCommit (multiHComDataSlot n κ ck.id)) &&
    log.contains ((vk.verifier, ck.sender),
      .deliverCommit (multiHComMaskSlot κ ck.id ck.challenger ck.round))

/-- Send the scheduling query `f j` on behalf of every corrupted party `j`. -/
def relaySyncPeers {n : ℕ} (C : Finset (Fin n)) (f : Fin n → MultiHComNetQ n) :
    ProbOracleComp (RelaySpec n) Unit :=
  (List.finRange n).foldlM
    (fun _ j =>
      if j ∈ C then do
        let _ ← relayCall (.outer (f j))
        pure ()
      else pure ()) ()

/-- Verifier step: check that the opening of round `vk.check` was delivered with bit `z`, and if so
write all corrupted parties' messages of that round into the shared transcript and confirm. -/
def relayVerify {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (vk : VerKey n) (ch z : Bool)
    (log : List ((Fin n × Fin n) × HComBackdoor)) :
    ProbOracleComp (RelaySpec n) (Option Bool) :=
  let ck := vk.check
  let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
  if hne : vk.verifier ≠ ck.sender then
    if log.contains ((vk.verifier, ck.sender), .deliverOpen ids) then do
      let r ← relayCall (.sub (findPair vk.verifier ck.sender hne)
        (.inr ⟨pairRoleOf ck.sender vk.verifier, .queryOpen ids⟩))
      if replySub r = .inr (some (.openedLin ids z)) then do
        relaySyncPeers C fun j => .ackMask ⟨j, ck⟩
        let _ ← relayCall (.outer (.sampleChallenge ck ch))
        let _ ← relayCall (.outer (.respondCheck ck z))
        relaySyncPeers C fun j => .verifyCheck ⟨j, ck⟩
        let _ ← relayCall (.outer (.verifyCheck vk))
        pure (some true)
      else pure none
    else pure none
  else pure none

/-- Decide whether the honest party `key.sender`, whose view is `v`, sends the message `key` when
activated, and with which bit. -/
def relayEstablish {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (key : MultiHComBCKey n)
    (v : MultiHComPubWordState n) (log : List ((Fin n × Fin n) × HComBackdoor)) :
    ProbOracleComp (RelaySpec n) (Option Bool) :=
  match v.get key with
  | some b => pure (some b)
  | none =>
    if key.valid κ c && v.ready key then
      match key with
      | .ackMask vk =>
        if received κ log vk then do
          let _ ← relayCall (.outer (.ackMask vk))
          pure (some true)
        else pure none
      | .challenge ck => do
        relaySyncPeers C fun j => .ackMask ⟨j, ck⟩
        replyBit <$> relayCall (.outer (.sampleChallenge ck false))
      | .response ck => do
        relaySyncPeers C fun j => .ackMask ⟨j, ck⟩
        let _ ← relayCall (.outer (.sampleChallenge ck ((v.challenge.lookup ck).getD false)))
        replyBit <$> relayCall (.outer (.respondCheck ck false))
      | .pubVer vk =>
        relayVerify κ C vk ((v.challenge.lookup vk.check).getD false)
          ((v.response.lookup vk.check).getD false) log
    else pure none

/-- Whether the view `v` allows forwarding a scheduling query that broadcasts nothing: a commitment
is delivered only once the receiver has read every acknowledgement and confirmation. -/
def forwardable {n : ℕ} (κ : ℕ) (v : MultiHComPubWordState n) (q : MultiHComNetQ n) : Bool :=
  q.deliverTarget?.elim true fun t => v.canDeliverCommit κ t.1 t.2

/-- Relay state after the honest party `key.sender` broadcasts `(key, b)`. -/
def emit {n : ℕ} (κ c : ℕ) (key : MultiHComBCKey n) (b : Bool) (s : MultiHComBCRelayState n) :
    MultiHComBCRelayState n :=
  { s with
    bc := (s.bc.onInput key.sender (key.bcSid κ, .broadcast [b])).2
    view := Function.update s.view key.sender ((s.view key.sender).record κ c key b) }

/-- Relay state after party `i` polls the session of `key`. -/
def receive {n : ℕ} (κ c : ℕ) (i : Fin n) (key : MultiHComBCKey n) (s : MultiHComBCRelayState n) :
    MultiHComBCRelayState n :=
  let res := s.bc.onInput i (key.bcSid κ, .poll)
  { s with
    bc := res.2
    view := (multiHComBCReadBit res.1).elim s.view fun b =>
      Function.update s.view i ((s.view i).record κ c key b) }

/-- Relay handler for scheduling queries. -/
def relayOuter {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComBCNetQ n)
    (s : MultiHComBCRelayState n) :
    ProbOracleComp (RelaySpec n) (MultiHComBCRelayState n) :=
  match q with
  | .step q =>
    match q.bcKey with
    | none =>
      if forwardable κ (s.view q.actor) q then do
        let _ ← relayCall (.outer q)
        pure s
      else pure s
    | some key =>
      if key.sender ∈ C then pure s
      else (fun o => o.elim s fun b => emit κ c key b s) <$>
        relayEstablish κ c C key (s.view key.sender) s.log
  | .recv i key => pure (if i ∉ C ∧ key.valid κ c = true then receive κ c i key s else s)

/-- Relay handler for the routed port of a pairwise session. -/
def relayPair {n : ℕ} (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor)
    (s : MultiHComBCRelayState n) :
    ProbOracleComp (RelaySpec n)
      (RoutedNetR HComOutput (Option HComOutput) × MultiHComBCRelayState n) :=
  match q with
  | .inl p => (fun r => (replySub r, s)) <$> relayCall (.sub e (.inl p))
  | .inr bq => do
    let link := pairLink e bq.sender
    let r₀ ← relayCall (.sub e (.inr ⟨bq.sender, probe bq.cmd⟩))
    let r ← relayCall (.sub e (.inr bq))
    pure (replySub r,
      if takesEffect (s.log.contains (link, .abort)) bq.cmd (replySub r₀) then
        { s with log := (link, bq.cmd) :: s.log }
      else s)

/-- Relay handler for the routed port of the broadcast slot, answered by the relay's own
`fMultiBCWord` instance. -/
def relayBroadcast {n : ℕ} (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) (s : MultiHComBCRelayState n) :
    RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) ×
      MultiHComBCRelayState n :=
  let res := routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s.bc
  (res.1, { s with bc := res.2 })

end MultiHComBCRelay

open MultiHComBCRelay in
/-- Adversary against `multiHComWordProtocol n cap` presenting the network of
`multiHComWordProtocolOfBC n cap`: it runs `fMultiBCWord` and the parties' transcript views itself
and forwards everything else. -/
def multiHComBCRelay (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n) (MultiHComCompNetQ n) MultiHComCompNetR
      (MultiHComBCRealQ n) (MultiHComBCRealR n) := fun κ C => {
  State := MultiHComBCRelayState n
  init := pure { bc := MultiBCState.init (multiHComBCCap n cap κ) (multiHComBCMsgCap κ) C }
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr (.outer q) => fun s =>
      (fun s' => (.inr (.inl .ack), s')) <$> relayOuter κ (cap κ) C q s
    | .inr (.sub j q) => fun s =>
      Fin.cases (motive := fun j => RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j) →
          ProbOracleComp (RelaySpec n) (MultiHComBCRealR n × MultiHComBCRelayState n))
        (fun q₀ =>
          let res := relayBroadcast C q₀ s
          pure (.inr (.inr ⟨0, res.1⟩), res.2))
        (fun e qₑ => (fun res => (.inr (.inr ⟨e.succ, res.1⟩), res.2)) <$> relayPair e qₑ s)
        j q }

/-- Dummy-adversary simulator for `multiHComWordProtocolOfBC n cap` against
`(fMultiHComWord n cap).toProtocol`: the relay `multiHComBCRelay n cap` run on top of the simulator
`multiHComSimWord n cap` for the shared-transcript protocol. -/
def multiHComSimWordOfBC (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComBCRealQ n) (MultiHComBCRealR n) :=
  compSim (multiHComSimWord n cap) (multiHComBCRelay n cap)

end Cslib.Crypto.Protocols.UC

end
