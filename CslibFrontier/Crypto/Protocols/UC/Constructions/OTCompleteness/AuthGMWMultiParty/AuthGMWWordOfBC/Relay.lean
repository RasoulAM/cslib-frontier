/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary

/-!
# Relay and Simulator for the Explicit-Broadcast Authenticated-GMW Protocol

`authGMWBCRelay n cap` is an adversary against the shared-transcript protocol
`authGMWWordProtocol n cap` that presents to the environment the network of the explicit-broadcast
protocol `authGMWWordProtocolOfBC n cap` (intermediate step of `#1212`; **definitions only** — exact
execution equivalence, strict-PPT certificates, and emulation steps live in the sibling
`AuthGMWWordOfBC` modules and `AuthGMWWordOfBC.lean`). It runs `fMultiBCWord` and every party's
local transcript view itself; tail subroutine queries (`fMultiHComWord` at slot `1` and pairwise
`fHComMulWord` at slots `e + 2`) are forwarded directly with no delivery log.

* **Sync challenges and responses** of honest parties are read directly from the
  `AuthGMWNetR.pubBit` replies of `authGMWWordProtocol`.
* **Opening-readiness announcements (`openReady`)** return only `AuthGMWNetR.ack` from
  `authGMWWordProtocol`. For `n ≥ 2`, `AuthGMWBCRelay.openProbe?` picks a peer and probes the
  pairwise `fHComMulWord` session with the read-only backdoor query `HComMulBackdoor.queryMul` on
  `mpGMWMulId κ w (.pad rRole)` immediately after forwarding `AuthGMWNetQ.startOpen`.
* **Corrupted-party broadcasts** are pushed into the shared transcript only when an honest party
  first consumes them (`syncRespond`, `syncVerify`, and `sendOpen` via `relaySyncPeers`).
* **Single-party boundary (`n = 1`).** Because `pairCount 1 = 0`, an honest `startOpen 0 w 0` makes
  no subroutine call in `authGMWWordProtocol 1 cap`, so no relay against `authGMWWordProtocol 1 cap`
  can observe whether `openTo w 0` was given when `C = ∅` and `cap κ ≥ 1`. To avoid restricting the
  simulator to `n ≥ 2`, `authGMWSimWordOfBC 1 cap` instead composes `AuthGMWBCRelay.relayOne cap`
  over `AuthGMWBCRelay.peekSim (authGMWSimWord 1 cap)`, tracking whether honest `initZero` ran and
  reading `AuthGMWBackQ.queryWire` and `AuthGMWBackQ.queryOpen` directly from `fAuthGMWWord 1 cap`
  before forwarding `startOpen`. For all `n ≠ 1` (including `n = 0` and `n ≥ 2`),
  `authGMWSimWordOfBC n cap` is `compSim (authGMWSimWord n cap) (authGMWBCRelay n cap)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelayState`: state of `authGMWBCRelay n cap`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.OpenProbe`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.openProbe?`: pairwise pad-request probe coordinates for
  `AuthGMWNetQ.startOpen`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayEstablish`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayPrivate`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayOuter`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayBroadcast`: relay handlers.
* `Cslib.Crypto.Protocols.UC.authGMWBCRelay`: the relay adversary against `authGMWWordProtocol`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.Relay1State`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.peekSim`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.relayOne`: single-party (`n = 1`) simulator wrapper.
* `Cslib.Crypto.Protocols.UC.authGMWSimWordOfBC`: dummy-adversary simulator for
  `authGMWWordProtocolOfBC n cap` against `fAuthGMWWord n cap` for all `n : ℕ`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- State of `authGMWBCRelay n cap`: the locally simulated `fMultiBCWord` slot and each party's
local view of the broadcast transcript. -/
structure AuthGMWBCRelayState (n : ℕ) : Type where
  /-- The `fMultiBCWord` instance run by the relay. -/
  bc : MultiBCState n
  /-- Each party's local view of the broadcast transcript. -/
  view : Fin n → AuthGMWWordState.PubState n := fun _ => {}
  deriving DecidableEq

namespace AuthGMWBCRelay

/-- Oracle interface of the relay: the routed network of `authGMWWordProtocol n cap`. -/
abbrev RelaySpec (n : ℕ) := netSpec (AuthGMWRealQ n) (AuthGMWRealR n)

/-- Query the unrouted composed network of `authGMWWordProtocol n cap`. -/
def relayCall {n : ℕ} (q : AuthGMWCompNetQ n) :
    ProbOracleComp (RelaySpec n) (AuthGMWCompNetR n) :=
  (fun
    | .inr r => r
    | .inl _ => .inl .ack) <$> queryNet (NetR := AuthGMWRealR n) (.inr q)

/-- Extract the public bit in an outer-network reply, if any. -/
def replyBit {n : ℕ} : AuthGMWCompNetR n → Option Bool
  | .inl (.pubBit b) => b
  | _ => none

/-- Extract the routed reply of subroutine session `j`, falling back to `.inl none` on outer replies
or index mismatches. -/
def replySub {n : ℕ} (j : Fin (pairCount n + 1)) :
    AuthGMWCompNetR n → RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)
  | .inr r => (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) (AuthGMWSubBackR n)).proj j r
  | .inl _ => .inl none

/-- Whether a routed pairwise `fHComMul` reply is a `mulStatus` recording a request from `role`. -/
def replyMulReq (role : Fin 2) : RoutedNetR HComMulOutput HComMulBackR → Bool
  | .inr (.mulStatus req _ _ _) => (req role).isSome
  | _ => false

/-- Pairwise `fHComMul` coordinates probed to detect whether an honest `startOpen i w r` fired. -/
structure OpenProbe (n : ℕ) : Type where
  /-- Pairwise session index containing both `i` and `r` (or `i` and a peer when `i = r`). -/
  edge : Fin (pairCount n)
  /-- Role of the acting party `i` in `edge`. -/
  iRole : Fin 2
  /-- Role of the opening recipient `r` in `edge`. -/
  rRole : Fin 2
  deriving DecidableEq, Repr

/-- Pick a pairwise `fHComMul` session containing `i` and `r` (using `r` when `i ≠ r`, and `0` or
`1` when `i = r` and `n ≥ 2`); returns `none` only at `n = 1`. -/
def openProbe? {n : ℕ} (i r : Fin n) : Option (OpenProbe n) :=
  if hir : i ≠ r then
    some ⟨findPair i r hir, pairRoleOf i r, pairRoleOf r i⟩
  else if h0 : 0 < i.val then
    let j : Fin n := ⟨0, lt_trans h0 i.isLt⟩
    have hne : i ≠ j := fun h => Nat.ne_of_gt h0 (congrArg Fin.val h)
    some ⟨findPair i j hne, pairRoleOf i j, pairRoleOf i j⟩
  else if h1 : 1 < n then
    let j : Fin n := ⟨1, h1⟩
    have hne : i ≠ j := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [j] at hv
      omega
    some ⟨findPair i j hne, pairRoleOf i j, pairRoleOf i j⟩
  else none

/-- Classify the two non-broadcasting scheduling queries that read `AuthGMWWordState.PubState`:
`syncVerify` and `sendOpen`. -/
def privateRead? {n : ℕ} :
    AuthGMWNetQ n → Option (AuthGMWSyncKey n ⊕ (Fin n × ℕ × Fin n))
  | .syncVerify sk => some (.inl sk)
  | .sendOpen sender w r => some (.inr (sender, w, r))
  | _ => none

/-- Whether a scheduling query is `AuthGMWNetQ.initZero`. -/
def isInitZero {n : ℕ} : AuthGMWNetQ n → Bool
  | .initZero _ => true
  | _ => false

/-- Send the scheduling query `f j` on behalf of every corrupted party `j`. -/
def relaySyncPeers {n : ℕ} (C : Finset (Fin n)) (f : Fin n → AuthGMWNetQ n) :
    ProbOracleComp (RelaySpec n) Unit :=
  (List.finRange n).foldlM
    (fun _ j =>
      if j ∈ C then do
        let _ ← relayCall (.outer (f j))
        pure ()
      else pure ()) ()

/-- Decide whether the honest party `key.sender`, whose local view is `v`, emits a valid broadcast
`key` when activated, and with which bit. -/
def relayEstablish {n : ℕ} (κ : ℕ) (key : AuthGMWBCKey n) (v : AuthGMWWordState.PubState n) :
    ProbOracleComp (RelaySpec n) (Option Bool) :=
  match v.get key with
  | some b => pure (some b)
  | none =>
    if v.ready key then
      match key with
      | .syncChallenge sk =>
        replyBit <$> relayCall (.outer (.syncChallenge sk false))
      | .syncResponse sk => do
        let _ ← relayCall (.outer (.syncChallenge sk ((v.syncChallenge.lookup sk).getD false)))
        replyBit <$> relayCall (.outer (.syncRespond sk false))
      | .openReady i w r =>
        match openProbe? i r with
        | some pr => do
          let _ ← relayCall (.outer (.startOpen i w r))
          let rep ← relayCall
            (.sub pr.edge.succ (.inr (.queryMul (mpGMWMulId κ w (.pad pr.rRole)))))
          pure (if replyMulReq pr.iRole (replySub pr.edge.succ rep) then some true else none)
        | none => pure none
    else pure none

/-- Relay handler for a non-broadcasting scheduling query (`q.bcKey = none`), lazily pushing
corrupted-party broadcasts into the shared transcript before `syncVerify` and `sendOpen`. -/
def relayPrivate {n : ℕ} (C : Finset (Fin n)) (q : AuthGMWNetQ n) (s : AuthGMWBCRelayState n) :
    ProbOracleComp (RelaySpec n) (AuthGMWBCRelayState n) :=
  match privateRead? q with
  | none => do
    let _ ← relayCall (.outer q)
    pure s
  | some (.inl sk) =>
    if sk.verifier ∉ C then
      match (s.view sk.verifier).syncChallenge.lookup sk,
          (s.view sk.verifier).syncResponse.lookup sk with
      | some _, some z => do
        let _ ← relayCall (.outer (.syncRespond sk z))
        let _ ← relayCall (.outer q)
        pure s
      | _, _ => pure s
    else pure s
  | some (.inr (sender, w, r)) =>
    if sender ∉ C ∧ AuthGMWWordState.allOpenStarted (s.view sender) w r = true then do
      relaySyncPeers C fun j => .startOpen j w r
      let _ ← relayCall (.outer q)
      pure s
    else pure s

/-- Relay state after the honest party `key.sender` broadcasts `(key, b)`. -/
def emit {n : ℕ} (κ c : ℕ) (key : AuthGMWBCKey n) (b : Bool) (s : AuthGMWBCRelayState n) :
    AuthGMWBCRelayState n :=
  { bc := (s.bc.onInput key.sender (key.bcSid κ, .broadcast [b])).2
    view := Function.update s.view key.sender ((s.view key.sender).record κ c key b) }

/-- Relay state after party `i` polls the broadcast session of `key`. -/
def receive {n : ℕ} (κ c : ℕ) (i : Fin n) (key : AuthGMWBCKey n) (s : AuthGMWBCRelayState n) :
    AuthGMWBCRelayState n :=
  let res := s.bc.onInput i (key.bcSid κ, .poll)
  { bc := res.2
    view := (multiBCReadBit res.1).elim s.view fun b =>
      Function.update s.view i ((s.view i).record κ c key b) }

/-- Relay handler for outer scheduling queries. -/
def relayOuter {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWBCNetQ n)
    (s : AuthGMWBCRelayState n) :
    ProbOracleComp (RelaySpec n) (AuthGMWBCRelayState n) :=
  match q with
  | .step q =>
    match q.bcKey with
    | none => relayPrivate C q s
    | some key =>
      if key.sender ∉ C ∧ key.valid κ c = true then
        (fun o => o.elim s fun b => emit κ c key b s) <$>
          relayEstablish κ key (s.view key.sender)
      else pure s
  | .recv i key => pure (if i ∉ C ∧ key.valid κ c = true then receive κ c i key s else s)

/-- Relay handler for the routed port of slot `0`, answered by the relay's own `fMultiBCWord`
instance. -/
def relayBroadcast {n : ℕ} (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) (s : AuthGMWBCRelayState n) :
    RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) ×
      AuthGMWBCRelayState n :=
  let res := routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s.bc
  (res.1, { s with bc := res.2 })

/-! ### Single-party (`n = 1`) simulator wrapper -/

/-- Control queries of `peekSim`: either a direct pass-through query to the routed `fAuthGMW 1`
network or a query to the wrapped `authGMWSimWord 1` simulator. -/
abbrev PeekQ : Type := RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1) ⊕ AuthGMWRealQ 1

/-- Control replies of `peekSim`. -/
abbrev PeekR : Type := RoutedNetR AuthGMWOutput (AuthGMWBackR 1) ⊕ AuthGMWRealR 1

/-- Oracle interface of `relayOne`. -/
abbrev Relay1Spec := netSpec PeekQ PeekR

/-- Wrap a single-party ideal-world adversary `S` with a left pass-through channel exposing direct
queries to the routed `fAuthGMW 1` network without modifying `S`'s state. -/
def peekSim
    (S : ExecAdversary 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBackQ 1) (AuthGMWBackR 1)
      (AuthGMWRealQ 1) (AuthGMWRealR 1)) :
    Adversary 1 PeekQ PeekR (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) := fun κ C => {
  State := (S κ C).State
  init := (S κ C).init
  handle
    | .inl iq => fun s => (fun r => (.inl r, s)) <$> queryNet iq
    | .inr rq => fun s => (fun y => (.inr y.1, y.2)) <$> ((S κ C).handle rq).run s }

/-- State of `relayOne`: the `n = 1` broadcast relay state plus a latch recording whether honest
`initZero` has been scheduled. -/
structure Relay1State : Type where
  /-- Locally simulated `fMultiBCWord 1` state and party `0`'s transcript view. -/
  base : AuthGMWBCRelayState 1
  /-- Whether honest `AuthGMWNetQ.initZero` has been forwarded. -/
  zeroInit : Bool := false
  deriving DecidableEq

/-- Forward an unrouted composed-network query to the wrapped simulator inside `peekSim`. -/
def relay1SimCall (q : AuthGMWCompNetQ 1) : ProbOracleComp Relay1Spec (AuthGMWCompNetR 1) :=
  (fun
    | .inr (.inr r) => r
    | _ => .inl .ack) <$> queryNet (NetR := PeekR) (.inr (.inr q))

/-- Send a direct backdoor query to `fAuthGMWWord 1` through `peekSim`'s left channel. -/
def relay1BackCall (q : AuthGMWBackQ 1) : ProbOracleComp Relay1Spec (AuthGMWBackR 1) :=
  (fun
    | .inl (.inr r) => r
    | _ => .ack) <$> queryNet (NetR := PeekR) (.inl (.inr q))

/-- Extract the `defined` flag from an `AuthGMWBackR.wireStatus` reply. -/
def backWireDefined : AuthGMWBackR 1 → Bool
  | .wireStatus _ defined _ => defined
  | _ => false

/-- Extract party `0`'s opening vote from an `AuthGMWBackR.openStatus` reply. -/
def backOpenVoted : AuthGMWBackR 1 → Bool
  | .openStatus votes _ _ => votes 0
  | _ => false

/-- Single-party `openReady` decision: query `fAuthGMWWord 1`'s non-leaking `queryWire` and
`queryOpen` backdoors before forwarding `startOpen 0 w 0` to the wrapped simulator. -/
def relay1OpenReady (w : ℕ) (s : Relay1State) : ProbOracleComp Relay1Spec (Option Bool) :=
  match (s.base.view 0).get (.openReady 0 w 0) with
  | some b => pure (some b)
  | none => do
    let rw ← relay1BackCall (.queryWire w (.gate (.const false)))
    let ro ← relay1BackCall (.queryOpen w 0)
    let _ ← relay1SimCall (.outer (.startOpen 0 w 0))
    pure (if s.zeroInit && backWireDefined rw && backOpenVoted ro then some true else none)

/-- Outer scheduling handler of `relayOne`. -/
def relay1Outer (κ c : ℕ) (C : Finset (Fin 1)) (q : AuthGMWBCNetQ 1) (s : Relay1State) :
    ProbOracleComp Relay1Spec Relay1State :=
  match q with
  | .step q =>
    match q.bcKey with
    | none =>
      match privateRead? q with
      | some _ => pure s
      | none => do
        let _ ← relay1SimCall (.outer q)
        pure { s with zeroInit := s.zeroInit || (isInitZero q && decide ((0 : Fin 1) ∉ C)) }
    | some key =>
      if key.sender ∉ C ∧ key.valid κ c = true then
        match key with
        | .openReady _ w _ =>
          (fun o => { s with base := o.elim s.base fun b => emit κ c key b s.base }) <$>
            relay1OpenReady w s
        | .syncChallenge _ | .syncResponse _ => pure s
      else pure s
  | .recv i key =>
    pure (if i ∉ C ∧ key.valid κ c = true then
      { s with base := receive κ c i key s.base } else s)

/-- Single-party (`n = 1`) relay running atop `peekSim (authGMWSimWord 1 cap)`. -/
def relayOne (cap : ℕ → ℕ) :
    Adversary 1 (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1) PeekQ PeekR := fun κ C => {
  State := Relay1State
  init := pure { base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) C } }
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr (.outer q) => fun s =>
      (fun s' => (.inr (.inl .ack), s')) <$> relay1Outer κ (cap κ) C q s
    | .inr (.sub j q) => fun s =>
      Fin.cases (motive := fun j => RoutedNetQ 1 (AuthGMWBCSubIn 1 j) (AuthGMWBCSubBackQ 1 j) →
          ProbOracleComp Relay1Spec (AuthGMWBCRealR 1 × Relay1State))
        (fun q₀ =>
          let res := relayBroadcast C q₀ s.base
          pure (.inr (.inr ⟨0, res.1⟩), { s with base := res.2 }))
        (fun j' q' =>
          (fun r => (.inr (.inr ⟨j'.succ, replySub j' r⟩), s)) <$> relay1SimCall (.sub j' q'))
        j q }

end AuthGMWBCRelay

open AuthGMWBCRelay in
/-- Adversary against `authGMWWordProtocol n cap` presenting the network of
`authGMWWordProtocolOfBC n cap`: it runs `fMultiBCWord` and the parties' local transcript views
itself and forwards everything else (exact whenever `n = 1 → C.Nonempty ∨ cap κ = 0`). -/
def authGMWBCRelay (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWCompNetQ n) (AuthGMWCompNetR n)
      (AuthGMWBCRealQ n) (AuthGMWBCRealR n) := fun κ C => {
  State := AuthGMWBCRelayState n
  init := pure { bc := MultiBCState.init (authGMWBCCap n cap κ) (multiBCBitMsgCap κ) C }
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr (.outer q) => fun s =>
      (fun s' => (.inr (.inl .ack), s')) <$> relayOuter κ (cap κ) C q s
    | .inr (.sub j q) => fun s =>
      Fin.cases (motive := fun j => RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j) →
          ProbOracleComp (RelaySpec n) (AuthGMWBCRealR n × AuthGMWBCRelayState n))
        (fun q₀ =>
          let res := relayBroadcast C q₀ s
          pure (.inr (.inr ⟨0, res.1⟩), res.2))
        (fun j' q' =>
          (fun r => (.inr (.inr ⟨j'.succ, replySub j' r⟩), s)) <$> relayCall (.sub j' q'))
        j q }

open AuthGMWBCRelay in
/-- Dummy-adversary simulator for `authGMWWordProtocolOfBC n cap` against
`(fAuthGMWWord n cap).toProtocol`: at `n = 1` it runs `relayOne cap` atop
`peekSim (authGMWSimWord 1 cap)` to read opening-readiness status from `fAuthGMWWord 1 cap`'s
backdoor; for every `n ≠ 1` it runs `authGMWBCRelay n cap` atop `authGMWSimWord n cap`. -/
def authGMWSimWordOfBC : (n : ℕ) → (cap : ℕ → ℕ) →
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWBCRealQ n) (AuthGMWBCRealR n)
  | 1, cap => compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap)
  | n, cap => compSim (authGMWSimWord n cap) (authGMWBCRelay n cap)

end Cslib.Crypto.Protocols.UC

end
