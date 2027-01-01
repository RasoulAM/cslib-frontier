/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.WordState
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordState
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Session, Multi-Sender Word-State Dolev–Strong Broadcast

Library infrastructure toward `#1212` (adapting the single-session word-state Dolev–Strong protocol
of `CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordState.lean`, originally from
[DolevStrong1983], §4, Theorem 3, pp. 662–663): defines the multi-session, multi-sender,
bounded-payload synchronous signature hybrid `fMultiSyncSigWord n rounds cap msgCap`, the
corresponding hybrid protocol `multiDSHybrid n t cap msgCap`, and the paired association-list
word-state protocol `multiDSWordProtocol n t cap msgCap` over `MultiDSWordState n`, keyed by
`MultiBCSid n` (fields `sid : ℕ` and `sender : Fin n`) with session-index cap `k.sid < cap κ` and
payload bit-length cap `m.length ≤ msgCap κ`.

## Why `multiDSWordProtocol` pairs per-session states

`CslibFrontier/Crypto/Protocols/UC/Constructions/DolevStrong/WordState.lean` amortizes the
constant-factor expansion of `stepHonestPartyWord` by
encoding `DSWordState n = DSHybridState n (List Bool) × SyncSigWordState n` jointly under a single
potential-padding factor (`dsWordProtocol_exists_stepPolyBounded`). Storing a single association
list `MultiDSWordState n := List (MultiBCSid n × DSWordState n)` (updated in place via
`Cslib.ForMathlib.List.upsertAssoc`) lets `multiBCTableCodec` apply each sender's potential-padded
`DSWordState n` codec entrywise without duplicating the padding or `SyncSigWordState` codecs.
`exec_multiDSWordProtocol_eq_compose` proves exact program-level UC execution equality between
`multiDSWordProtocol n t cap msgCap` and
`compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol` for
every adversary, static corruption set, environment, security parameter, and auxiliary input (using
the reachable payload-length invariant `DSWordPayloadsBounded` to verify that honest `sendRound`
calls always pass `fMultiSyncSigWord`'s `msgCap` guard).

## Computability and `of_finite` boundary

All wire ports, payload-cap guards, `MultiSyncSigWordState`, `fMultiSyncSigWord`, `multiDSHybrid`,
`MultiDSWordState`, `multiDSWordStep`, and `multiDSWordProtocol` are computable. The internal state
codecs of `fMultiSyncSigWord_isPPT` and `multiDSWordProtocol_isPPT` are `noncomputable` (extracted
from `fSyncSigWord_exists_stepPolyBounded` and `dsWordProtocol_exists_stepPolyBounded`), and their
`PPTCertificate`s certify uniform multi-tape Turing machines. `ComputableInPolyTime.of_finite` is
called only on the fixed finite corruption-set type `Finset (Fin n)` (alongside
`computable_finset_mem` on `Finset (Fin n)` and `finite_cases` on `Fin n` and the `Unit ⊕ Unit`
channel tag); never on `List Bool` payloads, chains, chain sets, or session indices.

## Scope and model boundary

* **Fixed `(n, t)` and non-polynomial padding constant:** `n ≥ 1` and `t : ℕ` (and `rounds : ℕ`)
  are fixed constants, not functions of `κ`. Inheriting `dsGrowthConst n t`, the implicit
  per-step constant is exponential in `n * (t + 2)`; strict PPT and degree-`1` `StepPolyBounded`
  hold in `κ`, `replyBound`, request length, and state length for each fixed `(n, t)`, and
  Theorem 3's `O(n²)` communication bound is not claimed.
* **No `Machine.IsReplyBounded` claim:** `multiDSWordProtocol_exists_stepPolyBounded` provides the
  degree-`1` `StepPolyBounded` certificate; no global `Machine.IsReplyBounded` bound is claimed.
* **Word-port UC model and remaining scope:** all statements live in this library's
  static-corruption, pull-based, monolithic-state word-port UC model over the library-specific
  `fMultiSyncSigWord` hybrid; no equivalence with interactive Turing machine UC [Canetti2020] is
  claimed. The companion multi-session simulator and UC emulation of `fMultiBCWord` are outside
  this module (`#1212`); `DSWordPayloadsBounded`, `multiDSFullNetQEquiv`, and the single-key step
  lemmas prepare that interface.

## Main definitions

* `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigIn`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigBackQ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiDSNetQ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiDSFullNetQ`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSFullNetQEquiv`: multiplexed wire types and
  key-extraction equivalence.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiSyncSigInPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiSyncSigPartyPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiSyncSigBackPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiSyncSigIdealNetPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSNetPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSFullNetPort`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSRoutedNetPort`: computable total binary word ports.
* `Cslib.Crypto.Protocols.UC.DolevStrong.syncSigInFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.syncSigBackQFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.syncSigBackReject`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigWordState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigWordState.init`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigWordState.getSession`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigWordState.onInput`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiSyncSigWordState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.fMultiSyncSigWord`: bounded-payload multi-session
  `fSyncSigWord` hybrid functionality.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSHybrid`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.MultiDSWordState`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSInitSession`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSGetSession`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSNetQFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSNetReject`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordStep`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocol`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded`: hybrid protocol, paired
  association-list word-state protocol, pure step, and payload-length invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.DolevStrong.fMultiSyncSigWord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocol_polyBounded`: zero call budgets.
* `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSGetSession_step_inl`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSGetSession_step_inr`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordStep_wf`: single-key step isolation and
  `MultiBCTableWF` preservation.
* `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded.init`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded.stepHonestPartyWord`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded.decided`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded.dsWordStep`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.DSWordPayloadsBounded.multiDSWordStep`: preservation of
  the `msgCap` payload bound and boundedness of every decided output.
* `Cslib.Crypto.Protocols.UC.DolevStrong.exec_multiDSWordProtocol_eq_compose`: exact program-level
  UC execution equality with `compose (multiDSHybrid ...) (fMultiSyncSigWord ...).toProtocol`.
* `Cslib.Crypto.Protocols.UC.DolevStrong.length_multiDSFullNetQEquiv_le`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_multiDSFullNetQEquiv`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_syncSigInFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_syncSigBackQFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_multiDSNetQFits`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.computable_multiDSNetReject`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.length_multiDSNetReject_le`: codec, guard, and
  rejection-length certificates shared with the companion multi-session simulator (`#1212`).
* `Cslib.Crypto.Protocols.UC.DolevStrong.fMultiSyncSigWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocol_isPPT`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordProtocol_exists_stepPolyBounded`,
  `Cslib.Crypto.Protocols.UC.DolevStrong.multiDSWordStep_exists_pot_le`: uniform
  strict-PPT certificates, degree-`1` `StepPolyBounded` certificate, and capacity-independent
  linear step potential.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)

/-! ### Wire types, payload-cap guards, and binary word ports -/

/-- Per-party input type of `fMultiSyncSigWord`. -/
abbrev MultiSyncSigIn (n : ℕ) : Type := MultiBCSid n × SyncSigIn n (List Bool)

/-- Backdoor query type of `fMultiSyncSigWord`. -/
abbrev MultiSyncSigBackQ (n : ℕ) : Type := MultiBCSid n × SyncSigBackQ n (List Bool)

/-- Party-activation network query type of `multiDSHybrid`. -/
abbrev MultiDSNetQ (n : ℕ) : Type := MultiBCSid n × DSNetQ n

/-- Full network query type of `multiDSWordProtocol`, matching
`compose (multiDSHybrid ...) (fMultiSyncSigWord ...).toProtocol`. -/
abbrev MultiDSFullNetQ (n : ℕ) : Type :=
  MultiDSNetQ n ⊕ RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)

/-- Canonical equivalence factoring the `MultiBCSid n` key out of `MultiDSFullNetQ n`. -/
@[expose] def multiDSFullNetQEquiv (n : ℕ) :
    MultiDSFullNetQ n ≃ MultiBCSid n × DSFullNetQ n (List Bool) where
  toFun
    | .inl (k, nq) => (k, .inl nq)
    | .inr (.inl (i, (k, x))) => (k, .inr (.inl (i, x)))
    | .inr (.inr (k, bq)) => (k, .inr (.inr bq))
  invFun
    | (k, .inl nq) => .inl (k, nq)
    | (k, .inr (.inl (i, x))) => .inr (.inl (i, (k, x)))
    | (k, .inr (.inr bq)) => .inr (.inr (k, bq))
  left_inv q := by rcases q with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv q := by rcases q with ⟨_, _ | ⟨_, _⟩ | _⟩ <;> rfl

/-- Per-party word port of `fMultiSyncSigWord`. -/
abbrev multiSyncSigInPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncSigIn n) (SyncSigOut n (List Bool)) :=
  multiBCKeyedPort n (syncSigInPort n)

/-- `n`-party word port of `fMultiSyncSigWord`. -/
abbrev multiSyncSigPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × MultiSyncSigIn n) (Option (SyncSigOut n (List Bool))) :=
  WordPort.party (multiSyncSigInPort n)

/-- Backdoor word port of `fMultiSyncSigWord`. -/
abbrev multiSyncSigBackPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) :=
  multiBCKeyedPort n (syncSigBackPort n)

/-- Statically routed network word port of `fMultiSyncSigWord`. -/
abbrev multiSyncSigIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n))
      (RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool))) :=
  WordPort.sum (multiSyncSigPartyPort n) (multiSyncSigBackPort n)

/-- Party-activation network word port of `multiDSHybrid`. -/
abbrev multiDSNetPort (n : ℕ) [NeZero n] : WordPort (MultiDSNetQ n) DSNetR :=
  multiBCKeyedPort n (dsNetPort n)

/-- Full network word port of `multiDSWordProtocol`. -/
abbrev multiDSFullNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) :=
  WordPort.sum (multiDSNetPort n) (multiSyncSigIdealNetPort n)

/-- Statically routed network word port of `multiDSWordProtocol`. -/
abbrev multiDSRoutedNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (MultiBCInput n) (MultiDSFullNetQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (DSFullNetR n (List Bool))) :=
  WordPort.sum (multiBCPartyPort n) (multiDSFullNetPort n)

/-- Whether every chain payload in a `SyncSigIn` query has bit length at most `msgCap`. -/
@[expose] def syncSigInFits {n : ℕ} (msgCap : ℕ) : SyncSigIn n (List Bool) → Bool
  | .readInbox => true
  | .sendRound _ chains => decide (∀ ch ∈ chains, ch.msg.length ≤ msgCap)

/-- Whether a `SyncSigBackQ` query carries only chain payloads of bit length at most `msgCap`. -/
@[expose] def syncSigBackQFits {n : ℕ} (msgCap : ℕ) : SyncSigBackQ n (List Bool) → Bool
  | .inject _ ch => decide (ch.msg.length ≤ msgCap)
  | .inspectParty _ | .advanceRound => true

/-- Canonical constant-size rejection reply for an out-of-range or oversized `SyncSigBackQ`. -/
@[expose] def syncSigBackReject {n : ℕ} : SyncSigBackQ n (List Bool) → SyncSigBackR n (List Bool)
  | .inspectParty _ => .partyView 0 false ∅
  | .inject _ _ => .injected false
  | .advanceRound => .advanced false

/-! ### Multi-session `fMultiSyncSigWord` hybrid functionality -/

/-- Computable word-encodable state of `fMultiSyncSigWord`. -/
structure MultiSyncSigWordState (n : ℕ) : Type where
  /-- Exclusive upper bound on valid session indices `k.sid < cap`, fixed at initialization. -/
  cap : ℕ
  /-- Inclusive upper bound on valid chain payload lengths, fixed at initialization. -/
  msgCap : ℕ
  /-- Static corruption set, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- Active single-session `SyncSigWordState` records, updated in place via `upsertAssoc`. -/
  sessions : List (MultiBCSid n × SyncSigWordState n) := []

namespace MultiSyncSigWordState

/-- Initial `MultiSyncSigWordState` at caps `(cap, msgCap)` and static corruption set `C`. -/
@[expose] def init {n : ℕ} (cap msgCap : ℕ) (C : Finset (Fin n)) : MultiSyncSigWordState n :=
  { cap := cap, msgCap := msgCap, corrupt := C }

/-- Look up session `k`, defaulting to `{ corrupt := s.corrupt }` when untouched. -/
@[expose] def getSession {n : ℕ} (s : MultiSyncSigWordState n) (k : MultiBCSid n) :
    SyncSigWordState n :=
  (s.sessions.lookup k).getD { corrupt := s.corrupt }

/-- Pure party-port transition of `fMultiSyncSigWord`. Rejects out-of-range `k.sid ≥ s.cap` and
oversized `sendRound` batches with `(none, s)` without mutating state. -/
@[expose] def onInput {n : ℕ} (rounds : ℕ) (i : Fin n) (q : MultiSyncSigIn n)
    (s : MultiSyncSigWordState n) :
    Option (SyncSigOut n (List Bool)) × MultiSyncSigWordState n :=
  let (k, x) := q
  if k.sid < s.cap ∧ syncSigInFits s.msgCap x = true then
    let res := (s.getSession k).onInput k.sender rounds i x
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (none, s)

/-- Pure backdoor transition of `fMultiSyncSigWord`. Rejects out-of-range `k.sid ≥ s.cap` and
oversized `inject` chains with `(syncSigBackReject bq, s)` without mutating state. -/
@[expose] def onBackdoor {n : ℕ} (rounds : ℕ) (q : MultiSyncSigBackQ n)
    (s : MultiSyncSigWordState n) : SyncSigBackR n (List Bool) × MultiSyncSigWordState n :=
  let (k, bq) := q
  if k.sid < s.cap ∧ syncSigBackQFits s.msgCap bq = true then
    let res := (s.getSession k).onBackdoor k.sender rounds bq
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (syncSigBackReject bq, s)

end MultiSyncSigWordState

/-- Multi-session, multi-sender, bounded-payload synchronous PKI hybrid functionality multiplexing
`fSyncSigWord n k.sender rounds` over `k : MultiBCSid n` with `k.sid < cap κ` and chain payload
length `≤ msgCap κ`. -/
@[expose] def fMultiSyncSigWord (n rounds : ℕ) (cap msgCap : ℕ → ℕ) :
    IdealFunctionality n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool)) where
  State := MultiSyncSigWordState n
  init κ C := pure (MultiSyncSigWordState.init (cap κ) (msgCap κ) C)
  onInput i q s := pure (s.onInput rounds i q)
  onBackdoor q s := pure (s.onBackdoor rounds q)

/-- `fMultiSyncSigWord` has polynomial call budget `0`. -/
theorem fMultiSyncSigWord_polyBounded (n rounds : ℕ) (cap msgCap : ℕ → ℕ) :
    (fMultiSyncSigWord n rounds cap msgCap).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  exact ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩

/-! ### `multiDSHybrid`, `MultiDSWordState`, and `multiDSWordProtocol` -/

/-- Multi-session, multi-sender Dolev–Strong hybrid protocol over
`fMultiSyncSigWord n (t + 1) cap msgCap`, storing per-session `DSHybridState` records in a lazy
association list. -/
@[expose] def multiDSHybrid (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    HybridProtocol n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSNetQ n) DSNetR (MultiSyncSigIn n) (SyncSigOut n (List Bool)) := fun κ C => {
  State := List (MultiBCSid n × DSHybridState n (List Bool))
  init := pure []
  handle
    | .inl (i, (k, x)) => fun tbl =>
      if i ∉ C ∧ k.sid < cap κ ∧ bcInputFits (msgCap κ) x = true then
        let stH := (tbl.lookup k).getD {}
        match x with
        | .broadcast m => pure (none, upsertAssoc k (stH.recordSenderInput k.sender i m) tbl)
        | .poll => pure ((stH.decided t i).map .delivered, upsertAssoc k stH tbl)
      else pure (none, tbl)
    | .inr (k, .stepParty i) => fun tbl =>
      if k.sid < cap κ ∧ i ∉ C then do
        let res? ← ProbOracleComp.query
          (spec := partySpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool))) (i, (k, .readInbox))
        match res? with
        | some (.inbox r inbox) =>
          let step := dsRoundCompute k.sender t i r inbox ((tbl.lookup k).getD {})
          match step.2 with
          | some chains =>
            let _ ← ProbOracleComp.query
              (spec := partySpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool)))
              (i, (k, .sendRound r chains))
            return (.ack, upsertAssoc k step.1 tbl)
          | none => return (.ack, upsertAssoc k step.1 tbl)
        | _ => return (.ack, tbl)
      else pure (.ack, tbl) }

/-- Computable association-list state of `multiDSWordProtocol`, pairing each active session's
`DSHybridState` and `SyncSigWordState` inside `DSWordState n`. -/
abbrev MultiDSWordState (n : ℕ) : Type := List (MultiBCSid n × DSWordState n)

/-- Fresh single-session `DSWordState n` under static corruption set `C`. -/
@[expose] def multiDSInitSession {n : ℕ} (C : Finset (Fin n)) : DSWordState n :=
  ({}, { corrupt := C })

/-- Look up session `k` in `MultiDSWordState n`, defaulting to `multiDSInitSession C`. -/
@[expose] def multiDSGetSession {n : ℕ} (C : Finset (Fin n)) (tbl : MultiDSWordState n)
    (k : MultiBCSid n) : DSWordState n :=
  (tbl.lookup k).getD (multiDSInitSession C)

/-- Admission guard for a `MultiDSFullNetQ n` activation at `(C, cap, msgCap)`. -/
@[expose] def multiDSNetQFits {n : ℕ} (C : Finset (Fin n)) (cap msgCap : ℕ) :
    MultiDSFullNetQ n → Bool
  | .inl (k, .stepParty i) => decide (k.sid < cap ∧ i ∉ C)
  | .inr (.inl (i, (k, x))) => decide (i ∈ C ∧ k.sid < cap ∧ syncSigInFits msgCap x = true)
  | .inr (.inr (k, bq)) => decide (k.sid < cap ∧ syncSigBackQFits msgCap bq = true)

/-- Canonical constant-size rejection reply for a `MultiDSFullNetQ n` activation failing
`multiDSNetQFits`. -/
@[expose] def multiDSNetReject {n : ℕ} : MultiDSFullNetQ n → DSFullNetR n (List Bool)
  | .inl _ => .inl .ack
  | .inr (.inl _) => .inr (.inl none)
  | .inr (.inr (_, bq)) => .inr (.inr (syncSigBackReject bq))

/-- Pure single-activation transition of `multiDSWordProtocol`. Rejected activations (corrupt
party-port calls, out-of-range `k.sid ≥ cap`, or oversized payloads) leave `tbl` unchanged. -/
@[expose] def multiDSWordStep {n : ℕ} (t cap msgCap : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (tbl : MultiDSWordState n) :
    protocolSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) q × MultiDSWordState n :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < cap ∧ bcInputFits msgCap x = true then
      let res := dsWordStep k.sender t C (.inl (i, x)) (multiDSGetSession C tbl k)
      (res.1, upsertAssoc k res.2 tbl)
    else (none, tbl)
  | .inr nq =>
    if multiDSNetQFits C cap msgCap nq = true then
      let (k, iq) := multiDSFullNetQEquiv n nq
      let res := dsWordStep k.sender t C (.inr iq) (multiDSGetSession C tbl k)
      (res.1, upsertAssoc k res.2 tbl)
    else (multiDSNetReject nq, tbl)

/-- Multi-session, multi-sender, bounded-payload word-state Dolev–Strong protocol over
`MultiDSWordState n` (exact `exec`-equivalent of
`compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol`; see
`exec_multiDSWordProtocol_eq_compose`). -/
@[expose] def multiDSWordProtocol (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    Protocol n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) := fun κ C =>
  { State := MultiDSWordState n
    init := pure []
    handle := fun q tbl => pure (multiDSWordStep t (cap κ) (msgCap κ) C q tbl) }

/-- `multiDSWordProtocol` has polynomial call budget `0`. -/
theorem multiDSWordProtocol_polyBounded (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    (multiDSWordProtocol n t cap msgCap).PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  exact ⟨.pure _ 0, fun _ _ => .pure _ 0⟩

/-- Single-key isolation for `multiDSWordStep` on the party port. -/
theorem multiDSGetSession_step_inl {n : ℕ} (t cap msgCap : ℕ) (C : Finset (Fin n))
    (i : Fin n) (k k' : MultiBCSid n) (x : BroadcastInput (List Bool))
    (tbl : MultiDSWordState n) :
    multiDSGetSession C (multiDSWordStep t cap msgCap C (.inl (i, (k, x))) tbl).2 k' =
      if i ∉ C ∧ k.sid < cap ∧ bcInputFits msgCap x = true ∧ k' = k then
        (dsWordStep k.sender t C (.inl (i, x)) (multiDSGetSession C tbl k)).2
      else multiDSGetSession C tbl k' := by
  dsimp only [multiDSWordStep]
  by_cases hg : i ∉ C ∧ k.sid < cap ∧ bcInputFits msgCap x = true
  · by_cases hk : k' = k <;> simp [hg, hk, multiDSGetSession, lookup_upsertAssoc]
  · have hng : ¬ (i ∉ C ∧ k.sid < cap ∧ bcInputFits msgCap x = true ∧ k' = k) :=
      fun h => hg ⟨h.1, h.2.1, h.2.2.1⟩
    simp [hg, hng]

/-- Single-key isolation for `multiDSWordStep` on the full network port. -/
theorem multiDSGetSession_step_inr {n : ℕ} (t cap msgCap : ℕ) (C : Finset (Fin n))
    (nq : MultiDSFullNetQ n) (k' : MultiBCSid n) (tbl : MultiDSWordState n) :
    let (k, iq) := multiDSFullNetQEquiv n nq
    multiDSGetSession C (multiDSWordStep t cap msgCap C (.inr nq) tbl).2 k' =
      if multiDSNetQFits C cap msgCap nq = true ∧ k' = k then
        (dsWordStep k.sender t C (.inr iq) (multiDSGetSession C tbl k)).2
      else multiDSGetSession C tbl k' := by
  dsimp only [multiDSWordStep]
  by_cases hg : multiDSNetQFits C cap msgCap nq = true
  · by_cases hk : k' = (multiDSFullNetQEquiv n nq).1 <;>
      simp [hg, hk, multiDSGetSession, lookup_upsertAssoc]
  · simp [hg]

private theorem multiDSNetQFits_key_lt {n cap msgCap : ℕ} {C : Finset (Fin n)}
    {nq : MultiDSFullNetQ n} (h : multiDSNetQFits C cap msgCap nq = true) :
    (multiDSFullNetQEquiv n nq).1.sid < cap := by
  rcases nq with ⟨k, ⟨i⟩⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩
  · exact (of_decide_eq_true h).1
  · exact (of_decide_eq_true h).2.1
  · exact (of_decide_eq_true h).1

/-- Every `multiDSWordStep` activation preserves `MultiBCTableWF cap`. -/
theorem multiDSWordStep_wf {n : ℕ} (t cap msgCap : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) {tbl : MultiDSWordState n}
    (hwf : MultiBCTableWF cap tbl) :
    MultiBCTableWF cap (multiDSWordStep t cap msgCap C q tbl).2 := by
  rcases q with ⟨i, k, x⟩ | nq <;> dsimp only [multiDSWordStep] <;> split_ifs with h
  · exact hwf.upsertAssoc h.2.1 _
  · exact hwf
  · exact hwf.upsertAssoc (multiDSNetQFits_key_lt h) _
  · exact hwf

/-! ### Payload-length invariant and exact equivalence with `compose` -/

/-- Every payload stored in a single-session `DSWordState n` (sender input, extracted sets, and
current/previous `SyncSigWordState` chain buffers) has bit length at most `B`. -/
structure DSWordPayloadsBounded {n : ℕ} (B : ℕ) (st : DSWordState n) : Prop where
  /-- Recorded sender input fits in `B` bits. -/
  senderInput : ∀ m ∈ st.1.senderInput, m.length ≤ B
  /-- Every extracted message of every party fits in `B` bits. -/
  extracted : ∀ i, ∀ m ∈ st.1.extracted i, m.length ≤ B
  /-- Every current-round honest outbox chain payload fits in `B` bits. -/
  outbox : ∀ i, ∀ ch ∈ st.2.outbox i, ch.msg.length ≤ B
  /-- Every current-round injected chain payload fits in `B` bits. -/
  injected : ∀ i, ∀ ch ∈ st.2.injected i, ch.msg.length ≤ B
  /-- Every previous-round honest chain payload fits in `B` bits. -/
  prevHonest : ∀ ch ∈ st.2.prevHonest, ch.msg.length ≤ B
  /-- Every previous-round injected chain payload fits in `B` bits. -/
  prevInjected : ∀ i, ∀ ch ∈ st.2.prevInjected i, ch.msg.length ≤ B

namespace DSWordPayloadsBounded

/-- The fresh session state `multiDSInitSession C` satisfies `DSWordPayloadsBounded B`. -/
theorem init {n : ℕ} (B : ℕ) (C : Finset (Fin n)) :
    DSWordPayloadsBounded B (multiDSInitSession C) :=
  ⟨fun _ h => by simp [multiDSInitSession] at h, fun _ _ h => by simp [multiDSInitSession] at h,
    fun _ _ h => by simp [multiDSInitSession] at h, fun _ _ h => by simp [multiDSInitSession] at h,
    fun _ h => by simp [multiDSInitSession] at h, fun _ _ h => by simp [multiDSInitSession] at h⟩

private theorem prevInbox {n B : ℕ} {st : DSWordState n} (h : DSWordPayloadsBounded B st)
    (i : Fin n) {ch : SyncSigChain n (List Bool)}
    (hch : ch ∈ if st.2.currentRound = 0 then ∅ else st.2.prevInbox i) :
    ch.msg.length ≤ B := by
  split_ifs at hch
  · simp at hch
  · rcases Finset.mem_union.mp hch with hh | hi
    · exact h.prevHonest ch hh
    · exact h.prevInjected i ch hi

private theorem roundCompute_chains {n B t : ℕ} {st : DSWordState n}
    (h : DSWordPayloadsBounded B st) (sender i : Fin n) :
    let inb := if st.2.currentRound = 0 then ∅ else st.2.prevInbox i
    let res := dsRoundCompute sender t i st.2.currentRound inb st.1
    (∀ m ∈ res.1.senderInput, m.length ≤ B) ∧
      (∀ j, ∀ m ∈ res.1.extracted j, m.length ≤ B) ∧
      (∀ chains ∈ res.2, ∀ ch ∈ chains, ch.msg.length ≤ B) := by
  dsimp only [dsRoundCompute]
  split_ifs with h1 h2 h3 h4
  · exact ⟨h.senderInput, h.extracted, fun _ hc => nomatch hc⟩
  · cases hsi : st.1.senderInput with
    | none =>
      exact ⟨fun _ hm => by simp [hsi] at hm, h.extracted, fun _ hc => by simp at hc⟩
    | some m =>
      refine ⟨fun m' hm' => ?_, fun j m' hm' => ?_, fun chains hc ch hch => ?_⟩
      · simp only [Option.mem_def, Option.some.injEq] at hm'
        exact hm' ▸ h.senderInput m hsi
      · by_cases hj : j = i
        · subst hj
          dsimp only at hm'
          rw [Function.update_self, Finset.mem_insert] at hm'
          exact hm'.elim (fun he => he ▸ h.senderInput m hsi) (h.extracted j m')
        · dsimp only at hm'
          rw [Function.update_of_ne hj] at hm'
          exact h.extracted j m' hm'
      · simp only [Option.mem_def, Option.some.injEq] at hc
        subst hc
        rw [Finset.mem_singleton.mp hch]
        exact h.senderInput m hsi
  · exact ⟨h.senderInput, h.extracted, fun _ hc _ hch => by
      simp only [Option.mem_def, Option.some.injEq] at hc
      subst hc
      simp at hch⟩
  · refine ⟨h.senderInput, fun j m' hm' => ?_, fun chains hc ch hch => ?_⟩
    · by_cases hj : j = i
      · subst hj
        dsimp only at hm'
        rw [Function.update_self, extractNew, Finset.mem_union, Finset.mem_image] at hm'
        rcases hm' with he | ⟨ch, hch, rfl⟩
        · exact h.extracted j m' he
        · exact h.prevInbox j (by simp [h2, hch])
      · dsimp only at hm'
        rw [Function.update_of_ne hj] at hm'
        exact h.extracted j m' hm'
    · simp only [Option.mem_def, Option.some.injEq] at hc
      subst hc
      obtain ⟨ch₀, hch₀, rfl⟩ := Finset.mem_image.mp hch
      exact h.prevInbox (ch := ch₀) i (by simp [h2, (Finset.mem_filter.mp hch₀).1])
  · refine ⟨h.senderInput, fun j m' hm' => ?_, fun _ hc => nomatch hc⟩
    by_cases hj : j = i
    · subst hj
      dsimp only at hm'
      rw [Function.update_self, extractNew, Finset.mem_union, Finset.mem_image] at hm'
      rcases hm' with he | ⟨ch, hch, rfl⟩
      · exact h.extracted j m' he
      · exact h.prevInbox j (by simp [h2, hch])
    · dsimp only at hm'
      rw [Function.update_of_ne hj] at hm'
      exact h.extracted j m' hm'

private theorem syncSig_onInput {n B rounds : ℕ} {st : DSWordState n}
    (h : DSWordPayloadsBounded B st) (sender i : Fin n) {x : SyncSigIn n (List Bool)}
    (hx : syncSigInFits B x = true) :
    DSWordPayloadsBounded B (st.1, (st.2.onInput sender rounds i x).2) := by
  cases x with
  | readInbox => exact h
  | sendRound r chains =>
    dsimp only [SyncSigWordState.onInput]
    split_ifs
    · refine ⟨h.senderInput, h.extracted, fun j ch hch => ?_, h.injected, h.prevHonest,
        h.prevInjected⟩
      by_cases hj : j = i
      · subst hj
        dsimp only at hch
        rw [Function.update_self, Finset.mem_filter] at hch
        exact of_decide_eq_true hx ch hch.1
      · dsimp only at hch
        rw [Function.update_of_ne hj] at hch
        exact h.outbox j ch hch
    · exact h

private theorem syncSig_onBackdoor {n B rounds : ℕ} {st : DSWordState n}
    (h : DSWordPayloadsBounded B st) (sender : Fin n) {bq : SyncSigBackQ n (List Bool)}
    (hbq : syncSigBackQFits B bq = true) :
    DSWordPayloadsBounded B (st.1, (st.2.onBackdoor sender rounds bq).2) := by
  cases bq with
  | inspectParty _ => exact h
  | inject rec ch =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs
    · refine ⟨h.senderInput, h.extracted, h.outbox, fun j ch' hch' => ?_, h.prevHonest,
        h.prevInjected⟩
      by_cases hj : j = rec
      · subst hj
        dsimp only at hch'
        rw [Function.update_self, Finset.mem_insert] at hch'
        exact hch'.elim (fun he => he ▸ of_decide_eq_true hbq) (h.injected j ch')
      · dsimp only at hch'
        rw [Function.update_of_ne hj] at hch'
        exact h.injected j ch' hch'
    · exact h
  | advanceRound =>
    dsimp only [SyncSigWordState.onBackdoor]
    split_ifs
    · refine ⟨h.senderInput, h.extracted, fun _ _ hc => by simp at hc,
        fun _ _ hc => by simp at hc, fun ch hch => ?_, h.injected⟩
      obtain ⟨p, _, hp⟩ := mem_honestOutboxChains_iff.mp hch
      exact h.outbox p ch hp
    · exact h

/-- `stepHonestPartyWord` preserves `DSWordPayloadsBounded B`. -/
theorem stepHonestPartyWord {n B t : ℕ} {st : DSWordState n} (h : DSWordPayloadsBounded B st)
    (sender i : Fin n) :
    DSWordPayloadsBounded B (DolevStrong.stepHonestPartyWord sender t i st.1 st.2) := by
  obtain ⟨hsi, hext, hch⟩ := h.roundCompute_chains (t := t) sender i
  dsimp only [DolevStrong.stepHonestPartyWord]
  set res := dsRoundCompute sender t i st.2.currentRound
    (if st.2.currentRound = 0 then ∅ else st.2.prevInbox i) st.1
  have hmid : DSWordPayloadsBounded B (res.1, st.2) :=
    ⟨hsi, hext, h.outbox, h.injected, h.prevHonest, h.prevInjected⟩
  cases hc : res.2 with
  | none => exact hmid
  | some chains =>
    exact hmid.syncSig_onInput sender i (decide_eq_true (hch chains hc))

/-- Any non-fallback message decided in a `DSWordPayloadsBounded B` state has length `≤ B`. -/
theorem decided {n B t : ℕ} {st : DSWordState n} (h : DSWordPayloadsBounded B st)
    {i : Fin n} {m : List Bool} (hd : st.1.decided t i = some (some m)) : m.length ≤ B := by
  have hm : m ∈ st.1.extracted i :=
    decideSingleton_eq_some_iff.mp ((decided_eq_some_iff t st.1 i).mp hd).2 ▸
      Finset.mem_singleton_self m
  exact h.extracted i m hm

/-- `dsWordStep` preserves `DSWordPayloadsBounded B` whenever any incoming payload in `q` satisfies
the corresponding `B`-bit guard (`bcInputFits`, `syncSigInFits`, or `syncSigBackQFits`). -/
theorem dsWordStep {n B t : ℕ} {C : Finset (Fin n)} {st : DSWordState n}
    (h : DSWordPayloadsBounded B st) (sender : Fin n)
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool))
    (hq : match q with
      | .inl (_, x) => bcInputFits B x = true
      | .inr (.inl _) => True
      | .inr (.inr (.inl (_, x))) => syncSigInFits B x = true
      | .inr (.inr (.inr bq)) => syncSigBackQFits B bq = true) :
    DSWordPayloadsBounded B (DolevStrong.dsWordStep sender t C q st).2 := by
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | (⟨i, x⟩ | bq)
  · dsimp only [DolevStrong.dsWordStep]
    split_ifs
    · exact h
    · cases x with
      | poll => exact h
      | broadcast m =>
        dsimp only [DSHybridState.recordSenderInput]
        split_ifs
        · refine { h with senderInput := fun m' hm' => ?_ }
          rw [Option.mem_def, Option.some.injEq] at hm'
          exact hm' ▸ of_decide_eq_true hq
        · exact h
  · dsimp only [DolevStrong.dsWordStep]
    split_ifs
    · exact h
    · exact h.stepHonestPartyWord sender i
  · dsimp only [DolevStrong.dsWordStep, dsSyncSigStepRouted]
    rw [routedPure_inl]
    split_ifs
    · exact h.syncSig_onInput sender i hq
    · exact h
  · dsimp only [DolevStrong.dsWordStep, dsSyncSigStepRouted]
    rw [routedPure_inr]
    exact h.syncSig_onBackdoor sender hq

private theorem dsWordStep_of_netFits {n B t cap : ℕ} {C : Finset (Fin n)} {st : DSWordState n}
    (h : DSWordPayloadsBounded B st) {nq : MultiDSFullNetQ n}
    (hnq : multiDSNetQFits C cap B nq = true) :
    DSWordPayloadsBounded B (DolevStrong.dsWordStep (multiDSFullNetQEquiv n nq).1.sender t C
      (.inr (multiDSFullNetQEquiv n nq).2) st).2 := by
  refine h.dsWordStep _ _ ?_
  rcases nq with ⟨_, ⟨_⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
  · trivial
  · exact (of_decide_eq_true hnq).2.2
  · exact (of_decide_eq_true hnq).2

/-- `multiDSWordStep` preserves `DSWordPayloadsBounded msgCap` at every session key. -/
theorem multiDSWordStep {n t cap msgCap : ℕ} {C : Finset (Fin n)} {tbl : MultiDSWordState n}
    (h : ∀ k, DSWordPayloadsBounded msgCap (multiDSGetSession C tbl k))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (k' : MultiBCSid n) :
    DSWordPayloadsBounded msgCap
      (multiDSGetSession C (DolevStrong.multiDSWordStep t cap msgCap C q tbl).2 k') := by
  rcases q with ⟨i, k, x⟩ | nq
  · rw [multiDSGetSession_step_inl]
    split_ifs with hg
    · exact (h k).dsWordStep k.sender (.inl (i, x)) hg.2.2.1
    · exact h k'
  · have hstep := multiDSGetSession_step_inr t cap msgCap C nq k' tbl
    dsimp only at hstep
    rw [hstep]
    split_ifs with hg
    · exact (h _).dsWordStep_of_netFits hg.1
    · exact h k'

end DSWordPayloadsBounded

private abbrev MultiDSCompState (n : ℕ) : Type :=
  List (MultiBCSid n × DSHybridState n (List Bool)) × MultiSyncSigWordState n

private def multiDSCompToFn {n : ℕ} (st : MultiDSCompState n) (k : MultiBCSid n) : DSWordState n :=
  ((st.1.lookup k).getD {}, st.2.getSession k)

private def multiDSFnStep {n : ℕ} (t c mc : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (f : MultiBCSid n → DSWordState n) :
    protocolSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) q × (MultiBCSid n → DSWordState n) :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < c ∧ bcInputFits mc x = true then
      let res := dsWordStep k.sender t C (.inl (i, x)) (f k)
      (res.1, Function.update f k res.2)
    else (none, f)
  | .inr nq =>
    if multiDSNetQFits C c mc nq = true then
      let (k, iq) := multiDSFullNetQEquiv n nq
      let res := dsWordStep k.sender t C (.inr iq) (f k)
      (res.1, Function.update f k res.2)
    else (multiDSNetReject nq, f)

private def MultiDSCompWF {n : ℕ} (c mc : ℕ) (C : Finset (Fin n)) (st : MultiDSCompState n) :
    Prop :=
  st.2.cap = c ∧ st.2.msgCap = mc ∧ st.2.corrupt = C ∧
    ∀ k, DSWordPayloadsBounded mc (multiDSCompToFn st k)

private def multiDSCompNext {n : ℕ} (t c mc : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (st : MultiDSCompState n) :
    MultiDSCompState n :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < c ∧ bcInputFits mc x = true then
      (upsertAssoc k (dsWordStep k.sender t C (.inl (i, x)) (multiDSCompToFn st k)).2.1 st.1, st.2)
    else st
  | .inr (.inl (k, .stepParty i)) =>
    if k.sid < c ∧ i ∉ C then
      let sS := st.2.getSession k
      let stS₁ := { st.2 with sessions := upsertAssoc k sS st.2.sessions }
      let rc := dsRoundCompute k.sender t i sS.currentRound
        (if sS.currentRound = 0 then ∅ else sS.prevInbox i) ((st.1.lookup k).getD {})
      let stS₂ := match rc.2 with
        | none => stS₁
        | some chains =>
          let sS' := (sS.onInput k.sender (t + 1) i (.sendRound sS.currentRound chains)).2
          { stS₁ with sessions := upsertAssoc k sS' stS₁.sessions }
      (upsertAssoc k rc.1 st.1, stS₂)
    else st
  | .inr (.inr subQ) =>
    (st.1, (routedPure C (MultiSyncSigWordState.onInput (t + 1))
      (MultiSyncSigWordState.onBackdoor (t + 1)) subQ st.2).2)

private theorem multiDS_routedPure_eq {n t c mc : ℕ} {C : Finset (Fin n)}
    (subQ : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n))
    (tblH : List (MultiBCSid n × DSHybridState n (List Bool)))
    {stS : MultiSyncSigWordState n} (hc : stS.cap = c) (hmc : stS.msgCap = mc) :
    let res := routedPure C (MultiSyncSigWordState.onInput (t + 1))
      (MultiSyncSigWordState.onBackdoor (t + 1)) subQ stS
    let fn := multiDSFnStep t c mc C (.inr (.inr subQ)) (multiDSCompToFn (tblH, stS))
    (Sum.inr res.1 : DSFullNetR n (List Bool)) = fn.1 ∧
      multiDSCompToFn (tblH, res.2) = fn.2 ∧
      res.2.cap = c ∧ res.2.msgCap = mc ∧ res.2.corrupt = stS.corrupt := by
  rcases subQ with ⟨i, k, x⟩ | ⟨k, bq⟩
  · by_cases hi : i ∈ C <;> by_cases hg : k.sid < c ∧ syncSigInFits mc x = true
    · refine ⟨?_, funext fun k' => ?_, ?_⟩
      · simp [multiDSFnStep, routedPure_inl, hi, hg, hc, hmc, MultiSyncSigWordState.onInput,
          multiDSNetQFits, multiDSFullNetQEquiv, dsWordStep, dsSyncSigStepRouted, multiDSCompToFn]
      · by_cases hk : k' = k <;>
          simp [multiDSFnStep, routedPure_inl, hi, hg, hc, hmc, hk, MultiSyncSigWordState.onInput,
            MultiSyncSigWordState.getSession, multiDSNetQFits, multiDSFullNetQEquiv, dsWordStep,
            dsSyncSigStepRouted, multiDSCompToFn, lookup_upsertAssoc]
      · simp [routedPure_inl, hi, hg, hc, hmc, MultiSyncSigWordState.onInput]
    all_goals
      simp [multiDSFnStep, routedPure_inl, hi, hg, hc, hmc, MultiSyncSigWordState.onInput,
        multiDSNetQFits, multiDSNetReject]
  · by_cases hg : k.sid < c ∧ syncSigBackQFits mc bq = true
    · refine ⟨?_, funext fun k' => ?_, ?_⟩
      · simp [multiDSFnStep, routedPure_inr, hg, hc, hmc, MultiSyncSigWordState.onBackdoor,
          multiDSNetQFits, multiDSFullNetQEquiv, dsWordStep, dsSyncSigStepRouted, multiDSCompToFn]
      · by_cases hk : k' = k <;>
          simp [multiDSFnStep, routedPure_inr, hg, hc, hmc, hk, MultiSyncSigWordState.onBackdoor,
            MultiSyncSigWordState.getSession, multiDSNetQFits, multiDSFullNetQEquiv, dsWordStep,
            dsSyncSigStepRouted, multiDSCompToFn, lookup_upsertAssoc]
      · simp [routedPure_inr, hg, hc, hmc, MultiSyncSigWordState.onBackdoor]
    · simp [multiDSFnStep, routedPure_inr, hg, hc, hmc, MultiSyncSigWordState.onBackdoor,
        multiDSNetQFits, multiDSNetReject]

private theorem multiDSCompNext_toFn {n t c mc : ℕ} {C : Finset (Fin n)}
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) {st : MultiDSCompState n}
    (hc : st.2.cap = c) (hmc : st.2.msgCap = mc) :
    multiDSCompToFn (multiDSCompNext t c mc C q st) =
      (multiDSFnStep t c mc C q (multiDSCompToFn st)).2 := by
  rcases st with ⟨tblH, stS⟩
  rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | subQ
  · dsimp only [multiDSCompNext, multiDSFnStep]
    split_ifs with hg
    · funext k'
      by_cases hk : k' = k <;> cases x <;>
        simp [multiDSCompToFn, lookup_upsertAssoc, hk, dsWordStep, hg.1]
    · rfl
  · by_cases hg : k.sid < c ∧ i ∉ C
    · dsimp only [multiDSCompNext, multiDSFnStep, multiDSNetQFits, multiDSFullNetQEquiv,
        Equiv.coe_fn_mk, dsWordStep, stepHonestPartyWord, multiDSCompToFn]
      simp only [hg, ↓reduceIte]
      cases (dsRoundCompute k.sender t i (stS.getSession k).currentRound
          (if (stS.getSession k).currentRound = 0 then ∅ else (stS.getSession k).prevInbox i)
          ((tblH.lookup k).getD {})).2 <;>
      · dsimp only
        funext k'
        by_cases hk : k' = k <;>
          simp [multiDSCompToFn, MultiSyncSigWordState.getSession, lookup_upsertAssoc, hk]
    · simp [multiDSCompNext, multiDSFnStep, multiDSNetQFits, hg]
  · exact (multiDS_routedPure_eq (t := t) (C := C) subQ tblH hc hmc).2.1

private theorem multiDSCompNext_wf {n t c mc : ℕ} {C : Finset (Fin n)}
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) {st : MultiDSCompState n}
    (hwf : MultiDSCompWF c mc C st) :
    MultiDSCompWF c mc C (multiDSCompNext t c mc C q st) := by
  obtain ⟨hc, hmc, hC, hbd⟩ := hwf
  have hmeta : (multiDSCompNext t c mc C q st).2.cap = c ∧
      (multiDSCompNext t c mc C q st).2.msgCap = mc ∧
      (multiDSCompNext t c mc C q st).2.corrupt = C := by
    rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | subQ
    · dsimp only [multiDSCompNext]
      split_ifs <;> exact ⟨hc, hmc, hC⟩
    · by_cases hg : k.sid < c ∧ i ∉ C
      · dsimp only [multiDSCompNext]
        rw [ite_eq_left hg]
        dsimp only
        split <;> exact ⟨hc, hmc, hC⟩
      · simp [multiDSCompNext, hg, hc, hmc, hC]
    · obtain ⟨h1, h2, h3⟩ := (multiDS_routedPure_eq (t := t) (C := C) subQ st.1 hc hmc).2.2
      exact ⟨h1, h2, h3.trans hC⟩
  refine ⟨hmeta.1, hmeta.2.1, hmeta.2.2, fun k' => ?_⟩
  rw [multiDSCompNext_toFn q hc hmc]
  have hupd (k : MultiBCSid n) {v : DSWordState n} (hv : DSWordPayloadsBounded mc v) :
      DSWordPayloadsBounded mc (Function.update (multiDSCompToFn st) k v k') := by
    by_cases hk : k' = k <;> simp [hk, hv, hbd]
  rcases q with ⟨i, k, x⟩ | nq <;> dsimp only [multiDSFnStep] <;> split_ifs with hg
  · exact hupd k ((hbd k).dsWordStep k.sender (.inl (i, x)) hg.2.2)
  · exact hbd k'
  · exact hupd _ ((hbd _).dsWordStep_of_netFits hg)
  · exact hbd k'

private theorem multiSyncSig_runFrom_queryParty_bind {n : ℕ} (r κ : ℕ) {cap msgCap : ℕ → ℕ}
    {C : Finset (Fin n)} {i : Fin n} {β : Type} (hi : i ∉ C) (k : MultiBCSid n)
    (x : SyncSigIn n (List Bool)) {cont : Option (SyncSigOut n (List Bool)) →
      ProbOracleComp (partySpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool))) β}
    (st : MultiSyncSigWordState n) (hcap : st.cap = cap κ) (hmc : st.msgCap = msgCap κ)
    (hk : k.sid < cap κ) (hfit : syncSigInFits (msgCap κ) x = true) :
    (corruptRouter C ((fMultiSyncSigWord n r cap msgCap).toProtocol κ C)).runFrom
      (liftParty (ProbOracleComp.query (spec := partySpec n _ _) (i, (k, x)) >>= cont)) st =
      let res := (st.getSession k).onInput k.sender r i x
      (corruptRouter C ((fMultiSyncSigWord n r cap msgCap).toProtocol κ C)).runFrom
        (liftParty (cont res.1)) { st with sessions := upsertAssoc k res.2 st.sessions } := by
  refine runFrom_liftParty_bind_of_pure _ cont ((congrArg ((corruptRouter C
      ((fMultiSyncSigWord n r cap msgCap).toProtocol κ C)).runFrom · st)
      (liftParty_query i (k, x))).trans
    (runFrom_corruptRouter_toProtocol_queryParty_pure
      (fMultiSyncSigWord n r cap msgCap) κ C hi (k, x) st _ ?_))
  simp only [fMultiSyncSigWord, StateT.run, MultiSyncSigWordState.onInput, hcap, hmc, hk, hfit,
    and_self, ↓reduceIte]
  rfl

private theorem runFrom_map_prodAssoc_pure {ι α R S₁ : Type} {E : ι → Type}
    (P : Machine OracleSpec.empty E) {prog : ProbOracleComp E (R × S₁)}
    {inner : ProbOracleComp E α} {f : α → R × S₁} {s s' : P.State} {a : α}
    (hprog : prog = f <$> inner) (hrun : P.runFrom inner s = pure (a, s')) :
    Equiv.prodAssoc R S₁ P.State <$> P.runFrom prog s = pure ((f a).1, ((f a).2, s')) := by
  rw [hprog, Machine.runFrom_map, hrun, map_pure, map_pure]
  rfl

private theorem multiDSComp_handle_eq {n t κ : ℕ} {cap msgCap : ℕ → ℕ} {C : Finset (Fin n)}
    (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) {st : MultiDSCompState n}
    (hwf : MultiDSCompWF (cap κ) (msgCap κ) C st) :
    ((compose (multiDSHybrid n t cap msgCap)
        (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol κ C).handle q).run st =
      pure ((multiDSFnStep t (cap κ) (msgCap κ) C q (multiDSCompToFn st)).1,
        multiDSCompNext t (cap κ) (msgCap κ) C q st) := by
  rcases st with ⟨tblH, stS⟩
  obtain ⟨hc, hmc, -, hbd⟩ := hwf
  let M := multiDSHybrid n t cap msgCap κ C
  let F := fMultiSyncSigWord n (t + 1) cap msgCap
  let P := corruptRouter C (F.toProtocol κ C)
  rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | subQ
  · let st' := multiDSCompNext t (cap κ) (msgCap κ) C (.inl (i, (k, x))) (tblH, stS)
    refine runFrom_map_prodAssoc_pure P (f := id)
      (a := ((multiDSFnStep t (cap κ) (msgCap κ) C (.inl (i, (k, x)))
        (multiDSCompToFn (tblH, stS))).1, st'.1)) (s' := st'.2)
      ((hybridWrap_handle_inl M (i, (k, x)) tblH).trans (id_map _).symm) ?_
    by_cases hg : i ∉ C ∧ k.sid < cap κ ∧ bcInputFits (msgCap κ) x = true <;> cases x <;>
      simp [M, multiDSHybrid, StateT.run, st', multiDSFnStep, multiDSCompNext, hg,
        dsWordStep, multiDSCompToFn, liftParty_pure] <;> rfl
  · let st' := multiDSCompNext t (cap κ) (msgCap κ) C (.inr (.inl (k, .stepParty i))) (tblH, stS)
    have hrun : P.runFrom (liftParty ((M.handle (.inr (k, .stepParty i))).run tblH)) stS =
        pure ((DSNetR.ack, st'.1), st'.2) := by
      dsimp only [M, multiDSHybrid, StateT.run, st', multiDSCompNext]
      by_cases hg : k.sid < cap κ ∧ i ∉ C
      · rw [ite_eq_left hg, ite_eq_left hg]
        dsimp only [P, F]
        rw [multiSyncSig_runFrom_queryParty_bind (t + 1) κ hg.2 k .readInbox stS hc hmc hg.1 rfl]
        dsimp only [SyncSigWordState.onInput]
        cases hrc : (dsRoundCompute k.sender t i (stS.getSession k).currentRound
            (if (stS.getSession k).currentRound = 0 then ∅ else (stS.getSession k).prevInbox i)
            ((tblH.lookup k).getD {})).2 with
        | none => rfl
        | some chains =>
          let stS₁ := { stS with sessions := upsertAssoc k (stS.getSession k) stS.sessions }
          rw [multiSyncSig_runFrom_queryParty_bind (t + 1) κ hg.2 k
            (.sendRound (stS.getSession k).currentRound chains) stS₁ hc hmc hg.1
            (decide_eq_true (((hbd k).roundCompute_chains (t := t) k.sender i).2.2 chains hrc))]
          dsimp only [stS₁, MultiSyncSigWordState.getSession]
          rw [lookup_upsertAssoc, ite_eq_left rfl, Option.getD_some]
          rfl
      · rw [ite_eq_right hg, ite_eq_right hg]
        rfl
    refine (runFrom_map_prodAssoc_pure P (hybridWrap_handle_inr_inl M (k, .stepParty i) tblH)
      hrun).trans (congrArg (fun r => pure (r, st')) ?_)
    by_cases hg : k.sid < cap κ ∧ i ∉ C <;>
      simp [multiDSFnStep, multiDSNetQFits, multiDSNetReject, multiDSFullNetQEquiv,
        dsWordStep, hg]
  · have hq := (Machine.runFrom_query P (.inr subQ) stS).trans
      (F.corruptRouter_handle_inr_run_pure κ C (onIn := MultiSyncSigWordState.onInput (t + 1))
        (onBack := MultiSyncSigWordState.onBackdoor (t + 1))
        (fun _ _ _ => rfl) (fun _ _ => rfl) subQ stS)
    refine (runFrom_map_prodAssoc_pure P (hybridWrap_handle_inr_inr M subQ tblH) hq).trans ?_
    exact congrArg (fun r => pure (r, _))
      (multiDS_routedPure_eq (t := t) (C := C) subQ tblH hc hmc).1

private def multiDSFnProto (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    Protocol n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) := fun κ C =>
  { State := MultiBCSid n → DSWordState n
    init := pure fun _ => multiDSInitSession C
    handle := fun q f => pure (multiDSFnStep t (cap κ) (msgCap κ) C q f) }

private def multiDSCompSubProto (n t : ℕ) (cap msgCap : ℕ → ℕ) :
    Protocol n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) := fun κ C =>
  { State := { st : MultiDSCompState n // MultiDSCompWF (cap κ) (msgCap κ) C st }
    init := pure ⟨([], MultiSyncSigWordState.init (cap κ) (msgCap κ) C),
      rfl, rfl, rfl, fun _ => .init _ C⟩
    handle := fun q st =>
      pure ((multiDSFnStep t (cap κ) (msgCap κ) C q (multiDSCompToFn st.val)).1,
        ⟨multiDSCompNext t (cap κ) (msgCap κ) C q st.val, multiDSCompNext_wf q st.property⟩) }

/-- Exact program-level UC execution equality between the paired-state `multiDSWordProtocol` and
`compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol` for
every adversary, static corruption set, environment, security parameter, and auxiliary word. -/
theorem exec_multiDSWordProtocol_eq_compose {n : ℕ} {AdvQ AdvR : Type} (t : ℕ)
    (cap msgCap : ℕ → ℕ)
    (A : ExecAdversary n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiDSFullNetQ n) (DSFullNetR n (List Bool)) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiBCInput n) (BroadcastOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (multiDSWordProtocol n t cap msgCap) A C Z κ z =
      exec (compose (multiDSHybrid n t cap msgCap)
        (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol) A C Z κ z := by
  have hup (k : MultiBCSid n) (v : DSWordState n) (tbl : MultiDSWordState n) :
      multiDSGetSession C (upsertAssoc k v tbl) = Function.update (multiDSGetSession C tbl) k v :=
    funext fun k' => by by_cases hk : k' = k <;> simp [multiDSGetSession, lookup_upsertAssoc, hk]
  have h1 := exec_eq_of_protocol_map_state (multiDSWordProtocol n t cap msgCap)
    (multiDSFnProto n t cap msgCap) A C Z κ z (multiDSGetSession C) rfl
    fun q (tbl : MultiDSWordState n) => by
      change pure (multiDSFnStep t (cap κ) (msgCap κ) C q (multiDSGetSession C tbl)) =
        Prod.map id (multiDSGetSession C) <$> pure (multiDSWordStep t (cap κ) (msgCap κ) C q tbl)
      rw [map_pure]
      rcases q with ⟨i, k, x⟩ | nq <;>
        dsimp only [multiDSFnStep, multiDSWordStep] <;>
        split_ifs <;>
        simp only [Prod.map_apply, id_eq, hup]
  have h2 := exec_eq_of_protocol_map_state (multiDSCompSubProto n t cap msgCap)
    (multiDSFnProto n t cap msgCap) A C Z κ z (fun st => multiDSCompToFn st.val) rfl fun q st => by
      simp only [multiDSFnProto, multiDSCompSubProto, StateT.run, map_pure, Prod.map_apply, id_eq,
        multiDSCompNext_toFn q st.property.1 st.property.2.1]
  have h3 := exec_eq_of_protocol_map_state (multiDSCompSubProto n t cap msgCap)
    (compose (multiDSHybrid n t cap msgCap) (fMultiSyncSigWord n (t + 1) cap msgCap).toProtocol)
    A C Z κ z Subtype.val
    (by simp only [compose, Machine.comp, hybridWrap, multiDSHybrid, corruptRouter,
      IdealFunctionality.toProtocol, fMultiSyncSigWord, pure_bind, multiDSCompSubProto, map_pure])
    fun q st => multiDSComp_handle_eq q st.property
  exact h1.trans (h2.symm.trans h3)

/-! ### Codec, guard, and length lemmas -/

/-- Factoring out the `MultiBCSid n` key via `multiDSFullNetQEquiv` fits inside the encoded
`multiDSFullNetPort` query word. -/
theorem length_multiDSFullNetQEquiv_le {n : ℕ} [NeZero n] (nq : MultiDSFullNetQ n) :
    2 * (encMultiBCSid n (multiDSFullNetQEquiv n nq).1).length +
        ((dsFullNetPort n).query (multiDSFullNetQEquiv n nq).2).length ≤
      ((multiDSFullNetPort n).query nq).length := by
  rcases nq with ⟨k, dq⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩
  · change 2 * (encMultiBCSid n k).length +
        (encSum (dsNetPort n).query (syncSigIdealNetPort n).query (.inl dq)).length ≤
      (encSum (encProd (encMultiBCSid n) (dsNetPort n).query)
        (multiSyncSigIdealNetPort n).query (.inl (k, dq))).length
    enc_len
  · change 2 * (encMultiBCSid n k).length +
        (encSum (dsNetPort n).query
          (encSum (encProd (encFinEnum (Fin n)) (syncSigInPort n).query)
            (syncSigBackPort n).query) (.inr (.inl (i, x)))).length ≤
      (encSum (multiDSNetPort n).query
        (encSum (encProd (encFinEnum (Fin n))
          (encProd (encMultiBCSid n) (syncSigInPort n).query))
          (multiSyncSigBackPort n).query) (.inr (.inl (i, (k, x))))).length
    enc_len
  · change 2 * (encMultiBCSid n k).length +
        (encSum (dsNetPort n).query
          (encSum (syncSigPartyPort n).query (syncSigBackPort n).query) (.inr (.inr bq))).length ≤
      (encSum (multiDSNetPort n).query
        (encSum (multiSyncSigPartyPort n).query
          (encProd (encMultiBCSid n) (syncSigBackPort n).query)) (.inr (.inr (k, bq)))).length
    enc_len

private theorem length_syncSigBackReject_le {n : ℕ} [NeZero n] (bq : SyncSigBackQ n (List Bool)) :
    ((syncSigBackPort n).reply (syncSigBackReject bq)).length ≤ 5 := by
  rw [length_syncSigBackPort_reply]
  cases bq with
  | inspectParty _ =>
    have h0 := length_encNat_le_self 0
    dsimp only [syncSigBackReject, encChainSet]
    rw [length_encSortedFinset_empty]
    omega
  | inject _ _ | advanceRound =>
    dsimp only [syncSigBackReject]
    omega

/-- Every canonical rejection reply on `multiDSFullNetPort n` encodes in at most `7` bits. -/
theorem length_multiDSNetReject_le {n : ℕ} [NeZero n] (nq : MultiDSFullNetQ n) :
    ((multiDSFullNetPort n).reply (multiDSNetReject nq)).length ≤ 7 := by
  rcases nq with _ | _ | ⟨_, bq⟩
  · exact Nat.le_trans (Nat.le_refl 1) (by omega)
  · exact Nat.le_trans (Nat.le_refl 2) (by omega)
  · have hrep : ((multiDSFullNetPort n).reply (.inr (.inr (syncSigBackReject bq)))).length =
        ((syncSigBackPort n).reply (syncSigBackReject bq)).length + 2 := rfl
    have hle := length_syncSigBackReject_le bq
    dsimp only [multiDSNetReject]
    omega

private theorem computable_chain_msg_le (n : ℕ) {γ : Type} {encG : γ ↪ List Bool}
    {ch : γ → SyncSigChain n (List Bool)} {b : γ → ℕ}
    (hch : ComputableInPolyTime ch encG (encSyncSigChain n))
    (hb : ComputableInPolyTime b encG encNat) :
    ComputableInPolyTime (fun x => decide ((ch x).msg.length ≤ b x)) encG encBool :=
  let hmsg : ComputableInPolyTime (fun x => (ch x).msg) encG encBits :=
    (ComputableInPolyTime.fst encBits (encList (encFinEnum (Fin n)))).comp
      (hch.of_enc_eq fun _ => rfl)
  ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hmsg)) hb

/-- Checking `syncSigInFits` is polynomial time for a binary-encoded `msgCap`. -/
theorem computable_syncSigInFits (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : ℕ × SyncSigIn n (List Bool) => syncSigInFits p.1 p.2)
      (encProd encNat (syncSigInPort n).query) encBool := by
  let ePair := encProd encNat (encChainSet n)
  let E := encProd encNat (syncSigInPort n).query
  have hopt : ComputableInPolyTime
      (fun p : ℕ × SyncSigIn n (List Bool) => syncSigInEquiv n p.2)
      E (encSilentOption ePair) :=
    (ComputableInPolyTime.snd encNat _).of_enc_eq fun _ => rfl
  let E₂ := encProd E ePair
  have hlist : ComputableInPolyTime
      (fun q : (ℕ × SyncSigIn n (List Bool)) × (ℕ × Finset (SyncSigChain n (List Bool))) =>
        sortedFinsetList (encSyncSigChain n) q.2.2) E₂ (encList (encSyncSigChain n)) :=
    (ComputableInPolyTime.snd E ePair).snd'.of_enc_eq fun _ => rfl
  have htest := computable_chain_msg_le n
    (ComputableInPolyTime.snd E₂ (encSyncSigChain n))
    (ComputableInPolyTime.fst E₂ (encSyncSigChain n)).fst'.fst'
  let body (p : ℕ × SyncSigIn n (List Bool))
      (rc : ℕ × Finset (SyncSigChain n (List Bool))) : Bool :=
    (sortedFinsetList (encSyncSigChain n) rc.2).all fun ch => decide (ch.msg.length ≤ p.1)
  have hall : ComputableInPolyTime (fun q => body q.1 q.2) E₂ encBool :=
    ComputableInPolyTime.allWithInput hlist htest
  refine (hopt.optionElimWithInput (body := body) (.const true) hall).of_enc_eq fun ⟨mc, x⟩ => ?_
  cases x with
  | readInbox => rfl
  | sendRound _ chains =>
    simp only [syncSigInFits, syncSigInEquiv, Equiv.coe_fn_mk, Option.elim, body]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [mem_sortedFinsetList]

/-- Checking `syncSigBackQFits` is polynomial time for a binary-encoded `msgCap`. -/
theorem computable_syncSigBackQFits (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : ℕ × SyncSigBackQ n (List Bool) => syncSigBackQFits p.1 p.2)
      (encProd encNat (syncSigBackPort n).query) encBool := by
  let eFin := encFinEnum (Fin n)
  let eInj := encProd eFin (encSyncSigChain n)
  let eSum := encSum eFin eInj
  let E := encProd encNat (syncSigBackPort n).query
  have hopt : ComputableInPolyTime
      (fun p : ℕ × SyncSigBackQ n (List Bool) => syncSigBackQEquiv n p.2)
      E (encSilentOption eSum) :=
    (ComputableInPolyTime.snd encNat _).of_enc_eq fun _ => rfl
  have hinj := computable_chain_msg_le n
    (ComputableInPolyTime.snd E eInj).snd' (ComputableInPolyTime.fst E eInj).fst'
  let body (p : ℕ × SyncSigBackQ n (List Bool))
      (s : Fin n ⊕ (Fin n × SyncSigChain n (List Bool))) : Bool :=
    s.elim (fun _ => true) fun rc => decide (rc.2.msg.length ≤ p.1)
  have hsome : ComputableInPolyTime (fun q => body q.1 q.2) (encProd E eSum) encBool :=
    ComputableInPolyTime.sumElimSnd
      (left := fun (_ : ℕ × SyncSigBackQ n (List Bool)) (_ : Fin n) => true)
      (right := fun p (rc : Fin n × SyncSigChain n (List Bool)) => decide (rc.2.msg.length ≤ p.1))
      (ComputableInPolyTime.const (encIn := encProd E eFin) true) hinj
  refine (hopt.optionElimWithInput (body := body) (.const true) hsome).of_enc_eq fun ⟨_, bq⟩ => ?_
  cases bq <;> rfl

private theorem computable_syncSigBackReject (n : ℕ) [NeZero n] :
    ComputableInPolyTime (syncSigBackReject (n := n))
      (syncSigBackPort n).query (syncSigBackPort n).reply := by
  let eFin := encFinEnum (Fin n)
  let eInj := encProd eFin (encSyncSigChain n)
  let eSum := encSum eFin eInj
  let E := (syncSigBackPort n).query
  have hopt : ComputableInPolyTime (syncSigBackQEquiv n) E (encSilentOption eSum) :=
    .of_eq fun _ => rfl
  have hsome := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : SyncSigBackQ n (List Bool)) (_ : Fin n) =>
      (SyncSigBackR.partyView 0 false ∅ : SyncSigBackR n (List Bool)))
    (right := fun _ (_ : Fin n × SyncSigChain n (List Bool)) => SyncSigBackR.injected false)
    (ComputableInPolyTime.const (encIn := encProd E eFin) (encOut := (syncSigBackPort n).reply) _)
    (ComputableInPolyTime.const (encIn := encProd E eInj) (encOut := (syncSigBackPort n).reply) _)
  refine (hopt.optionElimWithInput
    (body := fun _ s => s.elim (fun _ => SyncSigBackR.partyView 0 false ∅)
      fun _ => SyncSigBackR.injected false)
    (.const (SyncSigBackR.advanced false : SyncSigBackR n (List Bool))) hsome).of_enc_eq
      fun bq => ?_
  cases bq <;> rfl

/-- Applying `multiDSFullNetQEquiv n` is polynomial time. -/
theorem computable_multiDSFullNetQEquiv (n : ℕ) [NeZero n] :
    ComputableInPolyTime (multiDSFullNetQEquiv n)
      (multiDSFullNetPort n).query (encProd (encMultiBCSid n) (dsFullNetPort n).query) := by
  let eOut := encProd (encMultiBCSid n) (dsFullNetPort n).query
  have hinl : ComputableInPolyTime (Sum.inl : DSNetQ n → DSFullNetQ n (List Bool))
      (dsNetPort n).query (dsFullNetPort n).query := by realize_ppt [dsFullNetPort, WordPort.sum]
  have hinrL : ComputableInPolyTime
      (fun q : Fin n × SyncSigIn n (List Bool) => (Sum.inr (Sum.inl q) : DSFullNetQ n (List Bool)))
      (syncSigPartyPort n).query (dsFullNetPort n).query := by
    realize_ppt [dsFullNetPort, syncSigIdealNetPort, WordPort.sum]
  have hinrR : ComputableInPolyTime
      (fun bq : SyncSigBackQ n (List Bool) => (Sum.inr (Sum.inr bq) : DSFullNetQ n (List Bool)))
      (syncSigBackPort n).query (dsFullNetPort n).query := by
    realize_ppt [dsFullNetPort, syncSigIdealNetPort, WordPort.sum]
  have hL : ComputableInPolyTime
      (fun p : Unit × MultiDSNetQ n => (p.2.1, (Sum.inl p.2.2 : DSFullNetQ n (List Bool))))
      (encProd encUnit (multiDSNetPort n).query) eOut :=
    let hs := ComputableInPolyTime.snd encUnit (multiDSNetPort n).query
    hs.fst'.prod (hinl.comp hs.snd')
  have hRL : ComputableInPolyTime
      (fun p : Unit × (Fin n × MultiSyncSigIn n) =>
        (p.2.2.1, (Sum.inr (Sum.inl (p.2.1, p.2.2.2)) : DSFullNetQ n (List Bool))))
      (encProd encUnit (multiSyncSigPartyPort n).query) eOut :=
    let hs := ComputableInPolyTime.snd encUnit (multiSyncSigPartyPort n).query
    hs.snd'.fst'.prod (hinrL.comp (hs.fst'.prod hs.snd'.snd'))
  have hRR : ComputableInPolyTime
      (fun p : Unit × MultiSyncSigBackQ n =>
        (p.2.1, (Sum.inr (Sum.inr p.2.2) : DSFullNetQ n (List Bool))))
      (encProd encUnit (multiSyncSigBackPort n).query) eOut :=
    let hs := ComputableInPolyTime.snd encUnit (multiSyncSigBackPort n).query
    hs.fst'.prod (hinrR.comp hs.snd')
  have hR := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : Unit) (q : Fin n × MultiSyncSigIn n) =>
      (q.2.1, (Sum.inr (Sum.inl (q.1, q.2.2)) : DSFullNetQ n (List Bool))))
    (right := fun _ (q : MultiSyncSigBackQ n) =>
      (q.1, (Sum.inr (Sum.inr q.2) : DSFullNetQ n (List Bool)))) hRL hRR
  have h := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : Unit) (q : MultiDSNetQ n) =>
      (q.1, (Sum.inl q.2 : DSFullNetQ n (List Bool))))
    (right := fun u (q : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)) =>
      q.elim (fun pq => (pq.2.1, Sum.inr (Sum.inl (pq.1, pq.2.2))))
        (fun bq => (bq.1, Sum.inr (Sum.inr bq.2)))) hL hR
  refine (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun nq => ?_
  rcases nq with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl

/-- Checking `multiDSNetQFits` is polynomial time. -/
theorem computable_multiDSNetQFits (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (Finset (Fin n) × (ℕ × ℕ)) × MultiDSFullNetQ n =>
        multiDSNetQFits p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd (encFinite (Finset (Fin n))) (encProd encNat encNat))
        (multiDSFullNetPort n).query) encBool := by
  let Ctx := Finset (Fin n) × (ℕ × ℕ)
  let eCtx := encProd (encFinite (Finset (Fin n))) (encProd encNat encNat)
  have hL : ComputableInPolyTime
      (fun p : Ctx × MultiDSNetQ n =>
        decide (p.2.1.sid < p.1.2.1) && !decide (DSNetQ.equivFin n p.2.2 ∈ p.1.1))
      (encProd eCtx (multiDSNetPort n).query) encBool := by
    have hf := ComputableInPolyTime.fst eCtx (multiDSNetPort n).query
    have hs := ComputableInPolyTime.snd eCtx (multiDSNetPort n).query
    have hi : ComputableInPolyTime (fun p : Ctx × MultiDSNetQ n => DSNetQ.equivFin n p.2.2)
        (encProd eCtx (multiDSNetPort n).query) (encFinEnum (Fin n)) :=
      hs.snd'.of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.fst') hf.snd'.fst')
      (ComputableInPolyTime.bool_not.comp (computable_finset_mem hf.fst' hi))
  have hRL : ComputableInPolyTime
      (fun p : Ctx × (Fin n × MultiSyncSigIn n) =>
        decide (p.2.1 ∈ p.1.1) &&
          (decide (p.2.2.1.sid < p.1.2.1) && syncSigInFits p.1.2.2 p.2.2.2))
      (encProd eCtx (multiSyncSigPartyPort n).query) encBool := by
    have hf := ComputableInPolyTime.fst eCtx (multiSyncSigPartyPort n).query
    have hs := ComputableInPolyTime.snd eCtx (multiSyncSigPartyPort n).query
    exact ComputableInPolyTime.bool_and' (computable_finset_mem hf.fst' hs.fst')
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.snd'.fst') hf.snd'.fst')
        ((computable_syncSigInFits n).comp (hf.snd'.snd'.prod hs.snd'.snd')))
  have hRR : ComputableInPolyTime
      (fun p : Ctx × MultiSyncSigBackQ n =>
        decide (p.2.1.sid < p.1.2.1) && syncSigBackQFits p.1.2.2 p.2.2)
      (encProd eCtx (multiSyncSigBackPort n).query) encBool := by
    have hf := ComputableInPolyTime.fst eCtx (multiSyncSigBackPort n).query
    have hs := ComputableInPolyTime.snd eCtx (multiSyncSigBackPort n).query
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.fst') hf.snd'.fst')
      ((computable_syncSigBackQFits n).comp (hf.snd'.snd'.prod hs.snd'))
  have hR := ComputableInPolyTime.sumElimSnd
    (left := fun (c : Ctx) (q : Fin n × MultiSyncSigIn n) =>
      decide (q.1 ∈ c.1) && (decide (q.2.1.sid < c.2.1) && syncSigInFits c.2.2 q.2.2))
    (right := fun (c : Ctx) (q : MultiSyncSigBackQ n) =>
      decide (q.1.sid < c.2.1) && syncSigBackQFits c.2.2 q.2) hRL hRR
  refine (ComputableInPolyTime.sumElimSnd
    (left := fun (c : Ctx) (q : MultiDSNetQ n) =>
      decide (q.1.sid < c.2.1) && !decide (DSNetQ.equivFin n q.2 ∈ c.1))
    (right := fun (c : Ctx) (q : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)) =>
      q.elim (fun pq => decide (pq.1 ∈ c.1) &&
          (decide (pq.2.1.sid < c.2.1) && syncSigInFits c.2.2 pq.2.2))
        (fun bq => decide (bq.1.sid < c.2.1) && syncSigBackQFits c.2.2 bq.2))
    hL hR).of_enc_eq fun ⟨⟨C, c, mc⟩, nq⟩ => ?_
  rcases nq with ⟨k, ⟨i⟩⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩
  · by_cases hi : i ∈ C <;> simp [multiDSNetQFits, DSNetQ.equivFin, hi]
  · by_cases hi : i ∈ C <;> simp [multiDSNetQFits, DSNetQ.equivFin, hi]
  · simp [multiDSNetQFits, DSNetQ.equivFin]

/-- Computing `multiDSNetReject` is polynomial time. -/
theorem computable_multiDSNetReject (n : ℕ) [NeZero n] :
    ComputableInPolyTime (multiDSNetReject (n := n))
      (multiDSFullNetPort n).query (multiDSFullNetPort n).reply := by
  have hinrR : ComputableInPolyTime
      (fun r : SyncSigBackR n (List Bool) => (Sum.inr (Sum.inr r) : DSFullNetR n (List Bool)))
      (syncSigBackPort n).reply (multiDSFullNetPort n).reply := by
    realize_ppt [multiDSFullNetPort, multiSyncSigIdealNetPort, multiSyncSigBackPort,
      multiBCKeyedPort, WordPort.sum]
  have hR := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : Unit) (_ : Fin n × MultiSyncSigIn n) =>
      (Sum.inr (Sum.inl none) : DSFullNetR n (List Bool)))
    (right := fun _ (q : MultiSyncSigBackQ n) =>
      (Sum.inr (Sum.inr (syncSigBackReject q.2)) : DSFullNetR n (List Bool)))
    (ComputableInPolyTime.const (encIn := encProd encUnit (multiSyncSigPartyPort n).query)
      (encOut := (multiDSFullNetPort n).reply) _)
    (hinrR.comp ((computable_syncSigBackReject n).comp
      (ComputableInPolyTime.snd encUnit (multiSyncSigBackPort n).query).snd'))
  have h := ComputableInPolyTime.sumElimSnd
    (left := fun (_ : Unit) (_ : MultiDSNetQ n) => (Sum.inl DSNetR.ack : DSFullNetR n (List Bool)))
    (right := fun _ (q : RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)) =>
      q.elim (fun _ => Sum.inr (Sum.inl none))
        (fun bq => Sum.inr (Sum.inr (syncSigBackReject bq.2))))
    (ComputableInPolyTime.const (encIn := encProd encUnit (multiDSNetPort n).query)
      (encOut := (multiDSFullNetPort n).reply) _) hR
  refine (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun nq => ?_
  rcases nq with _ | _ | ⟨_, _⟩ <;> rfl

/-! ### Strict-PPT certificate for `fMultiSyncSigWord` -/

/-- For every fixed `n ≥ 1`, `rounds : ℕ`, and polynomial-time computable `cap, msgCap : ℕ → ℕ`
(from unary `κ` to binary `encNat`), `fMultiSyncSigWord n rounds cap msgCap` is uniform strict PPT
over `(multiSyncSigPartyPort n, multiSyncSigBackPort n)`. -/
theorem fMultiSyncSigWord_isPPT (n rounds : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (fMultiSyncSigWord n rounds cap msgCap).IsPPT
      (multiSyncSigPartyPort n) (multiSyncSigBackPort n) :=
  let ⟨_, cert, _⟩ := multiBCSessionIdeal_exists_cert (cSub := n + 8) (rejB := 5)
    (syncSigInPort n) (syncSigBackPort n) (fun C _ => { corrupt := C })
    (fun sd i x s => s.onInput sd rounds i x) (fun sd bq s => s.onBackdoor sd rounds bq)
    syncSigInFits syncSigBackQFits syncSigBackReject hcap hmsgCap
    (computable_syncSigInFits n) (computable_syncSigBackQFits n)
    (computable_syncSigBackReject n)
    (fMultiSyncSigWord n rounds cap msgCap)
    { toFun := fun s => (⟨s.cap, s.msgCap, s.corrupt⟩, s.sessions)
      invFun := fun (m, tbl) => ⟨m.cap, m.msgCap, m.corrupt, tbl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    length_syncSigBackReject_le (fun sd => fSyncSigWord_exists_stepPolyBounded n sd rounds)
  ⟨cert⟩

/-! ### Strict-PPT and `StepPolyBounded` certificates for `multiDSWordProtocol` -/

private noncomputable def dsSubCert (n t : ℕ) [NeZero n] (sender : Fin n) :
    PPTCertificate (dsWordProtocol n sender t) WordInterface.empty
      (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)) :=
  (dsWordProtocol_exists_stepPolyBounded n sender t).choose

private noncomputable abbrev dsSubCodec (n t : ℕ) [NeZero n] (C : Finset (Fin n))
    (sender : Fin n) : WordCodec (DSWordState n) :=
  (dsSubCert n t sender).codec 0 C

private noncomputable abbrev multiDSCodec (n t : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) :
    StateCodec (multiDSWordProtocol n t cap msgCap) :=
  fun _ C => multiBCTableCodec (dsSubCodec n t C)

private noncomputable def dsInitLen (n t : ℕ) [NeZero n] (p : Finset (Fin n) × Fin n) : ℕ :=
  ((dsSubCodec n t p.1 p.2).enc (multiDSInitSession p.1)).length

private noncomputable def dsInitBound (n t : ℕ) [NeZero n] : ℕ :=
  Finset.univ.sup (dsInitLen n t)

private theorem le_dsInitBound (n t : ℕ) [NeZero n] (C : Finset (Fin n)) (sender : Fin n) :
    ((dsSubCodec n t C sender).enc (multiDSInitSession C)).length ≤ dsInitBound n t :=
  have h : dsInitLen n t (C, sender) ≤ Finset.univ.sup (dsInitLen n t) :=
    Finset.le_sup (Finset.mem_univ (C, sender))
  h

private theorem dsSub_step_bounds {n t : ℕ} [NeZero n] (sender : Fin n) (C : Finset (Fin n))
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) (st : DSWordState n) :
    let iE := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
    (iE.reply q (dsWordStep sender t C q st).1).length ≤
        ((dsSubCodec n t C sender).enc st).length +
          dsGrowthConst n t * ((iE.request q).length + 1) ∧
      ((dsSubCodec n t C sender).enc (dsWordStep sender t C q st).2).length ≤
        ((dsSubCodec n t C sender).enc st).length +
          dsGrowthConst n t * ((iE.request q).length + 1) := by
  have hsp : StepPolyBounded (dsSubCert n t sender) (dsGrowthConst n t) 1 :=
    (dsWordProtocol_exists_stepPolyBounded n sender t).choose_spec
  let y₀ : _ × (dsWordProtocol n sender t 0 C).State := dsWordStep sender t C q st
  have hmem : y₀ ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty 0
      (((dsWordProtocol n sender t 0 C).handle q).run st)) := by
    have heq : ProbOracleComp.lowerWith WordInterface.empty 0
          (((dsWordProtocol n sender t 0 C).handle q).run st) = pure y₀ :=
      (congrArg (ProbOracleComp.lowerWith WordInterface.empty 0)
        (dsWordProtocol_handle_eq_pure sender t 0 C q st)).trans
        (ProbOracleComp.lowerWith_pure _ _ _)
    rw [heq]
    exact Set.mem_singleton_self _
  have h := hsp ⟨0, 0, C⟩ q st y₀ hmem
  rw [pow_one] at h
  exact h

private theorem length_multiDSWordStep_le {n t : ℕ} [NeZero n] (cap msgCap : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n)
    (tbl : MultiDSWordState n) :
    let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)
    let c := 2 * dsGrowthConst n t + 2 * dsInitBound n t + 10
    let encT := encMultiBCTable fun sd => (dsSubCodec n t C sd).enc
    (iE.reply q (multiDSWordStep t cap msgCap C q tbl).1).length ≤
        (encT tbl).length + c * ((iE.request q).length + 1) ∧
      (encT (multiDSWordStep t cap msgCap C q tbl).2).length ≤
        (encT tbl).length + c * ((iE.request q).length + 1) := by
  let encV : Fin n → DSWordState n ↪ List Bool := fun sd => (dsSubCodec n t C sd).enc
  have hcomb : ∀ (k : MultiBCSid n) (st' : DSWordState n) {rLen iqLen qLen : ℕ},
      2 * (encMultiBCSid n k).length + iqLen ≤ qLen →
      rLen ≤ (encV k.sender (multiDSGetSession C tbl k)).length + dsGrowthConst n t * (iqLen + 1) →
      (encV k.sender st').length ≤
        (encV k.sender (multiDSGetSession C tbl k)).length + dsGrowthConst n t * (iqLen + 1) →
      rLen ≤ (encMultiBCTable encV tbl).length +
          (2 * dsGrowthConst n t + 2 * dsInitBound n t + 10) * (qLen + 1) ∧
        (encMultiBCTable encV (upsertAssoc k st' tbl)).length ≤
          (encMultiBCTable encV tbl).length +
            (2 * dsGrowthConst n t + 2 * dsInitBound n t + 10) * (qLen + 1) := by
    intro k st' rLen iqLen qLen hq hr hs
    have hinit : ((dsSubCodec n t C k.sender).enc (multiDSInitSession C)).length ≤
        dsInitBound n t :=
      le_dsInitBound n t C k.sender
    have hget := length_le_encMultiBCTable_getD encV tbl k (multiDSInitSession C)
    have hup := length_encMultiBCTable_upsertAssoc_le encV tbl k (multiDSInitSession C) st' hinit hs
    dsimp only [multiDSGetSession] at hr hget
    constructor <;> nlinarith
  rcases q with ⟨i, k, x⟩ | nq <;> dsimp only [multiDSWordStep] <;> split_ifs
  · obtain ⟨hr, hs⟩ := dsSub_step_bounds (t := t) k.sender C (.inl (i, x))
      (multiDSGetSession C tbl k)
    exact hcomb k _ (length_multiBCKeyedParty_query_le (broadcastInputPort .bits) i k x) hr hs
  · exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
  · obtain ⟨hr, hs⟩ := dsSub_step_bounds (t := t) (multiDSFullNetQEquiv n nq).1.sender C
      (.inr (multiDSFullNetQEquiv n nq).2)
      (multiDSGetSession C tbl (multiDSFullNetQEquiv n nq).1)
    exact hcomb _ _ (length_multiDSFullNetQEquiv_le nq) hr hs
  · have hrej := length_multiDSNetReject_le nq
    refine ⟨?_, Nat.le_add_right _ _⟩
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
    nlinarith

private theorem computable_dsSub_entryNorm (n t : ℕ) [NeZero n] (sd : Fin n) :
    ComputableInPolyTime
      (fun p : PPTParam n × List Bool =>
        (dsSubCodec n t p.1.corrupted sd).enc ((dsSubCodec n t p.1.corrupted sd).decode p.2))
      (encProd (encPPTParam n) encBits) encBits := by
  have hp0 : ComputableInPolyTime
      (fun p : PPTParam n × List Bool => (⟨0, 0, p.1.corrupted⟩ : PPTParam n))
      (encProd (encPPTParam n) encBits) (encPPTParam n) := by realize_ppt
  exact (dsSubCert n t sd).normalize.comp (hp0.prod (.snd _ _))

private theorem dsSub_wordHandle_eq {n t : ℕ} [NeZero n] (sd : Fin n) (p : PPTParam n)
    (q : (Fin n × BroadcastInput (List Bool)) ⊕ DSFullNetQ n (List Bool)) (sw : List Bool) :
    let iE := WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)
    let cd := (dsSubCert n t sd).codec p.secParam p.corrupted
    let res := dsWordStep sd t p.corrupted q (cd.decode sw)
    wordHandle (dsWordProtocol n sd t) WordInterface.empty iE (dsSubCert n t sd).codec
        p (iE.channel q, iE.request q) sw =
      pure (iE.reply q res.1, cd.enc res.2) := by
  intro iE cd res
  let st : DSWordState n := cd.decode sw
  let res₀ : _ × (dsWordProtocol n sd t p.secParam p.corrupted).State :=
    dsWordStep sd t p.corrupted q st
  have hrun : ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((dsWordProtocol n sd t p.secParam p.corrupted).handle q).run st) = pure res₀ :=
    (congrArg (ProbOracleComp.lowerWith WordInterface.empty p.replyBound)
      (dsWordProtocol_handle_eq_pure sd t p.secParam p.corrupted q st)).trans
      (ProbOracleComp.lowerWith_pure _ _ _)
  dsimp only [wordHandle]
  rw [iE.decodeQuery_request q, hrun, map_pure]

private theorem computable_multiDS_wordBranch {n t : ℕ} [NeZero n] {Q IQ R chT : Type} [Finite chT]
    (port : WordPort Q R) (iport : WordPort IQ R)
    (ch : (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n)).Channel)
    (guard : PPTParam n → Q → Bool) (key : Q → MultiBCSid n) (iq : Q → IQ) (rej : Q → R)
    (inner : Fin n → Finset (Fin n) → IQ → DSWordState n → R × DSWordState n)
    (hguard : ComputableInPolyTime (fun x : PPTParam n × Q => guard x.1 x.2)
      (encProd (encPPTParam n) port.query) encBool)
    (hkey : ComputableInPolyTime key port.query (encMultiBCSid n))
    (hiq : ComputableInPolyTime iq port.query iport.query)
    (hrej : ComputableInPolyTime rej port.query iport.reply)
    (hwh : ∀ sd p u sw,
      wordHandle (dsWordProtocol n sd t) WordInterface.empty
        (WordInterface.protocol (broadcastPartyPort n .bits) (dsFullNetPort n))
        (dsSubCert n t sd).codec p (ch, iport.query u) sw =
        pure (iport.reply (inner sd p.corrupted u
            (((dsSubCert n t sd).codec p.secParam p.corrupted).decode sw)).1,
          ((dsSubCert n t sd).codec p.secParam p.corrupted).enc (inner sd p.corrupted u
            (((dsSubCert n t sd).codec p.secParam p.corrupted).decode sw)).2))
    (hrep : port.reply = iport.reply) :
    ComputableInPolyTime
      (fun x : PPTParam n × (chT × List Bool) × List Bool =>
        let q := port.queryDecoder.decode x.2.1.2
        let tbl := (multiBCTableCodec (dsSubCodec n t x.1.corrupted)).decode x.2.2
        let out :=
          if guard x.1 q = true then
            let res := inner (key q).sender x.1.corrupted (iq q)
              (multiDSGetSession x.1.corrupted tbl (key q))
            (res.1, upsertAssoc (key q) res.2 tbl)
          else (rej q, tbl)
        (port.reply out.1, (multiBCTableCodec (dsSubCodec n t x.1.corrupted)).enc out.2))
      (encHandlerCall (encPPTParam n) (encFinite chT) encBits) (encProd encBits encBits) := by
  let A := PPTParam n × (chT × List Bool) × List Bool
  let eIn := encHandlerCall (encPPTParam n) (encFinite chT) encBits
  have hp : ComputableInPolyTime (fun x : A => x.1) eIn (encPPTParam n) := by
    unfold eIn encHandlerCall
    exact .fst _ _
  have hqw : ComputableInPolyTime (fun x : A => x.2.1.2) eIn encBits := by
    unfold eIn encHandlerCall
    exact (ComputableInPolyTime.snd _ _).fst'.snd'
  have hsw : ComputableInPolyTime (fun x : A => x.2.2) eIn encBits := by
    unfold eIn encHandlerCall
    exact (ComputableInPolyTime.snd _ _).snd'
  have hq := port.queryDecoder.computableInPolyTime.comp hqw
  have hC : ComputableInPolyTime (fun x : A => x.1.corrupted) eIn (encFinite (Finset (Fin n))) :=
    (by realize_ppt : ComputableInPolyTime PPTParam.corrupted (encPPTParam n) _).comp hp
  have hp0 : ComputableInPolyTime (fun x : A => (⟨0, 0, x.1.corrupted⟩ : PPTParam n))
      eIn (encPPTParam n) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : PPTParam n => (⟨0, 0, p.corrupted⟩ : PPTParam n)) (encPPTParam n) _).comp hp
  have hraw := (computable_multiBCTable_normRaw (fun p : PPTParam n => dsSubCodec n t p.corrupted)
    (computable_dsSub_entryNorm n t)).comp (hp.prod hsw)
  have hgs := computable_multiBCTable_guardedStep (hguard.comp (hp.prod hq))
    (hkey.comp hq) hraw (hrej.comp hq)
    (fun sd => (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin n)))
      fun C => (dsSubCodec n t C sd).enc (multiDSInitSession C)).comp hC)
    (fun sd => (computable_cert_pure_branch (dsSubCert n t sd) iport ch
      (fun p u sw =>
        let cd := (dsSubCert n t sd).codec p.secParam p.corrupted
        ((inner sd p.corrupted u (cd.decode sw)).1,
          cd.enc (inner sd p.corrupted u (cd.decode sw)).2)) (hwh sd)).comp
      (((hp0.comp (.fst eIn encBits)).prod ((hiq.comp hq).comp (.fst eIn encBits))).prod
        (.snd eIn encBits)))
  refine (hgs.fst'.encoding_comp.prod hgs.snd'.encoding_comp).of_enc_eq fun ⟨p, ⟨_, w⟩, sw⟩ => ?_
  let q := port.queryDecoder.decode w
  let tbl := (multiBCTableCodec (dsSubCodec n t p.corrupted)).decode sw
  have heq := multiBCTable_guardedStep_eq (fun sd => (dsSubCodec n t p.corrupted sd).enc)
    tbl (key q) (multiDSInitSession p.corrupted) (guard p q) (rej q)
    (inner (key q).sender p.corrupted (iq q))
    (fun u =>
      let r := inner (key q).sender p.corrupted (iq q)
        ((dsSubCodec n t p.corrupted (key q).sender).decode u)
      (r.1, (dsSubCodec n t p.corrupted (key q).sender).enc r.2))
    fun st => by
      dsimp only
      rw [(dsSubCodec n t p.corrupted (key q).sender).decode_enc]
  dsimp only [Function.comp_apply]
  rw [normMultiBCRawTable_eq_map, hrep]
  exact congrArg (encProd encBits encBits) (Prod.ext (congrArg iport.reply heq.1.symm) heq.2.symm)

private theorem multiDSWordProtocol_handle_ppt (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (multiDSWordProtocol n t cap msgCap) WordInterface.empty iE
        (multiDSCodec n t cap msgCap) x.1 x.2.1 x.2.2) := by
  intro iE
  let party := multiBCPartyPort n
  let net := multiDSFullNetPort n
  have hκ : ComputableInPolyTime PPTParam.secParam (encPPTParam n) encUnary := by realize_ppt
  have hCp : ComputableInPolyTime PPTParam.corrupted (encPPTParam n)
      (encFinite (Finset (Fin n))) := by realize_ppt
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun ch x => wordHandle (multiDSWordProtocol n t cap msgCap) WordInterface.empty
      iE (multiDSCodec n t cap msgCap) x.1 (ch, x.2.1.2) x.2.2)
    (by realize_ppt [encHandlerCall]) ?_
  rintro (⟨⟩ | ⟨⟩)
  · have hqP := ComputableInPolyTime.id' (encIn := party.query)
    have hf := ComputableInPolyTime.fst (encPPTParam n) party.query
    have hs := ComputableInPolyTime.snd (encPPTParam n) party.query
    let guardP (p : PPTParam n) (q : Fin n × MultiBCInput n) : Bool :=
      !decide (q.1 ∈ p.corrupted) &&
        (decide (q.2.1.sid < cap p.secParam) && bcInputFits (msgCap p.secParam) q.2.2)
    have hg : ComputableInPolyTime (fun x : PPTParam n × (Fin n × MultiBCInput n) =>
        guardP x.1 x.2) (encProd (encPPTParam n) party.query) encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_not.comp (computable_finset_mem (hCp.comp hf) hs.fst'))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hs.snd'.fst')
            (hcap.comp (hκ.comp hf)))
          (computable_bcInputFits.comp ((hmsgCap.comp (hκ.comp hf)).prod hs.snd'.snd')))
    have hb := computable_multiDS_wordBranch (t := t) (chT := iE.Channel)
      party (broadcastPartyPort n .bits) (.inl ()) guardP (fun q => q.2.1)
      (fun q => (q.1, q.2.2)) (fun _ => none) (fun sd C u st => dsWordStep sd t C (.inl u) st)
      hg hqP.snd'.fst' (hqP.fst'.prod hqP.snd'.snd') (.const none)
      (fun sd p u sw => dsSub_wordHandle_eq sd p (.inl u) sw) rfl
    refine hb.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      multiDSWordProtocol, StateT.run, multiDSCodec, guardP]
    rw [ProbOracleComp.lowerWith_pure, map_pure]
    rcases party.queryDecoder.decode w with ⟨i, k, x⟩
    by_cases h1 : i ∉ p.corrupted ∧ k.sid < cap p.secParam ∧
        bcInputFits (msgCap p.secParam) x = true <;>
      simp [multiDSWordStep, h1, party] <;> rfl
  · have hf := ComputableInPolyTime.fst (encPPTParam n) net.query
    have hs := ComputableInPolyTime.snd (encPPTParam n) net.query
    have hg := (computable_multiDSNetQFits n).comp
      (((hCp.comp hf).prod ((hcap.comp (hκ.comp hf)).prod (hmsgCap.comp (hκ.comp hf)))).prod hs)
    have heq := computable_multiDSFullNetQEquiv n
    have hb := computable_multiDS_wordBranch (t := t) (chT := iE.Channel)
      net (dsFullNetPort n) (.inr ())
      (fun p q => multiDSNetQFits p.corrupted (cap p.secParam) (msgCap p.secParam) q)
      (fun q => (multiDSFullNetQEquiv n q).1) (fun q => (multiDSFullNetQEquiv n q).2)
      multiDSNetReject (fun sd C u st => dsWordStep sd t C (.inr u) st)
      hg heq.fst' heq.snd' (computable_multiDSNetReject n)
      (fun sd p u sw => dsSub_wordHandle_eq sd p (.inr u) sw) rfl
    refine hb.isOraclePPTOn.congr fun ⟨p, ⟨_, w⟩, sw⟩ _ _ _ => ?_
    dsimp only [wordHandle, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      multiDSWordProtocol, StateT.run, multiDSCodec]
    rw [ProbOracleComp.lowerWith_pure, map_pure]
    rfl

private theorem multiDSWordProtocol_preserve {n t : ℕ} [NeZero n] {cap msgCap : ℕ → ℕ}
    (p : PPTParam n)
    (req : (WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)).Channel × List Bool)
    (s : MultiDSWordState n) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (multiDSWordProtocol n t cap msgCap)
      WordInterface.empty (WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n))
      (multiDSCodec n t cap msgCap) p req
      ((multiDSCodec n t cap msgCap p.secParam p.corrupted).enc s))) :
    res.2.length ≤ ((multiDSCodec n t cap msgCap p.secParam p.corrupted).enc s).length +
      (2 * dsGrowthConst n t + 2 * dsInitBound n t + 10) *
        (((multiBCPartyPort n).query ((multiBCPartyPort n).queryDecoder.decode req.2)).length +
          ((multiDSFullNetPort n).query
            ((multiDSFullNetPort n).queryDecoder.decode req.2)).length + 1) := by
  let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)
  let cd := multiBCTableCodec (dsSubCodec n t p.corrupted)
  let q := iE.decodeQuery req.1 req.2
  have hres' : res ∈ OracleComp.support ((fun r => (iE.reply q r.1, cd.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (pure (multiDSWordStep t (cap p.secParam) (msgCap p.secParam) p.corrupted q
          (cd.decode (cd.enc s))))) := hres
  rw [cd.decode_enc s, ProbOracleComp.lowerWith_pure, map_pure] at hres'
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres'
  have hb := (length_multiDSWordStep_le (t := t) (cap p.secParam) (msgCap p.secParam)
    p.corrupted q s).2
  refine hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩ <;>
    dsimp only [q, iE, WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim] <;>
    omega

private noncomputable def multiDSWordProtocolCert (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    PPTCertificate (multiDSWordProtocol n t cap msgCap) WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)) :=
  let c := 2 * dsGrowthConst n t + 2 * dsInitBound n t + 10
  let party := multiBCPartyPort n
  let net := multiDSFullNetPort n
  { codec := multiDSCodec n t cap msgCap
    init :=
      (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits) []).isPPTOn.congr
        fun p => congrArg ProbComp.eval (map_pure (f := ProbComp)
          (multiDSCodec n t cap msgCap p.secParam p.corrupted).enc ([] : MultiDSWordState n)).symm
    normalize := computable_multiBCTable_normalize
      (fun p : PPTParam n => dsSubCodec n t p.corrupted) (computable_dsSub_entryNorm n t)
    handle := multiDSWordProtocol_handle_ppt n t hcap hmsgCap
    growth := fun _ w => c * ((party.query (party.queryDecoder.decode w)).length +
      (net.query (net.queryDecoder.decode w)).length + 1)
    growth_poly := (PolyBounded.const c).mul
      (((party.queryDecoder.computableInPolyTime.polyBounded_length.add
        net.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1)).comp
          (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length)
    preserve := multiDSWordProtocol_preserve }

/-- For every fixed `n ≥ 1`, `t : ℕ`, and polynomial-time computable `cap, msgCap : ℕ → ℕ` (from
unary `κ` to binary `encNat`), `multiDSWordProtocol n t cap msgCap` is uniform strict PPT over
`(multiBCPartyPort n, multiDSFullNetPort n)` in the static-corruption word-port UC model. (The
implicit constant is exponential in `n * (t + 2)`, inherited from `dsGrowthConst`.) -/
theorem multiDSWordProtocol_isPPT (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (multiDSWordProtocol n t cap msgCap).IsPPT (multiBCPartyPort n) (multiDSFullNetPort n) :=
  ⟨multiDSWordProtocolCert n t hcap hmsgCap⟩

/-- `multiDSWordProtocol n t cap msgCap` admits a degree-`1` `StepPolyBounded` certificate for each
fixed `(n, t)` with `n ≥ 1`. -/
theorem multiDSWordProtocol_exists_stepPolyBounded (n t : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    ∃ (c : ℕ) (cert : PPTCertificate (multiDSWordProtocol n t cap msgCap) WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n))),
      StepPolyBounded cert c 1 := by
  refine ⟨2 * dsGrowthConst n t + 2 * dsInitBound n t + 10,
    multiDSWordProtocolCert n t hcap hmsgCap, fun p q s y hy => ?_⟩
  let s' : MultiDSWordState n := s
  let sr : MultiDSWordState n := y.2
  have hy' : (y.1, sr) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
      p.replyBound (pure (multiDSWordStep t (cap p.secParam) (msgCap p.secParam)
        p.corrupted q s'))) :=
    hy
  rw [ProbOracleComp.lowerWith_pure] at hy'
  have hyEq := Prod.ext_iff.mp (OracleComp.eq_of_mem_supportWith_pure hy')
  dsimp only at hyEq
  have hb := length_multiDSWordStep_le (t := t) (cap p.secParam) (msgCap p.secParam)
    p.corrupted q s'
  rw [pow_one]
  change ((WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)).reply q y.1).length ≤
        (encMultiBCTable (fun sd => (dsSubCodec n t p.corrupted sd).enc) s').length + _ ∧
      (encMultiBCTable (fun sd => (dsSubCodec n t p.corrupted sd).enc) sr).length ≤
        (encMultiBCTable (fun sd => (dsSubCodec n t p.corrupted sd).enc) s').length + _
  rwa [hyEq.1, hyEq.2]

/-- `multiDSWordStep` admits a capacity- and payload-cap-independent linear state potential
vanishing on the empty table: for each fixed `(n, t)` with `n ≥ 1`, there exist `G ≥ 1` and `pot`
such that every activation replies and grows `pot` by at most `G * (|request| + 1)` above the
current potential. -/
theorem multiDSWordStep_exists_pot_le (n t : ℕ) [NeZero n] :
    ∃ (G : ℕ) (pot : Finset (Fin n) → MultiDSWordState n → ℕ),
      1 ≤ G ∧ (∀ C, pot C [] = 0) ∧
      ∀ (cap msgCap : ℕ) (C : Finset (Fin n))
        (q : (Fin n × MultiBCInput n) ⊕ MultiDSFullNetQ n) (tbl : MultiDSWordState n),
        let iE := WordInterface.protocol (multiBCPartyPort n) (multiDSFullNetPort n)
        (iE.reply q (multiDSWordStep t cap msgCap C q tbl).1).length ≤
            pot C tbl + G * ((iE.request q).length + 1) ∧
          pot C (multiDSWordStep t cap msgCap C q tbl).2 ≤
            pot C tbl + G * ((iE.request q).length + 1) :=
  ⟨2 * dsGrowthConst n t + 2 * dsInitBound n t + 10,
    fun C tbl => (encMultiBCTable (fun sd => (dsSubCodec n t C sd).enc) tbl).length,
    by omega, fun _ => rfl, length_multiDSWordStep_le⟩

end Cslib.Crypto.Protocols.UC.DolevStrong

end
