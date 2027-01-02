/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.ClientSM
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.Raft.Safety
import CslibFrontier.Computability.Distributed.Raft.Shadow
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Herlihy-Wing Linearizability of Raft Client State-Machine Replication

Instruments `raftSMLts` (`Raft.ClientSM`) with `Cslib.Distributed.ConcurrentObjects.History` for
writes and ReadIndex reads (extended [OngaroOusterhout2014], §8, p. 13), and proves Herlihy-Wing
linearizability ([HerlihyWing1990], §2.2, p. 469, amended L2 of [SelaHerlihyPetrank2021], §4,
Def. 4.1, p. 6) against `SeqSpec.ofMachine`, reusing `LinearizationSim` from
`Linearizability.Nonblocking`.

**Model scope and abstractions:** Three safety-preserving modeling abstractions relative to the
paper text are noted explicitly (cf. `Raft.Defs` and `Raft.ClientSM`). First, ReadIndex heartbeat
confirmation is inherited from `Raft.ClientSM`: `.confirmReadHeartbeat p q cid` atomically inspects
`(s.raft.servers q).currentTerm ≤ rt.term` and inserts `q` into `rt.acks` without placing
`AppendEntries` heartbeat RPC packets in `s.raft.msgs` or updating `q.currentTerm`; any
asynchronous heartbeat round trip answered positively by `q` after the ticket opens refines into
this step. Second, `.startRead` uses `HasCurrentTermCommit`, allowing any committed current-term
entry rather than requiring a dedicated start-of-term `.noop`. Third, `.returnWrite p cid` permits
any server `p` whose local `s.sm.sessions p cid` holds `seq` to return the cached write output,
strictly generalizing leader-only replies.

## Main definitions

* `Cslib.Distributed.Raft.RaftClientOp`, `RaftClientResp`, `raftSeqStep`, `raftSeqSpec`:
  `SeqSpec.ofMachine` for writes and reads over an arbitrary `Consensus.SMRSpec`.
* `Cslib.Distributed.Raft.ClientPhase`, `RaftHistState`, `RaftHistAction`, `raftHistLtsCore`,
  `raftHistLts`, `RaftHistReachable`, `RaftHistNoHeartbeat`: history-instrumented Raft client-SMR
  LTS and paired unsafe variant omitting the majority heartbeat check on ReadIndex completion.

## Main results

* `Cslib.Distributed.Raft.raftHist_mTr_sm`, `raftHist_sm_reachable`,
  `raftSM_isLinearizable`, `exists_stale_read_without_heartbeat`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014] (and extended version, May 20, 2014, §8, p. 13)
* [M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
* [G. Sela, M. Herlihy, and E. Petrank, *Brief Announcement: Linearizability: A
  Typo*][SelaHerlihyPetrank2021]
-/

public section

namespace Cslib.Distributed.Raft

open Cslib Cslib.Distributed.Consensus Cslib.Distributed.ConcurrentObjects

/-! ### Client operations, responses, and `SeqSpec.ofMachine` -/

/-- Client operation submitted to the replicated state machine: a `.write` or a `.read`. -/
inductive RaftClientOp (Cmd : Type*) where
  /-- State-mutating write command `cmd`. -/
  | write (cmd : Cmd)
  /-- Read-only query returning the current replicated state. -/
  | read
  deriving @[expose] DecidableEq

/-- Client response returned by the replicated state machine. -/
inductive RaftClientResp (State Output : Type*) where
  /-- Output returned by executing a `.write` command. -/
  | writeResp (out : Output)
  /-- Replicated state snapshot returned by a `.read` query. -/
  | readResp (st : State)
  deriving @[expose] DecidableEq

private abbrev HOp (Cmd : Type*) : Unit → Type _ := fun _ => RaftClientOp Cmd
private abbrev HResp (State Output : Type*) : Unit → Type _ := fun _ => RaftClientResp State Output

/-- Deterministic sequential transition function corresponding to `spec` for writes and reads. -/
@[expose] def raftSeqStep {State Cmd Output : Type*} (spec : SMRSpec State Cmd Output)
    (st : State) : RaftClientOp Cmd → State × RaftClientResp State Output
  | .write cmd => ((spec.step st cmd).1, .writeResp (spec.step st cmd).2)
  | .read => (st, .readResp st)
/-- Single-object `SeqSpec.ofMachine` for Raft client writes and linearizable reads. -/
@[expose] def raftSeqSpec {ClientId State Cmd Output : Type*} (spec : SMRSpec State Cmd Output) :
    ∀ x : Unit, SeqSpec ClientId (fun _ : Unit => RaftClientOp Cmd)
      (fun _ : Unit => RaftClientResp State Output) x :=
  fun _ => SeqSpec.ofMachine () spec.init (raftSeqStep spec)
/-- Executing a `.write` in `raftSeqStep` applies `spec.step` and wraps its output. -/
@[simp, scoped grind =] theorem raftSeqStep_write {State Cmd Output : Type*}
    (spec : SMRSpec State Cmd Output) (st : State) (cmd : Cmd) :
    raftSeqStep spec st (.write cmd) = ((spec.step st cmd).1, .writeResp (spec.step st cmd).2) :=
  rfl
/-- Executing a `.read` in `raftSeqStep` leaves state unchanged and returns `.readResp st`. -/
@[simp, scoped grind =] theorem raftSeqStep_read {State Cmd Output : Type*}
    (spec : SMRSpec State Cmd Output) (st : State) :
    raftSeqStep spec st .read = (st, .readResp st) := rfl

/-! ### Client-instrumented Raft SMR transition system -/

/-- Local operational phase of a sequential client interacting with Raft. -/
inductive ClientPhase (Cmd : Type*) where
  /-- Client has no in-flight operation; `nextSeq` is its next serial number. -/
  | idle (nextSeq : ℕ)
  /-- Client has invoked `.write cmd` with serial `seq` and may submit or retry it. -/
  | pendingWrite (seq : ℕ) (cmd : Cmd)
  /-- Client has invoked `.read` with request id `seq` and may open ReadIndex tickets. -/
  | pendingRead (seq : ℕ)
  deriving @[expose] DecidableEq

/-- Next or active per-client sequence index of a `ClientPhase`. -/
@[expose] def ClientPhase.seq {Cmd : Type*} : ClientPhase Cmd → ℕ
  | .idle n | .pendingWrite n _ | .pendingRead n => n

/-- Global configuration of the history-instrumented Raft client-SMR system. -/
@[ext]
structure RaftHistState (P ClientId State Cmd Output : Type*) where
  /-- Underlying crash-recovery Raft client-SMR state. -/
  sm : RaftSMState P ClientId State Cmd Output
  /-- Operational phase of each sequential client. -/
  clients : ClientId → ClientPhase Cmd
  /-- Observed concurrent invocation/response history. -/
  history : History ClientId (fun _ : Unit => RaftClientOp Cmd)
    (fun _ : Unit => RaftClientResp State Output)

/-- Transition labels of the history-instrumented Raft client-SMR LTS. -/
inductive RaftHistAction (P ClientId Cmd : Type*) where
  /-- Idle client `cid` invokes `.write cmd`, appending `.inv cid () (.write cmd)`. -/
  | invokeWrite (cid : ClientId) (cmd : Cmd)
  /-- Client `cid` submits (or retries) its pending write to leader `p`. -/
  | submitWrite (p : P) (cid : ClientId)
  /-- Server `p` replies to `cid`'s pending write from `sessions p cid`, appending `.resp`. -/
  | returnWrite (p : P) (cid : ClientId)
  /-- Idle client `cid` invokes `.read`, appending `.inv cid () .read`. -/
  | invokeRead (cid : ClientId)
  /-- Leader `p` opens a ReadIndex ticket for pending reader `cid`. -/
  | startRead (p : P) (cid : ClientId)
  /-- Leader `p` completes `cid`'s ReadIndex ticket and replies with `smState p`. -/
  | returnRead (p : P) (cid : ClientId)
  /-- Internal Raft/SMR protocol step (`act.IsInternal`). -/
  | internal (act : RaftSMAction P ClientId Cmd)
  deriving @[expose] DecidableEq

section RaftHistDefs

variable {P ClientId State Cmd Output : Type*}

/-- Initial state of the history-instrumented Raft client-SMR system. -/
@[expose] def raftHistInitState (spec : SMRSpec State Cmd Output) :
    RaftHistState P ClientId State Cmd Output :=
  ⟨raftSMInitState spec, fun _ => .idle 0, []⟩

/-- Predicate identifying internal `RaftSMAction`s that neither forge client writes nor bypass
history instrumentation on ReadIndex ticket open/close. -/
@[expose] def RaftSMAction.IsInternal (a : RaftSMAction P ClientId Cmd) : Prop :=
  (match a with
    | .raft (.clientRequest _ (.clientOp _ _ _)) | .startRead _ _ _ | .completeRead _ _ _ => false
    | _ => true) = true

instance instDecidableIsInternal (a : RaftSMAction P ClientId Cmd) : Decidable a.IsInternal :=
  inferInstanceAs (Decidable (_ = true))

/-- Parameterized enabling predicate for `raftHistLtsCore`. -/
@[expose] def raftHistEnabledCore [Fintype P] (requireHeartbeat : Bool)
    (s : RaftHistState P ClientId State Cmd Output) (act : RaftHistAction P ClientId Cmd) : Prop :=
  match act with
  | .invokeWrite cid _ | .invokeRead cid => match s.clients cid with | .idle _ => True | _ => False
  | .submitWrite p cid =>
    match s.clients cid with
    | .pendingWrite seq cmd =>
      raftSMEnabledCore requireHeartbeat s.sm (.raft (.clientRequest p (.clientOp cid seq cmd)))
    | _ => False
  | .returnWrite p cid =>
    match s.clients cid, s.sm.sessions p cid with
    | .pendingWrite seq _, some (lastSeq, _) => seq = lastSeq
    | _, _ => False
  | .startRead p cid =>
    match s.clients cid with
    | .pendingRead seq => raftSMEnabledCore requireHeartbeat s.sm (.startRead p cid seq)
    | _ => False
  | .returnRead p cid =>
    match s.clients cid with
    | .pendingRead seq => raftSMEnabledCore requireHeartbeat s.sm (.completeRead p cid seq)
    | _ => False
  | .internal a => a.IsInternal ∧ raftSMEnabledCore requireHeartbeat s.sm a

instance instDecidableRaftHistEnabledCore [Fintype P] [DecidableEq P] [DecidableEq ClientId]
    [DecidableEq Cmd] (req : Bool) (s : RaftHistState P ClientId State Cmd Output) :
    (act : RaftHistAction P ClientId Cmd) → Decidable (raftHistEnabledCore req s act)
  | .invokeWrite cid _ | .invokeRead cid | .submitWrite _ cid
  | .startRead _ cid | .returnRead _ cid => by
    dsimp only [raftHistEnabledCore]
    cases s.clients cid <;> exact inferInstance
  | .returnWrite p cid => by
    dsimp only [raftHistEnabledCore]
    cases s.clients cid <;> cases s.sm.sessions p cid <;> exact inferInstance
  | .internal _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Enabling predicate for `raftHistLts` requiring atomic majority heartbeat confirmation for
ReadIndex reads. -/
@[expose] def raftHistEnabled [Fintype P] (s : RaftHistState P ClientId State Cmd Output)
    (act : RaftHistAction P ClientId Cmd) : Prop := raftHistEnabledCore true s act

instance instDecidableRaftHistEnabled [Fintype P] [DecidableEq P] [DecidableEq ClientId]
    [DecidableEq Cmd] (s : RaftHistState P ClientId State Cmd Output)
    (act : RaftHistAction P ClientId Cmd) : Decidable (raftHistEnabled s act) :=
  instDecidableRaftHistEnabledCore true s act

/-- Transition function of the history-instrumented Raft client-SMR LTS. -/
@[expose] def raftHistStep [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) (s : RaftHistState P ClientId State Cmd Output)
    (act : RaftHistAction P ClientId Cmd) : RaftHistState P ClientId State Cmd Output :=
  match act with
  | .invokeWrite cid cmd =>
    match s.clients cid with
    | .idle n => ⟨s.sm, Function.update s.clients cid (.pendingWrite n cmd),
        s.history ++ [.inv cid () (.write cmd)]⟩
    | _ => s
  | .submitWrite p cid =>
    match s.clients cid with
    | .pendingWrite seq cmd =>
      { s with sm := raftSMStep spec s.sm (.raft (.clientRequest p (.clientOp cid seq cmd))) }
    | _ => s
  | .returnWrite p cid =>
    match s.clients cid, s.sm.sessions p cid with
    | .pendingWrite seq _, some (_, out) => ⟨s.sm, Function.update s.clients cid (.idle (seq + 1)),
        s.history ++ [.resp cid () (.writeResp out)]⟩
    | _, _ => s
  | .invokeRead cid =>
    match s.clients cid with
    | .idle n =>
      ⟨s.sm, Function.update s.clients cid (.pendingRead n), s.history ++ [.inv cid () .read]⟩
    | _ => s
  | .startRead p cid =>
    match s.clients cid with
    | .pendingRead seq => { s with sm := raftSMStep spec s.sm (.startRead p cid seq) }
    | _ => s
  | .returnRead p cid =>
    match s.clients cid with
    | .pendingRead seq => ⟨raftSMStep spec s.sm (.completeRead p cid seq),
        Function.update s.clients cid (.idle (seq + 1)),
        s.history ++ [.resp cid () (.readResp (s.sm.smState p))]⟩
    | _ => s
  | .internal a => { s with sm := raftSMStep spec s.sm a }

/-- Parameterized history-instrumented Raft client-SMR LTS. -/
@[expose] def raftHistLtsCore [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (requireHeartbeat : Bool) (spec : SMRSpec State Cmd Output) :
    LTS (RaftHistState P ClientId State Cmd Output) (RaftHistAction P ClientId Cmd) where
  Tr s act s' := raftHistEnabledCore requireHeartbeat s act ∧ s' = raftHistStep spec s act

/-- History-instrumented Raft client-SMR LTS with atomic majority heartbeat confirmation for
ReadIndex reads. -/
@[expose] def raftHistLts [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) :
    LTS (RaftHistState P ClientId State Cmd Output) (RaftHistAction P ClientId Cmd) :=
  raftHistLtsCore true spec
/-- Reachability from `raftHistInitState spec` in `raftHistLts spec`. -/
@[expose] def RaftHistReachable [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) (s : RaftHistState P ClientId State Cmd Output) : Prop :=
  (raftHistLts spec).CanReach (raftHistInitState spec) s
/-- Paired unsafe variant omitting ONLY the majority heartbeat check on ReadIndex completion. -/
@[expose] def RaftHistNoHeartbeat [Fintype P] [DecidableEq P] [DecidableEq ClientId]
    [DecidableEq Cmd] (spec : SMRSpec State Cmd Output) :
    LTS (RaftHistState P ClientId State Cmd Output) (RaftHistAction P ClientId Cmd) :=
  raftHistLtsCore false spec

end RaftHistDefs

/-! ### Auxiliary list and `LinearizationSim` helpers -/

section AuxHelpers

private lemma linearize_reads_list {ClientId State Cmd Output : Type*} [DecidableEq ClientId]
    (spec : SMRSpec State Cmd Output) {H : History ClientId (HOp Cmd) (HResp State Output)}
    {abs : State} :
    ∀ (cs : List ClientId)
      {ph : ClientId → ProcHistPhase (RaftClientOp Cmd) (RaftClientResp State Output)},
      cs.Nodup → (∀ c ∈ cs, ph c = .pending .read) →
      LinearizationSim (raftSeqStep spec) spec.init H abs ph →
      LinearizationSim (raftSeqStep spec) spec.init H abs
        (fun c => if c ∈ cs then .linearized (.readResp abs) else ph c)
  | [], _, _, _, hsim => hsim.congr rfl fun _ => by simp
  | c :: rest, ph, hnodup, hpend, hsim => by
    obtain ⟨hc_not, hrest_nd⟩ := List.nodup_cons.mp hnodup
    have h2 := linearize_reads_list spec rest hrest_nd (fun x hx => by
      rw [Function.update_of_ne (fun (h : x = c) => hc_not (h ▸ hx))]
      exact hpend x (List.mem_cons_of_mem _ hx))
      (hsim.linearize (hpend c List.mem_cons_self) (raftSeqStep_read spec abs))
    exact h2.congr rfl fun q =>
      (eq_or_ne q c).elim (fun h => h ▸ by simp) fun hne => by simp [hne]
private lemma mem_mergeSuffix {V : Type*} {e : LogEntry V} :
    ∀ {xs ys : List (LogEntry V)}, e ∈ mergeSuffix xs ys → e ∈ xs ∨ e ∈ ys
  | _, [], h => Or.inl (by simpa [mergeSuffix] using h)
  | [], _, h => Or.inr (by simpa [mergeSuffix] using h)
  | _ :: _, _ :: _, h => by
    dsimp only [mergeSuffix] at h
    split_ifs at h
    · exact (List.mem_cons.mp h).elim (fun h' => Or.inl (h' ▸ List.mem_cons_self)) fun h' =>
        (mem_mergeSuffix h').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · exact Or.inr h
private lemma findSome?_eq_some_of_unique {α β : Type*} (f : α → Option β) :
    ∀ {l : List α} {a : α} {b : β}, a ∈ l → f a = some b →
      (∀ x ∈ l, ∀ y ∈ l, ∀ u v, f x = some u → f y = some v → x = y) → l.findSome? f = some b
  | [], _, _, ha, _, _ => (List.not_mem_nil ha).elim
  | x :: xs, a, b, ha, hfa, huniq => by
    rcases List.mem_cons.mp ha with rfl | haxs
    · simp [hfa]
    · cases hfx : f x with
      | none =>
        simpa [hfx] using findSome?_eq_some_of_unique f haxs hfa fun u hu v hv p q hp hq =>
          huniq u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) p q hp hq
      | some v =>
        obtain rfl : x = a := huniq x List.mem_cons_self a (List.mem_cons_of_mem _ haxs) v b hfx hfa
        simp [hfa]

end AuxHelpers

/-! ### Trace projection, provenance, and prophecy-guided `LinearizationSim` -/

section LinearizationProof

variable {P ClientId State Cmd Output : Type*}
  [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]

private abbrev HState (P ClientId State Cmd Output : Type*) :=
  RaftHistState P ClientId State Cmd Output
private abbrev HAct (P ClientId Cmd : Type*) := RaftHistAction P ClientId Cmd
private abbrev CLog (ClientId Cmd : Type*) := List (LogEntry (RaftClientCmd ClientId Cmd))

private def histToSMAction (s : HState P ClientId State Cmd Output) :
    HAct P ClientId Cmd → List (RaftSMAction P ClientId Cmd)
  | .invokeWrite _ _ | .returnWrite _ _ | .invokeRead _ => []
  | .submitWrite p cid =>
    match s.clients cid with
    | .pendingWrite seq cmd => [.raft (.clientRequest p (.clientOp cid seq cmd))]
    | _ => []
  | .startRead p cid =>
    match s.clients cid with | .pendingRead seq => [.startRead p cid seq] | _ => []
  | .returnRead p cid =>
    match s.clients cid with | .pendingRead seq => [.completeRead p cid seq] | _ => []
  | .internal a => [a]

private lemma hist_tr_sm {req : Bool} {spec : SMRSpec State Cmd Output}
    {s s' : HState P ClientId State Cmd Output} {act : HAct P ClientId Cmd}
    (htr : (raftHistLtsCore req spec).Tr s act s') :
    (raftSMLtsCore req spec).MTr s.sm (histToSMAction s act) s'.sm := by
  obtain ⟨hen, rfl⟩ := htr
  cases act with
  | invokeWrite cid _ | invokeRead cid =>
    cases h : s.clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, histToSMAction, h] at hen ⊢
    exact LTS.MTr.refl
  | submitWrite p cid | startRead p cid | returnRead p cid =>
    cases h : s.clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, histToSMAction, h] at hen ⊢
    exact LTS.MTr.single (lts := raftSMLtsCore req spec) ⟨hen, rfl⟩
  | returnWrite p cid =>
    cases h1 : s.clients cid <;> cases h2 : s.sm.sessions p cid <;>
      simp only [raftHistEnabledCore, raftHistStep, histToSMAction, h1, h2] at hen ⊢
    exact LTS.MTr.refl
  | internal _ => exact LTS.MTr.single (lts := raftSMLtsCore req spec) ⟨hen.2, rfl⟩

/-- Every finite execution of `raftHistLtsCore req spec` projects onto `raftSMLtsCore req spec`. -/
theorem raftHist_mTr_sm {req : Bool} {spec : SMRSpec State Cmd Output}
    {s₀ s : RaftHistState P ClientId State Cmd Output} {tr : List (RaftHistAction P ClientId Cmd)}
    (hm : (raftHistLtsCore req spec).MTr s₀ tr s) :
    ∃ smTr, (raftSMLtsCore req spec).MTr s₀.sm smTr s.sm := by
  induction hm with
  | refl => exact ⟨[], LTS.MTr.refl⟩
  | stepL htr _ ih => exact ih.elim fun _ hsm => ⟨_, LTS.MTr.comp _ (hist_tr_sm htr) hsm⟩

/-- Every reachable state of `raftHistLtsCore req spec` has a reachable underlying `RaftSMState`
in `raftSMLtsCore req spec`. -/
theorem raftHist_sm_reachable {req : Bool} {spec : SMRSpec State Cmd Output}
    {s : RaftHistState P ClientId State Cmd Output}
    (hr : (raftHistLtsCore req spec).CanReach (raftHistInitState spec) s) :
    (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s.sm :=
  hr.elim fun _ hm => raftHist_mTr_sm hm

private def traceState (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (t : ℕ) : HState P ClientId State Cmd Output :=
  (tr.take t).foldl (raftHistStep spec) (raftHistInitState spec)
private def stateMaxCommit (s : HState P ClientId State Cmd Output) : ℕ :=
  Finset.univ.sup fun p : P => (s.sm.raft.servers p).commitIndex
private def maxCommit (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd)) : ℕ → ℕ
  | 0 => 0
  | t + 1 => max (maxCommit spec tr t) (stateMaxCommit (traceState spec tr (t + 1)))
private def CommitAgree (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (cl : CLog ClientId Cmd) : Prop :=
  cl.length = maxCommit spec tr tr.length ∧
  ∀ t ≤ tr.length, ∀ p : P,
    ((traceState spec tr t).sm.raft.servers p).log.take
      ((traceState spec tr t).sm.raft.servers p).commitIndex =
    cl.take ((traceState spec tr t).sm.raft.servers p).commitIndex
private def EntriesSat {V : Type*} (r : RaftState P V) (Q : LogEntry V → Prop) : Prop :=
  (∀ p e, e ∈ (r.servers p).log → Q e) ∧
  (∀ tm l d pi pt es lc, RaftMsg.appendEntries tm l d pi pt es lc ∈ r.msgs → ∀ e ∈ es, Q e)
private def TrCmdOrigin (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (t : ℕ) (c : RaftClientCmd ClientId Cmd) : Prop :=
  ∀ cid seq cmd, c = .clientOp cid seq cmd →
    (seq < ((traceState spec tr t).clients cid).seq ∧
      ∃ t' < t, ∃ p' out', (traceState spec tr t').sm.sessions p' cid = some (seq, out')) ∨
    (traceState spec tr t).clients cid = .pendingWrite seq cmd
private def actionClient? : HAct P ClientId Cmd → Option ClientId
  | .invokeWrite cid _ | .submitWrite _ cid | .returnWrite _ cid
  | .invokeRead cid | .startRead _ cid | .returnRead _ cid => some cid
  | .internal _ => none
private def returnReadCutAt (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (cid : ClientId) (seq t : ℕ) : Option ℕ :=
  match tr[t]?, (traceState spec tr t).clients cid with
  | some (.returnRead p cid'), .pendingRead seq' =>
    if cid' = cid ∧ seq' = seq then some ((traceState spec tr t).sm.lastApplied p) else none
  | _, _ => none
private def readCutOf (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (cid : ClientId) (seq : ℕ) : Option ℕ :=
  (List.range tr.length).findSome? (returnReadCutAt spec tr cid seq)
private def execAt (spec : SMRSpec State Cmd Output) (cl : CLog ClientId Cmd) (k : ℕ) :
    State × (ClientId → Option (ℕ × Output)) :=
  (dedupSMRSpec spec).execLog ((cl.take k).map LogEntry.cmd)
private def phaseAt (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (cl : CLog ClientId Cmd) (t kW kR : ℕ) (cid : ClientId) :
    ProcHistPhase (RaftClientOp Cmd) (RaftClientResp State Output) :=
  match (traceState spec tr t).clients cid with
  | .idle _ => .idle
  | .pendingWrite seq cmd =>
    match (execAt spec cl kW).2 cid with
    | some (lastSeq, out) =>
      if seq = lastSeq then .linearized (.writeResp out) else .pending (.write cmd)
    | none => .pending (.write cmd)
  | .pendingRead seq =>
    match readCutOf spec tr cid seq with
    | some cut =>
      if cut ≤ kR then .linearized (.readResp (execAt spec cl cut).1) else .pending .read
    | none => .pending .read
private abbrev SimAt (spec : SMRSpec State Cmd Output) (tr : List (HAct P ClientId Cmd))
    (cl : CLog ClientId Cmd) (t kW kR : ℕ) : Prop :=
  LinearizationSim (raftSeqStep spec) spec.init
    (traceState spec tr t).history (execAt spec cl kW).1 (phaseAt spec tr cl t kW kR)

section TraceLemmas

variable {spec : SMRSpec State Cmd Output}
  {s : RaftHistState P ClientId State Cmd Output} {tr : List (RaftHistAction P ClientId Cmd)}

private lemma hist_mTr_foldl_eq {s₀ : RaftHistState P ClientId State Cmd Output}
    (hm : (raftHistLts spec).MTr s₀ tr s) : s = tr.foldl (raftHistStep spec) s₀ := by
  induction hm with
  | refl => rfl
  | stepL htr _ ih => exact ih.trans (by rw [List.foldl_cons, htr.2])
private lemma trace_slice_mTr (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (raftHistLts spec).MTr (raftHistInitState spec) (tr.take t₁) (traceState spec tr t₁) ∧
    (raftHistLts spec).MTr (traceState spec tr t₁) ((tr.drop t₁).take (t₂ - t₁))
      (traceState spec tr t₂) := by
  obtain ⟨s₂, hm₂, _⟩ := (List.take_append_drop t₂ tr ▸ hm).split
  obtain ⟨s₁, hm₁, hm₁₂⟩ := (List.take_append_drop t₁ (tr.take t₂) ▸ hm₂).split
  rw [List.take_take, Nat.min_eq_left hle] at hm₁
  rw [List.drop_take] at hm₁₂
  have hs₁ : s₁ = traceState spec tr t₁ := hist_mTr_foldl_eq hm₁
  have hs₂ : s₂ = traceState spec tr t₂ := hist_mTr_foldl_eq hm₂
  exact ⟨hs₁ ▸ hm₁, hs₁ ▸ hs₂ ▸ hm₁₂⟩
private lemma trace_step_tr (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    {t : ℕ} (ht : t < tr.length) :
    (raftHistLts spec).Tr (traceState spec tr t) tr[t] (traceState spec tr (t + 1)) := by
  obtain ⟨_, hmid⟩ := trace_slice_mTr hm (Nat.le_succ t)
  rw [show (tr.drop t).take (t + 1 - t) = [tr[t]] by
    rw [Nat.add_sub_cancel_left]
    simp [List.take_one, List.getElem?_eq_getElem ht]] at hmid
  exact match hmid with | .stepL htr .refl => htr
private lemma maxCommit_mono {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    maxCommit spec tr t₁ ≤ maxCommit spec tr t₂ := by
  induction t₂ with
  | zero => exact (Nat.eq_zero_of_le_zero hle) ▸ le_rfl
  | succ k ih =>
    exact (eq_or_lt_of_le hle).elim (fun h => h ▸ le_rfl) fun hlt =>
      le_trans (ih (Nat.le_of_lt_succ hlt)) (le_max_left _ _)
private lemma commitIndex_le_maxCommit {t' t : ℕ} (hle : t' ≤ t) (p : P) :
    ((traceState spec tr t').sm.raft.servers p).commitIndex ≤ maxCommit spec tr t := by
  refine le_trans ?_ (maxCommit_mono hle)
  cases t' with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact le_trans (Finset.le_sup (f := fun q : P =>
      ((traceState spec tr (k + 1)).sm.raft.servers q).commitIndex) (Finset.mem_univ p))
      (le_max_right _ _)
private lemma maxCommit_witness (spec : SMRSpec State Cmd Output)
    (tr : List (HAct P ClientId Cmd)) :
    ∀ t, maxCommit spec tr t = 0 ∨ ∃ t' ≤ t, ∃ p : P,
      ((traceState spec tr t').sm.raft.servers p).commitIndex = maxCommit spec tr t
  | 0 => Or.inl rfl
  | t + 1 => by
    dsimp only [maxCommit]
    rcases le_total (stateMaxCommit (traceState spec tr (t + 1))) (maxCommit spec tr t) with h | h
    · rw [max_eq_left h]
      exact (maxCommit_witness spec tr t).imp id fun ⟨t', ht', p, hp⟩ => ⟨t', by omega, p, hp⟩
    · rw [max_eq_right h]
      by_cases hne : (Finset.univ : Finset P).Nonempty
      · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne
          (fun q : P => ((traceState spec tr (t + 1)).sm.raft.servers q).commitIndex)
        exact Or.inr ⟨t + 1, le_rfl, p, hp.symm⟩
      · exact Or.inl (by simp [stateMaxCommit, Finset.not_nonempty_iff_eq_empty.mp hne])
private lemma exists_commitLog (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) :
    ∃ cl, CommitAgree spec tr cl := by
  rcases maxCommit_witness spec tr tr.length with h0 | ⟨t0, ht0, p0, hp0⟩
  · exact ⟨[], h0.symm, fun t ht p => by
      simp [Nat.eq_zero_of_le_zero (h0 ▸ commitIndex_le_maxCommit ht p)]⟩
  · have hr_t0 := raftHist_sm_reachable ⟨_, (trace_slice_mTr hm ht0).1⟩
    refine ⟨((traceState spec tr t0).sm.raft.servers p0).log.take (maxCommit spec tr tr.length),
      by rw [List.length_take, Nat.min_eq_left
        (hp0 ▸ raft_commitIndex_le_log_length (raftSM_raft_reachable hr_t0) p0)], fun t ht p => ?_⟩
    have hle := commitIndex_le_maxCommit (spec := spec) (tr := tr) ht p
    rw [List.take_take, Nat.min_eq_left hle]
    exact (le_total t t0).elim
      (fun h1 => raftSM_commitPrefix_eq (raftHist_sm_reachable ⟨_, (trace_slice_mTr hm h1).1⟩)
        (raftHist_mTr_sm (trace_slice_mTr hm h1).2) p p0 le_rfl (hp0 ▸ hle))
      fun h1 => (raftSM_commitPrefix_eq hr_t0
        (raftHist_mTr_sm (trace_slice_mTr hm h1).2) p0 p (hp0 ▸ hle) le_rfl).symm

private lemma clients_step_cases (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    (cid : ClientId) {t : ℕ} (ht : t < tr.length) :
    (traceState spec tr (t + 1)).clients cid = (traceState spec tr t).clients cid ∨
    (∃ n, (traceState spec tr t).clients cid = .idle n ∧
      ((traceState spec tr (t + 1)).clients cid).seq = n ∧
      ∀ m, (traceState spec tr (t + 1)).clients cid ≠ .idle m) ∨
    (∃ n, ((traceState spec tr t).clients cid).seq = n ∧
      (traceState spec tr (t + 1)).clients cid = .idle (n + 1) ∧
      ∀ s0 cmd, (traceState spec tr t).clients cid = .pendingWrite s0 cmd →
        ∃ p out, (traceState spec tr t).sm.sessions p cid = some (s0, out)) := by
  obtain ⟨hen, heq⟩ := trace_step_tr hm ht
  cases ha : tr[t] with
  | invokeWrite cid' _ | invokeRead cid' =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid' <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    exact (eq_or_ne cid cid').elim
      (fun h => h ▸ Or.inr (Or.inl ⟨_, hc, by simp [heq, ClientPhase.seq],
        fun m hm => by simp [heq] at hm⟩))
      fun hne => Or.inl (by simp [heq, Function.update_of_ne hne])
  | returnWrite p cid' =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid' <;>
      cases hs : (traceState spec tr t).sm.sessions p cid' <;>
      simp only [raftHistEnabledCore, raftHistStep, hc, hs] at hen heq
    rename_i s0 _ val
    rcases val with ⟨ls, out⟩
    subst hen
    exact (eq_or_ne cid cid').elim
      (fun h => h ▸ Or.inr (Or.inr ⟨s0, by simp [hc, ClientPhase.seq], by simp [heq],
        fun s1 cmd hpw => ⟨p, out, (ClientPhase.pendingWrite.inj (hc.symm.trans hpw)).1 ▸ hs⟩⟩))
      fun hne => Or.inl (by simp [heq, Function.update_of_ne hne])
  | returnRead p cid' =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid' <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    rename_i s0
    exact (eq_or_ne cid cid').elim
      (fun h => h ▸ Or.inr (Or.inr ⟨s0, by simp [hc, ClientPhase.seq], by simp [heq],
        fun _ _ hpw => absurd (hc.symm.trans hpw) (by simp)⟩))
      fun hne => Or.inl (by simp [heq, Function.update_of_ne hne])
  | submitWrite _ cid' | startRead _ cid' =>
    exact Or.inl (by
      rw [heq, ha, raftHistStep]
      cases (traceState spec tr t).clients cid' <;> rfl)
  | internal _ => exact Or.inl (by rw [heq, ha, raftHistStep])
private lemma trace_clients_mono (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    (cid : ClientId) :
    ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ tr.length →
      ((traceState spec tr t₁).clients cid).seq ≤ ((traceState spec tr t₂).clients cid).seq ∧
      (∀ n, (traceState spec tr t₂).clients cid = .idle n →
        ((traceState spec tr t₁).clients cid).seq < n ∨
        (traceState spec tr t₁).clients cid = .idle n) ∧
      (∀ seq cmd, (traceState spec tr t₁).clients cid = .pendingWrite seq cmd →
        (traceState spec tr t₂).clients cid = .pendingWrite seq cmd ∨
        ∃ t' < t₂, ∃ p' out', (traceState spec tr t').sm.sessions p' cid = some (seq, out'))
  | t₁, 0, hle, _ =>
    (Nat.eq_zero_of_le_zero hle) ▸ ⟨le_rfl, fun _ h => Or.inr h, fun _ _ h => Or.inl h⟩
  | t₁, k + 1, hle, h2 => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_rfl, fun _ h => Or.inr h, fun _ _ h => Or.inl h⟩
    · obtain ⟨hs1, hi1, hp1⟩ := trace_clients_mono hm cid t₁ k (by omega) (by omega)
      rcases clients_step_cases hm cid h2 with heq | ⟨n, h0, hsq, hni⟩ | ⟨n, hsq, h1, hret⟩
      · exact ⟨heq.symm ▸ hs1, fun m hm => hi1 m (heq ▸ hm), fun seq cmd hpw =>
          (hp1 seq cmd hpw).imp (heq.trans ·) fun ⟨t', ht', x⟩ => ⟨t', Nat.lt_succ_of_lt ht', x⟩⟩
      · exact ⟨hsq.symm ▸ (by simpa [h0, ClientPhase.seq] using hs1),
          fun m hm => absurd hm (hni m), fun seq cmd hpw => (hp1 seq cmd hpw).elim
            (fun h => absurd (h0.symm.trans h) (by simp))
            fun ⟨t', ht', x⟩ => Or.inr ⟨t', Nat.lt_succ_of_lt ht', x⟩⟩
      · have hle_n : ((traceState spec tr t₁).clients cid).seq ≤ n := hsq ▸ hs1
        exact ⟨h1 ▸ Nat.le_succ_of_le hle_n,
          fun m hm => Or.inl (ClientPhase.idle.inj (h1.symm.trans hm) ▸ Nat.lt_succ_of_le hle_n),
          fun seq cmd hpw => (hp1 seq cmd hpw).elim
            (fun h => (hret seq cmd h).elim fun p hp =>
              hp.elim fun out hses => Or.inr ⟨k, Nat.lt_succ_self k, p, out, hses⟩)
            fun ⟨t', ht', x⟩ => Or.inr ⟨t', Nat.lt_succ_of_lt ht', x⟩⟩
private lemma entriesSat_raftStep {V : Type*} [DecidableEq V] {r : RaftState P V}
    {Q : LogEntry V → Prop} {ra : RaftAction P V} (hsat : EntriesSat r Q) (hen : raftEnabled r ra)
    (hnew : ∀ q c, ra = .clientRequest q c → Q ⟨(r.servers q).currentTerm, c⟩) :
    EntriesSat (raftStep r ra) Q := by
  let sh : RaftShadow P V := { shadowInit with state := r }
  have hsim := mTr_sim_shadow (LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl) sh Finset.Subset.rfl rfl
  refine ⟨fun p e he => ?_, fun tm l d pi pt es lc hm e he => ?_⟩
  · rw [hsim.servers_eq] at he
    dsimp only [List.foldl] at he
    rcases shadowStep_log_eq_or sh ra p with h | ⟨c, rfl, h⟩ | ⟨_, _, pi, _, es, _, rfl, _, _, _, h⟩
    · exact hsat.1 p e (h ▸ he)
    · simp only [h, List.mem_append, List.mem_singleton] at he
      exact he.elim (hsat.1 p e) fun h' => h' ▸ hnew p c rfl
    · simp only [h, mergeLog, List.mem_append] at he
      exact he.elim (fun h1 => hsat.1 p e (List.mem_of_mem_take h1)) fun h2 =>
        (mem_mergeSuffix h2).elim (fun h' => hsat.1 p e (List.mem_of_mem_drop h'))
          (hsat.2 _ _ _ _ _ _ _ hen.2 e)
  · rcases shadowStep_mem_appendEntries (hsim.msgs_sub hm) with hold | ⟨_, rfl, _, _, _, rfl, _⟩
    · exact hsat.2 tm l d pi pt es lc hold e he
    · exact hsat.1 l e (List.mem_of_mem_drop (List.mem_of_mem_take he))
private lemma trCmdOrigin_lift (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    {k : ℕ} (hk : k < tr.length) {c : RaftClientCmd ClientId Cmd} (ho : TrCmdOrigin spec tr k c) :
    TrCmdOrigin spec tr (k + 1) c := fun cid seq cmd hcmd => by
  have hseq := (trace_clients_mono hm cid k (k + 1) (Nat.le_succ k) hk).1
  rcases ho cid seq cmd hcmd with ⟨hlt, t', ht', p', out', hs'⟩ | hpw0
  · exact Or.inl ⟨lt_of_lt_of_le hlt hseq, t', Nat.lt_succ_of_lt ht', p', out', hs'⟩
  · rcases clients_step_cases hm cid hk with heq | ⟨_, h0, _⟩ | ⟨n, hsq, h1, hret⟩
    · exact Or.inr (heq.trans hpw0)
    · exact absurd (hpw0.symm.trans h0) (by simp)
    · obtain ⟨p', out', hses⟩ := hret seq cmd hpw0
      exact Or.inl ⟨by simp [h1, ClientPhase.seq, ← hsq, hpw0],
        k, Nat.lt_succ_self k, p', out', hses⟩
omit [Fintype P] in
private lemma raftHistStep_raft_eq_of_ne {st : HState P ClientId State Cmd Output}
    {act : HAct P ClientId Cmd}
    (h1 : ∀ p cid, act ≠ .submitWrite p cid) (h2 : ∀ ra, act ≠ .internal (.raft ra)) :
    (raftHistStep spec st act).sm.raft = st.sm.raft := by
  cases act with
  | submitWrite p cid => exact (h1 p cid rfl).elim
  | internal a =>
    cases a with
    | raft ra => exact (h2 ra rfl).elim
    | _ => simp [raftHistStep, raftSMStep_applyNext_raft, raftSMStep_startRead_raft,
        raftSMStep_confirmReadHeartbeat_raft, raftSMStep_completeRead_raft]
  | invokeWrite cid _ | invokeRead cid | startRead _ cid | returnRead _ cid =>
    dsimp only [raftHistStep]
    cases st.clients cid <;> simp [raftSMStep_startRead_raft, raftSMStep_completeRead_raft]
  | returnWrite p cid =>
    dsimp only [raftHistStep]
    cases st.clients cid <;> cases st.sm.sessions p cid <;> rfl
private lemma trace_origin_bound (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) :
    ∀ t ≤ tr.length,
      EntriesSat (traceState spec tr t).sm.raft fun e => TrCmdOrigin spec tr t e.cmd
  | 0, _ => ⟨fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | k + 1, hk => by
    have hsat := trace_origin_bound hm k (by omega)
    have hlift : EntriesSat (traceState spec tr k).sm.raft
        fun e => TrCmdOrigin spec tr (k + 1) e.cmd :=
      ⟨fun p e he => trCmdOrigin_lift hm hk (hsat.1 p e he),
       fun tm l d pi pt es lc hms e he =>
         trCmdOrigin_lift hm hk (hsat.2 tm l d pi pt es lc hms e he)⟩
    obtain ⟨hen, heq⟩ := trace_step_tr hm hk
    cases ha : tr[k] with
    | submitWrite p cid =>
      rw [ha] at hen heq
      cases hc : (traceState spec tr k).clients cid <;>
        simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
      rw [heq, raftSMStep_raft_field]
      refine entriesSat_raftStep hlift hen fun q c hrc _ _ _ hEq => ?_
      cases hrc
      cases hEq
      exact Or.inr (heq ▸ hc)
    | internal a =>
      rw [ha] at hen heq
      cases a with
      | raft ra =>
        rw [heq, raftHistStep, raftSMStep_raft_field]
        refine entriesSat_raftStep hlift hen.2 fun q c hrc _ _ _ hEq => ?_
        cases hrc
        cases hEq
        cases hen.1
      | applyNext _ | startRead _ _ _ | confirmReadHeartbeat _ _ _ | completeRead _ _ _ =>
        rw [heq, raftHistStep_raft_eq_of_ne (by simp) (by simp)]
        exact hlift
    | invokeWrite _ _ | invokeRead _ | returnWrite _ _ | startRead _ _ | returnRead _ _ =>
      rw [heq, ha, raftHistStep_raft_eq_of_ne (by simp) (by simp)]
      exact hlift
private lemma readTickets_histStep_cases {st st' : HState P ClientId State Cmd Output}
    {act : HAct P ClientId Cmd} (htr : (raftHistLts spec).Tr st act st')
    {L : P} {cid : ClientId} {rt : ReadTicket P} (hrt : st'.sm.readTickets L cid = some rt) :
    st'.clients cid = .pendingRead rt.reqId ∨
    ∃ rt0, st.sm.readTickets L cid = some rt0 ∧ rt.reqId = rt0.reqId := by
  obtain ⟨hen, rfl⟩ := htr
  cases act with
  | invokeWrite cid' _ | invokeRead cid' | submitWrite _ cid' =>
    cases hc : st.clients cid' <;> simp only [raftHistEnabledCore, raftHistStep, hc] at hen hrt
    exact Or.inr ⟨rt, hrt, rfl⟩
  | returnWrite p cid' =>
    cases hc : st.clients cid' <;> cases hs : st.sm.sessions p cid' <;>
      simp only [raftHistEnabledCore, raftHistStep, hc, hs] at hen hrt
    exact Or.inr ⟨rt, hrt, rfl⟩
  | startRead p cid' =>
    cases hc : st.clients cid' <;> simp only [raftHistEnabledCore, raftHistStep, hc] at hen hrt ⊢
    rcases raftSMStep_readTickets_some spec st.sm hrt with h0 | ⟨_, h, rfl⟩ | ⟨_, _, h, _, _⟩
    · exact Or.inr ⟨rt, h0, rfl⟩
    · exact Or.inl
        ((RaftSMAction.startRead.inj h).2.1 ▸ (RaftSMAction.startRead.inj h).2.2 ▸ hc)
    · cases h
  | returnRead p cid' =>
    cases hc : st.clients cid' <;> simp only [raftHistEnabledCore, raftHistStep, hc] at hen hrt
    rcases raftSMStep_readTickets_some spec st.sm hrt with h0 | ⟨_, h, _⟩ | ⟨_, _, h, _, _⟩
    · exact Or.inr ⟨rt, h0, rfl⟩
    · cases h
    · cases h
  | internal _ =>
    rcases raftSMStep_readTickets_some spec st.sm hrt with h0 | ⟨_, h, _⟩ | ⟨_, rt0, _, h0, rfl⟩
    · exact Or.inr ⟨rt, h0, rfl⟩
    · exact absurd hen.1 (by simp [h, RaftSMAction.IsInternal])
    · exact Or.inr ⟨rt0, h0, rfl⟩

private lemma trace_ticket_bound (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) :
    ∀ t ≤ tr.length, ∀ L cid rt, (traceState spec tr t).sm.readTickets L cid = some rt →
      rt.reqId < ((traceState spec tr t).clients cid).seq ∨
      (traceState spec tr t).clients cid = .pendingRead rt.reqId
  | 0, _, _, _, _, h => by cases h
  | k + 1, hk, L, cid, rt, hrt => by
    rcases readTickets_histStep_cases (trace_step_tr hm hk) hrt with hpr | ⟨rt0, h0, hreq⟩
    · exact Or.inr hpr
    · rw [hreq]
      rcases trace_ticket_bound hm k (by omega) L cid rt0 h0 with hlt | hpr0
      · exact Or.inl (lt_of_lt_of_le hlt (trace_clients_mono hm cid k (k + 1) (Nat.le_succ k) hk).1)
      · rcases clients_step_cases hm cid hk with heq | ⟨_, h1, _⟩ | ⟨_, hsq, h2, _⟩
        · exact Or.inr (heq.trans hpr0)
        · exact absurd (hpr0.symm.trans h1) (by simp)
        · exact Or.inl (by simp [h2, ClientPhase.seq, ← hsq, hpr0])
omit [Fintype P] in
private lemma clients_eq_of_actionClient?_ne (st : HState P ClientId State Cmd Output)
    (act : HAct P ClientId Cmd) (cid : ClientId) (hne : actionClient? act ≠ some cid) :
    (raftHistStep spec st act).clients cid = st.clients cid := by
  cases act with
  | invokeWrite cid' _ | invokeRead cid' | returnRead _ cid' =>
    have hcc : cid ≠ cid' := fun h => hne (h ▸ rfl)
    dsimp only [raftHistStep]
    cases st.clients cid' <;> simp [Function.update_of_ne hcc]
  | returnWrite p cid' =>
    have hcc : cid ≠ cid' := fun h => hne (h ▸ rfl)
    dsimp only [raftHistStep]
    cases st.clients cid' <;> cases st.sm.sessions p cid' <;> simp [Function.update_of_ne hcc]
  | submitWrite _ cid' | startRead _ cid' =>
    dsimp only [raftHistStep]
    cases st.clients cid' <;> rfl
  | internal _ => rfl
private lemma mem_traceClients_of_ne_idle0
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) :
    ∀ t ≤ tr.length, ∀ cid, (traceState spec tr t).clients cid ≠ .idle 0 →
      cid ∈ (tr.filterMap actionClient?).dedup
  | 0, _, _, h => absurd rfl h
  | k + 1, hk, cid, hne => by
    by_cases hprev : (traceState spec tr k).clients cid = .idle 0
    · have hac : actionClient? tr[k] = some cid := by
        by_contra hne_ac
        exact hne (by rw [(trace_step_tr hm hk).2,
          clients_eq_of_actionClient?_ne (spec := spec) _ _ cid hne_ac, hprev])
      exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨tr[k], List.getElem_mem hk, hac⟩)
    · exact mem_traceClients_of_ne_idle0 hm k (by omega) cid hprev
omit [Fintype P] in
private lemma returnReadCutAt_unpack {cid : ClientId} {seq t w : ℕ} (ht : t < tr.length)
    (hw : returnReadCutAt spec tr cid seq t = some w) :
    ∃ p, tr[t] = .returnRead p cid ∧ (traceState spec tr t).clients cid = .pendingRead seq ∧
      (traceState spec tr t).sm.lastApplied p = w := by
  unfold returnReadCutAt at hw
  rw [List.getElem?_eq_getElem ht] at hw
  cases htr : tr[t] with
  | returnRead p cid' =>
    cases hc : (traceState spec tr t).clients cid with
    | pendingRead seq' =>
      simp only [htr, hc] at hw
      split_ifs at hw with h
      exact ⟨p, h.1 ▸ rfl, h.2 ▸ rfl, Option.some.inj hw⟩
    | _ => simp [htr, hc] at hw
  | _ => simp [htr] at hw
private lemma returnReadCutAt_unique (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    (cid : ClientId) (seq : ℕ) {t₁ t₂ u v : ℕ} (ht₁ : t₁ < tr.length) (ht₂ : t₂ < tr.length)
    (h1 : returnReadCutAt spec tr cid seq t₁ = some u)
    (h2 : returnReadCutAt spec tr cid seq t₂ = some v) : t₁ = t₂ := by
  obtain ⟨p1, htr1, hc1, _⟩ := returnReadCutAt_unpack ht₁ h1
  obtain ⟨p2, htr2, hc2, _⟩ := returnReadCutAt_unpack ht₂ h2
  have hlt : ∀ {a b} (hab : a < b) (hb : b < tr.length) (p : P),
      tr[a]'(lt_trans hab hb) = .returnRead p cid →
      (traceState spec tr a).clients cid = .pendingRead seq →
      (traceState spec tr b).clients cid = .pendingRead seq → False :=
    fun hab hb p htra hca hcb => by
    have hmono := (trace_clients_mono hm cid _ _ hab (le_of_lt hb)).1
    rw [(trace_step_tr hm (lt_trans hab hb)).2, htra, raftHistStep, hca, hcb] at hmono
    exact Nat.not_succ_le_self _ (by simpa [ClientPhase.seq, Function.update_self] using hmono)
  exact (lt_trichotomy t₁ t₂).elim (fun h => (hlt h ht₂ p1 htr1 hc1 hc2).elim)
    fun h => h.elim id fun h => (hlt h ht₁ p2 htr2 hc2 hc1).elim

private lemma readCutOf_ge_maxCommit (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    {t : ℕ} (ht : t < tr.length) {cid : ClientId} {seq cut : ℕ}
    (hidle : (traceState spec tr t).clients cid = .idle seq)
    (hcut : readCutOf spec tr cid seq = some cut) : maxCommit spec tr t ≤ cut := by
  obtain ⟨_, t_ret, _, hsp, hret, _⟩ := List.findSome?_eq_some_iff.mp hcut
  have ht_ret : t_ret < tr.length :=
    List.mem_range.mp (hsp ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨p, htr_eq, hc_ret, hcut_eq⟩ := returnReadCutAt_unpack ht_ret hret
  have ht_lt : t < t_ret := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
    · exact absurd (hidle.symm.trans hc_ret) (by simp)
    · have hmono := (trace_clients_mono hm cid (t_ret + 1) t hlt (le_of_lt ht)).1
      rw [(trace_step_tr hm ht_ret).2, htr_eq, raftHistStep, hc_ret, hidle] at hmono
      exact Nat.not_succ_le_self _ (by simpa [ClientPhase.seq, Function.update_self] using hmono)
  rcases maxCommit_witness spec tr t with h0 | ⟨t_w, htw_le, w_p, hw_p⟩
  · exact h0 ▸ Nat.zero_le _
  · have hen_ret := (trace_step_tr hm ht_ret).1
    rw [htr_eq] at hen_ret
    simp only [raftHistEnabledCore, hc_ret] at hen_ret
    cases hrt : (traceState spec tr t_ret).sm.readTickets p cid with
    | none => simp [raftSMEnabledCore, hrt] at hen_ret
    | some rt =>
      simp only [raftSMEnabledCore, hrt, true_implies] at hen_ret
      obtain ⟨hreq, _, _, hri_le, hmaj⟩ := hen_ret
      obtain ⟨hm_tw, hm_tw_ret⟩ := trace_slice_mTr hm (le_trans htw_le (le_of_lt ht_lt))
      have hcm := trace_clients_mono hm cid t_w t htw_le (le_of_lt ht)
      have hri := raftSM_readIndex_ge_prior_commit (raftHist_mTr_sm hm_tw)
        (raftHist_mTr_sm hm_tw_ret) w_p
        (fun rt₁ h1 => (trace_ticket_bound hm t_w
            (le_trans htw_le (le_of_lt ht)) p cid rt₁ h1).elim
          (fun hlt1 => ne_of_lt (hreq.symm ▸ lt_of_lt_of_le hlt1
            (by simpa [hidle, ClientPhase.seq] using hcm.1))) fun hpr1 =>
          (hcm.2.1 seq hidle).elim
            (fun h => ne_of_lt (hreq.symm ▸ (by simpa [hpr1, ClientPhase.seq] using h : _ < seq)))
            fun hid' => absurd (hpr1.symm.trans hid') (by simp)) hrt hmaj
      omega

omit [DecidableEq Cmd] in
private lemma execAt_split (cl : CLog ClientId Cmd) {a b : ℕ} (hab : a ≤ b) :
    execAt spec cl b =
      (dedupSMRSpec spec).execLogFrom (execAt spec cl a)
        (((cl.take b).drop a).map LogEntry.cmd) := by
  have h1 : cl.take a ++ (cl.take b).drop a = cl.take b := by
    simpa [List.take_take, Nat.min_eq_left hab] using List.take_append_drop a (cl.take b)
  unfold execAt
  conv_lhs => rw [← h1]
  rw [List.map_append, SMRSpec.execLog, SMRSpec.execLogFrom_append]
  rfl
private lemma execAt_of_applied {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t : ℕ} (ht : t ≤ tr.length) (p : P) :
    (traceState spec tr t).sm.lastApplied p ≤ maxCommit spec tr t ∧
    execAt spec cl ((traceState spec tr t).sm.lastApplied p) =
      ((traceState spec tr t).sm.smState p, (traceState spec tr t).sm.sessions p) := by
  have hr_t := raftHist_sm_reachable ⟨_, (trace_slice_mTr hm ht).1⟩
  have hla := raftSM_lastApplied_le_commitIndex hr_t p
  have htake : ((traceState spec tr t).sm.raft.servers p).log.take
      ((traceState spec tr t).sm.lastApplied p) =
      cl.take ((traceState spec tr t).sm.lastApplied p) := by
    simpa [List.take_take, Nat.min_eq_left hla]
      using congrArg (List.take ((traceState spec tr t).sm.lastApplied p)) (hcl.2 t ht p)
  refine ⟨le_trans hla (commitIndex_le_maxCommit le_rfl p), ?_⟩
  unfold execAt
  rw [← htake, ← appliedCmdLog, ← raftSM_state_sessions_eq_execLog hr_t p]
private lemma mem_cl_take_origin {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t : ℕ} (ht : t ≤ tr.length) {e : LogEntry (RaftClientCmd ClientId Cmd)}
    (he : e ∈ cl.take (maxCommit spec tr t)) : ∃ t_w ≤ t, TrCmdOrigin spec tr t_w e.cmd := by
  rcases maxCommit_witness spec tr t with h0 | ⟨t_w, htw_le, w_p, hw_p⟩
  · exact absurd (h0 ▸ he) (by simp)
  · rw [← hw_p, ← hcl.2 t_w (le_trans htw_le ht) w_p] at he
    exact ⟨t_w, htw_le, (trace_origin_bound hm t_w (le_trans htw_le ht)).1 w_p e
      (List.mem_of_mem_take he)⟩

private lemma fresh_entry_is_pendingWrite {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t j : ℕ} (ht : t < tr.length) (hj_lo : maxCommit spec tr t ≤ j)
    (hj_hi : j < maxCommit spec tr (t + 1)) {cid : ClientId} {seq : ℕ} {cmd : Cmd}
    (hcmd : (cl[j]'(lt_of_lt_of_le hj_hi
      (hcl.1 ▸ maxCommit_mono (Nat.succ_le_of_lt ht)))).cmd = .clientOp cid seq cmd)
    (hfr : ∀ prev, (execAt spec cl j).2 cid = some prev → prev.1 < seq) :
    (traceState spec tr (t + 1)).clients cid = .pendingWrite seq cmd := by
  have hj_lt : j < (cl.take (maxCommit spec tr (t + 1))).length :=
    (List.length_take ..).symm ▸
      (Nat.min_eq_left (hcl.1 ▸ maxCommit_mono (Nat.succ_le_of_lt ht))).symm ▸ hj_hi
  obtain ⟨t_w, htw_le, horig⟩ := mem_cl_take_origin hm hcl ht
    (List.getElem_take (i := j) (h := hj_lt) ▸ List.getElem_mem hj_lt)
  have hnot_ret : ∀ t' ≤ t, ∀ p' out',
      (traceState spec tr t').sm.sessions p' cid ≠ some (seq, out') := fun t' ht' p' out' hs' => by
    obtain ⟨hla_mc, hex_la⟩ := execAt_of_applied hm hcl (le_trans ht' (le_of_lt ht)) p'
    have hfr' := hfr
    rw [execAt_split cl (le_trans hla_mc (le_trans (maxCommit_mono ht') hj_lo))] at hfr'
    obtain ⟨n', out'', h2, hord⟩ := dedupSMRSpec_execLogFrom_mono spec _ _ cid seq out'
      ((congrFun (congrArg Prod.snd hex_la) cid).trans hs')
    exact Nat.not_lt_of_ge (hord.elim Nat.le_of_lt (·.1 ▸ le_rfl)) (hfr' (n', out'') h2)
  rcases horig cid seq cmd hcmd with ⟨_, t', ht', p', out', hs'⟩ | hpw_tw
  · exact (hnot_ret t' (by omega) p' out' hs').elim
  · exact ((trace_clients_mono hm cid t_w (t + 1) htw_le ht).2.2 seq cmd hpw_tw).elim id
      fun ⟨t', ht', p', out', hs'⟩ => (hnot_ret t' (by omega) p' out' hs').elim
private lemma advance_write_one {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t j : ℕ} (ht : t < tr.length) (hj_lo : maxCommit spec tr t ≤ j)
    (hj_hi : j < maxCommit spec tr (t + 1)) (hsim : SimAt spec tr cl (t + 1) j j) :
    SimAt spec tr cl (t + 1) (j + 1) j := by
  have hj_cl : j < cl.length :=
    lt_of_lt_of_le hj_hi (hcl.1 ▸ maxCommit_mono (Nat.succ_le_of_lt ht))
  have hexec_succ : execAt spec cl (j + 1) = (dedupStep spec (execAt spec cl j) cl[j].cmd).1 := by
    unfold execAt
    rw [List.take_succ_eq_append_getElem hj_cl, List.map_append, List.map_singleton,
      SMRSpec.execLog, SMRSpec.execLogFrom_append]
    rfl
  have hnoop : execAt spec cl (j + 1) = execAt spec cl j → SimAt spec tr cl (t + 1) (j + 1) j :=
    fun heq => hsim.congr (congrArg Prod.fst heq.symm) fun c => by
      dsimp only [phaseAt]
      cases (traceState spec tr (t + 1)).clients c <;> simp [heq]
  cases hcmd : cl[j].cmd with
  | noop => exact hnoop (by rw [hexec_succ, hcmd, dedupStep_noop])
  | clientOp cid seq cmd =>
    by_cases hfr : ∀ prev, (execAt spec cl j).2 cid = some prev → prev.1 < seq
    · have hexec_eq : execAt spec cl (j + 1) = ((spec.step (execAt spec cl j).1 cmd).1,
          Function.update (execAt spec cl j).2 cid
            (some (seq, (spec.step (execAt spec cl j).1 cmd).2))) := by
        rw [hexec_succ, hcmd]
        rcases hcur : execAt spec cl j with ⟨sv, sess⟩
        cases hsc : sess cid with
        | none => simp [dedupStep_clientOp_none spec hsc]
        | some p => simp [dedupStep_clientOp_fresh spec hsc (hfr p (by simp [hcur, hsc]))]
      have hpw_cid := fresh_entry_is_pendingWrite hm hcl ht hj_lo hj_hi hcmd hfr
      have hph_pend : phaseAt spec tr cl (t + 1) j j cid = .pending (.write cmd) := by
        simp only [phaseAt, hpw_cid]
        cases hsc : (execAt spec cl j).2 cid with
        | none => rfl | some p => simp [Nat.ne_of_gt (hfr p hsc)]
      refine (hsim.linearize hph_pend (raftSeqStep_write spec (execAt spec cl j).1 cmd)).congr
        (congrArg Prod.fst hexec_eq.symm) fun q => ?_
      rcases eq_or_ne q cid with rfl | hne
      · simp [phaseAt, hpw_cid, hexec_eq]
      · simp only [Function.update_of_ne hne, phaseAt]
        cases (traceState spec tr (t + 1)).clients q <;> simp [hexec_eq, Function.update_of_ne hne]
    · obtain ⟨p, hp⟩ := not_forall.mp hfr
      obtain ⟨hsc, hle⟩ := not_imp.mp hp
      exact hnoop (by
        rw [hexec_succ, hcmd]
        rcases hcur : execAt spec cl j with ⟨sv, sess⟩
        simp [dedupStep_clientOp_dup spec (hcur ▸ hsc) (Nat.le_of_not_gt hle)])
private lemma advance_reads_one {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) {t j : ℕ} (ht : t < tr.length)
    (hsim : SimAt spec tr cl (t + 1) (j + 1) j) : SimAt spec tr cl (t + 1) (j + 1) (j + 1) := by
  let ready := (tr.filterMap actionClient?).dedup.filter fun c =>
    match (traceState spec tr (t + 1)).clients c with
    | .pendingRead seq => decide (readCutOf spec tr c seq = some (j + 1))
    | _ => false
  have hready : ∀ c ∈ ready, ∃ seq, (traceState spec tr (t + 1)).clients c = .pendingRead seq ∧
      readCutOf spec tr c seq = some (j + 1) := fun c hc => by
    have hp := (List.mem_filter.mp hc).2
    cases hcl_c : (traceState spec tr (t + 1)).clients c with
    | pendingRead seq => exact ⟨seq, rfl, of_decide_eq_true (by simpa [hcl_c] using hp)⟩
    | _ => simp [hcl_c] at hp
  refine (linearize_reads_list spec ready ((List.nodup_dedup _).filter _)
    (fun c hc => (hready c hc).elim fun _ ⟨hcl_c, hrc⟩ => by simp [phaseAt, hcl_c, hrc])
    hsim).congr rfl fun c => ?_
  by_cases hmem : c ∈ ready
  · exact (hready c hmem).elim fun _ ⟨hcl_c, hrc⟩ => by simp [hmem, phaseAt, hcl_c, hrc]
  · simp only [hmem, ↓reduceIte, phaseAt]
    cases hcl_c : (traceState spec tr (t + 1)).clients c with
    | pendingRead seq =>
      dsimp only
      cases hrc : readCutOf spec tr c seq with
      | none => rfl
      | some cut =>
        have hne_cut : cut ≠ j + 1 := fun h => hmem (List.mem_filter.mpr
          ⟨mem_traceClients_of_ne_idle0 hm (t + 1) ht c (by simp [hcl_c]), by simp [hcl_c, hrc, h]⟩)
        by_cases hle : cut ≤ j
        · simp [hle, Nat.le_succ_of_le hle]
        · simp [hle, show ¬ cut ≤ j + 1 by omega]
    | _ => rfl
private lemma advance_commit_range {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t : ℕ} (ht : t < tr.length) :
    ∀ d, maxCommit spec tr t + d ≤ maxCommit spec tr (t + 1) →
      SimAt spec tr cl (t + 1) (maxCommit spec tr t) (maxCommit spec tr t) →
      SimAt spec tr cl (t + 1) (maxCommit spec tr t + d) (maxCommit spec tr t + d)
  | 0, _, hsim => hsim
  | d + 1, hle, hsim => by
    rw [← Nat.add_assoc]
    exact advance_reads_one hm ht (advance_write_one hm hcl ht (Nat.le_add_right _ _) (by omega)
      (advance_commit_range hm hcl ht d (by omega) hsim))
private lemma execAt_lt_of_idle {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t n : ℕ} {cid : ClientId} (ht : t < tr.length)
    (hc : (traceState spec tr t).clients cid = .idle n) :
    ∀ prev, (execAt spec cl (maxCommit spec tr t)).2 cid = some prev → prev.1 < n := by
  refine dedupSMRSpec_execLogFrom_lt spec _ _ cid n (fun _ h => by cases h)
    fun c hm_c seq' cmd' hEq' => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm_c
  obtain ⟨t_w, htw_le, horig⟩ := mem_cl_take_origin hm hcl (le_of_lt ht) he
  have hcm := trace_clients_mono hm cid t_w t htw_le (le_of_lt ht)
  rcases horig cid seq' cmd' hEq' with ⟨hlt', _⟩ | hpw'
  · exact lt_of_lt_of_le hlt' (by simpa [hc, ClientPhase.seq] using hcm.1)
  · exact (hcm.2.1 n hc).elim (fun h => by simpa [hpw', ClientPhase.seq] using h)
      fun hid' => absurd (hpw'.symm.trans hid') (by simp)
private lemma execAt_eq_of_pendingWrite {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t seq : ℕ} {p : P} {cid : ClientId} {cmd : Cmd} {out : Output} (ht : t < tr.length)
    (hc : (traceState spec tr t).clients cid = .pendingWrite seq cmd)
    (hses : (traceState spec tr t).sm.sessions p cid = some (seq, out)) :
    (execAt spec cl (maxCommit spec tr t)).2 cid = some (seq, out) := by
  obtain ⟨hla_mc, hex_la⟩ := execAt_of_applied hm hcl (le_of_lt ht) p
  rw [execAt_split cl hla_mc]
  refine dedupSMRSpec_execLogFrom_const_of_le spec _ _ cid seq out
    ((congrFun (congrArg Prod.snd hex_la) cid).trans hses) fun c hm_c seq' cmd' hEq' => ?_
  obtain ⟨e, he_drop, rfl⟩ := List.mem_map.mp hm_c
  obtain ⟨t_w, htw_le, horig⟩ :=
    mem_cl_take_origin hm hcl (le_of_lt ht) (List.mem_of_mem_drop he_drop)
  have hle : ((traceState spec tr t_w).clients cid).seq ≤ seq := by
    simpa [hc, ClientPhase.seq] using (trace_clients_mono hm cid t_w t htw_le (le_of_lt ht)).1
  exact (horig cid seq' cmd' hEq').elim (fun ⟨hlt', _⟩ => Nat.le_of_lt (lt_of_lt_of_le hlt' hle))
    fun hpw' => by simpa [hpw', ClientPhase.seq] using hle
omit [Fintype P] in
private lemma sim_congr_eq {cl : CLog ClientId Cmd} {t k : ℕ} {cid : ClientId}
    {sm' : RaftSMState P ClientId State Cmd Output} {phNew : ClientPhase Cmd}
    {H : History ClientId (HOp Cmd) (HResp State Output)}
    {phC : ProcHistPhase (RaftClientOp Cmd) (RaftClientResp State Output)}
    (heq : traceState spec tr (t + 1) =
      ⟨sm', Function.update (traceState spec tr t).clients cid phNew, H⟩)
    (hsim : LinearizationSim (raftSeqStep spec) spec.init H (execAt spec cl k).1
      (Function.update (phaseAt spec tr cl t k k) cid phC))
    (hcid : phC = phaseAt spec tr cl (t + 1) k k cid) : SimAt spec tr cl (t + 1) k k := by
  unfold SimAt
  rw [congrArg RaftHistState.history heq]
  refine hsim.congr rfl fun q => ?_
  rcases eq_or_ne q cid with rfl | hne
  · simpa using hcid
  · simp [phaseAt, heq, Function.update_of_ne hne]
private lemma sim_step_invokeRead {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) {t n : ℕ} {cid : ClientId}
    (ht : t < tr.length) (hc : (traceState spec tr t).clients cid = .idle n)
    (heq : traceState spec tr (t + 1) =
      ⟨(traceState spec tr t).sm,
        Function.update (traceState spec tr t).clients cid (.pendingRead n),
        (traceState spec tr t).history ++ [.inv cid () .read]⟩)
    (hsim : SimAt spec tr cl t (maxCommit spec tr t) (maxCommit spec tr t)) :
    SimAt spec tr cl (t + 1) (maxCommit spec tr t) (maxCommit spec tr t) := by
  have hinv := hsim.invoke (p := cid) .read (by simp [phaseAt, hc])
  cases hrc : readCutOf spec tr cid n with
  | none => exact sim_congr_eq heq hinv (by simp [phaseAt, heq, hrc])
  | some cut =>
    exact (eq_or_lt_of_le (readCutOf_ge_maxCommit hm ht hc hrc)).elim
      (fun hEq => sim_congr_eq heq
        (by simpa [Function.update_idem] using
          hinv.linearize (p := cid) (by simp [Function.update_self]) (raftSeqStep_read spec _))
        (by simp [phaseAt, heq, hrc, hEq]))
      fun hLt => sim_congr_eq heq hinv (by simp [phaseAt, heq, hrc, Nat.not_le_of_gt hLt])
private lemma readCutOf_of_returnRead (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s)
    {t seq : ℕ} {p : P} {cid : ClientId} (ht : t < tr.length) (ha : tr[t] = .returnRead p cid)
    (hc : (traceState spec tr t).clients cid = .pendingRead seq) :
    readCutOf spec tr cid seq = some ((traceState spec tr t).sm.lastApplied p) :=
  findSome?_eq_some_of_unique (returnReadCutAt spec tr cid seq) (List.mem_range.mpr ht)
    (by simp [returnReadCutAt, List.getElem?_eq_getElem ht, ha, hc])
    fun _ hx _ hy _ _ hu hv => returnReadCutAt_unique hm cid seq
      (List.mem_range.mp hx) (List.mem_range.mp hy) hu hv
private lemma raftHist_sim_step {cl : CLog ClientId Cmd}
    (hm : (raftHistLts spec).MTr (raftHistInitState spec) tr s) (hcl : CommitAgree spec tr cl)
    {t : ℕ} (ht : t < tr.length)
    (hsim : SimAt spec tr cl t (maxCommit spec tr t) (maxCommit spec tr t)) :
    SimAt spec tr cl (t + 1) (maxCommit spec tr (t + 1)) (maxCommit spec tr (t + 1)) := by
  suffices h0 : SimAt spec tr cl (t + 1) (maxCommit spec tr t) (maxCommit spec tr t) by
    have hadd := Nat.add_sub_of_le (maxCommit_mono (spec := spec) (tr := tr) (Nat.le_succ t))
    simpa [hadd] using advance_commit_range hm hcl ht
      (maxCommit spec tr (t + 1) - maxCommit spec tr t) (le_of_eq hadd) h0
  have hsame : (traceState spec tr (t + 1)).history = (traceState spec tr t).history →
      (traceState spec tr (t + 1)).clients = (traceState spec tr t).clients →
      SimAt spec tr cl (t + 1) (maxCommit spec tr t) (maxCommit spec tr t) := fun hh hc => by
    unfold SimAt
    rw [hh]
    exact hsim.congr rfl fun q => by simp [phaseAt, hc]
  obtain ⟨hen, heq⟩ := trace_step_tr hm ht
  cases ha : tr[t] with
  | invokeWrite cid cmd =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    refine sim_congr_eq heq (hsim.invoke (p := cid) (.write cmd) (by simp [phaseAt, hc])) ?_
    simp only [phaseAt, heq, Function.update_self]
    cases hs : (execAt spec cl (maxCommit spec tr t)).2 cid with
    | none => rfl
    | some p => simp [Nat.ne_of_gt (execAt_lt_of_idle hm hcl ht hc p hs)]
  | invokeRead cid =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    exact sim_step_invokeRead hm ht hc heq hsim
  | returnWrite p cid =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid <;>
      cases hses : (traceState spec tr t).sm.sessions p cid <;>
      simp only [raftHistEnabledCore, raftHistStep, hc, hses] at hen heq
    rename_i seq cmd val
    obtain ⟨lastSeq, out⟩ := val
    subst hen
    exact sim_congr_eq heq (hsim.flush (resp := .writeResp out)
      (by simp [phaseAt, hc, execAt_eq_of_pendingWrite hm hcl ht hc hses])) (by simp [phaseAt, heq])
  | returnRead p cid =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    obtain ⟨hla_mc, hex_la⟩ := execAt_of_applied hm hcl (le_of_lt ht) p
    exact sim_congr_eq heq (hsim.flush (resp := .readResp ((traceState spec tr t).sm.smState p))
      (by simp [phaseAt, hc, readCutOf_of_returnRead hm ht ha hc, hla_mc,
        congrArg Prod.fst hex_la])) (by simp [phaseAt, heq])
  | submitWrite _ cid | startRead _ cid =>
    rw [ha] at hen heq
    cases hc : (traceState spec tr t).clients cid <;>
      simp only [raftHistEnabledCore, raftHistStep, hc] at hen heq
    exact hsame (by rw [heq]) (by rw [heq])
  | internal _ => exact hsame (by rw [heq, ha, raftHistStep]) (by rw [heq, ha, raftHistStep])

end TraceLemmas

/-- **Herlihy-Wing Linearizability of Crash-Recovery Raft Client SMR**:
every reachable history of `raftHistLts spec` (writes, deduplicated retries, volatile restarts,
and ReadIndex reads under the atomic majority heartbeat abstraction) is linearizable for
`raftSeqSpec spec`. -/
theorem raftSM_isLinearizable (spec : SMRSpec State Cmd Output)
    {s : RaftHistState P ClientId State Cmd Output} (hr : RaftHistReachable spec s) :
    IsLinearizable (raftSeqSpec spec) s.history := by
  obtain ⟨tr, hm⟩ := hr
  obtain ⟨cl, hcl⟩ := exists_commitLog hm
  have hsim_all : ∀ t ≤ tr.length,
      SimAt spec tr cl t (maxCommit spec tr t) (maxCommit spec tr t) := by
    intro t
    induction t with
    | zero =>
      exact fun _ => (LinearizationSim.init (raftSeqStep spec) spec.init).congr rfl fun _ => rfl
    | succ k ih => exact fun hk => raftHist_sim_step hm hcl hk (ih (by omega))
  have hs_eq : traceState spec tr tr.length = s := by
    rw [traceState, List.take_length]
    exact (hist_mTr_foldl_eq hm).symm
  have hsim := hsim_all tr.length le_rfl
  unfold SimAt at hsim
  rw [hs_eq] at hsim
  exact hsim.isLinearizable

end LinearizationProof

/-! ### Concrete `Fin 3` witnesses (replay, deduplication, and stale-read counterexample) -/

section ConcreteWitnesses

private def adderSpec : SMRSpec ℕ ℕ ℕ := ⟨0, fun st x => (st + x, st + x)⟩
private def regSpec : SMRSpec ℕ ℕ Unit := ⟨0, fun _ v => (v, ())⟩
private abbrev rAct (a : RaftAction (Fin 3) (RaftClientCmd (Fin 2) ℕ)) :
    RaftHistAction (Fin 3) (Fin 2) ℕ := .internal (.raft a)
private def electTrace (p q : Fin 3) (t li lt : ℕ) : List (RaftHistAction (Fin 3) (Fin 2) ℕ) :=
  [rAct (.startElection p), rAct (.recvRequestVote q t p li lt),
   rAct (.recvRequestVoteReply p t q true), rAct (.becomeLeader p)]
private def checkHistStep {State Cmd Output : Type*}
    (req : Bool) (spec : SMRSpec State Cmd Output) [DecidableEq Cmd]
    (p : Bool × RaftHistState (Fin 3) (Fin 2) State Cmd Output)
    (a : RaftHistAction (Fin 3) (Fin 2) Cmd) :
    Bool × RaftHistState (Fin 3) (Fin 2) State Cmd Output :=
  (p.1 && decide (raftHistEnabledCore req p.2 a), raftHistStep spec p.2 a)
private lemma checkHistStep_false {State Cmd Output : Type*} [DecidableEq Cmd]
    (req : Bool) (spec : SMRSpec State Cmd Output) :
    ∀ (xl : List (RaftHistAction (Fin 3) (Fin 2) Cmd))
      (s : RaftHistState (Fin 3) (Fin 2) State Cmd Output),
      (xl.foldl (checkHistStep req spec) (false, s)).1 = false
  | [], _ => rfl
  | _ :: r, _ => checkHistStep_false req spec r _
private lemma mTr_of_checkHistStep {State Cmd Output : Type*} [DecidableEq Cmd]
    (req : Bool) (spec : SMRSpec State Cmd Output) :
    ∀ (xl : List (RaftHistAction (Fin 3) (Fin 2) Cmd))
      (s : RaftHistState (Fin 3) (Fin 2) State Cmd Output),
      (xl.foldl (checkHistStep req spec) (true, s)).1 = true →
      (raftHistLtsCore req spec).MTr s xl (xl.foldl (raftHistStep spec) s)
  | [], _, _ => LTS.MTr.refl
  | a :: r, s, hv => by
    cases hdec : decide (raftHistEnabledCore req s a)
    · simp [checkHistStep, hdec, checkHistStep_false] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, rfl⟩
        (mTr_of_checkHistStep req spec r (raftHistStep spec s a)
          (by simpa [checkHistStep, hdec] using hv))

/-- Witness (a): crash-restart replay on `Fin 3` using `adderSpec` (`+ 10`). -/
private example :
    ∃ sPre sCrash sReplay : RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ,
      RaftHistReachable adderSpec sPre ∧ (raftHistLts adderSpec).CanReach sPre sCrash ∧
      (raftHistLts adderSpec).CanReach sCrash sReplay ∧
      sPre.sm.lastApplied 0 = 1 ∧ sPre.sm.smState 0 = 10 ∧ sPre.sm.sessions 0 0 = some (0, 10) ∧
      sCrash.sm.lastApplied 0 = 0 ∧ sCrash.sm.smState 0 = 0 ∧ sCrash.sm.sessions 0 0 = none ∧
      sReplay.sm.lastApplied 0 = 1 ∧ sReplay.sm.smState 0 = 10 ∧
      sReplay.sm.sessions 0 0 = some (0, 10) ∧
      IsLinearizable (raftSeqSpec adderSpec) sReplay.history := by
  let tPre := electTrace 0 1 1 0 0 ++
    [.invokeWrite 0 10, .submitWrite 0 0, rAct (.sendAppendEntries 0 1 1),
     rAct (.recvAppendEntries 1 1 0 0 0 [⟨1, .clientOp 0 0 10⟩] 0),
     rAct (.recvAppendEntriesReply 0 1 1 true 1), rAct (.advanceCommitIndex 0 1),
     .internal (.applyNext 0), .returnWrite 0 0]
  let tReplay := electTrace 1 2 2 1 1 ++
    [rAct (.clientRequest 1 .noop), rAct (.sendAppendEntries 1 0 2),
     rAct (.recvAppendEntries 0 2 1 1 1 [⟨2, .noop⟩] 0),
     rAct (.recvAppendEntriesReply 1 2 0 true 2), rAct (.advanceCommitIndex 1 2),
     rAct (.sendAppendEntries 1 0 0), rAct (.recvAppendEntries 0 2 1 2 2 [] 2),
     .internal (.applyNext 0)]
  let sPre := tPre.foldl (raftHistStep adderSpec) (raftHistInitState adderSpec)
  let sCrash := [rAct (.restart 0)].foldl (raftHistStep adderSpec) sPre
  have hm1 := mTr_of_checkHistStep true adderSpec tPre (raftHistInitState adderSpec) (by decide)
  have hm2 := mTr_of_checkHistStep true adderSpec [rAct (.restart 0)] sPre (by decide)
  have hm3 := mTr_of_checkHistStep true adderSpec tReplay sCrash (by decide)
  exact ⟨sPre, sCrash, _, ⟨_, hm1⟩, ⟨_, hm2⟩, ⟨_, hm3⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    raftSM_isLinearizable adderSpec ⟨_, LTS.MTr.comp _ (LTS.MTr.comp _ hm1 hm2) hm3⟩⟩

/-- Witness (b): duplicate-retry suppression on `Fin 3` using non-idempotent `adderSpec`. -/
private example :
    ∃ s : RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ,
      RaftHistReachable adderSpec s ∧
      (s.sm.raft.servers 0).log = [⟨1, .clientOp 0 0 10⟩, ⟨1, .clientOp 0 0 10⟩] ∧
      s.sm.lastApplied 0 = 2 ∧ s.sm.smState 0 = 10 ∧ s.sm.sessions 0 0 = some (0, 10) ∧
      IsLinearizable (raftSeqSpec adderSpec) s.history := by
  let tr := electTrace 0 1 1 0 0 ++
    [.invokeWrite 0 10, .submitWrite 0 0, .submitWrite 0 0, rAct (.sendAppendEntries 0 1 2),
     rAct (.recvAppendEntries 1 1 0 0 0 [⟨1, .clientOp 0 0 10⟩, ⟨1, .clientOp 0 0 10⟩] 0),
     rAct (.recvAppendEntriesReply 0 1 1 true 2), rAct (.advanceCommitIndex 0 2),
     .internal (.applyNext 0), .internal (.applyNext 0), .returnWrite 0 0]
  have hm := mTr_of_checkHistStep true adderSpec tr (raftHistInitState adderSpec) (by decide)
  exact ⟨_, ⟨_, hm⟩, by decide, by decide, by decide, by decide,
    raftSM_isLinearizable adderSpec ⟨_, hm⟩⟩

private lemma stale_read_history_not_linearizable :
    ¬ IsLinearizable (P := Fin 2) (raftSeqSpec regSpec)
      [.inv (0 : Fin 2) () (.write 42), .resp (0 : Fin 2) () (.writeResp ()),
       .inv (1 : Fin 2) () .read, .resp (1 : Fin 2) () (.readResp 0)] := by
  let H : History (Fin 2) (HOp ℕ) (HResp ℕ Unit) :=
    [.inv 0 () (.write 42), .resp 0 () (.writeResp ()), .inv 1 () .read, .resp 1 () (.readResp 0)]
  rintro ⟨_, ⟨R, hR_resp, rfl, hwf'⟩, S, hseqS, hlegS, heqS, hprecS⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨v, hv⟩ => by omega
  have hR_nil : R = [] := by
    cases R with
    | nil => rfl
    | cons e rs =>
      exact absurd (History.isRespList_eq_nil_of_isSequential_even
        (by rcases hfin2 e.proc with h | h <;> rw [h] <;> decide)
        (by rcases hfin2 e.proc with h | h <;> rw [h] <;> decide)
        (hR_resp.filter _) (History.procSubhistory_append H (e :: rs) e.proc ▸ hwf' e.proc))
        (by simp)
  subst hR_nil
  rw [List.append_nil] at heqS hprecS
  rw [(by decide : History.complete H = H)] at heqS
  have hsum : ∀ L : History (Fin 2) (HOp ℕ) (HResp ℕ Unit),
      L.length = (History.procSubhistory L 0).length + (History.procSubhistory L 1).length :=
    List.rec rfl fun e _ ih => by
      dsimp only [History.procSubhistory] at ih ⊢
      rcases hfin2 e.proc with h | h <;> simp [h] <;> omega
  have hlen_S : S.length = 4 := by
    rw [hsum S, ← heqS 0, ← heqS 1]
    decide
  obtain ⟨cs, rfl⟩ := History.exists_calls_of_isSequential_even hseqS (by omega)
  have hcs_len : cs.length = 2 := by
    have := History.length_flatMap_toEvents cs
    omega
  rcases cs with _ | ⟨⟨p₀, ⟨⟩, op₀, res₀⟩, _ | ⟨⟨p₁, ⟨⟩, op₁, res₁⟩, _ | _⟩⟩ <;> simp at hcs_len
  have hprec01 : History.prec (([⟨p₀, (), op₀, res₀⟩, ⟨p₁, (), op₁, res₁⟩] : List _).flatMap
      OpCall.toEvents) ⟨0, 0⟩ ⟨1, 0⟩ :=
    hprecS ⟨0, 0⟩ ⟨1, 0⟩ ((History.isCompletedOp_iff_lt_length H ⟨0, 0⟩).mpr (by decide))
      ((History.isCompletedOp_iff_lt_length H ⟨1, 0⟩).mpr (by decide))
      ⟨1, 2, by decide, by decide, by omega⟩
  rcases hfin2 p₀ with rfl | rfl <;> rcases hfin2 p₁ with rfl | rfl
  · exact absurd (heqS 1) (by simp [H, OpCall.toEvents])
  · obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ :
        (.write 42 = op₀ ∧ .writeResp () = res₀) ∧ (.read = op₁ ∧ .readResp 0 = res₁) :=
      ⟨by simpa [H, OpCall.toEvents] using heqS 0, by simpa [H, OpCall.toEvents] using heqS 1⟩
    have hleg := hlegS ()
    rw [History.objSubhistory_eq_self_of_forall_obj (fun _ _ => rfl), raftSeqSpec,
      SeqSpec.mem_ofMachine_allowed] at hleg
    simp [SeqSpec.evalMachine, regSpec, OpCall.toEvents] at hleg
  · let cs' : List (@OpCall (Fin 2) Unit (HOp ℕ) (HResp ℕ Unit)) :=
      [⟨1, (), op₀, res₀⟩, ⟨0, (), op₁, res₁⟩]
    have hlt := (prec_flatMap_toEvents_opIdAt_iff cs' (j₁ := 0) (j₂ := 1)
      (by simp [cs']) (by simp [cs'])).mpr (by omega)
    rw [show opIdAt cs' 0 (by simp [cs']) = ⟨1, 0⟩ from rfl,
      show opIdAt cs' 1 (by simp [cs']) = ⟨0, 0⟩ by simp [cs', opIdAt, countProcCalls]] at hlt
    exact History.prec_irrefl _ ⟨0, 0⟩ (History.prec_trans hprec01 hlt)
  · exact absurd (heqS 0) (by simp [H, OpCall.toEvents])

/-- **Concrete `Fin 3` Negative Witness (Necessity of ReadIndex Majority Heartbeat Check)**:
omitting ONLY the majority heartbeat check on ReadIndex completion (`RaftHistNoHeartbeat`) allows
partitioned term-1 leader `0` to serve a stale read `.readResp 0` to client `1` strictly after
term-2 leader `1` has committed, applied, and returned client `0`'s `.write 42`, violating
`IsLinearizable`, whereas `raftHistEnabled` rejects that read completion. -/
theorem exists_stale_read_without_heartbeat :
    let spec : SMRSpec ℕ ℕ Unit := ⟨0, fun _ v => (v, ())⟩
    ∃ sPre sPost : RaftHistState (Fin 3) (Fin 2) ℕ ℕ Unit,
      RaftHistReachable spec sPre ∧
      (RaftHistNoHeartbeat spec).Tr sPre (.returnRead 0 1) sPost ∧
      ¬ raftHistEnabled sPre (.returnRead 0 1) ∧
      ¬ IsLinearizable (raftSeqSpec spec) sPost.history := by
  let tr := electTrace 0 1 1 0 0 ++
    [rAct (.clientRequest 0 .noop), rAct (.sendAppendEntries 0 1 1),
     rAct (.recvAppendEntries 1 1 0 0 0 [⟨1, .noop⟩] 0),
     rAct (.recvAppendEntriesReply 0 1 1 true 1), rAct (.advanceCommitIndex 0 1),
     .internal (.applyNext 0)] ++ electTrace 1 2 2 1 1 ++
    [.invokeWrite 0 42, .submitWrite 1 0, rAct (.sendAppendEntries 1 2 1),
     rAct (.recvAppendEntries 2 2 1 1 1 [⟨2, .clientOp 0 0 42⟩] 0),
     rAct (.recvAppendEntriesReply 1 2 2 false 0), rAct (.sendAppendEntries 1 2 2),
     rAct (.recvAppendEntries 2 2 1 0 0 [⟨1, .noop⟩, ⟨2, .clientOp 0 0 42⟩] 0),
     rAct (.recvAppendEntriesReply 1 2 2 true 2), rAct (.advanceCommitIndex 1 2),
     .internal (.applyNext 1), .internal (.applyNext 1),
     .returnWrite 1 0, .invokeRead 1, .startRead 0 1]
  have hm := mTr_of_checkHistStep true regSpec tr (raftHistInitState regSpec) (by decide)
  have hhist : (raftHistStep regSpec (tr.foldl (raftHistStep regSpec) (raftHistInitState regSpec))
      (.returnRead 0 1)).history =
      [.inv (0 : Fin 2) () (.write 42), .resp (0 : Fin 2) () (.writeResp ()),
       .inv (1 : Fin 2) () .read, .resp (1 : Fin 2) () (.readResp 0)] := by decide
  exact ⟨_, _, ⟨_, hm⟩, ⟨by decide, rfl⟩, by decide, hhist ▸ stale_read_history_not_linearizable⟩

end ConcreteWitnesses

end Cslib.Distributed.Raft
