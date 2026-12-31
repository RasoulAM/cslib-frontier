/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Distributed.Paxos.Quorums

/-!
# Ongaro-Ousterhout Raft Operational State Machine

Ghost-free operational state machine, RPC guards, and `Cslib.LTS` semantics for the fixed-cluster
crash-recovery intermediate formalization of the Raft consensus algorithm ([OngaroOusterhout2014],
Figure 2, p. 308; Figure 4, p. 309; §§5.2-5.5, pp. 309-313).

Strict-majority quorum intersection is reused directly from
`CslibFrontier.Computability.Distributed.Paxos.Quorums` (`Paxos.majorityQuorums`) with no
duplicate quorum-system definitions.

**Model scope and conventions:** Logs are 1-indexed via `logEntry?` (`0` is the empty-prefix
sentinel with `logTerm = 0`). Server states contain only the operational fields of Raft (zero
ghost history) for a fixed finite server set `[Fintype P]`. Asynchronous network delivery permits
arbitrary reordering, duplicate delivery, packet loss (`.drop`), and stuttering (`.stutter`), and
any server may crash and recover from stable storage at any step via `.restart`, preserving
persistent Figure-2 state (`currentTerm`, `votedFor`, `log`) while resetting volatile state
(`role`, `votesGranted`, `commitIndex`, `matchIndex`, `nextIndex`; Figure 2, p. 308; §5.5,
p. 313). Consistent with Figure 2 (p. 308) and Figure 4 (p. 309), `.startElection p` is enabled
strictly for followers and candidates (`(s.servers p).role ≠ .leader`), never for an active
leader. One asynchronous RPC modeling convention relative to the paper text is noted explicitly:
`RaftMsg.appendEntriesReply` carries an explicit `matchIdx` field
(`prevLogIndex + entries.length`), representing the standard asynchronous reply-matching convention
in place of blocking RPC request/reply correlation.

Explicit client state-machine execution (`lastApplied`), universal fair-execution / timed post-GST
liveness (§5.6, pp. 313-314), dynamic cluster membership changes (§6, pp. 314-315), and log
compaction/snapshots (extended technical report [29] §7; USENIX ATC 2014 §7 on p. 315 is a 6-line
omission stub pointing to [29]) remain open under `#23389`.
The commit advance predicate `CanAdvanceCommitCore` is parameterized by `requireCurrentTerm : Bool`
so that `requireCurrentTerm = true` gives Raft (`CanAdvanceCommit` / `raftLts`) while
`requireCurrentTerm = false` gives the paired unsafe variant omitting the current-term commit guard
in `CslibFrontier.Computability.Distributed.Raft.Figure8Counterexample`.

## Main definitions

* `Cslib.Distributed.Raft.LogEntry`, `Cslib.Distributed.Raft.ServerRole`,
  `Cslib.Distributed.Raft.ServerState`, `Cslib.Distributed.Raft.RaftMsg`: Raft log entries, roles,
  local server states, and RPC packets.
* `Cslib.Distributed.Raft.logEntry?`, `Cslib.Distributed.Raft.logTerm`,
  `Cslib.Distributed.Raft.lastLogIndex`, `Cslib.Distributed.Raft.lastLogTerm`,
  `Cslib.Distributed.Raft.LogUpToDate`, `Cslib.Distributed.Raft.LogMatchAt`,
  `Cslib.Distributed.Raft.mergeSuffix`, `Cslib.Distributed.Raft.mergeLog`,
  `Cslib.Distributed.Raft.CanAdvanceCommitCore`, `Cslib.Distributed.Raft.CanAdvanceCommit`:
  1-based log accessors, election up-to-dateness, prefix matching, conflict-resolving log merge,
  and the current-term majority commit guard.
* `Cslib.Distributed.Raft.RaftState`, `Cslib.Distributed.Raft.raftInitState`,
  `Cslib.Distributed.Raft.RaftAction`, `Cslib.Distributed.Raft.RaftAction.target?`,
  `Cslib.Distributed.Raft.ServerState.restartStep`, `Cslib.Distributed.Raft.raftEnabledCore`,
  `Cslib.Distributed.Raft.raftStepCore`, `Cslib.Distributed.Raft.raftStep`,
  `Cslib.Distributed.Raft.raftLts`, `Cslib.Distributed.Raft.RaftReachable`,
  `Cslib.Distributed.Raft.raftTraceMsgs`: operational Raft LTS (including crash-recovery restarts)
  and reachability.
* `Cslib.Distributed.Raft.CommittedAt`, `Cslib.Distributed.Raft.CommittedInTrace`,
  `Cslib.Distributed.Raft.AppliedAt`: current-term majority commitment (including indirect prefixes
  and post-step-down majority reply completion) and local server commit/application at
  `commitIndex`.
* `Cslib.Distributed.Raft.normFin5Server`, `Cslib.Distributed.Raft.normFin5State`: polymorphic
  flat 5-way closure normalizers on `Fin 5` server and global states for concrete `decide` trace
  checks.

## Main results

* `Cslib.Distributed.Raft.majority_inter_nonempty`: strict-majority intersection from
  `Paxos.majorityQuorums`.
* `Cslib.Distributed.Raft.RaftState.eq_of_fields`: pointwise extensionality across `msgs` and every
  server's operational fields.
* `Cslib.Distributed.Raft.raftStepCore_servers_ne`: server-state locality for non-target actions.
* `Cslib.Distributed.Raft.RaftReachable.trans`: transitivity of Raft reachability.
* `Cslib.Distributed.Raft.CommittedAt.toCommittedInTrace`: lifting a final-state `CommittedAt`
  witness to `CommittedInTrace`.
* `Cslib.Distributed.Raft.normFin5Server_eq`, `Cslib.Distributed.Raft.normFin5State_eq`:
  extensional identity lemmas for the `Fin 5` closure normalizers.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], pp. 305-319 (Figure 2, p. 308; Figure 4, p. 309;
  §§5.2-5.5, pp. 309-313; §6, pp. 314-315; §7 omission stub, p. 315)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Core Raft data structures (Figure 2) -/

/-- A replicated log entry storing the leader's election `term` and client state-machine `cmd`. -/
@[ext]
structure LogEntry (V : Type*) where
  /-- Term when the entry was first received by a leader (always `> 0` in reachable states). -/
  term : ℕ
  /-- Client command to apply to the replicated state machine. -/
  cmd : V
  deriving @[expose] DecidableEq

/-- The three server roles in Raft ([OngaroOusterhout2014], §5.1, Figure 4). -/
inductive ServerRole where
  /-- Passive follower responding to RPCs from candidates and leaders. -/
  | follower
  /-- Candidate actively soliciting votes in an election. -/
  | candidate
  /-- Leader accepting client commands and replicating log entries. -/
  | leader
  deriving @[expose] DecidableEq

/-- Ghost-free operational local state of a Raft server ([OngaroOusterhout2014], Figure 2). -/
@[ext]
structure ServerState (P V : Type*) where
  /-- Latest term this server has seen (persistent; initialized to `0`, increases monotonically). -/
  currentTerm : ℕ
  /-- Candidate identifier that received this server's vote in `currentTerm` (persistent). -/
  votedFor : Option P
  /-- Replicated log entries (persistent; 1-indexed via `logEntry?`, initially empty). -/
  log : List (LogEntry V)
  /-- Current role of the server (volatile; `follower`, `candidate`, or `leader`). -/
  role : ServerRole
  /-- Servers from which this server received `voteGranted = true` in `currentTerm` (volatile). -/
  votesGranted : Finset P
  /-- Index of highest log entry known to be committed (volatile; initialized to `0` and reset to
  `0` on `.restart`). -/
  commitIndex : ℕ
  /-- For each server, index of highest log entry known to be replicated on that server
  (volatile). -/
  matchIndex : P → ℕ
  /-- For each server, index of the next log entry to send to that server (volatile). -/
  nextIndex : P → ℕ

/-- RPC messages of the Raft protocol ([OngaroOusterhout2014], Figure 2). -/
inductive RaftMsg (P V : Type*) where
  /-- `RequestVote` RPC sent by `candidateId` in `term` with `(lastLogIndex, lastLogTerm)`. -/
  | requestVote (term : ℕ) (candidateId : P) (lastLogIndex : ℕ) (lastLogTerm : ℕ)
  /-- `RequestVote` reply from `voterId` to `candidateId` for `term`. -/
  | requestVoteReply (term : ℕ) (voterId : P) (candidateId : P) (voteGranted : Bool)
  /-- `AppendEntries` RPC from `leaderId` to `dst` in `term` replicating `entries` after
  `(prevLogIndex, prevLogTerm)` and advertising `leaderCommit`. -/
  | appendEntries (term : ℕ) (leaderId : P) (dst : P) (prevLogIndex : ℕ) (prevLogTerm : ℕ)
      (entries : List (LogEntry V)) (leaderCommit : ℕ)
  /-- `AppendEntries` reply from `followerId` to `leaderId` for `term`, reporting `success` and
  the highest index `matchIdx` replicated by the request. -/
  | appendEntriesReply (term : ℕ) (followerId : P) (leaderId : P)
      (success : Bool) (matchIdx : ℕ)
  deriving @[expose] DecidableEq

/-! ### 1-based log indexing, Figure-2 guards, and log merge API -/

/-- 1-based lookup into a Raft log (`0` is the empty-prefix sentinel returning `none`). -/
@[expose] def logEntry? {V : Type*} (log : List (LogEntry V)) : ℕ → Option (LogEntry V)
  | 0 => none
  | i + 1 => log[i]?

/-- Term of the log entry at 1-based index `idx`, returning `0` for sentinel `0` or out-of-range
indices. -/
@[expose] def logTerm {V : Type*} (log : List (LogEntry V)) (idx : ℕ) : ℕ :=
  ((logEntry? log idx).map LogEntry.term).getD 0

/-- 1-based index of the last entry in `log` (`0` if empty). -/
@[expose] def lastLogIndex {V : Type*} (log : List (LogEntry V)) : ℕ :=
  log.length

/-- Term of the last entry in `log` (`0` if empty). -/
@[expose] def lastLogTerm {V : Type*} (log : List (LogEntry V)) : ℕ :=
  logTerm log log.length

/-- Figure-2 / §5.4.1 log up-to-dateness comparison: the candidate's log is at least as up-to-date
as the voter's when its last term is strictly greater, or equal with at least as great length. -/
@[expose] def LogUpToDate (candLastTerm candLastIdx voterLastTerm voterLastIdx : ℕ) : Prop :=
  voterLastTerm < candLastTerm ∨
    (candLastTerm = voterLastTerm ∧ voterLastIdx ≤ candLastIdx)

instance instDecidableLogUpToDate (ct ci vt vi : ℕ) : Decidable (LogUpToDate ct ci vt vi) :=
  inferInstanceAs (Decidable (vt < ct ∨ (ct = vt ∧ vi ≤ ci)))

/-- Figure-2 `AppendEntries` prefix-matching check: `log` contains an entry at `prevLogIndex`
whose term equals `prevLogTerm` (for `prevLogIndex = 0`, matches iff `prevLogTerm = 0`). -/
@[expose] def LogMatchAt {V : Type*} (log : List (LogEntry V))
    (prevLogIndex prevLogTerm : ℕ) : Prop :=
  prevLogIndex ≤ log.length ∧ logTerm log prevLogIndex = prevLogTerm

instance instDecidableLogMatchAt {V : Type*} (log : List (LogEntry V)) (idx term : ℕ) :
    Decidable (LogMatchAt log idx term) :=
  inferInstanceAs (Decidable (idx ≤ log.length ∧ logTerm log idx = term))

/-- Figure-2 `AppendEntries` steps 3-4 suffix merge: walks `existing` against `incoming`; on the
first entry with conflicting term, discards the conflicting existing suffix and replaces it with
the remaining incoming entries, while preserving existing entries past `incoming` when there is no
conflict. -/
@[expose] def mergeSuffix {V : Type*} :
    List (LogEntry V) → List (LogEntry V) → List (LogEntry V)
  | existing, [] => existing
  | [], incoming => incoming
  | e :: es, n :: ns =>
    if e.term = n.term then e :: mergeSuffix es ns
    else n :: ns

/-- Figure-2 `AppendEntries` steps 3-4 full log merge at `prevLogIndex`. -/
@[expose] def mergeLog {V : Type*} (log : List (LogEntry V)) (prevLogIndex : ℕ)
    (entries : List (LogEntry V)) : List (LogEntry V) :=
  log.take prevLogIndex ++ mergeSuffix (log.drop prevLogIndex) entries

/-- Parameterized leader commit-advance guard: when `requireCurrentTerm = true`, enforces the exact
Figure-2 / §5.4.2 rule (`logTerm st.log k = st.currentTerm`); setting `requireCurrentTerm = false`
yields the unsafe Figure-8 variant omitting the current-term guard. -/
@[expose] def CanAdvanceCommitCore {P V : Type*} [Fintype P]
    (requireCurrentTerm : Bool) (st : ServerState P V) (k : ℕ) : Prop :=
  st.role = .leader ∧
    st.commitIndex < k ∧
    k ≤ st.log.length ∧
    (requireCurrentTerm = true → logTerm st.log k = st.currentTerm) ∧
    Fintype.card P < 2 * (Finset.univ.filter fun q => k ≤ st.matchIndex q).card

instance instDecidableCanAdvanceCommitCore {P V : Type*} [Fintype P]
    (req : Bool) (st : ServerState P V) (k : ℕ) :
    Decidable (CanAdvanceCommitCore req st k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (_ → _) ∧ _))

/-- Exact Figure-2 leader commit-advance guard: leader `st` may advance `commitIndex` to `k` when
`commitIndex < k ≤ log.length`, `logTerm st.log k = st.currentTerm`, and a strict majority of
servers have `matchIndex q ≥ k`. -/
@[expose] def CanAdvanceCommit {P V : Type*} [Fintype P]
    (st : ServerState P V) (k : ℕ) : Prop :=
  CanAdvanceCommitCore true st k

instance instDecidableCanAdvanceCommit {P V : Type*} [Fintype P]
    (st : ServerState P V) (k : ℕ) : Decidable (CanAdvanceCommit st k) :=
  instDecidableCanAdvanceCommitCore true st k

/-! ### 4-tier `simp` / `scoped grind` API for logs and Figure-2 guards -/

/-- Sentinel index `0` has no log entry. -/
@[simp, scoped grind =]
theorem logEntry?_zero {V : Type*} (log : List (LogEntry V)) : logEntry? log 0 = none := rfl

/-- Successor 1-based lookup reduces to 0-based `List` indexing. -/
@[simp, scoped grind =]
theorem logEntry?_succ {V : Type*} (log : List (LogEntry V)) (i : ℕ) :
    logEntry? log (i + 1) = log[i]? := rfl

/-- The empty log has no entries at any index. -/
@[simp, scoped grind =]
theorem logEntry?_nil {V : Type*} (i : ℕ) : logEntry? ([] : List (LogEntry V)) i = none := by
  cases i <;> rfl

/-- Any `some` result from `logEntry?` occurs at a positive index. -/
@[scoped grind →]
theorem logEntry?_some_pos {V : Type*} {log : List (LogEntry V)} {i : ℕ} {e : LogEntry V}
    (h : logEntry? log i = some e) : 1 ≤ i := by
  cases i <;> simp_all

/-- Any `some` result from `logEntry?` occurs within the log length. -/
@[scoped grind →]
theorem logEntry?_some_le {V : Type*} {log : List (LogEntry V)} {i : ℕ} {e : LogEntry V}
    (h : logEntry? log i = some e) : i ≤ log.length := by
  cases i with
  | zero => cases h
  | succ _ => exact Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp h).1

/-- Within bounds `1 ≤ i ≤ log.length`, `logEntry?` returns `some`. -/
theorem logEntry?_isSome_of_bounds {V : Type*} {log : List (LogEntry V)} {i : ℕ}
    (hpos : 1 ≤ i) (hle : i ≤ log.length) : ∃ e, logEntry? log i = some e := by
  cases i with
  | zero => omega
  | succ k => exact ⟨log[k], List.getElem?_eq_getElem (by omega)⟩

/-- Taking a prefix of length `n ≥ i` preserves `logEntry?` at `i`. -/
@[scoped grind =]
theorem logEntry?_take_of_le {V : Type*} {log : List (LogEntry V)} {n i : ℕ} (hi : i ≤ n) :
    logEntry? (log.take n) i = logEntry? log i :=
  match i, hi with | 0, _ => rfl | _ + 1, hi => List.getElem?_take_of_lt hi

/-- Prefix append preserves `logEntry?` at indices within the left list. -/
@[scoped grind =]
theorem logEntry?_append_left {V : Type*} {l₁ l₂ : List (LogEntry V)} {i : ℕ}
    (hi : i ≤ l₁.length) : logEntry? (l₁ ++ l₂) i = logEntry? l₁ i :=
  match i, hi with | 0, _ => rfl | _ + 1, hi => List.getElem?_append_left hi

/-- Appending a single entry returns that entry at index `l.length + 1`. -/
@[scoped grind =]
theorem logEntry?_append_singleton_last {V : Type*} (l : List (LogEntry V)) (e : LogEntry V) :
    logEntry? (l ++ [e]) (l.length + 1) = some e := by
  simp

/-- Two logs agree on `take n` iff their 1-based entries match for all `i ≤ n`. -/
theorem take_eq_iff_logEntry? {V : Type*} {l₁ l₂ : List (LogEntry V)} {n : ℕ} :
    l₁.take n = l₂.take n ↔ ∀ i, i ≤ n → logEntry? l₁ i = logEntry? l₂ i := by
  refine ⟨fun h i hi => by rw [← logEntry?_take_of_le hi, h, logEntry?_take_of_le hi],
    fun hall => List.ext_getElem? fun k => ?_⟩
  simp only [List.getElem?_take]
  split_ifs with hk
  · exact hall (k + 1) hk
  · rfl

/-- Sentinel index `0` has term `0`. -/
@[simp, scoped grind =]
theorem logTerm_zero {V : Type*} (log : List (LogEntry V)) : logTerm log 0 = 0 := rfl

/-- Every index in the empty log has term `0`. -/
@[simp, scoped grind =]
theorem logTerm_nil {V : Type*} (i : ℕ) : logTerm ([] : List (LogEntry V)) i = 0 := by
  simp [logTerm]

/-- If `logEntry? log i = some e`, then `logTerm log i = e.term`. -/
@[scoped grind →]
theorem logTerm_eq_of_logEntry?_some {V : Type*} {log : List (LogEntry V)} {i : ℕ}
    {e : LogEntry V} (h : logEntry? log i = some e) : logTerm log i = e.term := by
  simp [logTerm, h]

/-- Taking a prefix of length `n ≥ i` preserves `logTerm` at `i`. -/
@[scoped grind =]
theorem logTerm_take_of_le {V : Type*} {log : List (LogEntry V)} {n i : ℕ} (hi : i ≤ n) :
    logTerm (log.take n) i = logTerm log i := by
  simp [logTerm, logEntry?_take_of_le hi]

/-- Prefix append preserves `logTerm` at indices within the left list. -/
@[scoped grind =]
theorem logTerm_append_left {V : Type*} {l₁ l₂ : List (LogEntry V)} {i : ℕ}
    (hi : i ≤ l₁.length) : logTerm (l₁ ++ l₂) i = logTerm l₁ i := by
  simp [logTerm, logEntry?_append_left hi]

/-- `lastLogIndex` of the empty log is `0`. -/
@[simp]
theorem lastLogIndex_nil {V : Type*} : lastLogIndex ([] : List (LogEntry V)) = 0 := rfl

/-- `lastLogIndex` increases by `1` on appending a single entry. -/
@[simp]
theorem lastLogIndex_append_singleton {V : Type*} (log : List (LogEntry V)) (e : LogEntry V) :
    lastLogIndex (log ++ [e]) = log.length + 1 := by
  simp [lastLogIndex]

/-- `lastLogTerm` of the empty log is `0`. -/
@[simp]
theorem lastLogTerm_nil {V : Type*} : lastLogTerm ([] : List (LogEntry V)) = 0 := rfl

/-- `lastLogTerm` after appending a single entry equals that entry's term. -/
@[simp]
theorem lastLogTerm_append_singleton {V : Type*} (log : List (LogEntry V)) (e : LogEntry V) :
    lastLogTerm (log ++ [e]) = e.term := by
  simp [lastLogTerm, logTerm]

/-- Every log is at least as up-to-date as itself. -/
@[simp]
theorem LogUpToDate.refl (t i : ℕ) : LogUpToDate t i t i :=
  Or.inr ⟨rfl, le_refl i⟩

/-- Matching at sentinel index `0` holds iff `prevLogTerm = 0`. -/
@[simp]
theorem logMatchAt_zero {V : Type*} (log : List (LogEntry V)) (prevLogTerm : ℕ) :
    LogMatchAt log 0 prevLogTerm ↔ prevLogTerm = 0 := by
  simp [LogMatchAt, eq_comm]

/-- Merging an empty incoming suffix preserves the existing suffix unchanged. -/
@[simp]
theorem mergeSuffix_nil_right {V : Type*} (existing : List (LogEntry V)) :
    mergeSuffix existing [] = existing := by
  cases existing <;> rfl

/-- Merging into an empty existing suffix yields the incoming suffix. -/
@[simp]
theorem mergeSuffix_nil_left {V : Type*} (incoming : List (LogEntry V)) :
    mergeSuffix [] incoming = incoming := by
  cases incoming <;> rfl

/-- `mergeSuffix` is always at least as long as the incoming suffix. -/
theorem le_length_mergeSuffix_right {V : Type*} (existing incoming : List (LogEntry V)) :
    incoming.length ≤ (mergeSuffix existing incoming).length := by
  induction existing generalizing incoming with
  | nil => simp
  | cons e es ih =>
    rcases incoming with _ | ⟨n, ns⟩
    · simp
    · simp only [mergeSuffix]
      split_ifs
      · exact Nat.succ_le_succ (ih ns)
      · exact le_rfl

scoped grind_pattern le_length_mergeSuffix_right => (mergeSuffix existing incoming).length

/-- Merging empty entries into `log` leaves `log` unchanged. -/
@[simp]
theorem mergeLog_nil {V : Type*} (log : List (LogEntry V)) (prevLogIndex : ℕ) :
    mergeLog log prevLogIndex [] = log := by
  simp [mergeLog]

/-- After `mergeLog`, the log length is at least `prevIdx + entries.length`. -/
theorem le_length_mergeLog {V : Type*} {log entries : List (LogEntry V)} {prevIdx : ℕ}
    (hprev : prevIdx ≤ log.length) :
    prevIdx + entries.length ≤ (mergeLog log prevIdx entries).length := by
  simp only [mergeLog, List.length_append, List.length_take, Nat.min_eq_left hprev]
  exact Nat.add_le_add_left (le_length_mergeSuffix_right _ _) _

scoped grind_pattern le_length_mergeLog => (mergeLog log prevIdx entries).length

/-! ### Quorum intersection (reusing `Paxos.majorityQuorums`) -/

/-- Any two strict-majority server subsets intersect, derived directly from
`Paxos.majorityQuorums`. -/
theorem majority_inter_nonempty {P : Type*} [Fintype P] [DecidableEq P]
    {Q₁ Q₂ : Finset P}
    (h₁ : Fintype.card P < 2 * Q₁.card) (h₂ : Fintype.card P < 2 * Q₂.card) :
    (Q₁ ∩ Q₂).Nonempty := by
  have hle₁ := Finset.card_le_univ Q₁
  have ht : 2 * ((Fintype.card P - 1) / 2) < Fintype.card P := by omega
  exact (Paxos.majorityQuorums ht).inter_nonempty Q₁
    ((Paxos.mem_majorityQuorums_prepare_iff ht Q₁).mpr (by omega)) Q₂
    ((Paxos.mem_majorityQuorums_accept_iff ht Q₂).mpr (by omega))

/-! ### Global state, operational step kernels, and `Cslib.LTS` -/

/-- Ghost-free global configuration of a Raft cluster: in-flight network packets paired with
per-server operational states. -/
@[ext]
structure RaftState (P V : Type*) where
  /-- Currently in-flight packets on the asynchronous network. -/
  msgs : Finset (RaftMsg P V)
  /-- Local Figure-2 operational state of each server. -/
  servers : P → ServerState P V

/-- Pointwise extensionality for `RaftState` across `msgs` and every server's operational fields. -/
theorem RaftState.eq_of_fields {P V : Type*} {a b : RaftState P V}
    (hm : a.msgs = b.msgs)
    (hs : ∀ p : P,
      (a.servers p).currentTerm = (b.servers p).currentTerm ∧
      (a.servers p).votedFor = (b.servers p).votedFor ∧
      (a.servers p).log = (b.servers p).log ∧
      (a.servers p).role = (b.servers p).role ∧
      (a.servers p).votesGranted = (b.servers p).votesGranted ∧
      (a.servers p).commitIndex = (b.servers p).commitIndex ∧
      (∀ q : P, (a.servers p).matchIndex q = (b.servers p).matchIndex q) ∧
      (∀ q : P, (a.servers p).nextIndex q = (b.servers p).nextIndex q)) :
    a = b :=
  RaftState.ext hm (funext fun p =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs p
    ServerState.ext h1 h2 h3 h4 h5 h6 (funext h7) (funext h8))

/-- Initial Figure-2 operational state of a single Raft server. -/
@[expose] def raftInitServer {P V : Type*} : ServerState P V where
  currentTerm := 0
  votedFor := none
  log := []
  role := .follower
  votesGranted := ∅
  commitIndex := 0
  matchIndex _ := 0
  nextIndex _ := 1

/-- Initial global configuration of a Raft cluster (empty network, all followers in term `0`). -/
@[expose] def raftInitState {P V : Type*} : RaftState P V where
  msgs := ∅
  servers _ := raftInitServer

/-- Transition labels of the asynchronous Raft LTS ([OngaroOusterhout2014], Figure 2). -/
inductive RaftAction (P V : Type*) where
  /-- Server `p` times out, increments `currentTerm`, votes for itself, and broadcasts
  `RequestVote`. -/
  | startElection (p : P)
  /-- Server `p` handles a `RequestVote` RPC from `candidateId`. -/
  | recvRequestVote (p : P) (term : ℕ) (candidateId : P) (lastLogIndex : ℕ) (lastLogTerm : ℕ)
  /-- Server `p` handles a `RequestVote` reply from `voterId`. -/
  | recvRequestVoteReply (p : P) (term : ℕ) (voterId : P) (voteGranted : Bool)
  /-- Candidate `p` with a strict majority of `votesGranted` transitions to `leader`. -/
  | becomeLeader (p : P)
  /-- Leader `p` appends a new client command `cmd` at its current term. -/
  | clientRequest (p : P) (cmd : V)
  /-- Leader `p` sends an `AppendEntries` RPC to follower `dst` starting at `nextIndex dst`
  carrying up to `count` entries (`count = 0` emits an empty heartbeat). -/
  | sendAppendEntries (p dst : P) (count : ℕ)
  /-- Server `p` handles an `AppendEntries` RPC from `leaderId`. -/
  | recvAppendEntries (p : P) (term : ℕ) (leaderId : P) (prevLogIndex prevLogTerm : ℕ)
      (entries : List (LogEntry V)) (leaderCommit : ℕ)
  /-- Server `p` handles an `AppendEntries` reply from `followerId`. -/
  | recvAppendEntriesReply (p : P) (term : ℕ) (followerId : P)
      (success : Bool) (matchIdx : ℕ)
  /-- Leader `p` advances its `commitIndex` to `k`. -/
  | advanceCommitIndex (p : P) (k : ℕ)
  /-- Server `p` crashes and recovers from stable storage, preserving persistent
  `(currentTerm, votedFor, log)` while resetting volatile state
  ([OngaroOusterhout2014], Figure 2, p. 308; §5.5, p. 313). -/
  | restart (p : P)
  /-- Network drops in-flight packet `m`. -/
  | drop (m : RaftMsg P V)
  /-- Stuttering step leaving global state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

/-- Local transition for `startElection` at server `p` (Figure 2, Rules for Candidates). -/
@[expose] def ServerState.startElectionStep {P V : Type*}
    (st : ServerState P V) (p : P) : ServerState P V × RaftMsg P V :=
  let t' := st.currentTerm + 1
  ({ st with
      currentTerm := t'
      role := .candidate
      votedFor := some p
      votesGranted := {p} },
    .requestVote t' p (lastLogIndex st.log) (lastLogTerm st.log))

/-- Local transition for `recvRequestVote` at server `p` (Figure 2, RequestVote RPC). -/
@[expose] def ServerState.recvRequestVoteStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (p : P) (term : ℕ) (cand : P) (candLastIdx candLastTerm : ℕ) :
    ServerState P V × RaftMsg P V :=
  let st₁ :=
    if st.currentTerm < term then
      { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
    else st
  if term = st₁.currentTerm ∧
      (st₁.votedFor = none ∨ st₁.votedFor = some cand) ∧
      LogUpToDate candLastTerm candLastIdx (lastLogTerm st₁.log) (lastLogIndex st₁.log) then
    ({ st₁ with votedFor := some cand }, .requestVoteReply st₁.currentTerm p cand true)
  else
    (st₁, .requestVoteReply st₁.currentTerm p cand false)

/-- Local transition for `recvRequestVoteReply` at server `p` (Figure 2, Rules for Candidates). -/
@[expose] def ServerState.recvRequestVoteReplyStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (term : ℕ) (voter : P) (granted : Bool) : ServerState P V :=
  if st.currentTerm < term then
    { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else if term = st.currentTerm ∧ st.role = .candidate ∧ granted = true then
    { st with votesGranted := insert voter st.votesGranted }
  else st

/-- Local transition for `becomeLeader` at candidate `p` (Figure 2, Rules for Leaders). -/
@[expose] def ServerState.becomeLeaderStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (p : P) : ServerState P V :=
  { st with
    role := .leader
    nextIndex := fun _ => st.log.length + 1
    matchIndex := fun q => if q = p then st.log.length else 0 }

/-- Local transition for `clientRequest` at leader `p` (Figure 2, Rules for Leaders). -/
@[expose] def ServerState.clientRequestStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (p : P) (cmd : V) : ServerState P V :=
  { st with
    log := st.log ++ [⟨st.currentTerm, cmd⟩]
    matchIndex := fun q => if q = p then st.log.length + 1 else st.matchIndex q }

/-- Outgoing `AppendEntries` packet constructed by leader `p` for follower `dst`, carrying up to
`count` log entries starting after `prevIdx` (`count = 0` produces an empty heartbeat). -/
@[expose] def ServerState.makeAppendEntries {P V : Type*}
    (st : ServerState P V) (p dst : P) (count : ℕ) : RaftMsg P V :=
  let prevIdx := min (st.nextIndex dst - 1) st.log.length
  .appendEntries st.currentTerm p dst prevIdx (logTerm st.log prevIdx)
    ((st.log.drop prevIdx).take count) st.commitIndex

/-- Local transition for `recvAppendEntries` at server `p` (Figure 2, AppendEntries RPC). -/
@[expose] def ServerState.recvAppendEntriesStep {P V : Type*}
    (st : ServerState P V) (p : P) (term : ℕ) (leaderId : P)
    (prevLogIndex prevLogTerm : ℕ) (entries : List (LogEntry V)) (leaderCommit : ℕ) :
    ServerState P V × RaftMsg P V :=
  let st₁ :=
    if st.currentTerm < term then
      { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
    else st
  if term < st₁.currentTerm then
    (st₁, .appendEntriesReply st₁.currentTerm p leaderId false 0)
  else
    let st₂ := { st₁ with role := .follower }
    if LogMatchAt st₂.log prevLogIndex prevLogTerm then
      let log' := mergeLog st₂.log prevLogIndex entries
      let matchIdx := prevLogIndex + entries.length
      let commitIdx' := max st₂.commitIndex (min leaderCommit matchIdx)
      ({ st₂ with log := log', commitIndex := commitIdx' },
        .appendEntriesReply st₂.currentTerm p leaderId true matchIdx)
    else
      (st₂, .appendEntriesReply st₂.currentTerm p leaderId false 0)

/-- Local transition for `recvAppendEntriesReply` at server `p` (Figure 2, Rules for Leaders). -/
@[expose] def ServerState.recvAppendEntriesReplyStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (term : ℕ) (follower : P) (success : Bool) (matchIdx : ℕ) :
    ServerState P V :=
  if st.currentTerm < term then
    { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else if term = st.currentTerm ∧ st.role = .leader then
    if success = true then
      { st with
        matchIndex := fun q =>
          if q = follower then max (st.matchIndex follower) matchIdx else st.matchIndex q
        nextIndex := fun q =>
          if q = follower then max (st.nextIndex follower) (matchIdx + 1) else st.nextIndex q }
    else
      { st with
        nextIndex := fun q =>
          if q = follower then max 1 (st.nextIndex follower - 1) else st.nextIndex q }
  else st

/-- Local transition for volatile crash-recovery `.restart` ([OngaroOusterhout2014], Figure 2,
p. 308; §5.5, p. 313): preserves persistent state `(currentTerm, votedFor, log)` while resetting
all volatile fields (`role`, `votesGranted`, `commitIndex`, `matchIndex`, `nextIndex`) to their
initial Figure-2 values. -/
@[expose] def ServerState.restartStep {P V : Type*}
    (st : ServerState P V) : ServerState P V :=
  { st with
    role := .follower
    votesGranted := ∅
    commitIndex := 0
    matchIndex := fun _ => 0
    nextIndex := fun _ => 1 }

/-- Volatile crash-recovery preserves persistent `currentTerm`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_currentTerm {P V : Type*} (st : ServerState P V) :
    st.restartStep.currentTerm = st.currentTerm := rfl

/-- Volatile crash-recovery preserves persistent `votedFor`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_votedFor {P V : Type*} (st : ServerState P V) :
    st.restartStep.votedFor = st.votedFor := rfl

/-- Volatile crash-recovery preserves persistent `log`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_log {P V : Type*} (st : ServerState P V) :
    st.restartStep.log = st.log := rfl

/-- Volatile crash-recovery resets `role` to `.follower`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_role {P V : Type*} (st : ServerState P V) :
    st.restartStep.role = .follower := rfl

/-- Volatile crash-recovery clears `votesGranted`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_votesGranted {P V : Type*} (st : ServerState P V) :
    st.restartStep.votesGranted = ∅ := rfl

/-- Volatile crash-recovery resets `commitIndex` to `0`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_commitIndex {P V : Type*} (st : ServerState P V) :
    st.restartStep.commitIndex = 0 := rfl

/-- Volatile crash-recovery resets every `matchIndex` entry to `0`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_matchIndex {P V : Type*} (st : ServerState P V) (q : P) :
    st.restartStep.matchIndex q = 0 := rfl

/-- Volatile crash-recovery resets every `nextIndex` entry to `1`. -/
@[simp, scoped grind =]
theorem ServerState.restartStep_nextIndex {P V : Type*} (st : ServerState P V) (q : P) :
    st.restartStep.nextIndex q = 1 := rfl

/-- Parameterized enabling predicate for Raft transitions (`requireCurrentTerm = true` enforces
`CanAdvanceCommit`; `false` omits the current-term commit guard as in the Figure-8 counterexample).
Following [OngaroOusterhout2014] Figure 2 (p. 308) and Figure 4 (p. 309), `.startElection p` is
enabled only when server `p` is a follower or candidate (`(s.servers p).role ≠ .leader`). -/
@[expose] def raftEnabledCore {P V : Type*} [Fintype P]
    (requireCurrentTerm : Bool) (s : RaftState P V) (act : RaftAction P V) : Prop :=
  match act with
  | .startElection p => (s.servers p).role ≠ .leader
  | .recvRequestVote _ term cand idx t =>
    RaftMsg.requestVote term cand idx t ∈ s.msgs
  | .recvRequestVoteReply p term voter granted =>
    RaftMsg.requestVoteReply term voter p granted ∈ s.msgs
  | .becomeLeader p =>
    (s.servers p).role = .candidate ∧ Fintype.card P < 2 * (s.servers p).votesGranted.card
  | .clientRequest p _ => (s.servers p).role = .leader
  | .sendAppendEntries p dst _ => (s.servers p).role = .leader ∧ p ≠ dst
  | .recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit =>
    p ≠ leader ∧
      RaftMsg.appendEntries term leader p prevIdx prevTerm entries leaderCommit ∈ s.msgs
  | .recvAppendEntriesReply p term follower success matchIdx =>
    RaftMsg.appendEntriesReply term follower p success matchIdx ∈ s.msgs
  | .advanceCommitIndex p k => CanAdvanceCommitCore requireCurrentTerm (s.servers p) k
  | .restart _ => True
  | .drop m => m ∈ s.msgs
  | .stutter => True

instance instDecidableRaftEnabledCore {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (req : Bool) (s : RaftState P V) :
    (act : RaftAction P V) → Decidable (raftEnabledCore req s act)
  | .startElection _ => inferInstanceAs (Decidable (_ ≠ _))
  | .recvRequestVote _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .recvRequestVoteReply _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .becomeLeader _ => inferInstanceAs (Decidable (_ ∧ _))
  | .clientRequest _ _ => inferInstanceAs (Decidable (_ = _))
  | .sendAppendEntries _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvAppendEntries _ _ _ _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvAppendEntriesReply _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .advanceCommitIndex p k => instDecidableCanAdvanceCommitCore req (s.servers p) k
  | .restart _ => inferInstanceAs (Decidable True)
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))
  | .stutter => inferInstanceAs (Decidable True)

/-- Enabling predicate for exact Figure-2 Raft transitions. -/
@[expose] def raftEnabled {P V : Type*} [Fintype P]
    (s : RaftState P V) (act : RaftAction P V) : Prop :=
  raftEnabledCore true s act

instance instDecidableRaftEnabled {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (act : RaftAction P V) : Decidable (raftEnabled s act) :=
  instDecidableRaftEnabledCore true s act

/-- Shared transition kernel parameterized by whether `.drop` erases packets from `msgs`. -/
@[expose] def raftStepCore {P V : Type*} [DecidableEq P] [DecidableEq V]
    (dropErases : Bool) (s : RaftState P V) (act : RaftAction P V) : RaftState P V :=
  match act with
  | .startElection p =>
    let res := (s.servers p).startElectionStep p
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvRequestVote p term cand idx t =>
    let res := (s.servers p).recvRequestVoteStep p term cand idx t
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvRequestVoteReply p term voter granted =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).recvRequestVoteReplyStep term voter granted else s.servers q }
  | .becomeLeader p =>
    { s with
      servers := fun q => if q = p then (s.servers p).becomeLeaderStep p else s.servers q }
  | .clientRequest p cmd =>
    { s with
      servers := fun q => if q = p then (s.servers p).clientRequestStep p cmd else s.servers q }
  | .sendAppendEntries p dst count =>
    { s with msgs := insert ((s.servers p).makeAppendEntries p dst count) s.msgs }
  | .recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit =>
    let res := (s.servers p).recvAppendEntriesStep p term leader prevIdx prevTerm entries
      leaderCommit
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvAppendEntriesReply p term follower success matchIdx =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).recvAppendEntriesReplyStep term follower success matchIdx
        else s.servers q }
  | .advanceCommitIndex p k =>
    { s with
      servers := fun q =>
        if q = p then { s.servers p with commitIndex := k } else s.servers q }
  | .restart p =>
    { s with
      servers := fun q => if q = p then (s.servers p).restartStep else s.servers q }
  | .drop m =>
    if dropErases then { s with msgs := s.msgs.erase m } else s
  | .stutter => s

/-- Server whose local `ServerState` may be updated by `act`, or `none` if `act` leaves all
server states unchanged. -/
@[expose] def RaftAction.target? {P V : Type*} : RaftAction P V → Option P
  | .startElection p | .recvRequestVote p _ _ _ _ | .recvRequestVoteReply p _ _ _
  | .becomeLeader p | .clientRequest p _ | .recvAppendEntries p _ _ _ _ _ _
  | .recvAppendEntriesReply p _ _ _ _ | .advanceCommitIndex p _ | .restart p => some p
  | .sendAppendEntries _ _ _ | .drop _ | .stutter => none

/-- Any transition whose `target?` is not `some q` leaves server `q`'s local state unchanged. -/
theorem raftStepCore_servers_ne {P V : Type*} [DecidableEq P] [DecidableEq V]
    (dropErases : Bool) (s : RaftState P V) (act : RaftAction P V) {q : P}
    (hq : act.target? ≠ some q) :
    (raftStepCore dropErases s act).servers q = s.servers q := by
  cases act <;> simp only [RaftAction.target?, ne_eq, Option.some.injEq] at hq
  case drop =>
    dsimp only [raftStepCore]
    split_ifs <;> rfl
  all_goals simp [raftStepCore, Ne.symm hq]

/-- State transition function of the asynchronous Raft protocol. -/
@[expose] def raftStep {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (act : RaftAction P V) : RaftState P V :=
  raftStepCore true s act

/-- Asynchronous labelled transition system (`Cslib.LTS`) of Ongaro-Ousterhout Raft. -/
@[expose] def raftLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    LTS (RaftState P V) (RaftAction P V) where
  Tr s act s' := raftEnabled s act ∧ s' = raftStep s act

instance instDeterministicRaftLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    (raftLts (P := P) (V := V)).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

/-- `RaftReachable s` holds when `s` is reachable from `raftInitState` in `raftLts`. -/
@[expose] def RaftReachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) : Prop :=
  raftLts.CanReach raftInitState s

/-- Transitivity of multi-step reachability in `raftLts`. -/
theorem raftCanReach_trans {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s₁ s₂ s₃ : RaftState P V}
    (h₁₂ : raftLts.CanReach s₁ s₂) (h₂₃ : raftLts.CanReach s₂ s₃) :
    raftLts.CanReach s₁ s₃ :=
  h₁₂.elim fun xl hxl => h₂₃.elim fun yl hyl => ⟨xl ++ yl, LTS.MTr.comp raftLts hxl hyl⟩

/-- Transitivity of Raft reachability along multi-step executions. -/
theorem RaftReachable.trans {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s s' : RaftState P V} (hs : RaftReachable s) (hreach : raftLts.CanReach s s') :
    RaftReachable s' :=
  raftCanReach_trans hs hreach

/-- Cumulative finite set of packets emitted along execution trace `xl` from `raftInitState`
(ignoring `.drop` erasures). -/
@[expose] def raftTraceMsgs {P V : Type*} [DecidableEq P] [DecidableEq V]
    (xl : List (RaftAction P V)) : Finset (RaftMsg P V) :=
  (xl.foldl (raftStepCore false) raftInitState).msgs

/-! ### Commitment and application predicates -/

/-- Entry `e` at 1-based index `i` is *committed in term `t`* relative to leader snapshot state
`s` and cumulative trace message set `msgs` when some server `L` leading in term `t` at `s`
(`role = .leader`, `currentTerm = t`) holds an entry at index `k ≥ i` of term `t` replicated across
a strict majority of servers via replies in `msgs`, and `L`'s log has `e` at index `i` (covering
both direct current-term majority replication `k = i` and indirect prefix commitment `i < k`;
[OngaroOusterhout2014], §5.3, pp. 310-311 and §5.4.2, p. 312).

Use `CommittedInTrace` when `L` may step down from term `t` before the majority `appendEntriesReply`
quorum finishes arriving in `msgs`. -/
@[expose] def CommittedAt {P V : Type*} [Fintype P]
    (msgs : Finset (RaftMsg P V)) (s : RaftState P V) (t i : ℕ) (e : LogEntry V) : Prop :=
  ∃ L : P, (s.servers L).role = .leader ∧ (s.servers L).currentTerm = t ∧
    ∃ k : ℕ, i ≤ k ∧ k ≤ (s.servers L).log.length ∧
      logTerm (s.servers L).log k = t ∧
      (∃ Q : Finset P, Fintype.card P < 2 * Q.card ∧
        ∀ q ∈ Q, q = L ∨ ∃ m, k ≤ m ∧
          RaftMsg.appendEntriesReply t q L true m ∈ msgs) ∧
      logEntry? (s.servers L).log i = some e

/-- Entry `e` at 1-based index `i` is *committed in term `t`* along trace `xl`
([OngaroOusterhout2014], §5.3, pp. 310-311; §5.4.2, p. 312) when some prefix `xl₀ <+: xl` reaches a
state `s₀` where the term-`t` leader holds `e` at index `i` (and a term-`t` entry at `k ≥ i`) while
the cumulative replies in `raftTraceMsgs xl` witness strict-majority replication of index `k` in
term `t`. Unlike evaluating `CommittedAt` only at the final state of `xl`, `CommittedInTrace`
captures commitments whose follower replies arrive after the term-`t` leader has stepped down. -/
@[expose] def CommittedInTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (xl : List (RaftAction P V)) (t i : ℕ) (e : LogEntry V) : Prop :=
  ∃ (xl₀ : List (RaftAction P V)) (s₀ : RaftState P V),
    xl₀ <+: xl ∧ raftLts.MTr raftInitState xl₀ s₀ ∧
    CommittedAt (raftTraceMsgs xl) s₀ t i e

/-- Any `CommittedAt` witness at the final state of a valid trace `xl` yields
`CommittedInTrace xl`. -/
theorem CommittedAt.toCommittedInTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {xl : List (RaftAction P V)} {s : RaftState P V}
    (hmtr : raftLts.MTr raftInitState xl s)
    {t i : ℕ} {e : LogEntry V} (hcomm : CommittedAt (raftTraceMsgs xl) s t i e) :
    CommittedInTrace xl t i e :=
  ⟨xl, s, List.prefix_refl xl, hmtr, hcomm⟩

/-- Server `p` has locally committed (ready to apply to its state machine) entry `e` at 1-based
index `i` in state `s` when `1 ≤ i ≤ commitIndex` and `logEntry? (s.servers p).log i = some e`
(an explicit `lastApplied` counter and client state-machine execution transition remain open under
`#23389`). -/
@[expose] def AppliedAt {P V : Type*} (s : RaftState P V) (p : P) (i : ℕ)
    (e : LogEntry V) : Prop :=
  1 ≤ i ∧ i ≤ (s.servers p).commitIndex ∧ logEntry? (s.servers p).log i = some e

instance instDecidableAppliedAt {P V : Type*} [DecidableEq V]
    (s : RaftState P V) (p : P) (i : ℕ) (e : LogEntry V) : Decidable (AppliedAt s p i e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### Flat closure normalizer on `Fin 5` -/

/-- Flattens the `matchIndex` and `nextIndex` closures of a `Fin 5` server state into 5-way
pattern matches so concrete `decide` trace checks do not accumulate nested `Function.update`
chains. -/
@[expose] def normFin5Server {V : Type*} (st : ServerState (Fin 5) V) : ServerState (Fin 5) V :=
  let m0 := st.matchIndex 0
  let m1 := st.matchIndex 1
  let m2 := st.matchIndex 2
  let m3 := st.matchIndex 3
  let m4 := st.matchIndex 4
  let n0 := st.nextIndex 0
  let n1 := st.nextIndex 1
  let n2 := st.nextIndex 2
  let n3 := st.nextIndex 3
  let n4 := st.nextIndex 4
  { st with
    matchIndex := fun | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4
    nextIndex := fun | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 }

/-- Flattens a `Fin 5` `RaftState` by normalizing the `servers` map and each server's `matchIndex`
and `nextIndex` closures into 5-way pattern matches. -/
@[expose] def normFin5State {V : Type*} (s : RaftState (Fin 5) V) : RaftState (Fin 5) V :=
  let s0 := normFin5Server (s.servers 0)
  let s1 := normFin5Server (s.servers 1)
  let s2 := normFin5Server (s.servers 2)
  let s3 := normFin5Server (s.servers 3)
  let s4 := normFin5Server (s.servers 4)
  { s with servers := fun | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 }

/-- `normFin5Server` is extensionally the identity on `ServerState (Fin 5) V`. -/
@[simp, scoped grind =]
theorem normFin5Server_eq {V : Type*} (st : ServerState (Fin 5) V) : normFin5Server st = st :=
  ServerState.ext rfl rfl rfl rfl rfl rfl
    (funext fun | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)
    (funext fun | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl)

/-- `normFin5State` is extensionally the identity on `RaftState (Fin 5) V`. -/
@[simp, scoped grind =]
theorem normFin5State_eq {V : Type*} (s : RaftState (Fin 5) V) : normFin5State s = s :=
  RaftState.ext rfl (funext fun
    | 0 => normFin5Server_eq _
    | 1 => normFin5Server_eq _
    | 2 => normFin5Server_eq _
    | 3 => normFin5Server_eq _
    | 4 => normFin5Server_eq _)

end Cslib.Distributed.Raft
