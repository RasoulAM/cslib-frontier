/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.Consensus.SMR
public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Raft Log Compaction and `InstallSnapshot` Operational State Machine

Ghost-free operational state machine, compacted 1-based log accessors, `InstallSnapshot` RPC, and
`Cslib.LTS` semantics for fixed-cluster crash-recovery Raft with log compaction over an arbitrary
deterministic `Cslib.Distributed.Consensus.SMRSpec State Cmd Output`, formalizing Ongaro and
Ousterhout's Extended Version §7 (pp. 11-13, Figures 12-13; pointed to by [OngaroOusterhout2014],
§7 omission stub on p. 315, reference `[29]`).

**Model scope and formal-setting deviations:**
* Fixed finite cluster `[Fintype P]` with arbitrary deterministic state machine
  `spec : Consensus.SMRSpec State Cmd Output`; dynamic cluster membership changes (§6,
  `lastConfig` in Figure 12) remain on a separate track under `#23389`.
* Each server persists `(currentTerm, votedFor, snapshotIndex, snapshotTerm, snapshotState, log)`
  where `log` stores only the uncompacted suffix at virtual 1-based indices
  `snapshotIndex + 1, ..., snapshotIndex + log.length`, while resetting volatile state
  `(role, votesGranted, commitIndex, lastApplied, smState, matchIndex, nextIndex)` on `.restart`
  with `commitIndex := snapshotIndex`, `lastApplied := snapshotIndex`, and
  `smState := snapshotState`.
* `SnapMsg.installSnapshot` transfers the snapshot payload `snapshotState` atomically in a single
  message rather than via byte-chunk framing (`offset`, `data[]`, `done`, Figure 13 receiver steps
  2-4), while faithfully modeling Figure 13 receiver steps 1 and 5-8 (stale-term rejection,
  stale-snapshot ignore guard `lastIncludedIndex ≤ snapshotIndex`, Step-6 suffix retention on
  matching index/term, and Step-7/8 full log discard plus state-machine reset).
* Matching `RaftMsg.appendEntriesReply`, `SnapMsg.installSnapshotReply` carries explicit
  `success` and `lastIncludedIndex` fields for asynchronous reply correlation.

## Main definitions

* `Cslib.Distributed.Raft.SnapServerState`, `Cslib.Distributed.Raft.SnapMsg`,
  `Cslib.Distributed.Raft.SnapState`, `Cslib.Distributed.Raft.SnapAction`: ghost-free local
  server state, network RPC messages (including `InstallSnapshot` request and reply), global
  configuration, and transition labels.
* `Cslib.Distributed.Raft.compactedLastIndex`, `Cslib.Distributed.Raft.compactedLogEntry?`,
  `Cslib.Distributed.Raft.compactedLogTerm`, `Cslib.Distributed.Raft.compactedLastTerm`,
  `Cslib.Distributed.Raft.compactedLogMatchAt`, `Cslib.Distributed.Raft.compactedMergeLog`:
  1-based compacted-log accessors, prefix-matching predicate, and conflict-resolving merge handling
  `prevLogIndex ≤ snapshotIndex`.
* `Cslib.Distributed.Raft.SnapCanAdvanceCommit`, `Cslib.Distributed.Raft.snapEnabled`,
  `Cslib.Distributed.Raft.snapStepCore`, `Cslib.Distributed.Raft.snapStep`,
  `Cslib.Distributed.Raft.snapLts`, `Cslib.Distributed.Raft.SnapReachable`,
  `Cslib.Distributed.Raft.snapTraceMsgs`: operational Raft-with-snapshots LTS and reachability.
* `Cslib.Distributed.Raft.SnapReplicatedAck`, `Cslib.Distributed.Raft.SnapCommittedAt`,
  `Cslib.Distributed.Raft.SnapCommittedInTrace`, `Cslib.Distributed.Raft.SnapAppliedAt`:
  majority-replicated commitment and explicit state-machine application predicates.

## Main results

* `Cslib.Distributed.Raft.compactedLastIndex_drop`,
  `Cslib.Distributed.Raft.compactedLogEntry?_drop`,
  `Cslib.Distributed.Raft.compactedLogTerm_drop`,
  `Cslib.Distributed.Raft.compactedLastTerm_drop`,
  `Cslib.Distributed.Raft.compactedLogMatchAt_drop_iff`,
  `Cslib.Distributed.Raft.compactedMergeLog_drop`: virtual full-log bridge equations relating
  compacted suffix operations to full-log operations.
* `Cslib.Distributed.Raft.SnapState.eq_of_fields`: pointwise extensionality across `msgs` and every
  server's operational fields.
* `Cslib.Distributed.Raft.snapStepCore_servers_ne`: server-state locality for non-target actions.
* `Cslib.Distributed.Raft.SnapReachable.trans`,
  `Cslib.Distributed.Raft.SnapCommittedAt.toSnapCommittedInTrace`: reachability transitivity and
  trace commitment lifting.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], pp. 305-319 (Figure 2, p. 308; §5.5, p. 313; §7 omission
  stub pointing to extended technical report `[29]`, p. 315)
* D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm (Extended
  Version)*, Technical Report, Stanford University, May 20, 2014, §7 (pp. 11-13, Figures 12-13)
* In-repo foundations (`Copyright (c) 2026 Samuel Schlesinger`, `Authors: Samuel Schlesinger`):
  `CslibFrontier.Computability.Distributed.Raft.Defs` and
  `CslibFrontier.Computability.Distributed.Consensus.SMR`
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Compacted-log 1-based accessors and 4-tier `simp` / `scoped grind` API -/

/-- Virtual 1-based index of the last entry represented by a compacted log with snapshot boundary
`snapIdx` and uncompacted suffix `log` (`snapIdx` when `log` is empty). -/
@[expose] def compactedLastIndex {Cmd : Type*} (snapIdx : ℕ) (log : List (LogEntry Cmd)) : ℕ :=
  snapIdx + log.length

/-- 1-based lookup into the uncompacted suffix `log` after snapshot boundary `snapIdx`, returning
`none` for indices `idx ≤ snapIdx` (which have been compacted into the snapshot) or past the end. -/
@[expose] def compactedLogEntry? {Cmd : Type*} (snapIdx : ℕ) (log : List (LogEntry Cmd))
    (idx : ℕ) : Option (LogEntry Cmd) :=
  if idx ≤ snapIdx then none else logEntry? log (idx - snapIdx)

/-- Term at 1-based virtual index `idx` given snapshot metadata `(snapIdx, snapTerm)` and suffix
`log`: returns `snapTerm` at `idx = snapIdx`, `logTerm log (idx - snapIdx)` for `idx > snapIdx`,
and `0` for compacted indices `idx < snapIdx` or out-of-range indices. -/
@[expose] def compactedLogTerm {Cmd : Type*} (snapIdx snapTerm : ℕ) (log : List (LogEntry Cmd))
    (idx : ℕ) : ℕ :=
  if idx < snapIdx then 0
  else if idx = snapIdx then snapTerm
  else logTerm log (idx - snapIdx)

/-- Term of the last virtual log entry (`snapTerm` when the uncompacted suffix `log` is empty, and
`lastLogTerm log` otherwise). -/
@[expose] def compactedLastTerm {Cmd : Type*} (snapIdx snapTerm : ℕ) (log : List (LogEntry Cmd)) :
    ℕ :=
  compactedLogTerm snapIdx snapTerm log (compactedLastIndex snapIdx log)

/-- Figure-2 / §7 `AppendEntries` prefix-matching check on a compacted log: indices strictly below
`snapIdx` belong to the already-committed snapshot prefix and match automatically once the RPC term
is at least `currentTerm`; `prevLogIndex = snapIdx` checks `snapTerm = prevLogTerm`; and
`snapIdx < prevLogIndex` delegates to `LogMatchAt` on the suffix `log`. -/
@[expose] def compactedLogMatchAt {Cmd : Type*} (snapIdx snapTerm : ℕ) (log : List (LogEntry Cmd))
    (prevLogIndex prevLogTerm : ℕ) : Prop :=
  prevLogIndex < snapIdx ∨
    (prevLogIndex = snapIdx ∧ snapTerm = prevLogTerm) ∨
    (snapIdx < prevLogIndex ∧ LogMatchAt log (prevLogIndex - snapIdx) prevLogTerm)

instance instDecidableCompactedLogMatchAt {Cmd : Type*} (snapIdx snapTerm : ℕ)
    (log : List (LogEntry Cmd)) (prevIdx prevTerm : ℕ) :
    Decidable (compactedLogMatchAt snapIdx snapTerm log prevIdx prevTerm) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _) ∨ (_ ∧ _)))

/-- Figure-2 / §7 conflict-resolving suffix merge on a compacted log: when `prevLogIndex ≤ snapIdx`,
skips the already-committed overlap `snapIdx - prevLogIndex` of `entries` and merges the remaining
suffix against `log`; when `snapIdx < prevLogIndex`, runs `mergeLog` at `prevLogIndex - snapIdx`. -/
@[expose] def compactedMergeLog {Cmd : Type*} (snapIdx : ℕ) (log : List (LogEntry Cmd))
    (prevLogIndex : ℕ) (entries : List (LogEntry Cmd)) : List (LogEntry Cmd) :=
  if prevLogIndex ≤ snapIdx then
    mergeSuffix log (entries.drop (snapIdx - prevLogIndex))
  else
    mergeLog log (prevLogIndex - snapIdx) entries

/-- `compactedLastIndex` of an empty suffix equals `snapIdx`. -/
@[simp, scoped grind =]
theorem compactedLastIndex_nil {Cmd : Type*} (snapIdx : ℕ) :
    compactedLastIndex snapIdx ([] : List (LogEntry Cmd)) = snapIdx := by
  simp [compactedLastIndex]

/-- `compactedLastIndex` at snapshot boundary `0` equals `log.length`. -/
@[simp, scoped grind =]
theorem compactedLastIndex_zero {Cmd : Type*} (log : List (LogEntry Cmd)) :
    compactedLastIndex 0 log = log.length := by
  simp [compactedLastIndex]

/-- Appending one entry increases `compactedLastIndex` by `1`. -/
@[simp, scoped grind =]
theorem compactedLastIndex_append_singleton {Cmd : Type*} (snapIdx : ℕ)
    (log : List (LogEntry Cmd)) (e : LogEntry Cmd) :
    compactedLastIndex snapIdx (log ++ [e]) = snapIdx + log.length + 1 := by
  simp [compactedLastIndex, Nat.add_assoc]

/-- `snapIdx` never exceeds `compactedLastIndex`. -/
theorem le_compactedLastIndex {Cmd : Type*} (snapIdx : ℕ) (log : List (LogEntry Cmd)) :
    snapIdx ≤ compactedLastIndex snapIdx log :=
  Nat.le_add_right snapIdx log.length

scoped grind_pattern le_compactedLastIndex => compactedLastIndex snapIdx log

/-- `compactedLogEntry?` returns `none` for every index `idx ≤ snapIdx`. -/
@[simp, scoped grind =]
theorem compactedLogEntry?_of_le {Cmd : Type*} {snapIdx idx : ℕ} (log : List (LogEntry Cmd))
    (h : idx ≤ snapIdx) : compactedLogEntry? snapIdx log idx = none := by
  simp [compactedLogEntry?, h]

/-- `compactedLogEntry?` on an empty suffix is always `none`. -/
@[simp, scoped grind =]
theorem compactedLogEntry?_nil {Cmd : Type*} (snapIdx idx : ℕ) :
    compactedLogEntry? snapIdx ([] : List (LogEntry Cmd)) idx = none := by
  simp [compactedLogEntry?]

/-- Above `snapIdx`, `compactedLogEntry?` shifts to `logEntry? log (idx - snapIdx)`. -/
@[scoped grind =]
theorem compactedLogEntry?_of_gt {Cmd : Type*} {snapIdx idx : ℕ} (log : List (LogEntry Cmd))
    (h : snapIdx < idx) : compactedLogEntry? snapIdx log idx = logEntry? log (idx - snapIdx) := by
  simp [compactedLogEntry?, Nat.not_le_of_lt h]

/-- At `snapIdx = 0`, `compactedLogEntry?` coincides with `logEntry?`. -/
@[simp, scoped grind =]
theorem compactedLogEntry?_zero_snap {Cmd : Type*} (log : List (LogEntry Cmd)) (idx : ℕ) :
    compactedLogEntry? 0 log idx = logEntry? log idx := by
  cases idx <;> simp [compactedLogEntry?]

/-- Any `some` result from `compactedLogEntry?` occurs strictly above `snapIdx`. -/
@[scoped grind →]
theorem compactedLogEntry?_some_gt {Cmd : Type*} {snapIdx idx : ℕ} {log : List (LogEntry Cmd)}
    {e : LogEntry Cmd} (h : compactedLogEntry? snapIdx log idx = some e) : snapIdx < idx := by
  by_contra hle
  simp [compactedLogEntry?, Nat.le_of_not_lt hle] at h

/-- Any `some` result from `compactedLogEntry?` occurs at most at `compactedLastIndex`. -/
@[scoped grind →]
theorem compactedLogEntry?_some_le {Cmd : Type*} {snapIdx idx : ℕ} {log : List (LogEntry Cmd)}
    {e : LogEntry Cmd} (h : compactedLogEntry? snapIdx log idx = some e) :
    idx ≤ compactedLastIndex snapIdx log := by
  have hgt := compactedLogEntry?_some_gt h
  rw [compactedLogEntry?_of_gt log hgt] at h
  have hle := logEntry?_some_le h
  unfold compactedLastIndex
  omega

/-- `compactedLogTerm` at `snapIdx` equals `snapTerm`. -/
@[simp, scoped grind =]
theorem compactedLogTerm_self {Cmd : Type*} (snapIdx snapTerm : ℕ) (log : List (LogEntry Cmd)) :
    compactedLogTerm snapIdx snapTerm log snapIdx = snapTerm := by
  simp [compactedLogTerm]

/-- Below `snapIdx`, `compactedLogTerm` returns `0`. -/
@[scoped grind =]
theorem compactedLogTerm_of_lt {Cmd : Type*} {snapIdx idx : ℕ} (snapTerm : ℕ)
    (log : List (LogEntry Cmd)) (h : idx < snapIdx) :
    compactedLogTerm snapIdx snapTerm log idx = 0 := by
  simp [compactedLogTerm, h]

/-- Strictly above `snapIdx`, `compactedLogTerm` shifts to `logTerm log (idx - snapIdx)`. -/
@[scoped grind =]
theorem compactedLogTerm_of_gt {Cmd : Type*} {snapIdx idx : ℕ} (snapTerm : ℕ)
    (log : List (LogEntry Cmd)) (h : snapIdx < idx) :
    compactedLogTerm snapIdx snapTerm log idx = logTerm log (idx - snapIdx) := by
  simp [compactedLogTerm, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

/-- At snapshot `(0, 0)`, `compactedLogTerm` coincides with `logTerm`. -/
@[simp, scoped grind =]
theorem compactedLogTerm_zero_snap {Cmd : Type*} (log : List (LogEntry Cmd)) (idx : ℕ) :
    compactedLogTerm 0 0 log idx = logTerm log idx := by
  cases idx <;> simp [compactedLogTerm]

/-- If `compactedLogEntry?` returns `some e`, `compactedLogTerm` equals `e.term`. -/
theorem compactedLogTerm_eq_of_compactedLogEntry?_some {Cmd : Type*} {snapIdx snapTerm idx : ℕ}
    {log : List (LogEntry Cmd)} {e : LogEntry Cmd}
    (h : compactedLogEntry? snapIdx log idx = some e) :
    compactedLogTerm snapIdx snapTerm log idx = e.term := by
  have hgt := compactedLogEntry?_some_gt h
  rw [compactedLogEntry?_of_gt log hgt] at h
  rw [compactedLogTerm_of_gt snapTerm log hgt]
  exact logTerm_eq_of_logEntry?_some h

/-- `compactedLastTerm` of an empty suffix equals `snapTerm`. -/
@[simp, scoped grind =]
theorem compactedLastTerm_nil {Cmd : Type*} (snapIdx snapTerm : ℕ) :
    compactedLastTerm snapIdx snapTerm ([] : List (LogEntry Cmd)) = snapTerm := by
  simp [compactedLastTerm]

/-- `compactedLastTerm` after appending one entry equals that entry's term. -/
@[simp, scoped grind =]
theorem compactedLastTerm_append_singleton {Cmd : Type*} (snapIdx snapTerm : ℕ)
    (log : List (LogEntry Cmd)) (e : LogEntry Cmd) :
    compactedLastTerm snapIdx snapTerm (log ++ [e]) = e.term := by
  unfold compactedLastTerm compactedLastIndex
  rw [compactedLogTerm_of_gt _ _ (by simp), List.length_append, List.length_singleton,
    Nat.add_sub_cancel_left]
  exact logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last log e)

/-- At snapshot `(0, 0)`, `compactedLogMatchAt` coincides with `LogMatchAt`. -/
@[simp]
theorem compactedLogMatchAt_zero_snap {Cmd : Type*} (log : List (LogEntry Cmd))
    (prevIdx prevTerm : ℕ) :
    compactedLogMatchAt 0 0 log prevIdx prevTerm ↔ LogMatchAt log prevIdx prevTerm := by
  cases prevIdx <;> simp [compactedLogMatchAt, eq_comm]

/-- Merging an empty incoming list leaves the compacted suffix unchanged. -/
@[simp, scoped grind =]
theorem compactedMergeLog_nil {Cmd : Type*} (snapIdx : ℕ) (log : List (LogEntry Cmd))
    (prevIdx : ℕ) : compactedMergeLog snapIdx log prevIdx [] = log := by
  unfold compactedMergeLog
  split_ifs <;> simp

/-- At snapshot boundary `0`, `compactedMergeLog` coincides with `mergeLog`. -/
@[simp, scoped grind =]
theorem compactedMergeLog_zero_snap {Cmd : Type*} (log : List (LogEntry Cmd))
    (prevIdx : ℕ) (entries : List (LogEntry Cmd)) :
    compactedMergeLog 0 log prevIdx entries = mergeLog log prevIdx entries := by
  cases prevIdx <;> simp [compactedMergeLog, mergeLog]

/-! ### Virtual full-log bridge lemmas -/

/-- `compactedLastIndex` of `fl.drop snapIdx` recovers `fl.length` when `snapIdx ≤ fl.length`. -/
@[scoped grind =]
theorem compactedLastIndex_drop {Cmd : Type*} {fl : List (LogEntry Cmd)} {snapIdx : ℕ}
    (h : snapIdx ≤ fl.length) : compactedLastIndex snapIdx (fl.drop snapIdx) = fl.length := by
  simp only [compactedLastIndex, List.length_drop]
  omega

/-- Above `snapIdx`, `compactedLogEntry?` on `fl.drop snapIdx` equals `logEntry? fl`. -/
@[scoped grind =]
theorem compactedLogEntry?_drop {Cmd : Type*} {fl : List (LogEntry Cmd)} {snapIdx idx : ℕ}
    (h : snapIdx < idx) : compactedLogEntry? snapIdx (fl.drop snapIdx) idx = logEntry? fl idx := by
  rw [compactedLogEntry?_of_gt _ h]
  obtain ⟨k, hk⟩ : ∃ k, idx - snapIdx = k + 1 := ⟨idx - snapIdx - 1, by omega⟩
  rw [hk, show idx = (snapIdx + k) + 1 by omega, logEntry?_succ, logEntry?_succ, List.getElem?_drop]

/-- At or above `snapIdx`, `compactedLogTerm` on `fl.drop snapIdx` equals `logTerm fl`. -/
@[scoped grind =]
theorem compactedLogTerm_drop {Cmd : Type*} {fl : List (LogEntry Cmd)} {snapIdx idx : ℕ}
    (h : snapIdx ≤ idx) :
    compactedLogTerm snapIdx (logTerm fl snapIdx) (fl.drop snapIdx) idx = logTerm fl idx := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · rw [compactedLogTerm_of_gt _ _ hlt]
    unfold logTerm
    have he := compactedLogEntry?_drop (fl := fl) hlt
    rw [compactedLogEntry?_of_gt _ hlt] at he
    rw [he]

/-- `compactedLastTerm` of `fl.drop snapIdx` equals `lastLogTerm fl` when `snapIdx ≤ fl.length`. -/
@[scoped grind =]
theorem compactedLastTerm_drop {Cmd : Type*} {fl : List (LogEntry Cmd)} {snapIdx : ℕ}
    (h : snapIdx ≤ fl.length) :
    compactedLastTerm snapIdx (logTerm fl snapIdx) (fl.drop snapIdx) = lastLogTerm fl := by
  unfold compactedLastTerm lastLogTerm
  rw [compactedLastIndex_drop h, compactedLogTerm_drop h]

/-- At or above `snapIdx`, `compactedLogMatchAt` on `fl.drop snapIdx` is equivalent to
`LogMatchAt fl`. -/
theorem compactedLogMatchAt_drop_iff {Cmd : Type*} {fl : List (LogEntry Cmd)}
    {snapIdx prevIdx prevTerm : ℕ} (hfl : snapIdx ≤ fl.length) (hge : snapIdx ≤ prevIdx) :
    compactedLogMatchAt snapIdx (logTerm fl snapIdx) (fl.drop snapIdx) prevIdx prevTerm ↔
      LogMatchAt fl prevIdx prevTerm := by
  rcases eq_or_lt_of_le hge with rfl | hlt
  · simp [compactedLogMatchAt, LogMatchAt, hfl]
  · have hterm : logTerm (fl.drop snapIdx) (prevIdx - snapIdx) = logTerm fl prevIdx := by
      have h1 := compactedLogTerm_drop (fl := fl) (le_of_lt hlt)
      rwa [compactedLogTerm_of_gt _ _ hlt] at h1
    simp only [compactedLogMatchAt, Nat.not_lt_of_gt hlt, Nat.ne_of_gt hlt, hlt, false_or,
      false_and, true_and, LogMatchAt, List.length_drop, hterm]
    omega

private lemma mergeSuffix_drop_of_prefix_match {Cmd : Type*} :
    ∀ (k : ℕ) (ex inc : List (LogEntry Cmd)),
      k ≤ ex.length →
      ex.take (min k inc.length) = inc.take (min k inc.length) →
      (mergeSuffix ex inc).drop k = mergeSuffix (ex.drop k) (inc.drop k)
  | 0, ex, inc, _, _ => by simp
  | k + 1, [], _, hk, _ => by simp at hk
  | k + 1, e :: es, [], _, _ => by simp
  | k + 1, e :: es, n :: ns, hk, htk => by
    have h0 : e = n := by
      have := congrArg List.head? htk
      simpa [Nat.succ_min_succ] using this
    subst h0
    have htail : es.take (min k ns.length) = ns.take (min k ns.length) := by
      simpa [Nat.succ_min_succ] using congrArg List.tail htk
    simpa [mergeSuffix] using mergeSuffix_drop_of_prefix_match k es ns (by simpa using hk) htail

/-- Dropping `snapIdx` from `mergeLog fl prevIdx entries` equals `compactedMergeLog` whenever
`fl` agrees with the incoming slice on any overlap up through `snapIdx`. -/
theorem compactedMergeLog_drop {Cmd : Type*} {fl entries : List (LogEntry Cmd)}
    {snapIdx prevIdx : ℕ} (hfl : snapIdx ≤ fl.length)
    (hoverlap : prevIdx ≤ snapIdx →
      (fl.drop prevIdx).take (min (snapIdx - prevIdx) entries.length) =
        entries.take (min (snapIdx - prevIdx) entries.length)) :
    (mergeLog fl prevIdx entries).drop snapIdx =
      compactedMergeLog snapIdx (fl.drop snapIdx) prevIdx entries := by
  by_cases hle : prevIdx ≤ snapIdx
  · have htake_len : (fl.take prevIdx).length = prevIdx := by
      rw [List.length_take, Nat.min_eq_left (le_trans hle hfl)]
    rw [compactedMergeLog, ite_eq_left_iff.mpr fun h => absurd hle h, mergeLog, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, htake_len]
    have hdrop := mergeSuffix_drop_of_prefix_match (snapIdx - prevIdx) (fl.drop prevIdx) entries
      ((List.length_drop ..).symm ▸ Nat.sub_le_sub_right hfl prevIdx) (hoverlap hle)
    rw [hdrop, List.drop_drop, Nat.add_sub_of_le hle]
  · have hgt : snapIdx < prevIdx := Nat.lt_of_not_le hle
    rw [compactedMergeLog, ite_eq_right_iff.mpr fun h => absurd h hle, mergeLog, mergeLog,
      List.drop_append, List.length_take, List.drop_drop, Nat.add_sub_of_le (le_of_lt hgt)]
    have hmin : snapIdx ≤ min prevIdx fl.length := le_min (le_of_lt hgt) hfl
    have hdrop_take : (fl.take prevIdx).drop snapIdx = (fl.drop snapIdx).take (prevIdx - snapIdx) :=
      List.drop_take
    rw [hdrop_take]
    have hsub : snapIdx - min prevIdx fl.length = 0 := Nat.sub_eq_zero_of_le hmin
    rw [hsub, List.drop_zero]

/-! ### Operational state, RPC messages, and `Cslib.LTS` for Raft with snapshots -/

/-- Ghost-free operational local state of a Raft server with log compaction (Ongaro and Ousterhout
Extended Version, §7, pp. 11-13, Figures 12-13). Persistent fields are `(currentTerm, votedFor,
snapshotIndex, snapshotTerm, snapshotState, log)`; volatile fields are `(role, votesGranted,
commitIndex, lastApplied, smState, matchIndex, nextIndex)`. -/
@[ext]
structure SnapServerState (P State Cmd : Type*) where
  /-- Latest term this server has seen (persistent; increases monotonically). -/
  currentTerm : ℕ
  /-- Candidate identifier that received this server's vote in `currentTerm` (persistent). -/
  votedFor : Option P
  /-- `lastIncludedIndex`: 1-based index of the last log entry replaced by the snapshot
  (persistent; `0` initially). -/
  snapshotIndex : ℕ
  /-- `lastIncludedTerm`: term of the `snapshotIndex` entry (persistent; `0` initially). -/
  snapshotTerm : ℕ
  /-- Persisted state machine state after executing all commands up through `snapshotIndex`
  (persistent; `spec.init` initially). -/
  snapshotState : State
  /-- Uncompacted log suffix holding virtual entries `snapshotIndex + 1, ...` (persistent). -/
  log : List (LogEntry Cmd)
  /-- Current server role (volatile; reset to `.follower` on `.restart`). -/
  role : ServerRole
  /-- Servers from which this server received `voteGranted = true` in `currentTerm` (volatile). -/
  votesGranted : Finset P
  /-- Highest virtual index known to be committed (volatile; reset to `snapshotIndex` on
  `.restart`). -/
  commitIndex : ℕ
  /-- Highest virtual index applied to `smState` (volatile; reset to `snapshotIndex` on
  `.restart`). -/
  lastApplied : ℕ
  /-- Current state machine state after applying entries `1..lastApplied` (volatile; reset to
  `snapshotState` on `.restart`). -/
  smState : State
  /-- Highest virtual index known to be replicated on each server (volatile, leader-only). -/
  matchIndex : P → ℕ
  /-- Next virtual index to send to each server (volatile, leader-only). -/
  nextIndex : P → ℕ

/-- RPC messages of Raft with log compaction (Figure 2 plus Figure 13 `InstallSnapshot` RPC with
atomic snapshot state payload). -/
inductive SnapMsg (P State Cmd : Type*) where
  /-- `RequestVote` RPC carrying candidate's virtual `(lastLogIndex, lastLogTerm)`. -/
  | requestVote (term : ℕ) (candidateId : P) (lastLogIndex : ℕ) (lastLogTerm : ℕ)
  /-- `RequestVote` reply from `voterId` to `candidateId` for `term`. -/
  | requestVoteReply (term : ℕ) (voterId : P) (candidateId : P) (voteGranted : Bool)
  /-- `AppendEntries` RPC from `leaderId` to `dst` starting after `(prevLogIndex, prevLogTerm)`. -/
  | appendEntries (term : ℕ) (leaderId : P) (dst : P) (prevLogIndex : ℕ) (prevLogTerm : ℕ)
      (entries : List (LogEntry Cmd)) (leaderCommit : ℕ)
  /-- `AppendEntries` reply from `followerId` to `leaderId` with replicated `matchIdx`. -/
  | appendEntriesReply (term : ℕ) (followerId : P) (leaderId : P)
      (success : Bool) (matchIdx : ℕ)
  /-- Atomic Figure-13 `InstallSnapshot` RPC carrying `(lastIncludedIndex, lastIncludedTerm,
  snapshotState)` in place of byte-chunk framing (`offset`, `data[]`, `done`). -/
  | installSnapshot (term : ℕ) (leaderId : P) (dst : P)
      (lastIncludedIndex : ℕ) (lastIncludedTerm : ℕ) (snapshotState : State)
  /-- Asynchronous `InstallSnapshot` reply carrying `success` and `lastIncludedIndex`. -/
  | installSnapshotReply (term : ℕ) (followerId : P) (leaderId : P)
      (success : Bool) (lastIncludedIndex : ℕ)
  deriving @[expose] DecidableEq

/-- Ghost-free global configuration of a Raft-with-snapshots cluster. -/
@[ext]
structure SnapState (P State Cmd : Type*) where
  /-- Currently in-flight RPC messages on the asynchronous network. -/
  msgs : Finset (SnapMsg P State Cmd)
  /-- Local operational state of each server. -/
  servers : P → SnapServerState P State Cmd

/-- Pointwise extensionality for `SnapState` across `msgs` and all server operational fields. -/
theorem SnapState.eq_of_fields {P State Cmd : Type*} {a b : SnapState P State Cmd}
    (hm : a.msgs = b.msgs)
    (hs : ∀ p : P,
      (a.servers p).currentTerm = (b.servers p).currentTerm ∧
      (a.servers p).votedFor = (b.servers p).votedFor ∧
      (a.servers p).snapshotIndex = (b.servers p).snapshotIndex ∧
      (a.servers p).snapshotTerm = (b.servers p).snapshotTerm ∧
      (a.servers p).snapshotState = (b.servers p).snapshotState ∧
      (a.servers p).log = (b.servers p).log ∧
      (a.servers p).role = (b.servers p).role ∧
      (a.servers p).votesGranted = (b.servers p).votesGranted ∧
      (a.servers p).commitIndex = (b.servers p).commitIndex ∧
      (a.servers p).lastApplied = (b.servers p).lastApplied ∧
      (a.servers p).smState = (b.servers p).smState ∧
      (∀ q : P, (a.servers p).matchIndex q = (b.servers p).matchIndex q) ∧
      (∀ q : P, (a.servers p).nextIndex q = (b.servers p).nextIndex q)) :
    a = b :=
  SnapState.ext hm (funext fun p =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hs p
    SnapServerState.ext h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (funext h12) (funext h13))

/-- Initial operational state of a single Raft server with empty snapshot at `spec.init`. -/
@[expose] def snapInitServer {P State Cmd Output : Type*}
    (spec : Consensus.SMRSpec State Cmd Output) : SnapServerState P State Cmd where
  currentTerm := 0
  votedFor := none
  snapshotIndex := 0
  snapshotTerm := 0
  snapshotState := spec.init
  log := []
  role := .follower
  votesGranted := ∅
  commitIndex := 0
  lastApplied := 0
  smState := spec.init
  matchIndex _ := 0
  nextIndex _ := 1

/-- Initial global configuration of a Raft-with-snapshots cluster. -/
@[expose] def snapInitState {P State Cmd Output : Type*}
    (spec : Consensus.SMRSpec State Cmd Output) : SnapState P State Cmd where
  msgs := ∅
  servers _ := snapInitServer spec

/-- Transition labels of the asynchronous Raft-with-snapshots LTS. -/
inductive SnapAction (P State Cmd : Type*) where
  /-- Server `p` times out, increments `currentTerm`, self-votes, and broadcasts `RequestVote`. -/
  | startElection (p : P)
  /-- Server `p` handles a `RequestVote` RPC from `candidateId`. -/
  | recvRequestVote (p : P) (term : ℕ) (candidateId : P) (lastLogIndex : ℕ) (lastLogTerm : ℕ)
  /-- Server `p` handles a `RequestVote` reply from `voterId`. -/
  | recvRequestVoteReply (p : P) (term : ℕ) (voterId : P) (voteGranted : Bool)
  /-- Candidate `p` with a strict majority of `votesGranted` becomes leader. -/
  | becomeLeader (p : P)
  /-- Leader `p` appends client command `cmd` at its current term. -/
  | clientRequest (p : P) (cmd : Cmd)
  /-- Leader `p` sends an `AppendEntries` RPC to `dst` with up to `count` entries when
  `snapshotIndex < nextIndex dst`. -/
  | sendAppendEntries (p dst : P) (count : ℕ)
  /-- Server `p` handles an `AppendEntries` RPC from `leaderId`. -/
  | recvAppendEntries (p : P) (term : ℕ) (leaderId : P) (prevLogIndex prevLogTerm : ℕ)
      (entries : List (LogEntry Cmd)) (leaderCommit : ℕ)
  /-- Server `p` handles an `AppendEntries` reply from `followerId`. -/
  | recvAppendEntriesReply (p : P) (term : ℕ) (followerId : P)
      (success : Bool) (matchIdx : ℕ)
  /-- Leader `p` advances its `commitIndex` to `k`. -/
  | advanceCommitIndex (p : P) (k : ℕ)
  /-- Server `p` applies the next committed log entry `lastApplied + 1` to `smState`. -/
  | applyNext (p : P)
  /-- Server `p` independently snapshots applied prefix up through `k`
  (`snapshotIndex < k ≤ lastApplied`, Figure 12). -/
  | takeSnapshot (p : P) (k : ℕ)
  /-- Leader `p` sends an `InstallSnapshot` RPC to lagging follower `dst`
  (`0 < snapshotIndex` and `nextIndex dst ≤ snapshotIndex`, Extended §7 p. 12). -/
  | sendInstallSnapshot (p dst : P)
  /-- Server `p` handles an `InstallSnapshot` RPC from `leaderId` (Figure 13 steps 1 and 5-8). -/
  | recvInstallSnapshot (p : P) (term : ℕ) (leaderId : P)
      (lastIncludedIndex lastIncludedTerm : ℕ) (snapshotState : State)
  /-- Server `p` handles an `InstallSnapshot` reply from `followerId`. -/
  | recvInstallSnapshotReply (p : P) (term : ℕ) (followerId : P)
      (success : Bool) (lastIncludedIndex : ℕ)
  /-- Server `p` crashes and recovers from persistent storage `(currentTerm, votedFor,
  snapshotIndex, snapshotTerm, snapshotState, log)`, resetting volatile state with
  `commitIndex := snapshotIndex`, `lastApplied := snapshotIndex`, `smState := snapshotState`. -/
  | restart (p : P)
  /-- Network drops in-flight packet `m`. -/
  | drop (m : SnapMsg P State Cmd)
  /-- Stuttering step leaving global state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

/-- Exact Figure-2 / §7 leader commit-advance guard on compacted state: leader `st` may advance
`commitIndex` to `k` when `commitIndex < k ≤ compactedLastIndex`, `compactedLogTerm = currentTerm`,
and a strict majority of servers have `matchIndex q ≥ k`. -/
@[expose] def SnapCanAdvanceCommit {P State Cmd : Type*} [Fintype P]
    (st : SnapServerState P State Cmd) (k : ℕ) : Prop :=
  st.role = .leader ∧
    st.commitIndex < k ∧
    k ≤ compactedLastIndex st.snapshotIndex st.log ∧
    compactedLogTerm st.snapshotIndex st.snapshotTerm st.log k = st.currentTerm ∧
    Fintype.card P < 2 * (Finset.univ.filter fun q => k ≤ st.matchIndex q).card

instance instDecidableSnapCanAdvanceCommit {P State Cmd : Type*} [Fintype P]
    (st : SnapServerState P State Cmd) (k : ℕ) : Decidable (SnapCanAdvanceCommit st k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Local transition for `startElection` on compacted server state. -/
@[expose] def SnapServerState.startElectionStep {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (p : P) :
    SnapServerState P State Cmd × SnapMsg P State Cmd :=
  let t' := st.currentTerm + 1
  ({ st with
      currentTerm := t'
      role := .candidate
      votedFor := some p
      votesGranted := {p} },
    .requestVote t' p (compactedLastIndex st.snapshotIndex st.log)
      (compactedLastTerm st.snapshotIndex st.snapshotTerm st.log))

/-- Stepping a snapshot server down to a follower upon observing a strictly higher term. -/
@[expose] def snapStepTermDown {P State Cmd : Type*} (st : SnapServerState P State Cmd)
    (term : ℕ) : SnapServerState P State Cmd :=
  if st.currentTerm < term then
    { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else st

/-- Local transition for `recvRequestVote` on compacted server state. -/
@[expose] def SnapServerState.recvRequestVoteStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (p : P) (term : ℕ) (cand : P)
    (candLastIdx candLastTerm : ℕ) : SnapServerState P State Cmd × SnapMsg P State Cmd :=
  let st₁ := snapStepTermDown st term
  if term = st₁.currentTerm ∧
      (st₁.votedFor = none ∨ st₁.votedFor = some cand) ∧
      LogUpToDate candLastTerm candLastIdx
        (compactedLastTerm st₁.snapshotIndex st₁.snapshotTerm st₁.log)
        (compactedLastIndex st₁.snapshotIndex st₁.log) then
    ({ st₁ with votedFor := some cand }, .requestVoteReply st₁.currentTerm p cand true)
  else
    (st₁, .requestVoteReply st₁.currentTerm p cand false)

/-- Local transition for `recvRequestVoteReply` on compacted server state. -/
@[expose] def SnapServerState.recvRequestVoteReplyStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (term : ℕ) (voter : P) (granted : Bool) :
    SnapServerState P State Cmd :=
  if st.currentTerm < term then
    { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else if term = st.currentTerm ∧ st.role = .candidate ∧ granted = true then
    { st with votesGranted := insert voter st.votesGranted }
  else st

/-- Local transition for `becomeLeader` on compacted server state. -/
@[expose] def SnapServerState.becomeLeaderStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (p : P) : SnapServerState P State Cmd :=
  let lastIdx := compactedLastIndex st.snapshotIndex st.log
  { st with
    role := .leader
    nextIndex := fun _ => lastIdx + 1
    matchIndex := fun q => if q = p then lastIdx else 0 }

/-- Local transition for `clientRequest` on compacted server state. -/
@[expose] def SnapServerState.clientRequestStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (p : P) (cmd : Cmd) : SnapServerState P State Cmd :=
  { st with
    log := st.log ++ [⟨st.currentTerm, cmd⟩]
    matchIndex := fun q =>
      if q = p then compactedLastIndex st.snapshotIndex st.log + 1 else st.matchIndex q }

/-- Outgoing `AppendEntries` packet constructed by leader `p` for follower `dst` (enabled when
`st.snapshotIndex < st.nextIndex dst`). -/
@[expose] def SnapServerState.makeAppendEntries {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (p dst : P) (count : ℕ) : SnapMsg P State Cmd :=
  let prevIdx := min (st.nextIndex dst - 1) (compactedLastIndex st.snapshotIndex st.log)
  .appendEntries st.currentTerm p dst prevIdx
    (compactedLogTerm st.snapshotIndex st.snapshotTerm st.log prevIdx)
    ((st.log.drop (prevIdx - st.snapshotIndex)).take count) st.commitIndex

/-- Local transition for `recvAppendEntries` on compacted server state. -/
@[expose] def SnapServerState.recvAppendEntriesStep {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (p : P) (term : ℕ) (leaderId : P)
    (prevLogIndex prevLogTerm : ℕ) (entries : List (LogEntry Cmd)) (leaderCommit : ℕ) :
    SnapServerState P State Cmd × SnapMsg P State Cmd :=
  let st₁ := snapStepTermDown st term
  if term < st₁.currentTerm then
    (st₁, .appendEntriesReply st₁.currentTerm p leaderId false 0)
  else if compactedLogMatchAt st₁.snapshotIndex st₁.snapshotTerm st₁.log
      prevLogIndex prevLogTerm then
    ({ st₁ with
        role := .follower
        log := compactedMergeLog st₁.snapshotIndex st₁.log prevLogIndex entries
        commitIndex := max st₁.commitIndex (min leaderCommit (prevLogIndex + entries.length)) },
      .appendEntriesReply st₁.currentTerm p leaderId true (prevLogIndex + entries.length))
  else
    ({ st₁ with role := .follower }, .appendEntriesReply st₁.currentTerm p leaderId false 0)

/-- Local transition for `recvAppendEntriesReply` on compacted server state. -/
@[expose] def SnapServerState.recvAppendEntriesReplyStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (term : ℕ) (follower : P) (success : Bool)
    (matchIdx : ℕ) : SnapServerState P State Cmd :=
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

/-- Local transition for `applyNext`: applies the committed command at `lastApplied + 1` to
`smState` using `spec.step`. -/
@[expose] def SnapServerState.applyNextStep {P State Cmd Output : Type*}
    (spec : Consensus.SMRSpec State Cmd Output) (st : SnapServerState P State Cmd) :
    SnapServerState P State Cmd :=
  match compactedLogEntry? st.snapshotIndex st.log (st.lastApplied + 1) with
  | some e =>
    { st with
      lastApplied := st.lastApplied + 1
      smState := (spec.step st.smState e.cmd).1 }
  | none => st

/-- Local transition for `takeSnapshot` at index `k` (`snapshotIndex < k ≤ lastApplied`, Figure
12): compacts entries `snapshotIndex + 1 .. k` into `(snapshotIndex, snapshotTerm, snapshotState)`
and drops them from the persistent suffix `log`. -/
@[expose] def SnapServerState.takeSnapshotStep {P State Cmd Output : Type*}
    (spec : Consensus.SMRSpec State Cmd Output) (st : SnapServerState P State Cmd) (k : ℕ) :
    SnapServerState P State Cmd :=
  let delta := k - st.snapshotIndex
  let newSnapState :=
    spec.execLogFrom st.snapshotState ((st.log.take delta).map LogEntry.cmd)
  { st with
    snapshotIndex := k
    snapshotTerm := compactedLogTerm st.snapshotIndex st.snapshotTerm st.log k
    snapshotState := newSnapState
    log := st.log.drop delta }

/-- Outgoing atomic `InstallSnapshot` packet constructed by leader `p` for follower `dst`. -/
@[expose] def SnapServerState.makeInstallSnapshot {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (p dst : P) : SnapMsg P State Cmd :=
  .installSnapshot st.currentTerm p dst st.snapshotIndex st.snapshotTerm st.snapshotState

/-- Local transition for `recvInstallSnapshot` (Extended Version Figure 13 receiver steps 1 and
5-8 with atomic `snapshotState` payload):
1. Reject if `term < currentTerm` (after stepping down if `currentTerm < term`).
2. Ignore stale snapshots with `lastIncludedIndex ≤ snapshotIndex` (replying with current term and
   `true` at `lastIncludedIndex` so the leader can advance `nextIndex`).
3. Step 6: if existing suffix contains an entry at `lastIncludedIndex` with matching term
   `lastIncludedTerm`, install the snapshot, retain the suffix strictly following
   `lastIncludedIndex`, and advance `commitIndex`/`lastApplied`/`smState` if behind
   `lastIncludedIndex`.
4. Steps 7-8: otherwise discard the entire suffix `log`, install the snapshot, and reset
   `commitIndex`, `lastApplied`, and `smState` to the snapshot. -/
@[expose] def SnapServerState.recvInstallSnapshotStep {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (p : P) (term : ℕ) (leaderId : P)
    (lastIncludedIndex lastIncludedTerm : ℕ) (snapState : State) :
    SnapServerState P State Cmd × SnapMsg P State Cmd :=
  let st₁ := snapStepTermDown st term
  if term < st₁.currentTerm then
    (st₁, .installSnapshotReply st₁.currentTerm p leaderId false 0)
  else if lastIncludedIndex ≤ st₁.snapshotIndex then
    ({ st₁ with role := .follower },
      .installSnapshotReply st₁.currentTerm p leaderId true lastIncludedIndex)
  else if lastIncludedIndex ≤ compactedLastIndex st₁.snapshotIndex st₁.log ∧
      compactedLogTerm st₁.snapshotIndex st₁.snapshotTerm st₁.log lastIncludedIndex =
        lastIncludedTerm then
    ({ st₁ with
        role := .follower
        snapshotIndex := lastIncludedIndex
        snapshotTerm := lastIncludedTerm
        snapshotState := snapState
        log := st₁.log.drop (lastIncludedIndex - st₁.snapshotIndex)
        commitIndex := max st₁.commitIndex lastIncludedIndex
        lastApplied := max st₁.lastApplied lastIncludedIndex
        smState := if st₁.lastApplied < lastIncludedIndex then snapState else st₁.smState },
      .installSnapshotReply st₁.currentTerm p leaderId true lastIncludedIndex)
  else
    ({ st₁ with
        role := .follower
        snapshotIndex := lastIncludedIndex
        snapshotTerm := lastIncludedTerm
        snapshotState := snapState
        log := []
        commitIndex := lastIncludedIndex
        lastApplied := lastIncludedIndex
        smState := snapState },
      .installSnapshotReply st₁.currentTerm p leaderId true lastIncludedIndex)

/-- Local transition for `recvInstallSnapshotReply` on leader or stepping-down server state. -/
@[expose] def SnapServerState.recvInstallSnapshotReplyStep {P State Cmd : Type*} [DecidableEq P]
    (st : SnapServerState P State Cmd) (term : ℕ) (follower : P) (success : Bool)
    (lastIncludedIndex : ℕ) : SnapServerState P State Cmd :=
  if st.currentTerm < term then
    { st with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else if term = st.currentTerm ∧ st.role = .leader ∧ success = true then
    { st with
      matchIndex := fun q =>
        if q = follower then max (st.matchIndex follower) lastIncludedIndex else st.matchIndex q
      nextIndex := fun q =>
        if q = follower then max (st.nextIndex follower) (lastIncludedIndex + 1)
        else st.nextIndex q }
  else st

/-- Local transition for crash-recovery `.restart` with snapshots: preserves persistent
`(currentTerm, votedFor, snapshotIndex, snapshotTerm, snapshotState, log)` while resetting volatile
fields (`role := .follower`, `votesGranted := ∅`, `commitIndex := snapshotIndex`,
`lastApplied := snapshotIndex`, `smState := snapshotState`, `matchIndex := 0`, `nextIndex := 1`). -/
@[expose] def SnapServerState.restartStep {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : SnapServerState P State Cmd :=
  { st with
    role := .follower
    votesGranted := ∅
    commitIndex := st.snapshotIndex
    lastApplied := st.snapshotIndex
    smState := st.snapshotState
    matchIndex := fun _ => 0
    nextIndex := fun _ => 1 }

/-- Crash-recovery preserves persistent `currentTerm`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_currentTerm {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.currentTerm = st.currentTerm := rfl

/-- Crash-recovery preserves persistent `votedFor`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_votedFor {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.votedFor = st.votedFor := rfl

/-- Crash-recovery preserves persistent `snapshotIndex`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_snapshotIndex {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.snapshotIndex = st.snapshotIndex := rfl

/-- Crash-recovery preserves persistent `snapshotTerm`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_snapshotTerm {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.snapshotTerm = st.snapshotTerm := rfl

/-- Crash-recovery preserves persistent `snapshotState`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_snapshotState {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.snapshotState = st.snapshotState := rfl

/-- Crash-recovery preserves persistent suffix `log`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_log {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.log = st.log := rfl

/-- Crash-recovery resets `role` to `.follower`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_role {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.role = .follower := rfl

/-- Crash-recovery clears `votesGranted`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_votesGranted {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.votesGranted = ∅ := rfl

/-- Crash-recovery resets `commitIndex` to `snapshotIndex`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_commitIndex {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.commitIndex = st.snapshotIndex := rfl

/-- Crash-recovery resets `lastApplied` to `snapshotIndex`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_lastApplied {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.lastApplied = st.snapshotIndex := rfl

/-- Crash-recovery resets `smState` to `snapshotState`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_smState {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) : st.restartStep.smState = st.snapshotState := rfl

/-- Crash-recovery resets every `matchIndex` entry to `0`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_matchIndex {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (q : P) : st.restartStep.matchIndex q = 0 := rfl

/-- Crash-recovery resets every `nextIndex` entry to `1`. -/
@[simp, scoped grind =]
theorem SnapServerState.restartStep_nextIndex {P State Cmd : Type*}
    (st : SnapServerState P State Cmd) (q : P) : st.restartStep.nextIndex q = 1 := rfl

/-- Enabling predicate for Raft-with-snapshots transitions. -/
@[expose] def snapEnabled {P State Cmd : Type*} [Fintype P]
    (s : SnapState P State Cmd) (act : SnapAction P State Cmd) : Prop :=
  match act with
  | .startElection p => (s.servers p).role ≠ .leader
  | .recvRequestVote _ term cand idx t => SnapMsg.requestVote term cand idx t ∈ s.msgs
  | .recvRequestVoteReply p term voter granted =>
    SnapMsg.requestVoteReply term voter p granted ∈ s.msgs
  | .becomeLeader p =>
    (s.servers p).role = .candidate ∧ Fintype.card P < 2 * (s.servers p).votesGranted.card
  | .clientRequest p _ => (s.servers p).role = .leader
  | .sendAppendEntries p dst _ =>
    (s.servers p).role = .leader ∧ p ≠ dst ∧
      (s.servers p).snapshotIndex < (s.servers p).nextIndex dst
  | .recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit =>
    p ≠ leader ∧
      SnapMsg.appendEntries term leader p prevIdx prevTerm entries leaderCommit ∈ s.msgs
  | .recvAppendEntriesReply p term follower success matchIdx =>
    SnapMsg.appendEntriesReply term follower p success matchIdx ∈ s.msgs
  | .advanceCommitIndex p k => SnapCanAdvanceCommit (s.servers p) k
  | .applyNext p => (s.servers p).lastApplied < (s.servers p).commitIndex
  | .takeSnapshot p k => (s.servers p).snapshotIndex < k ∧ k ≤ (s.servers p).lastApplied
  | .sendInstallSnapshot p dst =>
    (s.servers p).role = .leader ∧ p ≠ dst ∧
      0 < (s.servers p).snapshotIndex ∧
      (s.servers p).nextIndex dst ≤ (s.servers p).snapshotIndex
  | .recvInstallSnapshot p term leader lastIdx lastTerm snapState =>
    p ≠ leader ∧
      SnapMsg.installSnapshot term leader p lastIdx lastTerm snapState ∈ s.msgs
  | .recvInstallSnapshotReply p term follower success lastIdx =>
    SnapMsg.installSnapshotReply term follower p success lastIdx ∈ s.msgs
  | .restart _ => True
  | .drop m => m ∈ s.msgs
  | .stutter => True

instance instDecidableSnapEnabled {P State Cmd : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (s : SnapState P State Cmd) :
    (act : SnapAction P State Cmd) → Decidable (snapEnabled s act)
  | .startElection _ => inferInstanceAs (Decidable (_ ≠ _))
  | .recvRequestVote _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .recvRequestVoteReply _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .becomeLeader _ => inferInstanceAs (Decidable (_ ∧ _))
  | .clientRequest _ _ => inferInstanceAs (Decidable (_ = _))
  | .sendAppendEntries _ _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .recvAppendEntries _ _ _ _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvAppendEntriesReply _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .advanceCommitIndex p k => instDecidableSnapCanAdvanceCommit (s.servers p) k
  | .applyNext _ => inferInstanceAs (Decidable (_ < _))
  | .takeSnapshot _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .sendInstallSnapshot _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  | .recvInstallSnapshot _ _ _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvInstallSnapshotReply _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .restart _ => inferInstanceAs (Decidable True)
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))
  | .stutter => inferInstanceAs (Decidable True)

/-- Shared transition kernel parameterized by whether `.drop` erases packets from `msgs`. -/
@[expose] def snapStepCore {P State Cmd Output : Type*}
    [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (dropErases : Bool)
    (s : SnapState P State Cmd) (act : SnapAction P State Cmd) : SnapState P State Cmd :=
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
  | .applyNext p =>
    { s with
      servers := fun q => if q = p then (s.servers p).applyNextStep spec else s.servers q }
  | .takeSnapshot p k =>
    { s with
      servers := fun q => if q = p then (s.servers p).takeSnapshotStep spec k else s.servers q }
  | .sendInstallSnapshot p dst =>
    { s with msgs := insert ((s.servers p).makeInstallSnapshot p dst) s.msgs }
  | .recvInstallSnapshot p term leader lastIdx lastTerm snapState =>
    let res := (s.servers p).recvInstallSnapshotStep p term leader lastIdx lastTerm snapState
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvInstallSnapshotReply p term follower success lastIdx =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).recvInstallSnapshotReplyStep term follower success lastIdx
        else s.servers q }
  | .restart p =>
    { s with
      servers := fun q => if q = p then (s.servers p).restartStep else s.servers q }
  | .drop m =>
    if dropErases then { s with msgs := s.msgs.erase m } else s
  | .stutter => s

/-- Server whose local `SnapServerState` may be updated by `act`, or `none` if all servers remain
unchanged. -/
@[expose] def SnapAction.target? {P State Cmd : Type*} : SnapAction P State Cmd → Option P
  | .startElection p | .recvRequestVote p _ _ _ _ | .recvRequestVoteReply p _ _ _
  | .becomeLeader p | .clientRequest p _ | .recvAppendEntries p _ _ _ _ _ _
  | .recvAppendEntriesReply p _ _ _ _ | .advanceCommitIndex p _ | .applyNext p
  | .takeSnapshot p _ | .recvInstallSnapshot p _ _ _ _ _ | .recvInstallSnapshotReply p _ _ _ _
  | .restart p => some p
  | .sendAppendEntries _ _ _ | .sendInstallSnapshot _ _ | .drop _ | .stutter => none

/-- Any transition whose `target?` is not `some q` leaves server `q`'s local state unchanged. -/
theorem snapStepCore_servers_ne {P State Cmd Output : Type*}
    [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (dropErases : Bool)
    (s : SnapState P State Cmd) (act : SnapAction P State Cmd) {q : P}
    (hq : act.target? ≠ some q) :
    (snapStepCore spec dropErases s act).servers q = s.servers q := by
  cases act <;> simp only [SnapAction.target?, ne_eq, Option.some.injEq] at hq
  case drop =>
    dsimp only [snapStepCore]
    split_ifs <;> rfl
  all_goals simp [snapStepCore, Ne.symm hq]

/-- Operational transition function of Raft with log compaction and `InstallSnapshot`. -/
@[expose] def snapStep {P State Cmd Output : Type*}
    [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (s : SnapState P State Cmd)
    (act : SnapAction P State Cmd) : SnapState P State Cmd :=
  snapStepCore spec true s act

/-- Asynchronous labelled transition system (`Cslib.LTS`) of Raft with log compaction. -/
@[expose] def snapLts {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) :
    LTS (SnapState P State Cmd) (SnapAction P State Cmd) where
  Tr s act s' := snapEnabled s act ∧ s' = snapStep spec s act

instance instDeterministicSnapLts {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) :
    (snapLts (P := P) spec).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

/-- `SnapReachable spec s` holds when `s` is reachable from `snapInitState spec` in
`snapLts spec`. -/
@[expose] def SnapReachable {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (s : SnapState P State Cmd) : Prop :=
  (snapLts spec).CanReach (snapInitState spec) s

/-- Transitivity of multi-step reachability in `snapLts spec`. -/
theorem snapCanReach_trans {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    {spec : Consensus.SMRSpec State Cmd Output} {s₁ s₂ s₃ : SnapState P State Cmd}
    (h₁₂ : (snapLts spec).CanReach s₁ s₂) (h₂₃ : (snapLts spec).CanReach s₂ s₃) :
    (snapLts spec).CanReach s₁ s₃ :=
  h₁₂.elim fun xl hxl => h₂₃.elim fun yl hyl => ⟨xl ++ yl, LTS.MTr.comp (snapLts spec) hxl hyl⟩

/-- Transitivity of `SnapReachable` along multi-step executions. -/
theorem SnapReachable.trans {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    {spec : Consensus.SMRSpec State Cmd Output} {s s' : SnapState P State Cmd}
    (hs : SnapReachable spec s) (hreach : (snapLts spec).CanReach s s') :
    SnapReachable spec s' :=
  snapCanReach_trans hs hreach

/-- Cumulative finite set of packets emitted along execution trace `xl` from `snapInitState spec`
(ignoring `.drop` erasures). -/
@[expose] def snapTraceMsgs {P State Cmd Output : Type*}
    [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (xl : List (SnapAction P State Cmd)) :
    Finset (SnapMsg P State Cmd) :=
  (xl.foldl (snapStepCore spec false) (snapInitState spec)).msgs

/-! ### Commitment and application predicates -/

/-- Follower `q` has acknowledged replication of virtual index `k` to term-`t` leader `L` in
`msgs` via either a successful `AppendEntries` reply or a successful `InstallSnapshot` reply. -/
@[expose] def SnapReplicatedAck {P State Cmd : Type*} (msgs : Finset (SnapMsg P State Cmd))
    (t : ℕ) (q L : P) (k : ℕ) : Prop :=
  (∃ m, k ≤ m ∧ SnapMsg.appendEntriesReply t q L true m ∈ msgs) ∨
    (∃ m, k ≤ m ∧ SnapMsg.installSnapshotReply t q L true m ∈ msgs)

/-- Entry `e` at 1-based virtual index `i` is *committed in term `t`* relative to leader snapshot
state `s` and cumulative trace message set `msgs` when some server `L` leading in term `t` at `s`
holds `e` at uncompacted index `i` and holds a term-`t` entry at `k ≥ i` replicated across a strict
majority of servers via replies in `msgs`. -/
@[expose] def SnapCommittedAt {P State Cmd : Type*} [Fintype P]
    (msgs : Finset (SnapMsg P State Cmd)) (s : SnapState P State Cmd)
    (t i : ℕ) (e : LogEntry Cmd) : Prop :=
  ∃ L : P, (s.servers L).role = .leader ∧ (s.servers L).currentTerm = t ∧
    ∃ k : ℕ, i ≤ k ∧ k ≤ compactedLastIndex (s.servers L).snapshotIndex (s.servers L).log ∧
      compactedLogTerm (s.servers L).snapshotIndex (s.servers L).snapshotTerm
        (s.servers L).log k = t ∧
      (∃ Q : Finset P, Fintype.card P < 2 * Q.card ∧
        ∀ q ∈ Q, q = L ∨ SnapReplicatedAck msgs t q L k) ∧
      compactedLogEntry? (s.servers L).snapshotIndex (s.servers L).log i = some e

/-- Entry `e` at 1-based virtual index `i` is *committed in term `t`* along trace `xl` when some
prefix `xl₀ <+: xl` reaches a state `s₀` satisfying `SnapCommittedAt (snapTraceMsgs spec xl) s₀ t
i e` (capturing both post-step-down reply completion and later log compaction by the leader). -/
@[expose] def SnapCommittedInTrace {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    (spec : Consensus.SMRSpec State Cmd Output) (xl : List (SnapAction P State Cmd))
    (t i : ℕ) (e : LogEntry Cmd) : Prop :=
  ∃ (xl₀ : List (SnapAction P State Cmd)) (s₀ : SnapState P State Cmd),
    xl₀ <+: xl ∧ (snapLts spec).MTr (snapInitState spec) xl₀ s₀ ∧
    SnapCommittedAt (snapTraceMsgs spec xl) s₀ t i e

/-- Any `SnapCommittedAt` witness at the final state of a valid trace `xl` lifts to
`SnapCommittedInTrace`. -/
theorem SnapCommittedAt.toSnapCommittedInTrace {P State Cmd Output : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    {spec : Consensus.SMRSpec State Cmd Output} {xl : List (SnapAction P State Cmd)}
    {s : SnapState P State Cmd} (hmtr : (snapLts spec).MTr (snapInitState spec) xl s)
    {t i : ℕ} {e : LogEntry Cmd} (hcomm : SnapCommittedAt (snapTraceMsgs spec xl) s t i e) :
    SnapCommittedInTrace spec xl t i e :=
  ⟨xl, s, List.prefix_refl xl, hmtr, hcomm⟩

/-- Server `p` has explicitly applied entry `e` at uncompacted virtual index `i` in state `s`
(`1 ≤ i ≤ lastApplied` and `compactedLogEntry? ... i = some e`). -/
@[expose] def SnapAppliedAt {P State Cmd : Type*} (s : SnapState P State Cmd)
    (p : P) (i : ℕ) (e : LogEntry Cmd) : Prop :=
  1 ≤ i ∧ i ≤ (s.servers p).lastApplied ∧
    compactedLogEntry? (s.servers p).snapshotIndex (s.servers p).log i = some e

instance instDecidableSnapAppliedAt {P State Cmd : Type*} [DecidableEq Cmd]
    (s : SnapState P State Cmd) (p : P) (i : ℕ) (e : LogEntry Cmd) :
    Decidable (SnapAppliedAt s p i e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Cslib.Distributed.Raft
