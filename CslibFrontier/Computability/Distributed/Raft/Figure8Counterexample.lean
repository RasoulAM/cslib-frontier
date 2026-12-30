/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Raft Figure-8 Counterexample (Omitting the Current-Term Commit Rule)

Formalizes the counterexample of [OngaroOusterhout2014] (§5.4.2, Figure 8 (a)→(b)→(c)→(d),
p. 312) on `Fin 5` servers (`0..4` corresponding to `S1..S5`) within the fixed-cluster
crash-recovery Figure-2 Raft formalization (explicit client state-machine execution `lastApplied`,
universal fair/timed post-GST liveness §5.6, §6 membership changes, and §7 log compaction remain
open under `#23389`), demonstrating that Raft's current-term commit guard
(`logTerm st.log k = st.currentTerm`) is **necessary** for both Leader Completeness and State
Machine Safety.

**Figure-2 / Figure-8 transition fidelity:** Every step in the execution witness below uses
strictly Figure-2 / Figure-4 transitions (`raftEnabledCore`, where `.startElection p` is enabled
only for `.follower` and `.candidate`) together with genuine volatile crash-recovery restarts
(`.restart`, Figure 2, p. 308; §5.5, p. 313) matching literal Figure 8 (a)→(b)→(c)→(d) on p. 312:
in (a) `S1` (`0`) leads term 2, appends `⟨2, 20⟩`, and replicates it to `S2` (`1`); in (b) `S1`
crashes and recovers via `.restart 0` while `S5` (`4`) wins term 3 from `{S3, S4, S5}` and appends
`⟨3, 30⟩`; in (c) `S5` crashes and recovers via `.restart 4` while `S1` wins term 4 from
`{S1, S2, S3}`, replicates `⟨2, 20⟩` to `S3` (`2`), and executes the single buggy commit step
`.advanceCommitIndex 0 2`; and in (d) `S1` crashes and recovers via `.restart 0` while `S5` wins
term 5 with votes from `S2` (`1`), `S3` (`2`), `S4` (`3`), and itself (`{S2, S3, S4, S5}`),
overwrites `⟨2, 20⟩` on `S2` and `S3`, and commits `⟨3, 30⟩` at index 2. Only the single buggy
commit step `.advanceCommitIndex 0 2` relies on omitting the current-term check.

## Main definitions

* `Cslib.Distributed.Raft.RaftNoCurrentTermCommit`: the exact same Raft LTS as `raftLts` except
  that `advanceCommitIndex` omits the `logTerm st.log k = st.currentTerm` guard
  (`raftEnabledCore false`).
* `Cslib.Distributed.Raft.RaftNoCurrentTermReachable`: reachability in `RaftNoCurrentTermCommit`.

## Main results

* `Cslib.Distributed.Raft.exists_raft_figure8_safety_violation`: explicit reachable execution on
  `Fin 5` servers reproducing Figure 8 (a)→(b)→(c)→(d) (p. 312) in
  `RaftNoCurrentTermCommit`, where:
  1. `S1` (`0`) replicates a term-2 entry `⟨2, 20⟩` at index `2` to a majority `{S1, S2, S3}` in
     term `4` and commits it under the buggy rule (`AppliedAt s₁ 0 2 ⟨2, 20⟩`), while the exact
     guard rejects that commit (`¬ raftEnabled sPre (.advanceCommitIndex 0 2)`);
  2. `S5` (`4`), holding term-3 entry `⟨3, 30⟩` at index `2`, wins election in term `5` from
     majority `{S2, S3, S4, S5}` after `S1` crashes (`.restart 0`), overwrites `⟨2, 20⟩` on `S2`
     and `S3`, and commits `⟨3, 30⟩` at index `2` (`AppliedAt s₂ 4 2 ⟨3, 30⟩`), violating both
     Leader Completeness and State Machine Safety (`⟨2, 20⟩ ≠ ⟨3, 30⟩`).

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §5.4.2, Figure 8, p. 312
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Buggy Raft LTS omitting the current-term commit check -/

/-- Buggy Raft transition system identical to `raftLts` except that `advanceCommitIndex` omits
the current-term check (`requireCurrentTerm = false`; [OngaroOusterhout2014], Figure 2, p. 308 /
§5.4.2, p. 312). -/
@[expose] def RaftNoCurrentTermCommit {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    LTS (RaftState P V) (RaftAction P V) where
  Tr s act s' := raftEnabledCore false s act ∧ s' = raftStep s act

/-- Reachability from `raftInitState` in `RaftNoCurrentTermCommit`. -/
@[expose] def RaftNoCurrentTermReachable {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V] (s : RaftState P V) : Prop :=
  RaftNoCurrentTermCommit.CanReach raftInitState s

/-! ### Flat closure-normalizing trace checker on `Fin 5` -/

private def normServer (st : ServerState (Fin 5) ℕ) : ServerState (Fin 5) ℕ :=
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

private def normState (s : RaftState (Fin 5) ℕ) : RaftState (Fin 5) ℕ :=
  let s0 := normServer (s.servers 0)
  let s1 := normServer (s.servers 1)
  let s2 := normServer (s.servers 2)
  let s3 := normServer (s.servers 3)
  let s4 := normServer (s.servers 4)
  { s with servers := fun | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 }

private lemma fin5_funext {α : Type*} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g := by
  funext q
  rcases q with ⟨_ | _ | _ | _ | _ | _, _⟩
  exacts [h0, h1, h2, h3, h4, by omega]

private lemma normServer_eq (st : ServerState (Fin 5) ℕ) : normServer st = st :=
  ServerState.ext rfl rfl rfl rfl rfl rfl
    (fin5_funext rfl rfl rfl rfl rfl) (fin5_funext rfl rfl rfl rfl rfl)

private lemma normState_eq (s : RaftState (Fin 5) ℕ) : normState s = s :=
  RaftState.ext rfl (fin5_funext (normServer_eq _) (normServer_eq _) (normServer_eq _)
    (normServer_eq _) (normServer_eq _))

private def raftStepNorm (s : RaftState (Fin 5) ℕ) (act : RaftAction (Fin 5) ℕ) :
    RaftState (Fin 5) ℕ :=
  normState (raftStep s act)

private def validBuggyTrace (s : RaftState (Fin 5) ℕ) : List (RaftAction (Fin 5) ℕ) → Bool
  | [] => true
  | act :: rest => decide (raftEnabledCore false s act) && validBuggyTrace (raftStepNorm s act) rest

private def runBuggyTrace (s : RaftState (Fin 5) ℕ) (xl : List (RaftAction (Fin 5) ℕ)) :
    RaftState (Fin 5) ℕ :=
  xl.foldl raftStepNorm s

private lemma mTr_of_validBuggyTrace (s : RaftState (Fin 5) ℕ) (xl : List (RaftAction (Fin 5) ℕ))
    (hv : validBuggyTrace s xl = true) :
    RaftNoCurrentTermCommit.MTr s xl (runBuggyTrace s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [validBuggyTrace, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact LTS.MTr.stepL ⟨hv.1, normState_eq _⟩ (ih (raftStepNorm s act) hv.2)

/-! ### Explicit Figure-8 execution witness on `Fin 5` (`0 = S1 .. 4 = S5`) -/

private def fig8SetupActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Term 1: S4 (`3`) elected with `{0, 1, 3}`, appends `⟨1, 10⟩` at index 1, replicates to all 5
    .startElection 3
  , .recvRequestVote 0 1 3 0 0
  , .recvRequestVote 1 1 3 0 0
  , .drop (.requestVote 1 3 0 0)
  , .recvRequestVoteReply 3 1 0 true
  , .recvRequestVoteReply 3 1 1 true
  , .drop (.requestVoteReply 1 0 3 true)
  , .drop (.requestVoteReply 1 1 3 true)
  , .becomeLeader 3
  , .clientRequest 3 10
  , .sendAppendEntries 3 0 1
  , .recvAppendEntries 0 1 3 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 3 0 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 0 3 true 1)
  , .sendAppendEntries 3 1 1
  , .recvAppendEntries 1 1 3 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 3 1 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 1 3 true 1)
  , .sendAppendEntries 3 2 1
  , .recvAppendEntries 2 1 3 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 3 2 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 2 3 true 1)
  , .sendAppendEntries 3 4 1
  , .recvAppendEntries 4 1 3 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 3 4 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 4 3 true 1) ]

private def fig8PhaseAActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(a): Term 2, follower S1 (`0`) elected with `{0, 1, 2}`, appends `⟨2, 20⟩`,
    -- replicates only to S2 (`1`)
    .startElection 0
  , .recvRequestVote 1 2 0 1 1
  , .recvRequestVote 2 2 0 1 1
  , .drop (.requestVote 2 0 1 1)
  , .recvRequestVoteReply 0 2 1 true
  , .recvRequestVoteReply 0 2 2 true
  , .drop (.requestVoteReply 2 1 0 true)
  , .drop (.requestVoteReply 2 2 0 true)
  , .becomeLeader 0
  , .clientRequest 0 20
  , .sendAppendEntries 0 1 1
  , .recvAppendEntries 1 2 0 1 1 [⟨2, 20⟩] 0
  , .drop (.appendEntries 2 0 1 1 1 [⟨2, 20⟩] 0)
  , .drop (.appendEntriesReply 2 1 0 true 2) ]

private def fig8PhaseBActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(b): S1 (`0`) crashes and recovers (`.restart 0`); Term 3, S5 (`4`) elected with
    -- `{2, 3, 4}` and appends `⟨3, 30⟩` at index 2
    .restart 0
  , .startElection 4
  , .drop (.requestVote 2 4 1 1)
  , .startElection 4
  , .recvRequestVote 2 3 4 1 1
  , .recvRequestVote 3 3 4 1 1
  , .drop (.requestVote 3 4 1 1)
  , .recvRequestVoteReply 4 3 2 true
  , .recvRequestVoteReply 4 3 3 true
  , .drop (.requestVoteReply 3 2 4 true)
  , .drop (.requestVoteReply 3 3 4 true)
  , .becomeLeader 4
  , .clientRequest 4 30 ]

private def fig8PhaseCActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(c): S5 (`4`) crashes and recovers (`.restart 4`); Term 4, S1 (`0`) elected with
    -- `{0, 1, 2}` and replicates `⟨2, 20⟩` to S3 (`2`)
    .restart 4
  , .startElection 0
  , .drop (.requestVote 3 0 2 2)
  , .startElection 0
  , .recvRequestVote 1 4 0 2 2
  , .recvRequestVote 2 4 0 2 2
  , .drop (.requestVote 4 0 2 2)
  , .recvRequestVoteReply 0 4 1 true
  , .recvRequestVoteReply 0 4 2 true
  , .drop (.requestVoteReply 4 1 0 true)
  , .drop (.requestVoteReply 4 2 0 true)
  , .becomeLeader 0
  , .sendAppendEntries 0 1 0
  , .recvAppendEntries 1 4 0 2 2 [] 0
  , .drop (.appendEntries 4 0 1 2 2 [] 0)
  , .recvAppendEntriesReply 0 4 1 true 2
  , .drop (.appendEntriesReply 4 1 0 true 2)
  , .sendAppendEntries 0 2 0
  , .recvAppendEntries 2 4 0 2 2 [] 0
  , .drop (.appendEntries 4 0 2 2 2 [] 0)
  , .recvAppendEntriesReply 0 4 2 false 0
  , .drop (.appendEntriesReply 4 2 0 false 0)
  , .sendAppendEntries 0 2 1
  , .recvAppendEntries 2 4 0 1 1 [⟨2, 20⟩] 0
  , .drop (.appendEntries 4 0 2 1 1 [⟨2, 20⟩] 0)
  , .recvAppendEntriesReply 0 4 2 true 2
  , .drop (.appendEntriesReply 4 2 0 true 2) ]

private def fig8PhaseD1Actions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(d): S1 (`0`) crashes and recovers (`.restart 0`); Term 5, S5 (`4`) elected with
    -- votes from `{1, 2, 3, 4}` (`S2, S3, S4, S5`) and backtracks `nextIndex` on S2/S3
    .restart 0
  , .startElection 4
  , .drop (.requestVote 4 4 2 3)
  , .startElection 4
  , .recvRequestVote 1 5 4 2 3
  , .recvRequestVote 2 5 4 2 3
  , .recvRequestVote 3 5 4 2 3
  , .drop (.requestVote 5 4 2 3)
  , .recvRequestVoteReply 4 5 1 true
  , .recvRequestVoteReply 4 5 2 true
  , .recvRequestVoteReply 4 5 3 true
  , .drop (.requestVoteReply 5 1 4 true)
  , .drop (.requestVoteReply 5 2 4 true)
  , .drop (.requestVoteReply 5 3 4 true)
  , .becomeLeader 4
  , .sendAppendEntries 4 1 0
  , .recvAppendEntries 1 5 4 2 3 [] 0
  , .drop (.appendEntries 5 4 1 2 3 [] 0)
  , .recvAppendEntriesReply 4 5 1 false 0
  , .drop (.appendEntriesReply 5 1 4 false 0)
  , .sendAppendEntries 4 2 0
  , .recvAppendEntries 2 5 4 2 3 [] 0
  , .drop (.appendEntries 5 4 2 2 3 [] 0)
  , .recvAppendEntriesReply 4 5 2 false 0
  , .drop (.appendEntriesReply 5 2 4 false 0) ]

private def fig8PhaseD2Actions : List (RaftAction (Fin 5) ℕ) :=
  [ .sendAppendEntries 4 1 1
  , .recvAppendEntries 1 5 4 1 1 [⟨3, 30⟩] 0
  , .drop (.appendEntries 5 4 1 1 1 [⟨3, 30⟩] 0)
  , .recvAppendEntriesReply 4 5 1 true 2
  , .drop (.appendEntriesReply 5 1 4 true 2)
  , .sendAppendEntries 4 2 1
  , .recvAppendEntries 2 5 4 1 1 [⟨3, 30⟩] 0
  , .drop (.appendEntries 5 4 2 1 1 [⟨3, 30⟩] 0)
  , .recvAppendEntriesReply 4 5 2 true 2
  , .drop (.appendEntriesReply 5 2 4 true 2)
  -- S5 (`4`) appends term-5 entry `⟨5, 50⟩`, replicates to `{1, 2, 4}`, and commits through 3
  , .clientRequest 4 50
  , .sendAppendEntries 4 1 1
  , .recvAppendEntries 1 5 4 2 3 [⟨5, 50⟩] 0
  , .drop (.appendEntries 5 4 1 2 3 [⟨5, 50⟩] 0)
  , .recvAppendEntriesReply 4 5 1 true 3
  , .drop (.appendEntriesReply 5 1 4 true 3)
  , .sendAppendEntries 4 2 1
  , .recvAppendEntries 2 5 4 2 3 [⟨5, 50⟩] 0
  , .drop (.appendEntries 5 4 2 2 3 [⟨5, 50⟩] 0)
  , .recvAppendEntriesReply 4 5 2 true 3
  , .drop (.appendEntriesReply 5 2 4 true 3)
  , .advanceCommitIndex 4 3 ]

private def fig8State0 : RaftState (Fin 5) ℕ := normState raftInitState
private def fig8State1 : RaftState (Fin 5) ℕ := runBuggyTrace fig8State0 fig8SetupActions
private def fig8State1Val : RaftState (Fin 5) ℕ where
  msgs := ∅
  servers
    | 0 => { currentTerm := 1, votedFor := some 3, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 1 => { currentTerm := 1, votedFor := some 3, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 1, votedFor := none, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 3 => { currentTerm := 1, votedFor := some 3, log := [⟨1, 10⟩], role := .leader,
             votesGranted := {0, 1, 3}, commitIndex := 0,
             matchIndex := fun | 3 => 1 | _ => 0, nextIndex := fun _ => 1 }
    | 4 => { currentTerm := 1, votedFor := none, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }

private def fig8StateA : RaftState (Fin 5) ℕ := runBuggyTrace fig8State1Val fig8PhaseAActions
private def fig8StateB : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateA fig8PhaseBActions
private def fig8StateBVal : RaftState (Fin 5) ℕ where
  msgs := ∅
  servers
    | 0 => { currentTerm := 2, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 1 => { currentTerm := 2, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 3 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun | 3 => 1 | _ => 0, nextIndex := fun _ => 1 }
    | 4 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩, ⟨3, 30⟩], role := .leader,
             votesGranted := {2, 3, 4}, commitIndex := 0,
             matchIndex := fun | 4 => 2 | _ => 0, nextIndex := fun _ => 2 }

private def fig8PreC : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateBVal fig8PhaseCActions
private def fig8StateC : RaftState (Fin 5) ℕ := raftStepNorm fig8PreC (.advanceCommitIndex 0 2)
private def fig8StateCVal : RaftState (Fin 5) ℕ where
  msgs := ∅
  servers
    | 0 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .leader,
             votesGranted := {0, 1, 2}, commitIndex := 2,
             matchIndex := fun | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 0,
             nextIndex := fun | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 }
    | 1 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 3 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun | 3 => 1 | _ => 0, nextIndex := fun _ => 1 }
    | 4 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩, ⟨3, 30⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }

private lemma fig8State1_eq : fig8State1 = fig8State1Val :=
  RaftState.eq_of_fields (by decide) (by decide)

private lemma fig8StateB_eq : fig8StateB = fig8StateBVal :=
  RaftState.eq_of_fields (by decide) (by decide)

private lemma fig8StateC_eq : fig8StateC = fig8StateCVal :=
  RaftState.eq_of_fields (by decide) (by decide)

private def fig8StateD1 : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateCVal fig8PhaseD1Actions
private def fig8StateD : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateD1 fig8PhaseD2Actions

/-- **Figure-8 Counterexample** ([OngaroOusterhout2014], §5.4.2, Figure 8, p. 312):
in the fixed-cluster crash-recovery Figure-2 Raft model (where `.startElection` is restricted to
followers and candidates and `.restart` resets volatile state while preserving persistent
`(currentTerm, votedFor, log)`), omitting the current-term commit check (`RaftNoCurrentTermCommit`)
admits a reachable execution on `Fin 5` servers (`raftInitState ⟶* sPre ⟶ s₁ ⟶* s₂`) using
genuine `.restart 0` and `.restart 4` crash-recovery steps matching Figure 8 (a)→(b)→(c)→(d):
* at `sPre`, `S1` (`0`) leads in term `4` and has replicated term-2 entry `⟨2, 20⟩` at index `2`
  to majority `{S1, S2, S3}`, so `RaftNoCurrentTermCommit` permits `.advanceCommitIndex 0 2`
  (`sPre ⟶ s₁`, giving `AppliedAt s₁ 0 2 ⟨2, 20⟩`), whereas exact `raftLts` rejects that
  transition (`¬ raftEnabled sPre (.advanceCommitIndex 0 2)`);
* subsequently, `S1` (`0`) crashes and recovers (`.restart 0`), and `S5` (`4`), holding term-3
  entry `⟨3, 30⟩` at index `2`, wins election in term `5` from `{S2, S3, S4, S5}`, overwrites
  `⟨2, 20⟩` on `S2` and `S3`, and commits `⟨3, 30⟩` at index `2` (`AppliedAt s₂ 4 2 ⟨3, 30⟩`),
  violating both Leader Completeness and State Machine Safety. -/
theorem exists_raft_figure8_safety_violation :
    ∃ (sPre s₁ s₂ : RaftState (Fin 5) ℕ) (p q : Fin 5) (i : ℕ) (e₁ e₂ : LogEntry ℕ),
      RaftNoCurrentTermReachable sPre ∧
      RaftNoCurrentTermCommit.Tr sPre (.advanceCommitIndex p i) s₁ ∧
      ¬ raftEnabled sPre (.advanceCommitIndex p i) ∧
      RaftNoCurrentTermCommit.CanReach s₁ s₂ ∧
      (s₁.servers p).role = .leader ∧
      (s₁.servers p).currentTerm = 4 ∧
      (s₂.servers q).role = .leader ∧
      (s₂.servers q).currentTerm = 5 ∧
      AppliedAt s₁ p i e₁ ∧
      AppliedAt s₂ q i e₂ ∧
      e₁ ≠ e₂ ∧
      e₁.cmd ≠ e₂.cmd := by
  have hm1 : RaftNoCurrentTermCommit.MTr raftInitState fig8SetupActions fig8State1Val := by
    rw [← normState_eq raftInitState, ← fig8State1_eq]
    exact mTr_of_validBuggyTrace fig8State0 fig8SetupActions (by decide)
  have hmB : RaftNoCurrentTermCommit.MTr fig8StateA fig8PhaseBActions fig8StateBVal := by
    rw [← fig8StateB_eq]
    exact mTr_of_validBuggyTrace fig8StateA fig8PhaseBActions (by decide)
  have hmPre := LTS.MTr.comp RaftNoCurrentTermCommit hm1
    (LTS.MTr.comp RaftNoCurrentTermCommit
      (mTr_of_validBuggyTrace fig8State1Val fig8PhaseAActions (by decide))
      (LTS.MTr.comp RaftNoCurrentTermCommit hmB
        (mTr_of_validBuggyTrace fig8StateBVal fig8PhaseCActions (by decide))))
  have hmD := LTS.MTr.comp RaftNoCurrentTermCommit
    (mTr_of_validBuggyTrace fig8StateCVal fig8PhaseD1Actions (by decide))
    (mTr_of_validBuggyTrace fig8StateD1 fig8PhaseD2Actions (by decide))
  exact ⟨fig8PreC, fig8StateCVal, fig8StateD, 0, 4, 2, ⟨2, 20⟩, ⟨3, 30⟩,
    ⟨_, hmPre⟩, ⟨by decide, fig8StateC_eq.symm.trans (normState_eq _)⟩,
    fun ⟨_, _, _, hct, _⟩ => absurd (hct rfl) (by decide), ⟨_, hmD⟩,
    by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    by decide, by decide⟩

end Cslib.Distributed.Raft
