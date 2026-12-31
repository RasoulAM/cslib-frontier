/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Raft.Basic

/-!
# Raft Consensus Operational Tests

Kernel-checked execution traces and concrete theorem instantiations for the fixed-cluster
crash-recovery Ongaro-Ousterhout Raft formalization
(`CslibFrontier.Computability.Distributed.Raft.Basic`):

* `Fin 3` computable `decide`-checked two-phase execution (`sMid`, `sEnd`) exercising election,
  client append, replication, packet drop, commit advancement, and heartbeat dissemination, with
  concrete applications of `raft_leaderAppendOnly`, `raft_logMatching`,
  `raft_appliedAt_mono_of_noRestart`, `raft_committed_log_durable`,
  `raft_sole_candidate_elects_and_commits`, and `raft_leaderCompleteness`.
* Crash-recovery `.restart` boundary witness on `Fin 3` showing volatile `commitIndex` resets to
  `0` (falsifying unconditional `AppliedAt` persistence across restarts) while persistent
  `(currentTerm, votedFor, log)` and committed entries survive via `raft_committed_log_durable`.
* Reverse-order (`s₂ ⟶* s₁`) `Fin 5` witness for `raft_leaderCompleteness`.
* `Fin 3` post-step-down commitment witness showing `CommittedInTrace` and `raft_leaderCompleteness`
  capture a §5.3 commit whose majority `appendEntriesReply` completes after the term-1 leader has
  already stepped down to term 2 (where single-state `CommittedAt` at the end state fails).
* Reachable empty-heartbeat (`count = 0`) and 1-entry partial-batch (`count = 1`) execution on
  `Fin 3` with `matchIdx < leaderCommit` and a diverging uncommitted follower tail, using strictly
  Figure-2 transitions.
* Negative destination-isolation witness for `RaftMsg.appendEntries`, negative leader
  `.startElection` witness, negative `LogUpToDate` vote-rejection witness, and boundary cluster
  witnesses for `Empty` (`n = 0`), `Fin 1` (`n = 1`), and `Fin 2` (`n = 2`, split-vote stalemate
  and 2-of-2 commit).
* Cross-module integration tests exercising all surfaces re-exported through
  `CslibFrontier.Computability.Distributed.Raft.Basic`: client SMR execution, deduplication,
  ReadIndex freshness, Herlihy-Wing linearizability, sequential consistency, and the stale-read
  counterexample (`ClientSM`, `Linearizability`); universal fair-execution and timed post-GST
  liveness with split-vote livelock and heartbeat-timeout counterexamples (`FairLiveness`,
  `TimedLiveness`); joint-consensus quorum algebra, fixed-cluster embedding, removed-leader
  step-down, and Figure-10 split-brain (`Reconfig.*`); and compacted-log / `InstallSnapshot`
  safety and snapshot-restart replay equivalence (`Snapshot.*`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Raft

open Cslib Cslib.Distributed.Raft

private def checkRaftStepWith {P : Type*} [Fintype P] [DecidableEq P]
    (step : RaftState P ℕ → RaftAction P ℕ → RaftState P ℕ)
    (p : Bool × RaftState P ℕ) (a : RaftAction P ℕ) : Bool × RaftState P ℕ :=
  (p.1 && decide (raftEnabled p.2 a), step p.2 a)

private abbrev checkRaftStep {P : Type*} [Fintype P] [DecidableEq P] :=
  checkRaftStepWith (P := P) raftStep

private lemma checkRaftStep_false {P : Type*} [Fintype P] [DecidableEq P]
    (step : RaftState P ℕ → RaftAction P ℕ → RaftState P ℕ)
    (xl : List (RaftAction P ℕ)) (s : RaftState P ℕ) :
    (xl.foldl (checkRaftStepWith step) (false, s)).1 = false := by
  induction xl generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma mTr_of_checkRaftStepWith {P : Type*} [Fintype P] [DecidableEq P]
    {step : RaftState P ℕ → RaftAction P ℕ → RaftState P ℕ}
    (hstep : ∀ s a, step s a = raftStep s a)
    (xl : List (RaftAction P ℕ)) (s : RaftState P ℕ)
    (hv : (xl.foldl (checkRaftStepWith step) (true, s)).1 = true) :
    raftLts.MTr s xl (xl.foldl step s) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a r ih =>
    cases hdec : decide (raftEnabled s a)
    · simp [checkRaftStepWith, hdec, checkRaftStep_false] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, hstep s a⟩
        (ih (step s a) (by simpa [checkRaftStepWith, hdec] using hv))

private lemma mTr_of_checkRaftStep {P : Type*} [Fintype P] [DecidableEq P]
    (xl : List (RaftAction P ℕ)) (s : RaftState P ℕ)
    (hv : (xl.foldl checkRaftStep (true, s)).1 = true) :
    raftLts.MTr s xl (xl.foldl raftStep s) :=
  mTr_of_checkRaftStepWith (fun _ _ => rfl) xl s hv

private def normServer3 (st : ServerState (Fin 3) ℕ) : ServerState (Fin 3) ℕ :=
  let m0 := st.matchIndex 0
  let m1 := st.matchIndex 1
  let m2 := st.matchIndex 2
  let n0 := st.nextIndex 0
  let n1 := st.nextIndex 1
  let n2 := st.nextIndex 2
  { st with
    matchIndex := fun | 0 => m0 | 1 => m1 | 2 => m2
    nextIndex := fun | 0 => n0 | 1 => n1 | 2 => n2 }

private def normState3 (s : RaftState (Fin 3) ℕ) : RaftState (Fin 3) ℕ :=
  let s0 := normServer3 (s.servers 0)
  let s1 := normServer3 (s.servers 1)
  let s2 := normServer3 (s.servers 2)
  { s with servers := fun | 0 => s0 | 1 => s1 | 2 => s2 }

private lemma normState3_eq (s : RaftState (Fin 3) ℕ) : normState3 s = s := by
  refine RaftState.ext rfl (funext fun p => ?_)
  have hsrv : ∀ st : ServerState (Fin 3) ℕ, normServer3 st = st := fun st => by
    refine ServerState.ext rfl rfl rfl rfl rfl rfl (funext fun q => ?_) (funext fun q => ?_) <;>
      rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
  rcases p with ⟨_ | _ | _ | n, hn⟩ <;> first | exact hsrv _ | omega

private def raftStep3 (s : RaftState (Fin 3) ℕ) (a : RaftAction (Fin 3) ℕ) :
    RaftState (Fin 3) ℕ :=
  normState3 (raftStep s a)

/-- End-to-end concrete `Fin 3` trace exercising `raft_leaderAppendOnly`, `raft_logMatching`,
`raft_appliedAt_mono_of_noRestart`, `raft_committed_log_durable`, `RaftReachable.trans`,
`raft_sole_candidate_elects_and_commits`, `mem_raftTraceMsgs_of_mem_msgs`, and
`raft_leaderCompleteness` with every premise concretely instantiated. -/
example :
    ∃ (sMid sEnd s' : RaftState (Fin 3) ℕ),
      RaftReachable sMid ∧
      raftLts.CanReach sMid sEnd ∧
      raftLts.CanReach sEnd s' ∧
      AppliedAt sMid 0 1 ⟨1, 100⟩ ∧
      AppliedAt sMid 1 1 ⟨1, 100⟩ ∧
      AppliedAt sEnd 0 1 ⟨1, 100⟩ ∧
      AppliedAt sEnd 2 2 ⟨1, 200⟩ ∧
      logEntry? (s'.servers 0).log 1 = some ⟨1, 100⟩ ∧
      (sMid.servers 0).log <+: (sEnd.servers 0).log ∧
      (sMid.servers 1).log.take 1 = (sEnd.servers 2).log.take 1 ∧
      (s'.servers 2).role = .leader ∧
      (s'.servers 2).currentTerm = 2 ∧
      logEntry? (s'.servers 2).log 1 = some ⟨1, 100⟩ ∧
      ∀ p ∈ ({0, 2} : Finset (Fin 3)), AppliedAt s' p 3 ⟨2, 300⟩ := by
  let phaseA : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1, .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0,
     .recvAppendEntriesReply 0 1 1 true 1, .drop (.appendEntries 1 0 1 0 0 [⟨1, 100⟩] 0),
     .advanceCommitIndex 0 1, .sendAppendEntries 0 1 0, .recvAppendEntries 1 1 0 1 1 [] 1,
     .drop (.appendEntries 1 0 1 1 1 [] 1)]
  let phaseB : List (RaftAction (Fin 3) ℕ) :=
    [.clientRequest 0 200, .sendAppendEntries 0 2 2,
     .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩, ⟨1, 200⟩] 1,
     .recvAppendEntriesReply 0 1 2 true 2, .advanceCommitIndex 0 2,
     .sendAppendEntries 0 2 0, .recvAppendEntries 2 1 0 2 1 [] 2]
  have hmA : raftLts.MTr raftInitState phaseA (phaseA.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep phaseA raftInitState (by decide)
  have hmB : raftLts.MTr (phaseA.foldl raftStep raftInitState) phaseB
      (phaseB.foldl raftStep (phaseA.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep phaseB (phaseA.foldl raftStep raftInitState) (by decide)
  obtain ⟨s', ⟨xl', hmtr'⟩, hrole, hterm, happ⟩ :=
    raft_sole_candidate_elects_and_commits (RaftReachable.trans ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩)
      (Q := {0, 2}) (by decide) (L := 2) (by decide) (by decide) (t := 2) (by decide) (by decide)
      300
  have hcomm : CommittedAt (raftTraceMsgs phaseA) (phaseA.foldl raftStep raftInitState) 1 1
      ⟨1, 100⟩ := by
    refine ⟨0, by decide, by decide, 1, le_refl 1, by decide, by decide,
      ⟨{0, 1}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hv1]
      exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hmA (by decide)⟩
  refine ⟨_, _, s', ⟨phaseA, hmA⟩, ⟨phaseB, hmB⟩, ⟨xl', hmtr'⟩, by decide, by decide,
    raft_appliedAt_mono_of_noRestart ⟨phaseA, hmA⟩ hmB (by decide) (by decide), by decide,
    raft_committed_log_durable ⟨phaseA, hmA⟩ (raftCanReach_trans ⟨phaseB, hmB⟩ ⟨xl', hmtr'⟩)
      (by decide),
    raft_leaderAppendOnly ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩ (t := 1) (by decide) (by decide),
    raft_logMatching ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩ (i := 1) (e₁ := ⟨1, 100⟩) (e₂ := ⟨1, 100⟩)
      (by decide) (by decide) rfl, hrole, hterm,
    raft_leaderCompleteness hmA
      (LTS.MTr.comp raftLts hmA (LTS.MTr.comp raftLts hmB hmtr'))
      (Or.inl (List.prefix_append _ _)) (hcomm.toCommittedInTrace hmA) ⟨hrole, hterm⟩ (by decide),
    happ⟩

/-- Reverse-order (`s₂ ⟶* s₁`) `Fin 5` witness for `raft_leaderCompleteness`: server `0` is elected
in term `1`, appends `⟨1, 100⟩`, and replicates it only to server `1`; server `1` then wins term `2`
via `{1, 3, 4}` (state `s₂`), appends `⟨2, 200⟩`, and steps down to a term-`3` follower before
server `0` completes term-`1` majority replication on `{0, 1, 2}` (state `s₁`). Applying
`raft_leaderCompleteness` with `xl₂ <+: xl₁` yields `logEntry? (s₂.servers 1).log 1 = some ⟨1, 100⟩`
even though server `1` is no longer leading at `s₁`. -/
example :
    ∃ (s₂ s₁ : RaftState (Fin 5) ℕ),
      RaftReachable s₂ ∧
      raftLts.CanReach s₂ s₁ ∧
      (s₂.servers 1).role = .leader ∧
      (s₂.servers 1).currentTerm = 2 ∧
      (s₁.servers 1).role = .follower ∧
      (s₁.servers 1).currentTerm = 3 ∧
      logEntry? (s₂.servers 1).log 1 = some ⟨1, 100⟩ := by
  let trace₂ : List (RaftAction (Fin 5) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVote 2 1 0 0 0,
     .recvRequestVoteReply 0 1 1 true, .recvRequestVoteReply 0 1 2 true, .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1,
     .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0,
     .startElection 1, .recvRequestVote 3 2 1 1 1, .recvRequestVote 4 2 1 1 1,
     .recvRequestVoteReply 1 2 3 true, .recvRequestVoteReply 1 2 4 true, .becomeLeader 1]
  let trace₃ : List (RaftAction (Fin 5) ℕ) :=
    [.clientRequest 1 200, .startElection 3, .recvRequestVote 1 3 3 0 0,
     .sendAppendEntries 0 2 1, .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩] 0]
  have hm₂ : raftLts.MTr raftInitState trace₂ (trace₂.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace₂ raftInitState (by decide)
  have hm₃ : raftLts.MTr (trace₂.foldl raftStep raftInitState) trace₃
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep trace₃ (trace₂.foldl raftStep raftInitState) (by decide)
  have hm₁ : raftLts.MTr raftInitState (trace₂ ++ trace₃)
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) :=
    LTS.MTr.comp raftLts hm₂ hm₃
  have hcomm : CommittedAt (raftTraceMsgs (trace₂ ++ trace₃))
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) 1 1 ⟨1, 100⟩ := by
    refine ⟨0, by decide, by decide, 1, le_refl 1, by decide, by decide,
      ⟨{0, 1, 2}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv12
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hv12 with rfl | hv2
      · exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hm₁ (by decide)⟩
      · rw [Finset.mem_singleton.mp hv2]
        exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hm₁ (by decide)⟩
  exact ⟨_, _, ⟨trace₂, hm₂⟩, ⟨trace₃, hm₃⟩, by decide, by decide, by decide, by decide,
    raft_leaderCompleteness hm₁ hm₂ (Or.inr (List.prefix_append _ _))
      (hcomm.toCommittedInTrace hm₁) (t' := 2) ⟨by decide, by decide⟩ (by decide)⟩

/-- Post-step-down commitment witness on `Fin 3` (Ongaro-Ousterhout §5.3): term-1 leader `0`
appends `⟨1, 10⟩` and sends `AppendEntries` to `1` (`xl₀`), then steps down to a term-2 follower
upon receiving `RequestVote` from stale candidate `2` (denying the vote via `LogUpToDate`) BEFORE
follower `1` processes the in-flight `AppendEntries` and emits the majority ack (`xlTail`).
At the end state `s₁`, no server leads in term 1 so single-state `CommittedAt` at `s₁` fails, yet
`CommittedInTrace (xl₀ ++ xlTail) 1 1 ⟨1, 10⟩` holds and `raft_leaderCompleteness` forces any
subsequent higher-term leader (`1` in term 3) to contain `⟨1, 10⟩` at index 1. -/
example :
    ∃ (s₁ s₂ : RaftState (Fin 3) ℕ) (xl₁ : List (RaftAction (Fin 3) ℕ)),
      raftLts.MTr raftInitState xl₁ s₁ ∧
      raftLts.CanReach s₁ s₂ ∧
      (s₁.servers 0).role = .follower ∧
      (s₁.servers 0).currentTerm = 2 ∧
      ¬ CommittedAt (raftTraceMsgs xl₁) s₁ 1 1 ⟨1, 10⟩ ∧
      CommittedInTrace xl₁ 1 1 ⟨1, 10⟩ ∧
      (s₂.servers 1).role = .leader ∧
      (s₂.servers 1).currentTerm = 3 ∧
      logEntry? (s₂.servers 1).log 1 = some ⟨1, 10⟩ := by
  let xl₀ : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 10, .sendAppendEntries 0 1 1]
  let xlTail : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 2, .drop (.requestVote 1 2 0 0),
     .startElection 2, .recvRequestVote 0 2 2 0 0,
     .drop (.requestVote 2 2 0 0), .recvAppendEntries 1 1 0 0 0 [⟨1, 10⟩] 0]
  have hm₀ : raftLts.MTr raftInitState xl₀ (xl₀.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep xl₀ raftInitState (by decide)
  have hmTail : raftLts.MTr (xl₀.foldl raftStep raftInitState) xlTail
      (xlTail.foldl raftStep (xl₀.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep xlTail (xl₀.foldl raftStep raftInitState) (by decide)
  have hm₁ : raftLts.MTr raftInitState (xl₀ ++ xlTail)
      (xlTail.foldl raftStep (xl₀.foldl raftStep raftInitState)) :=
    LTS.MTr.comp raftLts hm₀ hmTail
  have hnot_at : ¬ CommittedAt (raftTraceMsgs (xl₀ ++ xlTail))
      (xlTail.foldl raftStep (xl₀.foldl raftStep raftInitState)) 1 1 ⟨1, 10⟩ := by
    rintro ⟨L, hrole, _⟩
    have hno : ∀ p : Fin 3,
        ((xlTail.foldl raftStep (xl₀.foldl raftStep raftInitState)).servers p).role ≠ .leader := by
      decide
    exact hno L hrole
  have hcomm : CommittedInTrace (xl₀ ++ xlTail) 1 1 ⟨1, 10⟩ := by
    refine ⟨xl₀, _, List.prefix_append _ _, hm₀, 0, by decide, by decide, 1, le_refl 1,
      by decide, by decide, ⟨{0, 1}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hv1]
      exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hm₁ (by decide)⟩
  obtain ⟨s₂, ⟨xl₂, hm₂⟩, hrole₂, hterm₂, _⟩ :=
    raft_sole_candidate_elects_and_commits ⟨xl₀ ++ xlTail, hm₁⟩ (Q := {1, 2}) (by decide)
      (L := 1) (by decide) (by decide) (t := 3) (by decide) (by decide) 20
  exact ⟨_, s₂, xl₀ ++ xlTail, hm₁, ⟨xl₂, hm₂⟩, by decide, by decide, hnot_at, hcomm,
    hrole₂, hterm₂, raft_leaderCompleteness hm₁ (LTS.MTr.comp raftLts hm₁ hm₂)
      (Or.inl (List.prefix_append _ _)) hcomm ⟨hrole₂, hterm₂⟩ (by decide)⟩

private def hbTrace1 : List (RaftAction (Fin 3) ℕ) :=
  [.startElection 1, .recvRequestVote 2 1 1 0 0, .recvRequestVoteReply 1 1 2 true,
   .drop (.requestVote 1 1 0 0), .drop (.requestVoteReply 1 2 1 true), .becomeLeader 1,
   .clientRequest 1 10, .sendAppendEntries 1 0 1, .recvAppendEntries 0 1 1 0 0 [⟨1, 10⟩] 0,
   .drop (.appendEntries 1 1 0 0 0 [⟨1, 10⟩] 0), .drop (.appendEntriesReply 1 0 1 true 1),
   .clientRequest 1 99,
   .startElection 0, .recvRequestVote 2 2 0 1 1, .recvRequestVoteReply 0 2 2 true,
   .drop (.requestVote 2 0 1 1), .drop (.requestVoteReply 2 2 0 true), .becomeLeader 0,
   .clientRequest 0 20,
   .startElection 2, .recvRequestVote 0 3 2 0 0,
   .drop (.requestVote 3 2 0 0), .drop (.requestVoteReply 3 0 2 false)]

private def hbMidVal : RaftState (Fin 3) ℕ where
  msgs := ∅
  servers
    | 0 => { currentTerm := 3, votedFor := none, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun | 0 => 2 | _ => 0, nextIndex := fun _ => 2 }
    | 1 => { currentTerm := 1, votedFor := some 1, log := [⟨1, 10⟩, ⟨1, 99⟩], role := .leader,
             votesGranted := {1, 2}, commitIndex := 0,
             matchIndex := fun | 1 => 2 | _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 3, votedFor := some 2, log := [], role := .candidate,
             votesGranted := {2}, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }

private def hbTrace2 : List (RaftAction (Fin 3) ℕ) :=
  [.startElection 0, .recvRequestVote 2 4 0 2 2, .recvRequestVoteReply 0 4 2 true,
   .drop (.requestVote 4 0 2 2), .drop (.requestVoteReply 4 2 0 true), .becomeLeader 0,
   .clientRequest 0 30,
   .sendAppendEntries 0 2 0, .recvAppendEntries 2 4 0 2 2 [] 0,
   .recvAppendEntriesReply 0 4 2 false 0, .recvAppendEntriesReply 0 4 2 false 0,
   .drop (.appendEntries 4 0 2 2 2 [] 0), .drop (.appendEntriesReply 4 2 0 false 0),
   .sendAppendEntries 0 2 3, .recvAppendEntries 2 4 0 0 0 [⟨1, 10⟩, ⟨2, 20⟩, ⟨4, 30⟩] 0,
   .recvAppendEntriesReply 0 4 2 true 3,
   .drop (.appendEntries 4 0 2 0 0 [⟨1, 10⟩, ⟨2, 20⟩, ⟨4, 30⟩] 0),
   .drop (.appendEntriesReply 4 2 0 true 3),
   .advanceCommitIndex 0 3,
   .sendAppendEntries 0 1 0, .recvAppendEntries 1 4 0 2 2 [] 3,
   .recvAppendEntriesReply 0 4 1 false 0, .recvAppendEntriesReply 0 4 1 false 0,
   .drop (.appendEntries 4 0 1 2 2 [] 3), .drop (.appendEntriesReply 4 1 0 false 0),
   .sendAppendEntries 0 1 0, .recvAppendEntries 1 4 0 0 0 [] 3]

private def hbStateVal : RaftState (Fin 3) ℕ where
  msgs := {.appendEntries 4 0 1 0 0 [] 3, .appendEntriesReply 4 1 0 true 0}
  servers
    | 0 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩, ⟨4, 30⟩],
             role := .leader, votesGranted := {0, 2}, commitIndex := 3,
             matchIndex := fun | 0 => 3 | 1 => 0 | 2 => 3,
             nextIndex := fun | 0 => 3 | 1 => 1 | 2 => 4 }
    | 1 => { currentTerm := 4, votedFor := none, log := [⟨1, 10⟩, ⟨1, 99⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun | 1 => 2 | _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩, ⟨4, 30⟩],
             role := .follower, votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }

private lemma hbTrace1_valid :
    (hbTrace1.foldl (checkRaftStepWith raftStep3) (true, raftInitState)).1 = true := by
  decide

private lemma hbMid_eq : hbTrace1.foldl raftStep3 raftInitState = hbMidVal :=
  RaftState.eq_of_fields (by decide) (by decide)

private lemma hbTrace2_valid :
    (hbTrace2.foldl (checkRaftStepWith raftStep3) (true, hbMidVal)).1 = true := by
  decide

private lemma hbState_eq : hbTrace2.foldl raftStep3 hbMidVal = hbStateVal :=
  RaftState.eq_of_fields (by decide) (by decide)

/-- Reachable empty-heartbeat (`count = 0`, `matchIdx = 0 < leaderCommit = 3`) and 1-entry partial
batch (`count = 1`, `matchIdx = 1 < leaderCommit = 3`) witness on `Fin 3` using strictly Figure-2
transitions: follower `1` holds a diverging uncommitted tail `[⟨1, 10⟩, ⟨1, 99⟩]`, accepts both
RPCs, keeps its tail, and clamps `commitIndex` at `matchIdx` (`0` after the empty heartbeat, `1`
after the 1-entry batch) instead of advancing to `leaderCommit = 3` and committing `⟨1, 99⟩`. -/
example :
    ∃ (sHB sPart : RaftState (Fin 3) ℕ),
      RaftReachable sHB ∧
      raftLts.CanReach sHB sPart ∧
      RaftMsg.appendEntries 4 0 1 0 0 [] 3 ∈ sHB.msgs ∧
      RaftMsg.appendEntriesReply 4 1 0 true 0 ∈ sHB.msgs ∧
      (sHB.servers 1).log = [⟨1, 10⟩, ⟨1, 99⟩] ∧
      (sHB.servers 1).commitIndex = 0 ∧
      RaftMsg.appendEntries 4 0 1 0 0 [⟨1, 10⟩] 3 ∈ sPart.msgs ∧
      (sPart.servers 0).commitIndex = 3 ∧
      (sPart.servers 1).log = [⟨1, 10⟩, ⟨1, 99⟩] ∧
      (sPart.servers 1).commitIndex = 1 ∧
      AppliedAt sPart 1 1 ⟨1, 10⟩ ∧
      ¬ AppliedAt sPart 1 2 ⟨1, 99⟩ := by
  let tracePart : List (RaftAction (Fin 3) ℕ) :=
    [.sendAppendEntries 0 1 1, .recvAppendEntries 1 4 0 0 0 [⟨1, 10⟩] 3]
  have hstep3 : ∀ s a, raftStep3 s a = raftStep s a := fun _ _ => normState3_eq _
  have hm1 : raftLts.MTr raftInitState hbTrace1 hbMidVal :=
    hbMid_eq ▸ mTr_of_checkRaftStepWith hstep3 hbTrace1 raftInitState hbTrace1_valid
  have hm2 : raftLts.MTr hbMidVal hbTrace2 hbStateVal :=
    hbState_eq ▸ mTr_of_checkRaftStepWith hstep3 hbTrace2 hbMidVal hbTrace2_valid
  have hmPart : raftLts.MTr hbStateVal tracePart (tracePart.foldl raftStep3 hbStateVal) :=
    mTr_of_checkRaftStepWith hstep3 tracePart hbStateVal (by decide)
  refine ⟨hbStateVal, _, ⟨_, LTS.MTr.comp raftLts hm1 hm2⟩, ⟨tracePart, hmPart⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  rintro ⟨_, hle, _⟩
  exact absurd hle (by decide)

/-- Destination isolation for `RaftMsg.appendEntries`: after leader `0` sends an `AppendEntries`
RPC addressed solely to follower `1` (`.sendAppendEntries 0 1 1`), follower `1` is enabled to
receive it while follower `2` is not. -/
example :
    ∃ s : RaftState (Fin 3) ℕ,
      RaftReachable s ∧
      RaftMsg.appendEntries 1 0 1 0 0 [⟨1, 100⟩] 0 ∈ s.msgs ∧
      raftEnabled s (.recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0) ∧
      ¬ raftEnabled s (.recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩] 0) := by
  let trace : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1]
  have hm : raftLts.MTr raftInitState trace (trace.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  exact ⟨_, ⟨trace, hm⟩, by decide, by decide, by decide⟩

/-- Figure-2 / Figure-4 election guard: `.startElection` is disabled on an active `.leader` while
remaining enabled on a `.follower`. -/
example :
    ∃ s : RaftState (Fin 3) ℕ,
      RaftReachable s ∧
      (s.servers 0).role = .leader ∧
      ¬ raftEnabled s (.startElection 0) ∧
      (s.servers 1).role = .follower ∧
      raftEnabled s (.startElection 1) := by
  let trace : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .becomeLeader 0]
  have hm : raftLts.MTr raftInitState trace (trace.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  exact ⟨_, ⟨trace, hm⟩, by decide, by decide, by decide, by decide⟩

/-- Negative `LogUpToDate` vote-rejection witness (§5.4.1): server `0` holding `[⟨1, 10⟩]` receives
a higher-term `RequestVote` from stale candidate `2` (empty log `[]`), steps down to `.follower`
in term 2 with `votedFor = none`, and emits `voteGranted = false` (never `true`). -/
example :
    ∃ s : RaftState (Fin 3) ℕ,
      RaftReachable s ∧
      (s.servers 0).role = .follower ∧
      (s.servers 0).currentTerm = 2 ∧
      (s.servers 0).votedFor = none ∧
      RaftMsg.requestVoteReply 2 0 2 false ∈ s.msgs ∧
      RaftMsg.requestVoteReply 2 0 2 true ∉ s.msgs := by
  let trace : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 10, .startElection 2, .drop (.requestVote 1 2 0 0),
     .startElection 2, .recvRequestVote 0 2 2 0 0]
  have hm : raftLts.MTr raftInitState trace (trace.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  exact ⟨_, ⟨trace, hm⟩, by decide, by decide, by decide, by decide, by decide⟩

/-- Boundary `n = 0` (`Empty`) witness: no strict-majority quorum and no `CommittedInTrace` entry
exist on an empty cluster. -/
example :
    (∀ Q : Finset Empty, ¬ Fintype.card Empty < 2 * Q.card) ∧
    (∀ (xl : List (RaftAction Empty ℕ)) (t i : ℕ) (e : LogEntry ℕ),
      ¬ CommittedInTrace xl t i e) := by
  refine ⟨fun Q hQ => ?_, fun xl t i e h => ?_⟩
  · have : Q = ∅ := Finset.eq_empty_of_isEmpty Q
    simp [this] at hQ
  · obtain ⟨_, _, _, _, L, _⟩ := h
    exact L.elim

/-- Boundary `n = 1` (`Fin 1`) witness: the sole server `0` wins term 1 via self-vote `{0}`,
appends and commits `⟨1, 42⟩`, and cannot self-elect into term 2 while holding `.leader`. -/
example :
    ∃ s : RaftState (Fin 1) ℕ,
      RaftReachable s ∧
      (s.servers 0).role = .leader ∧
      (s.servers 0).currentTerm = 1 ∧
      AppliedAt s 0 1 ⟨1, 42⟩ ∧
      ¬ raftEnabled s (.startElection 0) := by
  let trace : List (RaftAction (Fin 1) ℕ) :=
    [.startElection 0, .becomeLeader 0, .clientRequest 0 42, .advanceCommitIndex 0 1]
  have hm : raftLts.MTr raftInitState trace (trace.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  exact ⟨_, ⟨trace, hm⟩, by decide, by decide, by decide, by decide⟩

/-- Boundary even `n = 2` (`Fin 2`) witnesses: (1) symmetric term-1 split vote prevents either
candidate from becoming leader (`¬ (2 < 2 * 1)`), while (2) a full 2-of-2 quorum elects `0` and
commits `⟨1, 7⟩` on both servers. -/
example :
    (∃ sSplit : RaftState (Fin 2) ℕ,
      RaftReachable sSplit ∧
      (sSplit.servers 0).role = .candidate ∧
      (sSplit.servers 1).role = .candidate ∧
      ¬ raftEnabled sSplit (.becomeLeader 0) ∧
      ¬ raftEnabled sSplit (.becomeLeader 1)) ∧
    (∃ sDone : RaftState (Fin 2) ℕ,
      RaftReachable sDone ∧
      AppliedAt sDone 0 1 ⟨1, 7⟩ ∧
      AppliedAt sDone 1 1 ⟨1, 7⟩) := by
  let traceSplit : List (RaftAction (Fin 2) ℕ) :=
    [.startElection 0, .startElection 1,
     .recvRequestVote 1 1 0 0 0, .recvRequestVote 0 1 1 0 0,
     .recvRequestVoteReply 0 1 1 false, .recvRequestVoteReply 1 1 0 false]
  let traceCommit : List (RaftAction (Fin 2) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .becomeLeader 0, .clientRequest 0 7, .sendAppendEntries 0 1 1,
     .recvAppendEntries 1 1 0 0 0 [⟨1, 7⟩] 0, .recvAppendEntriesReply 0 1 1 true 1,
     .advanceCommitIndex 0 1, .sendAppendEntries 0 1 0,
     .recvAppendEntries 1 1 0 1 1 [] 1]
  have hmSplit : raftLts.MTr raftInitState traceSplit (traceSplit.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep traceSplit raftInitState (by decide)
  have hmCommit : raftLts.MTr raftInitState traceCommit
      (traceCommit.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep traceCommit raftInitState (by decide)
  exact ⟨⟨_, ⟨traceSplit, hmSplit⟩, by decide, by decide, by decide, by decide⟩,
    ⟨_, ⟨traceCommit, hmCommit⟩, by decide, by decide⟩⟩

/-- Crash-recovery `.restart` boundary witness on `Fin 3` (Figure 2, p. 308; §5.5, p. 313): after
leader `0` commits `⟨1, 100⟩` (`AppliedAt sPre 0 1 ⟨1, 100⟩`), executing `.restart 0` resets all
volatile state (`role := .follower`, `votesGranted := ∅`, `commitIndex := 0`, `matchIndex := 0`,
`nextIndex := 1`) so `¬ AppliedAt sPost 0 1 ⟨1, 100⟩` (witnessing why `.restart p ∉ xl` is needed
in `raft_appliedAt_mono_of_noRestart`) and re-enables `.startElection 0`, while preserving
persistent `(currentTerm, votedFor, log)` and committed entries via `raft_committed_log_durable`. -/
example :
    ∃ (sPre sPost : RaftState (Fin 3) ℕ),
      RaftReachable sPre ∧
      raftLts.Tr sPre (.restart 0) sPost ∧
      AppliedAt sPre 0 1 ⟨1, 100⟩ ∧
      ¬ raftEnabled sPre (.startElection 0) ∧
      (sPost.servers 0).role = .follower ∧
      (sPost.servers 0).votesGranted = ∅ ∧
      (sPost.servers 0).commitIndex = 0 ∧
      (sPost.servers 0).matchIndex 0 = 0 ∧
      (sPost.servers 0).nextIndex 0 = 1 ∧
      ¬ AppliedAt sPost 0 1 ⟨1, 100⟩ ∧
      (sPost.servers 0).currentTerm = 1 ∧
      (sPost.servers 0).votedFor = some 0 ∧
      (sPost.servers 0).log = [⟨1, 100⟩] ∧
      logEntry? (sPost.servers 0).log 1 = some ⟨1, 100⟩ ∧
      raftEnabled sPost (.startElection 0) := by
  let trace : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .becomeLeader 0, .clientRequest 0 100, .sendAppendEntries 0 1 1,
     .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0, .recvAppendEntriesReply 0 1 1 true 1,
     .advanceCommitIndex 0 1]
  let sPre : RaftState (Fin 3) ℕ := trace.foldl raftStep raftInitState
  let sPost : RaftState (Fin 3) ℕ := raftStep sPre (.restart 0)
  have hmPre : raftLts.MTr raftInitState trace sPre :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  have htr : raftLts.Tr sPre (.restart 0) sPost := ⟨trivial, rfl⟩
  have hreach : raftLts.CanReach sPre sPost := ⟨[.restart 0], LTS.MTr.stepL htr LTS.MTr.refl⟩
  have hApp : AppliedAt sPre 0 1 ⟨1, 100⟩ := by decide
  refine ⟨sPre, sPost, ⟨trace, hmPre⟩, htr, hApp, by decide,
    by simp [sPost, raftStep, raftStepCore],
    by simp [sPost, raftStep, raftStepCore],
    by simp [sPost, raftStep, raftStepCore],
    by simp [sPost, raftStep, raftStepCore],
    by simp [sPost, raftStep, raftStepCore],
    fun ⟨_, hle, _⟩ => by simp [sPost, raftStep, raftStepCore] at hle,
    by decide, by decide, by decide,
    raft_committed_log_durable ⟨trace, hmPre⟩ hreach hApp,
    by decide⟩

/-! ### Cross-module integration tests via `Raft.Basic` -/

section BasicSurfaceIntegration

open Cslib.Distributed.Consensus Cslib.Distributed.ConcurrentObjects Cslib.ωSequence

private def addSpec : SMRSpec ℕ ℕ ℕ := ⟨0, fun st x => (st + x, st + x)⟩

private def checkHistStep3 (p : Bool × RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ)
    (a : RaftHistAction (Fin 3) (Fin 2) ℕ) : Bool × RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ :=
  (p.1 && decide (raftHistEnabled p.2 a), raftHistStep addSpec p.2 a)

private lemma mTr_of_checkHistStep3 :
    ∀ (xl : List (RaftHistAction (Fin 3) (Fin 2) ℕ))
      (s : RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ),
      (xl.foldl checkHistStep3 (true, s)).1 = true →
      (raftHistLts addSpec).MTr s xl (xl.foldl (raftHistStep addSpec) s)
  | [], _, _ => LTS.MTr.refl
  | a :: r, s, hv => by
    cases hdec : decide (raftHistEnabled s a)
    · have hfalse : ∀ (l : List (RaftHistAction (Fin 3) (Fin 2) ℕ)) st,
          (l.foldl checkHistStep3 (false, st)).1 = false :=
        fun l => l.rec (fun _ => rfl) fun _ _ ih _ => ih _
      simp [checkHistStep3, hdec, hfalse] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, rfl⟩
        (mTr_of_checkHistStep3 r (raftHistStep addSpec s a)
          (by simpa [checkHistStep3, hdec] using hv))

/-- Integration test for `ClientSM` + `Linearizability` via `Raft.Basic`: duplicate-retry
suppression (`raftSM_dedup_idempotent`), ReadIndex freshness (`raftSM_readIndex_ge_prior_commit`),
explicit `lastApplied` / `SMRSpec` execution (`raftSM_smState_eq_execLog`,
`raftSM_stateMachineSafety`), Herlihy-Wing linearizability (`raftSM_isLinearizable`), sequential
consistency, and the `Fin 3` stale-read negative witness (`exists_stale_read_without_heartbeat`). -/
example :
    (∃ sMid sTicket sEnd : RaftHistState (Fin 3) (Fin 2) ℕ ℕ ℕ,
      RaftHistReachable addSpec sEnd ∧
      sMid.sm.lastApplied 0 = 1 ∧ sMid.sm.smState 0 = 10 ∧
      sTicket.sm.lastApplied 0 = 2 ∧ sTicket.sm.smState 0 = 10 ∧
      (sMid.sm.raft.servers 0).commitIndex ≤ 2 ∧
      sEnd.sm.lastApplied 0 ≤ (sEnd.sm.raft.servers 0).commitIndex ∧
      sEnd.sm.smState 0 = addSpec.execLog (appliedEffectiveLog sEnd.sm 0) ∧
      IsLinearizable (raftSeqSpec addSpec) sEnd.history ∧
      IsSequentiallyConsistent (raftSeqSpec addSpec) sEnd.history) ∧
    (∃ sPre sPost : RaftHistState (Fin 3) (Fin 2) ℕ ℕ Unit,
      ¬ raftHistEnabled sPre (.returnRead 0 1) ∧
      ¬ IsLinearizable (raftSeqSpec (⟨0, fun _ v => (v, ())⟩ : SMRSpec ℕ ℕ Unit))
        sPost.history) := by
  let rAct : RaftAction (Fin 3) (RaftClientCmd (Fin 2) ℕ) → RaftHistAction (Fin 3) (Fin 2) ℕ :=
    fun a => .internal (.raft a)
  let t1 : List (RaftHistAction (Fin 3) (Fin 2) ℕ) :=
    [rAct (.startElection 0), rAct (.recvRequestVote 1 1 0 0 0),
     rAct (.recvRequestVoteReply 0 1 1 true), rAct (.becomeLeader 0),
     .invokeWrite 0 10, .submitWrite 0 0, .submitWrite 0 0, rAct (.sendAppendEntries 0 1 2),
     rAct (.recvAppendEntries 1 1 0 0 0 [⟨1, .clientOp 0 0 10⟩, ⟨1, .clientOp 0 0 10⟩] 0),
     rAct (.recvAppendEntriesReply 0 1 1 true 2), rAct (.advanceCommitIndex 0 2),
     .internal (.applyNext 0)]
  let t2 : List (RaftHistAction (Fin 3) (Fin 2) ℕ) :=
    [.internal (.applyNext 0), .returnWrite 0 0, .invokeRead 1, .startRead 0 1,
     .internal (.confirmReadHeartbeat 0 1 1)]
  let t3 : List (RaftHistAction (Fin 3) (Fin 2) ℕ) := [.returnRead 0 1]
  let sMid := t1.foldl (raftHistStep addSpec) (raftHistInitState addSpec)
  let sTicket := t2.foldl (raftHistStep addSpec) sMid
  let sEnd := t3.foldl (raftHistStep addSpec) sTicket
  have hm1 := mTr_of_checkHistStep3 t1 (raftHistInitState addSpec) (by decide)
  have hm2 := mTr_of_checkHistStep3 t2 sMid (by decide)
  have hm3 := mTr_of_checkHistStep3 t3 sTicket (by decide)
  have hmEnd := LTS.MTr.comp _ (LTS.MTr.comp _ hm1 hm2) hm3
  have hrMid := raftHist_sm_reachable (⟨t1, hm1⟩ : RaftHistReachable addSpec sMid)
  have hrEnd := raftHist_sm_reachable (⟨_, hmEnd⟩ : RaftHistReachable addSpec sEnd)
  have hdup := raftSM_dedup_idempotent hrMid (p := 0) (term := 1) (cid := 0) (seq := 0)
    (lastSeq := 0) (cmd := 10) (out := 10) (by decide) (by decide) (le_refl 0)
  have _ : (raftSMStep addSpec sMid.sm (.applyNext 0)).lastApplied 0 = 2 :=
    hdup.1.trans (by decide)
  have _ : (raftSMStep addSpec sMid.sm (.applyNext 0)).smState 0 = 10 :=
    hdup.2.1.trans (by decide)
  obtain ⟨smTr12, hsm12⟩ := raftHist_mTr_sm hm2
  have hri : (sMid.sm.raft.servers 0).commitIndex ≤ 2 :=
    raftSM_readIndex_ge_prior_commit hrMid ⟨smTr12, hsm12⟩ 0
      (L := 0) (cid := 1) (rt := ⟨1, 2, 0, {1, 0}⟩) (by decide) rfl (by decide)
  obtain ⟨smTrEnd, hsmEnd⟩ := raftHist_mTr_sm hmEnd
  have _ := raftSM_stateMachineSafety hsmEnd (t₁ := ⟨0, Nat.zero_lt_succ _⟩)
    (t₂ := ⟨smTrEnd.length, Nat.lt_succ_self _⟩) (p₁ := 0) (p₂ := 0)
    (by simp [raftSMTraceState, appliedEffectiveLog, raftSMInitState])
  have hlin := raftSM_isLinearizable addSpec ⟨_, hmEnd⟩
  obtain ⟨sPre, sPost, _, _, hdis, hnotLin⟩ := exists_stale_read_without_heartbeat
  exact ⟨⟨sMid, sTicket, sEnd, ⟨_, hmEnd⟩, by decide, by decide, by decide, by decide, hri,
    raftSM_lastApplied_le_commitIndex hrEnd 0, raftSM_smState_eq_execLog hrEnd 0,
    hlin, hlin.isSequentiallyConsistent⟩, ⟨sPre, sPost, hdis, hnotLin⟩⟩

/-- Integration test for `FairLiveness` via `Raft.Basic`: combines the `Fin 3` non-vacuity witness
`exists_fair_raft_omegaExecution` with `exists_max_logUpToDate_in_quorum`,
`raft_fair_election_liveness`, `raft_fair_commit_liveness`, and `exists_raft_splitVote_livelock`. -/
example :
    (∃ (ss : ωSequence (RaftState (Fin 3) Unit)) (xs : ωSequence (RaftAction (Fin 3) Unit))
      (k_lead k_comm : ℕ),
      raftLts.OmegaExecution ss xs ∧
      (∀ k, k_lead ≤ k → ((ss k).servers 0).role = .leader ∧ ((ss k).servers 0).currentTerm = 1) ∧
      (∀ p ∈ ({0, 1} : Finset (Fin 3)), ∀ k, k_comm ≤ k →
        AppliedAt (ss k) p (((ss 4).servers 0).log.length + 1) ⟨1, ()⟩)) ∧
    (∃ (ss : ωSequence (RaftState (Fin 2) Unit)) (xs : ωSequence (RaftAction (Fin 2) Unit)),
      raftLts.OmegaExecution ss xs ∧ ∀ n p, ((ss n).servers p).role ≠ .leader) := by
  obtain ⟨ss, xs, h0, hexec, hfair, hreq⟩ := exists_fair_raft_omegaExecution
  have hr0 : RaftReachable (ss 0) := h0 ▸ ⟨[], LTS.MTr.refl⟩
  have _ := exists_max_logUpToDate_in_quorum (Q := ({0, 1} : Finset (Fin 3))) (by decide) (ss 0)
  obtain ⟨k_lead, _, hlead⟩ := raft_fair_election_liveness hr0 hexec hfair
  obtain ⟨k_comm, _, hcomm⟩ := raft_fair_commit_liveness hr0 hexec hfair (by decide) hreq
  obtain ⟨ssL, xsL, _, hexecL, _, _, _, _, _, hnoLead, _⟩ := exists_raft_splitVote_livelock
  exact ⟨⟨ss, xs, k_lead, k_comm, hexec, hlead, hcomm⟩, ⟨ssL, xsL, hexecL, hnoLead⟩⟩

private def timed1Act : ℕ → RaftAction (Fin 1) Unit
  | 0 => .startElection 0
  | 1 => .becomeLeader 0
  | 2 => .clientRequest 0 ()
  | 3 => .advanceCommitIndex 0 1
  | _ => .stutter

private def timed1St : ℕ → RaftState (Fin 1) Unit
  | 0 => raftInitState
  | n + 1 => raftStep (timed1St n) (timed1Act n)

private lemma timed1St_ge4 : ∀ k, 4 ≤ k → timed1St k = timed1St 4 := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => rfl
  | succ d ih =>
    have hact : timed1Act (4 + d) = .stutter := by
      rw [Nat.add_comm]
      rfl
    change raftStep (timed1St (4 + d)) (timed1Act (4 + d)) = timed1St 4
    rw [hact, ih]
    rfl

/-- Integration test for `TimedLiveness` via `Raft.Basic`: exercises
`CausalDelayBounded.toMaxDelayBounded`, `raft_timed_postGST_election_bound`,
`raft_timed_postGST_commit_bound_caughtUp`, and `exists_raft_heartbeat_timeout_violation`. -/
example :
    (∃ (k_bl k_comm : ℕ),
      k_bl ≤ 3 ∧ k_comm ≤ 6 ∧
      (∀ k, k_bl + 1 ≤ k →
        ((timed1St k).servers 0).role = .leader ∧ ((timed1St k).servers 0).currentTerm = 1) ∧
      (∀ k, k_comm + 1 ≤ k → AppliedAt (timed1St k) 0 1 ⟨1, ()⟩)) ∧
    (∃ (ss : ωSequence (RaftState (Fin 2) Unit)) (xs : ωSequence (RaftAction (Fin 2) Unit))
      (clock : ωSequence ℕ),
      MaxDelayBounded ∅ 0 3 (raftTimedTrace ss xs clock) ∧
      ∃ k, 5 < k ∧ xs k = .startElection 1 ∧ clock k = 5) := by
  let ss : ωSequence (RaftState (Fin 1) Unit) := ωSequence.mk timed1St
  let xs : ωSequence (RaftAction (Fin 1) Unit) := ωSequence.mk timed1Act
  let ck : ωSequence ℕ := ωSequence.mk id
  have hexec : raftLts.OmegaExecution ss xs := fun n => by
    refine ⟨?_, rfl⟩
    match n with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => simp [xs, timed1Act, raftEnabled, raftEnabledCore]
  have hw : RaftPostStabilizationWindow (Finset.univ : Finset (Fin 1)) 0 1 0 ss xs :=
    ⟨by decide, Finset.mem_univ _, rfl, by decide,
      fun p _ => by
        obtain rfl : p = 0 := Subsingleton.elim p 0
        decide,
      fun p _ => by
        obtain rfl : p = 0 := Subsingleton.elim p 0
        decide,
      fun j _ p _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h,
      fun j hj p _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h hj,
      fun _ _ p _ hp0 => absurd (Subsingleton.elim p 0) hp0,
      fun j _ _ _ _ _ _ _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h,
      fun j _ _ _ _ _ _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h,
      fun j _ _ _ _ _ _ _ _ _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h,
      fun j _ _ _ _ _ _ _ h => by rcases j with _ | _ | _ | _ | j <;> simp [xs, timed1Act] at h⟩
  have hc : CausalDelayBounded (Finset.univ \ (Finset.univ : Finset (Fin 1))) 0 1 ss xs ck := by
    intro k env _ _ hsent
    rcases k with _ | _ | _ | _ | k <;> simp [xs, timed1Act, RaftActionEvent] at hsent
  have hmdb := hc.toMaxDelayBounded (fun _ _ h => h)
  have hr0 : RaftReachable (ss 0) := ⟨[], LTS.MTr.refl⟩
  obtain ⟨k_bl, _, hck_bl, hlead⟩ := raft_timed_postGST_election_bound hr0 hexec hw
    (fun _ _ h => h) (le_refl 0) hmdb (c_el := 1) fun k _ hen => by
      rcases k with _ | _ | _ | _ | k
      · exact ⟨1, by omega, le_rfl, rfl⟩
      · exact absurd hen (by decide)
      · exact absurd hen (by decide)
      · exact absurd hen (by decide)
      · rw [show ss (k + 4 + 1) = timed1St 4 from timed1St_ge4 _ (by omega)] at hen
        exact absurd hen (by decide)
  have hreact : RaftTimedCommitReacts (Finset.univ : Finset (Fin 1)) 0 0 0 1 ss xs ck :=
    ⟨fun _ _ _ p _ hp0 => absurd (Subsingleton.elim p 0) hp0, fun k idx _ hadv => by
      rcases k with _ | _ | _ | _ | k
      · exact absurd hadv.1 (by decide)
      · have h1 : 0 < idx := hadv.2.1
        have h2 : idx ≤ 0 := hadv.2.2.1
        omega
      · have hle : idx ≤ 1 := hadv.2.2.1
        exact ⟨3, by omega, le_rfl, 1, hle, rfl⟩
      · have h1 : 1 < idx := hadv.2.1
        have h2 : idx ≤ 1 := hadv.2.2.1
        omega
      · rw [show ss (k + 4 + 1) = timed1St 4 from timed1St_ge4 _ (by omega)] at hadv
        have h1 : 1 < idx := hadv.2.1
        have h2 : idx ≤ 1 := hadv.2.2.1
        omega⟩
  obtain ⟨k_comm, _, hck_comm, happ⟩ := raft_timed_postGST_commit_bound_caughtUp hr0 hexec hw
    (fun _ _ h => h) (le_refl 0) hc hreact (k_req := 2) (by omega) rfl
    (fun p _ hp0 => absurd (Subsingleton.elim p 0) hp0)
  obtain ⟨ssV, xsV, ckV, _, _, _, hmdbV, _, _, _, _, _, hviol⟩ :=
    exists_raft_heartbeat_timeout_violation 2 3 5 (by decide) (by decide)
  exact ⟨⟨k_bl, k_comm, hck_bl, hck_comm, hlead, fun k hk => happ 0 (Finset.mem_univ 0) k hk⟩,
    ⟨ssV, xsV, ckV, hmdbV, ⟨8 + 3, by omega, hviol.1, hviol.2.1⟩⟩⟩

private def reconfigStep5 (initCfg : RaftConfig (Fin 5))
    (s : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))) (a : ReconfigAction (Fin 5) ℕ) :
    RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5)) :=
  normFin5State (reconfigStep initCfg s a)

private def checkReconfig5 (initCfg : RaftConfig (Fin 5))
    (p : Bool × RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))) (a : ReconfigAction (Fin 5) ℕ) :
    Bool × RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5)) :=
  (p.1 && decide (reconfigEnabled initCfg p.2 a), reconfigStep5 initCfg p.2 a)

private lemma mTr_of_checkReconfig5 (initCfg : RaftConfig (Fin 5)) :
    ∀ (xl : List (ReconfigAction (Fin 5) ℕ))
      (s : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))),
      (xl.foldl (checkReconfig5 initCfg) (true, s)).1 = true →
      (reconfigLts initCfg).MTr s xl (xl.foldl (reconfigStep5 initCfg) s)
  | [], _, _ => LTS.MTr.refl
  | a :: r, s, hv => by
    cases hdec : decide (reconfigEnabled initCfg s a)
    · have hfalse : ∀ (l : List (ReconfigAction (Fin 5) ℕ)) st,
          (l.foldl (checkReconfig5 initCfg) (false, st)).1 = false :=
        fun l => l.rec (fun _ => rfl) fun _ _ ih _ => ih _
      simp [checkReconfig5, hdec, hfalse] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, normFin5State_eq _⟩
        (mTr_of_checkReconfig5 initCfg r (reconfigStep5 initCfg s a)
          (by simpa [checkReconfig5, hdec] using hv))

/-- Integration test for `Reconfig.*` via `Raft.Basic`: exercises quorum-overlap algebra,
fixed-cluster conservative embedding (`reconfig_embeds_fixed_raft`), `reconfig_electionSafety`,
`reconfig_no_disjoint_active_quorums`, `reconfig_leader_stepDown_on_removal`, and the Figure-10
unsafe direct-switch counterexample (`exists_direct_reconfig_split_brain`). -/
example :
    ((({0, 1} : Finset (Fin 5)) ∩ {1, 2} ∩ {0, 1, 2}).Nonempty) ∧
    ((({0, 1} : Finset (Fin 5)) ∩ {0, 2, 3} ∩ {0, 1, 2}).Nonempty) ∧
    (∃ sPre sPost : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5)),
      ReconfigReachable (.single ({0, 1, 2} : Finset (Fin 5))) sPre ∧
      (sPost.servers 0).role = .follower ∧
      ¬ reconfigEnabled (.single ({0, 1, 2} : Finset (Fin 5))) sPost (.startElection 0)) ∧
    (∃ (s : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))) (p₁ p₂ : Fin 5) (t : ℕ),
      DirectReconfigReachable (.single ({0, 1, 2} : Finset (Fin 5))) s ∧
      p₁ ≠ p₂ ∧ (s.servers p₁).role = .leader ∧ (s.servers p₁).currentTerm = t ∧
      (s.servers p₂).role = .leader ∧ (s.servers p₂).currentTerm = t) := by
  let cOld : Finset (Fin 5) := {0, 1, 2}
  let cNew : Finset (Fin 5) := {2, 3, 4}
  let initCfg : RaftConfig (Fin 5) := .single cOld
  let jointCfg : RaftConfig (Fin 5) := .joint cOld cNew
  let newCfg : RaftConfig (Fin 5) := .single cNew
  have hq1 := quorum_inter_single (C := cOld) (Q₁ := {0, 1}) (Q₂ := {1, 2}) (by decide) (by decide)
  have hq2 := quorum_inter_joint_left (C_old := cOld) (C_new := cNew) (Q₁ := {0, 1})
    (Q₂ := {0, 2, 3}) (by decide) (by decide)
  let fixTr : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .becomeLeader 0]
  have hfix : ReconfigReachable (.single (Finset.univ : Finset (Fin 3)))
      (liftState (fixTr.foldl raftStep raftInitState)) :=
    ReconfigReachable.of_raftReachable ⟨fixTr, mTr_of_checkRaftStep fixTr raftInitState (by decide)⟩
  have _ := reconfig_electionSafety hfix (LTS.CanReach.refl _ _) (p := 0) (q := 0) (t := 1)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have _ := reconfig_no_disjoint_active_quorums hfix (p := 0) (q := 0) (t := 1)
    (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    (Q₁ := {0, 1}) (Q₂ := {1, 2}) (by decide) (by decide)
  let eJ : LogEntry (ReconfigPayload ℕ (Fin 5)) := ⟨1, .config jointCfg⟩
  let eN : LogEntry (ReconfigPayload ℕ (Fin 5)) := ⟨1, .config newCfg⟩
  let migPre : List (ReconfigAction (Fin 5) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .drop (.requestVote 1 0 0 0),
     .recvRequestVoteReply 0 1 1 true, .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .proposeConfig 0 jointCfg, .sendAppendEntries 0 2 1, .recvAppendEntries 2 1 0 0 0 [eJ] 0,
     .drop (.appendEntries 1 0 2 0 0 [eJ] 0), .recvAppendEntriesReply 0 1 2 true 1,
     .drop (.appendEntriesReply 1 2 0 true 1), .sendAppendEntries 0 3 1,
     .recvAppendEntries 3 1 0 0 0 [eJ] 0, .drop (.appendEntries 1 0 3 0 0 [eJ] 0),
     .recvAppendEntriesReply 0 1 3 true 1, .drop (.appendEntriesReply 1 3 0 true 1),
     .advanceCommitIndex 0 1, .proposeConfig 0 newCfg, .sendAppendEntries 0 2 1,
     .recvAppendEntries 2 1 0 1 1 [eN] 1, .drop (.appendEntries 1 0 2 1 1 [eN] 1),
     .recvAppendEntriesReply 0 1 2 true 2, .drop (.appendEntriesReply 1 2 0 true 2),
     .sendAppendEntries 0 3 1, .recvAppendEntries 3 1 0 1 1 [eN] 1,
     .drop (.appendEntries 1 0 3 1 1 [eN] 1), .recvAppendEntriesReply 0 1 3 true 2,
     .drop (.appendEntriesReply 1 3 0 true 2)]
  let s0 : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5)) := normFin5State raftInitState
  let sPre := migPre.foldl (reconfigStep5 initCfg) s0
  let sPost := reconfigStep initCfg sPre (.advanceCommitIndex 0 2)
  have hmPre : (reconfigLts initCfg).MTr raftInitState migPre sPre := by
    rw [← normFin5State_eq raftInitState]
    exact mTr_of_checkReconfig5 initCfg migPre s0 (by decide)
  have hsd := reconfig_leader_stepDown_on_removal ⟨migPre, hmPre⟩
    (s' := sPost) ⟨by decide, rfl⟩ (by decide) (by decide)
  obtain ⟨_, _, s2, p1, p2, t, _, _, _, _, _, _, hr2, hl1, ht1, hl2, ht2, hne, _, _⟩ :=
    exists_direct_reconfig_split_brain
  exact ⟨hq1, hq2, ⟨sPre, sPost, ⟨migPre, hmPre⟩, hsd.2.1, hsd.2.2.1⟩,
    ⟨s2, p1, p2, t, hr2, hne, hl1, ht1, hl2, ht2⟩⟩

private def normSnapServer3 (st : SnapServerState (Fin 3) ℕ ℕ) : SnapServerState (Fin 3) ℕ ℕ :=
  let m0 := st.matchIndex 0
  let m1 := st.matchIndex 1
  let m2 := st.matchIndex 2
  let n0 := st.nextIndex 0
  let n1 := st.nextIndex 1
  let n2 := st.nextIndex 2
  { st with
    matchIndex := fun | 0 => m0 | 1 => m1 | 2 => m2
    nextIndex := fun | 0 => n0 | 1 => n1 | 2 => n2 }

private def normSnapState3 (s : SnapState (Fin 3) ℕ ℕ) : SnapState (Fin 3) ℕ ℕ :=
  let s0 := normSnapServer3 (s.servers 0)
  let s1 := normSnapServer3 (s.servers 1)
  let s2 := normSnapServer3 (s.servers 2)
  { s with servers := fun | 0 => s0 | 1 => s1 | 2 => s2 }

private lemma normSnapState3_eq (s : SnapState (Fin 3) ℕ ℕ) : normSnapState3 s = s := by
  cases s with
  | mk msgs servers =>
    dsimp only [normSnapState3]
    congr 1
    funext p
    have hsrv : ∀ st : SnapServerState (Fin 3) ℕ ℕ, normSnapServer3 st = st := fun st => by
      cases st
      dsimp only [normSnapServer3]
      congr 1 <;> funext q <;> rcases q with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega
    rcases p with ⟨_ | _ | _ | n, hn⟩ <;> first | exact hsrv _ | omega

private def snapStep3 (s : SnapState (Fin 3) ℕ ℕ) (a : SnapAction (Fin 3) ℕ ℕ) :
    SnapState (Fin 3) ℕ ℕ :=
  normSnapState3 (snapStep addSpec s a)

private def checkSnapStep3 (p : Bool × SnapState (Fin 3) ℕ ℕ) (a : SnapAction (Fin 3) ℕ ℕ) :
    Bool × SnapState (Fin 3) ℕ ℕ :=
  (p.1 && decide (snapEnabled p.2 a), snapStep3 p.2 a)

private lemma mTr_of_checkSnapStep3 :
    ∀ (xl : List (SnapAction (Fin 3) ℕ ℕ)) (s : SnapState (Fin 3) ℕ ℕ),
      (xl.foldl checkSnapStep3 (true, s)).1 = true →
      (snapLts addSpec).MTr s xl (xl.foldl snapStep3 s)
  | [], _, _ => LTS.MTr.refl
  | a :: r, s, hv => by
    cases hdec : decide (snapEnabled s a)
    · have hfalse : ∀ (l : List (SnapAction (Fin 3) ℕ ℕ)) st,
          (l.foldl checkSnapStep3 (false, st)).1 = false :=
        fun l => l.rec (fun _ => rfl) fun _ _ ih _ => ih _
      simp [checkSnapStep3, hdec, hfalse] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, normSnapState3_eq _⟩
        (mTr_of_checkSnapStep3 r (snapStep3 s a) (by simpa [checkSnapStep3, hdec] using hv))

/-- Integration test for `Snapshot.*` via `Raft.Basic`: exercises compacted-log accessors,
`InstallSnapshot` follower catch-up, `snap_snapshotState_eq_execLog`, `snap_electionSafety`,
`snap_leaderAppendOnly`, `snap_logMatching`, `snap_stateMachineSafety`, `snap_smState_agree`, and
`snap_restart_replay_equiv`. -/
example :
    ∃ s : SnapState (Fin 3) ℕ ℕ,
      SnapReachable addSpec s ∧
      compactedLastIndex (s.servers 2).snapshotIndex (s.servers 2).log = 2 ∧
      compactedLogEntry? (s.servers 2).snapshotIndex (s.servers 2).log 2 = some ⟨1, 20⟩ ∧
      compactedLogTerm (s.servers 2).snapshotIndex (s.servers 2).snapshotTerm
        (s.servers 2).log 1 = 1 ∧
      (s.servers 0).smState = (s.servers 2).smState ∧
      addSpec.execLogFrom ((snapStep addSpec s (.restart 0)).servers 0).smState
        ((((snapStep addSpec s (.restart 0)).servers 0).log.take
          ((s.servers 0).lastApplied -
            ((snapStep addSpec s (.restart 0)).servers 0).lastApplied)).map LogEntry.cmd) =
        30 := by
  let xl : List (SnapAction (Fin 3) ℕ ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .becomeLeader 0, .clientRequest 0 10, .clientRequest 0 20, .sendAppendEntries 0 1 2,
     .recvAppendEntries 1 1 0 0 0 [⟨1, 10⟩, ⟨1, 20⟩] 0, .recvAppendEntriesReply 0 1 1 true 2,
     .advanceCommitIndex 0 2, .applyNext 0, .applyNext 0, .takeSnapshot 0 1,
     .sendInstallSnapshot 0 2, .recvInstallSnapshot 2 1 0 1 1 10,
     .recvInstallSnapshotReply 0 1 2 true 1, .sendAppendEntries 0 2 1,
     .recvAppendEntries 2 1 0 1 1 [⟨1, 20⟩] 2, .applyNext 2]
  let s := xl.foldl snapStep3 (snapInitState addSpec)
  have hr : SnapReachable addSpec s :=
    ⟨xl, mTr_of_checkSnapStep3 xl (snapInitState addSpec) (by decide)⟩
  have _ := snap_snapshotState_eq_execLog hr 0
  have _ := snap_electionSafety hr (LTS.CanReach.refl _ _) (p := 0) (q := 0) (t := 1)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have _ := snap_leaderAppendOnly hr (LTS.CanReach.refl _ _) (p := 0) (t := 1)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have _ := snap_logMatching hr (LTS.CanReach.refl _ _) (p := 0) (q := 2) (i := 2)
    (by decide) (by decide) (by decide) (by decide)
  have _ := snap_stateMachineSafety hr (LTS.CanReach.refl _ _) (p := 0) (q := 2) (i := 2)
    (e₁ := ⟨1, 20⟩) (e₂ := ⟨1, 20⟩) (by decide) (by decide)
  have hag := (snap_smState_agree hr (LTS.CanReach.refl _ _) 0 2).2 (by decide)
  obtain ⟨_, _, _, _, hre, _⟩ := snap_restart_replay_equiv hr 0
  have h30 : (s.servers 0).smState = 30 := by decide
  exact ⟨s, hr, by decide, by decide, by decide, hag, hre.trans h30⟩

end BasicSurfaceIntegration

end CslibFrontierTests.Distributed.Raft
