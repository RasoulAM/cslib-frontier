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

end CslibFrontierTests.Distributed.Raft
