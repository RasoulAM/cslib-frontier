/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Internal Non-Dropping Shadow Simulation for Raft Safety

Internal ghost-extended non-dropping shadow transition system (`RaftShadow`, `shadowStep`,
`shadowLts`) and step characterization lemmas used by the Raft inductive safety proof; not
re-exported by `CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.stepTermDown`, `Cslib.Distributed.Raft.rvGrantPred`: factored helper
  definitions matching `ServerState.recvRequestVoteStep` and `ServerState.recvAppendEntriesStep`.
* `Cslib.Distributed.Raft.RaftShadow`, `Cslib.Distributed.Raft.shadowInit`,
  `Cslib.Distributed.Raft.shadowStep`, `Cslib.Distributed.Raft.shadowLts`: non-dropping shadow
  execution recording historical election, leader-log, candidate-log, and voter-log snapshots.

## Main results

* `Cslib.Distributed.Raft.mTr_sim_shadow`: every finite `raftLts` trace simulates into `shadowLts`
  with identical server states and a superset of live messages matching `raftStepCore false`.
* `Cslib.Distributed.Raft.shadowStep_election_eq`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_eq`,
  `Cslib.Distributed.Raft.shadowStep_candLog_eq`,
  `Cslib.Distributed.Raft.shadowStep_vote_eq`: one-step characterizations of all six shadow
  history maps (`elected`, `leaderVotes`, `leaderLog`, `candLog`, `votedIn`, `voterLog`).
* `Cslib.Distributed.Raft.shadowStep_log_eq_or`,
  `Cslib.Distributed.Raft.shadowStep_commitIndex_eq_or`,
  `Cslib.Distributed.Raft.shadowStep_role_candidate_cases`,
  `Cslib.Distributed.Raft.shadowStep_role_leader_cases`: shared step characterizations across all
  four invariant layers.
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

section StepDown

variable {P V : Type*}

/-- Stepping a server down to a follower upon observing a strictly higher term `term`. -/
@[expose] def stepTermDown (sv : ServerState P V) (term : ℕ) : ServerState P V :=
  if sv.currentTerm < term then
    { sv with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else sv

/-- Exact Figure-2 vote-granting predicate for `ServerState.recvRequestVoteStep`. -/
@[expose] def rvGrantPred (sv : ServerState P V) (term : ℕ) (cand : P) (idx lt : ℕ) : Prop :=
  let sv₁ := stepTermDown sv term
  term = sv₁.currentTerm ∧ (sv₁.votedFor = none ∨ sv₁.votedFor = some cand) ∧
    LogUpToDate lt idx (lastLogTerm sv₁.log) (lastLogIndex sv₁.log)

/-- Decidability of `rvGrantPred`. -/
instance instDecidableRvGrantPred [DecidableEq P] (sv : ServerState P V) (term : ℕ) (cand : P)
    (idx lt : ℕ) : Decidable (rvGrantPred sv term cand idx lt) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _) ∧ _))

/-- `stepTermDown` never changes `log`. -/
@[simp] theorem stepTermDown_log (sv : ServerState P V) (term : ℕ) :
    (stepTermDown sv term).log = sv.log := by
  by_cases h : sv.currentTerm < term <;> simp [stepTermDown, h]

/-- `stepTermDown` never changes `commitIndex`. -/
@[simp] theorem stepTermDown_commitIndex (sv : ServerState P V) (term : ℕ) :
    (stepTermDown sv term).commitIndex = sv.commitIndex := by
  by_cases h : sv.currentTerm < term <;> simp [stepTermDown, h]

/-- `stepTermDown` yields a term at least `max sv.currentTerm term`. -/
theorem stepTermDown_term_ge (sv : ServerState P V) (term : ℕ) :
    sv.currentTerm ≤ (stepTermDown sv term).currentTerm ∧
      term ≤ (stepTermDown sv term).currentTerm := by
  by_cases h : sv.currentTerm < term <;> simp [stepTermDown, h] <;> omega

/-- When `term ≤ sv.currentTerm`, `stepTermDown` is the identity. -/
theorem stepTermDown_eq_self {sv : ServerState P V} {term : ℕ} (h : ¬ sv.currentTerm < term) :
    stepTermDown sv term = sv := by
  simp [stepTermDown, h]

private lemma stepTermDown_eq_self_of_term_eq {sv : ServerState P V} {term : ℕ}
    (h : (stepTermDown sv term).currentTerm = sv.currentTerm) : stepTermDown sv term = sv :=
  stepTermDown_eq_self fun hlt => hlt.ne' (by simpa [stepTermDown, hlt] using h)

private lemma stepTermDown_votedFor_eq_some {sv : ServerState P V} {term : ℕ} {c : P}
    (h : (stepTermDown sv term).votedFor = some c) :
    stepTermDown sv term = sv ∧ sv.votedFor = some c := by
  have hsd := stepTermDown_eq_self (sv := sv) (term := term) fun hlt => by
    simp [stepTermDown, hlt] at h
  exact ⟨hsd, hsd ▸ h⟩

/-- If `¬ term < (stepTermDown sv term).currentTerm`, then the resulting term is `term` and
`sv.currentTerm ≤ term`. -/
theorem stepTermDown_currentTerm_of_not_lt {sv : ServerState P V} {term : ℕ}
    (h : ¬ term < (stepTermDown sv term).currentTerm) :
    (stepTermDown sv term).currentTerm = term ∧ sv.currentTerm ≤ term := by
  have := stepTermDown_term_ge sv term
  omega

/-- Definitional unfolding of `ServerState.recvRequestVoteStep` in terms of `stepTermDown` and
`rvGrantPred`. -/
theorem recvRequestVoteStep_def [DecidableEq P] (sv : ServerState P V) (p : P) (term : ℕ)
    (cand : P) (idx lt : ℕ) :
    sv.recvRequestVoteStep p term cand idx lt =
      if rvGrantPred sv term cand idx lt then
        ({ stepTermDown sv term with votedFor := some cand },
          .requestVoteReply (stepTermDown sv term).currentTerm p cand true)
      else
        (stepTermDown sv term,
          .requestVoteReply (stepTermDown sv term).currentTerm p cand false) := rfl

/-- Definitional unfolding of `ServerState.recvAppendEntriesStep` in terms of `stepTermDown`. -/
theorem recvAppendEntriesStep_def (sv : ServerState P V) (p : P) (term : ℕ)
    (leader : P) (prevIdx prevTerm : ℕ) (entries : List (LogEntry V)) (leaderCommit : ℕ) :
    sv.recvAppendEntriesStep p term leader prevIdx prevTerm entries leaderCommit =
      if term < (stepTermDown sv term).currentTerm then
        (stepTermDown sv term,
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader false 0)
      else if LogMatchAt (stepTermDown sv term).log prevIdx prevTerm then
        ({ stepTermDown sv term with
            role := .follower
            log := mergeLog (stepTermDown sv term).log prevIdx entries
            commitIndex :=
              max (stepTermDown sv term).commitIndex
                (min leaderCommit (prevIdx + entries.length)) },
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader true
            (prevIdx + entries.length))
      else
        ({ stepTermDown sv term with role := .follower },
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader false 0) := rfl

end StepDown

section ShadowCore

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- Non-dropping shadow state pairing operational `RaftState` with proof-only historical maps. -/
structure RaftShadow (P V : Type*) where
  /-- Operational state evolved via non-dropping `raftStepCore false`. -/
  state : RaftState P V
  /-- Leader elected in each term, if any. -/
  elected : ℕ → Option P
  /-- Latest log of the leader elected in each term, if any. -/
  leaderLog : ℕ → Option (List (LogEntry V))
  /-- Winning quorum snapshot recorded when a leader is elected in each term. -/
  leaderVotes : ℕ → Finset P
  /-- Log snapshot of candidate `c` when it started its election in term `t`. -/
  candLog : ℕ → P → Option (List (LogEntry V))
  /-- Log snapshot of voter `v` when it first cast a vote in term `t`. -/
  voterLog : ℕ → P → Option (List (LogEntry V))
  /-- Candidate to whom voter `v` cast its vote in term `t`, if any. -/
  votedIn : ℕ → P → Option P

/-- Initial shadow state. -/
@[expose] def shadowInit : RaftShadow P V where
  state := raftInitState
  elected _ := none
  leaderLog _ := none
  leaderVotes _ := ∅
  candLog _ _ := none
  voterLog _ _ := none
  votedIn _ _ := none

/-- One non-dropping shadow transition corresponding to Raft action `act`. -/
@[expose] def shadowStep (sh : RaftShadow P V) (act : RaftAction P V) : RaftShadow P V :=
  let st' := raftStepCore false sh.state act
  match act with
  | .startElection p =>
    let t' := (sh.state.servers p).currentTerm + 1
    let log := (sh.state.servers p).log
    { sh with
      state := st'
      candLog := fun t c => if t = t' ∧ c = p then some log else sh.candLog t c
      voterLog := fun t v => if t = t' ∧ v = p then some log else sh.voterLog t v
      votedIn := fun t v => if t = t' ∧ v = p then some p else sh.votedIn t v }
  | .recvRequestVote p term cand candLastIdx candLastTerm =>
    if rvGrantPred (sh.state.servers p) term cand candLastIdx candLastTerm ∧
        sh.votedIn term p = none then
      { sh with
        state := st'
        voterLog := fun t v =>
          if t = term ∧ v = p then some (sh.state.servers p).log else sh.voterLog t v
        votedIn := fun t v => if t = term ∧ v = p then some cand else sh.votedIn t v }
    else { sh with state := st' }
  | .becomeLeader p =>
    let t := (sh.state.servers p).currentTerm
    { sh with
      state := st'
      elected := fun u => if u = t then some p else sh.elected u
      leaderLog := fun u => if u = t then some (sh.state.servers p).log else sh.leaderLog u
      leaderVotes := fun u =>
        if u = t then (sh.state.servers p).votesGranted else sh.leaderVotes u }
  | .clientRequest p cmd =>
    let t := (sh.state.servers p).currentTerm
    { sh with
      state := st'
      leaderLog := fun u =>
        if u = t then some ((sh.state.servers p).log ++ [⟨t, cmd⟩]) else sh.leaderLog u }
  | _ => { sh with state := st' }

/-- Projection of `shadowStep` onto the underlying operational `state`. -/
theorem shadowStep_state (sh : RaftShadow P V) (act : RaftAction P V) :
    (shadowStep sh act).state = raftStepCore false sh.state act := by
  cases act <;> simp only [shadowStep]
  split_ifs <;> rfl

/-- One-step characterization of `(shadowStep sh act).elected t` and
`(shadowStep sh act).leaderVotes t` (which update together only on `.becomeLeader`). -/
theorem shadowStep_election_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) :
    ((shadowStep sh act).elected t = sh.elected t ∧
      (shadowStep sh act).leaderVotes t = sh.leaderVotes t) ∨
      ∃ p, act = .becomeLeader p ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).elected t = some p ∧
        (shadowStep sh act).leaderVotes t = (sh.state.servers p).votesGranted := by
  cases act <;> try exact Or.inl ⟨rfl, rfl⟩
  case recvRequestVote =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
  case becomeLeader p =>
    by_cases h : t = (sh.state.servers p).currentTerm <;> simp [shadowStep, h]

/-- One-step characterization of `(shadowStep sh act).leaderLog t`. -/
theorem shadowStep_leaderLog_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) :
    (shadowStep sh act).leaderLog t = sh.leaderLog t ∨
      (∃ p, act = .becomeLeader p ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).leaderLog t = some (sh.state.servers p).log) ∨
      (∃ p cmd, act = .clientRequest p cmd ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).leaderLog t = some ((sh.state.servers p).log ++ [⟨t, cmd⟩])) := by
  cases act <;> try exact Or.inl rfl
  case recvRequestVote =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl rfl
  case becomeLeader p =>
    by_cases h : t = (sh.state.servers p).currentTerm <;> simp [shadowStep, h]
  case clientRequest p _ =>
    by_cases h : t = (sh.state.servers p).currentTerm <;> simp [shadowStep, h]

/-- One-step characterization of `(shadowStep sh act).candLog t c`. -/
theorem shadowStep_candLog_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) (c : P) :
    (shadowStep sh act).candLog t c = sh.candLog t c ∨
      (act = .startElection c ∧ t = (sh.state.servers c).currentTerm + 1 ∧
        (shadowStep sh act).candLog t c = some (sh.state.servers c).log) := by
  cases act <;> try exact Or.inl rfl
  case recvRequestVote =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl rfl
  case startElection p =>
    by_cases h : t = (sh.state.servers p).currentTerm + 1 ∧ c = p
    · obtain ⟨ht, rfl⟩ := h
      simp [shadowStep, ht]
    · simp [shadowStep, h]

/-- One-step characterization of `(shadowStep sh act).votedIn t v` and
`(shadowStep sh act).voterLog t v` (which update together only on `.startElection v` or a
first-time granting `.recvRequestVote v`). -/
theorem shadowStep_vote_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) (v : P) :
    ((shadowStep sh act).votedIn t v = sh.votedIn t v ∧
      (shadowStep sh act).voterLog t v = sh.voterLog t v) ∨
      (act = .startElection v ∧ t = (sh.state.servers v).currentTerm + 1 ∧
        (shadowStep sh act).votedIn t v = some v ∧
        (shadowStep sh act).voterLog t v = some (sh.state.servers v).log) ∨
      (∃ cand idx lt, act = .recvRequestVote v t cand idx lt ∧
        rvGrantPred (sh.state.servers v) t cand idx lt ∧ sh.votedIn t v = none ∧
        (shadowStep sh act).votedIn t v = some cand ∧
        (shadowStep sh act).voterLog t v = some (sh.state.servers v).log) := by
  cases act <;> try exact Or.inl ⟨rfl, rfl⟩
  case startElection p =>
    by_cases h : t = (sh.state.servers p).currentTerm + 1 ∧ v = p
    · obtain ⟨ht, rfl⟩ := h
      simp [shadowStep, ht]
    · simp [shadowStep, h]
  case recvRequestVote p term cand idx lt =>
    dsimp only [shadowStep]
    split_ifs with h1
    · by_cases h2 : t = term ∧ v = p
      · obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr (Or.inr ⟨cand, idx, lt, rfl, h1.1, h1.2, by simp, by simp⟩)
      · simp [h2]
    · exact Or.inl ⟨rfl, rfl⟩

/-- Non-dropping shadow transitions never remove messages from `state.msgs`. -/
theorem shadowStep_msgs_sub (sh : RaftShadow P V) (act : RaftAction P V) :
    sh.state.msgs ⊆ (shadowStep sh act).state.msgs := by
  rw [shadowStep_state]
  cases act <;> dsimp only [raftStepCore] <;>
    first | exact Finset.Subset.rfl | exact Finset.subset_insert _ _

private inductive ServerStepCases (sh : RaftShadow P V) (act : RaftAction P V) (q : P) : Prop
  | unchanged : (shadowStep sh act).state.servers q = sh.state.servers q →
      ServerStepCases sh act q
  | stepDown (term : ℕ) : (sh.state.servers q).currentTerm < term →
      (shadowStep sh act).state.servers q =
        { sh.state.servers q with
          currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ } →
      ServerStepCases sh act q
  | startElection : act = .startElection q →
      (shadowStep sh act).state.servers q = ((sh.state.servers q).startElectionStep q).1 →
      ServerStepCases sh act q
  | recvRVGrant (term : ℕ) (cand : P) (idx lt : ℕ) :
      act = .recvRequestVote q term cand idx lt →
      rvGrantPred (sh.state.servers q) term cand idx lt →
      (shadowStep sh act).state.servers q =
        { stepTermDown (sh.state.servers q) term with votedFor := some cand } →
      ServerStepCases sh act q
  | recvRVReply (term : ℕ) (voter : P) :
      act = .recvRequestVoteReply q term voter true →
      term = (sh.state.servers q).currentTerm →
      (sh.state.servers q).role = .candidate →
      (shadowStep sh act).state.servers q =
        { sh.state.servers q with
          votesGranted := insert voter (sh.state.servers q).votesGranted } →
      ServerStepCases sh act q
  | becomeLeader : act = .becomeLeader q →
      (shadowStep sh act).state.servers q = (sh.state.servers q).becomeLeaderStep q →
      ServerStepCases sh act q
  | clientRequest (cmd : V) : act = .clientRequest q cmd →
      (shadowStep sh act).state.servers q = (sh.state.servers q).clientRequestStep q cmd →
      ServerStepCases sh act q
  | recvAEReject (term : ℕ) (leader : P) (pi pt : ℕ) (es : List (LogEntry V)) (lc : ℕ) :
      act = .recvAppendEntries q term leader pi pt es lc →
      (sh.state.servers q).currentTerm ≤ term →
      ¬ LogMatchAt (sh.state.servers q).log pi pt →
      (shadowStep sh act).state.servers q =
        { stepTermDown (sh.state.servers q) term with role := .follower } →
      ServerStepCases sh act q
  | recvAEAccept (term : ℕ) (leader : P) (pi pt : ℕ) (es : List (LogEntry V)) (lc : ℕ) :
      act = .recvAppendEntries q term leader pi pt es lc →
      (sh.state.servers q).currentTerm ≤ term →
      LogMatchAt (sh.state.servers q).log pi pt →
      (stepTermDown (sh.state.servers q) term).currentTerm = term →
      (shadowStep sh act).state.servers q =
        { stepTermDown (sh.state.servers q) term with
          role := .follower
          log := mergeLog (sh.state.servers q).log pi es
          commitIndex :=
            max (sh.state.servers q).commitIndex (min lc (pi + es.length)) } →
      ServerStepCases sh act q
  | recvAEReply (term : ℕ) (f : P) (succ : Bool) (m : ℕ) :
      act = .recvAppendEntriesReply q term f succ m →
      term = (sh.state.servers q).currentTerm →
      (sh.state.servers q).role = .leader →
      ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm ∧
      ((shadowStep sh act).state.servers q).votedFor = (sh.state.servers q).votedFor ∧
      ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∧
      ((shadowStep sh act).state.servers q).role = .leader ∧
      ((shadowStep sh act).state.servers q).commitIndex = (sh.state.servers q).commitIndex →
      ServerStepCases sh act q
  | advanceCommit (k : ℕ) : act = .advanceCommitIndex q k →
      (shadowStep sh act).state.servers q = { sh.state.servers q with commitIndex := k } →
      ServerStepCases sh act q
  | restart : act = .restart q →
      (shadowStep sh act).state.servers q = (sh.state.servers q).restartStep →
      ServerStepCases sh act q

private lemma shadowStep_server_cases (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    ServerStepCases sh act q := by
  by_cases hq : act.target? ≠ some q
  · exact .unchanged (by rw [shadowStep_state, raftStepCore_servers_ne false sh.state act hq])
  · rw [not_ne_iff] at hq
    cases act <;> simp only [RaftAction.target?, Option.some.injEq] at hq <;> try subst hq
    case sendAppendEntries | drop | stutter => cases hq
    case startElection => exact .startElection rfl (by simp [shadowStep_state, raftStepCore])
    case becomeLeader => exact .becomeLeader rfl (by simp [shadowStep_state, raftStepCore])
    case clientRequest cmd =>
      exact .clientRequest cmd rfl (by simp [shadowStep_state, raftStepCore])
    case advanceCommitIndex k =>
      exact .advanceCommit k rfl (by simp [shadowStep_state, raftStepCore])
    case restart => exact .restart rfl (by simp [shadowStep_state, raftStepCore])
    case recvRequestVote p term cand idx lt =>
      by_cases hgr : rvGrantPred (sh.state.servers p) term cand idx lt
      · exact .recvRVGrant term cand idx lt rfl hgr
          (by simp [shadowStep_state, raftStepCore, recvRequestVoteStep_def, hgr])
      · by_cases hlt : (sh.state.servers p).currentTerm < term
        · exact .stepDown term hlt (by
            simp [shadowStep_state, raftStepCore, recvRequestVoteStep_def, hgr, stepTermDown, hlt])
        · exact .unchanged (by
            simp [shadowStep_state, raftStepCore, recvRequestVoteStep_def, hgr,
              stepTermDown_eq_self hlt])
    case recvRequestVoteReply p term voter granted =>
      by_cases hlt : (sh.state.servers p).currentTerm < term
      · exact .stepDown term hlt
          (by simp [shadowStep_state, raftStepCore, ServerState.recvRequestVoteReplyStep, hlt])
      · by_cases h2 : term = (sh.state.servers p).currentTerm ∧
            (sh.state.servers p).role = .candidate ∧ granted = true
        · obtain ⟨ht, hr, rfl⟩ := h2
          exact .recvRVReply term voter rfl ht hr (by
            simp only [shadowStep_state, raftStepCore, ↓reduceIte,
              ServerState.recvRequestVoteReplyStep, ht, lt_self_iff_false, hr, and_self])
        · exact .unchanged (by
            simp [shadowStep_state, raftStepCore, ServerState.recvRequestVoteReplyStep, hlt, h2])
    case recvAppendEntries p term leader pi pt es lc =>
      by_cases h1 : term < (stepTermDown (sh.state.servers p) term).currentTerm
      · have hsd : stepTermDown (sh.state.servers p) term = sh.state.servers p :=
          stepTermDown_eq_self fun hlt => by simp [stepTermDown, hlt] at h1
        rw [hsd] at h1
        exact .unchanged
          (by simp [shadowStep_state, raftStepCore, recvAppendEntriesStep_def, hsd, h1])
      · obtain ⟨ht_eq, hle⟩ := stepTermDown_currentTerm_of_not_lt h1
        by_cases h2 : LogMatchAt (sh.state.servers p).log pi pt
        · exact .recvAEAccept term leader pi pt es lc rfl hle h2 ht_eq
            (by simp [shadowStep_state, raftStepCore, recvAppendEntriesStep_def, h1, h2])
        · exact .recvAEReject term leader pi pt es lc rfl hle h2
            (by simp [shadowStep_state, raftStepCore, recvAppendEntriesStep_def, h1, h2])
    case recvAppendEntriesReply p term f succ m =>
      by_cases hlt : (sh.state.servers p).currentTerm < term
      · exact .stepDown term hlt
          (by simp [shadowStep_state, raftStepCore, ServerState.recvAppendEntriesReplyStep, hlt])
      · by_cases h2 : term = (sh.state.servers p).currentTerm ∧ (sh.state.servers p).role = .leader
        · refine .recvAEReply term f succ m rfl h2.1 h2.2 ?_
          rw [shadowStep_state]
          dsimp only [raftStepCore, ServerState.recvAppendEntriesReplyStep]
          simp only [↓reduceIte, h2.1, lt_self_iff_false, h2.2, and_self]
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact .unchanged (by
            simp [shadowStep_state, raftStepCore, ServerState.recvAppendEntriesReplyStep, hlt, h2])

/-- Every server's `currentTerm` is monotonically non-decreasing across `shadowStep`. -/
theorem shadowStep_currentTerm_le (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    (sh.state.servers q).currentTerm ≤ ((shadowStep sh act).state.servers q).currentTerm := by
  rcases shadowStep_server_cases sh act q with
    h | ⟨_, hlt, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, hle, _, h⟩ | ⟨_, _, _, _, _, _, _, hle, _, ht, h⟩ |
    ⟨_, _, _, _, _, _, _, h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  all_goals simp only [h, ServerState.startElectionStep, ServerState.becomeLeaderStep,
    ServerState.clientRequestStep, ServerState.restartStep_currentTerm]
  all_goals first | exact le_rfl | exact (stepTermDown_term_ge _ _).1 | omega

/-! ### Shared `shadowStep` field and message characterizations -/

/-- Only `.clientRequest q cmd` and an accepting `.recvAppendEntries q ...` ever alter server `q`'s
log. -/
theorem shadowStep_log_eq_or (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∨
      (∃ cmd, act = .clientRequest q cmd ∧
        ((shadowStep sh act).state.servers q).log =
          (sh.state.servers q).log ++ [⟨(sh.state.servers q).currentTerm, cmd⟩]) ∨
      (∃ term leader pi pt es lc, act = .recvAppendEntries q term leader pi pt es lc ∧
        (sh.state.servers q).currentTerm ≤ term ∧
        LogMatchAt (sh.state.servers q).log pi pt ∧
        ((shadowStep sh act).state.servers q).currentTerm = term ∧
        ((shadowStep sh act).state.servers q).log = mergeLog (sh.state.servers q).log pi es) := by
  rcases shadowStep_server_cases sh act q with
    h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ |
    ⟨cmd, rfl, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
    ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, ht, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hlog, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
  case clientRequest =>
    exact Or.inr (Or.inl ⟨cmd, rfl, by simp [h, ServerState.clientRequestStep]⟩)
  case recvAEAccept =>
    exact Or.inr (Or.inr ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat,
      by simp [h, ht], by simp [h]⟩)
  case recvAEReply => exact Or.inl hlog
  all_goals exact Or.inl (by simp [h, ServerState.startElectionStep, ServerState.becomeLeaderStep])

/-- Only `.advanceCommitIndex q k`, an accepting `.recvAppendEntries q ...`, and `.restart q` ever
alter server `q`'s `commitIndex`. -/
theorem shadowStep_commitIndex_eq_or (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex = (sh.state.servers q).commitIndex ∨
      (∃ k, act = .advanceCommitIndex q k ∧
        ((shadowStep sh act).state.servers q).commitIndex = k) ∨
      (∃ term leader pi pt es lc, act = .recvAppendEntries q term leader pi pt es lc ∧
        (sh.state.servers q).currentTerm ≤ term ∧
        LogMatchAt (sh.state.servers q).log pi pt ∧
        ((shadowStep sh act).state.servers q).currentTerm = term ∧
        ((shadowStep sh act).state.servers q).commitIndex =
          max (sh.state.servers q).commitIndex (min lc (pi + es.length)) ∧
        ((shadowStep sh act).state.servers q).log = mergeLog (sh.state.servers q).log pi es) ∨
      (act = .restart q ∧ ((shadowStep sh act).state.servers q).commitIndex = 0) := by
  rcases shadowStep_server_cases sh act q with
    h | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ |
    ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
    ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, ht, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hci⟩ | ⟨k, rfl, h⟩ | ⟨rfl, h⟩
  case advanceCommit => exact Or.inr (Or.inl ⟨k, rfl, by simp [h]⟩)
  case recvAEAccept =>
    exact Or.inr (Or.inr (Or.inl ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat,
      by simp [h, ht], by simp [h], by simp [h]⟩))
  case recvAEReply => exact Or.inl hci
  case restart => exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [h]⟩))
  all_goals exact Or.inl (by simp [h, ServerState.startElectionStep, ServerState.becomeLeaderStep,
    ServerState.clientRequestStep])

/-- If server `v`'s `currentTerm` did not change across `shadowStep`, then `votedFor` is unchanged
unless `v` just granted a `RequestVote` in the same term. -/
theorem shadowStep_votedFor_of_same_term {sh : RaftShadow P V} {act : RaftAction P V} {v : P}
    (hct : ((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm) :
    ((shadowStep sh act).state.servers v).votedFor = (sh.state.servers v).votedFor ∨
      ∃ term cand idx lt, act = .recvRequestVote v term cand idx lt ∧
        rvGrantPred (sh.state.servers v) term cand idx lt ∧
        stepTermDown (sh.state.servers v) term = sh.state.servers v ∧
        ((shadowStep sh act).state.servers v).votedFor = some cand := by
  rcases shadowStep_server_cases sh act v with
    h | ⟨_, hlt, h⟩ | ⟨_, h⟩ | ⟨term, cand, idx, lt, rfl, hgr, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨term, _, _, _, _, _, _, _, _, h⟩ |
    ⟨term, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, hvf, _⟩ | ⟨_, _, h⟩ |
    ⟨_, h⟩
  case stepDown =>
    simp only [h] at hct
    omega
  case startElection =>
    simp [h, ServerState.startElectionStep] at hct
  case recvRVGrant =>
    exact Or.inr ⟨term, cand, idx, lt, rfl, hgr,
      stepTermDown_eq_self_of_term_eq (by simpa [h] using hct), by simp [h]⟩
  case recvAEReject | recvAEAccept =>
    have hsd := stepTermDown_eq_self_of_term_eq (by simpa [h] using hct)
    exact Or.inl (by simp [h, hsd])
  case recvAEReply => exact Or.inl hvf
  all_goals exact Or.inl (by simp [h, ServerState.becomeLeaderStep, ServerState.clientRequestStep])

/-- Characterization of `((shadowStep sh act).state.servers v).votedFor = some c`. -/
theorem shadowStep_votedFor_eq_some {sh : RaftShadow P V} {act : RaftAction P V} {v c : P}
    (h : ((shadowStep sh act).state.servers v).votedFor = some c) :
    (act = .startElection v ∧ c = v ∧
        ((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm + 1) ∨
      (∃ term idx lt, act = .recvRequestVote v term c idx lt ∧
        rvGrantPred (sh.state.servers v) term c idx lt ∧
        ((shadowStep sh act).state.servers v).currentTerm = term) ∨
      (((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm ∧
        (sh.state.servers v).votedFor = some c) := by
  rcases shadowStep_server_cases sh act v with
    hs | ⟨_, _, hs⟩ | ⟨rfl, hs⟩ | ⟨term, cand, idx, lt, rfl, hgr, hs⟩ | ⟨_, _, _, _, _, hs⟩ |
    ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, hct, hvf, _⟩ | ⟨_, _, hs⟩ |
    ⟨_, hs⟩
  case stepDown => simp [hs] at h
  case startElection =>
    simp only [hs, ServerState.startElectionStep, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm, by simp [hs, ServerState.startElectionStep]⟩
  case recvRVGrant =>
    simp only [hs, Option.some.injEq] at h
    subst h
    exact Or.inr (Or.inl ⟨term, idx, lt, rfl, hgr, by simp [hs, hgr.1.symm]⟩)
  case recvAEReject | recvAEAccept =>
    obtain ⟨hsd, hv⟩ := stepTermDown_votedFor_eq_some (by simpa [hs] using h)
    exact Or.inr (Or.inr ⟨by simp [hs, hsd], hv⟩)
  case recvAEReply => exact Or.inr (Or.inr ⟨hct, hvf ▸ h⟩)
  all_goals
    simp only [hs, ServerState.becomeLeaderStep, ServerState.clientRequestStep,
      ServerState.restartStep_votedFor] at h
    exact Or.inr (Or.inr ⟨by simp [hs, ServerState.becomeLeaderStep, ServerState.clientRequestStep],
      h⟩)

private lemma shadowStep_mem_msgs {sh : RaftShadow P V} {act : RaftAction P V}
    {msg : RaftMsg P V} (hm : msg ∈ (shadowStep sh act).state.msgs) :
    msg ∈ sh.state.msgs ∨
      (∃ c, act = .startElection c ∧
        msg = .requestVote ((sh.state.servers c).currentTerm + 1) c
          (sh.state.servers c).log.length (lastLogTerm (sh.state.servers c).log)) ∨
      (∃ v term cand idx lt, act = .recvRequestVote v term cand idx lt ∧
        ((rvGrantPred (sh.state.servers v) term cand idx lt ∧
            msg = .requestVoteReply term v cand true) ∨
          msg = .requestVoteReply (stepTermDown (sh.state.servers v) term).currentTerm
            v cand false)) ∨
      (∃ l dst count, act = .sendAppendEntries l dst count ∧
        msg = (sh.state.servers l).makeAppendEntries l dst count) ∨
      (∃ f term l pi pt es lc, act = .recvAppendEntries f term l pi pt es lc ∧
        (((sh.state.servers f).currentTerm ≤ term ∧ LogMatchAt (sh.state.servers f).log pi pt ∧
            msg = .appendEntriesReply term f l true (pi + es.length)) ∨
          ∃ t', msg = .appendEntriesReply t' f l false 0)) := by
  rw [shadowStep_state] at hm
  cases act <;> try exact Or.inl hm
  case startElection c =>
    exact (Finset.mem_insert.mp hm).symm.imp id fun h => Or.inl ⟨c, rfl, h⟩
  case sendAppendEntries l dst count =>
    exact (Finset.mem_insert.mp hm).symm.imp id fun h =>
      Or.inr (Or.inr (Or.inl ⟨l, dst, count, rfl, h⟩))
  case recvRequestVote v term cand idx lt =>
    refine (Finset.mem_insert.mp hm).symm.imp id fun h =>
      Or.inr (Or.inl ⟨v, term, cand, idx, lt, rfl, ?_⟩)
    rw [recvRequestVoteStep_def] at h
    split_ifs at h with hgr
    · exact Or.inl ⟨hgr, hgr.1.symm ▸ h⟩
    · exact Or.inr h
  case recvAppendEntries f term l pi pt es lc =>
    refine (Finset.mem_insert.mp hm).symm.imp id fun h =>
      Or.inr (Or.inr (Or.inr ⟨f, term, l, pi, pt, es, lc, rfl, ?_⟩))
    rw [recvAppendEntriesStep_def] at h
    split_ifs at h with h1 h2
    · exact Or.inr ⟨_, h⟩
    · obtain ⟨ht_eq, hle⟩ := stepTermDown_currentTerm_of_not_lt h1
      exact Or.inl ⟨hle, stepTermDown_log _ _ ▸ h2, ht_eq ▸ h⟩
    · exact Or.inr ⟨_, h⟩

/-- Characterization of `requestVote` messages present after a `shadowStep`. -/
theorem shadowStep_mem_requestVote {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {c : P} {idx lt : ℕ}
    (hm : RaftMsg.requestVote t c idx lt ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.requestVote t c idx lt ∈ sh.state.msgs ∨
      (act = .startElection c ∧ t = (sh.state.servers c).currentTerm + 1 ∧
        idx = (sh.state.servers c).log.length ∧ lt = lastLogTerm (sh.state.servers c).log) := by
  rcases shadowStep_mem_msgs hm with
    hold | ⟨_, rfl, h⟩ | ⟨_, _, _, _, _, _, ⟨_, h⟩ | h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  · exact Or.inl hold
  · cases h
    exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  all_goals cases h

/-- Characterization of granting `requestVoteReply` messages present after a `shadowStep`. -/
theorem shadowStep_mem_requestVoteReply_true {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {v c : P}
    (hm : RaftMsg.requestVoteReply t v c true ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.requestVoteReply t v c true ∈ sh.state.msgs ∨
      ∃ idx lt, act = .recvRequestVote v t c idx lt ∧
        rvGrantPred (sh.state.servers v) t c idx lt := by
  rcases shadowStep_mem_msgs hm with
    hold | ⟨_, _, h⟩ | ⟨_, _, _, idx, lt, rfl, ⟨hgr, h⟩ | h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  · exact Or.inl hold
  case inr.inr.inl.inl =>
    cases h
    exact Or.inr ⟨idx, lt, rfl, hgr⟩
  all_goals cases h

/-- Characterization of `appendEntries` messages present after a `shadowStep`. -/
theorem shadowStep_mem_appendEntries {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {l dst : P} {pi pt : ℕ} {es : List (LogEntry V)} {lc : ℕ}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.appendEntries t l dst pi pt es lc ∈ sh.state.msgs ∨
      ∃ count, act = .sendAppendEntries l dst count ∧
        t = (sh.state.servers l).currentTerm ∧
        pi = min ((sh.state.servers l).nextIndex dst - 1) (sh.state.servers l).log.length ∧
        pt = logTerm (sh.state.servers l).log pi ∧
        es = ((sh.state.servers l).log.drop pi).take count ∧
        lc = (sh.state.servers l).commitIndex := by
  rcases shadowStep_mem_msgs hm with
    hold | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, ⟨_, h⟩ | h⟩ | ⟨_, _, count, rfl, h⟩ |
    ⟨_, _, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, h⟩⟩
  · exact Or.inl hold
  case inr.inr.inr.inl =>
    cases h
    exact Or.inr ⟨count, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals cases h

/-- Characterization of successful `appendEntriesReply` messages present after a `shadowStep`. -/
theorem shadowStep_mem_appendEntriesReply_true {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {f l : P} {m : ℕ}
    (hm : RaftMsg.appendEntriesReply t f l true m ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.appendEntriesReply t f l true m ∈ sh.state.msgs ∨
      ∃ pi pt es lc, act = .recvAppendEntries f t l pi pt es lc ∧
        (sh.state.servers f).currentTerm ≤ t ∧
        LogMatchAt (sh.state.servers f).log pi pt ∧
        m = pi + es.length := by
  rcases shadowStep_mem_msgs hm with
    hold | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, ⟨_, h⟩ | h⟩ | ⟨_, _, _, _, h⟩ |
    ⟨_, _, _, pi, pt, es, lc, rfl, ⟨hle, hmat, h⟩ | ⟨_, h⟩⟩
  · exact Or.inl hold
  case inr.inr.inr.inr.inl =>
    cases h
    exact Or.inr ⟨pi, pt, es, lc, rfl, hle, hmat, rfl⟩
  all_goals cases h

/-- Characterization of a server `c` having role `.candidate` after a `shadowStep` whose
`.clientRequest c` actions require leader role. -/
theorem shadowStep_role_candidate_cases {sh : RaftShadow P V} {act : RaftAction P V} {c : P}
    (hcr : ∀ cmd, act = .clientRequest c cmd → (sh.state.servers c).role = .leader)
    (hrc : ((shadowStep sh act).state.servers c).role = .candidate) :
    act = .startElection c ∨
      (∃ term voter, act = .recvRequestVoteReply c term voter true ∧
        term = (sh.state.servers c).currentTerm ∧ (sh.state.servers c).role = .candidate ∧
        ((shadowStep sh act).state.servers c) =
          { sh.state.servers c with
            votesGranted := insert voter (sh.state.servers c).votesGranted }) ∨
      ((sh.state.servers c).role = .candidate ∧
        ((shadowStep sh act).state.servers c).currentTerm = (sh.state.servers c).currentTerm ∧
        ((shadowStep sh act).state.servers c).log = (sh.state.servers c).log ∧
        ((shadowStep sh act).state.servers c).votesGranted = (sh.state.servers c).votesGranted ∧
        (((shadowStep sh act).state.servers c).votedFor = (sh.state.servers c).votedFor ∨
          ∃ term cand idx lt, act = .recvRequestVote c term cand idx lt ∧
            rvGrantPred (sh.state.servers c) term cand idx lt ∧
            stepTermDown (sh.state.servers c) term = sh.state.servers c ∧
            ((shadowStep sh act).state.servers c).votedFor = some cand)) := by
  rcases shadowStep_server_cases sh act c with
    hs | ⟨_, _, hs⟩ | ⟨rfl, _⟩ | ⟨term, cand, idx, lt, rfl, hgr, hs⟩ |
    ⟨term, voter, rfl, ht, hr, hs⟩ | ⟨_, hs⟩ | ⟨_, rfl, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hrl, _⟩ | ⟨_, _, hs⟩ |
    ⟨_, hs⟩
  case unchanged =>
    exact Or.inr (Or.inr ⟨hs ▸ hrc, by rw [hs], by rw [hs], by rw [hs], Or.inl (by rw [hs])⟩)
  case startElection => exact Or.inl rfl
  case recvRVGrant =>
    have hsd : stepTermDown (sh.state.servers c) term = sh.state.servers c :=
      stepTermDown_eq_self fun hlt => by simp [hs, stepTermDown, hlt] at hrc
    rw [hs, hsd] at hrc ⊢
    exact Or.inr (Or.inr ⟨hrc, rfl, rfl, rfl, Or.inr ⟨term, cand, idx, lt, rfl, hgr, hsd, rfl⟩⟩)
  case recvRVReply => exact Or.inr (Or.inl ⟨term, voter, rfl, ht, hr, hs⟩)
  case clientRequest cmd =>
    simp only [hs, ServerState.clientRequestStep] at hrc
    cases hrc.symm.trans (hcr cmd rfl)
  case advanceCommit =>
    rw [hs] at hrc ⊢
    exact Or.inr (Or.inr ⟨hrc, rfl, rfl, rfl, Or.inl rfl⟩)
  case recvAEReply => cases hrc.symm.trans hrl
  all_goals simp [hs, ServerState.becomeLeaderStep] at hrc

/-- Characterization of a server `q` having role `.leader` after a `shadowStep`. -/
theorem shadowStep_role_leader_cases {sh : RaftShadow P V} {act : RaftAction P V} {q : P}
    (hrl : ((shadowStep sh act).state.servers q).role = .leader) :
    act = .becomeLeader q ∨
      (∃ cmd, act = .clientRequest q cmd ∧ (sh.state.servers q).role = .leader) ∨
      (∃ term f succ m, act = .recvAppendEntriesReply q term f succ m ∧
        (sh.state.servers q).role = .leader) ∨
      ((sh.state.servers q).role = .leader ∧
        ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm ∧
        ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∧
        ((shadowStep sh act).state.servers q).matchIndex = (sh.state.servers q).matchIndex ∧
        (((shadowStep sh act).state.servers q).votedFor = (sh.state.servers q).votedFor ∨
          ∃ term cand idx lt, act = .recvRequestVote q term cand idx lt ∧
            rvGrantPred (sh.state.servers q) term cand idx lt ∧
            stepTermDown (sh.state.servers q) term = sh.state.servers q ∧
            ((shadowStep sh act).state.servers q).votedFor = some cand)) := by
  rcases shadowStep_server_cases sh act q with
    hs | ⟨_, _, hs⟩ | ⟨_, hs⟩ | ⟨term, cand, idx, lt, rfl, hgr, hs⟩ | ⟨_, _, _, _, hr, hs⟩ |
    ⟨rfl, _⟩ | ⟨cmd, rfl, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hs⟩ | ⟨term, f, succ, m, rfl, _, hr, _⟩ | ⟨_, _, hs⟩ |
    ⟨_, hs⟩
  case unchanged =>
    exact Or.inr (Or.inr (Or.inr ⟨hs ▸ hrl, by rw [hs], by rw [hs], by rw [hs],
      Or.inl (by rw [hs])⟩))
  case becomeLeader => exact Or.inl rfl
  case clientRequest =>
    simp only [hs, ServerState.clientRequestStep] at hrl
    exact Or.inr (Or.inl ⟨cmd, rfl, hrl⟩)
  case recvAEReply => exact Or.inr (Or.inr (Or.inl ⟨term, f, succ, m, rfl, hr⟩))
  case recvRVGrant =>
    have hsd : stepTermDown (sh.state.servers q) term = sh.state.servers q :=
      stepTermDown_eq_self fun hlt => by simp [hs, stepTermDown, hlt] at hrl
    rw [hs, hsd] at hrl ⊢
    exact Or.inr (Or.inr (Or.inr ⟨hrl, rfl, rfl, rfl,
      Or.inr ⟨term, cand, idx, lt, rfl, hgr, hsd, rfl⟩⟩))
  case advanceCommit =>
    rw [hs] at hrl ⊢
    exact Or.inr (Or.inr (Or.inr ⟨hrl, rfl, rfl, rfl, Or.inl rfl⟩))
  case recvRVReply =>
    rw [hs, hr] at hrl
    cases hrl
  all_goals simp [hs, ServerState.startElectionStep] at hrl

end ShadowCore

section ShadowSim

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Non-dropping shadow labelled transition system. -/
@[expose] def shadowLts : LTS (RaftShadow P V) (RaftAction P V) where
  Tr sh act sh' := raftEnabled sh.state act ∧ sh' = shadowStep sh act

omit [DecidableEq P] [DecidableEq V] in
private lemma enabled_mono_msgs {s₁ s₂ : RaftState P V} {act : RaftAction P V}
    (hen : raftEnabled s₁ act) (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    raftEnabled s₂ act := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> simp only [raftEnabled, raftEnabledCore] at hen ⊢ <;>
    first | exact hen | exact hsub hen | exact ⟨hen.1, hsub hen.2⟩

omit [Fintype P] in
private lemma stepCore_sim {s₁ s₂ : RaftState P V} (act : RaftAction P V)
    (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    (raftStep s₁ act).msgs ⊆ (raftStepCore false s₂ act).msgs ∧
      (raftStep s₁ act).servers = (raftStepCore false s₂ act).servers := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> refine ⟨?_, rfl⟩ <;> dsimp only [raftStep, raftStepCore] <;>
    first | exact hsub | exact Finset.insert_subset_insert _ hsub |
      exact (Finset.erase_subset _ _).trans hsub

/-- Result of simulating a `raftLts` multi-step trace into `shadowLts`. -/
structure ShadowSimResult (sh₀ : RaftShadow P V) (xl : List (RaftAction P V))
    (s : RaftState P V) : Prop where
  /-- Multi-step shadow trace witness. -/
  mtr : shadowLts.MTr sh₀ xl (xl.foldl shadowStep sh₀)
  /-- Live operational messages are a subset of the non-dropping shadow messages. -/
  msgs_sub : s.msgs ⊆ (xl.foldl shadowStep sh₀).state.msgs
  /-- Server states agree identically between operational and shadow executions. -/
  servers_eq : s.servers = (xl.foldl shadowStep sh₀).state.servers
  /-- Shadow operational state equals the non-dropping fold `raftStepCore false`. -/
  state_eq : (xl.foldl shadowStep sh₀).state = xl.foldl (raftStepCore false) sh₀.state

/-- Every finite `raftLts` trace simulates into `shadowLts` with identical server states, a superset
of live messages, and underlying operational state matching `raftStepCore false`. -/
theorem mTr_sim_shadow {s₀ s : RaftState P V} {xl : List (RaftAction P V)}
    (hmtr : raftLts.MTr s₀ xl s) (sh₀ : RaftShadow P V)
    (hsub : s₀.msgs ⊆ sh₀.state.msgs) (hserv : s₀.servers = sh₀.state.servers) :
    ShadowSimResult sh₀ xl s := by
  induction hmtr generalizing sh₀ with
  | refl => exact ⟨LTS.MTr.refl, hsub, hserv, rfl⟩
  | @stepL _ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hsub', hserv'⟩ := stepCore_sim act hsub hserv
    have hst := shadowStep_state sh₀ act
    obtain ⟨hmtr', hs', hsv', hfold'⟩ := ih (shadowStep sh₀ act) (hst ▸ hsub') (hst ▸ hserv')
    exact ⟨LTS.MTr.stepL ⟨enabled_mono_msgs hen hsub hserv, rfl⟩ hmtr',
      hs', hsv', by simpa [hst] using hfold'⟩

end ShadowSim

end Cslib.Distributed.Raft
