/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Shadow

/-!
# Internal Layer-1 Term, Voting, and Election Invariant for Raft Safety

Internal quorum-parameterized inductive invariant `RaftTermInvFor` (and its fixed-cluster
strict-majority specialization `RaftTermInv`) tracking term monotonicity, single-vote-per-term
uniqueness, candidate/voter log snapshots, and leader election uniqueness over the non-dropping
shadow LTS (`CslibFrontier.Computability.Distributed.Raft.Shadow`); not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftTermInvFor`: quorum-parameterized Layer-1 invariant on `RaftShadow`.
* `Cslib.Distributed.Raft.RaftTermInv`: fixed-cluster strict-majority specialization of
  `RaftTermInvFor`.
* `Cslib.Distributed.Raft.ShadowStepHyp`: minimal quorum-parameterized enabling hypotheses for
  `shadowStep` preservation across Layers 1-4.

## Main results

* `Cslib.Distributed.Raft.becomeLeader_elected_none`: no server has already been elected in a
  candidate's term when it holds a strict-majority quorum of granted votes.
* `Cslib.Distributed.Raft.shadowStep_elected_mono_of`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_suffix_of`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_mono_of`,
  `Cslib.Distributed.Raft.shadowStep_elected_mono`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_mono`: shadow-history monotonicity lemmas for
  elected leaders and leader logs.
* `Cslib.Distributed.Raft.raftTermInvFor_init`, `Cslib.Distributed.Raft.raftTermInvFor_step`,
  `Cslib.Distributed.Raft.raftTermInv_init`, `Cslib.Distributed.Raft.raftTermInv_step`: inductive
  soundness of `RaftTermInvFor` and `RaftTermInv`.
-/

public section

namespace Cslib.Distributed.Raft

section TermInvCore

variable {P V : Type*}

/-- Quorum-parameterized Layer 1 inductive invariant: term bounds, single-vote-per-term uniqueness,
candidate and voter log snapshots, and per-term election uniqueness under `Quorum`. -/
structure RaftTermInvFor (Quorum : Option (List (LogEntry V)) → Finset P → Prop)
    (sh : RaftShadow P V) : Prop where
  /-- Recorded vote in term `t` has `0 < t ≤ currentTerm` and matches `votedFor` while in `t`. -/
  votedIn_bound : ∀ t v c, sh.votedIn t v = some c →
    0 < t ∧ t ≤ (sh.state.servers v).currentTerm ∧
      (t = (sh.state.servers v).currentTerm → (sh.state.servers v).votedFor = some c)
  /-- Any non-`none` operational `votedFor` is recorded in `votedIn`. -/
  votedFor_eq : ∀ v c, (sh.state.servers v).votedFor = some c →
    sh.votedIn (sh.state.servers v).currentTerm v = some c
  /-- Every candidate snapshot has positive term `≤ currentTerm`, self-vote, and equals `log`
  while the server remains a candidate in that term. -/
  candLog_inv : ∀ t c L, sh.candLog t c = some L →
    0 < t ∧ t ≤ (sh.state.servers c).currentTerm ∧ sh.votedIn t c = some c ∧
      (t = (sh.state.servers c).currentTerm → (sh.state.servers c).role = .candidate →
        (sh.state.servers c).log = L)
  /-- Every `RequestVote` message carries the exact `(length, lastLogTerm)` of `candLog`. -/
  rv_msg_inv : ∀ t c idx lt, RaftMsg.requestVote t c idx lt ∈ sh.state.msgs →
    ∃ L, sh.candLog t c = some L ∧ idx = L.length ∧ lt = lastLogTerm L
  /-- Every recorded vote witnesses `LogUpToDate` of the candidate's log over the voter's log. -/
  voterLog_inv : ∀ t v c, sh.votedIn t v = some c →
    ∃ Lc Lv, sh.candLog t c = some Lc ∧ sh.voterLog t v = some Lv ∧
      LogUpToDate (lastLogTerm Lc) Lc.length (lastLogTerm Lv) Lv.length
  /-- Every granting `RequestVote` reply witnesses a recorded vote in `votedIn`. -/
  rv_reply_inv : ∀ t v c, RaftMsg.requestVoteReply t v c true ∈ sh.state.msgs →
    sh.votedIn t v = some c
  /-- Active candidates have positive term, self-vote, no prior self-election, a candidate log
  snapshot, and valid recorded votes for every member of `votesGranted`. -/
  cand_inv : ∀ c, (sh.state.servers c).role = .candidate →
    0 < (sh.state.servers c).currentTerm ∧
      (sh.state.servers c).votedFor = some c ∧
      sh.elected (sh.state.servers c).currentTerm ≠ some c ∧
      (∃ L, sh.candLog (sh.state.servers c).currentTerm c = some L) ∧
      (∀ v ∈ (sh.state.servers c).votesGranted,
        sh.votedIn (sh.state.servers c).currentTerm v = some c)
  /-- Active leaders have positive term, match `elected` and `leaderLog`, and self-voted. -/
  leader_inv : ∀ p, (sh.state.servers p).role = .leader →
    0 < (sh.state.servers p).currentTerm ∧
      sh.elected (sh.state.servers p).currentTerm = some p ∧
      sh.leaderLog (sh.state.servers p).currentTerm = some (sh.state.servers p).log ∧
      (sh.state.servers p).votedFor = some p
  /-- Every elected leader has positive term, prefix extension from `candLog` to `leaderLog`, and a
  `Quorum` of winning votes relative to its candidate log snapshot. -/
  elected_inv : ∀ t p, sh.elected t = some p →
    0 < t ∧ t ≤ (sh.state.servers p).currentTerm ∧
      (∃ L₀ L, sh.candLog t p = some L₀ ∧ sh.leaderLog t = some L ∧ L₀ <+: L) ∧
      Quorum (sh.candLog t p) (sh.leaderVotes t) ∧
      (∀ v ∈ sh.leaderVotes t, sh.votedIn t v = some p)
  /-- Every recorded `leaderLog` corresponds to an elected leader for that term. -/
  leaderLog_elected : ∀ t L, sh.leaderLog t = some L → ∃ p, sh.elected t = some p

/-- Fixed-cluster Layer 1 inductive invariant specializing `RaftTermInvFor` to strict-majority
quorums `Fintype.card P < 2 * Q.card`. -/
abbrev RaftTermInv [Fintype P] (sh : RaftShadow P V) : Prop :=
  RaftTermInvFor (fun _ Q => Fintype.card P < 2 * Q.card) sh

/-- Minimal quorum-parameterized enabling hypotheses for a `shadowStep` transition across Layers
1-4. -/
structure ShadowStepHyp (Quorum : Option (List (LogEntry V)) → Finset P → Prop)
    (sh : RaftShadow P V) (act : RaftAction P V) : Prop where
  /-- Any `.recvRequestVote` step operates on a live `requestVote` packet. -/
  recvRV : ∀ p t c idx lt, act = .recvRequestVote p t c idx lt →
    RaftMsg.requestVote t c idx lt ∈ sh.state.msgs
  /-- Any granting `.recvRequestVoteReply` step operates on a live granting reply packet. -/
  recvRVReply : ∀ c t v, act = .recvRequestVoteReply c t v true →
    RaftMsg.requestVoteReply t v c true ∈ sh.state.msgs
  /-- Any `.becomeLeader p` step targets a candidate holding a `Quorum` of granted votes with no
  prior elected leader in its term. -/
  becomeLeader : ∀ p, act = .becomeLeader p →
    (sh.state.servers p).role = .candidate ∧
      Quorum (some (sh.state.servers p).log) (sh.state.servers p).votesGranted ∧
      sh.elected (sh.state.servers p).currentTerm = none
  /-- Any `.clientRequest p cmd` step targets an active leader. -/
  clientRequest : ∀ p cmd, act = .clientRequest p cmd → (sh.state.servers p).role = .leader
  /-- Any `.sendAppendEntries l dst count` step targets an active leader. -/
  sendAE : ∀ l dst count, act = .sendAppendEntries l dst count → (sh.state.servers l).role = .leader
  /-- Any `.recvAppendEntries` step operates on a live `appendEntries` packet. -/
  recvAE : ∀ p t l pi pt es lc, act = .recvAppendEntries p t l pi pt es lc →
    RaftMsg.appendEntries t l p pi pt es lc ∈ sh.state.msgs
  /-- Any `.recvAppendEntriesReply` step operates on a live reply packet. -/
  recvAEReply : ∀ q t f succ m, act = .recvAppendEntriesReply q t f succ m →
    RaftMsg.appendEntriesReply t f q succ m ∈ sh.state.msgs

/-- A server's term is at least every term in which it has cast a vote. -/
theorem RaftTermInvFor.votedIn_term_le {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {t : ℕ} {v c : P} (h : sh.votedIn t v = some c) : t ≤ (sh.state.servers v).currentTerm :=
  match ht.votedIn_bound t v c h with | ⟨_, hle, _⟩ => hle

/-- An active leader is the unique elected leader for its current term. -/
theorem RaftTermInvFor.leader_elected {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {p : P} (h : (sh.state.servers p).role = .leader) :
    sh.elected (sh.state.servers p).currentTerm = some p :=
  match ht.leader_inv p h with | ⟨_, hel, _, _⟩ => hel

/-- An active leader's log equals the recorded `leaderLog` for its current term. -/
theorem RaftTermInvFor.leader_log {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {p : P} (h : (sh.state.servers p).role = .leader) :
    sh.leaderLog (sh.state.servers p).currentTerm = some (sh.state.servers p).log :=
  match ht.leader_inv p h with | ⟨_, _, hL, _⟩ => hL

/-- An active candidate's log matches its recorded `candLog` snapshot for its current term. -/
theorem RaftTermInvFor.candLog_eq {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {c : P} {L : List (LogEntry V)} (hrole : (sh.state.servers c).role = .candidate)
    (hL : sh.candLog (sh.state.servers c).currentTerm c = some L) :
    (sh.state.servers c).log = L :=
  match ht.candLog_inv _ c L hL with | ⟨_, _, _, heq⟩ => heq rfl hrole

/-- When candidate `p` holds a strict majority of granted votes, no leader has been elected in `p`'s
term yet. -/
theorem becomeLeader_elected_none [Fintype P] {sh : RaftShadow P V} (ht : RaftTermInv sh) {p : P}
    (hen : (sh.state.servers p).role = .candidate ∧
      Fintype.card P < 2 * (sh.state.servers p).votesGranted.card) :
    sh.elected (sh.state.servers p).currentTerm = none := by
  classical
  obtain ⟨_, _, hel_ne, _, hvotes⟩ := ht.cand_inv p hen.1
  cases h : sh.elected (sh.state.servers p).currentTerm with
  | none => rfl
  | some q =>
    obtain ⟨_, _, _, hQq, hvq⟩ := ht.elected_inv _ q h
    obtain ⟨v, hv⟩ := majority_inter_nonempty hen.2 hQq
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact (hel_ne (Option.some.inj ((hvotes v hv1).symm.trans (hvq v hv2)) ▸ h)).elim

/-- Every fixed-cluster enabled `raftEnabled` action satisfies `ShadowStepHyp` for strict
majorities. -/
theorem ShadowStepHyp.of_raftEnabled [Fintype P] {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    ShadowStepHyp (fun _ Q => Fintype.card P < 2 * Q.card) sh act where
  recvRV _ _ _ _ _ h := by
    subst h
    exact hen
  recvRVReply _ _ _ h := by
    subst h
    exact hen
  becomeLeader _ h := by
    subst h
    exact ⟨hen.1, hen.2, becomeLeader_elected_none ht hen⟩
  clientRequest _ _ h := by
    subst h
    exact hen
  sendAE _ _ _ h := by
    subst h
    exact hen.1
  recvAE _ _ _ _ _ _ _ h := by
    subst h
    exact hen.2
  recvAEReply _ _ _ _ _ h := by
    subst h
    exact hen

/-- `RaftTermInvFor` holds in the initial shadow configuration for any quorum predicate. -/
theorem raftTermInvFor_init {Quorum : Option (List (LogEntry V)) → Finset P → Prop} :
    RaftTermInvFor Quorum (shadowInit (P := P) (V := V)) := by
  constructor <;> simp [shadowInit, raftInitState, raftInitServer]

/-- `RaftTermInv` holds in the initial shadow configuration. -/
theorem raftTermInv_init [Fintype P] : RaftTermInv (shadowInit (P := P) (V := V)) :=
  raftTermInvFor_init

end TermInvCore

/-! ### Shared shadow-history monotonicity and `RaftTermInvFor` preservation -/

section TermInvStep

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

private lemma shadowStep_votedIn_mono {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (act : RaftAction P V) {t : ℕ} {v c : P} (h : sh.votedIn t v = some c) :
    (shadowStep sh act).votedIn t v = some c := by
  rcases shadowStep_vote_eq sh act t v with
    ⟨hv, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨_, _, _, rfl, _, hnone, _, _⟩
  · exact hv.trans h
  · have := ht.votedIn_term_le h
    omega
  · cases hnone.symm.trans h

private lemma shadowStep_candLog_mono {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (act : RaftAction P V) {t : ℕ} {c : P} {L : List (LogEntry V)} (h : sh.candLog t c = some L) :
    (shadowStep sh act).candLog t c = some L := by
  rcases shadowStep_candLog_eq sh act t c with hcl | ⟨rfl, rfl, _⟩
  · exact hcl.trans h
  · obtain ⟨_, hle, _, _⟩ := ht.candLog_inv _ c L h
    omega

/-- Elected leaders per term persist across `shadowStep` whenever `.becomeLeader` targets an
un-elected term. -/
theorem shadowStep_elected_mono_of {sh : RaftShadow P V} {act : RaftAction P V}
    (hnone : ∀ q, act = .becomeLeader q → sh.elected (sh.state.servers q).currentTerm = none)
    {t : ℕ} {p : P} (h : sh.elected t = some p) : (shadowStep sh act).elected t = some p := by
  rcases shadowStep_election_eq sh act t with ⟨he, _⟩ | ⟨q, rfl, rfl, _⟩
  · exact he.trans h
  · cases (hnone q rfl).symm.trans h

/-- Leader logs per term only grow by appending current-term entries across `shadowStep`. -/
theorem shadowStep_leaderLog_suffix_of {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) {act : RaftAction P V}
    (hnone : ∀ q, act = .becomeLeader q → sh.elected (sh.state.servers q).currentTerm = none)
    (hcr : ∀ q cmd, act = .clientRequest q cmd → (sh.state.servers q).role = .leader)
    {t : ℕ} {L : List (LogEntry V)} (h : sh.leaderLog t = some L) :
    ∃ r, (shadowStep sh act).leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t := by
  rcases shadowStep_leaderLog_eq sh act t with
    hll | ⟨q, rfl, rfl, _⟩ | ⟨q, cmd, rfl, rfl, hnew⟩
  · exact ⟨[], by simp [hll, h], by simp⟩
  · obtain ⟨p, hp⟩ := ht.leaderLog_elected _ L h
    cases (hnone q rfl).symm.trans hp
  · obtain rfl : L = (sh.state.servers q).log :=
      Option.some.inj (h.symm.trans (ht.leader_log (hcr q cmd rfl)))
    exact ⟨[⟨_, cmd⟩], hnew, by simp⟩

/-- Leader logs per term only grow by suffix append across `shadowStep`. -/
theorem shadowStep_leaderLog_mono_of {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) {act : RaftAction P V}
    (hnone : ∀ q, act = .becomeLeader q → sh.elected (sh.state.servers q).currentTerm = none)
    (hcr : ∀ q cmd, act = .clientRequest q cmd → (sh.state.servers q).role = .leader)
    {t : ℕ} {L : List (LogEntry V)} (h : sh.leaderLog t = some L) :
    ∃ L', (shadowStep sh act).leaderLog t = some L' ∧ L <+: L' :=
  let ⟨r, hL', _⟩ := shadowStep_leaderLog_suffix_of ht hnone hcr h
  ⟨L ++ r, hL', List.prefix_append L r⟩

private lemma recvRequestVote_grant_votedIn
    {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {p : P} {term : ℕ} {cand : P} {idx lt : ℕ}
    (hgr : rvGrantPred (sh.state.servers p) term cand idx lt) :
    (shadowStep sh (.recvRequestVote p term cand idx lt)).votedIn term p = some cand := by
  cases h : sh.votedIn term p with
  | none => simp [shadowStep, hgr, h]
  | some c₀ =>
    obtain ⟨_, hble, hbeq⟩ := ht.votedIn_bound term p c₀ h
    obtain ⟨hgt, hgv, _⟩ := hgr
    have hsd := stepTermDown_eq_self (by omega : ¬ (sh.state.servers p).currentTerm < term)
    rw [hsd, hbeq (hsd ▸ hgt)] at hgv
    rcases hgv with hx | hx <;> cases hx
    simp [shadowStep, h]

private lemma votedFor_keep_of_cases {sh : RaftShadow P V} {act : RaftAction P V} {p c : P}
    (hvf0 : (sh.state.servers p).votedFor = some c)
    (hcases : ((shadowStep sh act).state.servers p).votedFor = (sh.state.servers p).votedFor ∨
      ∃ term cand idx lt, act = .recvRequestVote p term cand idx lt ∧
        rvGrantPred (sh.state.servers p) term cand idx lt ∧
        stepTermDown (sh.state.servers p) term = sh.state.servers p ∧
        ((shadowStep sh act).state.servers p).votedFor = some cand) :
    ((shadowStep sh act).state.servers p).votedFor = some c := by
  rcases hcases with h | ⟨_, _, _, _, _, ⟨_, hg, _⟩, hsd, hnew⟩
  · exact h.trans hvf0
  · rw [hsd, hvf0] at hg
    rcases hg with hx | hx <;> cases hx
    exact hnew

private lemma votedIn_bound_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) {t : ℕ} {v c : P}
    (h : (shadowStep sh act).votedIn t v = some c) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers v).currentTerm ∧
      (t = ((shadowStep sh act).state.servers v).currentTerm →
        ((shadowStep sh act).state.servers v).votedFor = some c) := by
  rcases shadowStep_vote_eq sh act t v with
    ⟨hv, _⟩ | ⟨rfl, rfl, hnew, _⟩ | ⟨cand, idx, lt, rfl, hgr, _, hnew, _⟩
  · obtain ⟨h1, h2, h3⟩ := ht.votedIn_bound t v c (hv.symm.trans h)
    have hle := shadowStep_currentTerm_le sh act v
    exact ⟨h1, le_trans h2 hle, fun heq => votedFor_keep_of_cases (h3 (by omega))
      (shadowStep_votedFor_of_same_term (by omega))⟩
  · obtain rfl : v = c := Option.some.inj (hnew.symm.trans h)
    simp [shadowStep_state, raftStepCore, ServerState.startElectionStep]
  · obtain rfl := Option.some.inj (h.symm.trans hnew)
    obtain ⟨Lc, hLc, _, _⟩ := ht.rv_msg_inv t c idx lt (hhyp.recvRV v t c idx lt rfl)
    simp [shadowStep_state, raftStepCore, recvRequestVoteStep_def, hgr,
      (ht.candLog_inv t c Lc hLc).1, hgr.1.le]

private lemma candLog_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    {t : ℕ} {c : P} {L : List (LogEntry V)}
    (h : (shadowStep sh act).candLog t c = some L) :
    0 < t ∧ t ≤ ((shadowStep sh act).state.servers c).currentTerm ∧
      (shadowStep sh act).votedIn t c = some c ∧
      (t = ((shadowStep sh act).state.servers c).currentTerm →
        ((shadowStep sh act).state.servers c).role = .candidate →
        ((shadowStep sh act).state.servers c).log = L) := by
  rcases shadowStep_candLog_eq sh act t c with hcl | ⟨rfl, rfl, hnew⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.candLog_inv t c L (hcl.symm.trans h)
    refine ⟨h1, le_trans h2 (shadowStep_currentTerm_le sh act c),
      shadowStep_votedIn_mono ht act h3, fun hteq hrc => ?_⟩
    rcases shadowStep_role_candidate_cases (hhyp.clientRequest c) hrc with
      rfl | ⟨_, _, rfl, _, hrc0, hsv⟩ | ⟨hrc0, hct, hlog, _, _⟩
    · simp [shadowStep_state, raftStepCore, ServerState.startElectionStep] at hteq
      omega
    · rw [hsv] at hteq ⊢
      exact h4 hteq hrc0
    · exact hlog.trans (h4 (hteq.trans hct) hrc0)
  · obtain rfl : (sh.state.servers c).log = L := Option.some.inj (hnew.symm.trans h)
    simp [shadowStep, raftStepCore, ServerState.startElectionStep]

private lemma voterLog_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) {t : ℕ} {v c : P}
    (h : (shadowStep sh act).votedIn t v = some c) :
    ∃ Lc Lv, (shadowStep sh act).candLog t c = some Lc ∧
      (shadowStep sh act).voterLog t v = some Lv ∧
      LogUpToDate (lastLogTerm Lc) Lc.length (lastLogTerm Lv) Lv.length := by
  rcases shadowStep_vote_eq sh act t v with
    ⟨hv, hvl⟩ | ⟨rfl, rfl, hnew, hvl⟩ | ⟨cand, idx, lt, rfl, ⟨_, _, hutd⟩, _, hnew, hvl⟩
  · obtain ⟨Lc, Lv, hLc, hLv, hutd⟩ := ht.voterLog_inv t v c (hv.symm.trans h)
    exact ⟨Lc, Lv, shadowStep_candLog_mono ht act hLc, hvl.trans hLv, hutd⟩
  · obtain rfl : v = c := Option.some.inj (hnew.symm.trans h)
    exact ⟨_, _, by simp [shadowStep], hvl, LogUpToDate.refl _ _⟩
  · obtain rfl := Option.some.inj (h.symm.trans hnew)
    obtain ⟨Lc_rv, hLc_rv, rfl, rfl⟩ := ht.rv_msg_inv t c idx lt (hhyp.recvRV v t c idx lt rfl)
    exact ⟨Lc_rv, _, shadowStep_candLog_mono ht _ hLc_rv, hvl,
      by simpa [stepTermDown_log, lastLogIndex] using hutd⟩

private lemma cand_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) {c : P}
    (hrc : ((shadowStep sh act).state.servers c).role = .candidate) :
    0 < ((shadowStep sh act).state.servers c).currentTerm ∧
      ((shadowStep sh act).state.servers c).votedFor = some c ∧
      (shadowStep sh act).elected ((shadowStep sh act).state.servers c).currentTerm ≠ some c ∧
      (∃ L, (shadowStep sh act).candLog ((shadowStep sh act).state.servers c).currentTerm c =
        some L) ∧
      (∀ v ∈ ((shadowStep sh act).state.servers c).votesGranted,
        (shadowStep sh act).votedIn ((shadowStep sh act).state.servers c).currentTerm v =
          some c) := by
  rcases shadowStep_role_candidate_cases (hhyp.clientRequest c) hrc with
    rfl | ⟨term, voter, rfl, hteq, hrc0, hsv⟩ | ⟨hrc0, hct, _, hvg, hvf_cases⟩
  · have hel_ne : sh.elected ((sh.state.servers c).currentTerm + 1) ≠ some c := fun h => by
      obtain ⟨_, hle, _⟩ := ht.elected_inv _ c h
      omega
    simp only [shadowStep, raftStepCore, ServerState.startElectionStep,
      ↓reduceIte, Finset.mem_singleton]
    exact ⟨Nat.succ_pos _, trivial, hel_ne, ⟨_, rfl⟩, fun _ hv => by simp [hv]⟩
  · rw [hsv]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ht.cand_inv c hrc0
    exact ⟨h1, h2, h3, h4, fun v hv => (Finset.mem_insert.mp hv).elim
      (fun h => by
        rw [h, ← hteq]
        simpa [shadowStep] using ht.rv_reply_inv term voter c (hhyp.recvRVReply c term voter rfl))
      (h5 v)⟩
  · obtain ⟨h1, h2, h3, ⟨L, hL⟩, h5⟩ := ht.cand_inv c hrc0
    have hel_ne : (shadowStep sh act).elected (sh.state.servers c).currentTerm ≠ some c :=
      fun hel => by
        rcases shadowStep_election_eq sh act (sh.state.servers c).currentTerm with
          ⟨he, _⟩ | ⟨p, rfl, _, hnew, _⟩
        · exact h3 (he.symm.trans hel)
        · obtain rfl : p = c := Option.some.inj (hnew.symm.trans hel)
          simp [shadowStep_state, raftStepCore, ServerState.becomeLeaderStep] at hrc
    rw [hct, hvg]
    exact ⟨h1, votedFor_keep_of_cases h2 hvf_cases, hel_ne, ⟨L, shadowStep_candLog_mono ht act hL⟩,
      fun v hv => shadowStep_votedIn_mono ht act (h5 v hv)⟩

private lemma leader_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) {q : P}
    (hrl : ((shadowStep sh act).state.servers q).role = .leader) :
    0 < ((shadowStep sh act).state.servers q).currentTerm ∧
      (shadowStep sh act).elected ((shadowStep sh act).state.servers q).currentTerm = some q ∧
      (shadowStep sh act).leaderLog ((shadowStep sh act).state.servers q).currentTerm =
        some ((shadowStep sh act).state.servers q).log ∧
      ((shadowStep sh act).state.servers q).votedFor = some q := by
  rcases shadowStep_role_leader_cases hrl with
    rfl | ⟨cmd, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, hlog, _, hvf_cases⟩
  · obtain ⟨h1, h2, _, _, _⟩ := ht.cand_inv q (hhyp.becomeLeader q rfl).1
    simp [shadowStep, raftStepCore, ServerState.becomeLeaderStep, h1, h2]
  · obtain ⟨h1, h2, _, h4⟩ := ht.leader_inv q hrl0
    simp [shadowStep, raftStepCore, ServerState.clientRequestStep, h1, h2, h4]
  · dsimp only [shadowStep, raftStepCore, ServerState.recvAppendEntriesReplyStep] at hrl ⊢
    simp only [↓reduceIte] at hrl ⊢
    split_ifs at hrl ⊢ <;> exact ht.leader_inv q hrl0
  · obtain ⟨h1, h2, h3, h4⟩ := ht.leader_inv q hrl0
    have hll : (shadowStep sh act).leaderLog (sh.state.servers q).currentTerm =
        some (sh.state.servers q).log := by
      rcases shadowStep_leaderLog_eq sh act (sh.state.servers q).currentTerm with
        heq | ⟨p, rfl, htq, _⟩ | ⟨p, cmd, rfl, htq, _⟩
      · exact heq.trans h3
      · cases (hhyp.becomeLeader p rfl).2.2.symm.trans (htq ▸ h2)
      · obtain rfl : q = p :=
          Option.some.inj (h2.symm.trans (htq ▸ ht.leader_elected (hhyp.clientRequest p cmd rfl)))
        simpa [shadowStep_state, raftStepCore, ServerState.clientRequestStep] using
          congrArg List.length hlog
    rw [hct, hlog]
    exact ⟨h1, shadowStep_elected_mono_of (fun p hp => (hhyp.becomeLeader p hp).2.2) h2, hll,
      votedFor_keep_of_cases h4 hvf_cases⟩

/-- `RaftTermInvFor` is preserved across every `shadowStep` satisfying `ShadowStepHyp`. -/
theorem raftTermInvFor_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) :
    RaftTermInvFor Quorum (shadowStep sh act) where
  votedIn_bound _ _ _ h := votedIn_bound_step ht hhyp h
  votedFor_eq v c h := by
    rcases shadowStep_votedFor_eq_some h with
      ⟨rfl, rfl, hct⟩ | ⟨_, _, _, rfl, hgr, hct⟩ | ⟨hct, hold⟩
    · rw [hct]
      simp [shadowStep]
    · rw [hct]
      exact recvRequestVote_grant_votedIn ht hgr
    · rw [hct]
      exact shadowStep_votedIn_mono ht act (ht.votedFor_eq v c hold)
  candLog_inv _ _ _ h := candLog_inv_step ht hhyp h
  rv_msg_inv t c idx lt hm := by
    rcases shadowStep_mem_requestVote hm with hold | ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨L, hL, h1, h2⟩ := ht.rv_msg_inv t c idx lt hold
      exact ⟨L, shadowStep_candLog_mono ht act hL, h1, h2⟩
    · exact ⟨(sh.state.servers c).log, by simp [shadowStep], rfl, rfl⟩
  voterLog_inv _ _ _ h := voterLog_inv_step ht hhyp h
  rv_reply_inv t v c hm := by
    rcases shadowStep_mem_requestVoteReply_true hm with hold | ⟨_, _, rfl, hgr⟩
    · exact shadowStep_votedIn_mono ht act (ht.rv_reply_inv t v c hold)
    · exact recvRequestVote_grant_votedIn ht hgr
  cand_inv _ h := cand_inv_step ht hhyp h
  leader_inv _ h := leader_inv_step ht hhyp h
  elected_inv t p h := by
    rcases shadowStep_election_eq sh act t with ⟨he, hv⟩ | ⟨q, rfl, rfl, hnew, hlv⟩
    · obtain ⟨h1, h2, ⟨L₀, L, hL₀, hL, hp'⟩, hQ, h5⟩ := ht.elected_inv t p (he.symm.trans h)
      obtain ⟨L', hL', hpref⟩ := shadowStep_leaderLog_mono_of ht
        (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest hL
      exact ⟨h1, le_trans h2 (shadowStep_currentTerm_le sh act p),
        ⟨L₀, L', shadowStep_candLog_mono ht act hL₀, hL', hp'.trans hpref⟩,
        ((shadowStep_candLog_mono ht act hL₀).trans hL₀.symm).symm ▸ hv ▸ hQ,
        fun v hmem => shadowStep_votedIn_mono ht act (h5 v (hv ▸ hmem))⟩
    · obtain rfl : p = q := Option.some.inj (h.symm.trans hnew)
      obtain ⟨hrc_p, hQ_p, _⟩ := hhyp.becomeLeader p rfl
      obtain ⟨h1, _, _, ⟨L₀, hL₀⟩, h5⟩ := ht.cand_inv p hrc_p
      have hlog := ht.candLog_eq hrc_p hL₀
      exact ⟨h1, shadowStep_currentTerm_le sh _ p,
        ⟨L₀, (sh.state.servers p).log, hL₀, by simp [shadowStep], by rw [hlog]⟩,
        by simpa [shadowStep, hL₀, hlog, hlv] using hQ_p, hlv ▸ h5⟩
  leaderLog_elected t L h := by
    rcases shadowStep_leaderLog_eq sh act t with
      hll | ⟨q, rfl, rfl, _⟩ | ⟨q, cmd, rfl, rfl, _⟩
    · exact (ht.leaderLog_elected t L (hll.symm.trans h)).imp fun _ =>
        shadowStep_elected_mono_of fun w hw => (hhyp.becomeLeader w hw).2.2
    · exact ⟨q, by simp [shadowStep]⟩
    · exact ⟨q, ht.leader_elected (hhyp.clientRequest q cmd rfl)⟩

end TermInvStep

/-! ### Fixed-cluster strict-majority wrappers -/

section TermInvFixed

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Elected leaders per term are permanent across enabled `shadowStep` transitions. -/
theorem shadowStep_elected_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {p : P}
    (h : sh.elected t = some p) : (shadowStep sh act).elected t = some p :=
  shadowStep_elected_mono_of
    (fun p hp => ((ShadowStepHyp.of_raftEnabled ht hen).becomeLeader p hp).2.2) h

/-- Leader logs per term only grow by suffix append across enabled `shadowStep` transitions. -/
theorem shadowStep_leaderLog_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {L : List (LogEntry V)}
    (h : sh.leaderLog t = some L) :
    ∃ L', (shadowStep sh act).leaderLog t = some L' ∧ L <+: L' :=
  have hhyp := ShadowStepHyp.of_raftEnabled ht hen
  shadowStep_leaderLog_mono_of ht (fun p hp => (hhyp.becomeLeader p hp).2.2) hhyp.clientRequest h

/-- `RaftTermInv` is preserved across every enabled `shadowStep`. -/
theorem raftTermInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftTermInv (shadowStep sh act) :=
  raftTermInvFor_step ht (.of_raftEnabled ht hen)

end TermInvFixed

end Cslib.Distributed.Raft
