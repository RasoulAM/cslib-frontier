/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.LogReplInvariant

/-!
# Internal Layer-4 Commit Invariant and Combined Safety Invariant for Raft

Internal Layer-4 commit invariant (`RaftCommitInv`), combined four-layer inductive invariant
(`RaftInvariant`), and two-state shadow simulation theorem (`two_state_shadows`) used by
`CslibFrontier.Computability.Distributed.Raft.Safety`; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftCommitInv`: Layer-4 invariant tracking leader `matchIndex`
  justification, `commitIndex ≤ log.length`, local commit provenance, and `AppendEntries`
  `leaderCommit` provenance.
* `Cslib.Distributed.Raft.RaftInvariant`: bundled four-layer inductive safety invariant.

## Main results

* `Cslib.Distributed.Raft.raftInvariant_init`,
  `Cslib.Distributed.Raft.raftInvariant_of_mTr`: inductive soundness of `RaftInvariant`.
* `Cslib.Distributed.Raft.shadow_mTr_mono`,
  `Cslib.Distributed.Raft.shadow_mTr_leaderLog_suffix`,
  `Cslib.Distributed.Raft.shadow_mTr_committed_prefix_durable`,
  `Cslib.Distributed.Raft.two_state_shadows`: multi-step shadow monotonicity, leader-log suffix term
  invariance, crash-restart committed-prefix durability, and two-state reachable shadow lifting for
  the Raft safety theorems.
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Layer 4 inductive invariant: leader `matchIndex` soundness, `commitIndex ≤ log.length`, local
`commitIndex` provenance, and `AppendEntries.leaderCommit` provenance. -/
structure RaftCommitInv (sh : RaftShadow P V) : Prop where
  /-- Every positive `matchIndex` at a leader is either its own log length or witnessed by a
  successful current-term `AppendEntries` reply. -/
  matchIndex_inv : ∀ p q, (sh.state.servers p).role = .leader →
    1 ≤ (sh.state.servers p).matchIndex q →
    (q = p ∧ (sh.state.servers p).matchIndex p ≤ (sh.state.servers p).log.length) ∨
      ∃ m, (sh.state.servers p).matchIndex q ≤ m ∧
        RaftMsg.appendEntriesReply (sh.state.servers p).currentTerm q p true m ∈ sh.state.msgs
  /-- Every server's `commitIndex` never exceeds its log length. -/
  commit_le_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length
  /-- Every committed prefix `1 ≤ i ≤ commitIndex` on server `p` agrees with some committed leader
  log from a term `t_c ≤ p.currentTerm`. -/
  commit_source : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
    ∃ t_c k L_c, t_c ≤ (sh.state.servers p).currentTerm ∧ TermCommitted sh t_c k ∧
      i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ (sh.state.servers p).log.take i = L_c.take i
  /-- Every `leaderCommit` advertised in an `AppendEntries` packet of term `t` agrees with some
  committed leader log from a term `t_c ≤ t`. -/
  ae_commit_source : ∀ t leader dst prevIdx prevTerm entries leaderCommit L,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.leaderLog t = some L →
    ∀ i, 1 ≤ i → i ≤ leaderCommit →
    ∃ t_c k L_c, t_c ≤ t ∧ TermCommitted sh t_c k ∧ i ≤ k ∧
      sh.leaderLog t_c = some L_c ∧ L.take i = L_c.take i

/-- Combined four-layer inductive safety invariant over `RaftShadow`. -/
structure RaftInvariant (sh : RaftShadow P V) : Prop where
  /-- Layer 1: term, voting, candidate, and election uniqueness invariant. -/
  term : RaftTermInv sh
  /-- Layer 2: `GoodLog` and `AppendEntries` consistency invariant. -/
  log : RaftLogInv sh
  /-- Layer 3: replicated prefix persistence invariant. -/
  repl : RaftReplInv sh
  /-- Layer 4: `matchIndex` and `commitIndex` provenance invariant. -/
  commit : RaftCommitInv sh

private lemma matchIndex_inv_step {sh : RaftShadow P V} (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {q r : P}
    (h1 : ((shadowStep sh act).state.servers q).role = .leader)
    (h2 : 1 ≤ ((shadowStep sh act).state.servers q).matchIndex r) :
    (r = q ∧ ((shadowStep sh act).state.servers q).matchIndex q ≤
        ((shadowStep sh act).state.servers q).log.length) ∨
      ∃ m, ((shadowStep sh act).state.servers q).matchIndex r ≤ m ∧
        RaftMsg.appendEntriesReply ((shadowStep sh act).state.servers q).currentTerm r q true m ∈
          (shadowStep sh act).state.msgs := by
  have hkeep (hrl : (sh.state.servers q).role = .leader)
      (hct : ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm)
      (hlen : (sh.state.servers q).log.length ≤ ((shadowStep sh act).state.servers q).log.length)
      (hmi : ((shadowStep sh act).state.servers q).matchIndex r =
        (sh.state.servers q).matchIndex r) :
      (r = q ∧ ((shadowStep sh act).state.servers q).matchIndex q ≤
          ((shadowStep sh act).state.servers q).log.length) ∨
        ∃ m, ((shadowStep sh act).state.servers q).matchIndex r ≤ m ∧
          RaftMsg.appendEntriesReply ((shadowStep sh act).state.servers q).currentTerm r q true m ∈
            (shadowStep sh act).state.msgs :=
    (hcm.matchIndex_inv q r hrl (hmi ▸ h2)).imp
      (fun ⟨hrq, hle⟩ => ⟨hrq, le_trans ((hrq ▸ hmi).trans_le hle) hlen⟩)
      fun ⟨m', hm', hmem⟩ => ⟨m', hmi ▸ hm', shadowStep_msgs_sub sh act (hct ▸ hmem)⟩
  rcases shadowStep_role_leader_cases h1 with
    rfl | ⟨cmd, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, hlog, hmi, _⟩
  · simp only [shadowStep_state, raftStepCore, ServerState.becomeLeaderStep, ↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢ with hrq
    · exact Or.inl ⟨hrq, le_rfl⟩
    · omega
  · by_cases hrq : r = q
    · exact hrq ▸ Or.inl ⟨rfl,
        by simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep]⟩
    · exact hkeep hrl0
        (by simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep])
        (by simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep])
        (by simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep, hrq])
  · have hst : (shadowStep sh (.recvAppendEntriesReply q term f succ m)).state.servers q =
        (sh.state.servers q).recvAppendEntriesReplyStep term f succ m := by
      simp [shadowStep_state, raftStepCore]
    dsimp only [ServerState.recvAppendEntriesReplyStep] at hst
    split_ifs at hst with hlt hcond hsucc
    · rw [hst] at h1
      cases h1
    · by_cases hr : r = f ∧ (sh.state.servers q).matchIndex f ≤ m
      · obtain ⟨rfl, hmax⟩ := hr
        exact Or.inr ⟨m, by simp [hst, Nat.max_eq_right hmax],
          shadowStep_msgs_sub sh _ (by
            rw [hst, ← hcond.1, ← hsucc]
            exact hen)⟩
      · refine hkeep hrl0 (by simp [hst]) (by simp [hst]) ?_
        simp only [hst]
        split_ifs with hrf
        · subst hrf
          exact Nat.max_eq_left (Nat.le_of_not_le (not_and.mp hr rfl))
        · rfl
    · exact hkeep hrl0 (by simp [hst]) (by simp [hst]) (by simp [hst])
    · exact hkeep hrl0 (by simp [hst]) (by simp [hst]) (by simp [hst])
  · exact hkeep hrl0 hct (by rw [hlog]) (congrFun hmi r)

omit [DecidableEq P] [DecidableEq V] in
private lemma leaderLog_take_eq_of_termCommitted {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh)
    {t_c term i k : ℕ} {L_c L_ae : List (LogEntry V)}
    (hle : t_c ≤ term) (htc : TermCommitted sh t_c k) (hik : i ≤ k)
    (hLc : sh.leaderLog t_c = some L_c) (hL_ae : sh.leaderLog term = some L_ae) :
    L_ae.take i = L_c.take i := by
  rcases eq_or_lt_of_le hle with rfl | hlt_ae
  · rw [Option.some.inj (hL_ae.symm.trans hLc)]
  · obtain ⟨p_c, L₁, hel_c, hL₁, hk1, hkL, hkt, Q₁, hQ₁, hrep₁⟩ := htc
    obtain rfl := Option.some.inj (hL₁.symm.trans hLc)
    exact (hasPrefix_mono hik (leaderCompleteness_of_inv ht hl hr hel_c hLc hk1 hkL hkt hQ₁
      hrep₁ term L_ae hlt_ae hL_ae)).2

private lemma recvAppendEntries_commit_accept {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh) (hcm : RaftCommitInv sh)
    {p : P} {term : ℕ} {leader : P} {prevIdx prevTerm : ℕ}
    {entries : List (LogEntry V)} {leaderCommit : ℕ}
    (hen : raftEnabled sh.state
      (.recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit))
    (hle : (sh.state.servers p).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.state.servers p).log prevIdx prevTerm) :
    let log' := mergeLog (sh.state.servers p).log prevIdx entries
    let matchIdx := prevIdx + entries.length
    let ci' := max (sh.state.servers p).commitIndex (min leaderCommit matchIdx)
    ci' ≤ log'.length ∧
      ∀ i, 1 ≤ i → i ≤ ci' →
        ∃ t_c k L_c, t_c ≤ term ∧
          TermCommitted (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries
            leaderCommit)) t_c k ∧
          i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ log'.take i = L_c.take i := by
  intro log' matchIdx ci'
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ :=
    hl.ae_msg_inv term leader p prevIdx prevTerm entries leaderCommit hen.2
  have hprev_src : ∀ i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
      i ≤ log'.length ∧ ∃ t_c k L_c, t_c ≤ term ∧
        TermCommitted (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries
          leaderCommit)) t_c k ∧
        i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ log'.take i = L_c.take i := fun i hi1 hici => by
    obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ := hcm.commit_source p i hi1 hici
    have hLae_pref : L_ae.take i = L_c.take i :=
      leaderLog_take_eq_of_termCommitted ht hl hr (le_trans htc_le hle) htc hik hLc hL_ae
    have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae
      (le_trans hici (hcm.commit_le_len p)) (htk.trans hLae_pref.symm)
    exact ⟨hmp.1, t_c, k, L_c, le_trans htc_le hle, termCommitted_mono ht hen htc,
      hik, hLc, hmp.2.trans htk⟩
  refine ⟨Nat.max_le.mpr ⟨?_, le_trans (Nat.min_le_right _ _) (le_length_mergeLog hmat.1)⟩,
    fun i hi1 hici => ?_⟩
  · rcases Nat.eq_zero_or_pos (sh.state.servers p).commitIndex with h0 | hpos
    · omega
    · exact (hprev_src _ hpos le_rfl).1
  · rcases le_or_gt i (sh.state.servers p).commitIndex with h1 | h2
    · exact (hprev_src i hi1 h1).2
    · have him : i ≤ min leaderCommit matchIdx :=
        (le_max_iff.mp hici).resolve_left (not_le.mpr h2)
      obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ :=
        hcm.ae_commit_source term leader p prevIdx prevTerm entries leaderCommit L_ae hen.2 hL_ae i
          hi1 (le_trans him (Nat.min_le_left _ _))
      obtain ⟨_, htake_m, _⟩ := (hl.server_goodLog p).1.mergeLog_dichotomy
        (hl.leader_goodLog term L_ae hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
      have htk_i : log'.take i = L_ae.take i := by
        simpa [log', matchIdx, List.take_take,
          Nat.min_eq_left (le_trans him (Nat.min_le_right _ _))] using
          congrArg (List.take i) htake_m
      exact ⟨t_c, k, L_c, htc_le, termCommitted_mono ht hen htc, hik, hLc, htk_i.trans htk⟩

private lemma commit_source_of_prefix {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {q : P}
    (hci : ((shadowStep sh act).state.servers q).commitIndex = (sh.state.servers q).commitIndex)
    (hpref : (sh.state.servers q).log <+: ((shadowStep sh act).state.servers q).log) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        ∃ t_c k L_c, t_c ≤ ((shadowStep sh act).state.servers q).currentTerm ∧
          TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
          (shadowStep sh act).leaderLog t_c = some L_c ∧
          ((shadowStep sh act).state.servers q).log.take i = L_c.take i := by
  obtain ⟨r, hlog⟩ := hpref
  refine ⟨hci ▸ hlog ▸ le_trans (hcm.commit_le_len q) (by simp), fun i hi1 hici => ?_⟩
  obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ := hcm.commit_source q i hi1 (hci ▸ hici)
  obtain ⟨_, hL_c', ⟨r', rfl⟩⟩ := shadowStep_leaderLog_mono ht hen h4
  have ⟨_, L₁, _, hL₁, _, hkL, _, _⟩ := h2
  obtain rfl := Option.some.inj (h4.symm.trans hL₁)
  refine ⟨t_c, k, L_c ++ r', le_trans h1 (shadowStep_currentTerm_le sh act q),
    termCommitted_mono ht hen h2, h3, hL_c', ?_⟩
  rw [← hlog, List.take_append_of_le_length (le_trans (hci ▸ hici) (hcm.commit_le_len q)), h5,
    List.take_append_of_le_length (le_trans h3 hkL)]

private lemma commit_source_step {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        ∃ t_c k L_c, t_c ≤ ((shadowStep sh act).state.servers q).currentTerm ∧
          TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
          (shadowStep sh act).leaderLog t_c = some L_c ∧
          ((shadowStep sh act).state.servers q).log.take i = L_c.take i := by
  rcases shadowStep_commitIndex_eq_or sh act q with
    hci | ⟨k, rfl, _⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hci, hlog⟩ |
    ⟨rfl, hci⟩
  · rcases shadowStep_log_eq_or sh act q with
      hlog | ⟨cmd, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
    · exact commit_source_of_prefix ht hcm hen hci (hlog ▸ List.prefix_refl _)
    · exact commit_source_of_prefix ht hcm hen hci (hlog ▸ List.prefix_append _ _)
    · obtain ⟨hle', hsrc'⟩ := recvAppendEntries_commit_accept ht hl hr hcm hen hle hmat
      rw [hci, hlog, hct]
      exact ⟨le_trans (le_max_left _ _) hle',
        fun i hi1 hi => hsrc' i hi1 (le_trans hi (le_max_left _ _))⟩
  · have ⟨hlead, hlt_ci, hkL, hkt, hQ⟩ := hen
    obtain ⟨_, hel_q, hL_q, _⟩ := ht.leader_inv q hlead
    have htc_new : TermCommitted sh (sh.state.servers q).currentTerm k :=
      ⟨q, (sh.state.servers q).log, hel_q, hL_q, by omega, hkL, hkt rfl,
        Finset.univ.filter fun u => k ≤ (sh.state.servers q).matchIndex u, hQ, fun u hu => by
          have huk := (Finset.mem_filter.mp hu).2
          exact (hcm.matchIndex_inv q u hlead (by omega)).imp (·.1)
            fun ⟨m, hm, hmem⟩ => ⟨m, le_trans huk hm, hmem⟩⟩
    simp only [shadowStep_state, raftStepCore, ↓reduceIte]
    exact ⟨hkL, fun _ _ hici =>
      ⟨_, k, _, le_rfl, termCommitted_mono ht hen htc_new, hici, hL_q, rfl⟩⟩
  · rw [hci, hlog, hct]
    exact recvAppendEntries_commit_accept ht hl hr hcm hen hle hmat
  · exact ⟨hci ▸ Nat.zero_le _, fun _ hi1 hici => by omega⟩

private lemma ae_commit_source_step {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t : ℕ} {l dst : P} {pi pt : ℕ} {es : List (LogEntry V)} {lc : ℕ} {L : List (LogEntry V)}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs)
    (hL : (shadowStep sh act).leaderLog t = some L)
    {i : ℕ} (hi1 : 1 ≤ i) (hilc : i ≤ lc) :
    ∃ t_c k L_c, t_c ≤ t ∧ TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
      (shadowStep sh act).leaderLog t_c = some L_c ∧ L.take i = L_c.take i := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨_, rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨_, L₀, hL₀, _, _, _⟩ := hl.ae_msg_inv t l dst pi pt es lc hold
    obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ :=
      hcm.ae_commit_source t l dst pi pt es lc L₀ hold hL₀ i hi1 hilc
    obtain ⟨_, hL_c', ⟨r_c, rfl⟩⟩ := shadowStep_leaderLog_mono ht hen h4
    obtain ⟨_, hL', ⟨r, hr⟩⟩ := shadowStep_leaderLog_mono ht hen hL₀
    obtain rfl : L = L₀ ++ r := (Option.some.inj (hL.symm.trans hL')).trans hr.symm
    have ⟨_, L₁, _, hL₁, _, hkL, _, _⟩ := h2
    obtain rfl := Option.some.inj (h4.symm.trans hL₁)
    have hiL₀ : i ≤ L₀.length := by
      have := congrArg List.length h5
      simp [le_trans h3 hkL] at this
      omega
    exact ⟨t_c, k, L_c ++ r_c, h1, termCommitted_mono ht hen h2, h3, hL_c', by
      rw [List.take_append_of_le_length hiL₀, h5, List.take_append_of_le_length (le_trans h3 hkL)]⟩
  · obtain rfl : L = (sh.state.servers l).log :=
      Option.some.inj (hL.symm.trans (ht.leader_log hen.1))
    obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ := hcm.commit_source l i hi1 hilc
    exact ⟨t_c, k, L_c, h1, termCommitted_mono ht hen h2, h3, h4, h5⟩

omit [DecidableEq P] [DecidableEq V] in
/-- The combined four-layer invariant holds in `shadowInit`. -/
theorem raftInvariant_init : RaftInvariant (shadowInit (P := P) (V := V)) :=
  ⟨raftTermInv_init, raftLogInv_init, raftReplInv_init, by
    refine ⟨?_, ?_, fun _ _ _ h => ?_, ?_⟩ <;>
      simp_all [shadowInit, raftInitState, raftInitServer]⟩

private lemma raftInvariant_step {sh : RaftShadow P V} (hinv : RaftInvariant sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftInvariant (shadowStep sh act) :=
  ⟨raftTermInv_step hinv.term hen,
   raftLogInv_step hinv.term hinv.log hen,
   raftReplInv_step hinv.term hinv.log hinv.repl hen,
   ⟨fun _ _ h1 h2 => matchIndex_inv_step hinv.commit hen h1 h2,
    fun q => (commit_source_step hinv.term hinv.log hinv.repl hinv.commit hen q).1,
    fun q => (commit_source_step hinv.term hinv.log hinv.repl hinv.commit hen q).2,
    fun _ _ _ _ _ _ _ _ hm hL _ hi1 hilc =>
      ae_commit_source_step hinv.term hinv.log hinv.commit hen hm hL hi1 hilc⟩⟩

/-- `RaftInvariant` holds at the end of every multi-step `shadowLts` execution starting from a state
satisfying `RaftInvariant`. -/
theorem raftInvariant_of_mTr {sh₀ sh : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₀ xl sh) (hinv : RaftInvariant sh₀) : RaftInvariant sh := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (htr.2.symm ▸ raftInvariant_step hinv htr.1)

/-- Multi-step monotonicity of messages, elected leaders, leader logs, and `TermCommitted` along
`shadowLts` executions preserving `RaftInvariant`. -/
theorem shadow_mTr_mono {sh₁ sh₂ : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₁ xl sh₂) (hinv₁ : RaftInvariant sh₁) :
    sh₁.state.msgs ⊆ sh₂.state.msgs ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L → ∃ L', sh₂.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k, TermCommitted sh₁ t k → TermCommitted sh₂ t k) := by
  induction hmtr with
  | refl => exact ⟨Finset.Subset.rfl, fun _ _ h => h, fun _ L h => ⟨L, h, List.prefix_refl _⟩,
      fun _ _ h => h⟩
  | @stepL s₁ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hm2, hel2, hL2, htc2⟩ := ih (raftInvariant_step hinv₁ hen)
    refine ⟨(shadowStep_msgs_sub s₁ act).trans hm2,
      fun t p hp => hel2 t p (shadowStep_elected_mono hinv₁.term hen hp), fun t L hL => ?_,
      fun t k htc => htc2 t k (termCommitted_mono hinv₁.term hen htc)⟩
    obtain ⟨L', hL', hp1⟩ := shadowStep_leaderLog_mono hinv₁.term hen hL
    exact (hL2 t L' hL').imp fun _ ⟨hL'', hp2⟩ => ⟨hL'', hp1.trans hp2⟩

/-- Along any `shadowLts` execution preserving `RaftInvariant`, every entry appended to
`leaderLog t` carries term `t`. -/
theorem shadow_mTr_leaderLog_suffix {sh₁ sh₂ : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₁ xl sh₂) (hinv₁ : RaftInvariant sh₁)
    {t : ℕ} {L : List (LogEntry V)} (hL : sh₁.leaderLog t = some L) :
    ∃ r, sh₂.leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t := by
  induction hmtr generalizing L with
  | refl => exact ⟨[], by simp [hL], by simp⟩
  | @stepL sh a _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨r₁, hL₁, hr₁⟩ :
        ∃ r₁, (shadowStep sh a).leaderLog t = some (L ++ r₁) ∧ ∀ e ∈ r₁, e.term = t := by
      rcases shadowStep_leaderLog_eq sh a t with
        hll | ⟨_, rfl, rfl, _⟩ | ⟨_, cmd, rfl, rfl, hnew⟩
      · exact ⟨[], by simp [hll, hL], by simp⟩
      · obtain ⟨q, hq⟩ := hinv₁.term.leaderLog_elected _ L hL
        cases (becomeLeader_elected_none hinv₁.term hen).symm.trans hq
      · exact Option.some.inj (hL.symm.trans (hinv₁.term.leader_log hen)) ▸
          ⟨[⟨_, cmd⟩], hnew, by simp⟩
    obtain ⟨r₂, hL₂, hr₂⟩ := ih (raftInvariant_step hinv₁ hen) hL₁
    exact ⟨r₁ ++ r₂, by simpa [List.append_assoc] using hL₂,
      fun e he => (List.mem_append.mp he).elim (hr₁ e) (hr₂ e)⟩

private lemma shadowStep_committed_prefix_durable {sh : RaftShadow P V} (hinv : RaftInvariant sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {p : P} {i t_c k : ℕ} {L_c : List (LogEntry V)}
    (htc_le : t_c ≤ (sh.state.servers p).currentTerm)
    (htc : TermCommitted sh t_c k) (hik : i ≤ k) (hLc : sh.leaderLog t_c = some L_c)
    (hi_len : i ≤ (sh.state.servers p).log.length)
    (htk : (sh.state.servers p).log.take i = L_c.take i) :
    i ≤ ((shadowStep sh act).state.servers p).log.length ∧
      ((shadowStep sh act).state.servers p).log.take i = (sh.state.servers p).log.take i := by
  rcases shadowStep_log_eq_or sh act p with
    hlog | ⟨_, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, _, hlog⟩
  · exact ⟨hlog ▸ hi_len, by rw [hlog]⟩
  · exact ⟨hlog ▸ le_trans hi_len (by simp), by rw [hlog, List.take_append_of_le_length hi_len]⟩
  · obtain ⟨_, L_ae, hL_ae, _, _, hent_ae⟩ :=
      hinv.log.ae_msg_inv term leader p pi pt es lc hen.2
    have hLae_pref : L_ae.take i = L_c.take i :=
      leaderLog_take_eq_of_termCommitted hinv.term hinv.log hinv.repl (le_trans htc_le hle)
        htc hik hLc hL_ae
    rw [hlog]
    exact mergeLog_preserves_common_prefix hmat.1 hent_ae hi_len (htk.trans hLae_pref.symm)

/-- Once server `p`'s log agrees on its length-`i` prefix with a committed leader log from a term
`t_c ≤ (sh₁.state.servers p).currentTerm`, that length-`i` prefix survives verbatim across every
subsequent `shadowLts` execution, including arbitrary `.restart p` transitions. -/
theorem shadow_mTr_committed_prefix_durable {sh₁ sh₂ : RaftShadow P V}
    {xl : List (RaftAction P V)} (hmtr : shadowLts.MTr sh₁ xl sh₂) (hinv₁ : RaftInvariant sh₁)
    {p : P} {i t_c k : ℕ} {L_c : List (LogEntry V)}
    (htc_le : t_c ≤ (sh₁.state.servers p).currentTerm)
    (htc : TermCommitted sh₁ t_c k) (hik : i ≤ k) (hLc : sh₁.leaderLog t_c = some L_c)
    (hi_len : i ≤ (sh₁.state.servers p).log.length)
    (htk : (sh₁.state.servers p).log.take i = L_c.take i) :
    i ≤ (sh₂.state.servers p).log.length ∧
      (sh₂.state.servers p).log.take i = (sh₁.state.servers p).log.take i := by
  induction hmtr generalizing L_c with
  | refl => exact ⟨hi_len, rfl⟩
  | @stepL sh a _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hi_len', htk'⟩ :=
      shadowStep_committed_prefix_durable hinv₁ hen htc_le htc hik hLc hi_len htk
    obtain ⟨_, hL_c', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono hinv₁.term hen hLc
    have ⟨_, L₁, _, hL₁, _, hkL, _, _⟩ := htc
    obtain rfl := Option.some.inj (hLc.symm.trans hL₁)
    obtain ⟨hi_len₂, htk₂⟩ := ih (raftInvariant_step hinv₁ hen)
      (le_trans htc_le (shadowStep_currentTerm_le sh a p))
      (termCommitted_mono hinv₁.term hen htc) hL_c' hi_len'
      (htk'.trans (htk.trans (List.take_append_of_le_length (le_trans hik hkL)).symm))
    exact ⟨hi_len₂, htk₂.trans htk'⟩

/-- Lifts any two reachable states `s₁ ⟶* s₂` along a `raftLts` execution to shadow states
`sh₁, sh₂` satisfying `RaftInvariant` with matching server maps and monotone shadow history. -/
theorem two_state_shadows {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂) :
    ∃ sh₁ sh₂ : RaftShadow P V,
      RaftInvariant sh₁ ∧ RaftInvariant sh₂ ∧
      s₁.servers = sh₁.state.servers ∧ s₂.servers = sh₂.state.servers ∧
      sh₁.state.msgs ⊆ sh₂.state.msgs ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L → ∃ L', sh₂.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k, TermCommitted sh₁ t k → TermCommitted sh₂ t k) := by
  obtain ⟨xl₁, hmtr₁⟩ := hr₁
  obtain ⟨xl₂, hmtr₂⟩ := hreach
  have h1 := mTr_sim_shadow hmtr₁ shadowInit Finset.Subset.rfl rfl
  have hinv₁ := raftInvariant_of_mTr h1.mtr raftInvariant_init
  have h2 := mTr_sim_shadow hmtr₂ _ h1.msgs_sub h1.servers_eq
  obtain ⟨hm, hel, hL, htc⟩ := shadow_mTr_mono h2.mtr hinv₁
  exact ⟨_, _, hinv₁, raftInvariant_of_mTr h2.mtr hinv₁, h1.servers_eq, h2.servers_eq,
    hm, hel, hL, htc⟩

end Cslib.Distributed.Raft
