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

Internal Layer-4 commit invariant components (`MatchIndexInv`, `HasCommittedPrefixFor`,
`RaftCommitInv`), combined four-layer inductive invariant (`RaftInvariant`), and two-state shadow
simulation theorem (`two_state_shadows`) used by
`CslibFrontier.Computability.Distributed.Raft.Safety` (with quorum-independent `shadowStep`
preservation lemmas also reused by `CslibFrontier.Computability.Distributed.Raft.Reconfig.Safety`);
not re-exported by `CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.MatchIndexInv`: leader `matchIndex` soundness invariant.
* `Cslib.Distributed.Raft.HasCommittedPrefixFor`: prefix agreement with a leader log committed
  under a parameterized `Committed` predicate.
* `Cslib.Distributed.Raft.RaftCommitInv`: Layer-4 invariant tracking leader `matchIndex`
  justification, `commitIndex ≤ log.length`, local commit provenance, and `AppendEntries`
  `leaderCommit` provenance.
* `Cslib.Distributed.Raft.RaftInvariant`: bundled four-layer inductive safety invariant.

## Main results

* `Cslib.Distributed.Raft.matchIndexInv_shadowStep`,
  `Cslib.Distributed.Raft.hasCommittedPrefixFor_mono`,
  `Cslib.Distributed.Raft.commit_source_shadowStep_of_ne_ac`,
  `Cslib.Distributed.Raft.ae_commit_source_shadowStep`: quorum-independent Layer-4 preservation
  across non-`advanceCommitIndex` `shadowStep` transitions.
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

section CommitCore

variable {P V : Type*}

/-- Leader `matchIndex` soundness: every positive `matchIndex` at an active leader is either its
own bounded log length or witnessed by a successful current-term `AppendEntries` reply. -/
@[expose] def MatchIndexInv (sh : RaftShadow P V) : Prop :=
  ∀ p q, (sh.state.servers p).role = .leader → 1 ≤ (sh.state.servers p).matchIndex q →
    (q = p ∧ (sh.state.servers p).matchIndex p ≤ (sh.state.servers p).log.length) ∨
      ∃ m, (sh.state.servers p).matchIndex q ≤ m ∧
        RaftMsg.appendEntriesReply (sh.state.servers p).currentTerm q p true m ∈ sh.state.msgs

/-- Prefix `L.take i` agrees with a leader log committed under `Committed` at some term
`t_c ≤ t_max` and index `k ≥ i`. -/
@[expose] def HasCommittedPrefixFor (Committed : RaftShadow P V → ℕ → ℕ → Prop)
    (sh : RaftShadow P V) (t_max i : ℕ) (L : List (LogEntry V)) : Prop :=
  ∃ t_c k L_c, t_c ≤ t_max ∧ Committed sh t_c k ∧ i ≤ k ∧
    sh.leaderLog t_c = some L_c ∧ L.take i = L_c.take i

/-- Layer 4 inductive invariant: leader `matchIndex` soundness, `commitIndex ≤ log.length`, local
`commitIndex` provenance, and `AppendEntries.leaderCommit` provenance. -/
structure RaftCommitInv [Fintype P] (sh : RaftShadow P V) : Prop where
  /-- Every positive `matchIndex` at a leader is either its own log length or witnessed by a
  successful current-term `AppendEntries` reply. -/
  matchIndex_inv : MatchIndexInv sh
  /-- Every server's `commitIndex` never exceeds its log length. -/
  commit_le_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length
  /-- Every committed prefix `1 ≤ i ≤ commitIndex` on server `p` agrees with some committed leader
  log from a term `t_c ≤ p.currentTerm`. -/
  commit_source : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
    HasCommittedPrefixFor TermCommitted sh (sh.state.servers p).currentTerm i
      (sh.state.servers p).log
  /-- Every `leaderCommit` advertised in an `AppendEntries` packet of term `t` agrees with some
  committed leader log from a term `t_c ≤ t`. -/
  ae_commit_source : ∀ t leader dst prevIdx prevTerm entries leaderCommit L,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.leaderLog t = some L →
    ∀ i, 1 ≤ i → i ≤ leaderCommit → HasCommittedPrefixFor TermCommitted sh t i L

/-- Combined four-layer inductive safety invariant over `RaftShadow`. -/
structure RaftInvariant [Fintype P] (sh : RaftShadow P V) : Prop where
  /-- Layer 1: term, voting, candidate, and election uniqueness invariant. -/
  term : RaftTermInv sh
  /-- Layer 2: `GoodLog` and `AppendEntries` consistency invariant. -/
  log : RaftLogInv sh
  /-- Layer 3: replicated prefix persistence invariant. -/
  repl : RaftReplInv sh
  /-- Layer 4: `matchIndex` and `commitIndex` provenance invariant. -/
  commit : RaftCommitInv sh

end CommitCore

/-! ### Quorum-independent Layer-4 `shadowStep` preservation -/

section CommitStepGen

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- `MatchIndexInv` is preserved across every `shadowStep` whose `recvAppendEntriesReply` messages
are live in `sh.state.msgs`. -/
theorem matchIndexInv_shadowStep {sh : RaftShadow P V} (hmi : MatchIndexInv sh)
    {act : RaftAction P V}
    (hrep : ∀ q t f succ m, act = .recvAppendEntriesReply q t f succ m →
      RaftMsg.appendEntriesReply t f q succ m ∈ sh.state.msgs) :
    MatchIndexInv (shadowStep sh act) := by
  intro q r h1 h2
  have hkeep (hrl : (sh.state.servers q).role = .leader)
      (hct : ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm)
      (hlen : (sh.state.servers q).log.length ≤ ((shadowStep sh act).state.servers q).log.length)
      (hmi_r : ((shadowStep sh act).state.servers q).matchIndex r =
        (sh.state.servers q).matchIndex r) :
      (r = q ∧ ((shadowStep sh act).state.servers q).matchIndex q ≤
          ((shadowStep sh act).state.servers q).log.length) ∨
        ∃ m, ((shadowStep sh act).state.servers q).matchIndex r ≤ m ∧
          RaftMsg.appendEntriesReply ((shadowStep sh act).state.servers q).currentTerm r q true m ∈
            (shadowStep sh act).state.msgs :=
    (hmi q r hrl (hmi_r ▸ h2)).imp
      (fun ⟨hrq, hle⟩ => ⟨hrq, le_trans ((hrq ▸ hmi_r).trans_le hle) hlen⟩)
      fun ⟨m', hm', hmem⟩ => ⟨m', hmi_r ▸ hm', shadowStep_msgs_sub sh act (hct ▸ hmem)⟩
  rcases shadowStep_role_leader_cases h1 with
    rfl | ⟨cmd, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, hlog, hmi_eq, _⟩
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
            exact hrep q term r succ m rfl)⟩
      · refine hkeep hrl0 (by simp [hst]) (by simp [hst]) ?_
        simp only [hst]
        split_ifs with hrf
        · subst hrf
          exact Nat.max_eq_left (Nat.le_of_not_le (not_and.mp hr rfl))
        · rfl
    · exact hkeep hrl0 (by simp [hst]) (by simp [hst]) (by simp [hst])
    · exact hkeep hrl0 (by simp [hst]) (by simp [hst]) (by simp [hst])
  · exact hkeep hrl0 hct (by rw [hlog]) (congrFun hmi_eq r)

/-- `HasCommittedPrefixFor Committed` is preserved across `shadowStep` whenever `Committed` is
length-bounded and monotone across `shadowStep`. -/
theorem hasCommittedPrefixFor_mono {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {Committed : RaftShadow P V → ℕ → ℕ → Prop} {sh : RaftShadow P V}
    (ht : RaftTermInvFor Quorum sh) {act : RaftAction P V}
    (hhyp : ShadowStepHyp Quorum sh act)
    (hlen : ∀ t k L, Committed sh t k → sh.leaderLog t = some L → k ≤ L.length)
    (hmono : ∀ t k, Committed sh t k → Committed (shadowStep sh act) t k)
    {t₁ t₂ i : ℕ} {L L' : List (LogEntry V)} (htle : t₁ ≤ t₂) (hiL : i ≤ L.length)
    (hpref : L <+: L') (hcp : HasCommittedPrefixFor Committed sh t₁ i L) :
    HasCommittedPrefixFor Committed (shadowStep sh act) t₂ i L' := by
  obtain ⟨r, rfl⟩ := hpref
  obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ := hcp
  have hkL : k ≤ L_c.length := hlen t_c k L_c h2 h4
  obtain ⟨_, hL_c', ⟨r', rfl⟩⟩ := shadowStep_leaderLog_mono_of ht
    (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest h4
  refine ⟨t_c, k, L_c ++ r', le_trans h1 htle, hmono t_c k h2, h3, hL_c', ?_⟩
  rw [List.take_append_of_le_length hiL, h5, List.take_append_of_le_length (le_trans h3 hkL)]

private lemma recvAE_commit_accept_of {Committed : RaftShadow P V → ℕ → ℕ → Prop}
    {sh : RaftShadow P V} (hl : RaftLogInv sh)
    {p : P} {term : ℕ} {leader : P} {prevIdx prevTerm : ℕ}
    {entries : List (LogEntry V)} {leaderCommit : ℕ}
    (hm : RaftMsg.appendEntries term leader p prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs)
    (hle : (sh.state.servers p).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.state.servers p).log prevIdx prevTerm)
    (hcm_len : (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length)
    (hcm_src : ∀ i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
      HasCommittedPrefixFor Committed sh (sh.state.servers p).currentTerm i
        (sh.state.servers p).log)
    (hae_src : ∀ L, sh.leaderLog term = some L → ∀ i, 1 ≤ i → i ≤ leaderCommit →
      HasCommittedPrefixFor Committed sh term i L)
    (hmono : ∀ t k, Committed sh t k →
      Committed (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries
        leaderCommit)) t k)
    (hlc : ∀ t_c k L_c L', t_c < term → Committed sh t_c k → sh.leaderLog t_c = some L_c →
      sh.leaderLog term = some L' → HasPrefix L' L_c k) :
    let log' := mergeLog (sh.state.servers p).log prevIdx entries
    let ci' := max (sh.state.servers p).commitIndex (min leaderCommit (prevIdx + entries.length))
    ci' ≤ log'.length ∧
      ∀ i, 1 ≤ i → i ≤ ci' → HasCommittedPrefixFor Committed
        (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit))
        term i log' := by
  intro log' ci'
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ :=
    hl.ae_msg_inv term leader p prevIdx prevTerm entries leaderCommit hm
  have hprev_src (i : ℕ) (hi1 : 1 ≤ i) (hici : i ≤ (sh.state.servers p).commitIndex) :
      i ≤ log'.length ∧ HasCommittedPrefixFor Committed
        (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit))
        term i log' := by
    obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ := hcm_src i hi1 hici
    have hLae_pref : L_ae.take i = L_c.take i := by
      rcases eq_or_lt_of_le (le_trans htc_le hle) with rfl | hlt_ae
      · rw [Option.some.inj (hL_ae.symm.trans hLc)]
      · exact (hasPrefix_mono hik (hlc t_c k L_c L_ae hlt_ae htc hLc hL_ae)).2
    have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae
      (le_trans hici hcm_len) (htk.trans hLae_pref.symm)
    exact ⟨hmp.1, t_c, k, L_c, le_trans htc_le hle, hmono t_c k htc, hik, hLc, hmp.2.trans htk⟩
  refine ⟨Nat.max_le.mpr ⟨?_, le_trans (Nat.min_le_right _ _) (le_length_mergeLog hmat.1)⟩,
    fun i hi1 hici => ?_⟩
  · rcases Nat.eq_zero_or_pos (sh.state.servers p).commitIndex with h0 | hpos
    · omega
    · exact (hprev_src _ hpos le_rfl).1
  · rcases le_or_gt i (sh.state.servers p).commitIndex with h1 | h2
    · exact (hprev_src i hi1 h1).2
    · have him : i ≤ min leaderCommit (prevIdx + entries.length) :=
        (le_max_iff.mp hici).resolve_left (not_le.mpr h2)
      obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ :=
        hae_src L_ae hL_ae i hi1 (le_trans him (Nat.min_le_left _ _))
      obtain ⟨_, htake_m, _⟩ := (hl.server_goodLog p).1.mergeLog_dichotomy
        (hl.leader_goodLog term L_ae hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
      have htk_i : log'.take i = L_ae.take i := by
        simpa [log', List.take_take, Nat.min_eq_left (le_trans him (Nat.min_le_right _ _))] using
          congrArg (List.take i) htake_m
      exact ⟨t_c, k, L_c, htc_le, hmono t_c k htc, hik, hLc, htk_i.trans htk⟩

/-- Preservation of `commit_le_len` and `commit_source` across any non-`advanceCommitIndex`
`shadowStep` for a length-bounded, monotone, Leader-Complete `Committed` predicate. -/
theorem commit_source_shadowStep_of_ne_ac
    {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {Committed : RaftShadow P V → ℕ → ℕ → Prop} {sh : RaftShadow P V}
    (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    (hne_ac : ∀ p k, act ≠ .advanceCommitIndex p k)
    (hcm_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length)
    (hcm_src : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
      HasCommittedPrefixFor Committed sh (sh.state.servers p).currentTerm i
        (sh.state.servers p).log)
    (hae_src : ∀ t l dst pi pt es lc L,
      RaftMsg.appendEntries t l dst pi pt es lc ∈ sh.state.msgs →
      sh.leaderLog t = some L → ∀ i, 1 ≤ i → i ≤ lc → HasCommittedPrefixFor Committed sh t i L)
    (hlen : ∀ t k L, Committed sh t k → sh.leaderLog t = some L → k ≤ L.length)
    (hmono : ∀ t k, Committed sh t k → Committed (shadowStep sh act) t k)
    (hlc : ∀ t_c k L_c t' L', t_c < t' → Committed sh t_c k → sh.leaderLog t_c = some L_c →
      sh.leaderLog t' = some L' → HasPrefix L' L_c k) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        HasCommittedPrefixFor Committed (shadowStep sh act)
          ((shadowStep sh act).state.servers q).currentTerm i
          ((shadowStep sh act).state.servers q).log := by
  have hof_pref (hci : ((shadowStep sh act).state.servers q).commitIndex =
      (sh.state.servers q).commitIndex)
      (hpref : (sh.state.servers q).log <+: ((shadowStep sh act).state.servers q).log) :=
    And.intro (hci ▸ le_trans (hcm_len q) hpref.length_le) fun i hi1 hici =>
      hasCommittedPrefixFor_mono ht hhyp hlen hmono (shadowStep_currentTerm_le sh act q)
        (le_trans (hci ▸ hici) (hcm_len q)) hpref (hcm_src q i hi1 (hci ▸ hici))
  rcases shadowStep_commitIndex_eq_or sh act q with
    hci | ⟨k, rfl, _⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hci, hlog⟩ | ⟨rfl, hci⟩
  · rcases shadowStep_log_eq_or sh act q with
      hlog | ⟨_, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
    · exact hof_pref hci (hlog ▸ List.prefix_refl _)
    · exact hof_pref hci (hlog ▸ List.prefix_append _ _)
    · have hm := hhyp.recvAE q term leader pi pt es lc rfl
      obtain ⟨hle', hsrc'⟩ := recvAE_commit_accept_of hl hm hle hmat (hcm_len q) (hcm_src q)
        (fun L hL => hae_src term leader q pi pt es lc L hm hL) hmono
        (fun t_c k L_c L' => hlc t_c k L_c term L')
      rw [hci, hlog, hct]
      exact ⟨le_trans (le_max_left _ _) hle',
        fun i hi1 hi => hsrc' i hi1 (le_trans hi (le_max_left _ _))⟩
  · exact absurd rfl (hne_ac q k)
  · have hm := hhyp.recvAE q term leader pi pt es lc rfl
    rw [hci, hlog, hct]
    exact recvAE_commit_accept_of hl hm hle hmat (hcm_len q) (hcm_src q)
      (fun L hL => hae_src term leader q pi pt es lc L hm hL) hmono
      (fun t_c k L_c L' => hlc t_c k L_c term L')
  · exact ⟨hci ▸ Nat.zero_le _, fun _ hi1 hici => by omega⟩

/-- Preservation of `ae_commit_source` across any `shadowStep` for a length-bounded, monotone
`Committed` predicate. -/
theorem ae_commit_source_shadowStep {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {Committed : RaftShadow P V → ℕ → ℕ → Prop} {sh : RaftShadow P V}
    (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    (hcm_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length)
    (hcm_src : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
      HasCommittedPrefixFor Committed sh (sh.state.servers p).currentTerm i
        (sh.state.servers p).log)
    (hae_src : ∀ t l dst pi pt es lc L,
      RaftMsg.appendEntries t l dst pi pt es lc ∈ sh.state.msgs →
      sh.leaderLog t = some L → ∀ i, 1 ≤ i → i ≤ lc → HasCommittedPrefixFor Committed sh t i L)
    (hlen : ∀ t k L, Committed sh t k → sh.leaderLog t = some L → k ≤ L.length)
    (hmono : ∀ t k, Committed sh t k → Committed (shadowStep sh act) t k)
    {t : ℕ} {l dst : P} {pi pt : ℕ} {es : List (LogEntry V)} {lc : ℕ} {L : List (LogEntry V)}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs)
    (hL : (shadowStep sh act).leaderLog t = some L)
    {i : ℕ} (hi1 : 1 ≤ i) (hilc : i ≤ lc) :
    HasCommittedPrefixFor Committed (shadowStep sh act) t i L := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨count, rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨_, L₀, hL₀, _, _, _⟩ := hl.ae_msg_inv t l dst pi pt es lc hold
    have hsrc := hae_src t l dst pi pt es lc L₀ hold hL₀ i hi1 hilc
    obtain ⟨_, hL', hpref⟩ := shadowStep_leaderLog_mono_of ht
      (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest hL₀
    have hEq : L = _ := Option.some.inj (hL.symm.trans hL')
    have hiL₀ : i ≤ L₀.length := by
      obtain ⟨t_c, k, L_c, _, htc, hik, hLc, h5⟩ := hsrc
      have := congrArg List.length h5
      simp [le_trans hik (hlen t_c k L_c htc hLc)] at this
      omega
    exact hEq ▸ hasCommittedPrefixFor_mono ht hhyp hlen hmono le_rfl hiL₀ hpref hsrc
  · obtain rfl : L = (sh.state.servers l).log :=
      Option.some.inj (hL.symm.trans (ht.leader_log (hhyp.sendAE l dst count rfl)))
    exact hasCommittedPrefixFor_mono ht hhyp hlen hmono le_rfl
      (le_trans hilc (hcm_len l)) List.prefix_rfl (hcm_src l i hi1 hilc)

end CommitStepGen

/-! ### Fixed-cluster `RaftInvariant` soundness and multi-step shadow simulation -/

section CoreFixed

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

omit [DecidableEq P] [DecidableEq V] in
private lemma termCommitted_le_length {sh : RaftShadow P V} {t k : ℕ} {L : List (LogEntry V)}
    (htc : TermCommitted sh t k) (hL : sh.leaderLog t = some L) : k ≤ L.length := by
  obtain ⟨_, L₁, _, hL₁, _, hkL, _⟩ := htc
  exact Option.some.inj (hL₁.symm.trans hL) ▸ hkL

omit [DecidableEq P] [DecidableEq V] in
private lemma leaderLog_prefix_of_termCommitted {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh)
    {t_c k t' : ℕ} {L_c L' : List (LogEntry V)} (hlt : t_c < t') (htc : TermCommitted sh t_c k)
    (hLc : sh.leaderLog t_c = some L_c) (hL' : sh.leaderLog t' = some L') :
    HasPrefix L' L_c k := by
  obtain ⟨p_c, L₁, hel_c, hL₁, hk1, hkL, hkt, Q₁, hQ₁, hrep₁⟩ := htc
  obtain rfl := Option.some.inj (hL₁.symm.trans hLc)
  exact leaderCompleteness_of_inv ht hl hr hel_c hLc hk1 hkL hkt hQ₁ hrep₁ t' L' hlt hL'

private lemma commit_source_step {sh : RaftShadow P V} (hinv : RaftInvariant sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        HasCommittedPrefixFor TermCommitted (shadowStep sh act)
          ((shadowStep sh act).state.servers q).currentTerm i
          ((shadowStep sh act).state.servers q).log := by
  by_cases hac : ∃ p k, act = .advanceCommitIndex p k
  · obtain ⟨p, k, rfl⟩ := hac
    by_cases hq : q = p
    · subst hq
      have ⟨hlead, hlt_ci, hkL, hkt, hQ⟩ := hen
      obtain ⟨_, hel_q, hL_q, _⟩ := hinv.term.leader_inv q hlead
      have htc_new : TermCommitted sh (sh.state.servers q).currentTerm k :=
        ⟨q, (sh.state.servers q).log, hel_q, hL_q, by omega, hkL, hkt rfl,
          Finset.univ.filter fun u => k ≤ (sh.state.servers q).matchIndex u, hQ, fun u hu => by
            have huk := (Finset.mem_filter.mp hu).2
            exact (hinv.commit.matchIndex_inv q u hlead (by omega)).imp (·.1)
              fun ⟨m, hm, hmem⟩ => ⟨m, le_trans huk hm, hmem⟩⟩
      simp only [shadowStep_state, raftStepCore, ↓reduceIte]
      exact ⟨hkL, fun _ _ hici =>
        ⟨_, k, _, le_rfl, termCommitted_mono hinv.term hen htc_new, hici, hL_q, rfl⟩⟩
    · simp only [shadowStep_state, raftStepCore, hq, ↓reduceIte]
      exact ⟨hinv.commit.commit_le_len q, fun i hi1 hici =>
        hasCommittedPrefixFor_mono hinv.term (.of_raftEnabled hinv.term hen)
          (fun _ _ _ => termCommitted_le_length) (fun _ _ => termCommitted_mono hinv.term hen)
          le_rfl (le_trans hici (hinv.commit.commit_le_len q)) List.prefix_rfl
          (hinv.commit.commit_source q i hi1 hici)⟩
  · push Not at hac
    exact commit_source_shadowStep_of_ne_ac hinv.term hinv.log (.of_raftEnabled hinv.term hen) hac
      hinv.commit.commit_le_len hinv.commit.commit_source hinv.commit.ae_commit_source
      (fun _ _ _ => termCommitted_le_length) (fun _ _ => termCommitted_mono hinv.term hen)
      (fun _ _ _ _ _ => leaderLog_prefix_of_termCommitted hinv.term hinv.log hinv.repl) q

omit [DecidableEq P] [DecidableEq V] in
/-- The combined four-layer invariant holds in `shadowInit`. -/
theorem raftInvariant_init : RaftInvariant (shadowInit (P := P) (V := V)) :=
  ⟨raftTermInv_init, raftLogInv_init, raftReplInv_init, by
    refine ⟨?_, ?_, fun _ _ _ h => ?_, ?_⟩ <;>
      simp_all [MatchIndexInv, shadowInit, raftInitState, raftInitServer]⟩

private lemma raftInvariant_step {sh : RaftShadow P V} (hinv : RaftInvariant sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftInvariant (shadowStep sh act) :=
  have hhyp := ShadowStepHyp.of_raftEnabled hinv.term hen
  ⟨raftTermInv_step hinv.term hen,
   raftLogInv_step hinv.term hinv.log hen,
   raftReplInv_step hinv.term hinv.log hinv.repl hen,
   ⟨matchIndexInv_shadowStep hinv.commit.matchIndex_inv hhyp.recvAEReply,
    fun q => (commit_source_step hinv hen q).1,
    fun q => (commit_source_step hinv hen q).2,
    fun _ _ _ _ _ _ _ _ hm hL _ hi1 hilc =>
      ae_commit_source_shadowStep hinv.term hinv.log hhyp
        hinv.commit.commit_le_len hinv.commit.commit_source hinv.commit.ae_commit_source
        (fun _ _ _ => termCommitted_le_length) (fun _ _ => termCommitted_mono hinv.term hen)
        hm hL hi1 hilc⟩⟩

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
    have hhyp := ShadowStepHyp.of_raftEnabled hinv₁.term hen
    obtain ⟨r₁, hL₁, hr₁⟩ := shadowStep_leaderLog_suffix_of hinv₁.term
      (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest hL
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
    have hLae_pref : L_ae.take i = L_c.take i := by
      rcases eq_or_lt_of_le (le_trans htc_le hle) with rfl | hlt_ae
      · rw [Option.some.inj (hL_ae.symm.trans hLc)]
      · exact (hasPrefix_mono hik
          (leaderLog_prefix_of_termCommitted hinv.term hinv.log hinv.repl hlt_ae htc hLc hL_ae)).2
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
    have hkL := termCommitted_le_length htc hLc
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

end CoreFixed

end Cslib.Distributed.Raft
