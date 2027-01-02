/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs
import CslibFrontier.Computability.Distributed.Raft.Reconfig.Invariant

/-!
# Joint-Consensus Raft Safety Properties Across Reconfigurations and Restarts

Proves all five Raft safety properties (Figure 3, p. 309) and both §6 joint-consensus guarantees
(Figure 11, p. 315 and Issue 2 removed-leader step-down, p. 315 of [OngaroOusterhout2014]) over
the ghost-free operational joint-consensus Raft LTS
(`CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs`, covering arbitrary
`C_old -> C_{old,new} -> C_new` reconfigurations and crash-recovery `.restart` transitions),
keeping `CslibFrontier.Computability.Distributed.Raft.Reconfig.Invariant` internal.

## Main results

* `Cslib.Distributed.Raft.reconfig_electionSafety`: **Election Safety** (Figure 3, p. 309, §6).
* `Cslib.Distributed.Raft.reconfig_leaderAppendOnly`: **Leader Append-Only** (Figure 3, p. 309).
* `Cslib.Distributed.Raft.reconfig_logMatching`: **Log Matching** (Figure 3, p. 309).
* `Cslib.Distributed.Raft.reconfig_leaderCompleteness`: **Leader Completeness** (Figure 3, p. 309).
* `Cslib.Distributed.Raft.reconfig_stateMachineSafety`: **State Machine Safety** (Figure 3, p. 309).
* `Cslib.Distributed.Raft.reconfig_no_disjoint_active_quorums`: **No Disjoint Active Quorums**
  (Figure 11, p. 315): `C_old` and `C_new` never both make unilateral decisions at the same term.
* `Cslib.Distributed.Raft.reconfig_leader_stepDown_on_removal`: **Removed-Leader Step-Down**
  (§6, Issue 2, p. 315): upon committing `C_new` with `L ∉ C_new`, leader `L` steps down without
  counting itself in `C_new` majorities.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 3 (p. 309) and §6 (pp. 314-315, Figure 11)
-/

namespace Cslib.Distributed.Raft

open Cslib

private abbrev RLog (P V : Type*) := List (LogEntry (ReconfigPayload V P))
private abbrev RAct (P V : Type*) := RaftAction P (ReconfigPayload V P)

/-! ### Private Layers 4, 5, and `.advanceCommitIndex` preservation -/

section InternalPreservation

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] {initCfg : RaftConfig P}
  {sh : ReconfigShadow P V}

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
private lemma exists_min_config_gt {log : RLog P V} {j₀ : ℕ} (hlt : j₀ < lastConfigIndex log) :
    ∃ j₁ t₁ c₁, j₀ < j₁ ∧ j₁ ≤ log.length ∧
      logEntry? log j₁ = some ⟨t₁, .config c₁⟩ ∧ lastConfigIndex (log.take (j₁ - 1)) ≤ j₀ := by
  classical
  have hex : ∃ j, j₀ < j ∧ ∃ t₁ c₁, logEntry? log j = some ⟨t₁, .config c₁⟩ := by
    obtain ⟨t₁, ht₁⟩ :=
      logEntry?_lastConfigIndex_of_pos (.single (∅ : Finset P)) (Nat.zero_lt_of_lt hlt)
    exact ⟨lastConfigIndex log, hlt, t₁, _, ht₁⟩
  let j₁ := Nat.find hex
  obtain ⟨hgt, t₁, c₁, hj₁⟩ := Nat.find_spec hex
  refine ⟨j₁, t₁, c₁, hgt, logEntry?_some_le hj₁, hj₁, ?_⟩
  by_contra hnot
  have hpos : 0 < lastConfigIndex (log.take (j₁ - 1)) := by omega
  obtain ⟨t₂, ht₂⟩ := logEntry?_lastConfigIndex_of_pos (.single (∅ : Finset P)) hpos
  have hle := (lastConfigIndex_take_le log (j₁ - 1)).2
  rw [logEntry?_take_of_le hle] at ht₂
  have := logEntry?_some_pos ht₂
  exact Nat.find_min hex (by omega : lastConfigIndex (log.take (j₁ - 1)) < j₁)
    ⟨by omega, t₂, _, ht₂⟩

omit [Fintype P] [DecidableEq V] in
private lemma termCommittedAt_le_length {t k : ℕ} {L : RLog P V}
    (htc : ∃ k_cfg, TermCommittedAt initCfg sh t k k_cfg) (hL : sh.leaderLog t = some L) :
    k ≤ L.length := by
  obtain ⟨_, _, L₁, _, hL₁, _, hk_cfg, hcfg_L, _⟩ := htc
  exact Option.some.inj (hL₁.symm.trans hL) ▸ le_trans hk_cfg hcfg_L

omit [Fintype P] in
private lemma termCommittedAt_mono (ht : ReconfigTermInv initCfg sh) {act' : RAct P V}
    (hhyp : ShadowStepHyp
      (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh act')
    {t k k_cfg : ℕ} (htc : TermCommittedAt initCfg sh t k k_cfg) :
    TermCommittedAt initCfg (shadowStep sh act') t k k_cfg := by
  obtain ⟨p, L, hel, hL, hk1, hk_cfg, hcfg_L, hkt, Q, hQ, hrep⟩ := htc
  have hnone := fun w hw => (hhyp.becomeLeader w hw).2.2
  obtain ⟨_, hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono_of ht hnone hhyp.clientRequest hL
  refine ⟨p, L ++ r, shadowStep_elected_mono_of hnone hel, hL', hk1, hk_cfg,
    le_trans hcfg_L (by simp), (logTerm_append_left (le_trans hk_cfg hcfg_L)).trans hkt, Q, ?_,
    fun q hq => (hrep q hq).imp id fun ⟨m, hm, hm'⟩ => ⟨m, hm, shadowStep_msgs_sub sh act' hm'⟩⟩
  rw [List.take_append_of_le_length hcfg_L]
  exact hQ

omit [Fintype P] in
private lemma goodConfigLog_mono (ht : ReconfigTermInv initCfg sh) {act' : RAct P V}
    (hhyp : ShadowStepHyp
      (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh act')
    {L : RLog P V} (hg : GoodConfigLog initCfg sh L) :
    GoodConfigLog initCfg (shadowStep sh act') L := by
  intro j t_j cfg he
  obtain ⟨hstep, hcomm⟩ := hg j t_j cfg he
  refine ⟨hstep, fun hpos => ?_⟩
  obtain ⟨t_c, k, k_cfg, L_c, htc_le, hjk, htc, hLc, htk, hlast⟩ := hcomm hpos
  have ⟨_, L₁, _, hL₁, _, hk_cfg, hcfg_L, _⟩ := htc
  have hEq : L₁ = L_c := Option.some.inj (hL₁.symm.trans hLc)
  subst L₁
  obtain ⟨_, hLc', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono_of ht
    (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest hLc
  exact ⟨t_c, k, k_cfg, L_c ++ r, htc_le, hjk, termCommittedAt_mono ht hhyp htc, hLc',
    by rw [List.take_append_of_le_length (le_trans hjk (le_trans hk_cfg hcfg_L)), htk],
    by rw [List.take_append_of_le_length hcfg_L, hlast]⟩

private lemma commitInv_shadowStep (hb : ReconfigInvariant initCfg sh) {act' : RAct P V}
    (hen : ReconfigShadowEnabled initCfg sh act')
    (hhyp : ShadowStepHyp
      (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh act') :
    ReconfigCommitInv initCfg (shadowStep sh act') := by
  have hne_ac : ∀ p k, act' ≠ .advanceCommitIndex p k := by
    intro p k h
    subst h
    exact hen
  have hmono : ∀ t k, (∃ k_cfg, TermCommittedAt initCfg sh t k k_cfg) →
      ∃ k_cfg, TermCommittedAt initCfg (shadowStep sh act') t k k_cfg :=
    fun _ _ ⟨k_cfg, htc⟩ => ⟨k_cfg, termCommittedAt_mono hb.term hhyp htc⟩
  have hsrc := commit_source_shadowStep_of_ne_ac hb.term hb.log hhyp hne_ac
    hb.commit.commit_le_len hb.commit.commit_source hb.commit.ae_commit_source
    (fun _ _ _ => termCommittedAt_le_length) hmono
    fun t_c k L_c t' L' hlt ⟨k_cfg, htc⟩ hLc hL' =>
      reconfig_leaderCompleteness_of_inv hb t' t_c k k_cfg L_c L' hlt htc hLc hL'
  refine ⟨matchIndexInv_shadowStep hb.commit.matchIndex_inv hhyp.recvAEReply,
    fun q => (hsrc q).1, fun q hrl => ?_, fun q => (hsrc q).2,
    fun _ _ _ _ _ _ _ _ hm hL _ hi1 hilc =>
      ae_commit_source_shadowStep hb.term hb.log hhyp hb.commit.commit_le_len
        hb.commit.commit_source hb.commit.ae_commit_source
        (fun _ _ _ => termCommittedAt_le_length) hmono hm hL hi1 hilc⟩
  rcases shadowStep_role_leader_cases hrl with
    rfl | ⟨payload, rfl, hrl0⟩ | ⟨_, _, _, _, rfl, hrl0⟩ | ⟨hrl0, _, hlog, _, _⟩
  · obtain ⟨_, hmem, _⟩ := hen
    simp only [shadowStep_state, raftStepCore, ↓reduceIte, ServerState.becomeLeaderStep]
    exact Or.inl hmem
  · simp only [shadowStep_state, raftStepCore, ↓reduceIte, ServerState.clientRequestStep]
    cases payload with
    | cmd v =>
      simpa [activeConfig_append, lastConfigIndex_append_singleton_cmd] using
        hb.commit.leader_mem_or_uncommitted q hrl0
    | config c =>
      have hlen := hb.commit.commit_le_len q
      rw [lastConfigIndex_append_singleton_config]
      exact Or.inr (by omega)
  · dsimp only [shadowStep, raftStepCore, ServerState.recvAppendEntriesReplyStep] at hrl ⊢
    simp only [↓reduceIte] at hrl ⊢
    split_ifs at hrl ⊢ <;> exact hb.commit.leader_mem_or_uncommitted q hrl0
  · have hci_eq : ((shadowStep sh act').state.servers q).commitIndex =
        (sh.state.servers q).commitIndex := by
      rcases shadowStep_commitIndex_eq_or sh act' q with
        h | ⟨_, rfl, _⟩ | ⟨term, _, _, _, _, _, rfl, hle, _, _, _, _⟩ | ⟨rfl, _⟩
      · exact h
      · exact hen.elim
      · simp only [shadowStep_state, raftStepCore, ↓reduceIte, recvAppendEntriesStep_def] at hrl
        split_ifs at hrl with h1 h2
        dsimp only [stepTermDown] at h1
        split_ifs at h1 <;> omega
      · simp [shadowStep_state, raftStepCore] at hrl
    rw [hlog, hci_eq]
    exact hb.commit.leader_mem_or_uncommitted q hrl0

omit [DecidableEq V] in
private lemma goodConfigLog_append_payload (hb : ReconfigInvariant initCfg sh) {q : P}
    {payload : ReconfigPayload V P}
    (hen : ReconfigShadowEnabled initCfg sh (.clientRequest q payload)) :
    GoodConfigLog initCfg sh
      ((sh.state.servers q).log ++ [LogEntry.mk (sh.state.servers q).currentTerm payload]) := by
  set L := (sh.state.servers q).log
  set t := (sh.state.servers q).currentTerm
  intro j t_j cfg he
  have hj_le : j ≤ L.length + 1 := by simpa using logEntry?_some_le he
  rcases lt_or_eq_of_le hj_le with hlt | rfl
  · have hj_L : j ≤ L.length := by omega
    rw [logEntry?_append_left hj_L] at he
    have htk1 : (L ++ [LogEntry.mk t payload]).take (j - 1) = L.take (j - 1) :=
      List.take_append_of_le_length (by omega)
    obtain ⟨hstep, hcomm⟩ := hb.config.server_goodConfig q j t_j cfg he
    refine ⟨htk1 ▸ hstep, fun hpos => ?_⟩
    rw [htk1] at hpos ⊢
    obtain ⟨t_c, k, k_cfg, L_c, h1, h2, h3, h4, htk, h5⟩ := hcomm hpos
    have hjp : lastConfigIndex (L.take (j - 1)) ≤ L.length :=
      le_trans (lastConfigIndex_take_le L (j - 1)).2 (by omega)
    exact ⟨t_c, k, k_cfg, L_c, h1, h2, h3, h4, by rw [List.take_append_of_le_length hjp, htk], h5⟩
  · cases Option.some.inj
      (he.symm.trans (logEntry?_append_singleton_last L (LogEntry.mk t payload)))
    obtain ⟨_, hstep, hci⟩ := canProposeConfig_step hen
    have htkL : (L ++ [LogEntry.mk t (ReconfigPayload.config cfg)]).take (L.length + 1 - 1) = L :=
      by simp
    refine ⟨by simpa [htkL] using hstep, fun hpos => ?_⟩
    rw [htkL] at hpos ⊢
    set j_prev := lastConfigIndex L
    obtain ⟨t_c, k, L_c, htc_le, ⟨k_cfg, htc⟩, hjk, hLc, htk_c⟩ :=
      hb.commit.commit_source q j_prev hpos (le_trans le_rfl hci)
    have ⟨_, L₁, _, hL₁, _, hk_cfg, _, _⟩ := htc
    have hEq : L₁ = L_c := Option.some.inj (hL₁.symm.trans hLc)
    subst L₁
    obtain ⟨t_p, ht_p⟩ := logEntry?_lastConfigIndex_of_pos initCfg hpos
    have hjp_le : j_prev ≤ lastConfigIndex (L_c.take k_cfg) :=
      le_lastConfigIndex_of_take_eq (le_trans hjk hk_cfg) htk_c.symm ht_p
    have htk_app : (L ++ [LogEntry.mk t (ReconfigPayload.config cfg)]).take j_prev =
        L.take j_prev := List.take_append_of_le_length (lastConfigIndex_le_length L)
    rcases eq_or_lt_of_le hjp_le with hlast_eq | hlast_lt
    · exact ⟨t_c, k, k_cfg, L_c, htc_le, hjk, htc, hLc,
        htk_c.symm.trans htk_app.symm, hlast_eq.symm⟩
    · obtain ⟨j₁, t₁, c₁, hj₁_gt, hj₁_le, hj₁_e, hj₁_prev⟩ := exists_min_config_gt hlast_lt
      have hj₁_kcfg : j₁ ≤ k_cfg := by
        rw [List.length_take] at hj₁_le
        omega
      rw [logEntry?_take_of_le hj₁_kcfg] at hj₁_e
      have htk_j1 : (L_c.take k_cfg).take (j₁ - 1) = L_c.take (j₁ - 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htk_j1] at hj₁_prev
      have hjp_le_j1 : j_prev ≤ lastConfigIndex (L_c.take (j₁ - 1)) :=
        le_lastConfigIndex_of_take_eq (by omega) htk_c.symm ht_p
      have hj1_prev_eq : lastConfigIndex (L_c.take (j₁ - 1)) = j_prev := by omega
      have ht₁_le : t₁ ≤ t := le_trans ((hb.log.leader_goodLog t_c L_c hLc).2 j₁ _ hj₁_e) htc_le
      obtain ⟨t_c', k', k_cfg', L_c', htc', hjk', htc_c', hLc', htk', hlast'⟩ :=
        hj1_prev_eq ▸ (hb.config.leader_goodConfig t_c L_c hLc j₁ t₁ c₁ hj₁_e).2
          (hj1_prev_eq.symm ▸ hpos)
      exact ⟨t_c', k', k_cfg', L_c', le_trans htc' ht₁_le, hjk', htc_c', hLc',
        htk'.trans (htk_c.symm.trans htk_app.symm), hlast'⟩

private lemma configInv_shadowStep (hb : ReconfigInvariant initCfg sh) {act' : RAct P V}
    (hen : ReconfigShadowEnabled initCfg sh act')
    (hhyp : ShadowStepHyp
      (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh act') :
    ReconfigConfigInv initCfg (shadowStep sh act') := by
  have hm {L : RLog P V} (hg : GoodConfigLog initCfg sh L) := goodConfigLog_mono hb.term hhyp hg
  refine ⟨fun q => ?_, fun t L hL => ?_, fun t c L hL => ?_, fun t v L hL => ?_⟩
  · rcases shadowStep_log_eq_or sh act' q with
      hlog | ⟨_, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, _, hmat, _, hlog⟩
    · exact hlog ▸ hm (hb.config.server_goodConfig q)
    · exact hlog ▸ hm (goodConfigLog_append_payload hb hen)
    · obtain ⟨L_ae, hL_ae, hdisj, _, _⟩ :=
        hb.log.mergeLog_dichotomy_of_ae (hhyp.recvAE q term leader pi pt es lc rfl) hmat
      rw [hlog]
      exact hdisj.elim (fun h => h.symm ▸ hm (hb.config.server_goodConfig q))
        fun h => h.symm ▸ hm (goodConfigLog_take (hb.config.leader_goodConfig term L_ae hL_ae) _)
  · rcases shadowStep_leaderLog_eq sh act' t with
      hll | ⟨p, rfl, rfl, hnew⟩ | ⟨p, _, rfl, rfl, hnew⟩
    · exact hm (hb.config.leader_goodConfig t L (hll.symm.trans hL))
    · exact Option.some.inj (hnew.symm.trans hL) ▸ hm (hb.config.server_goodConfig p)
    · exact Option.some.inj (hnew.symm.trans hL) ▸ hm (goodConfigLog_append_payload hb hen)
  · exact (shadowStep_candLog_eq sh act' t c).elim
      (fun hcl => hm (hb.config.cand_goodConfig t c L (hcl.symm.trans hL)))
      fun ⟨_, _, hnew⟩ => Option.some.inj (hnew.symm.trans hL) ▸ hm (hb.config.server_goodConfig c)
  · exact (shadowStep_vote_eq sh act' t v).elim
      (fun ⟨_, hvl⟩ => hm (hb.config.voter_goodConfig t v L (hvl.symm.trans hL)))
      fun h => h.elim
        (fun ⟨_, _, _, hnew⟩ =>
          Option.some.inj (hnew.symm.trans hL) ▸ hm (hb.config.server_goodConfig v))
        fun ⟨_, _, _, _, _, _, _, hnew⟩ =>
          Option.some.inj (hnew.symm.trans hL) ▸ hm (hb.config.server_goodConfig v)

private structure AcServerEq {P V : Type*}
    (st' st : ServerState P (ReconfigPayload V P)) : Prop where
  ct : st'.currentTerm = st.currentTerm
  vf : st'.votedFor = st.votedFor
  log : st'.log = st.log
  vg : st'.votesGranted = st.votesGranted
  mi : st'.matchIndex = st.matchIndex
  role : ∀ r, r ≠ .follower → st'.role = r → st.role = r

omit [Fintype P] in
private lemma ac_server_fields (p q : P) (k : ℕ) :
    AcServerEq ((reconfigShadowStep initCfg sh (.advanceCommitIndex p k)).state.servers q)
      (sh.state.servers q) := by
  by_cases hq : q = p
  · subst hq
    simp only [reconfigShadowStep, reconfigStepCore, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun r hr h => ?_⟩
    simp only [ServerState.reconfigAdvanceCommitStep] at h
    split_ifs at h
    · exact absurd h.symm hr
    · exact h
  · simp only [reconfigShadowStep, reconfigStepCore, hq, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => h⟩

omit [Fintype P] in
private lemma ac_step_term (ht : ReconfigTermInv initCfg sh) (p : P) (k : ℕ) :
    ReconfigTermInv initCfg (reconfigShadowStep initCfg sh (.advanceCommitIndex p k)) :=
  have hf (q : P) := ac_server_fields (initCfg := initCfg) (sh := sh) p q k
  { votedIn_bound := fun t v c h => (hf v).ct ▸ (hf v).vf ▸ ht.votedIn_bound t v c h
    votedFor_eq := fun v c h => (hf v).ct ▸ ht.votedFor_eq v c ((hf v).vf ▸ h)
    candLog_inv := fun t c L h =>
      let ⟨h1, h2, h3, h4⟩ := ht.candLog_inv t c L h
      ⟨h1, (hf c).ct ▸ h2, h3, fun heq hrc =>
        (hf c).log.trans (h4 ((hf c).ct ▸ heq) ((hf c).role .candidate (by decide) hrc))⟩
    rv_msg_inv := ht.rv_msg_inv
    voterLog_inv := ht.voterLog_inv
    rv_reply_inv := ht.rv_reply_inv
    cand_inv := fun c hrc =>
      (hf c).ct ▸ (hf c).vf ▸ (hf c).vg ▸ ht.cand_inv c ((hf c).role .candidate (by decide) hrc)
    leader_inv := fun q hrl =>
      (hf q).ct ▸ (hf q).vf ▸ (hf q).log ▸ ht.leader_inv q ((hf q).role .leader (by decide) hrl)
    elected_inv := fun t q h => (hf q).ct ▸ ht.elected_inv t q h
    leaderLog_elected := ht.leaderLog_elected }

private lemma ac_step_commit (hb : ReconfigInvariant initCfg sh) {p : P} {k : ℕ}
    (hen : CanAdvanceCommitReconfig initCfg (sh.state.servers p) k) :
    ReconfigCommitInv initCfg (reconfigShadowStep initCfg sh (.advanceCommitIndex p k)) := by
  have hf (q : P) := ac_server_fields (initCfg := initCfg) (sh := sh) p q k
  obtain ⟨hlead, hlt_ci, hkL, hkt, hQ⟩ := hen
  obtain ⟨_, hel, hL, _⟩ := hb.term.leader_inv p hlead
  have htc_new : TermCommittedAt initCfg sh (sh.state.servers p).currentTerm k
      (sh.state.servers p).log.length :=
    ⟨p, (sh.state.servers p).log, hel, hL, by omega, hkL, le_rfl, hkt,
      Finset.univ.filter fun u => k ≤ (sh.state.servers p).matchIndex u, by simpa using hQ,
      fun u hu => (hb.commit.matchIndex_inv p u hlead (by
        have := (Finset.mem_filter.mp hu).2
        omega)).imp (·.1) fun ⟨m, hm, hmem⟩ =>
          ⟨m, le_trans (Finset.mem_filter.mp hu).2 hm, hmem⟩⟩
  refine ⟨fun q r hrl h1 => ?_, fun q => ?_, fun q hrl => ?_, fun q i hi1 hici => ?_,
    hb.commit.ae_commit_source⟩
  · rw [(hf q).ct, (hf q).log, (hf q).mi]
    exact hb.commit.matchIndex_inv q r ((hf q).role .leader (by decide) hrl) ((hf q).mi ▸ h1)
  · by_cases hq : q = p
    · subst hq
      simpa [reconfigShadowStep, reconfigStepCore] using hkL
    · simpa [reconfigShadowStep, reconfigStepCore, hq] using hb.commit.commit_le_len q
  · by_cases hq : q = p
    · subst hq
      have hrole_ne : ((sh.state.servers q).reconfigAdvanceCommitStep initCfg q k).role =
          .leader := by simpa [reconfigShadowStep, reconfigStepCore] using hrl
      by_cases hm : q ∈ (activeConfig initCfg (sh.state.servers q).log).members
      · exact Or.inl (by simpa [reconfigShadowStep, reconfigStepCore] using hm)
      · refine Or.inr ?_
        simp only [reconfigShadowStep, reconfigStepCore, ↓reduceIte,
          ServerState.reconfigAdvanceCommitStep_commitIndex,
          ServerState.reconfigAdvanceCommitStep_log]
        exact Nat.lt_of_not_le fun hle => by
          rw [ServerState.reconfigAdvanceCommitStep_role_of_removed hle hm] at hrole_ne
          cases hrole_ne
    · simpa [reconfigShadowStep, reconfigStepCore, hq] using hb.commit.leader_mem_or_uncommitted q
        (by simpa [reconfigShadowStep, reconfigStepCore, hq] using hrl)
  · rw [(hf q).ct, (hf q).log]
    by_cases hq : q = p
    · subst hq
      simp only [reconfigShadowStep, reconfigStepCore, ↓reduceIte,
        ServerState.reconfigAdvanceCommitStep_commitIndex] at hici
      exact ⟨_, k, (sh.state.servers q).log, le_rfl, ⟨(sh.state.servers q).log.length, htc_new⟩,
        hici, hL, rfl⟩
    · exact hb.commit.commit_source q i hi1
        (by simpa [reconfigShadowStep, reconfigStepCore, hq] using hici)

private lemma advanceCommit_step (hb : ReconfigInvariant initCfg sh) {p : P} {k : ℕ}
    (hen : CanAdvanceCommitReconfig initCfg (sh.state.servers p) k) :
    ReconfigInvariant initCfg (reconfigShadowStep initCfg sh (.advanceCommitIndex p k)) :=
  have hf (q : P) := ac_server_fields (initCfg := initCfg) (sh := sh) p q k
  ⟨ac_step_term hb.term p k,
   ⟨fun q => (hf q).ct ▸ (hf q).log ▸ hb.log.server_goodLog q,
    hb.log.leader_goodLog, hb.log.cand_goodLog, hb.log.voter_goodLog, hb.log.ae_msg_inv,
    fun t f l m hm => (hf f).ct ▸ hb.log.ae_reply_inv t f l m hm⟩,
   ⟨fun t q L k' v hel' hL' hk1 hkL' hkt' hrep =>
      (hf v).ct ▸ (hf v).log ▸ hb.repl.replicated_current t q L k' v hel' hL' hk1 hkL' hkt' hrep,
    hb.repl.replicated_at_vote⟩,
   ac_step_commit hb hen,
   ⟨fun q => (hf q).log ▸ hb.config.server_goodConfig q,
    hb.config.leader_goodConfig, hb.config.cand_goodConfig, hb.config.voter_goodConfig⟩⟩

omit [Fintype P] [DecidableEq V] in
private lemma reconfigInvariant_init :
    ReconfigInvariant initCfg (reconfigShadowInit (P := P) (V := V)) := by
  refine ⟨raftTermInvFor_init, raftLogInv_init, raftReplInv_init, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun _ _ _ h => ?_, ?_⟩ <;>
      simp_all [MatchIndexInv, reconfigShadowInit, shadowInit, raftInitState, raftInitServer]
  · refine ⟨fun _ _ _ _ h => ?_, ?_, ?_, ?_⟩ <;>
      simp_all [reconfigShadowInit, shadowInit, raftInitState, raftInitServer]

private lemma reconfigInvariant_step (hinv : ReconfigInvariant initCfg sh)
    {act : ReconfigAction P V} (hen : reconfigEnabled initCfg sh.state act) :
    ReconfigInvariant initCfg (reconfigShadowStep initCfg sh act) := by
  by_cases hac : ∃ p k, act = .advanceCommitIndex p k
  · obtain ⟨p, k, rfl⟩ := hac
    exact advanceCommit_step hinv hen
  · push Not at hac
    rw [rshStep_eq_shadowStep initCfg sh hac]
    have hen' := rshEnabled_of_ne_ac hac hen
    have hhyp := rshShadowStepHyp hinv hen'
    exact ⟨raftTermInvFor_step hinv.term hhyp, raftLogInv_step_of hinv.term hinv.log hhyp,
      raftReplInv_step_of hinv.term hinv.log hinv.repl hhyp,
      commitInv_shadowStep hinv hen' hhyp, configInv_shadowStep hinv hen' hhyp⟩

private lemma reconfigShadowStep_mono (hinv : ReconfigInvariant initCfg sh)
    {act : ReconfigAction P V} (hen : reconfigEnabled initCfg sh.state act) :
    sh.state.msgs ⊆ (reconfigShadowStep initCfg sh act).state.msgs ∧
      (∀ t p, sh.elected t = some p → (reconfigShadowStep initCfg sh act).elected t = some p) ∧
      (∀ t L, sh.leaderLog t = some L →
        ∃ r, (reconfigShadowStep initCfg sh act).leaderLog t = some (L ++ r) ∧
          ∀ e ∈ r, e.term = t) ∧
      (∀ t k k_cfg, TermCommittedAt initCfg sh t k k_cfg →
        TermCommittedAt initCfg (reconfigShadowStep initCfg sh act) t k k_cfg) := by
  by_cases hac : ∃ p k, act = .advanceCommitIndex p k
  · obtain ⟨p, k, rfl⟩ := hac
    exact ⟨Finset.Subset.rfl, fun _ _ h => h,
      fun _ L h => ⟨[], by simp [reconfigShadowStep, h], by simp⟩, fun _ _ _ h => h⟩
  · push Not at hac
    rw [rshStep_eq_shadowStep initCfg sh hac]
    have hhyp := rshShadowStepHyp hinv (rshEnabled_of_ne_ac hac hen)
    have hnone := fun w hw => (hhyp.becomeLeader w hw).2.2
    exact ⟨shadowStep_msgs_sub sh _, fun _ _ h => shadowStep_elected_mono_of hnone h,
      fun _ _ hL => shadowStep_leaderLog_suffix_of hinv.term hnone hhyp.clientRequest hL,
      fun _ _ _ htc => termCommittedAt_mono hinv.term hhyp htc⟩

/-! ### Private multi-step shadow simulation and trace lifting -/

omit [DecidableEq V] in
private lemma reconfigEnabled_mono_msgs {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    {act : ReconfigAction P V} (hen : reconfigEnabled initCfg s₁ act) (hsub : s₁.msgs ⊆ s₂.msgs)
    (hserv : s₁.servers = s₂.servers) : reconfigEnabled initCfg s₂ act := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> simp only [reconfigEnabled, reconfigEnabledCore] at hen ⊢ <;>
    first | exact hen | exact hsub hen | exact ⟨hen.1, hsub hen.2⟩

omit [Fintype P] in
private lemma reconfigStepCore_sim {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    (act : ReconfigAction P V) (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    (reconfigStep initCfg s₁ act).msgs ⊆ (reconfigStepCore false initCfg s₂ act).msgs ∧
      (reconfigStep initCfg s₁ act).servers = (reconfigStepCore false initCfg s₂ act).servers := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> refine ⟨?_, rfl⟩ <;> dsimp only [reconfigStep, reconfigStepCore] <;>
    first | exact hsub | exact Finset.insert_subset_insert _ hsub |
      exact (Finset.erase_subset _ _).trans hsub

private structure ReconfigShadowSimResult (initCfg : RaftConfig P) (sh₀ : ReconfigShadow P V)
    (xl : List (ReconfigAction P V)) (s : RaftState P (ReconfigPayload V P)) : Prop where
  mtr : (reconfigShadowLts initCfg).MTr sh₀ xl (xl.foldl (reconfigShadowStep initCfg) sh₀)
  msgs_sub : s.msgs ⊆ (xl.foldl (reconfigShadowStep initCfg) sh₀).state.msgs
  servers_eq : s.servers = (xl.foldl (reconfigShadowStep initCfg) sh₀).state.servers
  state_eq : (xl.foldl (reconfigShadowStep initCfg) sh₀).state =
    xl.foldl (reconfigStepCore false initCfg) sh₀.state

private lemma reconfig_mTr_sim_shadow {s₀ s : RaftState P (ReconfigPayload V P)}
    {xl : List (ReconfigAction P V)} (hmtr : (reconfigLts initCfg).MTr s₀ xl s)
    (sh₀ : ReconfigShadow P V) (hsub : s₀.msgs ⊆ sh₀.state.msgs)
    (hserv : s₀.servers = sh₀.state.servers) :
    ReconfigShadowSimResult initCfg sh₀ xl s := by
  induction hmtr generalizing sh₀ with
  | refl => exact ⟨LTS.MTr.refl, hsub, hserv, rfl⟩
  | @stepL _ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hsub', hserv'⟩ := reconfigStepCore_sim (initCfg := initCfg) act hsub hserv
    have hst := reconfigShadowStep_state initCfg sh₀ act
    obtain ⟨hmtr', hs', hsv', hfold'⟩ :=
      ih (reconfigShadowStep initCfg sh₀ act) (hst ▸ hsub') (hst ▸ hserv')
    exact ⟨LTS.MTr.stepL ⟨reconfigEnabled_mono_msgs hen hsub hserv, rfl⟩ hmtr',
      hs', hsv', by simpa [hst] using hfold'⟩

private lemma reconfigInvariant_of_mTr {sh₀ sh₁ : ReconfigShadow P V}
    {xl : List (ReconfigAction P V)} (hmtr : (reconfigShadowLts initCfg).MTr sh₀ xl sh₁)
    (hinv : ReconfigInvariant initCfg sh₀) : ReconfigInvariant initCfg sh₁ := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (htr.2.symm ▸ reconfigInvariant_step hinv htr.1)

private lemma reconfig_shadow_mTr_mono {sh₁ sh₂ : ReconfigShadow P V}
    {xl : List (ReconfigAction P V)} (hmtr : (reconfigShadowLts initCfg).MTr sh₁ xl sh₂)
    (hinv₁ : ReconfigInvariant initCfg sh₁) :
    sh₁.state.msgs ⊆ sh₂.state.msgs ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L →
        ∃ r, sh₂.leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t) ∧
      (∀ t k k_cfg, TermCommittedAt initCfg sh₁ t k k_cfg →
        TermCommittedAt initCfg sh₂ t k k_cfg) := by
  induction hmtr with
  | refl =>
    exact ⟨Finset.Subset.rfl, fun _ _ h => h, fun _ L h => ⟨[], by simp [h], by simp⟩,
      fun _ _ _ h => h⟩
  | @stepL s₁ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hm1, hel1, hL1, htc1⟩ := reconfigShadowStep_mono hinv₁ hen
    obtain ⟨hm2, hel2, hL2, htc2⟩ := ih (reconfigInvariant_step hinv₁ hen)
    refine ⟨hm1.trans hm2, fun t p hp => hel2 t p (hel1 t p hp), fun t L hL => ?_,
      fun t k k_cfg htc => htc2 t k k_cfg (htc1 t k k_cfg htc)⟩
    obtain ⟨r₁, hL', hr₁⟩ := hL1 t L hL
    obtain ⟨r₂, hL'', hr₂⟩ := hL2 t (L ++ r₁) hL'
    exact ⟨r₁ ++ r₂, by simpa [List.append_assoc] using hL'',
      fun e he => (List.mem_append.mp he).elim (hr₁ e) (hr₂ e)⟩

private lemma reconfig_two_state_shadows {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    (hr₁ : ReconfigReachable initCfg s₁) (hreach : (reconfigLts initCfg).CanReach s₁ s₂) :
    ∃ sh₁ sh₂ : ReconfigShadow P V,
      ReconfigInvariant initCfg sh₁ ∧ ReconfigInvariant initCfg sh₂ ∧
      s₁.servers = sh₁.state.servers ∧ s₂.servers = sh₂.state.servers ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L → ∃ L', sh₂.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k k_cfg, TermCommittedAt initCfg sh₁ t k k_cfg →
        TermCommittedAt initCfg sh₂ t k k_cfg) := by
  obtain ⟨xl₁, hmtr₁⟩ := hr₁
  obtain ⟨xl₂, hmtr₂⟩ := hreach
  have h1 := reconfig_mTr_sim_shadow hmtr₁ reconfigShadowInit Finset.Subset.rfl rfl
  have hinv₁ := reconfigInvariant_of_mTr h1.mtr reconfigInvariant_init
  have h2 := reconfig_mTr_sim_shadow hmtr₂ _ h1.msgs_sub h1.servers_eq
  obtain ⟨_, hel, hL, htc⟩ := reconfig_shadow_mTr_mono h2.mtr hinv₁
  exact ⟨_, _, hinv₁, reconfigInvariant_of_mTr h2.mtr hinv₁, h1.servers_eq, h2.servers_eq, hel,
    fun t L h => (hL t L h).elim fun r hr => ⟨L ++ r, hr.1, List.prefix_append L r⟩, htc⟩

private lemma split_reconfig_sim_shadow {xla xlb : List (ReconfigAction P V)}
    {sa sb : RaftState P (ReconfigPayload V P)}
    (hma : (reconfigLts initCfg).MTr raftInitState xla sa)
    (hmab : (reconfigLts initCfg).MTr raftInitState (xla ++ xlb) sb) :
    let sh₁ := xla.foldl (reconfigShadowStep initCfg) reconfigShadowInit
    let sh₂ := xlb.foldl (reconfigShadowStep initCfg) sh₁
    ReconfigInvariant initCfg sh₁ ∧ ReconfigInvariant initCfg sh₂ ∧
      (reconfigShadowLts initCfg).MTr sh₁ xlb sh₂ ∧
      sa.servers = sh₁.state.servers ∧ sb.servers = sh₂.state.servers ∧
      sh₂.state.msgs = reconfigTraceMsgs initCfg (xla ++ xlb) := by
  obtain ⟨sa', hma', hmb⟩ := hmab.split
  obtain rfl := LTS.Deterministic.eq_of_mTr hma hma'
  have h1 := reconfig_mTr_sim_shadow hma reconfigShadowInit Finset.Subset.rfl rfl
  have hinv₁ := reconfigInvariant_of_mTr h1.mtr reconfigInvariant_init
  have h2 := reconfig_mTr_sim_shadow hmb _ h1.msgs_sub h1.servers_eq
  have hst : (xlb.foldl (reconfigShadowStep initCfg)
        (xla.foldl (reconfigShadowStep initCfg) reconfigShadowInit)).state =
      (xla ++ xlb).foldl (reconfigStepCore false initCfg) raftInitState :=
    h2.state_eq.trans ((congrArg (xlb.foldl (reconfigStepCore false initCfg) ·) h1.state_eq).trans
      (List.foldl_append ..).symm)
  exact ⟨hinv₁, reconfigInvariant_of_mTr h2.mtr hinv₁, h2.mtr, h1.servers_eq, h2.servers_eq,
    congrArg RaftState.msgs hst⟩

private lemma termCommitted_of_reconfigCommittedInTrace {xl : List (ReconfigAction P V)}
    {s : RaftState P (ReconfigPayload V P)} (hmtr : (reconfigLts initCfg).MTr raftInitState xl s)
    {t i : ℕ} {e : LogEntry (ReconfigPayload V P)}
    (hcomm : ReconfigCommittedInTrace initCfg xl t i e) :
    let sh := xl.foldl (reconfigShadowStep initCfg) reconfigShadowInit
    ∃ k k_cfg L, i ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧ logEntry? L i = some e ∧
      sh.leaderLog t = some L ∧ TermCommittedAt initCfg sh t k k_cfg := by
  obtain ⟨xl₀, s₀, ⟨xlr, rfl⟩, hmtr₀, L, hL_role, hL_term, k, hik, hkL, hkt, ⟨Q, hQ, hrep⟩,
    he_i⟩ := hcomm
  obtain ⟨hinv₀, _, hmr, hs₀, _, hmsgs⟩ := split_reconfig_sim_shadow hmtr₀ hmtr
  obtain ⟨_, hel_mono, hL_mono, _⟩ := reconfig_shadow_mTr_mono hmr hinv₀
  rw [hs₀] at hL_role hL_term hkL hkt hQ he_i
  have hel₁ := hel_mono t L (hL_term ▸ hinv₀.term.leader_elected hL_role)
  obtain ⟨suf, hLL₁, _⟩ := hL_mono t _ (hL_term ▸ hinv₀.term.leader_log hL_role)
  set sh₀ := xl₀.foldl (reconfigShadowStep initCfg) reconfigShadowInit
  have hsh_eq : (xl₀ ++ xlr).foldl (reconfigShadowStep initCfg) reconfigShadowInit =
      xlr.foldl (reconfigShadowStep initCfg) sh₀ := List.foldl_append ..
  rw [hsh_eq]
  refine ⟨k, (sh₀.state.servers L).log.length, _, hik, le_trans hkL (by simp),
    (logTerm_append_left hkL).trans hkt,
    (logEntry?_append_left (le_trans hik hkL)).trans he_i, hLL₁,
    L, _, hel₁, hLL₁, le_trans (logEntry?_some_pos he_i) hik, hkL, by simp,
    (logTerm_append_left hkL).trans hkt, Q, ?_, fun v hv =>
      (hrep v hv).imp id fun ⟨m, hm, hmem⟩ => ⟨m, hm, hmsgs.symm ▸ hmem⟩⟩
  simpa [List.take_append_of_le_length le_rfl] using hQ

private lemma reconfig_leaderCompleteness_common {xl₁ xl₂ : List (ReconfigAction P V)}
    {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    (hmtr₁ : (reconfigLts initCfg).MTr raftInitState xl₁ s₁)
    (hmtr₂ : (reconfigLts initCfg).MTr raftInitState xl₂ s₂) (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁)
    {t t' i : ℕ} {e : LogEntry (ReconfigPayload V P)}
    (hcomm : ReconfigCommittedInTrace initCfg xl₁ t i e) {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t') :
    ∃ (sh : ReconfigShadow P V) (k k_cfg : ℕ) (L₀ Lₜ r : RLog P V),
      ReconfigInvariant initCfg sh ∧ i ≤ k ∧ k ≤ L₀.length ∧ logTerm L₀ k = t ∧
      logEntry? L₀ i = some e ∧ L₀ <+: Lₜ ∧ sh.leaderLog t = some Lₜ ∧
      TermCommittedAt initCfg sh t k k_cfg ∧
      sh.leaderLog t' = some ((s₂.servers q).log ++ r) ∧ ∀ e' ∈ r, e'.term = t' := by
  rcases hord with ⟨xl, rfl⟩ | ⟨xl, rfl⟩
  · obtain ⟨hinv₁, hinv₂, hm2, _, hs₂, _⟩ := split_reconfig_sim_shadow hmtr₁ hmtr₂
    obtain ⟨_, _, hL_mono, htc_mono⟩ := reconfig_shadow_mTr_mono hm2 hinv₁
    obtain ⟨k, k_cfg, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
      termCommitted_of_reconfigCommittedInTrace hmtr₁ hcomm
    obtain ⟨suf, hLL₂, _⟩ := hL_mono t L₀ hLL₁
    exact ⟨_, k, k_cfg, L₀, L₀ ++ suf, [], hinv₂, hik, hkL, hkt, he_i, List.prefix_append L₀ suf,
      hLL₂, htc_mono t k k_cfg htc₁,
      by simpa [hs₂] using (hs₂ ▸ hlead.2) ▸ hinv₂.term.leader_log (hs₂ ▸ hlead.1), by simp⟩
  · obtain ⟨hinv₂, hinv₁, hm3, hs₂, _, _⟩ := split_reconfig_sim_shadow hmtr₂ hmtr₁
    obtain ⟨k, k_cfg, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ := by
      simpa only [List.foldl_append] using termCommitted_of_reconfigCommittedInTrace hmtr₁ hcomm
    have hLq₂ : (xl₂.foldl (reconfigShadowStep initCfg) reconfigShadowInit).leaderLog t' =
        some (s₂.servers q).log := by
      simpa [hs₂] using (hs₂ ▸ hlead.2) ▸ hinv₂.term.leader_log (hs₂ ▸ hlead.1)
    obtain ⟨_, _, hL_mono, _⟩ := reconfig_shadow_mTr_mono hm3 hinv₂
    obtain ⟨r, hLq₁, hr_term⟩ := hL_mono t' _ hLq₂
    exact ⟨_, k, k_cfg, L₀, L₀, r, hinv₁, hik, hkL, hkt, he_i, List.prefix_refl _, hLL₁, htc₁,
      hLq₁, hr_term⟩

end InternalPreservation

/-! ### Public Figure-3 and §6 safety headlines -/

public section

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- **Election Safety** ([OngaroOusterhout2014], Figure 3, p. 309, §6, pp. 314-315): at most one
leader can be elected in any term `t` across arbitrary `C_old -> C_{old,new} -> C_new`
reconfigurations and restarts (holding across any two states `s₁ ⟶* s₂`). -/
theorem reconfig_electionSafety {initCfg : RaftConfig P}
    {s₁ s₂ : RaftState P (ReconfigPayload V P)} (hr₁ : ReconfigReachable initCfg s₁)
    (hreach : (reconfigLts initCfg).CanReach s₁ s₂) {p q : P} {t : ℕ}
    (hp : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hq : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t) : p = q := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hel_mono, _, _⟩ :=
    reconfig_two_state_shadows hr₁ hreach
  have hp_el := (hs₁ ▸ hp.2) ▸ hinv₁.term.leader_elected (hs₁ ▸ hp.1)
  exact Option.some.inj ((hel_mono t p hp_el).symm.trans
    ((hs₂ ▸ hq.2) ▸ hinv₂.term.leader_elected (hs₂ ▸ hq.1)))

/-- **Leader Append-Only** ([OngaroOusterhout2014], Figure 3, p. 309): while server `p` leads in
term `t` across any execution segment `s₁ ⟶* s₂` (including reconfigurations and restarts), its
earlier log is a prefix of its later log. -/
theorem reconfig_leaderAppendOnly {initCfg : RaftConfig P}
    {s₁ s₂ : RaftState P (ReconfigPayload V P)} (hr₁ : ReconfigReachable initCfg s₁)
    (hreach : (reconfigLts initCfg).CanReach s₁ s₂) {p : P} {t : ℕ}
    (hlead₁ : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hlead₂ : (s₂.servers p).role = .leader ∧ (s₂.servers p).currentTerm = t) :
    (s₁.servers p).log <+: (s₂.servers p).log := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, hL_mono, _⟩ :=
    reconfig_two_state_shadows hr₁ hreach
  rw [hs₁] at hlead₁ ⊢
  rw [hs₂] at hlead₂ ⊢
  obtain ⟨L', hL', hpref⟩ := hL_mono t _ (hlead₁.2 ▸ hinv₁.term.leader_log hlead₁.1)
  exact Option.some.inj (hL'.symm.trans (hlead₂.2 ▸ hinv₂.term.leader_log hlead₂.1)) ▸ hpref

/-- **Log Matching** ([OngaroOusterhout2014], Figure 3, p. 309): if two logs along an execution
`s₁ ⟶* s₂` contain an entry with the same 1-based index `i` and term, then the two logs are
identical up through index `i`. -/
theorem reconfig_logMatching {initCfg : RaftConfig P} {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    (hr₁ : ReconfigReachable initCfg s₁) (hreach : (reconfigLts initCfg).CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry (ReconfigPayload V P)}
    (h₁ : logEntry? (s₁.servers p).log i = some e₁)
    (h₂ : logEntry? (s₂.servers q).log i = some e₂) (hterm : e₁.term = e₂.term) :
    (s₁.servers p).log.take i = (s₂.servers q).log.take i := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, hL_mono, _⟩ :=
    reconfig_two_state_shadows hr₁ hreach
  rw [hs₁] at h₁ ⊢
  rw [hs₂] at h₂ ⊢
  exact ((hinv₁.log.server_goodLog p).1.mono_leaderLog hL_mono).logMatching
    (hinv₂.log.server_goodLog q).1 h₁ h₂ hterm

/-- **Leader Completeness** ([OngaroOusterhout2014], Figure 3, p. 309, §6, pp. 314-315): for any
two states `s₁` and `s₂` on a common reachable execution (`xl₁ <+: xl₂ ∨ xl₂ <+: xl₁`), if entry
`e` at index `i` is committed in term `t` along `xl₁` (`ReconfigCommittedInTrace`), then `e` is
present at index `i` in the log of every leader `q` in every strictly higher term `t' > t` at
`s₂`. -/
theorem reconfig_leaderCompleteness {initCfg : RaftConfig P}
    {xl₁ xl₂ : List (ReconfigAction P V)} {s₁ s₂ : RaftState P (ReconfigPayload V P)}
    (hmtr₁ : (reconfigLts initCfg).MTr raftInitState xl₁ s₁)
    (hmtr₂ : (reconfigLts initCfg).MTr raftInitState xl₂ s₂) (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁)
    {t t' i : ℕ} {e : LogEntry (ReconfigPayload V P)}
    (hcomm : ReconfigCommittedInTrace initCfg xl₁ t i e) {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t') (hlt : t < t') :
    logEntry? (s₂.servers q).log i = some e := by
  obtain ⟨sh, k, k_cfg, L₀, Lₜ, r, hinv, hik, hkL, hkt, he_i, ⟨s, rfl⟩, hLL, htc, hLq, hr_term⟩ :=
    reconfig_leaderCompleteness_common hmtr₁ hmtr₂ hord hcomm hlead
  have hp := reconfig_leaderCompleteness_of_inv hinv t' t k k_cfg (L₀ ++ s) _ hlt htc hLL hLq
  have hk_le : k ≤ (s₂.servers q).log.length :=
    le_length_of_hasPrefix_append_term_gt hp ((logTerm_append_left hkL).trans hkt)
      fun e' he' => hr_term e' he' ▸ hlt
  rw [← logEntry?_append_left (le_trans hik hk_le), ← logEntry?_take_of_le hik, hp.2,
    logEntry?_take_of_le hik, logEntry?_append_left (le_trans hik hkL), he_i]

/-- **State Machine Safety** ([OngaroOusterhout2014], Figure 3, p. 309): if server `p` has
committed/applied `e₁` at index `i` in `s₁` and server `q` has committed/applied `e₂` at index `i`
in `s₂` along an execution `s₁ ⟶* s₂` (including reconfigurations and restarts), then `e₁ = e₂`. -/
theorem reconfig_stateMachineSafety {initCfg : RaftConfig P}
    {s₁ s₂ : RaftState P (ReconfigPayload V P)} (hr₁ : ReconfigReachable initCfg s₁)
    (hreach : (reconfigLts initCfg).CanReach s₁ s₂) {p q : P} {i : ℕ}
    {e₁ e₂ : LogEntry (ReconfigPayload V P)}
    (h₁ : AppliedAt s₁ p i e₁) (h₂ : AppliedAt s₂ q i e₂) : e₁ = e₂ := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, hL_mono, htc_mono⟩ :=
    reconfig_two_state_shadows hr₁ hreach
  obtain ⟨hi1, hci1, hlog1⟩ := h₁
  obtain ⟨hi2, hci2, hlog2⟩ := h₂
  obtain ⟨t₁, k₁, L₁, _, ⟨k_c₁, htc₁⟩, hik₁, hL₁, htk₁⟩ :=
    hinv₁.commit.commit_source p i hi1 (hs₁ ▸ hci1)
  obtain ⟨t₂, k₂, L₂, _, ⟨k_c₂, htc₂⟩, hik₂, hL₂, htk₂⟩ :=
    hinv₂.commit.commit_source q i hi2 (hs₂ ▸ hci2)
  obtain ⟨L₁', hL₁', ⟨r, rfl⟩⟩ := hL_mono t₁ L₁ hL₁
  have ⟨_, L₀, _, hL₀, _, hk_c₁, hc₁_L, _⟩ := htc₁
  have hEq : L₀ = L₁ := Option.some.inj (hL₀.symm.trans hL₁)
  subst L₀
  have he₁ : logEntry? (L₁ ++ r) i = some e₁ := by
    rw [logEntry?_append_left (le_trans hik₁ (le_trans hk_c₁ hc₁_L)),
      ← logEntry?_take_of_le le_rfl, ← htk₁, logEntry?_take_of_le le_rfl, ← hs₁, hlog1]
  have he₂ : logEntry? L₂ i = some e₂ := by
    rw [← logEntry?_take_of_le le_rfl, ← htk₂, logEntry?_take_of_le le_rfl, ← hs₂, hlog2]
  have hcmp : ∀ {ta tb ka k_ca La Lb}, ta < tb → i ≤ ka → TermCommittedAt initCfg sh₂ ta ka k_ca →
      sh₂.leaderLog ta = some La → sh₂.leaderLog tb = some Lb →
      logEntry? Lb i = logEntry? La i := fun hlt hika htca hLa hLb => by
    have hp := reconfig_leaderCompleteness_of_inv hinv₂ _ _ _ _ _ _ hlt htca hLa hLb
    rw [← logEntry?_take_of_le hika, hp.2, logEntry?_take_of_le hika]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact Option.some.inj
      (he₁.symm.trans ((hcmp hlt hik₁ (htc_mono t₁ k₁ k_c₁ htc₁) hL₁' hL₂).symm.trans he₂))
  · exact Option.some.inj ((Option.some.inj (hL₁'.symm.trans hL₂) ▸ he₁).symm.trans he₂)
  · exact Option.some.inj (he₁.symm.trans ((hcmp hgt hik₂ htc₂ hL₂ hL₁').trans he₂))

/-- **No Disjoint Active Quorums** ([OngaroOusterhout2014], §6, Figure 11, p. 315): in any
reachable state `s`, any two servers `p, q` in the same term `t` capable of making a decision
(leading in term `t`, or holding a winning vote quorum in their active configuration in term `t`)
must satisfy `p = q`, and any quorums `Q₁, Q₂` of their active configurations intersect. -/
theorem reconfig_no_disjoint_active_quorums {initCfg : RaftConfig P}
    {s : RaftState P (ReconfigPayload V P)} (hr : ReconfigReachable initCfg s) {p q : P} {t : ℕ}
    (hp_term : (s.servers p).currentTerm = t) (hq_term : (s.servers q).currentTerm = t)
    (hp_dec : (s.servers p).role = .leader ∨ ((s.servers p).role = .candidate ∧
      (activeConfig initCfg (s.servers p).log).IsQuorum (s.servers p).votesGranted))
    (hq_dec : (s.servers q).role = .leader ∨ ((s.servers q).role = .candidate ∧
      (activeConfig initCfg (s.servers q).log).IsQuorum (s.servers q).votesGranted))
    {Q₁ Q₂ : Finset P} (hQ₁ : (activeConfig initCfg (s.servers p).log).IsQuorum Q₁)
    (hQ₂ : (activeConfig initCfg (s.servers q).log).IsQuorum Q₂) :
    p = q ∧ (Q₁ ∩ Q₂).Nonempty := by
  obtain ⟨sh, _, hinv, _, hs, _, _, _, _⟩ :=
    reconfig_two_state_shadows hr (LTS.CanReach.refl _ s)
  rw [hs] at hp_term hq_term hp_dec hq_dec hQ₁ hQ₂
  exact reconfig_same_term_quorum_compat hinv hp_term hq_term hp_dec hq_dec hQ₁ hQ₂

/-- **Removed-Leader Step-Down** ([OngaroOusterhout2014], §6, Issue 2, p. 315): when a leader `L`
commits an active configuration `cfg` excluding itself (`L ∉ cfg.members`), the committing quorum
already holds without counting `L` (`.erase L`), `L` immediately steps down to `.follower`, `L`
cannot initiate a new election in `s'`, and `L` can never be `.leader` in any continuation `s''`
where `cfg` remains active and committed. -/
theorem reconfig_leader_stepDown_on_removal {initCfg : RaftConfig P}
    {s s' : RaftState P (ReconfigPayload V P)} {L : P} {k : ℕ} (hr : ReconfigReachable initCfg s)
    (htr : (reconfigLts initCfg).Tr s (.advanceCommitIndex L k) s')
    (hcomm : lastConfigIndex (s.servers L).log ≤ k)
    (hremoved : L ∉ (activeConfig initCfg (s.servers L).log).members) :
    let cfg := activeConfig initCfg (s.servers L).log
    cfg.IsQuorum ((Finset.univ.filter fun q => k ≤ (s.servers L).matchIndex q).erase L) ∧
      (s'.servers L).role = .follower ∧ ¬ reconfigEnabled initCfg s' (.startElection L) ∧
      ∀ s'' : RaftState P (ReconfigPayload V P), (reconfigLts initCfg).CanReach s' s'' →
        activeConfig initCfg (s''.servers L).log = cfg →
        lastConfigIndex (s''.servers L).log ≤ (s''.servers L).commitIndex →
        (s''.servers L).role ≠ .leader := by
  intro cfg
  have htr' := htr
  obtain ⟨⟨_, _, _, _, hQ⟩, rfl⟩ := htr
  have hQ_erase : cfg.IsQuorum
      ((Finset.univ.filter fun q => k ≤ (s.servers L).matchIndex q).erase L) := by
    rw [← RaftConfig.isQuorum_inter_members] at hQ ⊢
    convert hQ using 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, and_assoc]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨fun hx => hremoved (by
      rwa [hx] at h2), h1, h2⟩⟩
  have hrole : ((reconfigStep initCfg s (.advanceCommitIndex L k)).servers L).role = .follower :=
    by simpa [reconfigStep, reconfigStepCore] using
      ServerState.reconfigAdvanceCommitStep_role_of_removed hcomm hremoved
  have hno_el : ¬ reconfigEnabled initCfg (reconfigStep initCfg s (.advanceCommitIndex L k))
      (.startElection L) := fun ⟨_, hmem⟩ =>
    hremoved (by simpa [reconfigStep, reconfigStepCore] using hmem)
  refine ⟨hQ_erase, hrole, hno_el, fun s'' hreach hcfg hci hlead => ?_⟩
  have hr'' := hr.trans (reconfigCanReach_trans ⟨_, LTS.MTr.stepL htr' LTS.MTr.refl⟩ hreach)
  obtain ⟨sh'', _, hinv'', _, hs'', _, _, _, _⟩ :=
    reconfig_two_state_shadows hr'' (LTS.CanReach.refl _ s'')
  rcases hinv''.commit.leader_mem_or_uncommitted L (hs'' ▸ hlead) with hmem | hlt
  · rw [← hs'', hcfg] at hmem
    exact hremoved hmem
  · rw [← hs''] at hlt
    omega

/-! ### Concrete `decide`-verified `Fin 5` joint-consensus migration witness -/

private abbrev MigState := RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))
private abbrev MigAction := ReconfigAction (Fin 5) ℕ

private def migOld : Finset (Fin 5) := {0, 1, 2}
private def migNew : Finset (Fin 5) := {2, 3, 4}
private def migInitCfg : RaftConfig (Fin 5) := .single migOld
private def migJointCfg : RaftConfig (Fin 5) := .joint migOld migNew
private def migNewCfg : RaftConfig (Fin 5) := .single migNew

private def migStep (s : MigState) (act : MigAction) : MigState :=
  normFin5State (reconfigStep migInitCfg s act)

private def migValid (s : MigState) : List MigAction → Bool
  | [] => true
  | act :: rest => decide (reconfigEnabled migInitCfg s act) && migValid (migStep s act) rest

private lemma mig_mTr_of_valid (s : MigState) (xl : List MigAction) (hv : migValid s xl = true) :
    (reconfigLts migInitCfg).MTr s xl (xl.foldl migStep s) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [migValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact LTS.MTr.stepL ⟨hv.1, normFin5State_eq _⟩ (ih (migStep s act) hv.2)

private def migPhase1 : List MigAction :=
  let e : LogEntry (ReconfigPayload ℕ (Fin 5)) := ⟨1, .config migJointCfg⟩
  [ .startElection 0, .recvRequestVote 1 1 0 0 0, .drop (.requestVote 1 0 0 0),
    .recvRequestVoteReply 0 1 1 true, .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
    .proposeConfig 0 migJointCfg, .sendAppendEntries 0 2 1, .recvAppendEntries 2 1 0 0 0 [e] 0,
    .drop (.appendEntries 1 0 2 0 0 [e] 0), .recvAppendEntriesReply 0 1 2 true 1,
    .drop (.appendEntriesReply 1 2 0 true 1), .sendAppendEntries 0 3 1,
    .recvAppendEntries 3 1 0 0 0 [e] 0, .drop (.appendEntries 1 0 3 0 0 [e] 0),
    .recvAppendEntriesReply 0 1 3 true 1, .drop (.appendEntriesReply 1 3 0 true 1),
    .advanceCommitIndex 0 1 ]

private def migPhase2 : List MigAction :=
  let e : LogEntry (ReconfigPayload ℕ (Fin 5)) := ⟨1, .config migNewCfg⟩
  [ .proposeConfig 0 migNewCfg, .sendAppendEntries 0 2 1, .recvAppendEntries 2 1 0 1 1 [e] 1,
    .drop (.appendEntries 1 0 2 1 1 [e] 1), .recvAppendEntriesReply 0 1 2 true 2,
    .drop (.appendEntriesReply 1 2 0 true 2), .sendAppendEntries 0 3 1,
    .recvAppendEntries 3 1 0 1 1 [e] 1, .drop (.appendEntries 1 0 3 1 1 [e] 1),
    .recvAppendEntriesReply 0 1 3 true 2, .drop (.appendEntriesReply 1 3 0 true 2),
    .advanceCommitIndex 0 2 ]

private def migPhase3 : List MigAction :=
  [ .startElection 3, .recvRequestVote 2 2 3 2 1, .drop (.requestVote 2 3 2 1),
    .recvRequestVoteReply 3 2 2 true, .drop (.requestVoteReply 2 2 3 true), .becomeLeader 3 ]

-- `decide`-verified `Fin 5` migration `{0, 1, 2} -> joint {0, 1, 2} {2, 3, 4} -> {2, 3, 4}`:
-- leader `0` commits `C_{old,new}`, proposes and commits `C_new` (stepping down to `.follower`
-- without counting itself), and new member `3` wins election in term `2` under `C_new`.
private example :
    ∃ (sJoint sStepDown sFinal : MigState),
      ReconfigReachable migInitCfg sJoint ∧
      (reconfigLts migInitCfg).CanReach sJoint sStepDown ∧
      (reconfigLts migInitCfg).CanReach sStepDown sFinal ∧
      ((sJoint.servers 0).role = .leader ∧
        activeConfig migInitCfg (sJoint.servers 0).log = migJointCfg ∧
        (sJoint.servers 0).commitIndex = 1 ∧ (sStepDown.servers 0).role = .follower ∧
        activeConfig migInitCfg (sStepDown.servers 0).log = migNewCfg ∧
        (sStepDown.servers 0).commitIndex = 2 ∧
        ¬ reconfigEnabled migInitCfg sStepDown (.startElection 0) ∧
        (sFinal.servers 3).role = .leader ∧ (sFinal.servers 3).currentTerm = 2 ∧
        activeConfig migInitCfg (sFinal.servers 3).log = migNewCfg ∧
        (sFinal.servers 0).role = .follower) := by
  let s0 : MigState := normFin5State raftInitState
  let sJ : MigState := migPhase1.foldl migStep s0
  let sD : MigState := migPhase2.foldl migStep sJ
  let sF : MigState := migPhase3.foldl migStep sD
  have hm1 : (reconfigLts migInitCfg).MTr raftInitState migPhase1 sJ := by
    rw [← normFin5State_eq raftInitState]
    exact mig_mTr_of_valid s0 migPhase1 (by decide)
  exact ⟨sJ, sD, sF, ⟨_, hm1⟩, ⟨_, mig_mTr_of_valid sJ migPhase2 (by decide)⟩,
    ⟨_, mig_mTr_of_valid sD migPhase3 (by decide)⟩, by decide⟩

end

end Cslib.Distributed.Raft
