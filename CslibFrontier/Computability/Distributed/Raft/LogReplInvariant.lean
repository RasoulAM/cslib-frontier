/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.LogLemmas
public import CslibFrontier.Computability.Distributed.Raft.TermInvariant

/-!
# Internal Layer-2/3 Log, Replication, and Leader Completeness Invariant for Raft Safety

Internal inductive invariants `RaftLogInv` and `RaftReplInv` (with quorum-parameterized step
preservation `raftLogInv_step_of` and `raftReplInv_step_of`), direct commitment predicate
`TermCommitted`, and the strong-induction Leader Completeness theorem (`leaderCompleteness_of_inv`)
over the non-dropping shadow LTS; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftLogInv`: Layer-2 invariant tracking `GoodLog`, term bounds, and
  `AppendEntries` request/reply consistency.
* `Cslib.Distributed.Raft.ReplOrOverwritten`: prefix persistence disjunction up to overwriting by a
  higher-term leader satisfying a term bound.
* `Cslib.Distributed.Raft.RaftReplInv`: Layer-3 invariant tracking prefix persistence on replicated
  servers and across voter snapshots up to overwriting by a higher-term leader.
* `Cslib.Distributed.Raft.TermCommitted`: shadow-history direct commitment of index `k` in term `t`.

## Main results

* `Cslib.Distributed.Raft.raftLogInv_init`, `Cslib.Distributed.Raft.raftLogInv_step_of`,
  `Cslib.Distributed.Raft.raftLogInv_step`: inductive soundness of `RaftLogInv`.
* `Cslib.Distributed.Raft.raftReplInv_init`, `Cslib.Distributed.Raft.raftReplInv_step_of`,
  `Cslib.Distributed.Raft.raftReplInv_step`: inductive soundness of `RaftReplInv`.
* `Cslib.Distributed.Raft.termCommitted_mono`: monotonicity of `TermCommitted` across `shadowStep`.
* `Cslib.Distributed.Raft.leaderCompleteness_of_inv`: strong induction proving that every
  majority-replicated current-term entry is present in the log of every leader of every strictly
  higher term.
-/

public section

namespace Cslib.Distributed.Raft

section LogReplDefs

variable {P V : Type*}

/-- Layer 2 inductive invariant: `GoodLog` on all servers/leaders/candidates/voters, entry term
upper bounds, and `AppendEntries` request/reply consistency. -/
structure RaftLogInv (sh : RaftShadow P V) : Prop where
  /-- Every server log satisfies `GoodLog` with all entry terms `≤ currentTerm`. -/
  server_goodLog : ∀ p, GoodLog sh.leaderLog (sh.state.servers p).log ∧
    ∀ i e, logEntry? (sh.state.servers p).log i = some e →
      e.term ≤ (sh.state.servers p).currentTerm
  /-- Every leader log snapshot satisfies `GoodLog` with all entry terms `≤ t`. -/
  leader_goodLog : ∀ t L, sh.leaderLog t = some L → GoodLog sh.leaderLog L ∧
    ∀ i e, logEntry? L i = some e → e.term ≤ t
  /-- Every candidate log snapshot satisfies `GoodLog` with all entry terms `< t`. -/
  cand_goodLog : ∀ t c L, sh.candLog t c = some L → GoodLog sh.leaderLog L ∧
    ∀ i e, logEntry? L i = some e → e.term < t
  /-- Every voter log snapshot satisfies `GoodLog`. -/
  voter_goodLog : ∀ t v L, sh.voterLog t v = some L → GoodLog sh.leaderLog L
  /-- Every `AppendEntries` packet comes from an elected leader and carries a valid slice of its
  leader log. -/
  ae_msg_inv : ∀ t leader dst prevIdx prevTerm entries leaderCommit,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.elected t = some leader ∧
      ∃ L, sh.leaderLog t = some L ∧ prevIdx + entries.length ≤ L.length ∧
        prevTerm = logTerm L prevIdx ∧ entries = (L.drop prevIdx).take entries.length
  /-- Every successful `AppendEntries` reply witnesses an elected leader, term bound at the
  follower, and bounded match index. -/
  ae_reply_inv : ∀ t f leader m,
    RaftMsg.appendEntriesReply t f leader true m ∈ sh.state.msgs →
    sh.elected t = some leader ∧ t ≤ (sh.state.servers f).currentTerm ∧
      ∃ L, sh.leaderLog t = some L ∧ m ≤ L.length

/-- Prefix persistence disjunction: either `Lv` contains `L.take k`, or some strictly higher-term
leader satisfying `Bound` lacked it. -/
@[expose] def ReplOrOverwritten (sh : RaftShadow P V) (t k : ℕ)
    (Lv L : List (LogEntry V)) (Bound : ℕ → Prop) : Prop :=
  HasPrefix Lv L k ∨
    ∃ tₘ Lₘ, t < tₘ ∧ Bound tₘ ∧ sh.leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k

/-- Layer 3 inductive invariant: prefix persistence of current-term replicated entries on servers
and at vote time, up to overwriting by a higher-term leader. -/
structure RaftReplInv (sh : RaftShadow P V) : Prop where
  /-- Any server that holds or acknowledged a current-term leader entry at index `k` still has
  that prefix unless it observed a strictly higher-term leader lacking it. -/
  replicated_current : ∀ t p L k v,
    sh.elected t = some p → sh.leaderLog t = some L →
    1 ≤ k → k ≤ L.length → logTerm L k = t →
    (v = p ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v p true m ∈ sh.state.msgs) →
    ReplOrOverwritten sh t k (sh.state.servers v).log L (· ≤ (sh.state.servers v).currentTerm)
  /-- Any server that voted in term `t' > t` had the replicated prefix in its voter log snapshot
  unless some intermediate leader (or a term-`t'` leader excluding `v`) lacked it. -/
  replicated_at_vote : ∀ t' v c Lv,
    sh.votedIn t' v = some c → sh.voterLog t' v = some Lv →
    ∀ t p L k, t < t' → sh.elected t = some p → sh.leaderLog t = some L →
    1 ≤ k → k ≤ L.length → logTerm L k = t →
    (v = p ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v p true m ∈ sh.state.msgs) →
    ReplOrOverwritten sh t k Lv L (fun tm => tm < t' ∨ (tm = t' ∧ v ∉ sh.leaderVotes t'))

/-- Direct commitment of 1-based index `k` in term `t` within shadow state `sh`. -/
@[expose] def TermCommitted [Fintype P] (sh : RaftShadow P V) (t k : ℕ) : Prop :=
  ∃ p L, sh.elected t = some p ∧ sh.leaderLog t = some L ∧
    1 ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧
    ∃ Q : Finset P, Fintype.card P < 2 * Q.card ∧
      ∀ q ∈ Q, q = p ∨ ∃ m, k ≤ m ∧
        RaftMsg.appendEntriesReply t q p true m ∈ sh.state.msgs

/-- `RaftLogInv` holds in the initial shadow configuration. -/
theorem raftLogInv_init : RaftLogInv (shadowInit (P := P) (V := V)) := by
  refine ⟨fun _ => ⟨⟨?_, fun _ _ _ _ hj => ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [shadowInit, raftInitState, raftInitServer]

/-- `RaftReplInv` holds in the initial shadow configuration. -/
theorem raftReplInv_init : RaftReplInv (shadowInit (P := P) (V := V)) :=
  ⟨by simp [shadowInit], by simp [shadowInit]⟩

/-- Under `RaftLogInv`, a live `AppendEntries` packet matching server `q`'s log yields the
`mergeLog` dichotomy against the sender's leader log `L_ae`. -/
theorem RaftLogInv.mergeLog_dichotomy_of_ae {sh : RaftShadow P V} (hl : RaftLogInv sh)
    {term pi pt lc : ℕ} {leader q : P} {es : List (LogEntry V)}
    (hm : RaftMsg.appendEntries term leader q pi pt es lc ∈ sh.state.msgs)
    (hmat : LogMatchAt (sh.state.servers q).log pi pt) :
    ∃ L_ae, sh.leaderLog term = some L_ae ∧
      (mergeLog (sh.state.servers q).log pi es = (sh.state.servers q).log ∨
        mergeLog (sh.state.servers q).log pi es = L_ae.take (pi + es.length)) ∧
      (mergeLog (sh.state.servers q).log pi es).take (pi + es.length) =
        L_ae.take (pi + es.length) ∧
      GoodLog sh.leaderLog (mergeLog (sh.state.servers q).log pi es) := by
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ := hl.ae_msg_inv term leader q pi pt es lc hm
  obtain ⟨hdisj, htk, hgood⟩ := (hl.server_goodLog q).1.mergeLog_dichotomy
    (hl.leader_goodLog term L_ae hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
  exact ⟨L_ae, hL_ae, hdisj, htk, hgood⟩

/-- Under `GoodLog`, if candidate log `L₀` is at least as up-to-date as a voter log `Lv` holding
`HasPrefix Lv L k` with `logTerm L k = t` and `sh.leaderLog t = some L`, then either `L₀` ends
with a term strictly exceeding `t` (discharged by `hgt`) or `L₀` already holds `HasPrefix L₀ L k`.
-/
theorem hasPrefix_of_logUpToDate_voter {sh : RaftShadow P V}
    {L L₀ Lv : List (LogEntry V)} {t k : ℕ}
    (hL₀_good : GoodLog sh.leaderLog L₀) (hLv_good : GoodLog sh.leaderLog Lv)
    (hL : sh.leaderLog t = some L) (hk1 : 1 ≤ k) (hkt : logTerm L k = t)
    (hv_pref : HasPrefix Lv L k)
    (hutd : LogUpToDate (lastLogTerm L₀) L₀.length (lastLogTerm Lv) Lv.length)
    (hgt : ∀ e₀, logEntry? L₀ L₀.length = some e₀ → t < e₀.term → HasPrefix L₀ L k) :
    HasPrefix L₀ L k := by
  have hLv_last : t ≤ lastLogTerm Lv := by
    simpa [lastLogTerm, (hasPrefix_logTerm hv_pref).trans hkt] using
      hLv_good.mono k Lv.length hk1 hv_pref.1 le_rfl
  have hL₀_pos : 1 ≤ L₀.length := length_pos_of_logUpToDate hutd (Or.inr (le_trans hk1 hv_pref.1))
  obtain ⟨e₀, he₀⟩ := logEntry?_isSome_of_bounds hL₀_pos le_rfl
  have he₀_t : lastLogTerm L₀ = e₀.term := logTerm_eq_of_logEntry?_some he₀
  rcases hutd with h | ⟨heq, hle⟩
  · exact hgt e₀ he₀ (by omega)
  · rcases lt_or_eq_of_le hLv_last with h | h
    · exact hgt e₀ he₀ (by omega)
    · obtain ⟨Lt, hLt, _, htk_t⟩ := hL₀_good.term_prefix L₀.length e₀ he₀
      have hEq : Lt = L :=
        Option.some.inj (((he₀_t.symm.trans (heq.trans h.symm)) ▸ hLt).symm.trans hL)
      exact ⟨le_trans hv_pref.1 hle, by
        simpa [hEq, List.take_take, Nat.min_eq_left (le_trans hv_pref.1 hle)] using
          congrArg (List.take k) htk_t⟩

private lemma clientRequest_index_split
    {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (hl : RaftLogInv sh) {p q v : P} {cmd : V} {k : ℕ}
    (hen : (sh.state.servers p).role = .leader)
    (hel : sh.elected (sh.state.servers p).currentTerm = some q)
    (hkL : k ≤ ((sh.state.servers p).log ++
      [LogEntry.mk (sh.state.servers p).currentTerm cmd]).length)
    (hkt : logTerm ((sh.state.servers p).log ++
      [LogEntry.mk (sh.state.servers p).currentTerm cmd]) k = (sh.state.servers p).currentTerm)
    (hro : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply (sh.state.servers p).currentTerm v q true m ∈ sh.state.msgs) :
    q = p ∧ ((k ≤ (sh.state.servers p).log.length ∧
        logTerm (sh.state.servers p).log k = (sh.state.servers p).currentTerm) ∨
      (k = (sh.state.servers p).log.length + 1 ∧ v = p)) := by
  obtain rfl : q = p := Option.some.inj (hel.symm.trans (ht.leader_elected hen))
  simp only [List.length_append, List.length_singleton] at hkL
  rcases lt_or_eq_of_le hkL with hlt_k | rfl
  · exact ⟨rfl, Or.inl ⟨by omega, by rwa [logTerm_append_left (by omega)] at hkt⟩⟩
  · rcases hro with rfl | ⟨m, hm, hmem⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨_, _, L₁, hL₁, hmL⟩ := hl.ae_reply_inv _ v q m hmem
      obtain rfl := Option.some.inj (hL₁.symm.trans (ht.leader_log hen))
      omega

private lemma replicated_current_recvAE {sh : RaftShadow P V} (hl : RaftLogInv sh)
    (hr : RaftReplInv sh) {term pi pt lc t k : ℕ} {q : P}
    {es L : List (LogEntry V)} {p_v p_l : P}
    (hm : RaftMsg.appendEntries term p_l p_v pi pt es lc ∈ sh.state.msgs)
    (hel : sh.elected t = some q) (hL : sh.leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hle : (sh.state.servers p_v).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.state.servers p_v).log pi pt)
    (hcases : (t = term ∧ q = p_l ∧ k ≤ pi + es.length) ∨
      (p_v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t p_v q true m ∈ sh.state.msgs)) :
    ReplOrOverwritten sh t k (mergeLog (sh.state.servers p_v).log pi es) L (· ≤ term) := by
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ := hl.ae_msg_inv term p_l p_v pi pt es lc hm
  rcases hcases with ⟨rfl, rfl, hkm⟩ | hrep0
  · obtain rfl : L = L_ae := Option.some.inj (hL.symm.trans hL_ae)
    obtain ⟨_, htk, _⟩ := (hl.server_goodLog p_v).1.mergeLog_dichotomy
      (hl.leader_goodLog t L hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
    exact Or.inl (hasPrefix_mono hkm ⟨le_length_mergeLog hmat.1, htk⟩)
  · rcases hr.replicated_current t q L k p_v hel hL hk1 hkL hkt hrep0
      with hp' | ⟨tm, Lm, h1, h2, h3, h4⟩
    · by_cases hae : HasPrefix L_ae L k
      · have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae hp'.1 (hp'.2.trans hae.2.symm)
        exact Or.inl ⟨hmp.1, hmp.2.trans hp'.2⟩
      · obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hk1 hp'.1
        have ht_le : t ≤ term := by
          have := (logTerm_eq_of_logEntry?_some he).symm.trans ((hasPrefix_logTerm hp').trans hkt)
          have := (hl.server_goodLog p_v).2 k e he
          omega
        have hne : t ≠ term := fun heq =>
          hae (Option.some.inj ((heq ▸ hL).symm.trans hL_ae) ▸ ⟨hkL, rfl⟩)
        exact Or.inr ⟨term, L_ae, lt_of_le_of_ne ht_le hne, le_rfl, hL_ae, hae⟩
    · exact Or.inr ⟨tm, Lm, h1, le_trans h2 hle, h3, h4⟩

end LogReplDefs

/-! ### Quorum-parameterized preservation of `RaftLogInv` and `RaftReplInv` -/

section LogReplStep

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

private lemma server_goodLog_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) (q : P) :
    GoodLog (shadowStep sh act).leaderLog ((shadowStep sh act).state.servers q).log ∧
      ∀ i e, logEntry? ((shadowStep sh act).state.servers q).log i = some e →
        e.term ≤ ((shadowStep sh act).state.servers q).currentTerm := by
  have hext : ∀ t L, sh.leaderLog t = some L → _ := fun _ _ =>
    shadowStep_leaderLog_mono_of ht (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest
  rcases shadowStep_log_eq_or sh act q with
    hlog | ⟨cmd, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
  · rw [hlog]
    exact ⟨(hl.server_goodLog q).1.mono_leaderLog hext,
      fun i e he => le_trans ((hl.server_goodLog q).2 i e he) (shadowStep_currentTerm_le sh act q)⟩
  · have hct : ((shadowStep sh (.clientRequest q cmd)).state.servers q).currentTerm =
        (sh.state.servers q).currentTerm := by
      simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep]
    rw [hlog, hct]
    exact goodLog_append_singleton ((hl.server_goodLog q).1.mono_leaderLog hext)
      (ht.leader_inv q (hhyp.clientRequest q cmd rfl)).1 (hl.server_goodLog q).2
      (by simp [shadowStep])
  · rw [hlog, hct]
    obtain ⟨L_ae, hL_ae, hdisj, _, hgood⟩ :=
      hl.mergeLog_dichotomy_of_ae (hhyp.recvAE q term leader pi pt es lc rfl) hmat
    exact ⟨hgood, fun i e he => hdisj.elim
      (fun hm => le_trans ((hl.server_goodLog q).2 i e (hm ▸ he)) hle)
      (fun hm => (hl.leader_goodLog term L_ae hL_ae).2 i e (by grind))⟩

private lemma ae_msg_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    {t pi pt lc : ℕ} {l dst : P} {es : List (LogEntry V)}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs) :
    (shadowStep sh act).elected t = some l ∧
      ∃ L, (shadowStep sh act).leaderLog t = some L ∧ pi + es.length ≤ L.length ∧
        pt = logTerm L pi ∧ es = (L.drop pi).take es.length := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨count, rfl, rfl, hpi, rfl, rfl, _⟩
  · obtain ⟨h1, L, hL, hlen, hpt, hent⟩ := hl.ae_msg_inv t l dst pi pt es lc hold
    have hnone := fun w hw => (hhyp.becomeLeader w hw).2.2
    obtain ⟨_, hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono_of ht hnone hhyp.clientRequest hL
    refine ⟨shadowStep_elected_mono_of hnone h1, L ++ r, hL', le_trans hlen (by simp),
      by rw [hpt, logTerm_append_left (by omega)], ?_⟩
    conv_lhs => rw [hent]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length ((List.length_drop ..).symm ▸ by omega)]
  · obtain ⟨_, hel, hL, _⟩ := ht.leader_inv l (hhyp.sendAE l dst count rfl)
    refine ⟨hel, (sh.state.servers l).log, hL, ?_, rfl, ?_⟩
    · simp only [List.length_take, List.length_drop, hpi]
      omega
    · rw [List.length_take, ← List.take_take, List.take_length]

private lemma ae_reply_inv_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) {t m : ℕ} {f l : P}
    (hm : RaftMsg.appendEntriesReply t f l true m ∈ (shadowStep sh act).state.msgs) :
    (shadowStep sh act).elected t = some l ∧ t ≤ ((shadowStep sh act).state.servers f).currentTerm ∧
      ∃ L, (shadowStep sh act).leaderLog t = some L ∧ m ≤ L.length := by
  rcases shadowStep_mem_appendEntriesReply_true hm with hold | ⟨pi, pt, es, lc, rfl, _, _, rfl⟩
  · obtain ⟨h1, h2, L, hL, hlen⟩ := hl.ae_reply_inv t f l m hold
    have hnone := fun w hw => (hhyp.becomeLeader w hw).2.2
    obtain ⟨_, hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono_of ht hnone hhyp.clientRequest hL
    exact ⟨shadowStep_elected_mono_of hnone h1, le_trans h2 (shadowStep_currentTerm_le sh act f),
      L ++ r, hL', le_trans hlen (by simp)⟩
  · obtain ⟨hel, L_ae, hL_ae, hlen_ae, _, _⟩ :=
      hl.ae_msg_inv t l f pi pt es lc (hhyp.recvAE f t l pi pt es lc rfl)
    refine ⟨hel, ?_, L_ae, hL_ae, hlen_ae⟩
    simp only [shadowStep_state, raftStepCore, ↓reduceIte, recvAppendEntriesStep_def]
    split_ifs <;> exact (stepTermDown_term_ge _ _).2

/-- `RaftLogInv` is preserved across every `shadowStep` satisfying `ShadowStepHyp`. -/
theorem raftLogInv_step_of {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) :
    RaftLogInv (shadowStep sh act) where
  server_goodLog := server_goodLog_step ht hl hhyp
  leader_goodLog t L hL := by
    have hext : ∀ t L, sh.leaderLog t = some L → _ := fun _ _ =>
      shadowStep_leaderLog_mono_of ht (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest
    rcases shadowStep_leaderLog_eq sh act t with
      hll | ⟨p, rfl, rfl, hnew⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
    · have hL' := hll.symm.trans hL
      exact ⟨(hl.leader_goodLog t L hL').1.mono_leaderLog hext, (hl.leader_goodLog t L hL').2⟩
    · obtain rfl := Option.some.inj (hnew.symm.trans hL)
      exact ⟨(hl.server_goodLog p).1.mono_leaderLog hext, (hl.server_goodLog p).2⟩
    · obtain rfl := Option.some.inj (hnew.symm.trans hL)
      exact goodLog_append_singleton ((hl.server_goodLog p).1.mono_leaderLog hext)
        (ht.leader_inv p (hhyp.clientRequest p cmd rfl)).1 (hl.server_goodLog p).2 hnew
  cand_goodLog t c L hL := by
    rcases shadowStep_candLog_eq sh act t c with hcl | ⟨rfl, rfl, hnew⟩
    · have hL' := hcl.symm.trans hL
      exact ⟨(hl.cand_goodLog t c L hL').1.mono_leaderLog (fun _ _ =>
        shadowStep_leaderLog_mono_of ht (fun w hw => (hhyp.becomeLeader w hw).2.2)
          hhyp.clientRequest), (hl.cand_goodLog t c L hL').2⟩
    · obtain rfl := Option.some.inj (hnew.symm.trans hL)
      exact ⟨(hl.server_goodLog c).1,
        fun i e he => Nat.lt_succ_of_le ((hl.server_goodLog c).2 i e he)⟩
  voter_goodLog t v L hL := by
    have hext : ∀ t L, sh.leaderLog t = some L → _ := fun _ _ =>
      shadowStep_leaderLog_mono_of ht (fun w hw => (hhyp.becomeLeader w hw).2.2) hhyp.clientRequest
    rcases shadowStep_vote_eq sh act t v with
      ⟨_, hvl⟩ | ⟨rfl, rfl, _, hnew⟩ | ⟨_, _, _, rfl, _, _, _, hnew⟩
    · exact (hl.voter_goodLog t v L (hvl.symm.trans hL)).mono_leaderLog hext
    · exact Option.some.inj (hnew.symm.trans hL) ▸ (hl.server_goodLog v).1
    · exact Option.some.inj (hnew.symm.trans hL) ▸ (hl.server_goodLog v).1.mono_leaderLog hext
  ae_msg_inv _ _ _ _ _ _ _ hm := ae_msg_inv_step ht hl hhyp hm
  ae_reply_inv _ _ _ _ hm := ae_reply_inv_step ht hl hhyp hm

private lemma replDisj_transport {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    {t k : ℕ} {L₁ L₁' L L' : List (LogEntry V)} {P_tm Q_tm : ℕ → Prop}
    (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hpref₁ : L₁ <+: L₁') (hprefL : L <+: L')
    (hPQ : ∀ tm Lm, t < tm → P_tm tm → sh.leaderLog tm = some Lm → Q_tm tm)
    (h : ReplOrOverwritten sh t k L₁ L P_tm) :
    ReplOrOverwritten (shadowStep sh act) t k L₁' L' Q_tm := by
  obtain ⟨r, rfl⟩ := hprefL
  have htk : (L ++ r).take k = L.take k := List.take_append_of_le_length hkL
  rcases h with hp' | ⟨tm, Lm, h1, h2, h3, h4⟩
  · have hp'' := hasPrefix_of_prefix hpref₁ hp'
    exact Or.inl ⟨hp''.1, hp''.2.trans htk.symm⟩
  · rcases shadowStep_leaderLog_eq sh act tm with
      hll | ⟨q, rfl, rfl, _⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
    · exact Or.inr
        ⟨tm, Lm, h1, hPQ tm Lm h1 h2 h3, hll.trans h3, fun hx => h4 ⟨hx.1, hx.2.trans htk⟩⟩
    · obtain ⟨w, hw⟩ := ht.leaderLog_elected _ Lm h3
      cases (hhyp.becomeLeader q rfl).2.2.symm.trans hw
    · obtain rfl := Option.some.inj (h3.symm.trans (ht.leader_log (hhyp.clientRequest p cmd rfl)))
      refine Or.inr ⟨_, _, h1, hPQ _ _ h1 h2 h3, hnew, fun hx => h4 ?_⟩
      have hkl0 : k ≤ (sh.state.servers p).log.length :=
        le_length_of_hasPrefix_append_term_gt ⟨hx.1, hx.2.trans htk⟩ hkt (by simpa using h1)
      exact ⟨hkl0, (List.take_append_of_le_length hkl0).symm.trans (hx.2.trans htk)⟩

private lemma shadowStep_elected_leaderLog_old
    {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (hl : RaftLogInv sh) {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act)
    {t k : ℕ} {q : P} {L : List (LogEntry V)}
    (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t) :
    (sh.elected t = some q ∧ sh.leaderLog t = some L) ∨
      ∃ p cmd, act = .clientRequest p cmd ∧ t = (sh.state.servers p).currentTerm ∧
        L = (sh.state.servers p).log ++ [⟨t, cmd⟩] ∧ sh.elected t = some q := by
  have hel_old : ∀ hne : ∀ p, act = .becomeLeader p → t ≠ (sh.state.servers p).currentTerm,
      sh.elected t = some q := fun hne => by
    rcases shadowStep_election_eq sh act t with ⟨he, _⟩ | ⟨p, rfl, ht_eq, _, _⟩
    · exact he.symm.trans hel
    · exact absurd ht_eq (hne p rfl)
  rcases shadowStep_leaderLog_eq sh act t with
    hll | ⟨p, rfl, rfl, hnew⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
  · have hL0 := hll.symm.trans hL
    refine Or.inl ⟨hel_old fun p hact ht_eq => ?_, hL0⟩
    subst hact
    obtain ⟨w, hw⟩ := ht.leaderLog_elected t L hL0
    cases (hhyp.becomeLeader p rfl).2.2.symm.trans (ht_eq ▸ hw)
  · obtain rfl := Option.some.inj (hnew.symm.trans hL)
    have hrc_p := (hhyp.becomeLeader p rfl).1
    obtain ⟨_, _, _, ⟨L₀, hL₀⟩, _⟩ := ht.cand_inv p hrc_p
    obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hk1 hkL
    have := (hl.cand_goodLog _ p L₀ hL₀).2 k e (ht.candLog_eq hrc_p hL₀ ▸ he)
    have := logTerm_eq_of_logEntry?_some he
    omega
  · exact Or.inr ⟨p, cmd, rfl, rfl, Option.some.inj (hL.symm.trans hnew),
      hel_old fun _ h => by cases h⟩

private lemma shadowStep_rep_cases {sh : RaftShadow P V} {act : RaftAction P V}
    {t k : ℕ} {q v : P}
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    (∃ pi pt es lc, act = .recvAppendEntries v t q pi pt es lc ∧
        (sh.state.servers v).currentTerm ≤ t ∧ LogMatchAt (sh.state.servers v).log pi pt ∧
        k ≤ pi + es.length) ∨
      (v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v q true m ∈ sh.state.msgs) := by
  rcases hrep with rfl | ⟨m, hm, hmem⟩
  · exact Or.inr (Or.inl rfl)
  · rcases shadowStep_mem_appendEntriesReply_true hmem with
      hold | ⟨pi, pt, es, lc, rfl, hle, hmat, rfl⟩
    · exact Or.inr (Or.inr ⟨m, hm, hold⟩)
    · exact Or.inl ⟨pi, pt, es, lc, rfl, hle, hmat, hm⟩

private lemma replicated_current_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (hl : RaftLogInv sh) (hr : RaftReplInv sh) {act : RaftAction P V}
    (hhyp : ShadowStepHyp Quorum sh act) {t k : ℕ} {q v : P} {L : List (LogEntry V)}
    (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    ReplOrOverwritten (shadowStep sh act) t k ((shadowStep sh act).state.servers v).log L
      (· ≤ ((shadowStep sh act).state.servers v).currentTerm) := by
  have hrep_cases := shadowStep_rep_cases hrep
  rcases shadowStep_elected_leaderLog_old ht hl hhyp hel hL hk1 hkL hkt with
    ⟨hel0, hL0⟩ | ⟨p, cmd, rfl, rfl, rfl, hel0⟩
  · rcases hrep_cases with ⟨pi, pt, es, lc, rfl, hle, hmat, hkm⟩ | hro
    · have hnl : ¬ t < (stepTermDown (sh.state.servers v) t).currentTerm := by
        dsimp only [stepTermDown]
        split_ifs
        · exact lt_irrefl t
        · omega
      simp only [shadowStep_state, raftStepCore, ↓reduceIte, recvAppendEntriesStep_def,
        stepTermDown_log, (stepTermDown_currentTerm_of_not_lt hnl).1, lt_self_iff_false, hmat]
      exact replicated_current_recvAE hl hr (hhyp.recvAE v t q pi pt es lc rfl)
        hel0 hL0 hk1 hkL hkt hle hmat (Or.inl ⟨rfl, rfl, hkm⟩)
    · rcases shadowStep_log_eq_or sh act v with
        hlog | ⟨_, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
      · exact replDisj_transport ht hhyp hkL hkt (hlog ▸ List.prefix_rfl) List.prefix_rfl
          (fun _ _ _ h _ => le_trans h (shadowStep_currentTerm_le sh act v))
          (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
      · exact replDisj_transport ht hhyp hkL hkt (hlog ▸ List.prefix_append _ _) List.prefix_rfl
          (fun _ _ _ h _ => le_trans h (shadowStep_currentTerm_le sh _ v))
          (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
      · rw [hlog, hct]
        exact replicated_current_recvAE hl hr (hhyp.recvAE v term leader pi pt es lc rfl)
          hel0 hL0 hk1 hkL hkt hle hmat (Or.inr hro)
  · have hro := hrep_cases.resolve_left fun ⟨_, _, _, _, h, _⟩ => by cases h
    have hlead := hhyp.clientRequest p cmd rfl
    by_cases hvp : v = p
    · subst hvp
      have hlog : ((shadowStep sh (.clientRequest v cmd)).state.servers v).log =
          (sh.state.servers v).log ++ [⟨(sh.state.servers v).currentTerm, cmd⟩] := by
        simp [shadowStep_state, raftStepCore, ServerState.clientRequestStep]
      exact Or.inl ⟨hlog ▸ hkL, by rw [hlog]⟩
    · have hlog : ((shadowStep sh (.clientRequest p cmd)).state.servers v).log =
          (sh.state.servers v).log := by simp [shadowStep_state, raftStepCore, hvp]
      obtain ⟨rfl, ⟨hkl0, hkt0⟩ | ⟨rfl, rfl⟩⟩ :=
        clientRequest_index_split ht hl hlead hel0 hkL hkt hro
      · exact replDisj_transport ht hhyp hkl0 hkt0 (hlog ▸ List.prefix_rfl)
          (List.prefix_append _ _) (fun _ _ _ h _ => le_trans h (shadowStep_currentTerm_le sh _ v))
          (hr.replicated_current _ q _ k v hel0 (ht.leader_log hlead) hk1 hkl0 hkt0 hro)
      · exact absurd rfl hvp

private lemma shadowStep_rep_old_of_votedIn
    {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    {act : RaftAction P V} {tv t k : ℕ} {v c q : P}
    (hvot : (shadowStep sh act).votedIn tv v = some c) (hlt : t < tv)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v q true m ∈ sh.state.msgs := by
  rcases hrep with rfl | ⟨m, hm, hmem⟩
  · exact Or.inl rfl
  · rcases shadowStep_mem_appendEntriesReply_true hmem with hold | ⟨_, _, _, _, rfl, _, _, _⟩
    · exact Or.inr ⟨m, hm, hold⟩
    · have := ht.votedIn_term_le hvot
      omega

private lemma replicated_at_vote_step {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh)
    (hl : RaftLogInv sh) (hr : RaftReplInv sh) {act : RaftAction P V}
    (hhyp : ShadowStepHyp Quorum sh act) {tv t k : ℕ} {v c q : P} {Lv L : List (LogEntry V)}
    (hvot : (shadowStep sh act).votedIn tv v = some c)
    (hLv : (shadowStep sh act).voterLog tv v = some Lv)
    (hlt : t < tv) (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    ReplOrOverwritten (shadowStep sh act) t k Lv L
      (fun tm => tm < tv ∨ tm = tv ∧ v ∉ (shadowStep sh act).leaderVotes tv) := by
  have hro := shadowStep_rep_old_of_votedIn ht hvot hlt hrep
  have hbound : ∀ tm Lm, t < tm → (tm < tv ∨ tm = tv ∧ v ∉ sh.leaderVotes tv) →
      sh.leaderLog tm = some Lm → tm < tv ∨ tm = tv ∧ v ∉ (shadowStep sh act).leaderVotes tv :=
    fun tm Lm _ hb hLm => hb.imp id fun ⟨hteq, hnot⟩ => by
      subst hteq
      rcases shadowStep_election_eq sh act tm with ⟨_, hv⟩ | ⟨w, rfl, rfl, _, _⟩
      · exact ⟨rfl, hv ▸ hnot⟩
      · obtain ⟨u, hu⟩ := ht.leaderLog_elected _ Lm hLm
        cases (hhyp.becomeLeader w rfl).2.2.symm.trans hu
  rcases shadowStep_elected_leaderLog_old ht hl hhyp hel hL hk1 hkL hkt with
    ⟨hel0, hL0⟩ | ⟨p, cmd, rfl, rfl, rfl, hel0⟩
  · rcases shadowStep_vote_eq sh act tv v with
      ⟨hv, hvl⟩ | ⟨rfl, rfl, _, hnew⟩ | ⟨cand, idx, lt, rfl, hgr, hnone_v, _, hnew⟩
    · exact replDisj_transport ht hhyp hkL hkt List.prefix_rfl List.prefix_rfl hbound
        (hr.replicated_at_vote tv v c Lv (hv.symm.trans hvot) (hvl.symm.trans hLv) t q L k
          hlt hel0 hL0 hk1 hkL hkt hro)
    · obtain rfl := Option.some.inj (hnew.symm.trans hLv)
      exact replDisj_transport ht hhyp hkL hkt List.prefix_rfl List.prefix_rfl
        (fun _ _ _ h _ => Or.inl (by omega))
        (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
    · obtain rfl := Option.some.inj (hnew.symm.trans hLv)
      refine replDisj_transport ht hhyp hkL hkt List.prefix_rfl List.prefix_rfl
        (fun tm Lm _ hle hLm => ?_) (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
      have hle_tv : tm ≤ tv := by
        have := hgr.1
        have := (stepTermDown_term_ge (sh.state.servers v) tv).1
        omega
      rcases lt_or_eq_of_le hle_tv with hlt_tv | rfl
      · exact Or.inl hlt_tv
      · refine Or.inr ⟨rfl, fun hmem => ?_⟩
        simp only [shadowStep, hgr, hnone_v, and_self, ↓reduceIte] at hmem
        obtain ⟨w, hw⟩ := ht.leaderLog_elected tm Lm hLm
        obtain ⟨_, _, _, _, hvs⟩ := ht.elected_inv tm w hw
        cases hnone_v.symm.trans (hvs v hmem)
  · have hlead := hhyp.clientRequest p cmd rfl
    obtain ⟨rfl, ⟨hkl0, hkt0⟩ | ⟨rfl, rfl⟩⟩ :=
      clientRequest_index_split ht hl hlead hel0 hkL hkt hro
    · exact replDisj_transport ht hhyp hkl0 hkt0 List.prefix_rfl (List.prefix_append _ _) hbound
        (hr.replicated_at_vote tv v c Lv hvot hLv _ q _ k hlt hel0 (ht.leader_log hlead)
          hk1 hkl0 hkt0 hro)
    · have := ht.votedIn_term_le hvot
      omega

/-- `RaftReplInv` is preserved across every `shadowStep` satisfying `ShadowStepHyp`. -/
theorem raftReplInv_step_of {Quorum : Option (List (LogEntry V)) → Finset P → Prop}
    {sh : RaftShadow P V} (ht : RaftTermInvFor Quorum sh) (hl : RaftLogInv sh)
    (hr : RaftReplInv sh) {act : RaftAction P V} (hhyp : ShadowStepHyp Quorum sh act) :
    RaftReplInv (shadowStep sh act) where
  replicated_current _ _ _ _ _ hel hL hk1 hkL hkt hrep :=
    replicated_current_step ht hl hr hhyp hel hL hk1 hkL hkt hrep
  replicated_at_vote _ _ _ _ hvot hLv _ _ _ _ hlt hel hL hk1 hkL hkt hrep :=
    replicated_at_vote_step ht hl hr hhyp hvot hLv hlt hel hL hk1 hkL hkt hrep

end LogReplStep

/-! ### Fixed-cluster strict-majority wrappers and Leader Completeness -/

section LogReplFixed

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- `TermCommitted` is preserved across every enabled `shadowStep`. -/
theorem termCommitted_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t k : ℕ}
    (htc : TermCommitted sh t k) : TermCommitted (shadowStep sh act) t k := by
  obtain ⟨p, L, hel, hL, hk1, hkL, hkt, Q, hQ, hrep⟩ := htc
  obtain ⟨_, hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono ht hen hL
  exact ⟨p, L ++ r, shadowStep_elected_mono ht hen hel, hL', hk1, le_trans hkL (by simp),
    (logTerm_append_left hkL).trans hkt, Q, hQ, fun q hq => (hrep q hq).imp id fun ⟨m, hm, hm'⟩ =>
      ⟨m, hm, shadowStep_msgs_sub sh act hm'⟩⟩

/-- `RaftLogInv` is preserved across every enabled `shadowStep`. -/
theorem raftLogInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftLogInv (shadowStep sh act) :=
  raftLogInv_step_of ht hl (.of_raftEnabled ht hen)

/-- `RaftReplInv` is preserved across every enabled `shadowStep`. -/
theorem raftReplInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    (hr : RaftReplInv sh) {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftReplInv (shadowStep sh act) :=
  raftReplInv_step_of ht hl hr (.of_raftEnabled ht hen)

omit [DecidableEq P] [DecidableEq V] in
/-- Strong-induction Leader Completeness over Layers 1-3: every current-term entry replicated on a
strict majority quorum in term `t` is present (with matching prefix) in the log of every leader for
every strictly higher term `t' > t`. -/
theorem leaderCompleteness_of_inv {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh)
    {t k : ℕ} {p : P} {L : List (LogEntry V)}
    (helec : sh.elected t = some p) (hL : sh.leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    {Q₁ : Finset P} (hQ₁ : Fintype.card P < 2 * Q₁.card)
    (hrep : ∀ q ∈ Q₁, q = p ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t q p true m ∈ sh.state.msgs) :
    ∀ t' L', t < t' → sh.leaderLog t' = some L' → HasPrefix L' L k := by
  classical
  intro t'
  induction t' using Nat.strong_induction_on with
  | ind t' ih =>
    intro L' hlt hL'
    obtain ⟨q, hq_el⟩ := ht.leaderLog_elected t' L' hL'
    obtain ⟨_, _, ⟨L₀, L₁, hcand, hL₁, hpref₀⟩, hQ₂, hvotes⟩ := ht.elected_inv t' q hq_el
    obtain rfl : L₁ = L' := Option.some.inj (hL₁.symm.trans hL')
    suffices hL₀ : HasPrefix L₀ L k from hasPrefix_of_prefix hpref₀ hL₀
    obtain ⟨v, hv⟩ := majority_inter_nonempty hQ₁ hQ₂
    obtain ⟨hvQ₁, hvQ₂⟩ := Finset.mem_inter.mp hv
    obtain ⟨Lc, Lv, hLc, hLv, hutd⟩ := ht.voterLog_inv t' v q (hvotes v hvQ₂)
    rw [← Option.some.inj (hcand.symm.trans hLc)] at hutd
    have hv_pref : HasPrefix Lv L k := by
      rcases hr.replicated_at_vote t' v q Lv (hvotes v hvQ₂) hLv t p L k hlt helec hL hk1
        hkL hkt (hrep v hvQ₁) with hp | ⟨tm, Lm, h1, h2 | ⟨rfl, hnot⟩, h3, h4⟩
      · exact hp
      · exact absurd (ih tm h2 Lm h1 h3) h4
      · exact absurd hvQ₂ hnot
    obtain ⟨hL₀_good, hcand_lt⟩ := hl.cand_goodLog t' q L₀ hcand
    refine hasPrefix_of_logUpToDate_voter hL₀_good (hl.voter_goodLog t' v Lv hLv) hL hk1 hkt
      hv_pref hutd fun e₀ he₀ hgt => ?_
    obtain ⟨Lt, hLt, _, htk_t⟩ := hL₀_good.term_prefix L₀.length e₀ he₀
    have hLt_p := ih e₀.term (hcand_lt _ _ he₀) Lt hgt hLt
    have hk_le : k ≤ L₀.length := by
      by_contra hlt_k
      have hmono := (hl.leader_goodLog e₀.term Lt hLt).1.mono L₀.length k (logEntry?_some_pos he₀)
        (by omega) hLt_p.1
      have h1 : logTerm Lt L₀.length = e₀.term := by
        rw [← logTerm_take_of_le le_rfl, ← htk_t, List.take_length]
        exact logTerm_eq_of_logEntry?_some he₀
      have h2 : logTerm Lt k = t := (hasPrefix_logTerm hLt_p).trans hkt
      omega
    exact ⟨hk_le, by
      simpa [List.take_take, Nat.min_eq_left hk_le, hLt_p.2] using congrArg (List.take k) htk_t⟩

end LogReplFixed

end Cslib.Distributed.Raft
