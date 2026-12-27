/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Raft Safety Properties (Fixed-Cluster, Non-Recovery Model)

Proves all five Raft safety properties (Figure 3, p. 309; §§5.2-5.4.3, pp. 309-313 of
[OngaroOusterhout2014]) as fixed-cluster, non-recovery intermediate formalization steps over the
ghost-free
operational Raft LTS (`CslibFrontier.Computability.Distributed.Raft.Defs`), keeping the
non-dropping shadow simulation and four-layer stratified inductive invariant (`LogLemmas`, `Shadow`,
`TermInvariant`, `LogReplInvariant`, `CoreInvariant`) internal.

**Model scope (`#18797`):** Fixed finite cluster `[Fintype P]`; dynamic cluster membership
changes, log compaction/snapshots, and volatile-memory crash-recovery restarts remain open under
`#18797`. `.startElection` is enabled in all roles (including `.leader`), strictly strengthening
these safety theorems.

## Main results

* `Cslib.Distributed.Raft.mem_raftTraceMsgs_of_mem_msgs`: live packets in a trace belong to
  `raftTraceMsgs`.
* `Cslib.Distributed.Raft.raft_commitIndex_le_log_length`: every server's `commitIndex` is bounded
  by its log length in every reachable state.
* `Cslib.Distributed.Raft.raft_logEntry_term_le_currentTerm`: every log entry's term is bounded by
  its server's `currentTerm` in every reachable state.
* `Cslib.Distributed.Raft.raft_electionSafety`: **Election Safety** (Figure 3, p. 309; §5.2,
  pp. 309-310): at most one leader can be elected in any given term along an execution.
* `Cslib.Distributed.Raft.raft_leaderAppendOnly`: **Leader Append-Only** (Figure 3, p. 309; §5.3,
  pp. 310-311): a leader never overwrites or deletes entries in its own log while leading in a
  term.
* `Cslib.Distributed.Raft.raft_logMatching`: **Log Matching** (Figure 3, p. 309; §5.3, p. 311):
  if two logs along an execution contain an entry with the same index and term, then they are
  identical up through that index.
* `Cslib.Distributed.Raft.raft_leaderCompleteness`: **Leader Completeness** (Figure 3, p. 309;
  §5.4.3, p. 313): if an entry is committed in term `t` at `s₁`, it is present in the log of every
  leader for every higher term `t' > t` at any state `s₂` along the same reachable execution
  (whether `s₁ ⟶* s₂` or `s₂ ⟶* s₁`).
* `Cslib.Distributed.Raft.raft_stateMachineSafety`: **State Machine Safety** (Figure 3, p. 309;
  §5.4.3, p. 313): if a server has committed/applied a log entry at index `i`, no server ever
  commits/applies a different log entry at index `i`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 3 (p. 309) and §§5.2-5.4.3 (pp. 309-313)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Every packet live in `s.msgs` along a valid Raft trace belongs to `raftTraceMsgs xl`. -/
theorem mem_raftTraceMsgs_of_mem_msgs {xl : List (RaftAction P V)} {s : RaftState P V}
    (hmtr : raftLts.MTr raftInitState xl s) {m : RaftMsg P V} (hm : m ∈ s.msgs) :
    m ∈ raftTraceMsgs xl := by
  have h := mTr_sim_shadow hmtr shadowInit Finset.Subset.rfl rfl
  rw [raftTraceMsgs, show raftInitState = (shadowInit : RaftShadow P V).state from rfl,
    ← h.state_eq]
  exact h.msgs_sub hm

/-- In every reachable Raft state, each server's `commitIndex` is at most its log length. -/
theorem raft_commitIndex_le_log_length {s : RaftState P V} (hr : RaftReachable s) (p : P) :
    (s.servers p).commitIndex ≤ (s.servers p).log.length := by
  obtain ⟨sh, _, hinv, _, hs, _, _, _, _, _⟩ := two_state_shadows hr (LTS.CanReach.refl _ s)
  exact hs ▸ hinv.commit.commit_le_len p

/-- In every reachable Raft state, every entry in a server's log has term at most that server's
`currentTerm`. -/
theorem raft_logEntry_term_le_currentTerm {s : RaftState P V} (hr : RaftReachable s) (p : P)
    {i : ℕ} {e : LogEntry V} (he : logEntry? (s.servers p).log i = some e) :
    e.term ≤ (s.servers p).currentTerm := by
  obtain ⟨sh, _, hinv, _, hs, _, _, _, _, _⟩ := two_state_shadows hr (LTS.CanReach.refl _ s)
  exact hs ▸ (hinv.log.server_goodLog p).2 i e (hs ▸ he)

/-- **Election Safety** ([OngaroOusterhout2014], Figure 3, p. 309; §5.2, pp. 309-310): in the
fixed-cluster, non-recovery Raft LTS, at most one leader can be elected in any given term `t` along
any execution (holding across any two states `s₁ ⟶* s₂`, and in particular within a single
reachable state via `LTS.CanReach.refl`). -/
theorem raft_electionSafety {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {t : ℕ}
    (hp : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hq : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t) :
    p = q := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, hel_mono, _, _⟩ := two_state_shadows hr₁ hreach
  have hp_el : sh₁.elected t = some p := (hs₁ ▸ hp.2) ▸ hinv₁.term.leader_elected (hs₁ ▸ hp.1)
  have hq_el : sh₂.elected t = some q := (hs₂ ▸ hq.2) ▸ hinv₂.term.leader_elected (hs₂ ▸ hq.1)
  exact Option.some.inj ((hel_mono t p hp_el).symm.trans hq_el)

/-- **Leader Append-Only** ([OngaroOusterhout2014], Figure 3, p. 309; §5.3, pp. 310-311): in the
fixed-cluster, non-recovery Raft LTS, a leader never overwrites or deletes entries in its log;
while server `p` leads in term `t` across any execution segment `s₁ ⟶* s₂`, its earlier log is a
prefix of its later log. -/
theorem raft_leaderAppendOnly {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p : P} {t : ℕ}
    (hlead₁ : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hlead₂ : (s₂.servers p).role = .leader ∧ (s₂.servers p).currentTerm = t) :
    (s₁.servers p).log <+: (s₂.servers p).log := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, _⟩ := two_state_shadows hr₁ hreach
  rw [hs₁] at hlead₁ ⊢
  rw [hs₂] at hlead₂ ⊢
  obtain ⟨L', hL', hpref⟩ := hL_mono t _ (hlead₁.2 ▸ hinv₁.term.leader_log hlead₁.1)
  exact Option.some.inj (hL'.symm.trans (hlead₂.2 ▸ hinv₂.term.leader_log hlead₂.1)) ▸ hpref

/-- **Log Matching** ([OngaroOusterhout2014], Figure 3, p. 309; §5.3, p. 311): in the
fixed-cluster, non-recovery Raft LTS, if two logs (in any two states `s₁ ⟶* s₂` along a reachable
execution) contain an entry with the same 1-based index `i` and term, then the two logs are
identical in all entries up through index `i`. -/
theorem raft_logMatching {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : logEntry? (s₁.servers p).log i = some e₁)
    (h₂ : logEntry? (s₂.servers q).log i = some e₂)
    (hterm : e₁.term = e₂.term) :
    (s₁.servers p).log.take i = (s₂.servers q).log.take i := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, _⟩ := two_state_shadows hr₁ hreach
  rw [hs₁] at h₁ ⊢
  rw [hs₂] at h₂ ⊢
  exact ((hinv₁.log.server_goodLog p).1.mono_leaderLog hL_mono).logMatching
    (hinv₂.log.server_goodLog q).1 h₁ h₂ hterm

private lemma termCommitted_of_committedAt {xl : List (RaftAction P V)} {sh : RaftShadow P V}
    {s : RaftState P V} (hinv : RaftInvariant sh)
    (hserv : s.servers = sh.state.servers) (hmsgs : sh.state.msgs = raftTraceMsgs xl)
    {t i : ℕ} {e : LogEntry V} (hcomm : CommittedAt (raftTraceMsgs xl) s t i e) :
    ∃ k L, i ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧ logEntry? L i = some e ∧
      sh.leaderLog t = some L ∧ TermCommitted sh t k := by
  obtain ⟨L, hL_role, hL_term, k, hik, hkL, hkt, ⟨Q, hQ, hrep⟩, he_i⟩ := hcomm
  rw [hserv] at hL_role hL_term hkL hkt he_i
  have hel := hL_term ▸ hinv.term.leader_elected hL_role
  have hLL := hL_term ▸ hinv.term.leader_log hL_role
  exact ⟨k, (sh.state.servers L).log, hik, hkL, hkt, he_i, hLL, L, _, hel, hLL,
    le_trans (logEntry?_some_pos he_i) hik, hkL, hkt, Q, hQ, fun v hv =>
      (hrep v hv).imp id fun ⟨m, hm, hmem⟩ => ⟨m, hm, hmsgs.symm ▸ hmem⟩⟩

/-- **Leader Completeness** ([OngaroOusterhout2014], Figure 3, p. 309; §5.4.3, p. 313): in
the fixed-cluster, non-recovery Raft LTS, for any two states `s₁` and `s₂` on a common reachable
execution (`xl₁ <+: xl₂ ∨ xl₂ <+: xl₁`), if a log entry `e` at 1-based index `i` is committed in
term `t` at `s₁` (`CommittedAt`, which requires the term-`t` leader to still be leading in term `t`
at `s₁`), then `e` is present at index `i` in the log of every leader `q` in every higher-numbered
term `t' > t` at `s₂` (covering both `s₁ ⟶* s₂` and `s₂ ⟶* s₁`, including when `q` steps down before
`s₁`). -/
theorem raft_leaderCompleteness {xl₁ xl₂ : List (RaftAction P V)} {s₁ s₂ : RaftState P V}
    (hmtr₁ : raftLts.MTr raftInitState xl₁ s₁)
    (hmtr₂ : raftLts.MTr raftInitState xl₂ s₂)
    (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁)
    {t t' i : ℕ} {e : LogEntry V}
    (hcomm : CommittedAt (raftTraceMsgs xl₁) s₁ t i e)
    {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t')
    (hlt : t < t') :
    logEntry? (s₂.servers q).log i = some e := by
  have hsplit {xla xlb : List (RaftAction P V)} {sa sb : RaftState P V}
      (hma : raftLts.MTr raftInitState xla sa)
      (hmab : raftLts.MTr raftInitState (xla ++ xlb) sb) :
      let sh₁ := xla.foldl shadowStep shadowInit
      let sh₂ := xlb.foldl shadowStep sh₁
      RaftInvariant sh₁ ∧ RaftInvariant sh₂ ∧ shadowLts.MTr sh₁ xlb sh₂ ∧
        sa.servers = sh₁.state.servers ∧ sb.servers = sh₂.state.servers ∧
        sh₁.state.msgs = raftTraceMsgs xla ∧ sh₂.state.msgs = raftTraceMsgs (xla ++ xlb) := by
    obtain ⟨sa', hma', hmb⟩ := hmab.split
    obtain rfl := LTS.Deterministic.eq_of_mTr hma hma'
    have h1 := mTr_sim_shadow hma shadowInit Finset.Subset.rfl rfl
    have hinv₁ := raftInvariant_of_mTr h1.mtr raftInvariant_init
    have h2 := mTr_sim_shadow hmb _ h1.msgs_sub h1.servers_eq
    have hst : (xlb.foldl shadowStep (xla.foldl shadowStep shadowInit)).state =
        (xla ++ xlb).foldl (raftStepCore false) raftInitState :=
      h2.state_eq.trans ((congrArg (xlb.foldl (raftStepCore false) ·) h1.state_eq).trans
        (List.foldl_append ..).symm)
    exact ⟨hinv₁, raftInvariant_of_mTr h2.mtr hinv₁, h2.mtr, h1.servers_eq, h2.servers_eq,
      congrArg RaftState.msgs h1.state_eq, congrArg RaftState.msgs hst⟩
  obtain ⟨sh, k, L₀, Lₜ, r, hinv, hik, hkL, hkt, he_i, ⟨s, rfl⟩, hLL,
      ⟨p, L', hel, hLL', hk1, hkL', hkt', Q, hQ, hrep⟩, hLq, hr_term⟩ :
      ∃ (sh : RaftShadow P V) (k : ℕ) (L₀ Lₜ r : List (LogEntry V)),
        RaftInvariant sh ∧ i ≤ k ∧ k ≤ L₀.length ∧ logTerm L₀ k = t ∧ logEntry? L₀ i = some e ∧
        L₀ <+: Lₜ ∧ sh.leaderLog t = some Lₜ ∧ TermCommitted sh t k ∧
        sh.leaderLog t' = some ((s₂.servers q).log ++ r) ∧ ∀ e' ∈ r, e'.term = t' := by
    rcases hord with ⟨xl, rfl⟩ | ⟨xl, rfl⟩
    · obtain ⟨hinv₁, hinv₂, hm2, hs₁, hs₂, hm₁, _⟩ := hsplit hmtr₁ hmtr₂
      obtain ⟨_, _, hL_mono, htc_mono⟩ := shadow_mTr_mono hm2 hinv₁
      obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
        termCommitted_of_committedAt hinv₁ hs₁ hm₁ hcomm
      obtain ⟨Lₜ, hLL₂, hpref⟩ := hL_mono t L₀ hLL₁
      exact ⟨_, k, L₀, Lₜ, [], hinv₂, hik, hkL, hkt, he_i, hpref, hLL₂, htc_mono t k htc₁,
        by simpa [hs₂] using (hs₂ ▸ hlead.2) ▸ hinv₂.term.leader_log (hs₂ ▸ hlead.1), by simp⟩
    · obtain ⟨hinv₂, hinv₁, hm3, hs₂, hs₁, _, hm₁⟩ := hsplit hmtr₂ hmtr₁
      obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
        termCommitted_of_committedAt hinv₁ hs₁ hm₁ hcomm
      have hLq₂ : (xl₂.foldl shadowStep shadowInit).leaderLog t' = some (s₂.servers q).log := by
        simpa [hs₂] using (hs₂ ▸ hlead.2) ▸ hinv₂.term.leader_log (hs₂ ▸ hlead.1)
      obtain ⟨r, hLq₁, hr_term⟩ := shadow_mTr_leaderLog_suffix hm3 hinv₂ hLq₂
      exact ⟨_, k, L₀, L₀, r, hinv₁, hik, hkL, hkt, he_i, List.prefix_refl _, hLL₁, htc₁,
        hLq₁, hr_term⟩
  obtain rfl := Option.some.inj (hLL'.symm.trans hLL)
  have hp := leaderCompleteness_of_inv hinv.term hinv.log hinv.repl hel hLL hk1 hkL' hkt' hQ hrep
    t' _ hlt hLq
  have hk_le : k ≤ (s₂.servers q).log.length := by_contra fun hlt_q => by
    have hlen : k ≤ (s₂.servers q).log.length + r.length := by simpa using hp.1
    have hr_idx : k - 1 - (s₂.servers q).log.length < r.length := by omega
    have hent : logEntry? ((s₂.servers q).log ++ r) k =
        some r[k - 1 - (s₂.servers q).log.length] := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [logEntry?_succ, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hr_idx]
    have ht_eq := (logTerm_eq_of_logEntry?_some hent).trans (hr_term _ (List.getElem_mem hr_idx))
    have ht_comm : logTerm ((s₂.servers q).log ++ r) k = t := by
      rw [← logTerm_take_of_le le_rfl, hp.2, logTerm_take_of_le le_rfl,
        logTerm_append_left hkL, hkt]
    omega
  rw [← logEntry?_append_left (le_trans hik hk_le), ← logEntry?_take_of_le hik, hp.2,
    logEntry?_take_of_le hik, logEntry?_append_left (le_trans hik hkL), he_i]

/-- **State Machine Safety** ([OngaroOusterhout2014], Figure 3, p. 309; §5.4.3, p. 313): in
the fixed-cluster, non-recovery Raft LTS, if server `p` has committed/applied entry `e₁` at
1-based index `i` in `s₁` (`AppliedAt`) and server `q` has committed/applied entry `e₂` at the same
index `i` in `s₂` along an execution `s₁ ⟶* s₂`, then `e₁ = e₂`. -/
theorem raft_stateMachineSafety {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : AppliedAt s₁ p i e₁) (h₂ : AppliedAt s₂ q i e₂) :
    e₁ = e₂ := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, htc_mono⟩ := two_state_shadows hr₁ hreach
  obtain ⟨hi1, hci1, hlog1⟩ := h₁
  obtain ⟨hi2, hci2, hlog2⟩ := h₂
  obtain ⟨t₁, k₁, L₁, _, htc₁, hik₁, hL₁, htk₁⟩ := hinv₁.commit.commit_source p i hi1 (hs₁ ▸ hci1)
  obtain ⟨t₂, k₂, L₂, _, htc₂, hik₂, hL₂, htk₂⟩ := hinv₂.commit.commit_source q i hi2 (hs₂ ▸ hci2)
  obtain ⟨L₁', hL₁', ⟨r, rfl⟩⟩ := hL_mono t₁ L₁ hL₁
  have ⟨_, L₀, _, hL₀, _, hkL₀, _, _⟩ := htc₁
  obtain rfl := Option.some.inj (hL₁.symm.trans hL₀)
  have he₁ : logEntry? (L₁ ++ r) i = some e₁ := by
    rw [logEntry?_append_left (le_trans hik₁ hkL₀), ← logEntry?_take_of_le le_rfl, ← htk₁,
      logEntry?_take_of_le le_rfl, ← hs₁, hlog1]
  have he₂ : logEntry? L₂ i = some e₂ := by
    rw [← logEntry?_take_of_le le_rfl, ← htk₂, logEntry?_take_of_le le_rfl, ← hs₂, hlog2]
  have hcmp : ∀ {ta tb ka La Lb}, ta < tb → i ≤ ka → TermCommitted sh₂ ta ka →
      sh₂.leaderLog ta = some La → sh₂.leaderLog tb = some Lb →
      logEntry? Lb i = logEntry? La i := by
    rintro ta tb ka La Lb hlt hika ⟨pa, La', hela, hLLa, hk1, hkLa, hkta, Qa, hQa, hrepa⟩ hLa hLb
    obtain rfl := Option.some.inj (hLLa.symm.trans hLa)
    have hp := leaderCompleteness_of_inv hinv₂.term hinv₂.log hinv₂.repl hela hLa hk1 hkLa hkta
      hQa hrepa tb Lb hlt hLb
    rw [← logEntry?_take_of_le hika, hp.2, logEntry?_take_of_le hika]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact Option.some.inj
      (he₁.symm.trans ((hcmp hlt hik₁ (htc_mono t₁ k₁ htc₁) hL₁' hL₂).symm.trans he₂))
  · exact Option.some.inj ((Option.some.inj (hL₁'.symm.trans hL₂) ▸ he₁).symm.trans he₂)
  · exact Option.some.inj (he₁.symm.trans ((hcmp hgt hik₂ htc₂ hL₂ hL₁').trans he₂))

end Cslib.Distributed.Raft
