/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs
import CslibFrontier.Computability.Distributed.Raft.Snapshot.Invariant

/-!
# Raft Safety Properties under Log Compaction, `InstallSnapshot`, and Crash-Recovery Restarts

Proves all five Raft safety properties (Figure 3, p. 309 of [OngaroOusterhout2014]) together with
snapshot-state execution fidelity and crash-restart replay equivalence for the extended Raft §7
log-compaction and `InstallSnapshot` LTS
(`CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs`),
keeping the ghost virtual full-log shadow simulation and invariant
(`CslibFrontier.Computability.Distributed.Raft.Snapshot.Invariant`) private.

## Main results

* `Cslib.Distributed.Raft.snap_snapshotState_eq_execLog`: every reachable server's persistent
  `snapshotState` and volatile `smState` match deterministic `spec.execLog` over its virtual full
  log prefixes, and `smState` equals replaying the uncompacted applied suffix from `snapshotState`.
* `Cslib.Distributed.Raft.snap_electionSafety`: **Election Safety** across any execution segment
  `s₁ ⟶* s₂` including log compaction, `InstallSnapshot`, and restarts.
* `Cslib.Distributed.Raft.snap_leaderAppendOnly`: **Leader Append-Only** modulo compaction:
  `snapshotIndex` and `compactedLastIndex` are monotone, the uncompacted suffix after the later
  `snapshotIndex` is a prefix of the later suffix log, and all uncompacted entries persist.
* `Cslib.Distributed.Raft.snap_logMatching`: **Log Matching** modulo compaction: matching term at
  a shared index `i ≥ max snapIdx₁ snapIdx₂` implies identical uncompacted entries and terms up
  through `i`, and identical `spec.execLogFrom snapshotState` through `i`.
* `Cslib.Distributed.Raft.snap_leaderCompleteness`: **Leader Completeness** across `xl₁ <+: xl₂ ∨
  xl₂ <+: xl₁`: any entry committed in term `t` along `xl₁` (`SnapCommittedInTrace`, including
  `InstallSnapshotReply` quorums) is incorporated in every higher-term leader `q`'s compacted state
  and virtual full log at `s₂`.
* `Cslib.Distributed.Raft.snap_stateMachineSafety`,
  `Cslib.Distributed.Raft.snap_smState_agree`: **State Machine Safety** (entry agreement on
  `SnapAppliedAt`, plus `Consensus.LogPrefixCompat` and exact `smState` / `spec.execOutputs`
  agreement across snapshots and restarts via `Consensus.stateMachineSafety_of_logPrefixCompat`).
* `Cslib.Distributed.Raft.snap_restart_replay_equiv`: **Snapshot-Restart Replay Equivalence**:
  after `.restart p`, replaying the persistent suffix up to the pre-crash `lastApplied` from
  `snapshotState` reproduces the pre-crash `smState`, and any continuation reaching the same
  `lastApplied` yields the identical `smState`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 2 (p. 308), Figure 3 (p. 309), §§5.2-5.5
  (pp. 309-313), §7 omission stub pointing to extended technical report `[29]` (p. 315)
* D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm (Extended
  Version)*, Technical Report, Stanford University, May 20, 2014, §7 (pp. 11-13, Figures 12-13)
* In-repo foundations (`Copyright (c) 2026 Samuel Schlesinger`, `Authors: Samuel Schlesinger`):
  `CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs`,
  `CslibFrontier.Computability.Distributed.Raft.Snapshot.Invariant`, and
  `CslibFrontier.Computability.Distributed.Consensus.SMR`
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

section Safety

variable {P State Cmd Output : Type*}
  [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
  {spec : Consensus.SMRSpec State Cmd Output}

/-! ### Snapshot state fidelity -/

/-- **Snapshot-State Execution Fidelity**: in every reachable state of `snapLts spec`, every server
`p` admits a virtual full log `fullLog` whose suffix from `snapshotIndex` is `(s.servers p).log`,
whose `snapshotTerm` equals `logTerm fullLog snapshotIndex`, whose `snapshotState` and `smState`
equal `spec.execLog` over the compacted and applied prefixes respectively, and whose volatile
`smState` equals replaying the uncompacted applied suffix from `snapshotState`. -/
theorem snap_snapshotState_eq_execLog {s : SnapState P State Cmd} (hr : SnapReachable spec s)
    (p : P) :
    ∃ fullLog : List (LogEntry Cmd),
      (s.servers p).snapshotIndex ≤ (s.servers p).lastApplied ∧
      (s.servers p).lastApplied ≤ (s.servers p).commitIndex ∧
      (s.servers p).commitIndex ≤ fullLog.length ∧
      fullLog.drop (s.servers p).snapshotIndex = (s.servers p).log ∧
      logTerm fullLog (s.servers p).snapshotIndex = (s.servers p).snapshotTerm ∧
      (s.servers p).snapshotState =
        spec.execLog ((fullLog.take (s.servers p).snapshotIndex).map LogEntry.cmd) ∧
      (s.servers p).smState =
        spec.execLog ((fullLog.take (s.servers p).lastApplied).map LogEntry.cmd) ∧
      (s.servers p).smState =
        spec.execLogFrom (s.servers p).snapshotState
          (((s.servers p).log.take ((s.servers p).lastApplied - (s.servers p).snapshotIndex)).map
            LogEntry.cmd) := by
  obtain ⟨sh, _, hinv, _, hs, _, _⟩ := two_state_snapShadows hr (LTS.CanReach.refl _ s)
  have hp := hinv.server_proj p
  refine ⟨sh.fullLog p, hs ▸ hp.snap_le_applied, hs ▸ hp.applied_le_commit,
    hs ▸ hp.commitIndex_eq ▸ hinv.raft_inv.commit.commit_le_len p,
    hs ▸ hp.log_eq_drop, hs ▸ hp.snapTerm_eq, hs ▸ hp.snapState_eq, hs ▸ hp.smState_eq, ?_⟩
  rw [hs, hp.smState_eq, hp.snapState_eq, ← hp.log_eq_drop, ← spec.execLog_append,
    ← List.map_append, ← List.take_add, Nat.add_sub_of_le hp.snap_le_applied]

/-! ### Election Safety, Leader Append-Only, and Log Matching -/

/-- **Election Safety** ([OngaroOusterhout2014], Figure 3, p. 309; Extended §7): at most one leader
can be elected in any given term `t` along any `snapLts spec` execution `s₁ ⟶* s₂` (including log
compaction, `InstallSnapshot`, and restarts). -/
theorem snap_electionSafety {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂)
    {p q : P} {t : ℕ}
    (hp : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hq : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t) :
    p = q := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hmono⟩ := two_state_snapShadows hr₁ hreach
  have hp₁ := hinv₁.server_proj p
  have hq₂ := hinv₂.server_proj q
  have hel₁ : sh₁.raft.elected t = some p :=
    (hp₁.currentTerm_eq.symm.trans (hs₁ ▸ hp.2)) ▸
      hinv₁.raft_inv.term.leader_elected (hp₁.role_eq.symm.trans (hs₁ ▸ hp.1))
  have hel₂ : sh₂.raft.elected t = some q :=
    (hq₂.currentTerm_eq.symm.trans (hs₂ ▸ hq.2)) ▸
      hinv₂.raft_inv.term.leader_elected (hq₂.role_eq.symm.trans (hs₂ ▸ hq.1))
  exact Option.some.inj ((hmono.elected_mono t p hel₁).symm.trans hel₂)

/-- **Leader Append-Only** ([OngaroOusterhout2014], Figure 3, p. 309; Extended §7): while server
`p` leads in term `t` across `s₁ ⟶* s₂`, it never overwrites or deletes entries; its
`snapshotIndex` and `compactedLastIndex` are monotone, its uncompacted suffix beyond the later
`snapshotIndex` is a prefix of its later suffix log, and every entry still uncompacted at `s₂` is
preserved verbatim. -/
theorem snap_leaderAppendOnly {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂)
    {p : P} {t : ℕ}
    (hlead₁ : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hlead₂ : (s₂.servers p).role = .leader ∧ (s₂.servers p).currentTerm = t) :
    (s₁.servers p).snapshotIndex ≤ (s₂.servers p).snapshotIndex ∧
      compactedLastIndex (s₁.servers p).snapshotIndex (s₁.servers p).log ≤
        compactedLastIndex (s₂.servers p).snapshotIndex (s₂.servers p).log ∧
      (s₁.servers p).log.drop ((s₂.servers p).snapshotIndex - (s₁.servers p).snapshotIndex) <+:
        (s₂.servers p).log ∧
      ∀ i e, (s₂.servers p).snapshotIndex < i →
        compactedLogEntry? (s₁.servers p).snapshotIndex (s₁.servers p).log i = some e →
        compactedLogEntry? (s₂.servers p).snapshotIndex (s₂.servers p).log i = some e := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hmono⟩ := two_state_snapShadows hr₁ hreach
  rw [hs₁] at hlead₁ ⊢
  rw [hs₂] at hlead₂ ⊢
  have hp₁ := hinv₁.server_proj p
  have hp₂ := hinv₂.server_proj p
  have hsnap_le := hmono.snapshotIndex_le p
  have hL₁ : sh₁.raft.leaderLog t = some (sh₁.raft.state.servers p).log :=
    (hp₁.currentTerm_eq.symm.trans hlead₁.2) ▸
      hinv₁.raft_inv.term.leader_log (hp₁.role_eq.symm.trans hlead₁.1)
  have hL₂ : sh₂.raft.leaderLog t = some (sh₂.raft.state.servers p).log :=
    (hp₂.currentTerm_eq.symm.trans hlead₂.2) ▸
      hinv₂.raft_inv.term.leader_log (hp₂.role_eq.symm.trans hlead₂.1)
  obtain ⟨L', hL', ⟨suf, hsuf⟩⟩ := hmono.leaderLog_mono t _ hL₁
  obtain rfl : L' = (sh₂.raft.state.servers p).log := Option.some.inj (hL'.symm.trans hL₂)
  have hlen₁ : (sh₁.state.servers p).snapshotIndex ≤ (sh₁.raft.state.servers p).log.length :=
    le_trans hp₁.snap_le_applied (le_trans hp₁.applied_le_commit
      (hp₁.commitIndex_eq ▸ hinv₁.raft_inv.commit.commit_le_len p))
  have hlen₂ : (sh₂.state.servers p).snapshotIndex ≤ (sh₂.raft.state.servers p).log.length :=
    le_trans hp₂.snap_le_applied (le_trans hp₂.applied_le_commit
      (hp₂.commitIndex_eq ▸ hinv₂.raft_inv.commit.commit_le_len p))
  refine ⟨hsnap_le, ?_, ?_, ?_⟩
  · rw [← hp₁.log_eq_drop, ← hp₂.log_eq_drop, compactedLastIndex_drop hlen₁,
      compactedLastIndex_drop hlen₂, ← hsuf, List.length_append]
    exact Nat.le_add_right _ _
  · rw [← hp₁.log_eq_drop, ← hp₂.log_eq_drop, List.drop_drop, Nat.add_sub_of_le hsnap_le, ← hsuf]
    by_cases hle : (sh₂.state.servers p).snapshotIndex ≤ (sh₁.raft.state.servers p).log.length
    · rw [List.drop_append_of_le_length hle]
      exact List.prefix_append _ _
    · rw [List.drop_eq_nil_of_le (le_of_not_ge hle)]
      exact List.nil_prefix
  · intro i e hgt he₁
    have hgt₁ := lt_of_le_of_lt hsnap_le hgt
    rw [← hp₁.log_eq_drop, compactedLogEntry?_drop hgt₁] at he₁
    rw [← hp₂.log_eq_drop, compactedLogEntry?_drop hgt, ← hsuf,
      logEntry?_append_left (logEntry?_some_le he₁), he₁]

/-- **Log Matching** ([OngaroOusterhout2014], Figure 3, p. 309; Extended §7): if two servers along
`s₁ ⟶* s₂` agree on `compactedLogTerm` at a shared index `i ≥ max snapIdx₁ snapIdx₂` within both
compacted logs, then they agree on every uncompacted entry and every `compactedLogTerm` between
`max snapIdx₁ snapIdx₂` and `i`, and replaying from their respective `snapshotState`s through `i`
produces the exact same state-machine state. -/
theorem snap_logMatching {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂)
    {p q : P} {i : ℕ}
    (hge : max (s₁.servers p).snapshotIndex (s₂.servers q).snapshotIndex ≤ i)
    (hi₁ : i ≤ compactedLastIndex (s₁.servers p).snapshotIndex (s₁.servers p).log)
    (hi₂ : i ≤ compactedLastIndex (s₂.servers q).snapshotIndex (s₂.servers q).log)
    (hterm : compactedLogTerm (s₁.servers p).snapshotIndex (s₁.servers p).snapshotTerm
        (s₁.servers p).log i =
      compactedLogTerm (s₂.servers q).snapshotIndex (s₂.servers q).snapshotTerm
        (s₂.servers q).log i) :
    (∀ j, max (s₁.servers p).snapshotIndex (s₂.servers q).snapshotIndex < j → j ≤ i →
        compactedLogEntry? (s₁.servers p).snapshotIndex (s₁.servers p).log j =
          compactedLogEntry? (s₂.servers q).snapshotIndex (s₂.servers q).log j) ∧
      (∀ j, max (s₁.servers p).snapshotIndex (s₂.servers q).snapshotIndex ≤ j → j ≤ i →
        compactedLogTerm (s₁.servers p).snapshotIndex (s₁.servers p).snapshotTerm
            (s₁.servers p).log j =
          compactedLogTerm (s₂.servers q).snapshotIndex (s₂.servers q).snapshotTerm
            (s₂.servers q).log j) ∧
      spec.execLogFrom (s₁.servers p).snapshotState
          (((s₁.servers p).log.take (i - (s₁.servers p).snapshotIndex)).map LogEntry.cmd) =
        spec.execLogFrom (s₂.servers q).snapshotState
          (((s₂.servers q).log.take (i - (s₂.servers q).snapshotIndex)).map LogEntry.cmd) := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hmono⟩ := two_state_snapShadows hr₁ hreach
  rw [hs₁] at hge hi₁ hterm ⊢
  rw [hs₂] at hge hi₂ hterm ⊢
  have hp₁ := hinv₁.server_proj p
  have hq₂ := hinv₂.server_proj q
  have hge₁ : (sh₁.state.servers p).snapshotIndex ≤ i := le_trans (le_max_left _ _) hge
  have hge₂ : (sh₂.state.servers q).snapshotIndex ≤ i := le_trans (le_max_right _ _) hge
  have hlen₁ : (sh₁.state.servers p).snapshotIndex ≤ (sh₁.raft.state.servers p).log.length :=
    le_trans hp₁.snap_le_applied (le_trans hp₁.applied_le_commit
      (hp₁.commitIndex_eq ▸ hinv₁.raft_inv.commit.commit_le_len p))
  have hlen₂ : (sh₂.state.servers q).snapshotIndex ≤ (sh₂.raft.state.servers q).log.length :=
    le_trans hq₂.snap_le_applied (le_trans hq₂.applied_le_commit
      (hq₂.commitIndex_eq ▸ hinv₂.raft_inv.commit.commit_le_len q))
  rw [← hp₁.log_eq_drop, compactedLastIndex_drop hlen₁] at hi₁
  rw [← hq₂.log_eq_drop, compactedLastIndex_drop hlen₂] at hi₂
  rw [← hp₁.log_eq_drop, ← hp₁.snapTerm_eq, compactedLogTerm_drop hge₁,
    ← hq₂.log_eq_drop, ← hq₂.snapTerm_eq, compactedLogTerm_drop hge₂] at hterm
  have htk : (sh₁.raft.state.servers p).log.take i = (sh₂.raft.state.servers q).log.take i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rfl
    · obtain ⟨e₁, he₁⟩ := logEntry?_isSome_of_bounds hpos hi₁
      obtain ⟨e₂, he₂⟩ := logEntry?_isSome_of_bounds hpos hi₂
      exact ((hinv₁.raft_inv.log.server_goodLog p).1.mono_leaderLog
        hmono.leaderLog_mono).logMatching (hinv₂.raft_inv.log.server_goodLog q).1 he₁ he₂
        ((logTerm_eq_of_logEntry?_some he₁).symm.trans
          (hterm.trans (logTerm_eq_of_logEntry?_some he₂)))
  refine ⟨fun j hgt hji => ?_, fun j hgj hji => ?_, ?_⟩
  · rw [← hp₁.log_eq_drop, compactedLogEntry?_drop (lt_of_le_of_lt (le_max_left _ _) hgt),
      ← hq₂.log_eq_drop, compactedLogEntry?_drop (lt_of_le_of_lt (le_max_right _ _) hgt),
      ← logEntry?_take_of_le hji, htk, logEntry?_take_of_le hji]
  · rw [← hp₁.log_eq_drop, ← hp₁.snapTerm_eq,
      compactedLogTerm_drop (le_trans (le_max_left _ _) hgj),
      ← hq₂.log_eq_drop, ← hq₂.snapTerm_eq,
      compactedLogTerm_drop (le_trans (le_max_right _ _) hgj),
      ← logTerm_take_of_le hji, htk, logTerm_take_of_le hji]
  · rw [hp₁.snapState_eq, ← hp₁.log_eq_drop, ← spec.execLog_append, ← List.map_append,
      ← List.take_add, Nat.add_sub_of_le hge₁, htk, hq₂.snapState_eq, ← hq₂.log_eq_drop,
      ← spec.execLog_append, ← List.map_append, ← List.take_add, Nat.add_sub_of_le hge₂]

/-! ### Leader Completeness -/

private lemma split_sim_snapShadow {xla xlb : List (SnapAction P State Cmd)}
    {sa sb : SnapState P State Cmd}
    (hma : (snapLts spec).MTr (snapInitState spec) xla sa)
    (hmab : (snapLts spec).MTr (snapInitState spec) (xla ++ xlb) sb) :
    let sh₁ := xla.foldl (snapShadowStep spec) (snapShadowInit spec)
    let sh₂ := xlb.foldl (snapShadowStep spec) sh₁
    SnapInvariant spec sh₁ ∧ SnapInvariant spec sh₂ ∧ (snapShadowLts spec).MTr sh₁ xlb sh₂ ∧
      sa.servers = sh₁.state.servers ∧ sb.servers = sh₂.state.servers ∧
      sh₂.state.msgs = snapTraceMsgs spec (xla ++ xlb) := by
  obtain ⟨sa', hma', hmb⟩ := hmab.split
  obtain rfl := LTS.Deterministic.eq_of_mTr hma hma'
  have h1 := snapMTr_sim_shadow hma (snapShadowInit spec) Finset.Subset.rfl rfl
  have hinv₁ := snapInvariant_of_mTr h1.mtr (snapInvariant_init spec)
  have h2 := snapMTr_sim_shadow hmb _ h1.msgs_sub h1.servers_eq
  have hst : (xlb.foldl (snapShadowStep spec)
        (xla.foldl (snapShadowStep spec) (snapShadowInit spec))).state =
      (xla ++ xlb).foldl (snapStepCore spec false) (snapInitState spec) :=
    h2.state_eq.trans ((congrArg (xlb.foldl (snapStepCore spec false) ·) h1.state_eq).trans
      (List.foldl_append ..).symm)
  exact ⟨hinv₁, snapInvariant_of_mTr h2.mtr hinv₁, h2.mtr, h1.servers_eq, h2.servers_eq,
    congrArg SnapState.msgs hst⟩

private lemma termCommitted_of_snapCommittedInTrace {xl : List (SnapAction P State Cmd)}
    {s : SnapState P State Cmd} (hmtr : (snapLts spec).MTr (snapInitState spec) xl s)
    {t i : ℕ} {e : LogEntry Cmd} (hcomm : SnapCommittedInTrace spec xl t i e) :
    let sh := xl.foldl (snapShadowStep spec) (snapShadowInit spec)
    ∃ k L, i ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧ logEntry? L i = some e ∧
      sh.raft.leaderLog t = some L ∧ TermCommitted sh.raft t k := by
  obtain ⟨xl₀, s₀, ⟨xlr, rfl⟩, hmtr₀, L, hL_role, hL_term, k, hik, hkL, hkt, ⟨Q, hQ, hrep⟩,
    he_i⟩ := hcomm
  obtain ⟨hinv₀, hinv₁, hmr, hs₀, _, hmsgs⟩ := split_sim_snapShadow hmtr₀ hmtr
  have hmono := snapShadow_mTr_mono hmr hinv₀
  rw [hs₀] at hL_role hL_term hkL hkt he_i
  set sh₀ := xl₀.foldl (snapShadowStep spec) (snapShadowInit spec)
  have hp₀ := hinv₀.server_proj L
  have hsnap_len : (sh₀.state.servers L).snapshotIndex ≤ (sh₀.raft.state.servers L).log.length :=
    le_trans hp₀.snap_le_applied (le_trans hp₀.applied_le_commit
      (hp₀.commitIndex_eq ▸ hinv₀.raft_inv.commit.commit_le_len L))
  have hi_gt : (sh₀.state.servers L).snapshotIndex < i := by
    by_contra hle
    simp [compactedLogEntry?, hle] at he_i
  rw [← hp₀.log_eq_drop, compactedLastIndex_drop hsnap_len] at hkL
  rw [← hp₀.log_eq_drop, ← hp₀.snapTerm_eq, compactedLogTerm_drop (le_trans (le_of_lt hi_gt) hik)]
    at hkt
  rw [← hp₀.log_eq_drop, compactedLogEntry?_drop hi_gt] at he_i
  have hel₁ := hmono.elected_mono t L ((hp₀.currentTerm_eq.symm.trans hL_term) ▸
    hinv₀.raft_inv.term.leader_elected (hp₀.role_eq.symm.trans hL_role))
  obtain ⟨L₁, hLL₁, ⟨suf, hsuf⟩⟩ := hmono.leaderLog_mono t _
    ((hp₀.currentTerm_eq.symm.trans hL_term) ▸
      hinv₀.raft_inv.term.leader_log (hp₀.role_eq.symm.trans hL_role))
  have hkL₁ : k ≤ L₁.length := by
    rw [← hsuf, List.length_append]
    omega
  have hkt₁ : logTerm L₁ k = t := by rw [← hsuf, logTerm_append_left hkL, hkt]
  have he₁ : logEntry? L₁ i = some e := by
    rw [← hsuf, logEntry?_append_left (le_trans hik hkL), he_i]
  rw [List.foldl_append]
  refine ⟨k, L₁, hik, hkL₁, hkt₁, he₁, hLL₁, L, L₁, hel₁, hLL₁,
    le_trans (logEntry?_some_pos he_i) hik, hkL₁, hkt₁, Q, hQ, fun v hv => ?_⟩
  rcases hrep v hv with rfl | ⟨m, hm, hmem⟩ | ⟨m, hm, hmem⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, hm, hinv₁.msg_proj (.appendEntriesReply t v L true m) (hmsgs.symm ▸ hmem)⟩
  · exact Or.inr ⟨m, hm, hinv₁.msg_proj (.installSnapshotReply t v L true m) (hmsgs.symm ▸ hmem)⟩

private lemma snapLeaderCompleteness_common {xl₁ xl₂ : List (SnapAction P State Cmd)}
    {s₁ s₂ : SnapState P State Cmd}
    (hmtr₁ : (snapLts spec).MTr (snapInitState spec) xl₁ s₁)
    (hmtr₂ : (snapLts spec).MTr (snapInitState spec) xl₂ s₂)
    (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁) {t t' i : ℕ} {e : LogEntry Cmd}
    (hcomm : SnapCommittedInTrace spec xl₁ t i e) {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t') :
    ∃ (sh : SnapShadow P State Cmd) (k : ℕ) (L₀ Lₜ Lq r : List (LogEntry Cmd)),
      SnapInvariant spec sh ∧
      Lq.drop (s₂.servers q).snapshotIndex = (s₂.servers q).log ∧
      logTerm Lq (s₂.servers q).snapshotIndex = (s₂.servers q).snapshotTerm ∧
      (s₂.servers q).snapshotState =
        spec.execLog ((Lq.take (s₂.servers q).snapshotIndex).map LogEntry.cmd) ∧
      (s₂.servers q).snapshotIndex ≤ Lq.length ∧
      i ≤ k ∧ k ≤ L₀.length ∧ logTerm L₀ k = t ∧ logEntry? L₀ i = some e ∧
      L₀ <+: Lₜ ∧ sh.raft.leaderLog t = some Lₜ ∧ TermCommitted sh.raft t k ∧
      sh.raft.leaderLog t' = some (Lq ++ r) ∧ ∀ e' ∈ r, e'.term = t' := by
  rcases hord with ⟨xl, rfl⟩ | ⟨xl, rfl⟩
  · obtain ⟨hinv₁, hinv₂, hm2, _, hs₂, _⟩ := split_sim_snapShadow hmtr₁ hmtr₂
    have hmono := snapShadow_mTr_mono hm2 hinv₁
    obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
      termCommitted_of_snapCommittedInTrace hmtr₁ hcomm
    obtain ⟨Lₜ, hLL₂, hpref⟩ := hmono.leaderLog_mono t L₀ hLL₁
    have hq₂ := hinv₂.server_proj q
    have hlen₂ : (s₂.servers q).snapshotIndex ≤
        ((xl.foldl (snapShadowStep spec) (xl₁.foldl (snapShadowStep spec)
          (snapShadowInit spec))).raft.state.servers q).log.length :=
      le_trans (hs₂ ▸ hq₂.snap_le_applied) (le_trans (hs₂ ▸ hq₂.applied_le_commit)
        (hs₂ ▸ hq₂.commitIndex_eq ▸ hinv₂.raft_inv.commit.commit_le_len q))
    refine ⟨_, k, L₀, Lₜ, _, [], hinv₂, hs₂ ▸ hq₂.log_eq_drop, hs₂ ▸ hq₂.snapTerm_eq,
      hs₂ ▸ hq₂.snapState_eq, hlen₂, hik, hkL, hkt, he_i, hpref, hLL₂,
      hmono.termCommitted_mono t k htc₁, ?_, by simp⟩
    simpa [List.append_nil] using (hq₂.currentTerm_eq.symm.trans (hs₂ ▸ hlead.2)) ▸
      hinv₂.raft_inv.term.leader_log (hq₂.role_eq.symm.trans (hs₂ ▸ hlead.1))
  · obtain ⟨hinv₂, hinv₁, hm3, hs₂, _, _⟩ := split_sim_snapShadow hmtr₂ hmtr₁
    obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ := by
      simpa only [List.foldl_append] using termCommitted_of_snapCommittedInTrace hmtr₁ hcomm
    have hq₂ := hinv₂.server_proj q
    have hLq₂ : (xl₂.foldl (snapShadowStep spec) (snapShadowInit spec)).raft.leaderLog t' =
        some ((xl₂.foldl (snapShadowStep spec) (snapShadowInit spec)).raft.state.servers q).log :=
      (hq₂.currentTerm_eq.symm.trans (hs₂ ▸ hlead.2)) ▸
        hinv₂.raft_inv.term.leader_log (hq₂.role_eq.symm.trans (hs₂ ▸ hlead.1))
    obtain ⟨r, hLq₁, hr_term⟩ := snapShadow_mTr_leaderLog_suffix hm3 hinv₂ hLq₂
    have hlen₂ : (s₂.servers q).snapshotIndex ≤
        ((xl₂.foldl (snapShadowStep spec) (snapShadowInit spec)).raft.state.servers q).log.length :=
      le_trans (hs₂ ▸ hq₂.snap_le_applied) (le_trans (hs₂ ▸ hq₂.applied_le_commit)
        (hs₂ ▸ hq₂.commitIndex_eq ▸ hinv₂.raft_inv.commit.commit_le_len q))
    exact ⟨_, k, L₀, L₀, _, r, hinv₁, hs₂ ▸ hq₂.log_eq_drop, hs₂ ▸ hq₂.snapTerm_eq,
      hs₂ ▸ hq₂.snapState_eq, hlen₂, hik, hkL, hkt, he_i, List.prefix_refl _, hLL₁, htc₁,
      hLq₁, hr_term⟩

/-- **Leader Completeness** ([OngaroOusterhout2014], Figure 3, p. 309; Extended §7): for any two
states `s₁, s₂` on a common execution (`xl₁ <+: xl₂ ∨ xl₂ <+: xl₁`), if entry `e` at 1-based
virtual index `i` is committed in term `t` along `xl₁` (`SnapCommittedInTrace`), then every leader
`q` in every strictly higher term `t' > t` at `s₂` incorporates `e` at index `i`:
* `i ≤ compactedLastIndex (s₂.servers q).snapshotIndex (s₂.servers q).log`,
* if `(s₂.servers q).snapshotIndex < i`, then `compactedLogEntry? ... i = some e`,
* if `i = (s₂.servers q).snapshotIndex`, then `(s₂.servers q).snapshotTerm = e.term`, and
* `q`'s virtual full log `fullLog` agrees with `q`'s compacted suffix and `snapshotState` and has
  `logEntry? fullLog i = some e`. -/
theorem snap_leaderCompleteness {xl₁ xl₂ : List (SnapAction P State Cmd)}
    {s₁ s₂ : SnapState P State Cmd}
    (hmtr₁ : (snapLts spec).MTr (snapInitState spec) xl₁ s₁)
    (hmtr₂ : (snapLts spec).MTr (snapInitState spec) xl₂ s₂)
    (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁)
    {t t' i : ℕ} {e : LogEntry Cmd}
    (hcomm : SnapCommittedInTrace spec xl₁ t i e)
    {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t')
    (hlt : t < t') :
    i ≤ compactedLastIndex (s₂.servers q).snapshotIndex (s₂.servers q).log ∧
      ((s₂.servers q).snapshotIndex < i →
        compactedLogEntry? (s₂.servers q).snapshotIndex (s₂.servers q).log i = some e) ∧
      (i = (s₂.servers q).snapshotIndex → (s₂.servers q).snapshotTerm = e.term) ∧
      ∃ fullLog : List (LogEntry Cmd),
        fullLog.drop (s₂.servers q).snapshotIndex = (s₂.servers q).log ∧
        (s₂.servers q).snapshotState =
          spec.execLog ((fullLog.take (s₂.servers q).snapshotIndex).map LogEntry.cmd) ∧
        logEntry? fullLog i = some e := by
  obtain ⟨sh, k, L₀, Lₜ, Lq, r, hinv, hdrop, hsnapT, hsnapS, hlen_q, hik, hkL, hkt, he_i,
    ⟨s, rfl⟩, hLL, ⟨p, L', hel, hLL', hk1, hkL', hkt', Q, hQ, hrep⟩, hLq, hr_term⟩ :=
    snapLeaderCompleteness_common hmtr₁ hmtr₂ hord hcomm hlead
  obtain rfl := Option.some.inj (hLL'.symm.trans hLL)
  have hp := leaderCompleteness_of_inv hinv.raft_inv.term hinv.raft_inv.log hinv.raft_inv.repl
    hel hLL hk1 hkL' hkt' hQ hrep t' _ hlt hLq
  have hk_le : k ≤ Lq.length := by_contra fun hlt_q => by
    have hlen : k ≤ Lq.length + r.length := by simpa using hp.1
    have hr_idx : k - 1 - Lq.length < r.length := by omega
    have hent : logEntry? (Lq ++ r) k = some r[k - 1 - Lq.length] := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [logEntry?_succ, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hr_idx]
    have ht_eq := (logTerm_eq_of_logEntry?_some hent).trans (hr_term _ (List.getElem_mem hr_idx))
    have ht_comm : logTerm (Lq ++ r) k = t := by
      rw [← logTerm_take_of_le le_rfl, hp.2, logTerm_take_of_le le_rfl,
        logTerm_append_left hkL, hkt]
    omega
  have hLq_i : logEntry? Lq i = some e := by
    rw [← logEntry?_append_left (le_trans hik hk_le), ← logEntry?_take_of_le hik, hp.2,
      logEntry?_take_of_le hik, logEntry?_append_left (le_trans hik hkL), he_i]
  refine ⟨?_, fun hgt => ?_, fun heq => ?_, Lq, hdrop, hsnapS, hLq_i⟩
  · rw [← hdrop, compactedLastIndex_drop hlen_q]
    exact le_trans hik hk_le
  · rw [← hdrop, compactedLogEntry?_drop hgt, hLq_i]
  · rw [← hsnapT, ← heq, logTerm_eq_of_logEntry?_some hLq_i]

/-! ### State Machine Safety and Snapshot-Restart Replay Equivalence -/

omit [DecidableEq P] [DecidableEq State] [DecidableEq Cmd] in
private lemma snap_virtual_committed_entry_eq {sh₁ sh₂ : SnapShadow P State Cmd}
    (hinv₁ : SnapInvariant spec sh₁) (hinv₂ : SnapInvariant spec sh₂)
    (hmono : SnapShadowMono sh₁ sh₂) {p q : P} {i : ℕ}
    (hi1 : 1 ≤ i) (hci1 : i ≤ (sh₁.raft.state.servers p).commitIndex)
    (hci2 : i ≤ (sh₂.raft.state.servers q).commitIndex) :
    logEntry? (sh₁.raft.state.servers p).log i = logEntry? (sh₂.raft.state.servers q).log i := by
  obtain ⟨t₁, k₁, L₁, _, htc₁, hik₁, hL₁, htk₁⟩ := hinv₁.raft_inv.commit.commit_source p i hi1 hci1
  obtain ⟨t₂, k₂, L₂, _, htc₂, hik₂, hL₂, htk₂⟩ := hinv₂.raft_inv.commit.commit_source q i hi1 hci2
  obtain ⟨L₁', hL₁', ⟨r, rfl⟩⟩ := hmono.leaderLog_mono t₁ L₁ hL₁
  have ⟨_, L₀, _, hL₀, _, hkL₀, _, _⟩ := htc₁
  obtain rfl := Option.some.inj (hL₁.symm.trans hL₀)
  have he₁ : logEntry? (sh₁.raft.state.servers p).log i = logEntry? (L₁ ++ r) i := by
    rw [logEntry?_append_left (le_trans hik₁ hkL₀), ← logEntry?_take_of_le le_rfl, htk₁,
      logEntry?_take_of_le le_rfl]
  have he₂ : logEntry? (sh₂.raft.state.servers q).log i = logEntry? L₂ i := by
    rw [← logEntry?_take_of_le le_rfl, htk₂, logEntry?_take_of_le le_rfl]
  have hcmp : ∀ {ta tb ka La Lb}, ta < tb → i ≤ ka → TermCommitted sh₂.raft ta ka →
      sh₂.raft.leaderLog ta = some La → sh₂.raft.leaderLog tb = some Lb →
      logEntry? Lb i = logEntry? La i := by
    rintro ta tb ka La Lb hlt hika ⟨pa, La', hela, hLLa, hk1, hkLa, hkta, Qa, hQa, hrepa⟩ hLa hLb
    obtain rfl := Option.some.inj (hLLa.symm.trans hLa)
    have hp := leaderCompleteness_of_inv hinv₂.raft_inv.term hinv₂.raft_inv.log hinv₂.raft_inv.repl
      hela hLa hk1 hkLa hkta hQa hrepa tb Lb hlt hLb
    rw [← logEntry?_take_of_le hika, hp.2, logEntry?_take_of_le hika]
  rw [he₁, he₂]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact (hcmp hlt hik₁ (hmono.termCommitted_mono t₁ k₁ htc₁) hL₁' hL₂).symm
  · exact congrArg (logEntry? · i) (Option.some.inj (hL₁'.symm.trans hL₂))
  · exact hcmp hgt hik₂ htc₂ hL₂ hL₁'

/-- **State Machine Safety** ([OngaroOusterhout2014], Figure 3, p. 309; Extended §7): if server
`p` has applied entry `e₁` at uncompacted virtual index `i` in `s₁` (`SnapAppliedAt`) and server
`q` has applied entry `e₂` at the same virtual index `i` in `s₂` along `s₁ ⟶* s₂` (including
snapshots, `InstallSnapshot`, and restarts), then `e₁ = e₂`. -/
theorem snap_stateMachineSafety {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry Cmd}
    (h₁ : SnapAppliedAt s₁ p i e₁) (h₂ : SnapAppliedAt s₂ q i e₂) :
    e₁ = e₂ := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hmono⟩ := two_state_snapShadows hr₁ hreach
  obtain ⟨hi1, happ1, hlog1⟩ := h₁
  obtain ⟨_, happ2, hlog2⟩ := h₂
  have hp₁ := hinv₁.server_proj p
  have hq₂ := hinv₂.server_proj q
  have hgt₁ : (sh₁.state.servers p).snapshotIndex < i := by
    by_contra hle
    rw [hs₁] at hlog1
    simp [compactedLogEntry?, hle] at hlog1
  have hgt₂ : (sh₂.state.servers q).snapshotIndex < i := by
    by_contra hle
    rw [hs₂] at hlog2
    simp [compactedLogEntry?, hle] at hlog2
  have heq := snap_virtual_committed_entry_eq hinv₁ hinv₂ hmono hi1
    (hp₁.commitIndex_eq ▸ le_trans (hs₁ ▸ happ1) hp₁.applied_le_commit)
    (hq₂.commitIndex_eq ▸ le_trans (hs₂ ▸ happ2) hq₂.applied_le_commit)
  rw [← compactedLogEntry?_drop hgt₁, hp₁.log_eq_drop, ← hs₁, hlog1,
    ← compactedLogEntry?_drop hgt₂, hq₂.log_eq_drop, ← hs₂, hlog2] at heq
  exact Option.some.inj heq

/-- **Full State-Machine Agreement via `Consensus.SMR`**: along any execution `s₁ ⟶* s₂` (including
snapshots, `InstallSnapshot`, and restarts), servers `p` at `s₁` and `q` at `s₂` have
prefix-compatible applied command histories (`Consensus.LogPrefixCompat`), matching `execOutputs`
on their shared prefix (via `Consensus.stateMachineSafety_of_logPrefixCompat`), and identical
`smState` whenever `(s₁.servers p).lastApplied = (s₂.servers q).lastApplied`. -/
theorem snap_smState_agree {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂)
    (p q : P) :
    (∃ cmds₁ cmds₂ : List Cmd,
        Consensus.LogPrefixCompat cmds₁ cmds₂ ∧
        cmds₁.length = (s₁.servers p).lastApplied ∧
        cmds₂.length = (s₂.servers q).lastApplied ∧
        (s₁.servers p).smState = spec.execLog cmds₁ ∧
        (s₂.servers q).smState = spec.execLog cmds₂ ∧
        (spec.execOutputs cmds₁).take (min cmds₁.length cmds₂.length) =
          (spec.execOutputs cmds₂).take (min cmds₁.length cmds₂.length)) ∧
      ((s₁.servers p).lastApplied = (s₂.servers q).lastApplied →
        (s₁.servers p).smState = (s₂.servers q).smState) := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, hmono⟩ := two_state_snapShadows hr₁ hreach
  have hp₁ := hinv₁.server_proj p
  have hq₂ := hinv₂.server_proj q
  set n₁ := (sh₁.state.servers p).lastApplied
  set n₂ := (sh₂.state.servers q).lastApplied
  set cmds₁ := ((sh₁.raft.state.servers p).log.take n₁).map LogEntry.cmd
  set cmds₂ := ((sh₂.raft.state.servers q).log.take n₂).map LogEntry.cmd
  have hlen₁ : cmds₁.length = n₁ := by
    simp only [cmds₁, List.length_map, List.length_take]
    exact Nat.min_eq_left (le_trans hp₁.applied_le_commit
      (hp₁.commitIndex_eq ▸ hinv₁.raft_inv.commit.commit_le_len p))
  have hlen₂ : cmds₂.length = n₂ := by
    simp only [cmds₂, List.length_map, List.length_take]
    exact Nat.min_eq_left (le_trans hq₂.applied_le_commit
      (hq₂.commitIndex_eq ▸ hinv₂.raft_inv.commit.commit_le_len q))
  have hcompat : Consensus.LogPrefixCompat cmds₁ cmds₂ := by
    rw [Consensus.logPrefixCompat_iff_getElem]
    intro k hk₁ hk₂
    have hk₁' : k < n₁ := hlen₁ ▸ hk₁
    have hk₂' : k < n₂ := hlen₂ ▸ hk₂
    have heq := snap_virtual_committed_entry_eq hinv₁ hinv₂ hmono (Nat.succ_pos k)
      (hp₁.commitIndex_eq ▸ le_trans (Nat.succ_le_of_lt hk₁') hp₁.applied_le_commit)
      (hq₂.commitIndex_eq ▸ le_trans (Nat.succ_le_of_lt hk₂') hq₂.applied_le_commit)
    simp only [logEntry?_succ] at heq
    have h1 := Option.some.inj (show some cmds₁[k] = some cmds₂[k] by
      rw [← List.getElem?_eq_getElem hk₁, ← List.getElem?_eq_getElem hk₂]
      simp only [cmds₁, cmds₂, List.getElem?_map, List.getElem?_take, hk₁', hk₂', ↓reduceIte, heq])
    exact h1
  have hout : (spec.execOutputs cmds₁).take (min cmds₁.length cmds₂.length) =
      (spec.execOutputs cmds₂).take (min cmds₁.length cmds₂.length) := by
    rcases le_total cmds₁.length cmds₂.length with hle | hle
    · rw [Nat.min_eq_left hle, List.take_of_length_le (by simp), spec.execOutputs_take,
        (Consensus.stateMachineSafety_of_logPrefixCompat spec hcompat hle).2]
    · rw [Nat.min_eq_right hle, spec.execOutputs_take, spec.execOutputs_take, List.take_length,
        (Consensus.stateMachineSafety_of_logPrefixCompat spec hcompat.symm hle).2]
  refine ⟨⟨cmds₁, cmds₂, hcompat, hs₁ ▸ hlen₁, hs₂ ▸ hlen₂, hs₁ ▸ hp₁.smState_eq,
    hs₂ ▸ hq₂.smState_eq, hout⟩, fun hne => ?_⟩
  have hlen_eq : cmds₁.length = cmds₂.length := by
    rw [hlen₁, hlen₂]
    dsimp only [n₁, n₂]
    rw [← hs₁, ← hs₂, hne]
  have hcmds_eq : cmds₁ = cmds₂ := by
    rcases hcompat with ⟨r, hr⟩ | ⟨r, hr⟩
    · have : r = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hr
        simp only [List.length_append, hlen_eq] at this
        omega)
      simpa [this] using hr
    · have : r = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hr
        simp only [List.length_append, hlen_eq] at this
        omega)
      simpa [this] using hr.symm
  rw [hs₁, hs₂, hp₁.smState_eq, hq₂.smState_eq]
  exact congrArg spec.execLog hcmds_eq

/-- **Snapshot-Restart Replay Equivalence**: when server `p` crashes and restarts from a reachable
state `s₁` to `s_r := snapStep spec s₁ (.restart p)`:
1. its persistent snapshot and uncompacted suffix survive (`snapshotIndex`, `snapshotTerm`,
   `snapshotState`, `log`), while volatile `commitIndex` / `lastApplied` reset to `snapshotIndex`
   and `smState` resets to `snapshotState`;
2. replaying the persistent suffix up to the pre-crash `lastApplied` from `(s_r.servers p).smState`
   reproduces `(s₁.servers p).smState` identically; and
3. for any post-restart continuation `s_r ⟶* s₂` in which `p` returns to
   `(s₁.servers p).lastApplied`, `(s₂.servers p).smState = (s₁.servers p).smState`. -/
theorem snap_restart_replay_equiv {s₁ : SnapState P State Cmd} (hr₁ : SnapReachable spec s₁)
    (p : P) :
    let s_r := snapStep spec s₁ (.restart p)
    (s_r.servers p).snapshotIndex = (s₁.servers p).snapshotIndex ∧
      (s_r.servers p).lastApplied = (s₁.servers p).snapshotIndex ∧
      (s_r.servers p).smState = (s₁.servers p).snapshotState ∧
      (s_r.servers p).log = (s₁.servers p).log ∧
      spec.execLogFrom (s_r.servers p).smState
        (((s_r.servers p).log.take
          ((s₁.servers p).lastApplied - (s_r.servers p).lastApplied)).map LogEntry.cmd) =
        (s₁.servers p).smState ∧
      ∀ s₂, (snapLts spec).CanReach s_r s₂ →
        (s₂.servers p).lastApplied = (s₁.servers p).lastApplied →
        (s₂.servers p).smState = (s₁.servers p).smState := by
  obtain ⟨_, _, _, _, _, _, _, _, hreplay⟩ := snap_snapshotState_eq_execLog hr₁ p
  refine ⟨by simp [snapStep, snapStepCore, SnapServerState.restartStep],
    by simp [snapStep, snapStepCore, SnapServerState.restartStep],
    by simp [snapStep, snapStepCore, SnapServerState.restartStep],
    by simp [snapStep, snapStepCore, SnapServerState.restartStep],
    by simpa [snapStep, snapStepCore, SnapServerState.restartStep] using hreplay.symm,
    fun s₂ hreach hne => ?_⟩
  have hr_step : (snapLts spec).CanReach s₁ (snapStep spec s₁ (.restart p)) :=
    ⟨[.restart p], LTS.MTr.stepL ⟨trivial, rfl⟩ LTS.MTr.refl⟩
  exact ((snap_smState_agree hr₁ (snapCanReach_trans hr_step hreach) p p).2 hne.symm).symm

end Safety

/-! ### Concrete `Fin 3` boundary witnesses -/

section BoundaryWitnesses

private def addSpec : Consensus.SMRSpec ℕ ℕ ℕ where
  init := 0
  step s c := (s + c, s + c)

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

private lemma checkSnapStep3_false (xl : List (SnapAction (Fin 3) ℕ ℕ))
    (s : SnapState (Fin 3) ℕ ℕ) : (xl.foldl checkSnapStep3 (false, s)).1 = false := by
  induction xl generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma mTr_of_checkSnapStep3 (xl : List (SnapAction (Fin 3) ℕ ℕ))
    (s : SnapState (Fin 3) ℕ ℕ) (hv : (xl.foldl checkSnapStep3 (true, s)).1 = true) :
    (snapLts addSpec).MTr s xl (xl.foldl snapStep3 s) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a r ih =>
    cases hdec : decide (snapEnabled s a)
    · simp [checkSnapStep3, hdec, checkSnapStep3_false] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, normSnapState3_eq _⟩
        (ih (snapStep3 s a) (by simpa [checkSnapStep3, hdec] using hv))

private def baseSnapTrace : List (SnapAction (Fin 3) ℕ ℕ) :=
  [ .startElection 0
  , .recvRequestVote 1 1 0 0 0
  , .recvRequestVoteReply 0 1 1 true
  , .becomeLeader 0
  , .clientRequest 0 10
  , .clientRequest 0 20
  , .sendAppendEntries 0 1 2
  , .recvAppendEntries 1 1 0 0 0 [⟨1, 10⟩, ⟨1, 20⟩] 0
  , .recvAppendEntriesReply 0 1 1 true 2
  , .advanceCommitIndex 0 2
  , .applyNext 0
  , .applyNext 0
  , .takeSnapshot 0 1 ]

/-- **Boundary witness 1 (Lagging-follower `InstallSnapshot` catch-up, Step 7):** leader `0`
compacts at index `1` (`snapshotState = 10`) and brings lagging follower `2` up to speed via
`InstallSnapshot` (Step-7 full log discard and state-machine reset), `InstallSnapshotReply`, and a
subsequent `AppendEntries` for index `2`, achieving identical `smState = 30`. -/
example :
    ∃ s : SnapState (Fin 3) ℕ ℕ,
      SnapReachable addSpec s ∧
      (s.servers 2).snapshotIndex = 1 ∧ (s.servers 2).snapshotTerm = 1 ∧
      (s.servers 2).snapshotState = 10 ∧ (s.servers 2).log = [⟨1, 20⟩] ∧
      (s.servers 2).lastApplied = 2 ∧ (s.servers 2).smState = 30 ∧
      (s.servers 0).smState = (s.servers 2).smState := by
  let xl := baseSnapTrace ++
    [ .sendInstallSnapshot 0 2
    , .recvInstallSnapshot 2 1 0 1 1 10
    , .recvInstallSnapshotReply 0 1 2 true 1
    , .sendAppendEntries 0 2 1
    , .recvAppendEntries 2 1 0 1 1 [⟨1, 20⟩] 2
    , .applyNext 2 ]
  have htr := mTr_of_checkSnapStep3 xl (snapInitState addSpec) (by decide)
  have hchk :
      let s := xl.foldl snapStep3 (snapInitState addSpec)
      (s.servers 2).snapshotIndex = 1 ∧ (s.servers 2).snapshotTerm = 1 ∧
      (s.servers 2).snapshotState = 10 ∧ (s.servers 2).log = [⟨1, 20⟩] ∧
      (s.servers 2).lastApplied = 2 ∧ (s.servers 2).smState = 30 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hchk
  refine ⟨xl.foldl snapStep3 (snapInitState addSpec), ⟨xl, htr⟩, h1, h2, h3, h4, h5, h6, ?_⟩
  exact (snap_smState_agree ⟨xl, htr⟩ (LTS.CanReach.refl _ _) 0 2).2 (by decide)

/-- **Boundary witness 2 (Figure 13 Step-6 suffix retention):** follower `2` already holds
`[⟨1, 10⟩, ⟨1, 20⟩]` while its `AppendEntriesReply` has not reached leader `0` (`nextIndex 2 = 1`).
Upon receiving `InstallSnapshot` for `(lastIncludedIndex = 1, lastIncludedTerm = 1, state = 10)`,
follower `2` retains the suffix `[⟨1, 20⟩]` rather than discarding its log. -/
example :
    ∃ s : SnapState (Fin 3) ℕ ℕ,
      SnapReachable addSpec s ∧
      (s.servers 2).snapshotIndex = 1 ∧ (s.servers 2).snapshotTerm = 1 ∧
      (s.servers 2).snapshotState = 10 ∧ (s.servers 2).log = [⟨1, 20⟩] ∧
      (s.servers 2).lastApplied = 1 ∧ (s.servers 2).smState = 10 := by
  let xl : List (SnapAction (Fin 3) ℕ ℕ) :=
    [ .startElection 0
    , .recvRequestVote 1 1 0 0 0
    , .recvRequestVoteReply 0 1 1 true
    , .becomeLeader 0
    , .clientRequest 0 10
    , .clientRequest 0 20
    , .sendAppendEntries 0 1 2
    , .recvAppendEntries 1 1 0 0 0 [⟨1, 10⟩, ⟨1, 20⟩] 0
    , .recvAppendEntriesReply 0 1 1 true 2
    , .sendAppendEntries 0 2 2
    , .recvAppendEntries 2 1 0 0 0 [⟨1, 10⟩, ⟨1, 20⟩] 0
    , .advanceCommitIndex 0 2
    , .applyNext 0
    , .applyNext 0
    , .takeSnapshot 0 1
    , .sendInstallSnapshot 0 2
    , .recvInstallSnapshot 2 1 0 1 1 10 ]
  have htr := mTr_of_checkSnapStep3 xl (snapInitState addSpec) (by decide)
  exact ⟨xl.foldl snapStep3 (snapInitState addSpec), ⟨xl, htr⟩, by decide⟩

/-- **Boundary witness 3 (Stale-`InstallSnapshot` ignore guard):** after follower `2` has advanced
to `snapshotIndex = 2` (`snapshotState = 30`), delivering an older in-flight `InstallSnapshot` with
`lastIncludedIndex = 1 ≤ 2` leaves `snapshotIndex`, `snapshotState`, `log`, `lastApplied`, and
`smState` unchanged. -/
example :
    ∃ s₁ s₂ : SnapState (Fin 3) ℕ ℕ,
      SnapReachable addSpec s₁ ∧
      (snapLts addSpec).Tr s₁ (.recvInstallSnapshot 2 1 0 1 1 10) s₂ ∧
      (s₁.servers 2).snapshotIndex = 2 ∧ (s₂.servers 2).snapshotIndex = 2 ∧
      (s₂.servers 2).snapshotState = 30 ∧ (s₂.servers 2).log = [] ∧
      (s₂.servers 2).smState = 30 := by
  let xl := baseSnapTrace ++
    [ .sendInstallSnapshot 0 2
    , .recvInstallSnapshot 2 1 0 1 1 10
    , .recvInstallSnapshotReply 0 1 2 true 1
    , .sendAppendEntries 0 2 1
    , .recvAppendEntries 2 1 0 1 1 [⟨1, 20⟩] 2
    , .applyNext 2
    , .takeSnapshot 2 2 ]
  let s₁ := xl.foldl snapStep3 (snapInitState addSpec)
  let act : SnapAction (Fin 3) ℕ ℕ := .recvInstallSnapshot 2 1 0 1 1 10
  have htr := mTr_of_checkSnapStep3 xl (snapInitState addSpec) (by decide)
  have hen : snapEnabled s₁ act := by decide
  refine ⟨s₁, snapStep addSpec s₁ act, ⟨xl, htr⟩, ⟨hen, rfl⟩, ?_⟩
  decide

/-- **Boundary witness 4 (Crash-restart recovery from snapshot):** restarting leader `0` after
compacting at index `1` (`snapshotState = 10`, `log = [⟨1, 20⟩]`, `lastApplied = 2`,
`smState = 30`) preserves persistent `(snapshotIndex = 1, snapshotTerm = 1, snapshotState = 10,
log = [⟨1, 20⟩])`, resets volatile `commitIndex` / `lastApplied` to `1` and `smState` to `10`, and
instantiates `snap_restart_replay_equiv` (`addSpec.execLogFrom 10 [20] = 30`). -/
example :
    ∃ s₁ : SnapState (Fin 3) ℕ ℕ,
      SnapReachable addSpec s₁ ∧
      let s_r := snapStep addSpec s₁ (.restart 0)
      (s_r.servers 0).snapshotIndex = 1 ∧ (s_r.servers 0).snapshotTerm = 1 ∧
      (s_r.servers 0).snapshotState = 10 ∧ (s_r.servers 0).log = [⟨1, 20⟩] ∧
      (s_r.servers 0).commitIndex = 1 ∧ (s_r.servers 0).lastApplied = 1 ∧
      (s_r.servers 0).smState = 10 ∧
      addSpec.execLogFrom (s_r.servers 0).smState
        (((s_r.servers 0).log.take
          ((s₁.servers 0).lastApplied - (s_r.servers 0).lastApplied)).map LogEntry.cmd) = 30 := by
  let s₁ := baseSnapTrace.foldl snapStep3 (snapInitState addSpec)
  have htr := mTr_of_checkSnapStep3 baseSnapTrace (snapInitState addSpec) (by decide)
  obtain ⟨_, _, _, _, hre, _⟩ := snap_restart_replay_equiv ⟨baseSnapTrace, htr⟩ 0
  have hsm₁ : (s₁.servers 0).smState = 30 := by decide
  refine ⟨s₁, ⟨baseSnapTrace, htr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hre.trans hsm₁⟩ <;> decide

end BoundaryWitnesses

end Cslib.Distributed.Raft
