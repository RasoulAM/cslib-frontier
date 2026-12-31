/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Paxos.Quorums

/-!
# Raft Joint Consensus Cluster Membership Reconfiguration

Operational state machine, quorum-overlap algebra, and `Cslib.LTS` semantics for dynamic cluster
membership changes via joint consensus in Raft ([OngaroOusterhout2014], §6, pp. 314-315,
Figures 10-11), built atop the fixed-cluster crash-recovery Raft state structures in
`CslibFrontier.Computability.Distributed.Raft.Defs`.

Strict-majority quorum intersection on arbitrary finite member subsets is derived directly from
`CslibFrontier.Computability.Distributed.Paxos.Quorums` (`Paxos.majorityQuorums`) with no
duplicate quorum-system definitions.

**Model scope and conventions:** Reconfigurable Raft instantiates `ServerState P` and `RaftMsg P`
with `ReconfigPayload V P` (`cmd v` for client commands or `config cfg` for configuration entries).
Following [OngaroOusterhout2014] §6 (pp. 314-315):
* A server always uses the latest configuration entry in its log, committed or uncommitted
  (`activeConfig initCfg log`), falling back to `initCfg` when no configuration entry is present.
* Leaders enforce the two-phase joint-consensus discipline with at most one uncommitted
  configuration entry: `CanProposeJoint` requires `activeConfig = .single C_old` and
  `lastConfigIndex st.log ≤ st.commitIndex` before appending `.joint C_old C_new`, and
  `CanProposeNew` requires `activeConfig = .joint C_old C_new` and
  `lastConfigIndex st.log ≤ st.commitIndex` before appending `.single C_new`.
* Non-voting catch-up replication (§6, Issue 1, p. 315): leaders may send `AppendEntries` to any
  `dst : P` regardless of membership, while `RaftConfig.IsQuorum` intersects candidate/replicated
  sets with the active configuration's voting member set(s), so non-voting servers and removed
  leaders are never counted toward majorities.
* Self-removed leader step-down (§6, Issue 2, p. 315): upon advancing `commitIndex` to `k` with
  `lastConfigIndex st.log ≤ k` and `p ∉ (activeConfig initCfg st.log).members`, leader `p`
  immediately steps down to `.follower` (`ServerState.reconfigAdvanceCommitStep`), and only voting
  members of their own active configuration initiate elections or become leaders.
* Any server may crash and recover from stable storage via `.restart p`, preserving persistent
  `(currentTerm, votedFor, log)` while resetting volatile fields.
* `CanProposeConfigCore` is parameterized by `allowDirect : Bool` so that `allowDirect = false`
  gives safe joint consensus (`reconfigLts`) while `allowDirect = true` gives the paired unsafe
  direct-switch variant in
  `CslibFrontier.Computability.Distributed.Raft.Reconfig.Figure10Counterexample`.

Safety invariants and Figure-3/Figure-11 safety proofs across reconfigurations and restarts live in
downstream `Reconfig.Invariant` / `Reconfig.Safety` under `#23389`.

## Main definitions

* `Cslib.Distributed.Raft.RaftConfig`, `Cslib.Distributed.Raft.RaftConfig.members`,
  `Cslib.Distributed.Raft.RaftConfig.IsQuorum`: single and joint cluster configurations, voting
  member sets, and strict-majority quorum predicates.
* `Cslib.Distributed.Raft.ReconfigPayload`, `Cslib.Distributed.Raft.activeConfig`,
  `Cslib.Distributed.Raft.lastConfigIndex`: reconfigurable log payloads, active configuration
  (latest committed or uncommitted config entry), and 1-based index of the latest config entry.
* `Cslib.Distributed.Raft.CanProposeJoint`, `Cslib.Distributed.Raft.CanProposeNew`,
  `Cslib.Distributed.Raft.CanProposeConfigCore`, `Cslib.Distributed.Raft.CanAdvanceCommitReconfig`,
  `Cslib.Distributed.Raft.ServerState.reconfigAdvanceCommitStep`: two-phase reconfiguration guards,
  quorum-aware commit advancement, and self-removed leader step-down.
* `Cslib.Distributed.Raft.ReconfigAction`, `Cslib.Distributed.Raft.reconfigEnabledCore`,
  `Cslib.Distributed.Raft.reconfigEnabled`, `Cslib.Distributed.Raft.reconfigStepCore`,
  `Cslib.Distributed.Raft.reconfigStep`, `Cslib.Distributed.Raft.reconfigLts`,
  `Cslib.Distributed.Raft.ReconfigReachable`, `Cslib.Distributed.Raft.reconfigTraceMsgs`,
  `Cslib.Distributed.Raft.ReconfigCommittedAt`, `Cslib.Distributed.Raft.ReconfigCommittedInTrace`:
  operational joint-consensus LTS, reachability, and commitment predicates.
* `Cslib.Distributed.Raft.liftEntry`, `Cslib.Distributed.Raft.liftLog`,
  `Cslib.Distributed.Raft.liftServer`, `Cslib.Distributed.Raft.liftMsg`,
  `Cslib.Distributed.Raft.liftState`, `Cslib.Distributed.Raft.liftAction`: conservative embedding
  maps from fixed-cluster `raftLts` into `reconfigLts (.single Finset.univ)`.

## Main results

* `Cslib.Distributed.Raft.quorum_inter_single`,
  `Cslib.Distributed.Raft.quorum_inter_joint_left`,
  `Cslib.Distributed.Raft.quorum_inter_joint_right`,
  `Cslib.Distributed.Raft.quorum_inter_joint_both`: strict-majority overlap lemmas across single
  and joint configurations derived from `Paxos.majorityQuorums`.
* `Cslib.Distributed.Raft.logEntry?_lastConfigIndex_of_pos`,
  `Cslib.Distributed.Raft.activeConfig_take_of_lastConfigIndex_le`: structural correspondence
  between `lastConfigIndex`, `activeConfig`, and log prefixes.
* `Cslib.Distributed.Raft.reconfigStepCore_servers_ne`: server-state locality for non-target
  reconfiguration actions.
* `Cslib.Distributed.Raft.reconfig_embeds_fixed_raft`: conservative multi-step simulation embedding
  fixed-cluster `raftLts` into `reconfigLts (.single Finset.univ)`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §6, pp. 314-315 (Figures 10-11)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Cluster configurations and quorum-overlap algebra -/

/-- Cluster membership configuration for Raft joint consensus ([OngaroOusterhout2014], §6,
pp. 314-315). -/
inductive RaftConfig (P : Type*) where
  /-- Single configuration consisting of voting member set `members`. -/
  | single (members : Finset P)
  /-- Transitional joint configuration `C_{old,new}` requiring separate strict majorities in both
  `oldMembers` and `newMembers`. -/
  | joint (oldMembers newMembers : Finset P)

instance instDecidableEqRaftConfig {P : Type*} [DecidableEq P] : DecidableEq (RaftConfig P)
  | .single a, .single b =>
    if h : a = b then isTrue (congrArg RaftConfig.single h)
    else isFalse fun heq => h (RaftConfig.single.inj heq)
  | .single _, .joint _ _ => isFalse fun h => nomatch h
  | .joint _ _, .single _ => isFalse fun h => nomatch h
  | .joint a₁ b₁, .joint a₂ b₂ =>
    if h₁ : a₁ = a₂ then
      if h₂ : b₁ = b₂ then isTrue (h₁ ▸ h₂ ▸ rfl)
      else isFalse fun heq => h₂ (RaftConfig.joint.inj heq).2
    else isFalse fun heq => h₁ (RaftConfig.joint.inj heq).1

/-- Voting member set of a configuration (`C` for `.single C`, `C_old ∪ C_new` for
`.joint C_old C_new`). -/
@[expose] def RaftConfig.members {P : Type*} [DecidableEq P] : RaftConfig P → Finset P
  | .single C => C
  | .joint C_old C_new => C_old ∪ C_new

/-- Voting members of a single configuration `.single C` are `C`. -/
@[simp, scoped grind =]
theorem RaftConfig.members_single {P : Type*} [DecidableEq P] (C : Finset P) :
    (RaftConfig.single C).members = C := rfl

/-- Voting members of a joint configuration `.joint C_old C_new` are `C_old ∪ C_new`. -/
@[simp, scoped grind =]
theorem RaftConfig.members_joint {P : Type*} [DecidableEq P] (C_old C_new : Finset P) :
    (RaftConfig.joint C_old C_new).members = C_old ∪ C_new := rfl

/-- Quorum predicate for a Raft configuration ([OngaroOusterhout2014], §6, p. 314): a strict
majority of `C` for `.single C`, or separate strict majorities of both `C_old` and `C_new` for
`.joint C_old C_new`. Non-members are excluded via intersection with the member set(s), and an
empty member set admits no quorums (`0 < 0` is false). -/
@[expose] def RaftConfig.IsQuorum {P : Type*} [DecidableEq P]
    (cfg : RaftConfig P) (Q : Finset P) : Prop :=
  match cfg with
  | .single C => C.card < 2 * (Q ∩ C).card
  | .joint C_old C_new =>
    C_old.card < 2 * (Q ∩ C_old).card ∧ C_new.card < 2 * (Q ∩ C_new).card

instance instDecidableRaftConfigIsQuorum {P : Type*} [DecidableEq P]
    (cfg : RaftConfig P) (Q : Finset P) : Decidable (cfg.IsQuorum Q) :=
  match cfg with
  | .single _ => inferInstanceAs (Decidable (_ < _))
  | .joint _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Single-configuration quorum reduction. -/
@[simp, scoped grind =]
theorem RaftConfig.isQuorum_single {P : Type*} [DecidableEq P] (C Q : Finset P) :
    (RaftConfig.single C).IsQuorum Q ↔ C.card < 2 * (Q ∩ C).card := Iff.rfl

/-- Joint-configuration quorum reduction. -/
@[simp, scoped grind =]
theorem RaftConfig.isQuorum_joint {P : Type*} [DecidableEq P] (C_old C_new Q : Finset P) :
    (RaftConfig.joint C_old C_new).IsQuorum Q ↔
      C_old.card < 2 * (Q ∩ C_old).card ∧ C_new.card < 2 * (Q ∩ C_new).card := Iff.rfl

/-- Restricting a candidate set to `cfg.members` does not change whether it is a quorum. -/
@[simp, scoped grind =]
theorem RaftConfig.isQuorum_inter_members {P : Type*} [DecidableEq P]
    (cfg : RaftConfig P) (Q : Finset P) :
    cfg.IsQuorum (Q ∩ cfg.members) ↔ cfg.IsQuorum Q := by
  cases cfg with
  | single C => simp
  | joint C_old C_new =>
    have h₁ : Q ∩ (C_old ∪ C_new) ∩ C_old = Q ∩ C_old := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have h₂ : Q ∩ (C_old ∪ C_new) ∩ C_new = Q ∩ C_new := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    simp [h₁, h₂]

/-- Quorums are upward closed under subset inclusion. -/
theorem RaftConfig.IsQuorum.mono {P : Type*} [DecidableEq P]
    {cfg : RaftConfig P} {Q₁ Q₂ : Finset P} (h : cfg.IsQuorum Q₁) (hsub : Q₁ ⊆ Q₂) :
    cfg.IsQuorum Q₂ := by
  have hcard (C : Finset P) : (Q₁ ∩ C).card ≤ (Q₂ ∩ C).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  cases cfg with
  | single C =>
    simp only [isQuorum_single] at h ⊢
    have := hcard C
    omega
  | joint C_old C_new =>
    simp only [isQuorum_joint] at h ⊢
    have := hcard C_old
    have := hcard C_new
    exact ⟨by omega, by omega⟩

private lemma subset_majority_inter_nonempty {P : Type*} [DecidableEq P]
    {C Q₁ Q₂ : Finset P}
    (h₁ : C.card < 2 * (Q₁ ∩ C).card) (h₂ : C.card < 2 * (Q₂ ∩ C).card) :
    (Q₁ ∩ Q₂ ∩ C).Nonempty := by
  let _ : Fintype {x // x ∈ C} := C.fintypeCoeSort
  have hcard : Fintype.card {x // x ∈ C} = C.card := Fintype.card_coe C
  let lift (Q : Finset P) : Finset {x // x ∈ C} := Finset.univ.filter fun x => x.val ∈ Q
  have hlift_card (Q : Finset P) : (lift Q).card = (Q ∩ C).card := by
    refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => ?_)
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩
    · obtain ⟨hyQ, hyC⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyQ⟩, rfl⟩
  have hle₁ : (Q₁ ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
  have ht : 2 * ((Fintype.card {x // x ∈ C} - 1) / 2) < Fintype.card {x // x ∈ C} := by omega
  have hq₁ : lift Q₁ ∈ (Paxos.majorityQuorums ht).prepareQuorums := by
    rw [Paxos.mem_majorityQuorums_prepare_iff, hlift_card, hcard]
    omega
  have hq₂ : lift Q₂ ∈ (Paxos.majorityQuorums ht).acceptQuorums := by
    rw [Paxos.mem_majorityQuorums_accept_iff, hlift_card, hcard]
    omega
  obtain ⟨⟨p, hpC⟩, hp⟩ := (Paxos.majorityQuorums ht).inter_nonempty (lift Q₁) hq₁ (lift Q₂) hq₂
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩, hpC⟩⟩

/-- Any two quorums of a single configuration `.single C` intersect in `C`, derived from
`Paxos.majorityQuorums`. -/
theorem quorum_inter_single {P : Type*} [DecidableEq P] {C Q₁ Q₂ : Finset P}
    (h₁ : (RaftConfig.single C).IsQuorum Q₁) (h₂ : (RaftConfig.single C).IsQuorum Q₂) :
    (Q₁ ∩ Q₂ ∩ C).Nonempty :=
  subset_majority_inter_nonempty h₁ h₂

/-- A quorum of `.single C_old` and a quorum of `.joint C_old C_new` intersect in `C_old`, derived
from `Paxos.majorityQuorums`. -/
theorem quorum_inter_joint_left {P : Type*} [DecidableEq P] {C_old C_new Q₁ Q₂ : Finset P}
    (h₁ : (RaftConfig.single C_old).IsQuorum Q₁)
    (h₂ : (RaftConfig.joint C_old C_new).IsQuorum Q₂) :
    (Q₁ ∩ Q₂ ∩ C_old).Nonempty :=
  subset_majority_inter_nonempty h₁ h₂.1

/-- A quorum of `.joint C_old C_new` and a quorum of `.single C_new` intersect in `C_new`, derived
from `Paxos.majorityQuorums`. -/
theorem quorum_inter_joint_right {P : Type*} [DecidableEq P] {C_old C_new Q₁ Q₂ : Finset P}
    (h₁ : (RaftConfig.joint C_old C_new).IsQuorum Q₁)
    (h₂ : (RaftConfig.single C_new).IsQuorum Q₂) :
    (Q₁ ∩ Q₂ ∩ C_new).Nonempty :=
  subset_majority_inter_nonempty h₁.2 h₂

/-- Any two quorums of `.joint C_old C_new` intersect in both `C_old` and `C_new`, derived from
`Paxos.majorityQuorums`. -/
theorem quorum_inter_joint_both {P : Type*} [DecidableEq P] {C_old C_new Q₁ Q₂ : Finset P}
    (h₁ : (RaftConfig.joint C_old C_new).IsQuorum Q₁)
    (h₂ : (RaftConfig.joint C_old C_new).IsQuorum Q₂) :
    (Q₁ ∩ Q₂ ∩ C_old).Nonempty ∧ (Q₁ ∩ Q₂ ∩ C_new).Nonempty :=
  ⟨subset_majority_inter_nonempty h₁.1 h₂.1, subset_majority_inter_nonempty h₁.2 h₂.2⟩

/-! ### Reconfigurable payloads, `activeConfig`, and `lastConfigIndex` -/

/-- Log payload in reconfigurable Raft: either a client command or a membership configuration entry
([OngaroOusterhout2014], §6, p. 314). -/
inductive ReconfigPayload (V P : Type*) where
  /-- Normal client state-machine command. -/
  | cmd (v : V)
  /-- Cluster membership configuration entry (`C_{old,new}` or `C_new`). -/
  | config (cfg : RaftConfig P)

instance instDecidableEqReconfigPayload {V P : Type*} [DecidableEq V] [DecidableEq P] :
    DecidableEq (ReconfigPayload V P)
  | .cmd a, .cmd b =>
    if h : a = b then isTrue (congrArg ReconfigPayload.cmd h)
    else isFalse fun heq => h (ReconfigPayload.cmd.inj heq)
  | .cmd _, .config _ => isFalse fun h => nomatch h
  | .config _, .cmd _ => isFalse fun h => nomatch h
  | .config a, .config b =>
    if h : a = b then isTrue (congrArg ReconfigPayload.config h)
    else isFalse fun heq => h (ReconfigPayload.config.inj heq)

/-- Active configuration of a server holding `log` with initial configuration `initCfg`: the latest
configuration entry present in `log` (committed or uncommitted), or `initCfg` if `log` contains no
configuration entries ([OngaroOusterhout2014], §6, p. 314). -/
@[expose] def activeConfig {V P : Type*} (initCfg : RaftConfig P)
    (log : List (LogEntry (ReconfigPayload V P))) : RaftConfig P :=
  log.foldl (fun cfg e => match e.cmd with | .cmd _ => cfg | .config c => c) initCfg

/-- Active configuration of the empty log is `initCfg`. -/
@[simp, scoped grind =]
theorem activeConfig_nil {V P : Type*} (initCfg : RaftConfig P) :
    activeConfig initCfg ([] : List (LogEntry (ReconfigPayload V P))) = initCfg := rfl

/-- Leading client-command entries do not alter `activeConfig`. -/
@[simp, scoped grind =]
theorem activeConfig_cons_cmd {V P : Type*} (initCfg : RaftConfig P) (t : ℕ) (v : V)
    (rest : List (LogEntry (ReconfigPayload V P))) :
    activeConfig initCfg (⟨t, .cmd v⟩ :: rest) = activeConfig initCfg rest := rfl

/-- Leading configuration entries replace the base configuration in `activeConfig`. -/
@[simp, scoped grind =]
theorem activeConfig_cons_config {V P : Type*} (initCfg c : RaftConfig P) (t : ℕ)
    (rest : List (LogEntry (ReconfigPayload V P))) :
    activeConfig initCfg (⟨t, .config c⟩ :: rest) = activeConfig c rest := rfl

/-- `activeConfig` composes across log concatenation. -/
@[simp, scoped grind =]
theorem activeConfig_append {V P : Type*} (initCfg : RaftConfig P)
    (l₁ l₂ : List (LogEntry (ReconfigPayload V P))) :
    activeConfig initCfg (l₁ ++ l₂) = activeConfig (activeConfig initCfg l₁) l₂ :=
  List.foldl_append ..

/-- 1-based index of the latest configuration entry in `log`, or `0` if `log` contains no
configuration entry ([OngaroOusterhout2014], §6, p. 314). -/
@[expose] def lastConfigIndex {V P : Type*} :
    List (LogEntry (ReconfigPayload V P)) → ℕ
  | [] => 0
  | e :: rest =>
    match lastConfigIndex rest with
    | 0 => match e.cmd with | .cmd _ => 0 | .config _ => 1
    | k + 1 => k + 2

/-- The empty log has `lastConfigIndex = 0`. -/
@[simp, scoped grind =]
theorem lastConfigIndex_nil {V P : Type*} :
    lastConfigIndex ([] : List (LogEntry (ReconfigPayload V P))) = 0 := rfl

/-- Appending a client command leaves `lastConfigIndex` unchanged. -/
@[simp, scoped grind =]
theorem lastConfigIndex_append_singleton_cmd {V P : Type*}
    (log : List (LogEntry (ReconfigPayload V P))) (t : ℕ) (v : V) :
    lastConfigIndex (log ++ [⟨t, .cmd v⟩]) = lastConfigIndex log := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, lastConfigIndex, ih]

/-- Appending a configuration entry moves `lastConfigIndex` to the tail index `log.length + 1`. -/
@[simp, scoped grind =]
theorem lastConfigIndex_append_singleton_config {V P : Type*}
    (log : List (LogEntry (ReconfigPayload V P))) (t : ℕ) (c : RaftConfig P) :
    lastConfigIndex (log ++ [⟨t, .config c⟩]) = log.length + 1 := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, lastConfigIndex, ih, List.length_cons]

/-- `lastConfigIndex` never exceeds the log length. -/
theorem lastConfigIndex_le_length {V P : Type*}
    (log : List (LogEntry (ReconfigPayload V P))) :
    lastConfigIndex log ≤ log.length := by
  induction log with
  | nil => exact le_rfl
  | cons e rest ih =>
    simp only [lastConfigIndex, List.length_cons]
    cases h : lastConfigIndex rest with
    | zero =>
      cases e.cmd <;> simp
    | succ k =>
      rw [h] at ih
      dsimp only
      omega

scoped grind_pattern lastConfigIndex_le_length => lastConfigIndex log

/-- Any configuration entry in `log` lies at or before `lastConfigIndex log`. -/
theorem le_lastConfigIndex_of_logEntry?_config {V P : Type*}
    {log : List (LogEntry (ReconfigPayload V P))} {i t : ℕ} {c : RaftConfig P}
    (h : logEntry? log i = some ⟨t, .config c⟩) :
    i ≤ lastConfigIndex log := by
  induction log generalizing i with
  | nil => simp at h
  | cons e rest ih =>
    cases i with
    | zero => simp at h
    | succ k =>
      cases k with
      | zero =>
        simp only [logEntry?_succ, List.getElem?_cons_zero, Option.some.injEq] at h
        simp only [lastConfigIndex, h]
        cases lastConfigIndex rest <;> dsimp only <;> omega
      | succ j =>
        simp only [logEntry?_succ, List.getElem?_cons_succ] at h
        have hrec := ih (show logEntry? rest (j + 1) = some ⟨t, .config c⟩ from h)
        simp only [lastConfigIndex]
        cases hlast : lastConfigIndex rest with
        | zero =>
          rw [hlast] at hrec
          omega
        | succ m =>
          rw [hlast] at hrec
          dsimp only
          omega

/-- When `lastConfigIndex log = 0`, `activeConfig` equals `initCfg`. -/
theorem activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero {V P : Type*}
    {initCfg : RaftConfig P} {log : List (LogEntry (ReconfigPayload V P))}
    (h : lastConfigIndex log = 0) :
    activeConfig initCfg log = initCfg := by
  induction log with
  | nil => rfl
  | cons e rest ih =>
    simp only [lastConfigIndex] at h
    cases hlast : lastConfigIndex rest with
    | zero =>
      rw [hlast] at h
      rcases e with ⟨t, v | c⟩
      · exact ih hlast
      · simp at h
    | succ k =>
      rw [hlast] at h
      dsimp only at h
      omega

/-- Whenever `0 < lastConfigIndex log`, the entry at `lastConfigIndex log` is a configuration entry
carrying `activeConfig initCfg log`. -/
theorem logEntry?_lastConfigIndex_of_pos {V P : Type*}
    (initCfg : RaftConfig P) {log : List (LogEntry (ReconfigPayload V P))}
    (hpos : 0 < lastConfigIndex log) :
    ∃ t, logEntry? log (lastConfigIndex log) = some ⟨t, .config (activeConfig initCfg log)⟩ := by
  induction log generalizing initCfg with
  | nil => simp at hpos
  | cons e rest ih =>
    simp only [lastConfigIndex] at hpos ⊢
    cases hlast : lastConfigIndex rest with
    | zero =>
      rw [hlast] at hpos
      rcases e with ⟨t, v | c⟩
      · simp at hpos
      · refine ⟨t, ?_⟩
        simp [activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero hlast]
    | succ k =>
      obtain ⟨t, ht⟩ := ih (match e.cmd with | .cmd _ => initCfg | .config c => c) (by omega)
      rw [hlast] at ht
      refine ⟨t, ?_⟩
      rcases e with ⟨te, v | c⟩ <;> simpa [logEntry?_succ, List.getElem?_cons_succ] using ht

/-- Taking a prefix of length `k ≥ lastConfigIndex log` preserves `activeConfig`. -/
@[scoped grind =]
theorem activeConfig_take_of_lastConfigIndex_le {V P : Type*}
    (initCfg : RaftConfig P) {log : List (LogEntry (ReconfigPayload V P))} {k : ℕ}
    (hle : lastConfigIndex log ≤ k) :
    activeConfig initCfg (log.take k) = activeConfig initCfg log := by
  induction log generalizing initCfg k with
  | nil => simp
  | cons e rest ih =>
    cases k with
    | zero =>
      simp only [Nat.le_zero] at hle
      simp [activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero hle]
    | succ m =>
      simp only [List.take_succ_cons]
      have hrest : lastConfigIndex rest ≤ m := by
        simp only [lastConfigIndex] at hle
        cases hlast : lastConfigIndex rest with
        | zero => exact Nat.zero_le m
        | succ r =>
          rw [hlast] at hle
          dsimp only at hle
          omega
      rcases e with ⟨t, v | c⟩
      · exact ih initCfg hrest
      · exact ih c hrest

/-! ### Two-phase guards, quorum-aware commit advance, and step-down -/

/-- Phase-1 joint-consensus guard: leader `st` may propose joint configuration `.joint C_old C_new`
when its active configuration is `.single C_old` and no configuration entry in `st.log` is
uncommitted (`lastConfigIndex st.log ≤ st.commitIndex`; [OngaroOusterhout2014], §6,
pp. 314-315). -/
@[expose] def CanProposeJoint {P V : Type*}
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P))
    (C_old : Finset P) : Prop :=
  st.role = .leader ∧
    activeConfig initCfg st.log = .single C_old ∧
    lastConfigIndex st.log ≤ st.commitIndex

instance instDecidableCanProposeJoint {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (C_old : Finset P) :
    Decidable (CanProposeJoint initCfg st C_old) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Phase-2 joint-consensus guard: leader `st` may propose single configuration `.single C_new`
when its active configuration is `.joint C_old C_new` for some `C_old` and that joint entry is
committed (`lastConfigIndex st.log ≤ st.commitIndex`; [OngaroOusterhout2014], §6, pp. 314-315). -/
@[expose] def CanProposeNew {P V : Type*}
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P))
    (C_new : Finset P) : Prop :=
  st.role = .leader ∧
    (match activeConfig initCfg st.log with
      | .joint _ C_new' => C_new' = C_new
      | .single _ => False) ∧
    lastConfigIndex st.log ≤ st.commitIndex

instance instDecidableCanProposeNew {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (C_new : Finset P) :
    Decidable (CanProposeNew initCfg st C_new) :=
  match h : activeConfig initCfg st.log with
  | .single _ => isFalse fun ⟨_, hcfg, _⟩ => by simp [h] at hcfg
  | .joint _ C_new' =>
    if h1 : st.role = .leader then
      if h2 : C_new' = C_new then
        if h3 : lastConfigIndex st.log ≤ st.commitIndex then
          isTrue ⟨h1, by simpa [h] using h2, h3⟩
        else isFalse fun ⟨_, _, hc⟩ => h3 hc
      else isFalse fun ⟨_, hcfg, _⟩ => h2 (by simpa [h] using hcfg)
    else isFalse fun ⟨hr, _, _⟩ => h1 hr

/-- Existential characterization of `CanProposeNew` exposing `C_old`. -/
theorem canProposeNew_iff {P V : Type*} {initCfg : RaftConfig P}
    {st : ServerState P (ReconfigPayload V P)} {C_new : Finset P} :
    CanProposeNew initCfg st C_new ↔
      st.role = .leader ∧
        (∃ C_old, activeConfig initCfg st.log = .joint C_old C_new) ∧
        lastConfigIndex st.log ≤ st.commitIndex := by
  unfold CanProposeNew
  cases h : activeConfig initCfg st.log with
  | single C => simp
  | joint C_old C_new' =>
    simp only [RaftConfig.joint.injEq, exists_eq_left', eq_comm]

/-- Parameterized configuration-proposal guard: `allowDirect = false` enforces Raft's two-phase
joint-consensus discipline (`CanProposeJoint` for `.joint`, `CanProposeNew` for `.single`);
`allowDirect = true` additionally permits unsafe direct switches `.single C_old → .single C_new`
for the Figure-10 counterexample ([OngaroOusterhout2014], §6, Figure 10, p. 314). -/
@[expose] def CanProposeConfigCore {P V : Type*}
    (allowDirect : Bool) (initCfg : RaftConfig P)
    (st : ServerState P (ReconfigPayload V P)) (cfg : RaftConfig P) : Prop :=
  match cfg with
  | .joint C_old _ => CanProposeJoint initCfg st C_old
  | .single C_new =>
    CanProposeNew initCfg st C_new ∨
      (allowDirect = true ∧ st.role = .leader ∧
        (match activeConfig initCfg st.log with | .single _ => True | .joint _ _ => False) ∧
        lastConfigIndex st.log ≤ st.commitIndex)

instance instDecidableCanProposeConfigCore {P V : Type*} [DecidableEq P]
    (allowDirect : Bool) (initCfg : RaftConfig P)
    (st : ServerState P (ReconfigPayload V P)) :
    (cfg : RaftConfig P) → Decidable (CanProposeConfigCore allowDirect initCfg st cfg)
  | .joint C_old _ => instDecidableCanProposeJoint initCfg st C_old
  | .single C_new =>
    haveI : Decidable (match activeConfig initCfg st.log with
        | .single _ => True | .joint _ _ => False) := by
      cases activeConfig initCfg st.log <;> dsimp <;> infer_instance
    inferInstanceAs (Decidable (_ ∨ (_ ∧ _ ∧ _ ∧ _)))

/-- Under safe joint consensus (`allowDirect = false`), proposing `.joint C_old C_new` reduces to
`CanProposeJoint`. -/
@[simp, scoped grind =]
theorem canProposeConfigCore_false_joint {P V : Type*}
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P))
    (C_old C_new : Finset P) :
    CanProposeConfigCore false initCfg st (.joint C_old C_new) ↔
      CanProposeJoint initCfg st C_old := Iff.rfl

/-- Under safe joint consensus (`allowDirect = false`), proposing `.single C_new` reduces to
`CanProposeNew`. -/
@[simp, scoped grind =]
theorem canProposeConfigCore_false_single {P V : Type*}
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P))
    (C_new : Finset P) :
    CanProposeConfigCore false initCfg st (.single C_new) ↔
      CanProposeNew initCfg st C_new := by
  simp [CanProposeConfigCore]

/-- Leader commit-advance guard in reconfigurable Raft: leader `st` may advance `commitIndex` to
`k` when `commitIndex < k ≤ log.length`, `logTerm st.log k = st.currentTerm`, and the set of
servers with `matchIndex q ≥ k` forms a quorum of `activeConfig initCfg st.log`
([OngaroOusterhout2014], Figure 2, p. 308; §6, pp. 314-315). -/
@[expose] def CanAdvanceCommitReconfig {P V : Type*} [Fintype P] [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (k : ℕ) : Prop :=
  st.role = .leader ∧
    st.commitIndex < k ∧
    k ≤ st.log.length ∧
    logTerm st.log k = st.currentTerm ∧
    (activeConfig initCfg st.log).IsQuorum (Finset.univ.filter fun q => k ≤ st.matchIndex q)

instance instDecidableCanAdvanceCommitReconfig {P V : Type*} [Fintype P] [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (k : ℕ) :
    Decidable (CanAdvanceCommitReconfig initCfg st k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Local transition for `advanceCommitIndex` in reconfigurable Raft: advances `commitIndex` to
`k`, and if the active configuration is now committed (`lastConfigIndex st.log ≤ k`) and excludes
leader `p` (`p ∉ (activeConfig initCfg st.log).members`), steps down to `.follower`
([OngaroOusterhout2014], §6, Issue 2, p. 315). -/
@[expose] def ServerState.reconfigAdvanceCommitStep {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P))
    (p : P) (k : ℕ) : ServerState P (ReconfigPayload V P) :=
  let cfg := activeConfig initCfg st.log
  let role' :=
    if lastConfigIndex st.log ≤ k ∧ p ∉ cfg.members then .follower else st.role
  { st with commitIndex := k, role := role' }

/-- `reconfigAdvanceCommitStep` preserves `currentTerm`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_currentTerm {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).currentTerm = st.currentTerm := rfl

/-- `reconfigAdvanceCommitStep` preserves `votedFor`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_votedFor {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).votedFor = st.votedFor := rfl

/-- `reconfigAdvanceCommitStep` preserves `log`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_log {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).log = st.log := rfl

/-- `reconfigAdvanceCommitStep` preserves `votesGranted`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_votesGranted {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).votesGranted = st.votesGranted := rfl

/-- `reconfigAdvanceCommitStep` updates `commitIndex` to `k`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_commitIndex {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).commitIndex = k := rfl

/-- `reconfigAdvanceCommitStep` preserves `matchIndex`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_matchIndex {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).matchIndex = st.matchIndex := rfl

/-- `reconfigAdvanceCommitStep` preserves `nextIndex`. -/
@[simp, scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_nextIndex {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (st : ServerState P (ReconfigPayload V P)) (p : P) (k : ℕ) :
    (st.reconfigAdvanceCommitStep initCfg p k).nextIndex = st.nextIndex := rfl

/-- A leader belonging to its active configuration retains its role when advancing `commitIndex`. -/
@[scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_role_of_mem {P V : Type*} [DecidableEq P]
    {initCfg : RaftConfig P} {st : ServerState P (ReconfigPayload V P)} {p : P} {k : ℕ}
    (hmem : p ∈ (activeConfig initCfg st.log).members) :
    (st.reconfigAdvanceCommitStep initCfg p k).role = st.role := by
  simp [reconfigAdvanceCommitStep, hmem]

/-- While the latest configuration entry remains uncommitted (`k < lastConfigIndex st.log`),
advancing `commitIndex` to `k` does not step down the leader. -/
@[scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_role_of_lt {P V : Type*} [DecidableEq P]
    {initCfg : RaftConfig P} {st : ServerState P (ReconfigPayload V P)} {p : P} {k : ℕ}
    (hlt : k < lastConfigIndex st.log) :
    (st.reconfigAdvanceCommitStep initCfg p k).role = st.role := by
  simp [reconfigAdvanceCommitStep, Nat.not_le.mpr hlt]

/-- Once a leader commits an active configuration excluding itself, it steps down to `.follower`
([OngaroOusterhout2014], §6, Issue 2, p. 315). -/
@[scoped grind =]
theorem ServerState.reconfigAdvanceCommitStep_role_of_removed {P V : Type*} [DecidableEq P]
    {initCfg : RaftConfig P} {st : ServerState P (ReconfigPayload V P)} {p : P} {k : ℕ}
    (hle : lastConfigIndex st.log ≤ k)
    (hnot : p ∉ (activeConfig initCfg st.log).members) :
    (st.reconfigAdvanceCommitStep initCfg p k).role = .follower := by
  simp [reconfigAdvanceCommitStep, hle, hnot]

/-! ### Operational joint-consensus Raft LTS -/

/-- Transition labels of the asynchronous reconfigurable Raft LTS ([OngaroOusterhout2014],
Figure 2, p. 308; §6, pp. 314-315). -/
inductive ReconfigAction (P V : Type*) where
  /-- Voting member `p` times out, increments `currentTerm`, votes for itself, and broadcasts
  `RequestVote`. -/
  | startElection (p : P)
  /-- Server `p` handles a `RequestVote` RPC from `candidateId`. -/
  | recvRequestVote (p : P) (term : ℕ) (candidateId : P) (lastLogIndex : ℕ) (lastLogTerm : ℕ)
  /-- Server `p` handles a `RequestVote` reply from `voterId`. -/
  | recvRequestVoteReply (p : P) (term : ℕ) (voterId : P) (voteGranted : Bool)
  /-- Candidate `p` with a quorum of `votesGranted` in its active configuration becomes `leader`. -/
  | becomeLeader (p : P)
  /-- Leader `p` appends a new client command `cmd` at its current term. -/
  | clientRequest (p : P) (cmd : V)
  /-- Leader `p` appends a configuration entry `cfg` (`C_{old,new}` or `C_new`) at its current
  term. -/
  | proposeConfig (p : P) (cfg : RaftConfig P)
  /-- Leader `p` sends an `AppendEntries` RPC to arbitrary server `dst` (including non-voting
  catch-up servers; §6, Issue 1, p. 315) carrying up to `count` entries. -/
  | sendAppendEntries (p dst : P) (count : ℕ)
  /-- Server `p` handles an `AppendEntries` RPC from `leaderId`. -/
  | recvAppendEntries (p : P) (term : ℕ) (leaderId : P) (prevLogIndex prevLogTerm : ℕ)
      (entries : List (LogEntry (ReconfigPayload V P))) (leaderCommit : ℕ)
  /-- Server `p` handles an `AppendEntries` reply from `followerId`. -/
  | recvAppendEntriesReply (p : P) (term : ℕ) (followerId : P)
      (success : Bool) (matchIdx : ℕ)
  /-- Leader `p` advances its `commitIndex` to `k` under its active configuration, stepping down if
  it commits a configuration excluding itself (§6, Issue 2, p. 315). -/
  | advanceCommitIndex (p : P) (k : ℕ)
  /-- Server `p` crashes and recovers from stable storage, preserving persistent
  `(currentTerm, votedFor, log)` while resetting volatile state (§5.5, p. 313). -/
  | restart (p : P)
  /-- Network drops in-flight packet `m`. -/
  | drop (m : RaftMsg P (ReconfigPayload V P))
  /-- Stuttering step leaving global state unchanged. -/
  | stutter
  deriving @[expose] DecidableEq

/-- Parameterized enabling predicate for reconfigurable Raft (`allowDirect = false` enforces
two-phase joint consensus; `allowDirect = true` additionally permits direct `single → single`
switches for the Figure-10 counterexample). -/
@[expose] def reconfigEnabledCore {P V : Type*} [Fintype P] [DecidableEq P]
    (allowDirect : Bool) (initCfg : RaftConfig P)
    (s : RaftState P (ReconfigPayload V P)) (act : ReconfigAction P V) : Prop :=
  match act with
  | .startElection p =>
    (s.servers p).role ≠ .leader ∧ p ∈ (activeConfig initCfg (s.servers p).log).members
  | .recvRequestVote _ term cand idx t =>
    RaftMsg.requestVote term cand idx t ∈ s.msgs
  | .recvRequestVoteReply p term voter granted =>
    RaftMsg.requestVoteReply term voter p granted ∈ s.msgs
  | .becomeLeader p =>
    let cfg := activeConfig initCfg (s.servers p).log
    (s.servers p).role = .candidate ∧ p ∈ cfg.members ∧ cfg.IsQuorum (s.servers p).votesGranted
  | .clientRequest p _ => (s.servers p).role = .leader
  | .proposeConfig p cfg => CanProposeConfigCore allowDirect initCfg (s.servers p) cfg
  | .sendAppendEntries p dst _ => (s.servers p).role = .leader ∧ p ≠ dst
  | .recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit =>
    p ≠ leader ∧
      RaftMsg.appendEntries term leader p prevIdx prevTerm entries leaderCommit ∈ s.msgs
  | .recvAppendEntriesReply p term follower success matchIdx =>
    RaftMsg.appendEntriesReply term follower p success matchIdx ∈ s.msgs
  | .advanceCommitIndex p k => CanAdvanceCommitReconfig initCfg (s.servers p) k
  | .restart _ => True
  | .drop m => m ∈ s.msgs
  | .stutter => True

instance instDecidableReconfigEnabledCore {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (allowDirect : Bool) (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P)) :
    (act : ReconfigAction P V) → Decidable (reconfigEnabledCore allowDirect initCfg s act)
  | .startElection _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvRequestVote _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .recvRequestVoteReply _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .becomeLeader _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .clientRequest _ _ => inferInstanceAs (Decidable (_ = _))
  | .proposeConfig p cfg => instDecidableCanProposeConfigCore allowDirect initCfg (s.servers p) cfg
  | .sendAppendEntries _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvAppendEntries _ _ _ _ _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .recvAppendEntriesReply _ _ _ _ _ => inferInstanceAs (Decidable (_ ∈ _))
  | .advanceCommitIndex p k => instDecidableCanAdvanceCommitReconfig initCfg (s.servers p) k
  | .restart _ => inferInstanceAs (Decidable True)
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))
  | .stutter => inferInstanceAs (Decidable True)

/-- Enabling predicate for safe two-phase joint-consensus Raft transitions. -/
@[expose] def reconfigEnabled {P V : Type*} [Fintype P] [DecidableEq P]
    (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P))
    (act : ReconfigAction P V) : Prop :=
  reconfigEnabledCore false initCfg s act

instance instDecidableReconfigEnabled {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P)) (act : ReconfigAction P V) :
    Decidable (reconfigEnabled initCfg s act) :=
  instDecidableReconfigEnabledCore false initCfg s act

/-- Shared transition kernel for reconfigurable Raft parameterized by whether `.drop` erases
packets from `msgs`. -/
@[expose] def reconfigStepCore {P V : Type*} [DecidableEq P] [DecidableEq V]
    (dropErases : Bool) (initCfg : RaftConfig P)
    (s : RaftState P (ReconfigPayload V P)) (act : ReconfigAction P V) :
    RaftState P (ReconfigPayload V P) :=
  match act with
  | .startElection p =>
    let res := (s.servers p).startElectionStep p
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvRequestVote p term cand idx t =>
    let res := (s.servers p).recvRequestVoteStep p term cand idx t
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvRequestVoteReply p term voter granted =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).recvRequestVoteReplyStep term voter granted else s.servers q }
  | .becomeLeader p =>
    { s with
      servers := fun q => if q = p then (s.servers p).becomeLeaderStep p else s.servers q }
  | .clientRequest p cmd =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).clientRequestStep p (.cmd cmd) else s.servers q }
  | .proposeConfig p cfg =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).clientRequestStep p (.config cfg) else s.servers q }
  | .sendAppendEntries p dst count =>
    { s with msgs := insert ((s.servers p).makeAppendEntries p dst count) s.msgs }
  | .recvAppendEntries p term leader prevIdx prevTerm entries leaderCommit =>
    let res := (s.servers p).recvAppendEntriesStep p term leader prevIdx prevTerm entries
      leaderCommit
    { msgs := insert res.2 s.msgs
      servers := fun q => if q = p then res.1 else s.servers q }
  | .recvAppendEntriesReply p term follower success matchIdx =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).recvAppendEntriesReplyStep term follower success matchIdx
        else s.servers q }
  | .advanceCommitIndex p k =>
    { s with
      servers := fun q =>
        if q = p then (s.servers p).reconfigAdvanceCommitStep initCfg p k else s.servers q }
  | .restart p =>
    { s with
      servers := fun q => if q = p then (s.servers p).restartStep else s.servers q }
  | .drop m =>
    if dropErases then { s with msgs := s.msgs.erase m } else s
  | .stutter => s

/-- Server whose local `ServerState` may be updated by `act`, or `none` if `act` leaves all
server states unchanged. -/
@[expose] def ReconfigAction.target? {P V : Type*} : ReconfigAction P V → Option P
  | .startElection p | .recvRequestVote p _ _ _ _ | .recvRequestVoteReply p _ _ _
  | .becomeLeader p | .clientRequest p _ | .proposeConfig p _
  | .recvAppendEntries p _ _ _ _ _ _ | .recvAppendEntriesReply p _ _ _ _
  | .advanceCommitIndex p _ | .restart p => some p
  | .sendAppendEntries _ _ _ | .drop _ | .stutter => none

/-- Any reconfiguration action whose `target?` is not `some q` leaves server `q`'s local state
unchanged. -/
theorem reconfigStepCore_servers_ne {P V : Type*} [DecidableEq P] [DecidableEq V]
    (dropErases : Bool) (initCfg : RaftConfig P)
    (s : RaftState P (ReconfigPayload V P)) (act : ReconfigAction P V) {q : P}
    (hq : act.target? ≠ some q) :
    (reconfigStepCore dropErases initCfg s act).servers q = s.servers q := by
  cases act <;> simp only [ReconfigAction.target?, ne_eq, Option.some.injEq] at hq
  case drop =>
    dsimp only [reconfigStepCore]
    split_ifs <;> rfl
  all_goals simp [reconfigStepCore, Ne.symm hq]

/-- State transition function of the asynchronous joint-consensus Raft protocol. -/
@[expose] def reconfigStep {P V : Type*} [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P))
    (act : ReconfigAction P V) : RaftState P (ReconfigPayload V P) :=
  reconfigStepCore true initCfg s act

/-- Asynchronous labelled transition system (`Cslib.LTS`) of Raft with joint-consensus cluster
membership changes ([OngaroOusterhout2014], §6, pp. 314-315). -/
@[expose] def reconfigLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) :
    LTS (RaftState P (ReconfigPayload V P)) (ReconfigAction P V) where
  Tr s act s' := reconfigEnabled initCfg s act ∧ s' = reconfigStep initCfg s act

instance instDeterministicReconfigLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) :
    (reconfigLts (P := P) (V := V) initCfg).Deterministic where
  deterministic _ _ _ _ h₁ h₂ := h₁.2.trans h₂.2.symm

/-- Reachability from `raftInitState` in `reconfigLts initCfg`. -/
@[expose] def ReconfigReachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P)) : Prop :=
  (reconfigLts initCfg).CanReach raftInitState s

/-- Transitivity of multi-step reachability in `reconfigLts`. -/
theorem reconfigCanReach_trans {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {initCfg : RaftConfig P} {s₁ s₂ s₃ : RaftState P (ReconfigPayload V P)}
    (h₁₂ : (reconfigLts initCfg).CanReach s₁ s₂)
    (h₂₃ : (reconfigLts initCfg).CanReach s₂ s₃) :
    (reconfigLts initCfg).CanReach s₁ s₃ :=
  h₁₂.elim fun xl hxl => h₂₃.elim fun yl hyl =>
    ⟨xl ++ yl, LTS.MTr.comp (reconfigLts initCfg) hxl hyl⟩

/-- Transitivity of `ReconfigReachable` along multi-step executions. -/
theorem ReconfigReachable.trans {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {initCfg : RaftConfig P} {s s' : RaftState P (ReconfigPayload V P)}
    (hs : ReconfigReachable initCfg s)
    (hreach : (reconfigLts initCfg).CanReach s s') :
    ReconfigReachable initCfg s' :=
  reconfigCanReach_trans hs hreach

/-- Cumulative finite set of packets emitted along trace `xl` from `raftInitState` in
reconfigurable Raft (ignoring `.drop` erasures). -/
@[expose] def reconfigTraceMsgs {P V : Type*} [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (xl : List (ReconfigAction P V)) :
    Finset (RaftMsg P (ReconfigPayload V P)) :=
  (xl.foldl (reconfigStepCore false initCfg) raftInitState).msgs

/-- Entry `e` at 1-based index `i` is *committed in term `t`* under `activeConfig` relative to
leader snapshot `s` and cumulative packets `msgs` when a term-`t` leader `L` holds a term-`t` entry
at index `k ≥ i` replicated across a quorum of `activeConfig initCfg (s.servers L).log`
([OngaroOusterhout2014], §5.3, §6, pp. 310-315). -/
@[expose] def ReconfigCommittedAt {P V : Type*} [DecidableEq P]
    (initCfg : RaftConfig P) (msgs : Finset (RaftMsg P (ReconfigPayload V P)))
    (s : RaftState P (ReconfigPayload V P)) (t i : ℕ)
    (e : LogEntry (ReconfigPayload V P)) : Prop :=
  ∃ L : P, (s.servers L).role = .leader ∧ (s.servers L).currentTerm = t ∧
    ∃ k : ℕ, i ≤ k ∧ k ≤ (s.servers L).log.length ∧
      logTerm (s.servers L).log k = t ∧
      (∃ Q : Finset P, (activeConfig initCfg (s.servers L).log).IsQuorum Q ∧
        ∀ q ∈ Q, q = L ∨ ∃ m, k ≤ m ∧
          RaftMsg.appendEntriesReply t q L true m ∈ msgs) ∧
      logEntry? (s.servers L).log i = some e

/-- Entry `e` at 1-based index `i` is *committed in term `t`* along reconfigurable trace `xl`. -/
@[expose] def ReconfigCommittedInTrace {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (xl : List (ReconfigAction P V)) (t i : ℕ)
    (e : LogEntry (ReconfigPayload V P)) : Prop :=
  ∃ (xl₀ : List (ReconfigAction P V)) (s₀ : RaftState P (ReconfigPayload V P)),
    xl₀ <+: xl ∧ (reconfigLts initCfg).MTr raftInitState xl₀ s₀ ∧
    ReconfigCommittedAt initCfg (reconfigTraceMsgs initCfg xl) s₀ t i e

/-- Any `ReconfigCommittedAt` witness at the final state of a valid trace `xl` lifts to
`ReconfigCommittedInTrace`. -/
theorem ReconfigCommittedAt.toCommittedInTrace {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V]
    {initCfg : RaftConfig P} {xl : List (ReconfigAction P V)}
    {s : RaftState P (ReconfigPayload V P)}
    (hmtr : (reconfigLts initCfg).MTr raftInitState xl s)
    {t i : ℕ} {e : LogEntry (ReconfigPayload V P)}
    (hcomm : ReconfigCommittedAt initCfg (reconfigTraceMsgs initCfg xl) s t i e) :
    ReconfigCommittedInTrace initCfg xl t i e :=
  ⟨xl, s, List.prefix_refl xl, hmtr, hcomm⟩

/-! ### Conservative simulation embedding fixed-cluster `raftLts` -/

/-- Lift a fixed-cluster log entry into `ReconfigPayload` as a client command. -/
@[expose] def liftEntry {P V : Type*} (e : LogEntry V) : LogEntry (ReconfigPayload V P) :=
  ⟨e.term, .cmd e.cmd⟩

/-- Lift a fixed-cluster log into a configuration-free reconfigurable log. -/
@[expose] def liftLog {P V : Type*} (log : List (LogEntry V)) :
    List (LogEntry (ReconfigPayload V P)) :=
  log.map liftEntry

/-- Lift a fixed-cluster `ServerState` into a reconfigurable `ServerState`. -/
@[expose] def liftServer {P V : Type*} (st : ServerState P V) :
    ServerState P (ReconfigPayload V P) where
  currentTerm := st.currentTerm
  votedFor := st.votedFor
  log := liftLog st.log
  role := st.role
  votesGranted := st.votesGranted
  commitIndex := st.commitIndex
  matchIndex := st.matchIndex
  nextIndex := st.nextIndex

/-- Lift a fixed-cluster `RaftMsg` into a reconfigurable `RaftMsg`. -/
@[expose] def liftMsg {P V : Type*} : RaftMsg P V → RaftMsg P (ReconfigPayload V P)
  | .requestVote t c i lt => .requestVote t c i lt
  | .requestVoteReply t v c g => .requestVoteReply t v c g
  | .appendEntries t l d pi pt es lc => .appendEntries t l d pi pt (liftLog es) lc
  | .appendEntriesReply t f l ok mi => .appendEntriesReply t f l ok mi

/-- Lift a fixed-cluster `RaftState` into a reconfigurable `RaftState`. -/
@[expose] def liftState {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) : RaftState P (ReconfigPayload V P) where
  msgs := s.msgs.image liftMsg
  servers p := liftServer (s.servers p)

/-- Lift a fixed-cluster `RaftAction` into a `ReconfigAction` (never invoking `.proposeConfig`). -/
@[expose] def liftAction {P V : Type*} : RaftAction P V → ReconfigAction P V
  | .startElection p => .startElection p
  | .recvRequestVote p t c i lt => .recvRequestVote p t c i lt
  | .recvRequestVoteReply p t v g => .recvRequestVoteReply p t v g
  | .becomeLeader p => .becomeLeader p
  | .clientRequest p v => .clientRequest p v
  | .sendAppendEntries p d n => .sendAppendEntries p d n
  | .recvAppendEntries p t l pi pt es lc => .recvAppendEntries p t l pi pt (liftLog es) lc
  | .recvAppendEntriesReply p t f ok mi => .recvAppendEntriesReply p t f ok mi
  | .advanceCommitIndex p k => .advanceCommitIndex p k
  | .restart p => .restart p
  | .drop m => .drop (liftMsg m)
  | .stutter => .stutter

/-- `liftEntry` preserves entry term. -/
@[simp, scoped grind =]
theorem liftEntry_term {P V : Type*} (e : LogEntry V) :
    (liftEntry (P := P) e).term = e.term := rfl

/-- `liftEntry` wraps the command in `.cmd`. -/
@[simp, scoped grind =]
theorem liftEntry_cmd {P V : Type*} (e : LogEntry V) :
    (liftEntry (P := P) e).cmd = .cmd e.cmd := rfl

/-- `liftEntry` is injective. -/
theorem liftEntry_injective {P V : Type*} :
    Function.Injective (liftEntry (P := P) (V := V)) := by
  rintro ⟨t₁, c₁⟩ ⟨t₂, c₂⟩ h
  cases h
  rfl

/-- `liftLog` of the empty log is empty. -/
@[simp, scoped grind =]
theorem liftLog_nil {P V : Type*} : liftLog (P := P) ([] : List (LogEntry V)) = [] := rfl

/-- `liftLog` commutes with `cons`. -/
@[simp, scoped grind =]
theorem liftLog_cons {P V : Type*} (e : LogEntry V) (es : List (LogEntry V)) :
    liftLog (P := P) (e :: es) = liftEntry e :: liftLog es := rfl

/-- `liftLog` commutes with list append. -/
@[simp, scoped grind =]
theorem liftLog_append {P V : Type*} (l₁ l₂ : List (LogEntry V)) :
    liftLog (P := P) (l₁ ++ l₂) = liftLog l₁ ++ liftLog l₂ :=
  List.map_append ..

/-- `liftLog` preserves log length. -/
@[simp, scoped grind =]
theorem liftLog_length {P V : Type*} (log : List (LogEntry V)) :
    (liftLog (P := P) log).length = log.length :=
  List.length_map ..

/-- `liftLog` is injective. -/
theorem liftLog_injective {P V : Type*} :
    Function.Injective (liftLog (P := P) (V := V)) :=
  List.map_injective_iff.mpr liftEntry_injective

/-- `liftMsg` is injective. -/
theorem liftMsg_injective {P V : Type*} :
    Function.Injective (liftMsg (P := P) (V := V)) := by
  intro m₁ m₂ h
  cases m₁ <;> cases m₂ <;> simp only [liftMsg, reduceCtorEq] at h
  · simp only [RaftMsg.requestVote.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · simp only [RaftMsg.requestVoteReply.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · simp only [RaftMsg.appendEntries.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hes, rfl⟩
    rw [liftLog_injective hes]
  · simp only [RaftMsg.appendEntriesReply.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- `liftLog` commutes with `List.take`. -/
@[simp, scoped grind =]
theorem liftLog_take {P V : Type*} (log : List (LogEntry V)) (n : ℕ) :
    (liftLog (P := P) log).take n = liftLog (log.take n) :=
  (List.map_take ..).symm

/-- `liftLog` commutes with `List.drop`. -/
@[simp, scoped grind =]
theorem liftLog_drop {P V : Type*} (log : List (LogEntry V)) (n : ℕ) :
    (liftLog (P := P) log).drop n = liftLog (log.drop n) :=
  (List.map_drop ..).symm

/-- A lifted fixed-cluster log contains no configuration entries, so `activeConfig` is `initCfg`. -/
@[simp, scoped grind =]
theorem activeConfig_liftLog {P V : Type*} (initCfg : RaftConfig P) (log : List (LogEntry V)) :
    activeConfig initCfg (liftLog log) = initCfg := by
  induction log with
  | nil => rfl
  | cons e rest ih => exact ih

/-- A lifted fixed-cluster log has `lastConfigIndex = 0`. -/
@[simp, scoped grind =]
theorem lastConfigIndex_liftLog {P V : Type*} (log : List (LogEntry V)) :
    lastConfigIndex (liftLog (P := P) log) = 0 := by
  induction log with
  | nil => rfl
  | cons e rest ih => simp [lastConfigIndex, ih]

/-- 1-based lookup in a lifted log maps `liftEntry` over the original lookup. -/
@[simp, scoped grind =]
theorem logEntry?_liftLog {P V : Type*} (log : List (LogEntry V)) (i : ℕ) :
    logEntry? (liftLog (P := P) log) i = (logEntry? log i).map liftEntry := by
  cases i with
  | zero => rfl
  | succ k => simp [liftLog]

/-- `logTerm` is invariant under `liftLog`. -/
@[simp, scoped grind =]
theorem logTerm_liftLog {P V : Type*} (log : List (LogEntry V)) (i : ℕ) :
    logTerm (liftLog (P := P) log) i = logTerm log i := by
  simp only [logTerm, logEntry?_liftLog]
  cases logEntry? log i <;> rfl

/-- `lastLogIndex` is invariant under `liftLog`. -/
@[simp, scoped grind =]
theorem lastLogIndex_liftLog {P V : Type*} (log : List (LogEntry V)) :
    lastLogIndex (liftLog (P := P) log) = lastLogIndex log := by
  simp [lastLogIndex]

/-- `lastLogTerm` is invariant under `liftLog`. -/
@[simp, scoped grind =]
theorem lastLogTerm_liftLog {P V : Type*} (log : List (LogEntry V)) :
    lastLogTerm (liftLog (P := P) log) = lastLogTerm log := by
  simp [lastLogTerm]

/-- `mergeSuffix` commutes with `liftLog`. -/
@[simp, scoped grind =]
theorem mergeSuffix_liftLog {P V : Type*} (existing incoming : List (LogEntry V)) :
    mergeSuffix (liftLog (P := P) existing) (liftLog incoming) =
      liftLog (mergeSuffix existing incoming) := by
  induction existing generalizing incoming with
  | nil => simp
  | cons e es ih =>
    cases incoming with
    | nil => simp
    | cons n ns =>
      by_cases h : e.term = n.term <;> simp [mergeSuffix, h, ih]

/-- `mergeLog` commutes with `liftLog`. -/
@[simp, scoped grind =]
theorem mergeLog_liftLog {P V : Type*} (log entries : List (LogEntry V)) (prevIdx : ℕ) :
    mergeLog (liftLog (P := P) log) prevIdx (liftLog entries) =
      liftLog (mergeLog log prevIdx entries) := by
  simp [mergeLog]

/-- `liftState` maps `raftInitState` to `raftInitState`. -/
@[simp, scoped grind =]
theorem liftState_init {P V : Type*} [DecidableEq P] [DecidableEq V] :
    liftState (raftInitState : RaftState P V) = raftInitState := by
  apply RaftState.ext
  · simp [liftState, raftInitState]
  · funext p
    simp [liftState, liftServer, raftInitState, raftInitServer]

private lemma mem_liftState_msgs {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (m : RaftMsg P V) :
    liftMsg m ∈ (liftState s).msgs ↔ m ∈ s.msgs := by
  simp [liftState, Finset.mem_image, liftMsg_injective.eq_iff]

private lemma liftServer_recvRequestVoteStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (p : P) (t : ℕ) (c : P) (i lt : ℕ) :
    (liftServer st).recvRequestVoteStep p t c i lt =
      (liftServer (st.recvRequestVoteStep p t c i lt).1,
        liftMsg (st.recvRequestVoteStep p t c i lt).2) := by
  unfold ServerState.recvRequestVoteStep
  by_cases hlt : st.currentTerm < t <;>
    simp only [liftServer, hlt, ↓reduceIte, lastLogTerm_liftLog, lastLogIndex_liftLog] <;>
    split_ifs <;> rfl

private lemma liftServer_recvAppendEntriesStep {P V : Type*}
    (st : ServerState P V) (p : P) (t : ℕ) (l : P) (pi pt : ℕ)
    (es : List (LogEntry V)) (lc : ℕ) :
    (liftServer st).recvAppendEntriesStep p t l pi pt (liftLog es) lc =
      (liftServer (st.recvAppendEntriesStep p t l pi pt es lc).1,
        liftMsg (st.recvAppendEntriesStep p t l pi pt es lc).2) := by
  unfold ServerState.recvAppendEntriesStep
  by_cases hlt : st.currentTerm < t <;>
    simp only [liftServer, hlt, ↓reduceIte, LogMatchAt, liftLog_length, logTerm_liftLog,
      mergeLog_liftLog] <;>
    split_ifs <;> rfl

private lemma liftServer_recvRequestVoteReplyStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (t : ℕ) (v : P) (g : Bool) :
    (liftServer st).recvRequestVoteReplyStep t v g =
      liftServer (st.recvRequestVoteReplyStep t v g) := by
  unfold ServerState.recvRequestVoteReplyStep
  by_cases hlt : st.currentTerm < t
  · simp [hlt, liftServer]
  · by_cases hc : t = st.currentTerm ∧ st.role = .candidate ∧ g = true <;>
      simp [hlt, hc, liftServer]

private lemma liftServer_recvAppendEntriesReplyStep {P V : Type*} [DecidableEq P]
    (st : ServerState P V) (t : ℕ) (f : P) (ok : Bool) (mi : ℕ) :
    (liftServer st).recvAppendEntriesReplyStep t f ok mi =
      liftServer (st.recvAppendEntriesReplyStep t f ok mi) := by
  unfold ServerState.recvAppendEntriesReplyStep
  by_cases hlt : st.currentTerm < t
  · simp [hlt, liftServer]
  · by_cases hl : t = st.currentTerm ∧ st.role = .leader
    · by_cases hok : ok = true <;> simp [hl, hok, liftServer]
    · simp [hlt, hl, liftServer]

/-- Fixed-cluster enabling matches `reconfigEnabled (.single Finset.univ)` on lifted states and
actions. -/
theorem reconfigEnabled_lift_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (act : RaftAction P V) :
    reconfigEnabled (.single (Finset.univ : Finset P)) (liftState s) (liftAction act) ↔
      raftEnabled s act := by
  cases act with
  | recvRequestVote p t c i lt =>
    simpa [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction,
      liftMsg] using mem_liftState_msgs s (.requestVote t c i lt)
  | recvRequestVoteReply p t v g =>
    simpa [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction,
      liftMsg] using mem_liftState_msgs s (.requestVoteReply t v p g)
  | recvAppendEntries p t l pi pt es lc =>
    simp [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction,
      show RaftMsg.appendEntries t l p pi pt (liftLog es) lc =
        liftMsg (.appendEntries t l p pi pt es lc) from rfl, mem_liftState_msgs]
  | recvAppendEntriesReply p t f ok mi =>
    simpa [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction,
      liftMsg] using mem_liftState_msgs s (.appendEntriesReply t f p ok mi)
  | advanceCommitIndex p k =>
    simp only [reconfigEnabled, reconfigEnabledCore, CanAdvanceCommitReconfig, raftEnabled,
      raftEnabledCore, CanAdvanceCommitCore, liftAction, liftState, liftServer,
      activeConfig_liftLog, RaftConfig.isQuorum_single, liftLog_length, logTerm_liftLog,
      Finset.card_univ, Finset.inter_univ, true_implies]
    exact Iff.rfl
  | drop m =>
    simpa [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction] using
      mem_liftState_msgs s m
  | _ =>
    simp [reconfigEnabled, reconfigEnabledCore, raftEnabled, raftEnabledCore, liftAction,
      liftState, liftServer]

private lemma liftState_update_server {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (p : P) (st' : ServerState P V) :
    ({ liftState s with
        servers := fun q => if q = p then liftServer st' else (liftState s).servers q } :
        RaftState P (ReconfigPayload V P)) =
      liftState { s with servers := fun q => if q = p then st' else s.servers q } := by
  refine RaftState.ext rfl (funext fun q => ?_)
  by_cases hq : q = p <;> simp [liftState, hq]

private lemma liftState_insert_update {P V : Type*} [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (p : P) (res : ServerState P V × RaftMsg P V) :
    ({ msgs := insert (liftMsg res.2) (liftState s).msgs
       servers := fun q => if q = p then liftServer res.1 else (liftState s).servers q } :
        RaftState P (ReconfigPayload V P)) =
      liftState { msgs := insert res.2 s.msgs
                  servers := fun q => if q = p then res.1 else s.servers q } := by
  refine RaftState.ext (by simp [liftState]) (funext fun q => ?_)
  by_cases hq : q = p <;> simp [liftState, hq]

/-- `reconfigStep (.single Finset.univ)` commutes with `liftState` and `liftAction`. -/
theorem reconfigStep_lift {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (s : RaftState P V) (act : RaftAction P V) :
    reconfigStep (.single (Finset.univ : Finset P)) (liftState s) (liftAction act) =
      liftState (raftStep s act) := by
  cases act with
  | startElection p =>
    have hst : (liftServer (s.servers p)).startElectionStep p =
        (liftServer ((s.servers p).startElectionStep p).1,
          liftMsg ((s.servers p).startElectionStep p).2) := by
      simp [ServerState.startElectionStep, liftServer, liftMsg]
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      hst] using liftState_insert_update s p ((s.servers p).startElectionStep p)
  | recvRequestVote p t c i lt =>
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      liftServer_recvRequestVoteStep] using
      liftState_insert_update s p ((s.servers p).recvRequestVoteStep p t c i lt)
  | recvRequestVoteReply p t v g =>
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      liftServer_recvRequestVoteReplyStep] using
      liftState_update_server s p ((s.servers p).recvRequestVoteReplyStep t v g)
  | becomeLeader p =>
    have hst : (liftServer (s.servers p)).becomeLeaderStep p =
        liftServer ((s.servers p).becomeLeaderStep p) := by
      simp [ServerState.becomeLeaderStep, liftServer]
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      hst] using liftState_update_server s p ((s.servers p).becomeLeaderStep p)
  | clientRequest p v =>
    have hst : (liftServer (s.servers p)).clientRequestStep p (.cmd v) =
        liftServer ((s.servers p).clientRequestStep p v) := by
      simp [ServerState.clientRequestStep, liftServer, liftEntry]
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      hst] using liftState_update_server s p ((s.servers p).clientRequestStep p v)
  | sendAppendEntries p d n =>
    refine RaftState.ext ?_ rfl
    simp [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      liftServer, ServerState.makeAppendEntries, liftMsg]
  | recvAppendEntries p t l pi pt es lc =>
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      liftServer_recvAppendEntriesStep] using
      liftState_insert_update s p ((s.servers p).recvAppendEntriesStep p t l pi pt es lc)
  | recvAppendEntriesReply p t f ok mi =>
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      liftServer_recvAppendEntriesReplyStep] using
      liftState_update_server s p ((s.servers p).recvAppendEntriesReplyStep t f ok mi)
  | advanceCommitIndex p k =>
    have hstep : (liftServer (s.servers p)).reconfigAdvanceCommitStep
        (.single (Finset.univ : Finset P)) p k =
        liftServer { s.servers p with commitIndex := k } := by
      simp [ServerState.reconfigAdvanceCommitStep, liftServer]
    simpa only [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      hstep] using liftState_update_server s p { s.servers p with commitIndex := k }
  | restart p =>
    exact liftState_update_server s p (s.servers p).restartStep
  | drop m =>
    refine RaftState.ext ?_ rfl
    simp [reconfigStep, reconfigStepCore, raftStep, raftStepCore, liftAction, liftState,
      Finset.image_erase liftMsg_injective]
  | stutter => rfl

/-- **Conservative fixed-cluster embedding**: every multi-step execution of fixed-cluster `raftLts`
simulates faithfully inside `reconfigLts (.single Finset.univ)` with zero configuration changes. -/
theorem reconfig_embeds_fixed_raft {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s s' : RaftState P V} {xl : List (RaftAction P V)}
    (hmtr : raftLts.MTr s xl s') :
    (reconfigLts (.single (Finset.univ : Finset P))).MTr
      (liftState s) (xl.map liftAction) (liftState s') := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih =>
    refine LTS.MTr.stepL ?_ ih
    exact ⟨(reconfigEnabled_lift_iff _ _).mpr htr.1,
      htr.2 ▸ (reconfigStep_lift _ _).symm⟩

/-- Every fixed-cluster reachable state embeds as a reachable state of
`reconfigLts (.single Finset.univ)`. -/
theorem ReconfigReachable.of_raftReachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s : RaftState P V} (hr : RaftReachable s) :
    ReconfigReachable (.single (Finset.univ : Finset P)) (liftState s) := by
  obtain ⟨xl, hmtr⟩ := hr
  refine ⟨xl.map liftAction, ?_⟩
  rw [← liftState_init]
  exact reconfig_embeds_fixed_raft hmtr

/-! ### Boundary witnesses (§6 Issues 1-2 and empty configuration) -/

-- Empty configuration admits no quorums even for `Finset.univ`.
private example : ¬ (RaftConfig.single (∅ : Finset (Fin 3))).IsQuorum Finset.univ := by
  decide

-- Non-voting server `3 ∉ {0, 1, 2}` is not counted toward a quorum of `{0, 1, 2}`.
private example : ¬ (RaftConfig.single ({0, 1, 2} : Finset (Fin 5))).IsQuorum {0, 3} := by
  decide

-- Removed leader `0 ∉ {2, 3, 4}` is not counted toward a quorum of `{2, 3, 4}` and steps down to
-- `.follower` upon committing `.single {2, 3, 4}` (§6, Issue 2, p. 315).
private example :
    let initCfg : RaftConfig (Fin 5) := .single {0, 1, 2}
    let base : ServerState (Fin 5) (ReconfigPayload ℕ (Fin 5)) := raftInitServer
    let st : ServerState (Fin 5) (ReconfigPayload ℕ (Fin 5)) :=
      { base with
        currentTerm := 1
        role := .leader
        log := [⟨1, .config (.joint {0, 1, 2} {2, 3, 4})⟩, ⟨1, .config (.single {2, 3, 4})⟩]
        commitIndex := 1 }
    ¬ (RaftConfig.single ({2, 3, 4} : Finset (Fin 5))).IsQuorum {0, 2} ∧
      (st.reconfigAdvanceCommitStep initCfg 0 2).role = .follower := by
  decide

end Cslib.Distributed.Raft
