/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs
public import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Internal Joint-Consensus Shadow Simulation and Coupled Safety Invariant

Internal non-dropping shadow LTS (`ReconfigShadow`, `reconfigShadowStep`, `reconfigShadowLts`),
five-layer coupled invariant (`ReconfigInvariant`), simultaneous strong-induction Leader
Completeness / Election Safety / Active-Config Compatibility theorems, and `ShadowStepHyp`
projection (`rshShadowStepHyp`) for joint-consensus Raft ([OngaroOusterhout2014], §6, pp. 314-315,
Figures 3 & 11), used exclusively by `CslibFrontier.Computability.Distributed.Raft.Reconfig.Safety`.

Reuses `RaftShadow`, `shadowInit`, `shadowStep`, `GoodLog`, `HasPrefix`, `RaftTermInvFor`,
`ShadowStepHyp`, `RaftLogInv`, `RaftReplInv`, `MatchIndexInv`, and `HasCommittedPrefixFor` from
`CslibFrontier.Computability.Distributed.Raft` internal invariant modules, delegating every
transition except `.advanceCommitIndex` verbatim to `shadowStep`.

## Main definitions

* `Cslib.Distributed.Raft.ReconfigShadow`, `Cslib.Distributed.Raft.reconfigShadowInit`,
  `Cslib.Distributed.Raft.reconfigShadowStep`, `Cslib.Distributed.Raft.reconfigShadowLts`:
  non-dropping shadow execution reusing `RaftShadow` and `shadowStep`.
* `Cslib.Distributed.Raft.TermCommittedAt`, `Cslib.Distributed.Raft.HasCommittedPrefix`,
  `Cslib.Distributed.Raft.GoodConfigLog`, `Cslib.Distributed.Raft.ReconfigTermInv`,
  `Cslib.Distributed.Raft.ReconfigInvariant`: configuration-aware direct commitment,
  configuration-chain validity, and the five-layer coupled safety invariant.

## Main results

* `Cslib.Distributed.Raft.reconfig_leaderCompleteness_of_inv`,
  `Cslib.Distributed.Raft.reconfig_becomeLeader_elected_none`,
  `Cslib.Distributed.Raft.reconfig_same_term_quorum_compat`: coupled Leader Completeness, per-term
  Election Safety, and same-term active-configuration quorum compatibility.
* `Cslib.Distributed.Raft.rshShadowStepHyp`: bridges `ReconfigShadowEnabled` and
  `ReconfigInvariant` into `ShadowStepHyp` so Layers 1-4 `shadowStep` preservation reuses the
  shared parameterized lemmas directly.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 3 (p. 309) and §6 (pp. 314-315, Figure 11)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

private abbrev RLog (P V : Type*) := List (LogEntry (ReconfigPayload V P))

/-! ### Configuration-chain and `lastConfigIndex` helpers -/

/-- Valid one-step configuration transition: `C_old -> C_{old,new}` or `C_{old,new} -> C_new`. -/
inductive ConfigStep {P : Type*} : RaftConfig P → RaftConfig P → Prop
  /-- Transition from a single configuration to its joint configuration with `C_new`. -/
  | toJoint (C_old C_new : Finset P) : ConfigStep (.single C_old) (.joint C_old C_new)
  /-- Transition from a joint configuration to the target single configuration `C_new`. -/
  | toNew (C_old C_new : Finset P) : ConfigStep (.joint C_old C_new) (.single C_new)

private def ConfigFromBase {P : Type*} (base cfg : RaftConfig P) : Prop :=
  cfg = base ∨ ConfigStep base cfg

private def ConfigCompat {P : Type*} [DecidableEq P] (c₁ c₂ : RaftConfig P) : Prop :=
  ∀ Q₁ Q₂, c₁.IsQuorum Q₁ → c₂.IsQuorum Q₂ → (Q₁ ∩ Q₂).Nonempty

private lemma configCompat_of_same_base {P : Type*} [DecidableEq P] {base c₁ c₂ : RaftConfig P}
    (h₁ : ConfigFromBase base c₁) (h₂ : ConfigFromBase base c₂) : ConfigCompat c₁ c₂ := by
  intro Q₁ Q₂ hQ₁ hQ₂
  have hs (C : Finset P) {c Q} (hb : ConfigFromBase (.single C) c) (hQ : c.IsQuorum Q) :
      (RaftConfig.single C).IsQuorum Q := by
    rcases hb with rfl | h
    · exact hQ
    · cases h
      exact hQ.1
  have hj (A B : Finset P) {c Q} (hb : ConfigFromBase (.joint A B) c) (hQ : c.IsQuorum Q) :
      (RaftConfig.single B).IsQuorum Q := by
    rcases hb with rfl | h
    · exact hQ.2
    · cases h
      exact hQ
  cases base with
  | single C =>
    obtain ⟨v, hv⟩ := quorum_inter_single (hs C h₁ hQ₁) (hs C h₂ hQ₂)
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  | joint A B =>
    obtain ⟨v, hv⟩ := quorum_inter_single (hj A B h₁ hQ₁) (hj A B h₂ hQ₂)
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩

private lemma configCompat_symm {P : Type*} [DecidableEq P] {c₁ c₂ : RaftConfig P}
    (h : ConfigCompat c₁ c₂) : ConfigCompat c₂ c₁ := fun Q₁ Q₂ hQ₁ hQ₂ => by
  obtain ⟨v, hv⟩ := h Q₂ Q₁ hQ₂ hQ₁
  exact ⟨v, Finset.inter_comm Q₂ Q₁ ▸ hv⟩

/-- Safe configuration proposals (`allowUnsafeSingle = false`) require leader role, a valid
`ConfigStep` from the current active configuration, and prior configuration commitment. -/
theorem canProposeConfig_step {P V : Type*} {initCfg : RaftConfig P}
    {st : ServerState P (ReconfigPayload V P)} {cfg : RaftConfig P}
    (h : CanProposeConfigCore false initCfg st cfg) :
    st.role = .leader ∧ ConfigStep (activeConfig initCfg st.log) cfg ∧
      lastConfigIndex st.log ≤ st.commitIndex := by
  cases cfg with
  | joint C_old C_new =>
    obtain ⟨hr, hact, hle⟩ := h
    exact ⟨hr, hact ▸ ConfigStep.toJoint C_old C_new, hle⟩
  | single C_new =>
    rw [canProposeConfigCore_false_single, canProposeNew_iff] at h
    obtain ⟨hr, ⟨C_old, hact⟩, hle⟩ := h
    exact ⟨hr, hact ▸ ConfigStep.toNew C_old C_new, hle⟩

/-- `lastConfigIndex` of a prefix `log.take n` is bounded by both `lastConfigIndex log` and `n`. -/
theorem lastConfigIndex_take_le {P V : Type*} (log : List (LogEntry (ReconfigPayload V P)))
    (n : ℕ) :
    lastConfigIndex (log.take n) ≤ lastConfigIndex log ∧ lastConfigIndex (log.take n) ≤ n := by
  have hlen : lastConfigIndex (log.take n) ≤ n := by
    have := lastConfigIndex_le_length (log.take n)
    rw [List.length_take] at this
    omega
  refine ⟨?_, hlen⟩
  rcases Nat.eq_zero_or_pos (lastConfigIndex (log.take n)) with h0 | hpos
  · omega
  · obtain ⟨_, ht⟩ := logEntry?_lastConfigIndex_of_pos (.single (∅ : Finset P)) hpos
    rw [logEntry?_take_of_le hlen] at ht
    exact le_lastConfigIndex_of_logEntry?_config ht

/-- If `A` and `B` agree on their first `m ≤ n` entries and `B` has a config entry at `m`, then
`m ≤ lastConfigIndex (A.take n)`. -/
theorem le_lastConfigIndex_of_take_eq {P V : Type*}
    {A B : List (LogEntry (ReconfigPayload V P))} {m n t : ℕ} {c : RaftConfig P} (hmn : m ≤ n)
    (heq : A.take m = B.take m) (hB : logEntry? B m = some ⟨t, .config c⟩) :
    m ≤ lastConfigIndex (A.take n) := by
  have hA : logEntry? (A.take n) m = some ⟨t, .config c⟩ := by
    rw [logEntry?_take_of_le hmn, ← logEntry?_take_of_le (le_rfl : m ≤ m), heq,
      logEntry?_take_of_le le_rfl, hB]
  exact le_lastConfigIndex_of_logEntry?_config hA

/-! ### Shadow state, `toRaftAction` projection, and step bridge -/

/-- Non-dropping shadow state for reconfigurable Raft, instantiating `RaftShadow` with
`ReconfigPayload V P`. -/
abbrev ReconfigShadow (P V : Type*) := RaftShadow P (ReconfigPayload V P)

/-- Initial non-dropping shadow state for reconfigurable Raft. -/
@[expose] def reconfigShadowInit {P V : Type*} : ReconfigShadow P V :=
  shadowInit

/-- Projection of `ReconfigAction` onto `RaftAction` over `ReconfigPayload V P`. -/
@[expose] def toRaftAction {P V : Type*} :
    ReconfigAction P V → RaftAction P (ReconfigPayload V P)
  | .startElection p => .startElection p
  | .recvRequestVote p t c i lt => .recvRequestVote p t c i lt
  | .recvRequestVoteReply p t v g => .recvRequestVoteReply p t v g
  | .becomeLeader p => .becomeLeader p
  | .clientRequest p v => .clientRequest p (.cmd v)
  | .proposeConfig p cfg => .clientRequest p (.config cfg)
  | .sendAppendEntries p d n => .sendAppendEntries p d n
  | .recvAppendEntries p t l pi pt es lc => .recvAppendEntries p t l pi pt es lc
  | .recvAppendEntriesReply p t f ok m => .recvAppendEntriesReply p t f ok m
  | .advanceCommitIndex p k => .advanceCommitIndex p k
  | .restart p => .restart p
  | .drop m => .drop m
  | .stutter => .stutter

/-- One non-dropping shadow transition for reconfigurable Raft: delegates to `shadowStep` via
`toRaftAction` on every action except `.advanceCommitIndex`, which additionally steps down a
removed leader via `reconfigStepCore false`. -/
@[expose] def reconfigShadowStep {P V : Type*} [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (sh : ReconfigShadow P V) (act : ReconfigAction P V) :
    ReconfigShadow P V :=
  match act with
  | .advanceCommitIndex p k =>
    { sh with state := reconfigStepCore false initCfg sh.state (.advanceCommitIndex p k) }
  | _ => shadowStep sh (toRaftAction act)

/-- Non-dropping shadow labelled transition system for reconfigurable Raft. -/
@[expose] def reconfigShadowLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) : LTS (ReconfigShadow P V) (ReconfigAction P V) where
  Tr sh act sh' :=
    reconfigEnabled initCfg sh.state act ∧ sh' = reconfigShadowStep initCfg sh act

/-- Projection of `reconfigShadowStep` onto the underlying operational `state`. -/
theorem reconfigShadowStep_state {P V : Type*} [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (sh : ReconfigShadow P V) (act : ReconfigAction P V) :
    (reconfigShadowStep initCfg sh act).state = reconfigStepCore false initCfg sh.state act := by
  cases act <;> try exact shadowStep_state sh _
  rfl

/-- Enabledness predicate on projected `RaftAction`s for every non-`advanceCommitIndex` action of
reconfigurable Raft. -/
@[expose] def ReconfigShadowEnabled {P V : Type*} [Fintype P] [DecidableEq P]
    (initCfg : RaftConfig P) (sh : ReconfigShadow P V)
    (act' : RaftAction P (ReconfigPayload V P)) : Prop :=
  match act' with
  | .becomeLeader p =>
    let cfg := activeConfig initCfg (sh.state.servers p).log
    (sh.state.servers p).role = .candidate ∧ p ∈ cfg.members ∧
      cfg.IsQuorum (sh.state.servers p).votesGranted
  | .clientRequest p (.config cfg) => CanProposeConfigCore false initCfg (sh.state.servers p) cfg
  | .advanceCommitIndex _ _ => False
  | _ => raftEnabled sh.state act'

/-- Any non-`advanceCommitIndex` enabled `ReconfigAction` satisfies `ReconfigShadowEnabled` on its
`toRaftAction` projection. -/
theorem rshEnabled_of_ne_ac {P V : Type*} [Fintype P] [DecidableEq P] {initCfg : RaftConfig P}
    {sh : ReconfigShadow P V} {act : ReconfigAction P V}
    (hne : ∀ p k, act ≠ .advanceCommitIndex p k) (hen : reconfigEnabled initCfg sh.state act) :
    ReconfigShadowEnabled initCfg sh (toRaftAction act) := by
  cases act with
  | startElection p => exact hen.1
  | advanceCommitIndex p k => exact absurd rfl (hne p k)
  | _ => exact hen

/-- On any non-`advanceCommitIndex` action, `reconfigShadowStep` equals `shadowStep` on
`toRaftAction act`. -/
theorem rshStep_eq_shadowStep {P V : Type*} [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (sh : ReconfigShadow P V) {act : ReconfigAction P V}
    (hne : ∀ p k, act ≠ .advanceCommitIndex p k) :
    reconfigShadowStep initCfg sh act = shadowStep sh (toRaftAction act) := by
  cases act with
  | advanceCommitIndex p k => exact absurd rfl (hne p k)
  | _ => rfl

/-- Any enabled projected `.clientRequest` (command or configuration) requires `.leader` role. -/
theorem rshEnabled_clientRequest_leader {P V : Type*} [Fintype P] [DecidableEq P]
    {initCfg : RaftConfig P} {sh : ReconfigShadow P V} {p : P} {payload : ReconfigPayload V P}
    (hen : ReconfigShadowEnabled initCfg sh (.clientRequest p payload)) :
    (sh.state.servers p).role = .leader := by
  cases payload with
  | cmd _ => exact hen
  | config _ => exact (canProposeConfig_step hen).1

/-! ### Coupled five-layer inductive safety invariant -/

section CoupledCore

variable {P V : Type*} [DecidableEq P]

/-- Direct commitment of 1-based index `k` in term `t` under the active configuration determined by
the length-`k_cfg` prefix (`k ≤ k_cfg`) of the term-`t` leader log. -/
@[expose] def TermCommittedAt (initCfg : RaftConfig P) (sh : ReconfigShadow P V)
    (t k k_cfg : ℕ) : Prop :=
  ∃ p L, sh.elected t = some p ∧ sh.leaderLog t = some L ∧
    1 ≤ k ∧ k ≤ k_cfg ∧ k_cfg ≤ L.length ∧ logTerm L k = t ∧
    ∃ Q : Finset P, (activeConfig initCfg (L.take k_cfg)).IsQuorum Q ∧
      ∀ q ∈ Q, q = p ∨ ∃ m, k ≤ m ∧
        RaftMsg.appendEntriesReply t q p true m ∈ sh.state.msgs

/-- Prefix `L.take i` agrees with a `TermCommittedAt` leader log from some term `t_c ≤ t_max`. -/
abbrev HasCommittedPrefix (initCfg : RaftConfig P) (sh : ReconfigShadow P V)
    (t_max i : ℕ) (L : List (LogEntry (ReconfigPayload V P))) : Prop :=
  HasCommittedPrefixFor (fun sh' t k => ∃ k_cfg, TermCommittedAt initCfg sh' t k k_cfg)
    sh t_max i L

/-- Configuration-chain validity on log `L`: every configuration entry is a valid `ConfigStep` from
the preceding active configuration, and any prior configuration entry is already committed under
itself in a term `≤ t_j`. -/
@[expose] def GoodConfigLog (initCfg : RaftConfig P) (sh : ReconfigShadow P V)
    (L : List (LogEntry (ReconfigPayload V P))) : Prop :=
  ∀ j t_j cfg, logEntry? L j = some ⟨t_j, .config cfg⟩ →
    let j_prev := lastConfigIndex (L.take (j - 1))
    ConfigStep (activeConfig initCfg (L.take (j - 1))) cfg ∧
      (0 < j_prev →
        ∃ t_c k k_cfg L_c, t_c ≤ t_j ∧ j_prev ≤ k ∧ TermCommittedAt initCfg sh t_c k k_cfg ∧
          sh.leaderLog t_c = some L_c ∧ L_c.take j_prev = L.take j_prev ∧
          lastConfigIndex (L_c.take k_cfg) = j_prev)

/-- Layer-1 invariant for reconfigurable Raft, specializing `RaftTermInvFor` to dynamic
active-configuration quorums `(activeConfig initCfg L).IsQuorum Q`. -/
abbrev ReconfigTermInv (initCfg : RaftConfig P) (sh : ReconfigShadow P V) : Prop :=
  RaftTermInvFor (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh

/-- Layer-4 invariant: leader `matchIndex` soundness, `commitIndex ≤ log.length`, removed-leader
step-down guard, and local/`AppendEntries` commit provenance. -/
structure ReconfigCommitInv (initCfg : RaftConfig P) (sh : ReconfigShadow P V) : Prop where
  /-- Every positive leader `matchIndex` is self-bounded or witnessed by a successful reply. -/
  matchIndex_inv : MatchIndexInv sh
  /-- Every server's `commitIndex` never exceeds its log length. -/
  commit_le_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length
  /-- Every active leader is either a member of its active config or has not committed it yet. -/
  leader_mem_or_uncommitted : ∀ p, (sh.state.servers p).role = .leader →
    p ∈ (activeConfig initCfg (sh.state.servers p).log).members ∨
      (sh.state.servers p).commitIndex < lastConfigIndex (sh.state.servers p).log
  /-- Every locally committed prefix agrees with a `TermCommittedAt` leader log. -/
  commit_source : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
    HasCommittedPrefix initCfg sh (sh.state.servers p).currentTerm i (sh.state.servers p).log
  /-- Every `AppendEntries` `leaderCommit` prefix agrees with a `TermCommittedAt` leader log. -/
  ae_commit_source : ∀ t leader dst prevIdx prevTerm entries leaderCommit L,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.leaderLog t = some L →
    ∀ i, 1 ≤ i → i ≤ leaderCommit → HasCommittedPrefix initCfg sh t i L

/-- Layer-5 invariant: `GoodConfigLog` across all server, leader, candidate, and voter logs. -/
structure ReconfigConfigInv (initCfg : RaftConfig P) (sh : ReconfigShadow P V) : Prop where
  /-- Every server log satisfies `GoodConfigLog`. -/
  server_goodConfig : ∀ p, GoodConfigLog initCfg sh (sh.state.servers p).log
  /-- Every leader log snapshot satisfies `GoodConfigLog`. -/
  leader_goodConfig : ∀ t L, sh.leaderLog t = some L → GoodConfigLog initCfg sh L
  /-- Every candidate log snapshot satisfies `GoodConfigLog`. -/
  cand_goodConfig : ∀ t c L, sh.candLog t c = some L → GoodConfigLog initCfg sh L
  /-- Every voter log snapshot satisfies `GoodConfigLog`. -/
  voter_goodConfig : ∀ t v L, sh.voterLog t v = some L → GoodConfigLog initCfg sh L

/-- Bundled five-layer coupled inductive safety invariant for joint-consensus Raft over
`ReconfigShadow`. -/
structure ReconfigInvariant (initCfg : RaftConfig P) (sh : ReconfigShadow P V) : Prop where
  /-- Layer 1: term, voting, candidate, and config-quorum election invariant. -/
  term : ReconfigTermInv initCfg sh
  /-- Layer 2: `GoodLog` and `AppendEntries` consistency invariant. -/
  log : RaftLogInv sh
  /-- Layer 3: replicated prefix persistence invariant. -/
  repl : RaftReplInv sh
  /-- Layer 4: `matchIndex`, removed-leader step-down, and commit provenance invariant. -/
  commit : ReconfigCommitInv initCfg sh
  /-- Layer 5: configuration-chain (`GoodConfigLog`) invariant. -/
  config : ReconfigConfigInv initCfg sh

variable {initCfg : RaftConfig P} {sh : ReconfigShadow P V}

/-! ### Coupled strong-induction Leader Completeness and Active-Config Compatibility -/

private abbrev TermLC (initCfg : RaftConfig P) (sh : ReconfigShadow P V) (u : ℕ) : Prop :=
  ∀ t₀ k₀ k_c₀ L_a L_u, t₀ < u → TermCommittedAt initCfg sh t₀ k₀ k_c₀ →
    sh.leaderLog t₀ = some L_a → sh.leaderLog u = some L_u → HasPrefix L_u L_a k₀

private lemma hasPrefix_of_entry_term_gt (hb : ReconfigInvariant initCfg sh) {t' t k k_cfg j : ℕ}
    {c : P} {L L₀ : RLog P V} {e : LogEntry (ReconfigPayload V P)}
    (ih_t : ∀ u < t', TermLC initCfg sh u) (htc : TermCommittedAt initCfg sh t k k_cfg)
    (hL : sh.leaderLog t = some L) (hkt : logTerm L k = t) (hcand : sh.candLog t' c = some L₀)
    (he : logEntry? L₀ j = some e) (hgt : t < e.term) : HasPrefix L₀ L k := by
  obtain ⟨hL₀_good, hcand_lt⟩ := hb.log.cand_goodLog t' c L₀ hcand
  obtain ⟨Le, hLe, _, htk_e⟩ := hL₀_good.term_prefix j e he
  have hLe_p := ih_t e.term (hcand_lt j e he) t k k_cfg L Le hgt htc hL hLe
  have hk_le : k ≤ j := by
    by_contra hlt_k
    have hmono := (hb.log.leader_goodLog e.term Le hLe).1.mono j k (logEntry?_some_pos he)
      (by omega) hLe_p.1
    have h1 : logTerm Le j = e.term := by
      rw [← logTerm_take_of_le le_rfl, ← htk_e, logTerm_take_of_le le_rfl,
        logTerm_eq_of_logEntry?_some he]
    have h2 : logTerm Le k = t := (hasPrefix_logTerm hLe_p).trans hkt
    omega
  exact ⟨le_trans hk_le (logEntry?_some_le he), by
    simpa [List.take_take, Nat.min_eq_left hk_le, hLe_p.2] using congrArg (List.take k) htk_e⟩

private lemma hasPrefix_of_configCompat (hb : ReconfigInvariant initCfg sh) {t' t k k_cfg : ℕ}
    {c : P} {L L₀ : RLog P V} {Q₂ : Finset P} (hlt : t < t')
    (ih_t : ∀ u < t', TermLC initCfg sh u) (htc : TermCommittedAt initCfg sh t k k_cfg)
    (hL : sh.leaderLog t = some L) (hcand : sh.candLog t' c = some L₀)
    (hQ₂ : (activeConfig initCfg L₀).IsQuorum Q₂) (hvotes : ∀ v ∈ Q₂, sh.votedIn t' v = some c)
    (hdisj3 : ∀ v ∈ Q₂, v ∈ sh.leaderVotes t' ∨ ∀ L', sh.leaderLog t' = some L' → HasPrefix L' L k)
    (hcompat : ConfigCompat (activeConfig initCfg (L.take k_cfg)) (activeConfig initCfg L₀)) :
    HasPrefix L₀ L k := by
  have ⟨p, L₁, helec, hL₁, hk1, hk_cfg, hcfg_L, hkt, Q₁, hQ₁, hrep⟩ := htc
  have hEqL : L₁ = L := Option.some.inj (hL₁.symm.trans hL)
  subst L₁
  have hkL : k ≤ L.length := le_trans hk_cfg hcfg_L
  obtain ⟨v, hv⟩ := hcompat Q₁ Q₂ hQ₁ hQ₂
  obtain ⟨hvQ₁, hvQ₂⟩ := Finset.mem_inter.mp hv
  obtain ⟨Lc, Lv, hLc, hLv, hutd⟩ := hb.term.voterLog_inv t' v c (hvotes v hvQ₂)
  rw [← Option.some.inj (hcand.symm.trans hLc)] at hutd
  have hv_pref : HasPrefix Lv L k := by
    rcases hb.repl.replicated_at_vote t' v c Lv (hvotes v hvQ₂) hLv t p L k hlt helec hL hk1 hkL
      hkt (hrep v hvQ₁) with hp | ⟨tm, Lm, h1, h2 | ⟨rfl, hnot⟩, h3, h4⟩
    · exact hp
    · exact absurd (ih_t tm h2 t k k_cfg L Lm h1 htc hL h3) h4
    · exact (hdisj3 v hvQ₂).elim (fun hm => absurd hm hnot) fun hs => absurd (hs Lm h3) h4
  exact hasPrefix_of_logUpToDate_voter (hb.log.cand_goodLog t' c L₀ hcand).1
    (hb.log.voter_goodLog t' v Lv hLv) hL hk1 hkt hv_pref hutd fun e₀ he₀ hgt =>
      hasPrefix_of_entry_term_gt hb ih_t htc hL hkt hcand he₀ hgt

private lemma config_take_eq_of_le_term (hb : ReconfigInvariant initCfg sh) {t' t i₀ t₀ : ℕ}
    {c : P} {L L₀ : RLog P V} {cfg₀ : RaftConfig P} (hlt : t < t')
    (ih_t : ∀ u < t', TermLC initCfg sh u) (hL : sh.leaderLog t = some L)
    (hcand : sh.candLog t' c = some L₀) (he₀ : logEntry? L₀ i₀ = some ⟨t₀, .config cfg₀⟩)
    (ht₀_le : t₀ ≤ t) (hj₀_pos : 0 < lastConfigIndex (L₀.take (i₀ - 1))) :
    L.take (lastConfigIndex (L₀.take (i₀ - 1))) = L₀.take (lastConfigIndex (L₀.take (i₀ - 1))) := by
  set j₀ := lastConfigIndex (L₀.take (i₀ - 1))
  have hj₀_lt : j₀ < i₀ := by
    have := (lastConfigIndex_take_le L₀ (i₀ - 1)).2
    have := logEntry?_some_pos he₀
    omega
  rcases eq_or_lt_of_le ht₀_le with rfl | ht₀_lt
  · obtain ⟨L₁, hL₁, _, htk⟩ := (hb.log.cand_goodLog t' c L₀ hcand).1.term_prefix i₀ _ he₀
    have hEq : L₁ = L := Option.some.inj (hL₁.symm.trans hL)
    subst L₁
    simpa [List.take_take, Nat.min_eq_left hj₀_lt.le] using congrArg (List.take j₀) htk.symm
  · obtain ⟨t_c, k_c, k_cfg, L_c, htc_le, hj_k, htc_c, hLc, htk_c, _⟩ :=
      (hb.config.cand_goodConfig t' c L₀ hcand i₀ t₀ cfg₀ he₀).2 hj₀_pos
    exact (hasPrefix_mono hj_k (ih_t t hlt t_c k_c k_cfg L_c L (lt_of_le_of_lt htc_le ht₀_lt)
      htc_c hLc hL)).2.trans htk_c

private lemma configFromBase_prev {L : RLog P V} (hg : GoodConfigLog initCfg sh L) :
    ConfigFromBase (activeConfig initCfg (L.take (lastConfigIndex L - 1)))
      (activeConfig initCfg L) := by
  rcases Nat.eq_zero_or_pos (lastConfigIndex L) with h0 | hpos
  · rw [h0, Nat.zero_sub, List.take_zero, activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero h0]
    exact Or.inl rfl
  · obtain ⟨t, ht⟩ := logEntry?_lastConfigIndex_of_pos initCfg hpos
    exact Or.inr (hg _ t _ ht).1

omit [DecidableEq P] in
private lemma activeConfig_take_prev_eq (L : RLog P V) :
    activeConfig initCfg (L.take (lastConfigIndex L - 1)) =
      activeConfig initCfg (L.take (lastConfigIndex (L.take (lastConfigIndex L - 1)))) := by
  have h1 := activeConfig_take_of_lastConfigIndex_le initCfg
    (show lastConfigIndex (L.take (lastConfigIndex L - 1)) ≤
      lastConfigIndex (L.take (lastConfigIndex L - 1)) from le_rfl)
  rw [List.take_take, Nat.min_eq_left (lastConfigIndex_take_le L (lastConfigIndex L - 1)).2] at h1
  exact h1.symm

private lemma configCompat_of_le_symm {A B : RLog P V} (hA_good : GoodConfigLog initCfg sh A)
    (hB_good : GoodConfigLog initCfg sh B) (hle : lastConfigIndex A ≤ lastConfigIndex B)
    (hA_sub : 0 < lastConfigIndex A → 0 < lastConfigIndex (A.take (lastConfigIndex A - 1)) →
      B.take (lastConfigIndex (A.take (lastConfigIndex A - 1))) =
        A.take (lastConfigIndex (A.take (lastConfigIndex A - 1))))
    (hB_sub : 0 < lastConfigIndex B → 0 < lastConfigIndex (B.take (lastConfigIndex B - 1)) →
      A.take (lastConfigIndex (B.take (lastConfigIndex B - 1))) =
        B.take (lastConfigIndex (B.take (lastConfigIndex B - 1)))) :
    ConfigCompat (activeConfig initCfg A) (activeConfig initCfg B) := by
  set iA := lastConfigIndex A
  set iB := lastConfigIndex B
  set jB := lastConfigIndex (B.take (iB - 1))
  have hjA_le (hApos : 0 < iA) : lastConfigIndex (A.take (iA - 1)) ≤ jB := by
    rcases Nat.eq_zero_or_pos (lastConfigIndex (A.take (iA - 1))) with h0 | hpos
    · omega
    · obtain ⟨tj, htj⟩ := logEntry?_lastConfigIndex_of_pos initCfg hpos
      have hle1 := (lastConfigIndex_take_le A (iA - 1)).2
      rw [logEntry?_take_of_le hle1] at htj
      exact le_lastConfigIndex_of_take_eq (by omega) (hA_sub hApos hpos) htj
  have hB_base := configFromBase_prev hB_good
  rcases Nat.eq_zero_or_pos jB with hjB0 | hjBpos
  · have hA_base := configFromBase_prev hA_good
    have hjA0 : lastConfigIndex (A.take (iA - 1)) = 0 := by
      rcases Nat.eq_zero_or_pos iA with h0 | hpos
      · simp [h0]
      · exact Nat.eq_zero_of_le_zero (hjB0 ▸ hjA_le hpos)
    rw [activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero hjB0] at hB_base
    rw [activeConfig_eq_initCfg_of_lastConfigIndex_eq_zero hjA0] at hA_base
    exact configCompat_of_same_base hA_base hB_base
  · have hiB_pos : 0 < iB := by
      have := (lastConfigIndex_take_le B (iB - 1)).2
      omega
    obtain ⟨tj, htj⟩ := logEntry?_lastConfigIndex_of_pos initCfg hjBpos
    rw [logEntry?_take_of_le (lastConfigIndex_take_le B (iB - 1)).2] at htj
    have htk := hB_sub hiB_pos hjBpos
    have hactB : activeConfig initCfg (B.take (iB - 1)) = activeConfig initCfg (A.take jB) :=
      (activeConfig_take_prev_eq B).trans (congrArg (activeConfig initCfg) htk.symm)
    have hjB_le_iA : jB ≤ iA :=
      le_trans (le_lastConfigIndex_of_take_eq (le_rfl : jB ≤ jB) htk htj)
        (lastConfigIndex_take_le A jB).1
    rcases eq_or_lt_of_le hjB_le_iA with hEq | hLt
    · rw [← activeConfig_take_of_lastConfigIndex_le initCfg
          (show lastConfigIndex A ≤ iA from le_rfl), ← hEq]
      exact configCompat_of_same_base (Or.inl rfl) (hactB ▸ hB_base)
    · have hjB_le_jA : jB ≤ lastConfigIndex (A.take (iA - 1)) :=
        le_lastConfigIndex_of_take_eq (by omega) htk htj
      have hj_eq : lastConfigIndex (A.take (iA - 1)) = jB :=
        le_antisymm (hjA_le (by omega)) hjB_le_jA
      have hactA : activeConfig initCfg (A.take (iA - 1)) = activeConfig initCfg (A.take jB) :=
        (activeConfig_take_prev_eq A).trans (by rw [hj_eq])
      exact configCompat_of_same_base (hactA ▸ configFromBase_prev hA_good) (hactB ▸ hB_base)

/-- `GoodConfigLog` is closed under taking any list prefix `L.take n`. -/
theorem goodConfigLog_take {L : List (LogEntry (ReconfigPayload V P))}
    (hg : GoodConfigLog initCfg sh L) (n : ℕ) : GoodConfigLog initCfg sh (L.take n) := by
  intro j t_j cfg he
  have hj_n : j ≤ n := by
    have := logEntry?_some_le he
    rw [List.length_take] at this
    omega
  rw [logEntry?_take_of_le hj_n] at he
  have htk1 : (L.take n).take (j - 1) = L.take (j - 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  obtain ⟨hstep, hcomm⟩ := hg j t_j cfg he
  refine ⟨htk1 ▸ hstep, fun hpos => ?_⟩
  rw [htk1] at hpos ⊢
  obtain ⟨t_c, k, k_cfg, L_c, h1, h2, h3, h4, htk, h5⟩ := hcomm hpos
  have hjp : lastConfigIndex (L.take (j - 1)) ≤ n :=
    le_trans (lastConfigIndex_take_le L (j - 1)).2 (by omega)
  exact ⟨t_c, k, k_cfg, L_c, h1, h2, h3, h4, by rw [List.take_take, Nat.min_eq_left hjp, htk], h5⟩

private lemma lk_prev_take_eq (hb : ReconfigInvariant initCfg sh) {t' t k_cfg : ℕ}
    {L L₀ : RLog P V} (hlt : t < t') (hL : sh.leaderLog t = some L)
    (ih_n : ∀ m < lastConfigIndex (L.take k_cfg), ∀ t_c k_c k_cfg_c L_c,
      lastConfigIndex (L_c.take k_cfg_c) = m → t_c < t' →
      TermCommittedAt initCfg sh t_c k_c k_cfg_c → sh.leaderLog t_c = some L_c →
      HasPrefix L₀ L_c k_c)
    (hi_pos : 0 < lastConfigIndex (L.take k_cfg))
    (hj_pos : 0 < lastConfigIndex ((L.take k_cfg).take (lastConfigIndex (L.take k_cfg) - 1))) :
    let j := lastConfigIndex ((L.take k_cfg).take (lastConfigIndex (L.take k_cfg) - 1))
    L₀.take j = (L.take k_cfg).take j := by
  intro j
  have hi_k := (lastConfigIndex_take_le L k_cfg).2
  have htk1 : (L.take k_cfg).take (lastConfigIndex (L.take k_cfg) - 1) =
      L.take (lastConfigIndex (L.take k_cfg) - 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hj_lt : j < lastConfigIndex (L.take k_cfg) := by
    have := (lastConfigIndex_take_le (L.take k_cfg) (lastConfigIndex (L.take k_cfg) - 1)).2
    omega
  obtain ⟨t_L, ht_L⟩ := logEntry?_lastConfigIndex_of_pos initCfg hi_pos
  rw [logEntry?_take_of_le hi_k] at ht_L
  have ht_L_le : t_L ≤ t := (hb.log.leader_goodLog t L hL).2 _ _ ht_L
  obtain ⟨t_c, k_c, k_cfg_c, L_c, htc_le, hj_k, htc_c, hLc, htk_c, hlast_c⟩ :=
    (hb.config.leader_goodConfig t L hL _ t_L _ ht_L).2 (htk1 ▸ hj_pos)
  have hj_eq : lastConfigIndex (L.take (lastConfigIndex (L.take k_cfg) - 1)) = j :=
    congrArg lastConfigIndex htk1.symm
  have hp := hasPrefix_mono (hj_eq ▸ hj_k) (ih_n j hj_lt t_c k_c k_cfg_c L_c
    (hlast_c.trans hj_eq) (by omega) htc_c hLc)
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact hp.2.trans (hj_eq ▸ htk_c)

private lemma cand_hasPrefix_of_committed_inner (hb : ReconfigInvariant initCfg sh) {t' : ℕ}
    {c : P} {L₀ : RLog P V} {Q₂ : Finset P} (ih_t : ∀ u < t', TermLC initCfg sh u)
    (hcand : sh.candLog t' c = some L₀) (hQ₂ : (activeConfig initCfg L₀).IsQuorum Q₂)
    (hvotes : ∀ v ∈ Q₂, sh.votedIn t' v = some c)
    (hdisj3 : ∀ v ∈ Q₂, v ∈ sh.leaderVotes t' ∨ TermLC initCfg sh t') :
    ∀ n t k k_cfg L, lastConfigIndex (L.take k_cfg) = n → t < t' →
      TermCommittedAt initCfg sh t k k_cfg → sh.leaderLog t = some L → HasPrefix L₀ L k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro t k k_cfg L hn hlt htc hL
    have ⟨_, L₁, _, hL₁, _, hk_cfg, _, hkt, _⟩ := htc
    have hEq : L₁ = L := Option.some.inj (hL₁.symm.trans hL)
    subst L₁
    by_cases hgt_e : ∃ j e, logEntry? L₀ j = some e ∧ t < e.term
    · obtain ⟨j, e, he, hgt⟩ := hgt_e
      exact hasPrefix_of_entry_term_gt hb ih_t htc hL hkt hcand he hgt
    · push Not at hgt_e
      have hLk_sub := lk_prev_take_eq hb hlt hL (hn ▸ ih_n)
      have hL₀_sub_L (hi_pos : 0 < lastConfigIndex L₀)
          (hj_pos : 0 < lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) :
          L.take (lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) =
            L₀.take (lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) := by
        obtain ⟨t₀, ht₀⟩ := logEntry?_lastConfigIndex_of_pos initCfg hi_pos
        exact config_take_eq_of_le_term hb hlt ih_t hL hcand ht₀ (hgt_e _ _ ht₀) hj_pos
      have hgo (hc : ConfigCompat (activeConfig initCfg (L.take k_cfg))
          (activeConfig initCfg L₀)) :=
        hasPrefix_of_configCompat hb hlt ih_t htc hL hcand hQ₂ hvotes
          (fun v hv => (hdisj3 v hv).imp id fun f L' hL' => f t k k_cfg L L' hlt htc hL hL') hc
      by_cases hjk : lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1)) ≤ k_cfg
      · have hL₀_sub (hi : 0 < lastConfigIndex L₀)
            (hj : 0 < lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) :
            (L.take k_cfg).take (lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) =
              L₀.take (lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1))) := by
          rw [List.take_take, Nat.min_eq_left hjk]
          exact hL₀_sub_L hi hj
        rcases le_or_gt (lastConfigIndex L₀) (lastConfigIndex (L.take k_cfg)) with hle | hgt
        · exact hgo (configCompat_symm (configCompat_of_le_symm
            (hb.config.cand_goodConfig t' c L₀ hcand)
            (goodConfigLog_take (hb.config.leader_goodConfig t L hL) k_cfg) hle hL₀_sub hLk_sub))
        · exact hgo (configCompat_of_le_symm
            (goodConfigLog_take (hb.config.leader_goodConfig t L hL) k_cfg)
            (hb.config.cand_goodConfig t' c L₀ hcand) hgt.le hLk_sub hL₀_sub)
      · have hj₀_lt := (lastConfigIndex_take_le L₀ (lastConfigIndex L₀ - 1)).2
        have htk := hL₀_sub_L (by omega) (by omega)
        exact ⟨le_trans (by omega) (lastConfigIndex_le_length L₀), by
          simpa [List.take_take,
            Nat.min_eq_left (by omega : k ≤ lastConfigIndex (L₀.take (lastConfigIndex L₀ - 1)))]
            using congrArg (List.take k) htk.symm⟩

/-- Strong-induction Leader Completeness over `ReconfigInvariant`: every entry directly committed
under its active configuration in term `t` is present (with matching prefix) in the log of every
leader for every strictly higher term `t' > t`. -/
theorem reconfig_leaderCompleteness_of_inv (hb : ReconfigInvariant initCfg sh) :
    ∀ t' t k k_cfg L L', t < t' → TermCommittedAt initCfg sh t k k_cfg →
      sh.leaderLog t = some L → sh.leaderLog t' = some L' → HasPrefix L' L k := by
  intro t'
  induction t' using Nat.strong_induction_on with
  | ind t' ih =>
    intro t k k_cfg L L' hlt htc hL hL'
    obtain ⟨q, hq_el⟩ := hb.term.leaderLog_elected t' L' hL'
    obtain ⟨_, _, ⟨L₀, L₁, hcand, hL₁, hpref₀⟩, hQ₂, hvotes⟩ := hb.term.elected_inv t' q hq_el
    rw [hcand] at hQ₂
    have hEq : L₁ = L' := Option.some.inj (hL₁.symm.trans hL')
    subst L₁
    exact hasPrefix_of_prefix hpref₀ (cand_hasPrefix_of_committed_inner hb ih hcand hQ₂ hvotes
      (fun _ hv => Or.inl hv) _ t k k_cfg L rfl hlt htc hL)

private lemma configCompat_of_winning_cands (hb : ReconfigInvariant initCfg sh) {t : ℕ} {p q : P}
    {L_p L_q : RLog P V} {Q_p Q_q : Finset P} (hc_p : sh.candLog t p = some L_p)
    (hQ_p : (activeConfig initCfg L_p).IsQuorum Q_p) (hv_p : ∀ v ∈ Q_p, sh.votedIn t v = some p)
    (hc_q : sh.candLog t q = some L_q) (hQ_q : (activeConfig initCfg L_q).IsQuorum Q_q)
    (hv_q : ∀ v ∈ Q_q, sh.votedIn t v = some q) :
    ConfigCompat (activeConfig initCfg L_p) (activeConfig initCfg L_q) := by
  have hsub (a b : P) (La Lb : RLog P V) (Qb : Finset P)
      (hca : sh.candLog t a = some La) (hcb : sh.candLog t b = some Lb)
      (hQb : (activeConfig initCfg Lb).IsQuorum Qb) (hvb : ∀ v ∈ Qb, sh.votedIn t v = some b)
      (hi : 0 < lastConfigIndex La) (hj : 0 < lastConfigIndex (La.take (lastConfigIndex La - 1))) :
      Lb.take (lastConfigIndex (La.take (lastConfigIndex La - 1))) =
        La.take (lastConfigIndex (La.take (lastConfigIndex La - 1))) := by
    obtain ⟨t_a, ht_a⟩ := logEntry?_lastConfigIndex_of_pos initCfg hi
    have ht_lt : t_a < t := (hb.log.cand_goodLog t a La hca).2 _ _ ht_a
    obtain ⟨t_c, k_c, k_cfg, L_c, htc_le, hj_k, htc_c, hLc, htk_c, _⟩ :=
      (hb.config.cand_goodConfig t a La hca _ t_a _ ht_a).2 hj
    have hp := cand_hasPrefix_of_committed_inner hb
      (fun u _ => reconfig_leaderCompleteness_of_inv hb u) hcb hQb hvb
      (fun _ _ => Or.inr (reconfig_leaderCompleteness_of_inv hb t))
      _ t_c k_c k_cfg L_c rfl (lt_of_le_of_lt htc_le ht_lt) htc_c hLc
    exact (hasPrefix_mono hj_k hp).2.trans htk_c
  rcases le_or_gt (lastConfigIndex L_p) (lastConfigIndex L_q) with hle | hgt
  · exact configCompat_of_le_symm (hb.config.cand_goodConfig t p L_p hc_p)
      (hb.config.cand_goodConfig t q L_q hc_q) hle
      (hsub p q L_p L_q Q_q hc_p hc_q hQ_q hv_q) (hsub q p L_q L_p Q_p hc_q hc_p hQ_p hv_p)
  · exact configCompat_symm (configCompat_of_le_symm (hb.config.cand_goodConfig t q L_q hc_q)
      (hb.config.cand_goodConfig t p L_p hc_p) hgt.le
      (hsub q p L_q L_p Q_p hc_q hc_p hQ_p hv_p) (hsub p q L_p L_q Q_q hc_p hc_q hQ_q hv_q))

/-- When candidate `p` holds a winning quorum of granted votes in its active configuration, no
leader has yet been elected in `p`'s term. -/
theorem reconfig_becomeLeader_elected_none (hb : ReconfigInvariant initCfg sh) {p : P}
    (hrc : (sh.state.servers p).role = .candidate)
    (hQ : (activeConfig initCfg (sh.state.servers p).log).IsQuorum
      (sh.state.servers p).votesGranted) :
    sh.elected (sh.state.servers p).currentTerm = none := by
  obtain ⟨_, _, hel_ne, ⟨L_p, hLp⟩, hv_p⟩ := hb.term.cand_inv p hrc
  have hlog_p := hb.term.candLog_eq hrc hLp
  cases h : sh.elected (sh.state.servers p).currentTerm with
  | none => rfl
  | some q =>
    obtain ⟨_, _, ⟨L_q, _, hLq, _, _⟩, hQq, hv_q⟩ := hb.term.elected_inv _ q h
    rw [hLq] at hQq
    obtain ⟨v, hv⟩ := configCompat_of_winning_cands hb hLp (hlog_p ▸ hQ) hv_p hLq hQq hv_q _ _
      (hlog_p ▸ hQ) hQq
    obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
    exact (hel_ne (Option.some.inj ((hv_p v hv1).symm.trans (hv_q v hv2)) ▸ h)).elim

/-- Same-term active-configuration quorum compatibility: under `ReconfigInvariant`, any two servers
`p, q` in the same term `t` capable of making a decision (either leading in term `t` or holding a
winning vote quorum in their active configuration in term `t`) must be equal (`p = q`), and any
quorums of their active configurations intersect. -/
theorem reconfig_same_term_quorum_compat (hinv : ReconfigInvariant initCfg sh) {p q : P} {t : ℕ}
    (hp_term : (sh.state.servers p).currentTerm = t)
    (hq_term : (sh.state.servers q).currentTerm = t)
    (hp_dec : (sh.state.servers p).role = .leader ∨
      ((sh.state.servers p).role = .candidate ∧
        (activeConfig initCfg (sh.state.servers p).log).IsQuorum
          (sh.state.servers p).votesGranted))
    (hq_dec : (sh.state.servers q).role = .leader ∨
      ((sh.state.servers q).role = .candidate ∧
        (activeConfig initCfg (sh.state.servers q).log).IsQuorum
          (sh.state.servers q).votesGranted))
    {Q₁ Q₂ : Finset P}
    (hQ₁ : (activeConfig initCfg (sh.state.servers p).log).IsQuorum Q₁)
    (hQ₂ : (activeConfig initCfg (sh.state.servers q).log).IsQuorum Q₂) :
    p = q ∧ (Q₁ ∩ Q₂).Nonempty := by
  have hpq : p = q := by
    rcases hp_dec with hpl | ⟨hpc, hpQ⟩
    · rcases hq_dec with hql | ⟨hqc, hqQ⟩
      · exact Option.some.inj ((hp_term ▸ hinv.term.leader_elected hpl).symm.trans
          (hq_term ▸ hinv.term.leader_elected hql))
      · cases (hq_term ▸ reconfig_becomeLeader_elected_none hinv hqc hqQ).symm.trans
          (hp_term ▸ hinv.term.leader_elected hpl)
    · rcases hq_dec with hql | ⟨hqc, hqQ⟩
      · cases (hp_term ▸ reconfig_becomeLeader_elected_none hinv hpc hpQ).symm.trans
          (hq_term ▸ hinv.term.leader_elected hql)
      · obtain ⟨_, _, _, ⟨Lp, hLp⟩, hvp⟩ := hinv.term.cand_inv p hpc
        obtain ⟨_, _, _, ⟨Lq, hLq⟩, hvq⟩ := hinv.term.cand_inv q hqc
        have hlogp := hinv.term.candLog_eq hpc hLp
        have hlogq := hinv.term.candLog_eq hqc hLq
        obtain ⟨v, hv⟩ := configCompat_of_winning_cands hinv
          (hp_term ▸ hLp) (hlogp ▸ hpQ) (hp_term ▸ hvp)
          (hq_term ▸ hLq) (hlogq ▸ hqQ) (hq_term ▸ hvq) _ _ (hlogp ▸ hpQ) (hlogq ▸ hqQ)
        obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp hv
        exact Option.some.inj ((hp_term ▸ hvp v hv1).symm.trans (hq_term ▸ hvq v hv2))
  subst hpq
  exact ⟨rfl, configCompat_of_same_base (Or.inl rfl) (Or.inl rfl) Q₁ Q₂ hQ₁ hQ₂⟩

/-- Every non-`advanceCommitIndex` enabled projected transition satisfies `ShadowStepHyp` for
dynamic active-configuration quorums under `ReconfigInvariant`. -/
theorem rshShadowStepHyp [Fintype P] (hb : ReconfigInvariant initCfg sh)
    {act' : RaftAction P (ReconfigPayload V P)} (hen : ReconfigShadowEnabled initCfg sh act') :
    ShadowStepHyp
      (fun oL Q => oL.elim False fun L => (activeConfig initCfg L).IsQuorum Q) sh act' where
  recvRV _ _ _ _ _ h := by
    subst h
    exact hen
  recvRVReply _ _ _ h := by
    subst h
    exact hen
  becomeLeader _ h := by
    subst h
    exact ⟨hen.1, hen.2.2, reconfig_becomeLeader_elected_none hb hen.1 hen.2.2⟩
  clientRequest _ _ h := by
    subst h
    exact rshEnabled_clientRequest_leader hen
  sendAE _ _ _ h := by
    subst h
    exact hen.1
  recvAE _ _ _ _ _ _ _ h := by
    subst h
    exact hen.2
  recvAEReply _ _ _ _ _ h := by
    subst h
    exact hen

end CoupledCore

end Cslib.Distributed.Raft
