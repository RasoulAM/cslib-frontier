/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Defs
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Semantics.LTS.PartialStep
import CslibFrontier.Foundations.Semantics.LTS.TransitionSpec
import Mathlib.Data.Fintype.EquivFin

/-!
# Partition-Cut Impossibility Step over `CommitProtocol`

This module defines asynchronous point-to-point atomic commit protocols (`CommitProtocol` with
`NormalStep` and group-informed `TimeoutStep`) subject to cross-group message erasure `cutCfg` and
proves that no protocol satisfies `CommitProtocol.IsPartitionCutResilient G₁ G₂` for any nonempty
disjoint groups `(G₁, G₂)` (`not_nonblocking_atomicCommit_of_partitionCut`,
`not_exists_partitionCutResilient_atomicCommit`), as an intermediate step after
[SkeenStonebraker1983], §V-A, Theorem 4 (p. 225) and Appendix Proof of Theorem 4 (p. 227), not the
cited crash-recovery endpoint (#7289).

## Main definitions

* `Cslib.Distributed.AtomicCommit.CommitEnvelope`,
  `Cslib.Distributed.AtomicCommit.CommitConfig`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol`: asynchronous point-to-point commit protocol with
  group-informed partition-timeout steps.
* `Cslib.Distributed.AtomicCommit.intraMsgs`, `Cslib.Distributed.AtomicCommit.cutCfg`:
  intra-group message filter and cross-partition message erasure.
* `Cslib.Distributed.AtomicCommit.PartitionState`,
  `Cslib.Distributed.AtomicCommit.PartitionAction`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.lts`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.IsPartitionCutResilient`: operational `cutCfg`
  partition `LTS` and partition-cut resilience predicate.

## Main results

* `Cslib.Distributed.AtomicCommit.cutCfg_comm`,
  `Cslib.Distributed.AtomicCommit.CommitProtocol.IsPartitionCutResilient.symm`: symmetry of
  `cutCfg` and `IsPartitionCutResilient` in `(G₁, G₂)`.
* `Cslib.Distributed.AtomicCommit.not_nonblocking_atomicCommit_of_partitionCut`: partition-cut
  impossibility step over `CommitProtocol` for any nonempty disjoint `(G₁, G₂)`.
* `Cslib.Distributed.AtomicCommit.not_exists_partitionCutResilient_atomicCommit`: for
  `2 ≤ Fintype.card P`, no `CommitProtocol` satisfies `IsPartitionCutResilient` across all simple
  two-way partitions.

## References

* [D. Skeen, M. Stonebraker, *A Formal Model of Crash Recovery in a Distributed
  System*][SkeenStonebraker1983]
-/

public section

namespace Cslib.Distributed.AtomicCommit

open Cslib

/-! ### Partition-cut impossibility step over `CommitProtocol` -/

/-- Point-to-point network message envelope from `src` to `dest` carrying `payload`. -/
@[ext]
structure CommitEnvelope (P M : Type*) where
  /-- Sender site. -/
  src : P
  /-- Recipient site. -/
  dest : P
  /-- Protocol message payload. -/
  payload : M
  deriving @[expose] DecidableEq, Repr

/-- Global configuration of an asynchronous message-passing commit protocol. -/
structure CommitConfig (P S M : Type*) where
  /-- Local state of each site. -/
  localState : P → S
  /-- Multiset of in-flight network envelopes. -/
  msgs : Multiset (CommitEnvelope P M)

/-- General asynchronous point-to-point atomic commit protocol over process set `P`, local state
type `S`, and message payload type `M` ([SkeenStonebraker1983], §§III and V, pp. 220–225).

The specification permits arbitrary (possibly infinite) state and message spaces, nondeterministic
local transitions, and partition-timeout transitions informed of the reachable group `G`. -/
structure CommitProtocol (P S M : Type*) where
  /-- Initial local state of site `p` given its own initial vote `v`. -/
  init : P → Vote → S
  /-- Irreversible decision readout of site `p` in local state `s`. -/
  decision : P → S → Option Decision
  /-- No site has decided in its initial state. -/
  init_undecided : ∀ p v, decision p (init p v) = none
  /-- Normal single-site step relation `NormalStep p s recv s' out`: site `p` in state `s`
  processes `recv` (`none` for a spontaneous step or `some e` for an incoming message) and moves to
  `s'` while emitting outgoing messages `out`. -/
  NormalStep : P → S → Option (CommitEnvelope P M) → S → Multiset (CommitEnvelope P M) → Prop
  /-- Partition-timeout step relation `TimeoutStep p G s s' out`: when isolated inside group `G`,
  site `p ∈ G` may take a timeout transition to `s'` and emit intra-group messages `out`. -/
  TimeoutStep : P → Finset P → S → S → Multiset (CommitEnvelope P M) → Prop
  /-- Decisions are write-once along normal transitions. -/
  normal_decision_stable :
    ∀ {p s recv s' out d}, NormalStep p s recv s' out → decision p s = some d →
      decision p s' = some d
  /-- Decisions are write-once along timeout transitions. -/
  timeout_decision_stable :
    ∀ {p G s s' out d}, TimeoutStep p G s s' out → decision p s = some d →
      decision p s' = some d

/-- Filter a message multiset to envelopes internal to a site group `G` (`src ∈ G ∧ dest ∈ G`). -/
@[expose] def intraMsgs {P M : Type*} [DecidableEq P] (G : Finset P)
    (ms : Multiset (CommitEnvelope P M)) : Multiset (CommitEnvelope P M) :=
  ms.filter (fun e => e.src ∈ G ∧ e.dest ∈ G)

/-- Erase cross-partition messages upon a partition into `(G₁, G₂)`, keeping intra-`G₁` and
intra-`G₂` messages while leaving all local states unchanged ([SkeenStonebraker1983], §V-A,
p. 225). -/
@[expose] def cutCfg {P S M : Type*} [DecidableEq P] (G₁ G₂ : Finset P)
    (cfg : CommitConfig P S M) : CommitConfig P S M where
  localState := cfg.localState
  msgs := intraMsgs G₁ cfg.msgs + intraMsgs G₂ cfg.msgs

/-- Cross-partition message erasure is symmetric in `(G₁, G₂)`. -/
theorem cutCfg_comm {P S M : Type*} [DecidableEq P] (G₁ G₂ : Finset P)
    (cfg : CommitConfig P S M) : cutCfg G₁ G₂ cfg = cutCfg G₂ G₁ cfg := by
  simp only [cutCfg, Multiset.add_comm]

/-- Global state of a `CommitProtocol` before (`partitioned = false`) and after
(`partitioned = true`) a two-group network partition. -/
structure PartitionState (P S M : Type*) where
  /-- Whether the network partition has occurred. -/
  partitioned : Bool
  /-- Underlying local states and in-flight message buffer. -/
  cfg : CommitConfig P S M

/-- Transition labels of the partitioned `CommitProtocol` `LTS`. -/
inductive PartitionAction (P M : Type*) where
  /-- Pre-partition single-site step by `p`. -/
  | normal (p : P) (recv : Option (CommitEnvelope P M))
  /-- Occurrence of the network partition `(G₁, G₂)` with loss of cross-group messages. -/
  | cutPartition
  /-- Post-partition intra-group step within `G₁` (`side = false`) or `G₂` (`side = true`). -/
  | groupStep (side : Bool) (p : P) (recv : Option (CommitEnvelope P M))
  deriving @[expose] DecidableEq, Repr

namespace CommitProtocol

variable {P S M : Type*} [DecidableEq P] [DecidableEq M]

/-- Decision vector of a `CommitConfig`. -/
@[expose] def configDecision (π : CommitProtocol P S M) (cfg : CommitConfig P S M) (p : P) :
    Option Decision :=
  π.decision p (cfg.localState p)

/-- Initial pre-partition configuration on vote profile `votes`. -/
@[expose] def initConfig (π : CommitProtocol P S M) (votes : P → Vote) : CommitConfig P S M where
  localState := fun p => π.init p (votes p)
  msgs := 0

/-- Initial `PartitionState` on vote profile `votes`. -/
@[expose] def start (π : CommitProtocol P S M) (votes : P → Vote) : PartitionState P S M where
  partitioned := false
  cfg := π.initConfig votes

/-- Single pre-partition step executed by site `p` on `CommitConfig`. -/
@[expose] def ConfigNormalStep (π : CommitProtocol P S M) (p : P)
    (recv : Option (CommitEnvelope P M)) (cfg cfg' : CommitConfig P S M) : Prop :=
  ∃ s' out,
    (∀ m ∈ out, m.src = p) ∧
    π.NormalStep p (cfg.localState p) recv s' out ∧
    match recv with
    | none =>
      cfg' = { localState := Function.update cfg.localState p s', msgs := cfg.msgs + out }
    | some e =>
      e ∈ cfg.msgs ∧ e.dest = p ∧
      cfg' = { localState := Function.update cfg.localState p s', msgs := cfg.msgs.erase e + out }

/-- Single isolated step executed by site `p ∈ G` during a partition isolating `G`: either an
intra-`G` normal transition or a `TimeoutStep p G` transition. -/
@[expose] def GroupStepOn (π : CommitProtocol P S M) (G : Finset P) (p : P)
    (recv : Option (CommitEnvelope P M)) (cfg cfg' : CommitConfig P S M) : Prop :=
  p ∈ G ∧
  ∃ s' out,
    (∀ m ∈ out, m.src = p) ∧
    match recv with
    | none =>
      (π.NormalStep p (cfg.localState p) none s' out ∨
        π.TimeoutStep p G (cfg.localState p) s' out) ∧
      cfg' = { localState := Function.update cfg.localState p s', msgs := cfg.msgs + out }
    | some e =>
      e ∈ cfg.msgs ∧ e.src ∈ G ∧ e.dest = p ∧
      π.NormalStep p (cfg.localState p) (some e) s' out ∧
      cfg' = { localState := Function.update cfg.localState p s', msgs := cfg.msgs.erase e + out }

/-- Reflexive-transitive closure of pre-partition `ConfigNormalStep` transitions. -/
inductive NormalSteps (π : CommitProtocol P S M) :
    CommitConfig P S M → CommitConfig P S M → Prop where
  | refl (cfg : CommitConfig P S M) : π.NormalSteps cfg cfg
  | tail {cfg₁ cfg₂ cfg₃ : CommitConfig P S M} {p : P} {recv : Option (CommitEnvelope P M)} :
    π.NormalSteps cfg₁ cfg₂ → π.ConfigNormalStep p recv cfg₂ cfg₃ → π.NormalSteps cfg₁ cfg₃

/-- Reflexive-transitive closure of isolated post-partition `GroupStepOn G` transitions. -/
inductive GroupSteps (π : CommitProtocol P S M) (G : Finset P) :
    CommitConfig P S M → CommitConfig P S M → Prop where
  | refl (cfg : CommitConfig P S M) : π.GroupSteps G cfg cfg
  | stepL {cfg₁ cfg₂ cfg₃ : CommitConfig P S M} {p : P} {recv : Option (CommitEnvelope P M)} :
    π.GroupStepOn G p recv cfg₁ cfg₂ → π.GroupSteps G cfg₂ cfg₃ → π.GroupSteps G cfg₁ cfg₃

/-- Operational `Cslib.LTS` of `π` subject to a two-group network partition `(G₁, G₂)`. -/
@[expose] def lts (π : CommitProtocol P S M) (G₁ G₂ : Finset P) :
    LTS (PartitionState P S M) (PartitionAction P M) where
  Tr s act s' :=
    match act with
    | .normal p recv =>
      s.partitioned = false ∧ s'.partitioned = false ∧ π.ConfigNormalStep p recv s.cfg s'.cfg
    | .cutPartition =>
      s.partitioned = false ∧ s' = { partitioned := true, cfg := cutCfg G₁ G₂ s.cfg }
    | .groupStep side p recv =>
      s.partitioned = true ∧ s'.partitioned = true ∧
      π.GroupStepOn (if side then G₂ else G₁) p recv s.cfg s'.cfg

/-- Partition-cut resilience predicate for `CommitProtocol` under cross-group message erasure
`cutCfg` (step after [SkeenStonebraker1983], §V-A, pp. 224–225, without crash-recovery states or a
`3PC` instantiation; #7289): protocol `π` satisfies partition-cut resilience on `(G₁, G₂)` if:
1. (`AC1`) every reachable state of `π.lts G₁ G₂` satisfies `UniformAgreement`,
2. (`AC2`) every reachable state of `π.lts G₁ G₂` satisfies `AbortValidity`,
3. (`AC3`) on all-`.yes` votes, a partition-free execution reaches `AllDecided _ .commit`,
4. (isolated termination) from every partition-free reachable state `cfg`, after `cutCfg G₁ G₂ cfg`
   erases cross-group messages, both `G₁` and `G₂` can independently reach decisions on all of
   their respective sites via isolated `GroupSteps`. -/
structure IsPartitionCutResilient (π : CommitProtocol P S M) (G₁ G₂ : Finset P) : Prop where
  /-- `AC1` Uniform Agreement across all reachable pre- and post-partition states. -/
  agreement : ∀ votes s, (π.lts G₁ G₂).CanReach (π.start votes) s →
    UniformAgreement (π.configDecision s.cfg)
  /-- `AC2` Abort Validity across all reachable pre- and post-partition states. -/
  abortValidity : ∀ votes s, (π.lts G₁ G₂).CanReach (π.start votes) s →
    AbortValidity votes (π.configDecision s.cfg)
  /-- `AC3` Commit Nontriviality on partition-free all-`.yes` runs. -/
  failureFreeCommit : ∃ cfg, π.NormalSteps (π.initConfig (fun _ => .yes)) cfg ∧
    AllDecided (π.configDecision cfg) .commit
  /-- Non-blocking independent termination of each isolated group `G₁` and `G₂`. -/
  nonblockingPartition : ∀ votes cfg, π.NormalSteps (π.initConfig votes) cfg →
    (∃ cfg₁, π.GroupSteps G₁ (cutCfg G₁ G₂ cfg) cfg₁ ∧
      ∀ p ∈ G₁, (π.decision p (cfg₁.localState p)).isSome = true) ∧
    (∃ cfg₂, π.GroupSteps G₂ (cutCfg G₁ G₂ cfg) cfg₂ ∧
      ∀ q ∈ G₂, (π.decision q (cfg₂.localState q)).isSome = true)

/-! #### Indistinguishability, commutation, and discrete-continuity crossing proof -/

private def GroupViewEq (G : Finset P) (c₁ c₂ : CommitConfig P S M) : Prop :=
  (∀ p ∈ G, c₁.localState p = c₂.localState p) ∧ intraMsgs G c₁.msgs = intraMsgs G c₂.msgs

omit [DecidableEq M] in
private theorem GroupViewEq.refl (G : Finset P) (c : CommitConfig P S M) :
    GroupViewEq G c c :=
  ⟨fun _ _ => rfl, rfl⟩

omit [DecidableEq M] in
private theorem GroupViewEq.symm {G : Finset P} {c₁ c₂ : CommitConfig P S M}
    (h : GroupViewEq G c₁ c₂) : GroupViewEq G c₂ c₁ :=
  ⟨fun p hp => (h.1 p hp).symm, h.2.symm⟩

omit [DecidableEq M] in
private theorem GroupViewEq.trans {G : Finset P} {c₁ c₂ c₃ : CommitConfig P S M}
    (h₁ : GroupViewEq G c₁ c₂) (h₂ : GroupViewEq G c₂ c₃) : GroupViewEq G c₁ c₃ :=
  ⟨fun p hp => (h₁.1 p hp).trans (h₂.1 p hp), h₁.2.trans h₂.2⟩

omit [DecidableEq M] in
private theorem intraMsgs_add (G : Finset P) (a b : Multiset (CommitEnvelope P M)) :
    intraMsgs G (a + b) = intraMsgs G a + intraMsgs G b :=
  Multiset.filter_add _ _ _

private theorem intraMsgs_erase_of_pos {G : Finset P} {ms : Multiset (CommitEnvelope P M)}
    {e : CommitEnvelope P M} (he : e ∈ ms) (hG : e.src ∈ G ∧ e.dest ∈ G) :
    intraMsgs G (ms.erase e) = (intraMsgs G ms).erase e := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
  simp [intraMsgs, hG]

private theorem intraMsgs_erase_of_neg {G : Finset P} {ms : Multiset (CommitEnvelope P M)}
    {e : CommitEnvelope P M} (he : e ∈ ms) (hG : ¬(e.src ∈ G ∧ e.dest ∈ G)) :
    intraMsgs G (ms.erase e) = intraMsgs G ms := by
  rcases Multiset.exists_cons_of_mem he with ⟨t, rfl⟩
  simp [intraMsgs, hG]

omit [DecidableEq M] in
private theorem intraMsgs_eq_zero_of_src_notMem {G : Finset P} {p : P} (hp : p ∉ G)
    {out : Multiset (CommitEnvelope P M)} (hout : ∀ m ∈ out, m.src = p) :
    intraMsgs G out = 0 :=
  Multiset.filter_eq_nil.mpr fun m hm hmem => hp (hout m hm ▸ hmem.1)

/-- Any step by a process `p ∉ G` leaves `G`'s local states and `intraMsgs G` completely
unchanged. -/
private theorem groupViewEq_of_step_outside {G : Finset P} {p : P} (hp : p ∉ G)
    {cfg : CommitConfig P S M} {s' : S} {out : Multiset (CommitEnvelope P M)}
    (hout : ∀ m ∈ out, m.src = p) :
    GroupViewEq G cfg
      { localState := Function.update cfg.localState p s', msgs := cfg.msgs + out } ∧
    ∀ {e : CommitEnvelope P M}, e ∈ cfg.msgs → e.dest = p →
      GroupViewEq G cfg
        { localState := Function.update cfg.localState p s', msgs := cfg.msgs.erase e + out } := by
  have hloc : ∀ q ∈ G, cfg.localState q = Function.update cfg.localState p s' q := fun q hq =>
    (Function.update_of_ne (ne_of_mem_of_not_mem hq hp) _ _).symm
  have hout0 : intraMsgs G out = 0 := intraMsgs_eq_zero_of_src_notMem hp hout
  refine ⟨⟨hloc, by simp only [intraMsgs_add, hout0, Multiset.add_zero]⟩,
    fun he hdest => ⟨hloc, ?_⟩⟩
  simp only [intraMsgs_add, hout0, Multiset.add_zero,
    intraMsgs_erase_of_neg he fun h => hp (hdest ▸ h.2)]

private theorem groupViewEq_of_normalStep_outside {π : CommitProtocol P S M} {G : Finset P}
    {p : P} (hp : p ∉ G) {recv : Option (CommitEnvelope P M)} {cfg cfg' : CommitConfig P S M}
    (hstep : π.ConfigNormalStep p recv cfg cfg') : GroupViewEq G cfg cfg' := by
  rcases hstep with ⟨s', out, hout, _, hrec⟩
  have ⟨hnone, hsome⟩ := groupViewEq_of_step_outside (cfg := cfg) (s' := s') hp hout
  rcases recv with _ | e
  · exact hrec ▸ hnone
  · exact hrec.2.2 ▸ hsome hrec.1 hrec.2.1

private theorem groupViewEq_of_groupStep_disjoint {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    (hdisj : Disjoint G₁ G₂) {p : P} {recv : Option (CommitEnvelope P M)}
    {cfg cfg' : CommitConfig P S M} (hstep : π.GroupStepOn G₁ p recv cfg cfg') :
    GroupViewEq G₂ cfg cfg' := by
  rcases hstep with ⟨hp₁, s', out, hout, hrec⟩
  have ⟨hnone, hsome⟩ :=
    groupViewEq_of_step_outside (cfg := cfg) (s' := s') (Finset.disjoint_left.mp hdisj hp₁) hout
  rcases recv with _ | e
  · exact hrec.2 ▸ hnone
  · exact hrec.2.2.2.2 ▸ hsome hrec.1 hrec.2.2.1

omit [DecidableEq M] in
private theorem groupViewEq_cutCfg_left (G₁ G₂ : Finset P) (hdisj : Disjoint G₁ G₂)
    (cfg : CommitConfig P S M) : GroupViewEq G₁ (cutCfg G₁ G₂ cfg) cfg := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have h2 : intraMsgs G₁ (intraMsgs G₂ cfg.msgs) = 0 := Multiset.filter_eq_nil.mpr
    fun e he h => Finset.disjoint_left.mp hdisj h.1 (Multiset.mem_filter.mp he).2.1
  dsimp only [cutCfg]
  rw [intraMsgs_add, h2, Multiset.add_zero]
  simp only [intraMsgs, Multiset.filter_filter, and_self]

omit [DecidableEq M] in
private theorem groupViewEq_cutCfg_right (G₁ G₂ : Finset P) (hdisj : Disjoint G₁ G₂)
    (cfg : CommitConfig P S M) : GroupViewEq G₂ (cutCfg G₁ G₂ cfg) cfg := by
  rw [cutCfg_comm]
  exact groupViewEq_cutCfg_left G₂ G₁ hdisj.symm cfg

/-- Single-step simulation of `GroupStepOn G` across `GroupViewEq G`. -/
private theorem groupStepOn_congr {π : CommitProtocol P S M} {G : Finset P} {p : P}
    {recv : Option (CommitEnvelope P M)} {c₁ c₁' c₂ : CommitConfig P S M}
    (hstep : π.GroupStepOn G p recv c₁ c₁') (heq : GroupViewEq G c₁ c₂) :
    ∃ c₂', π.GroupStepOn G p recv c₂ c₂' ∧ GroupViewEq G c₁' c₂' := by
  rcases hstep with ⟨hpG, s', out, hout, hrec⟩
  have hloc_p : c₁.localState p = c₂.localState p := heq.1 p hpG
  have hloc' : ∀ q ∈ G,
      Function.update c₁.localState p s' q = Function.update c₂.localState p s' q := fun q hq => by
    simp only [Function.update_apply, heq.1 q hq]
  cases recv with
  | none =>
    rcases hrec with ⟨htr, rfl⟩
    rw [hloc_p] at htr
    refine ⟨{ localState := Function.update c₂.localState p s', msgs := c₂.msgs + out },
      ⟨hpG, s', out, hout, htr, rfl⟩, hloc', ?_⟩
    simp only [intraMsgs_add, heq.2]
  | some e =>
    rcases hrec with ⟨he₁, hsrcG, hdest, htr, rfl⟩
    rw [hloc_p] at htr
    have he₂ : e ∈ c₂.msgs := Multiset.mem_of_mem_filter
      (heq.2 ▸ Multiset.mem_filter.mpr ⟨he₁, hsrcG, hdest ▸ hpG⟩ : e ∈ intraMsgs G c₂.msgs)
    refine ⟨{ localState := Function.update c₂.localState p s', msgs := c₂.msgs.erase e + out },
      ⟨hpG, s', out, hout, he₂, hsrcG, hdest, htr, rfl⟩, hloc', ?_⟩
    simp only [intraMsgs_add, intraMsgs_erase_of_pos he₁ ⟨hsrcG, hdest ▸ hpG⟩,
      intraMsgs_erase_of_pos he₂ ⟨hsrcG, hdest ▸ hpG⟩, heq.2]

/-- Multi-step simulation of `GroupSteps G` across `GroupViewEq G`. -/
private theorem groupSteps_congr {π : CommitProtocol P S M} {G : Finset P}
    {c₁ c₁' c₂ : CommitConfig P S M} (hsteps : π.GroupSteps G c₁ c₁')
    (heq : GroupViewEq G c₁ c₂) :
    ∃ c₂', π.GroupSteps G c₂ c₂' ∧ GroupViewEq G c₁' c₂' := by
  induction hsteps generalizing c₂ with
  | refl => exact ⟨c₂, .refl c₂, heq⟩
  | stepL hstep _ ih =>
    obtain ⟨c₂_mid, hstep₂, heq_mid⟩ := groupStepOn_congr hstep heq
    obtain ⟨c₂', hsteps₂, heq'⟩ := ih heq_mid
    exact ⟨c₂', .stepL hstep₂ hsteps₂, heq'⟩

private theorem canReach_of_normalSteps {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    {c₁ c₂ : CommitConfig P S M} (h : π.NormalSteps c₁ c₂) :
    (π.lts G₁ G₂).CanReach ⟨false, c₁⟩ ⟨false, c₂⟩ := by
  induction h with
  | refl => exact LTS.CanReach.refl _ _
  | @tail _ _ p recv _ hstep ih =>
    exact ih.stepR (μ := .normal p recv) ⟨rfl, rfl, hstep⟩

private theorem canReach_of_groupSteps {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    (side : Bool) {c₁ c₂ : CommitConfig P S M}
    (h : π.GroupSteps (if side then G₂ else G₁) c₁ c₂) :
    (π.lts G₁ G₂).CanReach ⟨true, c₁⟩ ⟨true, c₂⟩ := by
  induction h with
  | refl => exact LTS.CanReach.refl _ _
  | @stepL _ _ _ p recv hstep _ ih =>
    exact LTS.CanReach.stepL (μ := .groupStep side p recv) ⟨rfl, rfl, hstep⟩ ih

private theorem groupSteps_preserve_outside {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    (hdisj : Disjoint G₁ G₂) {c₁ c₂ : CommitConfig P S M} (h : π.GroupSteps G₁ c₁ c₂) :
    GroupViewEq G₂ c₁ c₂ := by
  induction h with
  | refl => exact GroupViewEq.refl G₂ _
  | stepL hstep _ ih => exact (groupViewEq_of_groupStep_disjoint hdisj hstep).trans ih

private def CanGroupCommit (π : CommitProtocol P S M) (G : Finset P)
    (cfg : CommitConfig P S M) : Prop :=
  ∃ cfg', π.GroupSteps G cfg cfg' ∧ ∃ p ∈ G, π.decision p (cfg'.localState p) = some .commit

private theorem canGroupCommit_of_viewEq {π : CommitProtocol P S M} {G : Finset P}
    {c₁ c₂ : CommitConfig P S M} (heq : GroupViewEq G c₁ c₂) :
    CanGroupCommit π G c₁ → CanGroupCommit π G c₂ := by
  rintro ⟨c₁', hsteps₁, p, hpG, hdec⟩
  obtain ⟨c₂', hsteps₂, heq'⟩ := groupSteps_congr hsteps₁ heq
  exact ⟨c₂', hsteps₂, p, hpG, (heq'.1 p hpG) ▸ hdec⟩

private theorem canReach_swapGroups {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    {s₁ s₂ : PartitionState P S M} (h : (π.lts G₁ G₂).CanReach s₁ s₂) :
    (π.lts G₂ G₁).CanReach s₁ s₂ := by
  have hR : LTS.Refines ⟨(· = s₁), π.lts G₁ G₂⟩ ⟨(· = s₁), π.lts G₂ G₁⟩ id :=
    ⟨fun _ => id, fun
      | _, .normal p recv, _, htr => .single ⟨.normal p recv, htr⟩
      | _, .groupStep false p recv, _, htr => .single ⟨.groupStep true p recv, htr⟩
      | _, .groupStep true p recv, _, htr => .single ⟨.groupStep false p recv, htr⟩
      | _, .cutPartition, _, htr =>
        .single ⟨.cutPartition, by simpa only [lts, id_eq, cutCfg_comm G₂ G₁] using htr⟩⟩
  obtain ⟨_, rfl, hr⟩ := hR.preserves_reachable ⟨s₁, rfl, h⟩
  exact hr

/-- `IsPartitionCutResilient` is symmetric in the two isolated groups `(G₁, G₂)`. -/
theorem IsPartitionCutResilient.symm {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    (h : π.IsPartitionCutResilient G₁ G₂) : π.IsPartitionCutResilient G₂ G₁ where
  agreement votes s hr := h.agreement votes s (canReach_swapGroups hr)
  abortValidity votes s hr := h.abortValidity votes s (canReach_swapGroups hr)
  failureFreeCommit := h.failureFreeCommit
  nonblockingPartition votes cfg hn := by
    rw [cutCfg_comm G₂ G₁]
    exact (h.nonblockingPartition votes cfg hn).symm

private theorem not_canGroupCommit_init_left {π : CommitProtocol P S M} {G₁ G₂ : Finset P}
    (hG₂ : G₂.Nonempty) (hdisj : Disjoint G₁ G₂) (hres : π.IsPartitionCutResilient G₁ G₂) :
    ¬ CanGroupCommit π G₁ (cutCfg G₁ G₂ (π.initConfig (fun _ => .yes))) := by
  rintro ⟨cfg₁, hsteps₁, p₁, hp₁, hdec₁⟩
  let votes₁ : P → Vote := fun r => if r ∈ G₁ then .yes else .no
  obtain ⟨q₀, hq₀⟩ := hG₂
  have hview : GroupViewEq G₁ (cutCfg G₁ G₂ (π.initConfig (fun _ => .yes)))
      (cutCfg G₁ G₂ (π.initConfig votes₁)) :=
    ⟨fun p hp => by simp [cutCfg, initConfig, votes₁, hp], rfl⟩
  obtain ⟨cfg₁', hsteps₁', heq'⟩ := groupSteps_congr hsteps₁ hview
  have hreach : (π.lts G₁ G₂).CanReach (π.start votes₁) ⟨true, cfg₁'⟩ :=
    LTS.CanReach.stepL (μ := .cutPartition) ⟨rfl, rfl⟩
      (canReach_of_groupSteps (G₁ := G₁) (G₂ := G₂) false hsteps₁')
  exact hres.abortValidity votes₁ ⟨true, cfg₁'⟩ hreach
    ⟨q₀, ite_eq_right (Finset.disjoint_right.mp hdisj hq₀)⟩ p₁
    (by simpa [configDecision, ← heq'.1 p₁ hp₁] using hdec₁)

/-- Core split-decision contradiction at the critical single-site step `c_prev →[pStar] c_next`
when `pStar ∉ G₂`: `G₂` sees the same view at `c_next` as at `c_prev` and must decide `.abort`,
while `G₁` can reach `.commit`, contradicting `UniformAgreement` (`AC1`). -/
private theorem contradiction_of_crossing_outside_right {π : CommitProtocol P S M}
    {G₁ G₂ : Finset P} (hG₂ : G₂.Nonempty) (hdisj : Disjoint G₁ G₂)
    (hres : π.IsPartitionCutResilient G₁ G₂)
    {c_prev c_next : CommitConfig P S M} {pStar : P} {recv : Option (CommitEnvelope P M)}
    (hnext_steps : π.NormalSteps (π.initConfig (fun _ => .yes)) c_next)
    (hstep_star : π.ConfigNormalStep pStar recv c_prev c_next)
    (hp_not₂ : pStar ∉ G₂)
    (hn₂ : ¬ CanGroupCommit π G₂ (cutCfg G₁ G₂ c_prev))
    (hnext_can : CanGroupCommit π G₁ (cutCfg G₁ G₂ c_next) ∨
      CanGroupCommit π G₂ (cutCfg G₁ G₂ c_next)) : False := by
  let allYes : P → Vote := fun _ => .yes
  have hview_cut₂ : GroupViewEq G₂ (cutCfg G₁ G₂ c_prev) (cutCfg G₁ G₂ c_next) :=
    ((groupViewEq_cutCfg_right G₁ G₂ hdisj c_prev).trans
      (groupViewEq_of_normalStep_outside hp_not₂ hstep_star)).trans
      (groupViewEq_cutCfg_right G₁ G₂ hdisj c_next).symm
  have hn₂_next : ¬ CanGroupCommit π G₂ (cutCfg G₁ G₂ c_next) :=
    fun hc => hn₂ (canGroupCommit_of_viewEq hview_cut₂.symm hc)
  rcases hnext_can.resolve_right hn₂_next with ⟨cfg₁, hsteps₁, u₁, hu₁, hcommit₁⟩
  obtain ⟨_, ⟨cfg₂, hsteps₂, hterm₂⟩⟩ := hres.nonblockingPartition allYes c_next hnext_steps
  obtain ⟨u₂, hu₂⟩ := hG₂
  obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.mp (hterm₂ u₂ hu₂)
  obtain rfl : d₂ = .abort := by
    cases d₂ <;> first | rfl | exact (hn₂_next ⟨cfg₂, hsteps₂, u₂, hu₂, hd₂⟩).elim
  obtain ⟨cfg₁₂, hsteps₂', heq₂'⟩ :=
    groupSteps_congr hsteps₂ (groupSteps_preserve_outside hdisj hsteps₁)
  have hreach₁₂ : (π.lts G₁ G₂).CanReach (π.start allYes) ⟨true, cfg₁₂⟩ :=
    (canReach_of_normalSteps hnext_steps).trans
      (LTS.CanReach.stepL (μ := .cutPartition) ⟨rfl, rfl⟩
        ((canReach_of_groupSteps (G₁ := G₁) (G₂ := G₂) false hsteps₁).trans
          (canReach_of_groupSteps (G₁ := G₁) (G₂ := G₂) true hsteps₂')))
  have hdec_u₁ : π.configDecision cfg₁₂ u₁ = some .commit := by
    simpa [configDecision, ← (groupSteps_preserve_outside hdisj.symm hsteps₂').1 u₁ hu₁] using
      hcommit₁
  have hdec_u₂ : π.configDecision cfg₁₂ u₂ = some .abort := by
    simpa [configDecision, ← heq₂'.1 u₂ hu₂] using hd₂
  cases hres.agreement allYes ⟨true, cfg₁₂⟩ hreach₁₂ u₁ u₂ .commit .abort hdec_u₁ hdec_u₂

end CommitProtocol

/-- Partition-cut step after [SkeenStonebraker1983], §V-A, Theorem 4 (p. 225) and Appendix Proof
of Theorem 4 (p. 227), not the cited crash-recovery endpoint (#7289): for any nonempty disjoint
groups `(G₁, G₂)`, no `CommitProtocol` (with cross-group message erasure `cutCfg` and without
crash-recovery states) satisfies `CommitProtocol.IsPartitionCutResilient G₁ G₂`. -/
theorem not_nonblocking_atomicCommit_of_partitionCut {P S M : Type*} [DecidableEq P] [DecidableEq M]
    {G₁ G₂ : Finset P} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty) (hdisj : Disjoint G₁ G₂)
    (π : CommitProtocol P S M) :
    ¬ π.IsPartitionCutResilient G₁ G₂ := by
  intro hres
  let allYes : P → Vote := fun _ => .yes
  -- Step 1: At `initConfig allYes`, neither `G₁` nor `G₂` can reach `.commit` in isolation, by
  -- indistinguishability from an input where the opposite nonempty group voted `.no` (`AC2`).
  have hno_commit_init₁ : ¬ CommitProtocol.CanGroupCommit π G₁
      (cutCfg G₁ G₂ (π.initConfig allYes)) :=
    CommitProtocol.not_canGroupCommit_init_left hG₂ hdisj hres
  have hno_commit_init₂ : ¬ CommitProtocol.CanGroupCommit π G₂
      (cutCfg G₁ G₂ (π.initConfig allYes)) := by
    rw [cutCfg_comm G₁ G₂]
    exact CommitProtocol.not_canGroupCommit_init_left hG₁ hdisj.symm hres.symm
  -- Step 2: Walk the partition-free all-`.yes` commit execution (`AC3`) to find an adjacent
  -- single-site transition `c_prev →[p*] c_next` crossing from both-abort-only to some-can-commit.
  obtain ⟨cfg_m, hnorm_m, hcommit_m⟩ := hres.failureFreeCommit
  have ⟨u₁, hu₁⟩ := hG₁
  have hcan_m : CommitProtocol.CanGroupCommit π G₁ (cutCfg G₁ G₂ cfg_m) ∨
      CommitProtocol.CanGroupCommit π G₂ (cutCfg G₁ G₂ cfg_m) :=
    Or.inl ⟨cutCfg G₁ G₂ cfg_m, .refl _, u₁, hu₁, hcommit_m u₁⟩
  clear hcommit_m
  induction hnorm_m with
  | refl => exact hcan_m.elim hno_commit_init₁ hno_commit_init₂
  | @tail c_prev c_next pStar recv hprev hstep ih =>
    obtain ⟨hn₁, hn₂⟩ := not_or.mp ih
    have hnext_steps : π.NormalSteps (π.initConfig allYes) c_next := .tail hprev hstep
    -- Step 3: Because `Disjoint G₁ G₂`, `pStar ∉ G₂` or `pStar ∉ G₁`; apply the crossing lemma
    -- directly or symmetrically via `hres.symm`.
    by_cases hp₂ : pStar ∈ G₂
    · have hp_not₁ : pStar ∉ G₁ := Finset.disjoint_right.mp hdisj hp₂
      rw [cutCfg_comm G₁ G₂] at hn₁ hcan_m
      exact CommitProtocol.contradiction_of_crossing_outside_right hG₁ hdisj.symm hres.symm
        hnext_steps hstep hp_not₁ hn₁ hcan_m.symm
    · exact CommitProtocol.contradiction_of_crossing_outside_right hG₂ hdisj hres
        hnext_steps hstep hp₂ hn₂ hcan_m

/-- Partition-cut step after [SkeenStonebraker1983], §V-A, Theorem 4 (p. 225), not the cited
crash-recovery endpoint (#7289): on any process set with `2 ≤ Fintype.card P`, there exists a
simple two-way partition `(G₁, G₂)` (`G₁.Nonempty`, `G₂.Nonempty`, `Disjoint G₁ G₂`,
`G₁ ∪ G₂ = Finset.univ`), so no `CommitProtocol` satisfies `CommitProtocol.IsPartitionCutResilient`
across all simple two-way partitions. -/
theorem not_exists_partitionCutResilient_atomicCommit {P S M : Type*} [DecidableEq P]
    [DecidableEq M] [Fintype P] (hcard : 2 ≤ Fintype.card P) (π : CommitProtocol P S M) :
    ¬ (∀ G₁ G₂ : Finset P, G₁.Nonempty → G₂.Nonempty → Disjoint G₁ G₂ →
        G₁ ∪ G₂ = Finset.univ → π.IsPartitionCutResilient G₁ G₂) := by
  intro hall
  obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card P)
  have hG₂ : (Finset.univ.erase p).Nonempty :=
    ⟨q, Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩⟩
  have hdisj : Disjoint ({p} : Finset P) (Finset.univ.erase p) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase p _)
  exact not_nonblocking_atomicCommit_of_partitionCut (Finset.singleton_nonempty p) hG₂ hdisj π
    (hall _ _ (Finset.singleton_nonempty p) hG₂ hdisj (by simp))

end Cslib.Distributed.AtomicCommit
