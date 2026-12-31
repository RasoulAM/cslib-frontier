/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AsyncNet
public import CslibFrontier.Computability.Distributed.Consensus.PartialSyncTiming
public import CslibFrontier.Computability.Distributed.Raft.FairLiveness
import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Timed Post-GST Election and Commit Latency Bounds for Raft

Projects timestamped `raftLts` executions onto `Cslib.Distributed.Consensus.TimedTrace` via
`Cslib.Distributed.Envelope`, reuses `Cslib.Distributed.Consensus.MaxDelayBounded`
([DworkLynchStockmeyer1988], §2.1), and formalizes the Raft §5.6 timing condition and post-GST
election/commit bounds ([OngaroOusterhout2014], §5.6, pp. 313-314).

## Main definitions

* `Cslib.Distributed.Raft.RaftActionEvent`, `Cslib.Distributed.Raft.raftTimedTrace`,
  `Cslib.Distributed.Raft.CausalDelayBounded`: timed trace projection and causal delay bound.
* `Cslib.Distributed.Raft.LeaderContact`, `Cslib.Distributed.Raft.TimeoutRespectsContact`,
  `Cslib.Distributed.Raft.PeriodicHeartbeats`, `Cslib.Distributed.Raft.RaftTimedCommitReacts`:
  §5.6 election-timeout, reactive heartbeat-interval, and local leader reaction specifications.

## Main results

* `Cslib.Distributed.Raft.CausalDelayBounded.toMaxDelayBounded`,
  `Cslib.Distributed.Raft.maxDelayBounded_to_causal_of_strictMono`: bridge to `MaxDelayBounded`.
* `Cslib.Distributed.Raft.raft_timed_heartbeat_stability`: §5.6 leadership retention under
  `hInt + Δ < eTimeout`.
* `Cslib.Distributed.Raft.raft_timed_postGST_election_bound`,
  `Cslib.Distributed.Raft.raft_timed_follower_catchUp`: election (`2 * Δ + c_el`) and follower
  catch-up (`D * (2 * Δ + c_send)`) bounds.
* `Cslib.Distributed.Raft.raft_timed_postGST_commit_bound`,
  `Cslib.Distributed.Raft.raft_timed_postGST_commit_bound_caughtUp`: post-GST commit bounds
  (`(2 * D + 3) * Δ + (D + 2) * c_send + c_comm` and `3 * Δ + (2 * c_send + c_comm)`).
* `Cslib.Distributed.Raft.exists_raft_heartbeat_timeout_violation`: negative witness when
  `0 < hInt` and `eTimeout ≤ hInt + Δ`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §5.6 (pp. 313-314) and Figure 2 (p. 308)
* [C. Dwork, N. Lynch, and L. Stockmeyer, *Consensus in the Presence of Partial Synchrony*,
  JACM 35(2), 1988][DworkLynchStockmeyer1988], §2.1
-/

public section

namespace Cslib.Distributed.Raft

open Cslib Cslib.ωSequence Cslib.Distributed.Consensus
open Cslib.ForMathlib.List (lcpLen le_lcpLen_iff)

/-! ### Timed trace projection onto `Consensus.TimedTrace` -/

/-- Network send, deliver, or local event associated with executing `act` in Raft state `s`. -/
@[expose] def RaftActionEvent {P V : Type*} [DecidableEq P]
    (s : RaftState P V) (act : RaftAction P V) (kind : TimedEventKind P (RaftMsg P V)) : Prop :=
  match act with
  | .startElection p =>
    ∃ dst, dst ≠ p ∧ kind = .send ⟨p, dst, ((s.servers p).startElectionStep p).2⟩
  | .recvRequestVote p term cand idx lt =>
    kind = .deliver ⟨cand, p, .requestVote term cand idx lt⟩ ∨
      kind = .send ⟨p, cand, ((s.servers p).recvRequestVoteStep p term cand idx lt).2⟩
  | .recvRequestVoteReply p term voter g =>
    kind = .deliver ⟨voter, p, .requestVoteReply term voter p g⟩
  | .sendAppendEntries p dst count =>
    kind = .send ⟨p, dst, (s.servers p).makeAppendEntries p dst count⟩
  | .recvAppendEntries p term leader pi pt es lc =>
    kind = .deliver ⟨leader, p, .appendEntries term leader p pi pt es lc⟩ ∨
      kind = .send ⟨p, leader, ((s.servers p).recvAppendEntriesStep p term leader pi pt es lc).2⟩
  | .recvAppendEntriesReply p term f ok mi =>
    kind = .deliver ⟨f, p, .appendEntriesReply term f p ok mi⟩
  | .becomeLeader p | .clientRequest p _ | .advanceCommitIndex p _ | .restart p =>
    kind = .localStep p
  | .drop _ | .stutter => False

/-- Embed a timestamped `raftLts` infinite execution `(ss, xs, clock)` into
`Consensus.TimedTrace P (RaftMsg P V)`. -/
@[expose] def raftTimedTrace {P V : Type*} [DecidableEq P]
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V))
    (clock : ωSequence ℕ) : TimedTrace P (RaftMsg P V) where
  occurs e := ∃ k, clock k = e.time ∧ RaftActionEvent (ss k) (xs k) e.kind

/-- `SentAt` in `raftTimedTrace` corresponds to a step `k` at timestamp `t` emitting `env`. -/
@[simp, scoped grind =]
theorem raftTimedTrace_sentAt_iff {P V : Type*} [DecidableEq P]
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    {clock : ωSequence ℕ} {t : ℕ} {env : Envelope P (RaftMsg P V)} :
    (raftTimedTrace ss xs clock).SentAt t env ↔
      ∃ k, clock k = t ∧ RaftActionEvent (ss k) (xs k) (.send env) := Iff.rfl

/-- `DeliveredAt` in `raftTimedTrace` corresponds to a step `k` at time `t` delivering `env`. -/
@[simp, scoped grind =]
theorem raftTimedTrace_deliveredAt_iff {P V : Type*} [DecidableEq P]
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    {clock : ωSequence ℕ} {t : ℕ} {env : Envelope P (RaftMsg P V)} :
    (raftTimedTrace ss xs clock).DeliveredAt t env ↔
      ∃ k, clock k = t ∧ RaftActionEvent (ss k) (xs k) (.deliver env) := Iff.rfl

/-- Causal post-GST message delay bound on a timestamped `raftLts` execution: every honest
envelope sent at step `k` is delivered at a strictly later step `k' > k` with timestamp
`clock k' ≤ max (clock k) gst + Δ`. -/
@[expose] def CausalDelayBounded {P V : Type*} [DecidableEq P] (F : Finset P) (gst Δ : ℕ)
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V))
    (clock : ωSequence ℕ) : Prop :=
  ∀ k env, env.src ∉ F → env.dest ∉ F → RaftActionEvent (ss k) (xs k) (.send env) →
    ∃ k', k < k' ∧ clock k' ≤ max (clock k) gst + Δ ∧
      RaftActionEvent (ss k') (xs k') (.deliver env)

/-- Every monotone `CausalDelayBounded` Raft execution satisfies `Consensus.MaxDelayBounded` on
`raftTimedTrace`. -/
theorem CausalDelayBounded.toMaxDelayBounded {P V : Type*} [DecidableEq P] {F : Finset P}
    {gst Δ : ℕ} {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    {clock : ωSequence ℕ} (hmono : Monotone clock) (hc : CausalDelayBounded F gst Δ ss xs clock) :
    MaxDelayBounded F gst Δ (raftTimedTrace ss xs clock) := by
  rintro _ env hsrc hdest ⟨k, rfl, hev⟩
  obtain ⟨k', hlt, hle, hdel⟩ := hc k env hsrc hdest hev
  exact ⟨clock k', hmono (le_of_lt hlt), hle, k', rfl, hdel⟩

/-- Under strictly increasing timestamps (`StrictMono clock`), `Consensus.MaxDelayBounded` on
`raftTimedTrace` implies `CausalDelayBounded` unconditionally, since no `raftLts` action
simultaneously sends and delivers the same envelope. -/
theorem maxDelayBounded_to_causal_of_strictMono {P V : Type*} [DecidableEq P] {F : Finset P}
    {gst Δ : ℕ} {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    {clock : ωSequence ℕ} (hsm : StrictMono clock)
    (hmdb : MaxDelayBounded F gst Δ (raftTimedTrace ss xs clock)) :
    CausalDelayBounded F gst Δ ss xs clock := fun k env hsrc hdest hsent => by
  obtain ⟨t', hge, hle, k', hck', hdel⟩ := hmdb (clock k) env hsrc hdest ⟨k, rfl, hsent⟩
  have hneq : k' ≠ k := by
    rintro rfl
    cases hact : xs k' <;>
      simp only [hact, RaftActionEvent, reduceCtorEq, false_or, or_false,
        TimedEventKind.send.injEq, TimedEventKind.deliver.injEq] at hsent hdel
    · exact hdel.elim fun _ h => h.2
    · have hb := congrArg Envelope.body (hsent.symm.trans hdel)
      rw [recvRequestVoteStep_def] at hb
      split_ifs at hb
    · have hb := congrArg Envelope.body (hsent.symm.trans hdel)
      rw [recvAppendEntriesStep_def] at hb
      split_ifs at hb
  exact ⟨k', lt_of_le_of_ne (hsm.le_iff_le.mp (hck'.symm ▸ hge)) hneq.symm, hck'.symm ▸ hle, hdel⟩

section DeliverInversion

variable {P V : Type*} [DecidableEq P]

private lemma deliver_requestVote_eq {s : RaftState P V} {act : RaftAction P V}
    {cand p : P} {t idx lt : ℕ}
    (h : RaftActionEvent s act (.deliver ⟨cand, p, .requestVote t cand idx lt⟩)) :
    act = .recvRequestVote p t cand idx lt := by cases act <;> simp_all [RaftActionEvent]

private lemma deliver_requestVoteReply_eq {s : RaftState P V} {act : RaftAction P V}
    {voter cand : P} {t : ℕ} {g : Bool}
    (h : RaftActionEvent s act (.deliver ⟨voter, cand, .requestVoteReply t voter cand g⟩)) :
    act = .recvRequestVoteReply cand t voter g := by cases act <;> simp_all [RaftActionEvent]

private lemma deliver_appendEntries_eq {s : RaftState P V} {act : RaftAction P V}
    {leader p : P} {t pi pt lc : ℕ} {es : List (LogEntry V)}
    (h : RaftActionEvent s act (.deliver ⟨leader, p, .appendEntries t leader p pi pt es lc⟩)) :
    act = .recvAppendEntries p t leader pi pt es lc := by cases act <;> simp_all [RaftActionEvent]

private lemma deliver_appendEntriesReply_eq {s : RaftState P V} {act : RaftAction P V}
    {f leader : P} {t mi : ℕ} {ok : Bool}
    (h : RaftActionEvent s act (.deliver ⟨f, leader, .appendEntriesReply t f leader ok mi⟩)) :
    act = .recvAppendEntriesReply leader t f ok mi := by cases act <;> simp_all [RaftActionEvent]

end DeliverInversion

/-! ### Section 5.6 reactive heartbeat leadership stability -/

/-- Step `act` records a valid term-`t` contact from leader `L` at follower `p`
([OngaroOusterhout2014], §5.2, §5.6). -/
@[expose] def LeaderContact {P V : Type*} (L : P) (t : ℕ) (p : P) : RaftAction P V → Prop
  | .recvRequestVote q tm c _ _ => q = p ∧ tm = t ∧ c = L
  | .recvAppendEntries q tm l _ _ _ _ => q = p ∧ tm = t ∧ l = L
  | _ => False

/-- Election-timeout discipline on `Q \ {L}`: a follower `p ∈ Q \ {L}` never starts an election
within `eTimeout` ticks after receiving a term-`t` RPC from leader `L`. -/
@[expose] def TimeoutRespectsContact {P V : Type*} (Q : Finset P) (L : P) (t eTimeout : ℕ)
    (xs : ωSequence (RaftAction P V)) (clock : ωSequence ℕ) : Prop :=
  ∀ p ∈ Q, p ≠ L → ∀ k₁ k₂, k₁ < k₂ → LeaderContact L t p (xs k₁) →
    xs k₂ = .startElection p → clock k₁ + eTimeout ≤ clock k₂

/-- Reactive periodic leader heartbeat schedule ([OngaroOusterhout2014], §5.6): from initial
contact `k_contact0`, while `L` remains `.leader` in term `t` throughout `[k_contact0, k]`,
`clock k` lies within `hInt` ticks of `clock k_contact0` or of an earlier `AppendEntries` sent
by `L` to `p` (prefix-scoped and non-vacuous at `hInt = 0`). -/
structure PeriodicHeartbeats {P V : Type*} (L : P) (t : ℕ) (p : P) (hInt k_contact0 : ℕ)
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V))
    (clock : ωSequence ℕ) : Prop where
  /-- Initial term-`t` contact from `L` to `p` at step `k_contact0`. -/
  contact0 : LeaderContact L t p (xs k_contact0)
  /-- Reactive interval bound while `L` remains `.leader` in term `t` through step `k`. -/
  reactive : ∀ k, k_contact0 < k → (∀ i, k_contact0 ≤ i → i ≤ k →
      ((ss i).servers L).role = .leader ∧ ((ss i).servers L).currentTerm = t) →
    clock k ≤ clock k_contact0 + hInt ∨
      ∃ j, k_contact0 ≤ j ∧ j < k ∧ clock k ≤ clock j + hInt ∧
        ∃ c, xs j = .sendAppendEntries L p c

section HeartbeatStability

open ServerState

private def msgTerm {P V : Type*} : RaftMsg P V → ℕ
  | .requestVote tm _ _ _ | .requestVoteReply tm _ _ _
  | .appendEntries tm _ _ _ _ _ _ | .appendEntriesReply tm _ _ _ _ => tm

private lemma mTr_msgTerm_le {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s₁ s₂ : RaftState P V} {ys : List (RaftAction P V)} (hmtr : raftLts.MTr s₁ ys s₂) :
    (∀ m ∈ s₁.msgs, ∃ q, msgTerm m ≤ (s₁.servers q).currentTerm) →
    ∀ m ∈ s₂.msgs, ∃ q, msgTerm m ≤ (s₂.servers q).currentTerm :=
  hmtr.recOn (fun h => h) fun {u a _ _ _} htr _ ih h₁ => ih (htr.2 ▸ fun m hm =>
    have hup (h : m ∈ u.msgs) : ∃ q, msgTerm m ≤ ((raftStep u a).servers q).currentTerm :=
      (h₁ m h).imp fun q hq => hq.trans (by
        have hsh := shadowStep_state { shadowInit with state := u } a ▸
          shadowStep_currentTerm_le { shadowInit with state := u } a q
        cases a <;> exact hsh)
    match a, hm with
    | .startElection p, hm | .sendAppendEntries p _ _, hm => (Finset.mem_insert.mp hm).elim
        (fun h => ⟨p, by simp [h, raftStep, raftStepCore, startElectionStep, makeAppendEntries,
          msgTerm]⟩) hup
    | .recvRequestVote p _ _ _ _, hm | .recvAppendEntries p _ _ _ _ _ _, hm =>
      (Finset.mem_insert.mp hm).elim (fun h => ⟨p, by
        simp only [h, raftStep, raftStepCore, ↓reduceIte, recvRequestVoteStep_def,
          recvAppendEntriesStep_def]
        split_ifs <;> exact le_rfl⟩) hup
    | .drop _, hm => hup (Finset.mem_of_mem_erase hm)
    | .becomeLeader _, hm | .clientRequest _ _, hm | .advanceCommitIndex _ _, hm | .restart _, hm
    | .recvRequestVoteReply _ _ _ _, hm | .recvAppendEntriesReply _ _ _ _ _, hm
    | .stutter, hm => hup hm)

private lemma heartbeat_no_election_while_leader {P V : Type*} [Fintype P] [DecidableEq P]
    {Q : Finset P} {L p : P} {t gst Δ hInt eTimeout k_contact0 k : ℕ}
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)} {clock : ωSequence ℕ}
    (hTiming : hInt + Δ < eTimeout) (hmono : Monotone clock)
    (hL : L ∈ Q) (hp : p ∈ Q) (hpL : p ≠ L) (hgst : gst ≤ clock k_contact0)
    (hmdb : MaxDelayBounded (Finset.univ \ Q) gst Δ (raftTimedTrace ss xs clock))
    (hto : TimeoutRespectsContact Q L t eTimeout xs clock)
    (hhb : PeriodicHeartbeats L t p hInt k_contact0 ss xs clock) (hk : k_contact0 < k)
    (hlead_upto : ∀ i, k_contact0 ≤ i → i ≤ k →
      ((ss i).servers L).role = .leader ∧ ((ss i).servers L).currentTerm = t) :
    xs k ≠ .startElection p := fun hse => by
  classical
  have hge0 := hto p hp hpL k_contact0 k hk hhb.contact0 hse
  have hex : ∃ m, k_contact0 ≤ m ∧ clock k ≤ clock m + Δ := ⟨k, le_of_lt hk, Nat.le_add_right _ _⟩
  have ⟨hm_ge0, hm_ck⟩ := Nat.find_spec hex
  have hm_le : Nat.find hex ≤ k := Nat.find_min' hex ⟨le_of_lt hk, Nat.le_add_right _ _⟩
  rcases hhb.reactive (Nat.find hex) (lt_of_le_of_ne hm_ge0 fun h =>
        absurd (by rwa [← h] at hm_ck : clock k ≤ clock k_contact0 + Δ) (by omega))
      (fun i hi1 hi2 => hlead_upto i hi1 (hi2.trans hm_le)) with
    hle0 | ⟨j, hj0, hjm, hck_m, c, hact⟩
  · omega
  · have hj_lt : clock j + Δ < clock k := not_le.mp fun h => Nat.find_min hex hjm ⟨hj0, h⟩
    obtain ⟨t_del, _, ht_le, k_del, hck_del, hdel⟩ := hmdb.postGST_delivery
      (hgst.trans (hmono hj0)) (by simp [hL]) (by simp [hp])
      (⟨j, rfl, hact ▸ rfl⟩ : (raftTimedTrace ss xs clock).SentAt (clock j)
        ⟨L, p, ((ss j).servers L).makeAppendEntries L p c⟩)
    have hcon : LeaderContact L t p (xs k_del) := by
      have hdel' : RaftActionEvent (ss k_del) (xs k_del)
          (.deliver ⟨L, p, ((ss j).servers L).makeAppendEntries L p c⟩) := hdel
      simp only [makeAppendEntries, (hlead_upto j hj0 (by omega)).2] at hdel'
      simp [deliver_appendEntries_eq hdel', LeaderContact]
    have hck_del' : clock k_del = t_del := hck_del
    exact absurd (hto p hp hpL k_del k (by_contra fun h =>
      not_le.mpr (by omega : clock k_del < clock k) (hmono (not_lt.mp h))) hcon hse) (by omega)

private lemma step_term_le {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {t : ℕ} {s : RaftState P V} {act : RaftAction P V}
    (hen : raftEnabled s act) (hct : ∀ q, (s.servers q).currentTerm ≤ t)
    (hmsg : ∀ m ∈ s.msgs, msgTerm m ≤ t) (hno_se : ∀ q, act ≠ .startElection q) (r : P) :
    ((raftStep s act).servers r).currentTerm ≤ t := by
  cases act <;> simp only [raftStep, raftStepCore, becomeLeaderStep, clientRequestStep,
    recvRequestVoteStep_def, recvAppendEntriesStep_def, recvRequestVoteReplyStep,
    recvAppendEntriesReplyStep, stepTermDown]
  all_goals (try split_ifs) <;> first
    | exact absurd rfl (hno_se _) | exact hmsg _ hen | exact hmsg _ hen.2 | exact hct _

private lemma step_leader_keeps {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {L : P} {t : ℕ} {s : RaftState P V} {act : RaftAction P V}
    (hr : RaftReachable s) (hen : raftEnabled s act)
    (hlead : (s.servers L).role = .leader) (hctL : (s.servers L).currentTerm = t)
    (hmsg : ∀ m ∈ s.msgs, msgTerm m ≤ t) (hno_r : act ≠ .restart L) :
    ((raftStep s act).servers L).role = .leader ∧ ((raftStep s act).servers L).currentTerm = t := by
  rcases eq_or_ne (some L) act.target? with htgt | htgt
  · cases act <;> simp only [RaftAction.target?, Option.some.injEq, reduceCtorEq] at htgt
    all_goals subst htgt
    case startElection => exact absurd hlead hen
    case becomeLeader => exact absurd (hen.1.symm.trans hlead) (by decide)
    case restart => exact absurd rfl hno_r
    case clientRequest | advanceCommitIndex =>
      simp [raftStep, raftStepCore, clientRequestStep, hlead, hctL]
    case recvRequestVote tm _ _ _ | recvRequestVoteReply tm _ _ | recvAppendEntriesReply tm _ _ _ =>
      have hnt : ¬ (s.servers L).currentTerm < tm := Nat.not_lt.mpr (hctL.symm ▸ hmsg _ hen)
      simp only [raftStep, raftStepCore, ↓reduceIte, recvRequestVoteStep_def,
        recvRequestVoteReplyStep, recvAppendEntriesReplyStep, stepTermDown_eq_self hnt, hnt]
      split_ifs <;> exact ⟨hlead, hctL⟩
    case recvAppendEntries tm leader pi pt es lc =>
      have hlt : tm < t := lt_of_le_of_ne (hmsg _ hen.2) fun ht => hr.elim fun _ hmtr =>
        let hsim := mTr_sim_shadow hmtr shadowInit Finset.Subset.rfl rfl
        let hinv := raftInvariant_of_mTr hsim.mtr raftInvariant_init
        hen.1 (Option.some.inj (((ht ▸ hctL ▸ hsim.servers_eq ▸
          hinv.term.leader_elected (hsim.servers_eq ▸ hlead)).symm).trans
          (hinv.log.ae_msg_inv _ leader L pi pt es lc (hsim.msgs_sub hen.2)).1))
      simp [raftStep, raftStepCore, recvAppendEntriesStep_def,
        stepTermDown_eq_self (show ¬ (s.servers L).currentTerm < tm by omega), hctL, hlt, hlead]
  · exact (raftStepCore_servers_ne true s act htgt.symm).symm ▸ ⟨hlead, hctL⟩

/-- **Raft §5.6 Heartbeat Leadership Stability** ([OngaroOusterhout2014], §5.6, pp. 313-314):
along any reachable `raftLts.OmegaExecution` where leader `L ∈ Q` leads term `t` at step `k_lead`
(and from each follower's initial contact `k_contact0 p ≤ k_lead`), every server has
`currentTerm ≤ t` at `k_lead`, `L` does not restart, and no server outside `Q` starts an election
from `k_lead` onward, if `hInt + Δ < eTimeout`, `Monotone clock`, post-GST
`Consensus.MaxDelayBounded`, `TimeoutRespectsContact`, and reactive `PeriodicHeartbeats` hold for
every `p ∈ Q \ {L}`, then from `k_lead` onward `L` retains leadership in term `t` forever and no
follower `p ∈ Q \ {L}` ever starts a spurious election. -/
theorem raft_timed_heartbeat_stability {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {Q : Finset P} {L : P} {t gst Δ hInt eTimeout k_lead : ℕ} {k_contact0 : P → ℕ}
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)} {clock : ωSequence ℕ}
    (hr₀ : RaftReachable (ss 0)) (hexec : raftLts.OmegaExecution ss xs)
    (hTiming : hInt + Δ < eTimeout) (hmono : Monotone clock) (hL : L ∈ Q)
    (hlead_at : ((ss k_lead).servers L).role = .leader ∧ ((ss k_lead).servers L).currentTerm = t)
    (hct_le : ∀ q, ((ss k_lead).servers q).currentTerm ≤ t)
    (hno_restart : ∀ k, k_lead ≤ k → xs k ≠ .restart L)
    (hno_ext : ∀ k, k_lead ≤ k → ∀ q, q ∉ Q → xs k ≠ .startElection q)
    (hkc_le : ∀ p ∈ Q, p ≠ L → k_contact0 p ≤ k_lead)
    (hlead_pre : ∀ p ∈ Q, p ≠ L → ∀ i, k_contact0 p ≤ i → i ≤ k_lead →
      ((ss i).servers L).role = .leader ∧ ((ss i).servers L).currentTerm = t)
    (hgst : ∀ p ∈ Q, p ≠ L → gst ≤ clock (k_contact0 p))
    (hmdb : MaxDelayBounded (Finset.univ \ Q) gst Δ (raftTimedTrace ss xs clock))
    (hto : TimeoutRespectsContact Q L t eTimeout xs clock)
    (hhb : ∀ p ∈ Q, p ≠ L → PeriodicHeartbeats L t p hInt (k_contact0 p) ss xs clock) :
    ∀ k, k_lead ≤ k → ((ss k).servers L).role = .leader ∧ ((ss k).servers L).currentTerm = t ∧
      (∀ p ∈ Q, p ≠ L → xs k ≠ .startElection p) :=
  have hno_p {k : ℕ} (hk : k_lead ≤ k) (hlead_k : ∀ i, k_lead ≤ i → i ≤ k →
      ((ss i).servers L).role = .leader ∧ ((ss i).servers L).currentTerm = t)
      {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L) : xs k ≠ .startElection p :=
    (eq_or_lt_of_le ((hkc_le p hpQ hpL).trans hk)).elim
      (fun heq hse => by simpa [heq, hse, LeaderContact] using (hhb p hpQ hpL).contact0)
      (fun hlt => heartbeat_no_election_while_leader hTiming hmono hL hpQ hpL (hgst p hpQ hpL)
        hmdb hto (hhb p hpQ hpL) hlt fun i hi1 hi2 =>
          if hi : i ≤ k_lead then hlead_pre p hpQ hpL i hi1 hi else hlead_k i (by omega) hi2)
  have hinv : ∀ k, k_lead ≤ k → (∀ i, k_lead ≤ i → i ≤ k →
      ((ss i).servers L).role = .leader ∧ ((ss i).servers L).currentTerm = t) ∧
      ∀ q, ((ss k).servers q).currentTerm ≤ t := fun k hk =>
    Nat.le_induction ⟨fun _ hi1 hi2 => le_antisymm hi2 hi1 ▸ hlead_at, hct_le⟩
      (fun k hk ⟨hlead_ih, hct_ih⟩ =>
        let hrk := hr₀.trans ⟨xs.extract 0 k, hexec.extract_mTr (Nat.zero_le k)⟩
        let hmsg_k : ∀ m ∈ (ss k).msgs, msgTerm m ≤ t := fun m hm => let ⟨_, hmtr⟩ := hrk
          (mTr_msgTerm_le hmtr (fun _ h => absurd h (Finset.notMem_empty _)) m hm).elim
            fun q hq => hq.trans (hct_ih q)
        let hlk := hlead_ih k hk le_rfl
        let ⟨hl', hctL'⟩ := step_leader_keeps hrk (hexec k).1 hlk.1 hlk.2 hmsg_k (hno_restart k hk)
        ⟨fun i hi1 hi2 => (eq_or_lt_of_le hi2).elim (fun h => h ▸ (hexec k).2.symm ▸ ⟨hl', hctL'⟩)
          (fun h => hlead_ih i hi1 (by omega)),
         fun r => (hexec k).2.symm ▸ step_term_le (hexec k).1 hct_ih hmsg_k (fun q =>
          if hqQ : q ∈ Q then if hqL : q = L then hqL ▸ fun hse => absurd hlk.1
              (by simpa [hse, raftEnabled, raftEnabledCore] using (hexec k).1)
            else hno_p hk hlead_ih hqQ hqL else hno_ext k hk q hqQ) r⟩) k hk
  fun k hk => let ⟨hlead_k, _⟩ := hinv k hk
    ⟨(hlead_k k hk le_rfl).1, (hlead_k k hk le_rfl).2, fun _ hpQ hpL => hno_p hk hlead_k hpQ hpL⟩

end HeartbeatStability

/-! ### Bounded post-GST election latency (`≤ 2 * Δ + c_el`) -/

private lemma clock_max_sup_le {P : Type*} {S : Finset P} {clock : ωSequence ℕ} {f : P → ℕ}
    {k₀ B : ℕ} (hk₀ : clock k₀ ≤ B) (hf : ∀ p ∈ S, clock (f p) ≤ B) :
    clock (max k₀ (S.sup f)) ≤ B :=
  if he : S.Nonempty then
    let ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup S he f
    hsup.symm ▸ (max_choice k₀ (f p)).elim (·.symm ▸ hk₀) (·.symm ▸ hf p hp)
  else by simpa [Finset.not_nonempty_iff_eq_empty.mp he, Nat.max_eq_left (Nat.zero_le _)] using hk₀

section ElectionBound

open ServerState

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {Q : Finset P} {L : P} {t k₀ gst Δ c_el : ℕ}
  {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)} {clock : ωSequence ℕ}
  (hr₀ : RaftReachable (ss 0)) (hexec : raftLts.OmegaExecution ss xs)
  (hw : RaftPostStabilizationWindow Q L t k₀ ss xs)
  (hmono : Monotone clock) (hgst : gst ≤ clock k₀)
  (hmdb : MaxDelayBounded (Finset.univ \ Q) gst Δ (raftTimedTrace ss xs clock))
include hr₀ hexec hw hmono hgst hmdb

private lemma raft_timed_vote_round {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    (hnotL : ∀ k, k₀ + 1 ≤ k → clock (k - 1) ≤ clock k₀ + 2 * Δ →
      ((ss k).servers L).role ≠ .leader) :
    ∃ k_p, k₀ < k_p ∧ clock k_p ≤ clock k₀ + 2 * Δ ∧
      p ∈ ((ss (k_p + 1)).servers L).votesGranted := by
  have hgt_of_ct {k : ℕ} {q : P} (hq : q ∈ Q) (hne : xs k ≠ .startElection L)
      (hct : t ≤ ((ss (k + 1)).servers q).currentTerm) : k₀ < k := by_contra fun hle =>
    absurd (hw.terms_lt q hq) (not_lt.mpr (hct.trans (omega_currentTerm_mono hexec
      (Nat.succ_le_of_lt (lt_of_le_of_ne (not_lt.mp hle) fun h => hne (h ▸ hw.start_election))) q)))
  let rv : RaftMsg P V :=
    .requestVote t L (lastLogIndex ((ss k₀).servers L).log) (lastLogTerm ((ss k₀).servers L).log)
  obtain ⟨t₁, ht₁_ge, ht₁_le, k₁, hck₁, hdel₁⟩ := hmdb.postGST_delivery hgst
    (by simp [hw.leader_mem]) (by simp [hpQ])
    (⟨k₀, rfl, hw.start_election ▸ ⟨p, hpL, by simp [startElectionStep, hw.term_eq, rv]⟩⟩ :
      (raftTimedTrace ss xs clock).SentAt (clock k₀) ⟨L, p, rv⟩)
  have hck₁_eq : clock k₁ = t₁ := hck₁
  have hact₁ := deliver_requestVote_eq hdel₁
  have hk₁_gt : k₀ < k₁ := hgt_of_ct hpQ (by simp [hact₁]) (by
    simp only [(hexec k₁).2, hact₁, raftStep, raftStepCore, ↓reduceIte, recvRequestVoteStep_def]
    split_ifs <;> exact (stepTermDown_term_ge _ t).2)
  have hrep_eq := (window_follower_vote_of_recvRequestVote hr₀ hexec hw hpQ hpL (by omega)
    (hnotL k₁ (by omega) ((hmono (Nat.sub_le k₁ 1)).trans (by omega))) hact₁).1
  obtain ⟨t₂, _, ht₂_le, k₂, hck₂, hdel₂⟩ := hmdb.postGST_delivery (hgst.trans ht₁_ge)
    (by simp [hpQ]) (by simp [hw.leader_mem])
    (⟨k₁, hck₁_eq, hact₁ ▸ Or.inr (by rw [hrep_eq])⟩ :
      (raftTimedTrace ss xs clock).SentAt t₁ ⟨p, L, .requestVoteReply t p L true⟩)
  have hck₂_eq : clock k₂ = t₂ := hck₂
  have hact₂ := deliver_requestVoteReply_eq hdel₂
  have hk₂_gt : k₀ < k₂ := hgt_of_ct hw.leader_mem (by simp [hact₂]) (by
    simp only [(hexec k₂).2, hact₂, raftStep, raftStepCore, recvRequestVoteReplyStep, ↓reduceIte]
    split_ifs <;> (try dsimp only) <;> omega)
  obtain ⟨hct₂, _, hrole₂, _⟩ := window_leader_inv hexec hw k₂ (by omega)
  exact ⟨k₂, hk₂_gt, by omega, by simp [(hexec k₂).2, hact₂, raftStep, raftStepCore,
    recvRequestVoteReplyStep, hct₂, hrole₂.resolve_right
      (hnotL k₂ (by omega) ((hmono (Nat.sub_le k₂ 1)).trans (by omega)))]⟩

/-- **Bounded Post-GST Election Latency** ([OngaroOusterhout2014], §5.6, p. 313): within a
`RaftPostStabilizationWindow Q L t k₀ ss xs` after `GST` (`gst ≤ clock k₀`) under
`Consensus.MaxDelayBounded (Finset.univ \ Q) gst Δ` and local `becomeLeader` reaction bound `c_el`,
there exists a step `k_bl > k₀` with timestamp `clock k_bl ≤ clock k₀ + 2 * Δ + c_el` such that
`L` holds `.leader` in term `t` from step `k_bl + 1` onward. -/
theorem raft_timed_postGST_election_bound
    (hbl : ∀ k, k₀ ≤ k → raftEnabled (ss (k + 1)) (.becomeLeader L) →
      ∃ k', k < k' ∧ clock k' ≤ clock k + c_el ∧ xs k' = .becomeLeader L) :
    ∃ k_bl, k₀ < k_bl ∧ clock k_bl ≤ clock k₀ + 2 * Δ + c_el ∧ ∀ k, k_bl + 1 ≤ k →
      ((ss k).servers L).role = .leader ∧ ((ss k).servers L).currentTerm = t := by
  classical
  by_contra hno
  have hnotL : ∀ k, k₀ + 1 ≤ k → clock (k - 1) ≤ clock k₀ + 2 * Δ + c_el →
      ((ss k).servers L).role ≠ .leader := fun k hk hck hl =>
    hno ⟨k - 1, by_contra fun hle => absurd
      (((by simp [(hexec k₀).2, hw.start_election, raftStep, raftStepCore, startElectionStep] :
        ((ss (k₀ + 1)).servers L).role = .candidate)).symm.trans
        ((show k = k₀ + 1 by omega) ▸ hl)) (by decide), hck, fun k' hk' =>
      let h := window_leader_persists hr₀ hexec hw hk (by omega) hl
      ⟨h.1, h.2.1⟩⟩
  have hvotes : ∀ p ∈ Q.erase L, ∃ k_p, k₀ < k_p ∧ clock k_p ≤ clock k₀ + 2 * Δ ∧
      p ∈ ((ss (k_p + 1)).servers L).votesGranted := fun p hp =>
    let ⟨hpL, hpQ⟩ := Finset.mem_erase.mp hp
    raft_timed_vote_round hr₀ hexec hw hmono hgst hmdb hpQ hpL
      fun k hk hck => hnotL k hk (hck.trans (Nat.le_add_right _ _))
  choose! stepOf hstep_gt hstep_ck hstep_vg using hvotes
  let k_all := max k₀ ((Q.erase L).sup stepOf)
  have hck_all : clock k_all ≤ clock k₀ + 2 * Δ := clock_max_sup_le (Nat.le_add_right _ _) hstep_ck
  have hQsub : Q ⊆ ((ss (k_all + 1)).servers L).votesGranted := fun p hpQ => by
    by_cases hpL : p = L
    · subst hpL
      exact window_votesGranted_mono hexec hw le_rfl (by omega : k₀ + 1 ≤ k_all + 1)
        (by simp [(hexec k₀).2, hw.start_election, raftStep, raftStepCore, startElectionStep])
    · let hp := Finset.mem_erase.mpr ⟨hpL, hpQ⟩
      exact window_votesGranted_mono hexec hw (Nat.succ_le_succ (le_of_lt (hstep_gt p hp)))
        (Nat.succ_le_succ ((Finset.le_sup hp).trans (le_max_right _ _))) (hstep_vg p hp)
  obtain ⟨k_bl, hk_bl_gt, hck_bl, hact_bl⟩ := hbl k_all (le_max_left _ _)
    ⟨(window_leader_inv hexec hw (k_all + 1) (by omega)).2.2.1.resolve_right
        (hnotL (k_all + 1) (by omega) (by simpa using hck_all.trans (Nat.le_add_right _ _))),
      lt_of_lt_of_le hw.quorum_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card hQsub))⟩
  exact hnotL (k_bl + 1) (by omega) (by simpa using hck_bl.trans (by omega))
    (by simp [(hexec k_bl).2, hact_bl, raftStep, raftStepCore, becomeLeaderStep])

end ElectionBound

/-! ### Bounded post-GST commit latency (`O((D + 1) * Δ)` and `3 * Δ + c`) -/

/-- Local leader reaction bounds for timed commit liveness: after any step `k ≥ k₀` where `L` is
leader at `k + 1`, `L` sends a full-suffix `AppendEntries` to each `p ∈ Q \ {L}` within `c_send`
ticks, and advances `commitIndex` within `c_comm` ticks whenever `CanAdvanceCommit` holds. -/
structure RaftTimedCommitReacts {P V : Type*} [Fintype P] (Q : Finset P) (L : P)
    (k₀ c_send c_comm : ℕ) (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V))
    (clock : ωSequence ℕ) : Prop where
  /-- Leader `L` sends a full-suffix `AppendEntries` to each `p ∈ Q \ {L}` within `c_send`. -/
  send_react : ∀ k, k₀ ≤ k → ((ss (k + 1)).servers L).role = .leader →
    ∀ p ∈ Q, p ≠ L → ∃ k', k < k' ∧ clock k' ≤ clock k + c_send ∧
      ∃ c, ((ss k').servers L).log.length ≤ c ∧ xs k' = .sendAppendEntries L p c
  /-- Leader `L` advances `commitIndex` within `c_comm` once `CanAdvanceCommit` holds. -/
  commit_react : ∀ k idx, k₀ ≤ k → CanAdvanceCommit ((ss (k + 1)).servers L) idx →
    ∃ k', k < k' ∧ clock k' ≤ clock k + c_comm ∧ ∃ idx', idx ≤ idx' ∧
      xs k' = .advanceCommitIndex L idx'

private abbrev SendBound {P V : Type*} (Q : Finset P) (L : P) (k₀ c_send : ℕ)
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V)) (clock : ωSequence ℕ) :
    Prop := ∀ k, k₀ ≤ k → ((ss (k + 1)).servers L).role = .leader → ∀ p ∈ Q, p ≠ L →
  ∃ k', k < k' ∧ clock k' ≤ clock k + c_send ∧
    ∃ c, ((ss k').servers L).log.length ≤ c ∧ xs k' = .sendAppendEntries L p c

section CommitBound

open ServerState

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {Q : Finset P} {L : P} {t k₀ gst Δ c_send c_comm : ℕ}
  {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)} {clock : ωSequence ℕ}
  (hr₀ : RaftReachable (ss 0)) (hexec : raftLts.OmegaExecution ss xs)
  (hw : RaftPostStabilizationWindow Q L t k₀ ss xs)
  (hmono : Monotone clock) (hgst : gst ≤ clock k₀)
  (hc : CausalDelayBounded (Finset.univ \ Q) gst Δ ss xs clock)
include hr₀ hexec hw hmono hgst hc

private lemma timed_send_deliver_ae (hsend : SendBound Q L k₀ c_send ss xs clock)
    {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ : ℕ} (hk₁ : k₀ ≤ k₁) (hlead : ((ss (k₁ + 1)).servers L).role = .leader) :
    ∃ j₁ j₂ c, k₁ < j₁ ∧ j₁ < j₂ ∧ clock j₁ ≤ clock k₁ + c_send ∧ clock j₂ ≤ clock j₁ + Δ ∧
      ((ss j₁).servers L).log.length ≤ c ∧
      let pi := ((ss j₁).servers L).nextIndex p - 1
      pi ≤ ((ss j₁).servers L).log.length ∧
      xs j₂ = .recvAppendEntries p t L pi (logTerm ((ss j₁).servers L).log pi)
        ((((ss j₁).servers L).log.drop pi).take c) ((ss j₁).servers L).commitIndex := by
  obtain ⟨j₁, hj₁_gt, hck₁, c, hc_len, hact₁⟩ := hsend k₁ hk₁ hlead p hpQ hpL
  have hlead₁ := (window_leader_persists hr₀ hexec hw (by omega) (by omega : k₁ + 1 ≤ j₁) hlead).1
  obtain ⟨hpi_len, _⟩ := window_sendAE_mem hr₀ hexec hw (by omega) hlead₁ hact₁
  let pi := ((ss j₁).servers L).nextIndex p - 1
  obtain ⟨j₂, hj₂_gt, hck₂, hdel₂⟩ := hc j₁ _ (by simp [hw.leader_mem]) (by simp [hpQ])
    (hact₁ ▸ by simp [RaftActionEvent, makeAppendEntries, (window_leader_inv hexec hw j₁
      (by omega)).1, Nat.min_eq_left hpi_len, pi] :
      RaftActionEvent (ss j₁) (xs j₁) (.send ⟨L, p, .appendEntries t L p pi
        (logTerm ((ss j₁).servers L).log pi) ((((ss j₁).servers L).log.drop pi).take c)
        ((ss j₁).servers L).commitIndex⟩))
  rw [max_eq_left (hgst.trans (hmono (by omega : k₀ ≤ j₁)))] at hck₂
  exact ⟨j₁, j₂, c, hj₁_gt, hj₂_gt, hck₁, hck₂, hc_len, hpi_len, deliver_appendEntries_eq hdel₂⟩

private lemma timed_backtrack_step (hsend : SendBound Q L k₀ c_send ss xs clock)
    {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ : ℕ} (hk₁ : k₀ ≤ k₁) (hlead : ((ss (k₁ + 1)).servers L).role = .leader)
    (hpos : 0 < ((ss (k₁ + 1)).servers L).nextIndex p - 1 -
      lcpLen ((ss (k₁ + 1)).servers p).log ((ss (k₁ + 1)).servers L).log) :
    ∃ k₂, k₁ ≤ k₂ ∧ clock k₂ ≤ clock k₁ + 2 * Δ + c_send ∧
      ((ss (k₂ + 1)).servers L).nextIndex p - 1 -
        lcpLen ((ss (k₂ + 1)).servers p).log ((ss (k₂ + 1)).servers L).log <
      ((ss (k₁ + 1)).servers L).nextIndex p - 1 -
        lcpLen ((ss (k₁ + 1)).servers p).log ((ss (k₁ + 1)).servers L).log := by
  obtain ⟨j₁, j₂, _, hj₁_gt, hj₂_gt, hck₁, hck₂, _, _, hact₂⟩ :=
    timed_send_deliver_ae hr₀ hexec hw hmono hgst hc hsend hpQ hpL hk₁ hlead
  have hlead₁ := (window_leader_persists hr₀ hexec hw (by omega) (by omega : k₁ + 1 ≤ j₁) hlead).1
  if hpi_le : ((ss j₁).servers L).nextIndex p - 1 ≤
      lcpLen ((ss j₂).servers p).log ((ss j₂).servers L).log then
    have := window_backtrackDist_mono hr₀ hexec hw hpQ hpL (by omega) (by omega : j₂ ≤ j₂ + 1)
      (window_leader_persists hr₀ hexec hw (by omega) (by omega : j₁ ≤ j₂) hlead₁).1
    rcases le_max_iff.mp (window_nextIndex_le_max_lcp hr₀ hexec hw hpQ hpL (by omega)
      (by omega : j₁ ≤ j₂) hlead₁) with h | h <;> exact ⟨j₂, by omega, by omega, by omega⟩
  else
    have hrep := (window_recvAE_fails hr₀ hexec hw hpQ hpL (by omega) (by omega : j₁ ≤ j₂)
      hlead₁ hact₂ hpi_le).1
    obtain ⟨j₃, hj₃_gt, hck₃, hdel₃⟩ := hc j₂ _ (by simp [hpQ]) (by simp [hw.leader_mem])
      (hact₂ ▸ Or.inr (by rw [hrep]) :
        RaftActionEvent (ss j₂) (xs j₂) (.send ⟨p, L, .appendEntriesReply t p L false 0⟩))
    rw [max_eq_left (hgst.trans (hmono (by omega : k₀ ≤ j₂)))] at hck₃
    exact ⟨j₃, by omega, by omega, window_backtrack_dec_of_false_reply hr₀ hexec hw hpQ hpL
      (by omega) (by omega) hlead hpos (deliver_appendEntriesReply_eq hdel₃)⟩

/-- **Timed Follower Catch-Up (`≤ D * (2 * Δ + c_send)`):** under `CausalDelayBounded` and leader
`AppendEntries` send reaction bound `c_send`, if follower `p ∈ Q \ {L}` has initial `nextIndex`
overshoot at most `D` at step `k₁ + 1`, then within `D * (2 * Δ + c_send)` ticks `nextIndex p - 1`
drops to at most `lcpLen`. -/
theorem raft_timed_follower_catchUp
    (hsend : ∀ k, k₀ ≤ k → ((ss (k + 1)).servers L).role = .leader →
      ∀ p ∈ Q, p ≠ L → ∃ k', k < k' ∧ clock k' ≤ clock k + c_send ∧
        ∃ c, ((ss k').servers L).log.length ≤ c ∧ xs k' = .sendAppendEntries L p c)
    {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L) :
    ∀ D k₁, k₀ ≤ k₁ → ((ss (k₁ + 1)).servers L).role = .leader →
      ((ss (k₁ + 1)).servers L).nextIndex p - 1 -
        lcpLen ((ss (k₁ + 1)).servers p).log ((ss (k₁ + 1)).servers L).log ≤ D →
      ∃ k₂, k₁ ≤ k₂ ∧ clock k₂ ≤ clock k₁ + D * (2 * Δ + c_send) ∧
        ((ss (k₂ + 1)).servers L).nextIndex p - 1 ≤
          lcpLen ((ss (k₂ + 1)).servers p).log ((ss (k₂ + 1)).servers L).log
  | 0, k₁, _, _, hD => ⟨k₁, le_rfl, by simp, by omega⟩
  | d + 1, k₁, hk₁, hlead, hD =>
    if hzero : ((ss (k₁ + 1)).servers L).nextIndex p - 1 -
        lcpLen ((ss (k₁ + 1)).servers p).log ((ss (k₁ + 1)).servers L).log = 0 then
      ⟨k₁, le_rfl, Nat.le_add_right _ _, by omega⟩
    else by
      obtain ⟨k₂, hk₂, hck₂, hlt⟩ := timed_backtrack_step hr₀ hexec hw hmono hgst hc hsend
        hpQ hpL hk₁ hlead (Nat.pos_of_ne_zero hzero)
      obtain ⟨k₃, hk₃, hck₃, hcu⟩ := raft_timed_follower_catchUp hsend hpQ hpL d k₂ (hk₁.trans hk₂)
        (window_leader_persists hr₀ hexec hw (by omega) (Nat.succ_le_succ hk₂) hlead).1 (by omega)
      have : (d + 1) * (2 * Δ + c_send) = 2 * Δ + c_send + d * (2 * Δ + c_send) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact ⟨k₃, hk₂.trans hk₃, by omega, hcu⟩

private lemma timed_follower_send_recv (hsend : SendBound Q L k₀ c_send ss xs clock)
    {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ idx : ℕ} (hk₁ : k₀ ≤ k₁) (hlead : ((ss (k₁ + 1)).servers L).role = .leader)
    (hidx : idx ≤ ((ss (k₁ + 1)).servers L).log.length)
    (hcu : ((ss (k₁ + 1)).servers L).nextIndex p - 1 ≤
      lcpLen ((ss (k₁ + 1)).servers p).log ((ss (k₁ + 1)).servers L).log) :
    ∃ j₂ m, k₁ < j₂ ∧ clock j₂ ≤ clock k₁ + Δ + c_send ∧ idx ≤ m ∧
      RaftActionEvent (ss j₂) (xs j₂) (.send ⟨p, L, .appendEntriesReply t p L true m⟩) ∧
      min ((ss (k₁ + 1)).servers L).commitIndex idx ≤ ((ss (j₂ + 1)).servers p).commitIndex ∧
      idx ≤ lcpLen ((ss (j₂ + 1)).servers p).log ((ss (j₂ + 1)).servers L).log := by
  obtain ⟨j₁, j₂, c, hj₁_gt, hj₂_gt, hck₁, hck₂, hc_len, hpi_len, hact₂⟩ :=
    timed_send_deliver_ae hr₀ hexec hw hmono hgst hc hsend hpQ hpL hk₁ hlead
  obtain ⟨hlead₁, _, hpref₁, hci₁, _⟩ :=
    window_leader_persists hr₀ hexec hw (by omega) (by omega : k₁ + 1 ≤ j₁) hlead
  obtain ⟨hlead₂, _, ⟨_, hsuf⟩, _, _⟩ :=
    window_leader_persists hr₀ hexec hw (by omega) (by omega : j₁ ≤ j₂) hlead₁
  have hpi_le := (window_caughtUp_persists hr₀ hexec hw hpQ hpL (by omega)
      (by omega : k₁ + 1 ≤ j₁) hlead hcu).trans
    (window_lcpLen_mono hr₀ hexec hw hpQ hpL (by omega) (by omega : j₁ ≤ j₂) hlead₁)
  obtain ⟨hcpl, _, hci_p⟩ := window_recvAE_succeeds hr₀ hexec hw hpQ hpL (by omega)
    hlead₂ hact₂ hpi_le
  set pi := ((ss j₁).servers L).nextIndex p - 1
  set es := (((ss j₁).servers L).log.drop pi).take c
  have hidx_le : idx ≤ pi + es.length := by
    have := hpref₁.length_le
    simp only [es, List.length_take, List.length_drop]
    omega
  have hmat : LogMatchAt ((ss j₂).servers p).log pi (logTerm ((ss j₁).servers L).log pi) := by
    rw [← logTerm_append_left hpi_len, hsuf]
    exact logMatchAt_of_le_lcpLen hpi_le
  have hct_sd : (stepTermDown ((ss j₂).servers p) t).currentTerm = t := by
    have := window_follower_term_le hexec hw hpQ hpL j₂ (by omega)
    by_cases hlt : ((ss j₂).servers p).currentTerm < t <;> simp [stepTermDown, hlt]
    omega
  have hL_eq : (ss (j₂ + 1)).servers L = (ss j₂).servers L := by
    rw [(hexec j₂).2, hact₂, raftStep,
      raftStepCore_servers_ne true _ _ (by simp [RaftAction.target?, hpL])]
  exact ⟨j₂, pi + es.length, by omega, by omega, hidx_le, hact₂ ▸ Or.inr (by
      simp [recvAppendEntriesStep_def, hct_sd, stepTermDown_log, hmat]),
    (min_le_min hci₁ hidx_le).trans hci_p, hL_eq ▸ hidx_le.trans hcpl⟩

private lemma raft_timed_quorum_match {k_req idx D : ℕ}
    (hsend : SendBound Q L k₀ c_send ss xs clock)
    (hk_req : k₀ ≤ k_req) (hlead₁ : ((ss (k_req + 1)).servers L).role = .leader)
    (hidx_len₁ : idx ≤ ((ss (k_req + 1)).servers L).log.length)
    (hD : ∀ p ∈ Q, p ≠ L → ((ss (k_req + 1)).servers L).nextIndex p - 1 -
      lcpLen ((ss (k_req + 1)).servers p).log ((ss (k_req + 1)).servers L).log ≤ D) :
    ∃ k_m, k_req ≤ k_m ∧ clock k_m ≤ clock k_req + (2 * D + 2) * Δ + (D + 1) * c_send ∧
      (∀ q ∈ Q, idx ≤ ((ss (k_m + 1)).servers L).matchIndex q) ∧
      ∀ p ∈ Q, p ≠ L → ((ss (k_m + 1)).servers L).nextIndex p - 1 ≤
        lcpLen ((ss (k_m + 1)).servers p).log ((ss (k_m + 1)).servers L).log := by
  classical
  have hmatch_Q : ∀ p ∈ Q.erase L, ∃ k_p, k_req ≤ k_p ∧
      clock k_p ≤ clock k_req + (2 * D + 2) * Δ + (D + 1) * c_send ∧
      idx ≤ ((ss (k_p + 1)).servers L).matchIndex p ∧ ((ss (k_p + 1)).servers L).nextIndex p - 1 ≤
        lcpLen ((ss (k_p + 1)).servers p).log ((ss (k_p + 1)).servers L).log :=
      fun p hp => by
    obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp hp
    obtain ⟨k_cu, hk_cu, hck_cu, hcu⟩ := raft_timed_follower_catchUp hr₀ hexec hw hmono hgst hc
      hsend hpQ hpL D k_req hk_req hlead₁ (hD p hpQ hpL)
    have hpers := window_leader_persists hr₀ hexec hw (by omega) (Nat.succ_le_succ hk_cu) hlead₁
    obtain ⟨j₂, _, hj₂_gt, hck₂, _, hsent_rep, _, _⟩ := timed_follower_send_recv hr₀ hexec hw
      hmono hgst hc hsend hpQ hpL (hk_req.trans hk_cu) hpers.1
      (hidx_len₁.trans hpers.2.2.1.length_le) hcu
    obtain ⟨j₃, hj₃_gt, hck₃, hdel₃⟩ := hc j₂ _ (by simp [hpQ]) (by simp [hw.leader_mem]) hsent_rep
    rw [max_eq_left (hgst.trans (hmono (by omega : k₀ ≤ j₂)))] at hck₃
    have hmul : D * (2 * Δ + c_send) + Δ + c_send + Δ = (2 * D + 2) * Δ + (D + 1) * c_send := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm D 2 Δ, ← Nat.mul_assoc]
      omega
    exact ⟨j₃, by omega, by omega, by
      simp [(hexec j₃).2, deliver_appendEntriesReply_eq hdel₃, raftStep, raftStepCore,
        recvAppendEntriesReplyStep, (window_leader_inv hexec hw j₃ (by omega)).1,
        (window_leader_persists hr₀ hexec hw (by omega) (by omega : k_req + 1 ≤ j₃) hlead₁).1]
      omega, window_caughtUp_persists hr₀ hexec hw hpQ hpL (by omega)
      (by omega : k_cu + 1 ≤ j₃ + 1) hpers.1 hcu⟩
  choose! mStep hm_ge hm_ck hm_idx hm_cu using hmatch_Q
  let k_m := max k_req ((Q.erase L).sup mStep)
  have hmiL₁ := hidx_len₁.trans (window_leader_log_le_matchIndex hexec hw (k_req + 1) (by omega)
    hlead₁)
  refine ⟨k_m, le_max_left _ _, clock_max_sup_le (by omega) hm_ck, fun q hq => ?_, fun p hpQ hpL =>
    let hp := Finset.mem_erase.mpr ⟨hpL, hpQ⟩
    window_caughtUp_persists hr₀ hexec hw hpQ hpL (Nat.succ_le_succ (hk_req.trans (hm_ge p hp)))
      (Nat.succ_le_succ ((Finset.le_sup hp).trans (le_max_right _ _)))
      (window_leader_persists hr₀ hexec hw (by omega) (Nat.succ_le_succ (hm_ge p hp)) hlead₁).1
      (hm_cu p hp)⟩
  by_cases hqL : q = L
  · subst hqL
    exact hmiL₁.trans ((window_leader_persists hr₀ hexec hw (by omega)
      (Nat.succ_le_succ (le_max_left _ _)) hlead₁).2.2.2.2 q)
  · let hq' := Finset.mem_erase.mpr ⟨hqL, hq⟩
    exact (hm_idx q hq').trans ((window_leader_persists hr₀ hexec hw
      (Nat.succ_le_succ (hk_req.trans (hm_ge q hq')))
      (Nat.succ_le_succ ((Finset.le_sup hq').trans (le_max_right _ _)))
      (window_leader_persists hr₀ hexec hw (by omega)
        (Nat.succ_le_succ (hm_ge q hq')) hlead₁).1).2.2.2.2 q)

private lemma raft_timed_leader_commit_advance {k_req idx D : ℕ} {v : V}
    (hreact : RaftTimedCommitReacts Q L k₀ c_send c_comm ss xs clock)
    (hk_req : k₀ ≤ k_req) (hlead₁ : ((ss (k_req + 1)).servers L).role = .leader)
    (hlog₁ : logEntry? ((ss (k_req + 1)).servers L).log idx = some ⟨t, v⟩)
    (hD : ∀ p ∈ Q, p ≠ L → ((ss (k_req + 1)).servers L).nextIndex p - 1 -
      lcpLen ((ss (k_req + 1)).servers p).log ((ss (k_req + 1)).servers L).log ≤ D) :
    ∃ k_c, k_req ≤ k_c ∧ clock k_c ≤ clock k_req + (2 * D + 2) * Δ + (D + 1) * c_send + c_comm ∧
      idx ≤ ((ss (k_c + 1)).servers L).commitIndex ∧
      ∀ p ∈ Q, p ≠ L → ((ss (k_c + 1)).servers L).nextIndex p - 1 ≤
        lcpLen ((ss (k_c + 1)).servers p).log ((ss (k_c + 1)).servers L).log :=
  let ⟨k_m, hk_m, hck_m, hmi_Q, hcu_m⟩ := raft_timed_quorum_match hr₀ hexec hw hmono hgst hc
    hreact.send_react hk_req hlead₁ (logEntry?_some_le hlog₁) hD
  if hci : idx ≤ ((ss (k_m + 1)).servers L).commitIndex then ⟨k_m, hk_m, by omega, hci, hcu_m⟩
  else
    let ⟨hlead_m, hct_m, ⟨_, hsuf⟩, _, _⟩ :=
      window_leader_persists hr₀ hexec hw (by omega) (Nat.succ_le_succ hk_m) hlead₁
    let ⟨j_c, hj_c, hck_c, _, hk', hact_c⟩ := hreact.commit_react k_m idx (hk_req.trans hk_m)
      ⟨hlead_m, by omega, (logEntry?_some_le hlog₁).trans (hsuf ▸ by simp), fun _ => by
          rw [← hsuf, logTerm_append_left (logEntry?_some_le hlog₁),
            logTerm_eq_of_logEntry?_some hlog₁, hct_m],
        lt_of_lt_of_le hw.quorum_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmi_Q q hq⟩))⟩
    ⟨j_c, hk_m.trans (le_of_lt hj_c), by omega,
      by simpa [(hexec j_c).2, hact_c, raftStep, raftStepCore] using hk',
      fun p hpQ hpL => window_caughtUp_persists hr₀ hexec hw hpQ hpL (by omega)
        (Nat.succ_le_succ (le_of_lt hj_c)) hlead_m (hcu_m p hpQ hpL)⟩

/-- **Bounded Post-GST Commit Latency** ([OngaroOusterhout2014], §§5.3, 5.4.2, 5.6): within a
`RaftPostStabilizationWindow` under `CausalDelayBounded (Finset.univ \ Q) gst Δ` and
`RaftTimedCommitReacts`, if leader `L` appends command `v` at step `k_req ≥ k₀` with initial
`nextIndex` overshoot at most `D` on every `p ∈ Q \ {L}`, then there exists `k_comm` with
`clock k_comm ≤ clock k_req + (2 * D + 3) * Δ + (D + 2) * c_send + c_comm` such that every
`p ∈ Q` has committed (`AppliedAt`) `⟨t, v⟩` at index `((ss k_req).servers L).log.length + 1` for
all `k ≥ k_comm + 1`. -/
theorem raft_timed_postGST_commit_bound {k_req D : ℕ} {v : V}
    (hreact : RaftTimedCommitReacts Q L k₀ c_send c_comm ss xs clock)
    (hk_req : k₀ ≤ k_req) (hreq : xs k_req = .clientRequest L v)
    (hD : ∀ p ∈ Q, p ≠ L → ((ss (k_req + 1)).servers L).nextIndex p - 1 -
      lcpLen ((ss (k_req + 1)).servers p).log ((ss (k_req + 1)).servers L).log ≤ D) :
    ∃ k_comm, k_req ≤ k_comm ∧
      clock k_comm ≤ clock k_req + (2 * D + 3) * Δ + (D + 2) * c_send + c_comm ∧
      ∀ p ∈ Q, ∀ k, k_comm + 1 ≤ k →
        AppliedAt (ss k) p (((ss k_req).servers L).log.length + 1) ⟨t, v⟩ := by
  classical
  obtain ⟨hk_gt, hlead₁, hlog₁⟩ := window_clientRequest_post hexec hw hk_req hreq
  set idx := ((ss k_req).servers L).log.length + 1
  have hidx_len₁ := logEntry?_some_le hlog₁
  obtain ⟨k_c, hk_c, hck_c, hci_L, hcu_c⟩ := raft_timed_leader_commit_advance hr₀ hexec hw hmono
    hgst hc hreact hk_req hlead₁ hlog₁ hD
  have hmul : (2 * D + 2) * Δ + (D + 1) * c_send + c_comm + Δ + c_send =
      (2 * D + 3) * Δ + (D + 2) * c_send + c_comm := by
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  have happ_f : ∀ p ∈ Q.erase L, ∃ k_p, k_c ≤ k_p ∧
      clock k_p ≤ clock k_req + (2 * D + 3) * Δ + (D + 2) * c_send + c_comm ∧
      AppliedAt (ss (k_p + 1)) p idx ⟨t, v⟩ := fun p hp => by
    obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp hp
    have hpers_c := window_leader_persists hr₀ hexec hw (by omega) (Nat.succ_le_succ hk_c) hlead₁
    obtain ⟨j₂, _, hj₂, hck₂, _, _, hci_p, hcpl⟩ := timed_follower_send_recv hr₀ hexec hw hmono hgst
      hc hreact.send_react hpQ hpL (hk_req.trans hk_c) hpers_c.1
      (hidx_len₁.trans hpers_c.2.2.1.length_le) (hcu_c p hpQ hpL)
    obtain ⟨_, hsuf⟩ := (window_leader_persists hr₀ hexec hw (by omega)
      (by omega : k_req + 1 ≤ j₂ + 1) hlead₁).2.2.1
    exact ⟨j₂, le_of_lt hj₂, by omega, by omega, (le_min hci_L le_rfl).trans hci_p, by
      rw [← logEntry?_take_of_le le_rfl, (le_lcpLen_iff.mp hcpl).2.2,
        logEntry?_take_of_le le_rfl, ← hsuf, logEntry?_append_left hidx_len₁, hlog₁]⟩
  choose! appStep happ_ge happ_ck happAt using happ_f
  exact ⟨max k_c ((Q.erase L).sup appStep), by omega, clock_max_sup_le (by omega) happ_ck,
    fun p hpQ k hk => if hpL : p = L then
      let ⟨_, hsuf⟩ := (window_leader_persists hr₀ hexec hw (by omega)
        (Nat.succ_le_succ hk_c) hlead₁).2.2.1
      hpL ▸ window_appliedAt_persists hr₀ hexec hw hw.leader_mem (by omega)
        ((Nat.succ_le_succ (le_max_left _ _)).trans hk)
        ⟨by omega, hci_L, by rw [← hsuf, logEntry?_append_left hidx_len₁, hlog₁]⟩
    else
      let hp := Finset.mem_erase.mpr ⟨hpL, hpQ⟩
      window_appliedAt_persists hr₀ hexec hw hpQ
        (hk_req.trans (hk_c.trans ((happ_ge p hp).trans (Nat.le_succ _))))
        ((Nat.succ_le_succ ((Finset.le_sup hp).trans (le_max_right _ _))).trans hk) (happAt p hp)⟩

/-- **Caught-up Post-GST Commit Latency (`≤ 3 * Δ + c`):** when every follower `p ∈ Q \ {L}` is
already caught up at `k_req + 1` (`D = 0`), the command commits across `Q` within
`3 * Δ + (2 * c_send + c_comm)` ticks. -/
theorem raft_timed_postGST_commit_bound_caughtUp {k_req : ℕ} {v : V}
    (hreact : RaftTimedCommitReacts Q L k₀ c_send c_comm ss xs clock)
    (hk_req : k₀ ≤ k_req) (hreq : xs k_req = .clientRequest L v)
    (hcu : ∀ p ∈ Q, p ≠ L → ((ss (k_req + 1)).servers L).nextIndex p - 1 ≤
      lcpLen ((ss (k_req + 1)).servers p).log ((ss (k_req + 1)).servers L).log) :
    ∃ k_comm, k_req ≤ k_comm ∧
      clock k_comm ≤ clock k_req + 3 * Δ + (2 * c_send + c_comm) ∧
      ∀ p ∈ Q, ∀ k, k_comm + 1 ≤ k →
        AppliedAt (ss k) p (((ss k_req).servers L).log.length + 1) ⟨t, v⟩ :=
  let ⟨k_comm, hge, hck, happ⟩ := raft_timed_postGST_commit_bound (D := 0) hr₀ hexec hw hmono
    hgst hc hreact hk_req hreq fun p hpQ hpL => le_of_eq (Nat.sub_eq_zero_of_le (hcu p hpQ hpL))
  ⟨k_comm, hge, by omega, happ⟩

end CommitBound

/-! ### Negative witness: heartbeat timeout violation when `0 < hInt` and `eTimeout ≤ hInt + Δ` -/

section HeartbeatViolation

private def violList : List (RaftAction (Fin 2) Unit) :=
  [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
   .becomeLeader 0, .sendAppendEntries 0 1 0, .recvAppendEntries 1 1 0 0 0 [] 0,
   .recvAppendEntriesReply 0 1 1 true 0, .sendAppendEntries 0 1 0,
   .startElection 1, .recvAppendEntries 1 1 0 0 0 [] 0,
   .recvAppendEntriesReply 0 2 1 false 0, .recvRequestVote 0 2 1 0 0,
   .recvRequestVoteReply 1 2 0 true]

private def violIdx (Δ n : ℕ) : ℕ :=
  if n ≤ 7 then n else if n ≤ 7 + Δ then 7 else n - Δ

private def violPre (i : ℕ) : RaftState (Fin 2) Unit :=
  (violList.take i).foldl raftStep raftInitState

private def violAct (Δ n : ℕ) : RaftAction (Fin 2) Unit := violList[violIdx Δ n]?.getD .stutter

private def violSt (Δ n : ℕ) : RaftState (Fin 2) Unit := violPre (violIdx Δ n)

private def violCk (hInt Δ n : ℕ) : ℕ :=
  if n ≤ 6 then 0 else if n ≤ 7 + Δ then hInt + (n - 7) else hInt + Δ

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (p : Fin 2) : P p :=
  match p with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma violPre7_loop : ∀ r : Fin 3,
    raftEnabled (violPre 7) (violList[4 + r.val]'(show 4 + r.val < 13 by omega)) ∧
      raftStep (violPre 7) (violList[4 + r.val]'(show 4 + r.val < 13 by omega)) = violPre 7
  | 0 | 1 | 2 => ⟨by decide, RaftState.eq_of_fields (by decide) <| by
      refine forall_fin2 ?_ ?_ <;> exact ⟨by decide, by decide, by decide, by decide, by decide,
        by decide, forall_fin2 (by decide) (by decide), forall_fin2 (by decide) (by decide)⟩⟩

private lemma fold_take_succ {P : Type*} [DecidableEq P]
    {l : List (RaftAction P Unit)} {s₀ : RaftState P Unit} {n : ℕ} (hn : n < l.length) :
    raftStep ((l.take n).foldl raftStep s₀) l[n] = (l.take (n + 1)).foldl raftStep s₀ := by
  simp only [List.take_succ_eq_append_getElem hn, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private lemma violIdx_mid {Δ n : ℕ} (h1 : 7 ≤ n) (h2 : n ≤ 7 + Δ) : violIdx Δ n = 7 := by
  grind [violIdx]

private lemma violIdx_hi {Δ n : ℕ} (h : 8 + Δ ≤ n) : violIdx Δ n = n - Δ := by grind [violIdx]

private lemma violCk_hi {hInt Δ n : ℕ} (h : 8 + Δ ≤ n) : violCk hInt Δ n = hInt + Δ := by
  grind [violCk]

private lemma viol_omega (Δ : ℕ) :
    raftLts.OmegaExecution (ωSequence.mk (violSt Δ)) (ωSequence.mk (violAct Δ)) := fun n => by
  change raftEnabled (violPre (violIdx Δ n)) (violAct Δ n) ∧
    violPre (violIdx Δ (n + 1)) = raftStep (violPre (violIdx Δ n)) (violAct Δ n)
  if hmid : 7 ≤ n ∧ n < 7 + Δ then
    rw [violAct, violIdx_mid hmid.1 (by omega), violIdx_mid (by omega) (by omega)]
    exact ⟨(violPre7_loop 0).1, (violPre7_loop 0).2.symm⟩
  else
    have hstep : violIdx Δ (n + 1) = violIdx Δ n + 1 := by grind [violIdx]
    if hlt : violIdx Δ n < 13 then
      rw [violAct, List.getElem?_eq_getElem (show _ < violList.length from hlt), Option.getD_some,
        hstep]
      exact ⟨(by decide : ∀ i : Fin 13, raftEnabled (violPre i) violList[i]) ⟨_, hlt⟩,
        (fold_take_succ (show _ < violList.length from hlt)).symm⟩
    else
      have hle : violList.length ≤ violIdx Δ n := show 13 ≤ _ by omega
      simp [violAct, violPre, List.getElem?_eq_none hle, hstep, raftEnabled, raftEnabledCore,
        raftStep, raftStepCore, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ _))]

private def violDelIdx : Fin 13 → Fin 13
  | 0 => 1 | 1 => 2 | 4 => 5 | 5 => 6 | 7 => 9 | 8 => 11 | 9 => 10 | 11 => 12 | i => i

private lemma viol_deliver {env : Envelope (Fin 2) (RaftMsg (Fin 2) Unit)} :
    ∀ i : Fin 13, RaftActionEvent (violPre i) violList[i] (.send env) →
      (i.val < 7 → (violDelIdx i).val = i.val + 1 ∧ (violDelIdx i).val < 7) ∧
      (7 ≤ i.val → 8 ≤ (violDelIdx i).val) ∧
      RaftActionEvent (violPre (violDelIdx i)) violList[violDelIdx i] (.deliver env)
  | 0, ⟨0, hne, _⟩ | 8, ⟨1, hne, _⟩ => absurd rfl hne
  | 0, ⟨1, _, h⟩ | 8, ⟨0, _, h⟩ | 4, h | 7, h =>
    ⟨by decide, by decide, TimedEventKind.send.inj h ▸ Or.inl (by decide)⟩
  | 1, Or.inr h | 5, Or.inr h | 9, Or.inr h | 11, Or.inr h =>
    ⟨by decide, by decide, TimedEventKind.send.inj h ▸ congrArg TimedEventKind.deliver (by decide)⟩
  | 1, Or.inl h | 5, Or.inl h | 9, Or.inl h | 11, Or.inl h
  | 2, h | 3, h | 6, h | 10, h | 12, h => by cases h

private lemma viol_mdb (hInt Δ : ℕ) :
    MaxDelayBounded ∅ 0 Δ
      (raftTimedTrace (ωSequence.mk (violSt Δ)) (ωSequence.mk (violAct Δ))
        (ωSequence.mk (violCk hInt Δ))) := by
  rintro _ env _ _ ⟨k, rfl, hsent⟩
  change RaftActionEvent (violPre (violIdx Δ k)) (violAct Δ k) (.send env) at hsent
  if hlt : violIdx Δ k < 13 then
    rw [violAct, List.getElem?_eq_getElem (show _ < violList.length from hlt),
      Option.getD_some] at hsent
    obtain ⟨hj7, hj8, hdel⟩ := viol_deliver ⟨violIdx Δ k, hlt⟩ hsent
    set j := violDelIdx ⟨violIdx Δ k, hlt⟩
    if hk7 : k < 7 then
      have hjlt := (hj7 (by simpa [violIdx, ite_eq_left (by omega : k ≤ 7)] using hk7)).2
      exact ⟨0, by simp [violCk, show k ≤ 6 by omega], by omega, j,
        ite_eq_left (by omega : j.val ≤ 6), by
        simpa [violSt, violAct, violIdx, ite_eq_left (by omega : j.val ≤ 7),
          List.getElem?_eq_getElem (show j.val < violList.length from j.isLt)] using hdel⟩
    else
      have hjge : 8 ≤ j.val := hj8 (by grind [violIdx])
      have hck : hInt ≤ violCk hInt Δ k ∧ violCk hInt Δ k ≤ hInt + Δ := by grind [violCk]
      exact ⟨hInt + Δ, hck.2, by
          change hInt + Δ ≤ max (violCk hInt Δ k) 0 + Δ
          omega,
        j + Δ, violCk_hi (by omega), by
        simpa [violSt, violAct, violIdx_hi (show 8 + Δ ≤ j.val + Δ by omega),
          List.getElem?_eq_getElem (show j.val < violList.length from j.isLt)] using hdel⟩
  else
    simp [violAct, List.getElem?_eq_none (show violList.length ≤ violIdx Δ k from show 13 ≤ _ by
      omega), RaftActionEvent] at hsent

private lemma viol_timeout {hInt Δ eTimeout : ℕ} (hviol : eTimeout ≤ hInt + Δ) :
    TimeoutRespectsContact Finset.univ 0 1 eTimeout
      (ωSequence.mk (violAct Δ)) (ωSequence.mk (violCk hInt Δ)) := fun p _ hp0 k₁ k₂ hlt hcon hse =>
  have hp1 : p = 1 := match p with | ⟨0, _⟩ => absurd rfl hp0 | ⟨1, _⟩ => rfl
  have hidx2 : violIdx Δ k₂ = 8 := if hlt2 : violIdx Δ k₂ < 13 then
    (by decide : ∀ i : Fin 13, violList[i] = .startElection 1 → i.val = 8) ⟨_, hlt2⟩
      (by simpa [violAct, List.getElem?_eq_getElem (show _ < violList.length from hlt2), hp1]
        using hse)
    else by simp [violAct, List.getElem?_eq_none
      (show violList.length ≤ violIdx Δ k₂ from show 13 ≤ _ by omega)] at hse
  have hk₂ : k₂ = 8 + Δ := by grind [violIdx]
  have hck₁ : violCk hInt Δ k₁ = 0 := if h6 : k₁ ≤ 6 then ite_eq_left h6 else by
    simp [violAct, violIdx_mid (show 7 ≤ k₁ by omega) (show k₁ ≤ 7 + Δ by omega),
      violList, LeaderContact] at hcon
  by simpa [hk₂, hck₁, violCk_hi le_rfl] using hviol

/-- **Negative Witness: Heartbeat Timeout Violation (`0 < hInt`, `eTimeout ≤ hInt + Δ`)**
([OngaroOusterhout2014], §5.6, p. 313): whenever `0 < hInt` and `eTimeout ≤ hInt + Δ`, a fault-free
post-`GST = 0` `Consensus.MaxDelayBounded` execution on `Fin 2` respects `TimeoutRespectsContact`
and reactive `PeriodicHeartbeats`, yet follower `1` legally times out at step `8 + Δ` (clock
`hInt + Δ`) and forces leader `0` to step down to `.follower` in term `2`. -/
theorem exists_raft_heartbeat_timeout_violation (hInt Δ eTimeout : ℕ)
    (hhInt : 0 < hInt) (hviol : eTimeout ≤ hInt + Δ) :
    ∃ (ss : ωSequence (RaftState (Fin 2) Unit)) (xs : ωSequence (RaftAction (Fin 2) Unit))
      (clock : ωSequence ℕ),
      ss 0 = raftInitState ∧ raftLts.OmegaExecution ss xs ∧ Monotone clock ∧
      MaxDelayBounded ∅ 0 Δ (raftTimedTrace ss xs clock) ∧
      TimeoutRespectsContact Finset.univ 0 1 eTimeout xs clock ∧
      PeriodicHeartbeats 0 1 1 hInt 5 ss xs clock ∧
      ((ss 5).servers 0).role = .leader ∧ ((ss 5).servers 0).currentTerm = 1 ∧
      clock 5 = 0 ∧
      xs (8 + Δ) = .startElection 1 ∧ clock (8 + Δ) = hInt + Δ ∧
      ((ss (11 + Δ)).servers 0).role = .follower ∧ ((ss (11 + Δ)).servers 0).currentTerm = 2 := by
  have hi8 : violIdx Δ (8 + Δ) = 8 := by rw [violIdx_hi le_rfl, Nat.add_sub_cancel]
  have hi11 : violIdx Δ (11 + Δ) = 11 := by rw [violIdx_hi (by omega), Nat.add_sub_cancel]
  refine ⟨ωSequence.mk (violSt Δ), ωSequence.mk (violAct Δ), ωSequence.mk (violCk hInt Δ),
    rfl, viol_omega Δ, fun _ _ h => by grind [violCk],
    viol_mdb hInt Δ, viol_timeout hviol, ⟨⟨rfl, rfl, rfl⟩, fun k hk hlead => ?_⟩,
    (by decide : ((violPre 5).servers 0).role = .leader),
    (by decide : ((violPre 5).servers 0).currentTerm = 1), rfl,
    congrArg (fun i => violList[i]?.getD RaftAction.stutter) hi8, violCk_hi le_rfl,
    by simpa [violSt, hi11] using (by decide : ((violPre 11).servers 0).role = .follower),
    by simpa [violSt, hi11] using (by decide : ((violPre 11).servers 0).currentTerm = 2)⟩
  if h7 : k ≤ 7 then exact Or.inl (by grind [violCk])
  else if h10 : k ≤ 10 + Δ then
    exact Or.inr ⟨min (k - 1) (7 + Δ), by omega, by omega, by grind [violCk], 0,
      congrArg (fun i => violList[i]?.getD RaftAction.stutter)
        (violIdx_mid (Δ := Δ) (by omega) (Nat.min_le_right _ _))⟩
  else
    exact absurd (by simpa [violSt, hi11] using (hlead (11 + Δ) (by omega) (by omega)).1)
      (by decide)

end HeartbeatViolation

/-! ### Positive timed non-vacuity witness (`StrictMono` clock and `hInt = 0`) -/

section PositiveTimedWitness

private def posList : List (RaftAction (Fin 3) Unit) :=
  [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
   .becomeLeader 0, .clientRequest 0 (), .sendAppendEntries 0 1 1,
   .recvAppendEntries 1 1 0 0 0 [⟨1, ()⟩] 0, .recvAppendEntriesReply 0 1 1 true 1,
   .advanceCommitIndex 0 1, .sendAppendEntries 0 1 1,
   .recvAppendEntries 1 1 0 1 1 [] 1, .recvAppendEntriesReply 0 1 1 true 1]

private def posIdx (n : ℕ) : ℕ := if n < 9 then n else 9 + (n - 9) % 3

private lemma posIdx_lt12 (n : ℕ) : posIdx n < 12 := by grind [posIdx]

private def posPre (i : ℕ) : RaftState (Fin 3) Unit :=
  (posList.take i).foldl raftStep raftInitState

private def posAct (n : ℕ) : RaftAction (Fin 3) Unit := posList[posIdx n]'(posIdx_lt12 n)

private def posSt (n : ℕ) : RaftState (Fin 3) Unit := posPre (min n 12)

private def posActOk : RaftAction (Fin 3) Unit → Bool
  | .drop _ | .restart _ | .startElection _ => false
  | .clientRequest p _ => p == 0
  | .recvRequestVote _ tm c _ _ => tm == 1 && c == 0
  | .recvRequestVoteReply _ tm _ _ | .recvAppendEntriesReply _ tm _ _ _ => tm == 1
  | .recvAppendEntries _ tm l _ _ _ _ => tm == 1 && l == 0
  | _ => true

private lemma posPre12_loop : ∀ r : Fin 3,
    raftEnabled (posPre 12) (posList[9 + r.val]'(show 9 + r.val < 12 by omega)) ∧
      raftStep (posPre 12) (posList[9 + r.val]'(show 9 + r.val < 12 by omega)) = posPre 12
  | 0 | 1 | 2 => ⟨by decide, RaftState.eq_of_fields (by decide) (by decide)⟩

private lemma posIdx_eq_of_lt12 {n : ℕ} (h : n < 12) : posIdx n = n := by grind [posIdx]

private lemma pos_omega :
    raftLts.OmegaExecution (ωSequence.mk posSt) (ωSequence.mk posAct) := fun n => by
  change raftEnabled (posSt n) (posAct n) ∧ posSt (n + 1) = raftStep (posSt n) (posAct n)
  if h12 : n < 12 then
    simp only [posSt, posAct, Nat.min_eq_left (by omega : n ≤ 12),
      Nat.min_eq_left (by omega : n + 1 ≤ 12), posIdx_eq_of_lt12 h12]
    exact ⟨(by decide : ∀ i : Fin 12, raftEnabled (posPre i) posList[i]) ⟨n, h12⟩,
      (fold_take_succ (show n < posList.length from h12)).symm⟩
  else
    simp only [posSt, posAct, Nat.min_eq_right (by omega : 12 ≤ n),
      Nat.min_eq_right (by omega : 12 ≤ n + 1),
      show posIdx n = 9 + (n - 9) % 3 from ite_eq_right (by omega)]
    exact ⟨(posPre12_loop ⟨(n - 9) % 3, Nat.mod_lt _ (by decide)⟩).1,
      (posPre12_loop ⟨(n - 9) % 3, Nat.mod_lt _ (by decide)⟩).2.symm⟩

private def posDelIdx : Fin 12 → Fin 12
  | 0 => 1 | 1 => 2 | 5 => 6 | 6 => 7 | 9 => 10 | 10 => 11 | i => i

private lemma pos_deliver {env : Envelope (Fin 3) (RaftMsg (Fin 3) Unit)} (hdest : env.dest ≠ 2) :
    ∀ i : Fin 12, RaftActionEvent (posPre i) posList[i] (.send env) →
      (posDelIdx i).val = i.val + 1 ∧
      RaftActionEvent (posPre (posDelIdx i)) posList[posDelIdx i] (.deliver env)
  | 0, ⟨0, hne, _⟩ => absurd rfl hne
  | 0, ⟨2, _, h⟩ => absurd (congrArg Envelope.dest (TimedEventKind.send.inj h)) hdest
  | 0, ⟨1, _, h⟩ | 5, h | 9, h => ⟨rfl, TimedEventKind.send.inj h ▸ Or.inl (by decide)⟩
  | 1, Or.inr h | 6, Or.inr h | 10, Or.inr h =>
    ⟨rfl, TimedEventKind.send.inj h ▸ congrArg TimedEventKind.deliver (by decide)⟩
  | 1, Or.inl h | 6, Or.inl h | 10, Or.inl h
  | 2, h | 3, h | 4, h | 7, h | 8, h | 11, h => by cases h

private lemma pos_causal :
    CausalDelayBounded (Finset.univ \ ({0, 1} : Finset (Fin 3))) 0 1
      (ωSequence.mk posSt) (ωSequence.mk posAct) (ωSequence.mk id) :=
  fun k env _ hdest hsent => ⟨k + 1, Nat.lt_succ_self k, by simp, by
    change RaftActionEvent (posSt k) (posAct k) (.send env) at hsent
    change RaftActionEvent (posSt (k + 1)) (posAct (k + 1)) (.deliver env)
    if h12 : k < 12 then
      simp only [posSt, posAct, Nat.min_eq_left (by omega : k ≤ 12), posIdx_eq_of_lt12 h12] at hsent
      have hd2 : env.dest ≠ 2 := fun h => hdest (by simp [h])
      obtain ⟨heq, hdel⟩ := pos_deliver hd2 ⟨k, h12⟩ hsent
      have hlt' : k + 1 < 12 := heq ▸ (posDelIdx ⟨k, h12⟩).isLt
      simpa [posSt, posAct, Nat.min_eq_left (by omega : k + 1 ≤ 12),
        posIdx_eq_of_lt12 hlt', heq] using hdel
    else
      simp only [posSt, posAct, Nat.min_eq_right (by omega : 12 ≤ k),
        Nat.min_eq_right (by omega : 12 ≤ k + 1),
        show posIdx k = 9 + (k - 9) % 3 from ite_eq_right (by omega),
        show posIdx (k + 1) = 9 + (k + 1 - 9) % 3 from ite_eq_right (by omega)] at hsent ⊢
      rcases (by omega : (k - 9) % 3 = 0 ∨ (k - 9) % 3 = 1 ∨ (k - 9) % 3 = 2) with h0 | h1 | h2
      · simp only [h0, show (k + 1 - 9) % 3 = 1 by omega, posList, RaftActionEvent] at hsent ⊢
        exact TimedEventKind.send.inj hsent ▸ Or.inl (by decide)
      · simp only [h1, show (k + 1 - 9) % 3 = 2 by omega, posList, RaftActionEvent] at hsent ⊢
        exact hsent.elim (fun h => by cases h) fun h =>
          TimedEventKind.send.inj h ▸ congrArg TimedEventKind.deliver (by decide)
      · simp [h2, posList, RaftActionEvent] at hsent⟩

private lemma posAct_ok {j : ℕ} (hj : 0 < j) : posActOk (posAct j) = true :=
  (by decide : ∀ i : Fin 12, i.val ≠ 0 → posActOk posList[i] = true) ⟨posIdx j, posIdx_lt12 j⟩
    (by grind [posIdx])

/-- Positive timed witness on `Fin 3` with proper strict-majority quorum `Q = {0, 1}`: satisfies
`RaftPostStabilizationWindow`, `CausalDelayBounded` (`Δ = 1`), `RaftTimedCommitReacts` (exercising
`.clientRequest 0 ()` and `commit_react` non-vacuously at step 8), `TimeoutRespectsContact`
(`eTimeout = 5`), and reactive `PeriodicHeartbeats` under `StrictMono` clock (`hInt = 3`,
`hInt + Δ < 5`) and at `hInt = 0`. -/
private example :
    ∃ (ss : ωSequence (RaftState (Fin 3) Unit)) (xs : ωSequence (RaftAction (Fin 3) Unit))
      (clock : ωSequence ℕ),
      ss 0 = raftInitState ∧ raftLts.OmegaExecution ss xs ∧ StrictMono clock ∧
      RaftPostStabilizationWindow ({0, 1} : Finset (Fin 3)) 0 1 0 ss xs ∧
      CausalDelayBounded (Finset.univ \ ({0, 1} : Finset (Fin 3))) 0 1 ss xs clock ∧
      RaftTimedCommitReacts ({0, 1} : Finset (Fin 3)) 0 0 4 1 ss xs clock ∧
      TimeoutRespectsContact ({0, 1} : Finset (Fin 3)) 0 1 5 xs clock ∧
      PeriodicHeartbeats 0 1 1 3 6 ss xs clock ∧
      PeriodicHeartbeats 0 1 1 0 6 ss xs (ωSequence.const 0) ∧
      xs 4 = .clientRequest 0 () ∧ CanAdvanceCommit ((ss 8).servers 0) 1 ∧
      xs 8 = .advanceCommitIndex 0 1 := by
  have ok {j : ℕ} {a : RaftAction (Fin 3) Unit} (h : posAct j = a) (hne : a ≠ .startElection 0) :
      posActOk a = true := h ▸ posAct_ok (Nat.pos_of_ne_zero fun hj0 =>
        hne (h.symm.trans (hj0 ▸ rfl)))
  have hsend (m : ℕ) : posAct (9 + 3 * m) = .sendAppendEntries 0 1 1 := by
    have hi : posIdx (9 + 3 * m) = 9 := by
      rw [posIdx, ite_eq_right (by omega)]
      omega
    simp [posAct, hi, posList]
  have hlen (n : ℕ) : ((posSt n).servers 0).log.length ≤ 1 :=
    (by decide : ∀ i : Fin 13, ((posPre i).servers 0).log.length ≤ 1) ⟨min n 12, by omega⟩
  refine ⟨ωSequence.mk posSt, ωSequence.mk posAct, ωSequence.mk id, rfl, pos_omega, fun _ _ h => h,
    ⟨by decide, by decide, rfl, by decide,
      fun _ _ => by simp [posSt, posPre, raftInitState, raftInitServer],
      fun _ _ => by simp [posSt, posPre, raftInitState, raftInitServer, LogUpToDate.refl],
      fun _ _ _ _ h => by simpa [posActOk] using ok h (by simp),
      fun j hj _ _ h => by simpa [show posAct j = _ from h, posActOk] using posAct_ok hj,
      fun _ _ _ _ hp _ h => by simpa [posActOk, hp] using ok h (by simp),
      fun _ _ _ _ _ _ _ _ h =>
        (by simpa [posActOk] using ok h (by simp) : _ ∧ _).imp le_of_eq fun c _ => c,
      fun _ _ _ _ _ _ _ h => le_of_eq (by simpa [posActOk] using ok h (by simp)),
      fun _ _ _ _ _ _ _ _ _ _ h =>
        let ⟨ht, hl⟩ := (by simpa [posActOk] using ok h (by simp) : _ ∧ _)
        ⟨le_of_eq ht, fun _ => hl, fun hlt => absurd ht (ne_of_lt hlt)⟩,
      fun _ _ _ _ _ _ _ _ h => le_of_eq (by simpa [posActOk] using ok h (by simp))⟩,
    pos_causal, ⟨fun k _ hlead p hp hp0 => ?_, fun k idx _ hadv => ?_⟩,
    fun _ _ _ _ k₂ hlt _ hse => by
      simpa [show posAct k₂ = _ from hse, posActOk] using posAct_ok (show 0 < k₂ by omega),
    ⟨⟨rfl, rfl, rfl⟩, fun k hk _ => if h9 : k ≤ 9 then Or.inl (show k ≤ 6 + 3 by omega)
      else Or.inr ⟨9 + 3 * ((k - 10) / 3), by omega, by omega,
        show k ≤ 9 + 3 * ((k - 10) / 3) + 3 by omega, 1, hsend _⟩⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => Or.inl le_rfl⟩, rfl, by decide, rfl⟩
  · have hp1 : p = 1 := Finset.mem_singleton.mp ((Finset.mem_insert.mp hp).resolve_left hp0)
    have hk3 : 3 ≤ k := by_contra fun h =>
      (by decide : ∀ i : Fin 4, ((posPre i).servers 0).role ≠ .leader) ⟨k + 1, by omega⟩
        (by simpa [posSt, Nat.min_eq_left (by omega : k + 1 ≤ 12)] using hlead)
    exact hp1.symm ▸ if h5 : k < 5 then ⟨5, h5, show 5 ≤ k + 4 by omega, 1, hlen 5, rfl⟩
      else ⟨9 + 3 * ((k - 6) / 3), by omega, show 9 + 3 * ((k - 6) / 3) ≤ k + 4 by omega,
        1, hlen _, hsend _⟩
  · have hidx1 : idx = 1 := by
      have : ((posSt (k + 1)).servers 0).commitIndex < idx := hadv.2.1
      have : idx ≤ ((posSt (k + 1)).servers 0).log.length := hadv.2.2.1
      have := hlen (k + 1)
      omega
    have hk7 : min (k + 1) 12 = 8 := by_contra fun hne =>
      (by decide : ∀ i : Fin 13, i.val ≠ 8 → ¬ CanAdvanceCommit ((posPre i).servers 0) 1)
        ⟨min (k + 1) 12, by omega⟩ hne (hidx1 ▸ hadv)
    exact ⟨8, by omega, show 8 ≤ k + 1 by omega, 1, by omega, rfl⟩

end PositiveTimedWitness

end Cslib.Distributed.Raft
