/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
import CslibFrontier.Computability.Distributed.AsyncNet
import CslibFrontier.Computability.Distributed.Raft.CoreInvariant
import CslibFrontier.Computability.Distributed.Raft.Safety
import Mathlib.Order.Prod.Lex.Basic

/-!
# Universal Fair-Execution Election and Commit Liveness for Raft

Upgrades `CslibFrontier.Computability.Distributed.Raft.Liveness` to universal `OmegaExecution`
election and commit liveness over `raftLts` ([OngaroOusterhout2014], Fig. 2, p. 308; §§5.2-5.6).

## Main definitions and results

* `Cslib.Distributed.Raft.exists_max_logUpToDate_in_quorum`,
  `Cslib.Distributed.Raft.logMatchAt_iff_le_lcpLen`: quorum max log and `lcpLen` match.
* `Cslib.Distributed.Raft.RaftPostStabilizationWindow`,
  `Cslib.Distributed.Raft.RaftPostStabilizationFair`: majority isolation and weak fairness.
* `Cslib.Distributed.Raft.raft_fair_election_liveness`,
  `Cslib.Distributed.Raft.raft_fair_follower_catchUp`,
  `Cslib.Distributed.Raft.raft_fair_commit_liveness`: universal election, catch-up, and commit.
* `Cslib.Distributed.Raft.exists_fair_raft_omegaExecution`,
  `Cslib.Distributed.Raft.exists_raft_splitVote_livelock`: `Fin 3` non-vacuity and `Fin 2` livelock.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 2 (p. 308) and §§5.2-5.6 (pp. 309-314)
* [C. Dwork, N. Lynch, and L. Stockmeyer, *Consensus in the Presence of Partial Synchrony*,
  JACM 35(2), 1988][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.Raft

open Cslib Cslib.ωSequence
open Cslib.ForMathlib.List (lcpLen le_lcpLen_iff)

/-! ### Quorum maximal log and longest common prefix -/

/-- Every nonempty server subset `Q` contains a server with a maximally up-to-date log in `Q`. -/
theorem exists_max_logUpToDate_in_quorum {P V : Type*} {Q : Finset P}
    (hQ : Q.Nonempty) (s : RaftState P V) :
    ∃ L ∈ Q, ∀ p ∈ Q, LogUpToDate (lastLogTerm (s.servers L).log) (lastLogIndex (s.servers L).log)
      (lastLogTerm (s.servers p).log) (lastLogIndex (s.servers p).log) :=
  let ⟨L, hLQ, hmax⟩ := Q.exists_max_image
    (fun p => toLex (lastLogTerm (s.servers p).log, lastLogIndex (s.servers p).log)) hQ
  ⟨L, hLQ, fun p hp => by simpa [Prod.Lex.le_iff, LogUpToDate, eq_comm] using hmax p hp⟩

/-- Every index `k ≤ lcpLen l₁ l₂` satisfies `LogMatchAt l₁ k (logTerm l₂ k)`. -/
theorem logMatchAt_of_le_lcpLen {V : Type*} [DecidableEq V]
    {l₁ l₂ : List (LogEntry V)} {k : ℕ} (hk : k ≤ lcpLen l₁ l₂) :
    LogMatchAt l₁ k (logTerm l₂ k) :=
  let ⟨h₁, _, htk⟩ := le_lcpLen_iff.mp hk
  ⟨h₁, by rw [← logTerm_take_of_le le_rfl, htk, logTerm_take_of_le le_rfl]⟩

private lemma shadow_of_reachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s : RaftState P V} (hr : RaftReachable s) :
    ∃ sh : RaftShadow P V, RaftInvariant sh ∧ s.msgs ⊆ sh.state.msgs ∧
      s.servers = sh.state.servers :=
  let ⟨_, hmtr⟩ := hr
  let h := mTr_sim_shadow hmtr shadowInit Finset.Subset.rfl rfl
  ⟨_, raftInvariant_of_mTr h.mtr raftInvariant_init, h.msgs_sub, h.servers_eq⟩

/-- In any reachable Raft state, `LogMatchAt (s.servers p).log k (logTerm (s.servers L).log k)`
holds iff `k ≤ lcpLen (s.servers p).log (s.servers L).log`. -/
theorem logMatchAt_iff_le_lcpLen {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {s : RaftState P V} (hr : RaftReachable s) {p L : P} {k : ℕ} :
    LogMatchAt (s.servers p).log k (logTerm (s.servers L).log k) ↔
      k ≤ lcpLen (s.servers p).log (s.servers L).log := by
  refine ⟨fun hmat => ?_, logMatchAt_of_le_lcpLen⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ m =>
    obtain ⟨e₁, he₁⟩ := logEntry?_isSome_of_bounds (Nat.succ_pos m) hmat.1
    cases he₂ : logEntry? (s.servers L).log (m + 1) with
    | none =>
      obtain ⟨_, hinv, _, hsrv⟩ := shadow_of_reachable hr
      have := (hsrv ▸ (hinv.log.server_goodLog p).1).pos (m + 1) e₁ he₁
      have := (logTerm_eq_of_logEntry?_some he₁).symm.trans (hmat.2.trans
        (by simp only [logTerm, he₂, Option.map_none, Option.getD_none] :
          logTerm (s.servers L).log (m + 1) = 0))
      omega
    | some e₂ =>
      exact le_lcpLen_iff.mpr ⟨hmat.1, logEntry?_some_le he₂,
        raft_logMatching hr (LTS.CanReach.refl _ s) he₁ he₂
          ((logTerm_eq_of_logEntry?_some he₁).symm.trans
            (hmat.2.trans (logTerm_eq_of_logEntry?_some he₂)))⟩

/-! ### Post-stabilization isolation window and fair-execution predicates -/

/-- **Post-stabilization operational majority isolation window** ([OngaroOusterhout2014], §§5.2,
5.6): from `k₀`, majority `Q` has up-to-date `L ∈ Q` starting term `t`, with no restarts, competing
elections, stale client requests, or higher/competing-term RPC interference on `Q`. -/
structure RaftPostStabilizationWindow {P V : Type*} [Fintype P] (Q : Finset P) (L : P) (t k₀ : ℕ)
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V)) : Prop where
  /-- `Q` is a strict majority of the cluster. -/
  quorum_maj : Fintype.card P < 2 * Q.card
  /-- Distinguished candidate `L` belongs to operational quorum `Q`. -/
  leader_mem : L ∈ Q
  /-- Candidate `L` initiates the term-`t` election at stabilization step `k₀`. -/
  start_election : xs k₀ = .startElection L
  /-- `L`'s election raises its `currentTerm` from `t - 1` to `t`. -/
  term_eq : ((ss k₀).servers L).currentTerm + 1 = t
  /-- Every server in `Q` is strictly below term `t` at stabilization step `k₀`. -/
  terms_lt : ∀ p ∈ Q, ((ss k₀).servers p).currentTerm < t
  /-- `L`'s log at `k₀` is at least as up-to-date as every server's log in `Q`. -/
  log_upToDate : ∀ p ∈ Q, LogUpToDate (lastLogTerm ((ss k₀).servers L).log)
    (lastLogIndex ((ss k₀).servers L).log) (lastLogTerm ((ss k₀).servers p).log)
    (lastLogIndex ((ss k₀).servers p).log)
  /-- No server in `Q` restarts from step `k₀` onward. -/
  no_restart_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, xs j ≠ .restart p
  /-- No server in `Q` starts another election strictly after step `k₀`. -/
  no_other_election_Q : ∀ j, k₀ < j → ∀ p ∈ Q, xs j ≠ .startElection p
  /-- No server in `Q \ {L}` accepts stale client requests from step `k₀` onward. -/
  no_stale_clientRequest_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, p ≠ L → ∀ cmd, xs j ≠ .clientRequest p cmd
  /-- `RequestVote` RPCs to `Q` from `k₀` onward have term `≤ t`, with term `t` solely from `L`. -/
  no_competing_rv_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, ∀ term cand idx lt,
    xs j = .recvRequestVote p term cand idx lt → term ≤ t ∧ (term = t → cand = L)
  /-- `RequestVote` replies to `Q` from `k₀` onward have term `≤ t`. -/
  no_higher_rvr_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, ∀ term voter g,
    xs j = .recvRequestVoteReply p term voter g → term ≤ t
  /-- `AppendEntries` to `Q` from `k₀`: term `≤ t`, term `t` from `L`, `< t` below `p`'s term. -/
  no_competing_ae_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, ∀ term leader pi pt es lc,
    xs j = .recvAppendEntries p term leader pi pt es lc →
      term ≤ t ∧ (term = t → leader = L) ∧ (term < t → term < ((ss j).servers p).currentTerm)
  /-- `AppendEntries` replies to `Q` from `k₀` onward have term `≤ t`. -/
  no_higher_aer_Q : ∀ j, k₀ ≤ j → ∀ p ∈ Q, ∀ term follower ok mi,
    xs j = .recvAppendEntriesReply p term follower ok mi → term ≤ t

/-- **Post-stabilization fair execution** ([OngaroOusterhout2014], §§5.2-5.6): extends
`RaftPostStabilizationWindow` with weak fairness for RPC delivery and leader transitions on `Q`. -/
structure RaftPostStabilizationFair {P V : Type*} [Fintype P] (Q : Finset P) (L : P) (t k₀ : ℕ)
    (ss : ωSequence (RaftState P V)) (xs : ωSequence (RaftAction P V)) : Prop
    extends RaftPostStabilizationWindow Q L t k₀ ss xs where
  /-- Fair delivery of `L`'s term-`t` `RequestVote` to every follower `p ∈ Q \ {L}`. -/
  fair_requestVote : ∀ j, k₀ < j → ∀ idx lt, RaftMsg.requestVote t L idx lt ∈ (ss j).msgs →
    ∀ p ∈ Q, p ≠ L → ∃ j', j ≤ j' ∧ xs j' = .recvRequestVote p t L idx lt
  /-- Fair delivery of term-`t` `RequestVote` replies from `Q` to `L`. -/
  fair_requestVoteReply : ∀ j, k₀ < j → ∀ p ∈ Q, ∀ g,
    RaftMsg.requestVoteReply t p L g ∈ (ss j).msgs →
    ∃ j', j ≤ j' ∧ xs j' = .recvRequestVoteReply L t p g
  /-- Weak fairness for `L` executing `.becomeLeader L` once enabled in term `t`. -/
  fair_becomeLeader : ∀ j, k₀ < j → raftEnabled (ss j) (.becomeLeader L) →
    ∃ j', j ≤ j' ∧ xs j' = .becomeLeader L
  /-- Weak fairness for leader `L` sending full-suffix `AppendEntries` to every `p ∈ Q \ {L}`. -/
  fair_sendAppendEntries : ∀ j, k₀ < j → ((ss j).servers L).role = .leader →
    ((ss j).servers L).currentTerm = t → ∀ p ∈ Q, p ≠ L →
    ∃ j', j ≤ j' ∧ ∃ c, ((ss j').servers L).log.length ≤ c ∧ xs j' = .sendAppendEntries L p c
  /-- Fair delivery of term-`t` `AppendEntries` packets from `L` to every `p ∈ Q \ {L}`. -/
  fair_appendEntries : ∀ j, k₀ < j → ∀ p ∈ Q, p ≠ L → ∀ pi pt es lc,
    RaftMsg.appendEntries t L p pi pt es lc ∈ (ss j).msgs →
    ∃ j', j ≤ j' ∧ xs j' = .recvAppendEntries p t L pi pt es lc
  /-- Fair delivery of term-`t` `AppendEntries` replies from `p ∈ Q \ {L}` to `L`. -/
  fair_appendEntriesReply : ∀ j, k₀ < j → ∀ p ∈ Q, p ≠ L → ∀ ok mi,
    RaftMsg.appendEntriesReply t p L ok mi ∈ (ss j).msgs →
    ∃ j', j ≤ j' ∧ xs j' = .recvAppendEntriesReply L t p ok mi
  /-- Weak fairness for leader `L` advancing `commitIndex` once `CanAdvanceCommit` holds. -/
  fair_advanceCommit : ∀ j, k₀ < j → ∀ k, CanAdvanceCommit ((ss j).servers L) k →
    ∃ j', j ≤ j' ∧ ∃ k', k ≤ k' ∧ xs j' = .advanceCommitIndex L k'

/-! ### Basic step helpers and shared post-stabilization window invariants -/

section BasicStepHelpers

variable {P V : Type*}

private def mkShadow (s : RaftState P V) : RaftShadow P V := { shadowInit with state := s }

private lemma raftStep_servers_eq_shadow [DecidableEq P] [DecidableEq V] (s : RaftState P V)
    (act : RaftAction P V) :
    (raftStep s act).servers = (shadowStep (mkShadow s) act).state.servers := by
  rw [shadowStep_state, raftStep]
  cases act <;> rfl

private lemma stepTermDown_ct_eq {sv : ServerState P V} {t : ℕ} (hle : sv.currentTerm ≤ t) :
    (stepTermDown sv t).currentTerm = t := by
  by_cases hlt : sv.currentTerm < t <;> simp [stepTermDown, hlt]
  omega

private lemma stepTermDown_ct_le {sv : ServerState P V} {term t : ℕ} (h1 : sv.currentTerm ≤ t)
    (h2 : term ≤ t) : (stepTermDown sv term).currentTerm ≤ t := by
  by_cases hlt : sv.currentTerm < term <;> simp [stepTermDown, hlt, h1, h2]

private lemma raftStep_currentTerm_le [DecidableEq P] [DecidableEq V] (s : RaftState P V)
    (act : RaftAction P V) (p : P) :
    (s.servers p).currentTerm ≤ ((raftStep s act).servers p).currentTerm :=
  raftStep_servers_eq_shadow s act ▸ shadowStep_currentTerm_le (mkShadow s) act p

/-- `currentTerm` is monotone non-decreasing along any `raftLts` `OmegaExecution`. -/
theorem omega_currentTerm_mono [Fintype P] [DecidableEq P] [DecidableEq V]
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    (hexec : raftLts.OmegaExecution ss xs) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (p : P) :
    ((ss k₁).servers p).currentTerm ≤ ((ss k₂).servers p).currentTerm :=
  Nat.le_induction le_rfl
    (fun k _ ih => ih.trans ((hexec k).2.symm ▸ raftStep_currentTerm_le (ss k) (xs k) p)) k₂ hle

private lemma raftReachable_of_omega [Fintype P] [DecidableEq P] [DecidableEq V]
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)} (hr₀ : RaftReachable (ss 0))
    (hexec : raftLts.OmegaExecution ss xs) (k : ℕ) : RaftReachable (ss k) :=
  hr₀.trans ⟨xs.extract 0 k, hexec.extract_mTr (Nat.zero_le k)⟩

private lemma omega_msgs_mono_of_no_drop [Fintype P] [DecidableEq P] [DecidableEq V]
    {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}
    (hexec : raftLts.OmegaExecution ss xs) (hnodrop : ∀ n m, xs n ≠ .drop m) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : (ss k₁).msgs ⊆ (ss k₂).msgs :=
  Nat.le_induction Finset.Subset.rfl (fun k _ ih => ih.trans <| (hexec k).2.symm ▸ by
    cases h : xs k with
    | drop m => exact absurd h (hnodrop k m)
    | startElection _ | recvRequestVote _ _ _ _ _ | sendAppendEntries _ _ _
    | recvAppendEntries _ _ _ _ _ _ _ => exact Finset.subset_insert _ _
    | _ => exact Finset.Subset.rfl) k₂ hle

private lemma elected_none_of_majority_terms_lt [Fintype P] {s : RaftState P V}
    {sh : RaftShadow P V} (hinv : RaftInvariant sh) (hsrv : s.servers = sh.state.servers)
    {Q : Finset P} (hQ : Fintype.card P < 2 * Q.card) {t : ℕ}
    (ht : ∀ p ∈ Q, (s.servers p).currentTerm < t) : sh.elected t = none := by
  classical
  cases hel : sh.elected t with
  | none => rfl
  | some c =>
    let ⟨_, _, _, hmaj, hvotes⟩ := hinv.term.elected_inv t c hel
    let ⟨v, hv⟩ := majority_inter_nonempty hQ hmaj
    exact absurd (ht v (Finset.mem_inter.mp hv).1)
      (not_lt.mpr (hsrv ▸ hinv.term.votedIn_term_le (hvotes v (Finset.mem_inter.mp hv).2)))

private lemma shadow_leaderLog_eq [Fintype P] {sh : RaftShadow P V} {s : RaftState P V}
    {L : P} {t : ℕ} (hinv : RaftInvariant sh) (hsrv : s.servers = sh.state.servers)
    (hlead : (s.servers L).role = .leader) (hct : (s.servers L).currentTerm = t) :
    sh.leaderLog t = some (s.servers L).log := by
  have h := hinv.term.leader_log (hsrv ▸ hlead)
  rwa [← hsrv, hct] at h

private lemma step_servers_ne_of_recvAE [DecidableEq P] [DecidableEq V] {s : RaftState P V}
    {p L leader : P} {term pi pt lc : ℕ} {es : List (LogEntry V)} (hpL : p ≠ L) :
    (raftStep s (.recvAppendEntries p term leader pi pt es lc)).servers L = s.servers L :=
  raftStepCore_servers_ne true s _ (by simp [RaftAction.target?, hpL])

end BasicStepHelpers

section BasicWindowInvariants

open ServerState

variable {P V : Type*} [Fintype P] {Q : Finset P} {L : P} {t k₀ : ℕ}
  {ss : ωSequence (RaftState P V)} {xs : ωSequence (RaftAction P V)}

private lemma window_recvAE_term_leader (hw : RaftPostStabilizationWindow Q L t k₀ ss xs)
    {p : P} (hpQ : p ∈ Q) {k term pi pt lc : ℕ} {leader : P} {es : List (LogEntry V)}
    (hk : k₀ ≤ k) (hact : xs k = .recvAppendEntries p term leader pi pt es lc)
    (hle : ((ss k).servers p).currentTerm ≤ term) : term = t ∧ leader = L :=
  let ⟨hle_t, heq_L, hlt_ct⟩ := hw.no_competing_ae_Q k hk p hpQ term leader pi pt es lc hact
  if hlt : term < t then absurd (hlt_ct hlt) (by omega) else ⟨by omega, heq_L (by omega)⟩

variable [DecidableEq P] [DecidableEq V]
  (hexec : raftLts.OmegaExecution ss xs) (hw : RaftPostStabilizationWindow Q L t k₀ ss xs)

include hexec hw

private lemma window_role_cand_base : ((ss (k₀ + 1)).servers L).role = .candidate := by
  simp [(hexec k₀).2, hw.start_election, raftStep, raftStepCore, startElectionStep]

private lemma window_leader_step {k : ℕ} (hk : k₀ + 1 ≤ k)
    (hct : ((ss k).servers L).currentTerm = t) (hvf : ((ss k).servers L).votedFor = some L) :
    let sv := (ss k).servers L
    let sv' := (ss (k + 1)).servers L
    sv' = sv ∨
      (∃ v, sv.role = .candidate ∧ sv' = { sv with votesGranted := insert v sv.votesGranted }) ∨
      (sv.role = .candidate ∧ sv' = sv.becomeLeaderStep L) ∨
      (∃ cmd, sv.role = .leader ∧ sv' = sv.clientRequestStep L cmd) ∨
      (∃ f, sv.role = .leader ∧ sv' = { sv with
        nextIndex := fun q => if q = f then max 1 (sv.nextIndex f - 1) else sv.nextIndex q }) ∨
      (∃ f mi, RaftMsg.appendEntriesReply t f L true mi ∈ (ss k).msgs ∧ sv.role = .leader ∧
        sv' = { sv with
          nextIndex := fun q => if q = f then max (sv.nextIndex f) (mi + 1) else sv.nextIndex q
          matchIndex := fun q => if q = f then max (sv.matchIndex f) mi else sv.matchIndex q }) ∨
      (∃ idx, CanAdvanceCommit sv idx ∧ sv' = { sv with commitIndex := idx }) := by
  have htr := hexec k
  rcases eq_or_ne (some L) (xs k).target? with htgt | htgt
  · cases hact : xs k <;>
      simp only [hact, RaftAction.target?, Option.some.injEq, reduceCtorEq] at htgt
    all_goals subst htgt
    case startElection => exact absurd hact (hw.no_other_election_Q k hk L hw.leader_mem)
    case restart => exact absurd hact (hw.no_restart_Q k (by omega) L hw.leader_mem)
    case becomeLeader => exact Or.inr <| Or.inr <| Or.inl ⟨(by simpa [hact, raftEnabled,
      raftEnabledCore] using htr.1 : _ ∧ _).1, by simp [htr.2, hact, raftStep, raftStepCore]⟩
    case clientRequest cmd => exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨cmd, by simpa [hact,
      raftEnabled, raftEnabledCore] using htr.1, by simp [htr.2, hact, raftStep, raftStepCore]⟩
    case advanceCommitIndex idx =>
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨idx, by simpa [hact,
        raftEnabled, raftEnabledCore, CanAdvanceCommit] using htr.1,
        by simp [htr.2, hact, raftStep, raftStepCore]⟩
    case recvRequestVote term cand idx lt =>
      obtain ⟨hle, heq⟩ := hw.no_competing_rv_Q k (by omega) L hw.leader_mem term cand idx lt hact
      have hsd := stepTermDown_eq_self (sv := (ss k).servers L) (term := term) (by omega)
      left
      simp only [htr.2, hact, raftStep, raftStepCore, ↓reduceIte, recvRequestVoteStep_def, hsd]
      split_ifs with hgr
      · obtain rfl := heq (hgr.1.trans (hsd.symm ▸ hct))
        cases h : (ss k).servers cand
        simp_all
      · rfl
    case recvRequestVoteReply term voter g =>
      have := hw.no_higher_rvr_Q k (by omega) L hw.leader_mem term voter g hact
      simp only [htr.2, hact, raftStep, raftStepCore, recvRequestVoteReplyStep, ↓reduceIte,
        show ¬ ((ss k).servers L).currentTerm < term by omega]
      split_ifs with hg
      · exact Or.inr <| Or.inl ⟨voter, hg.2.1, rfl⟩
      · exact Or.inl rfl
    case recvAppendEntries term leader pi pt es lc =>
      obtain ⟨hle, heq, _⟩ :=
        hw.no_competing_ae_Q k (by omega) L hw.leader_mem term leader pi pt es lc hact
      have hlt : term < t := lt_of_le_of_ne hle fun h =>
        (by simpa [hact, raftEnabled, raftEnabledCore] using htr.1 : _ ≠ _ ∧ _).1 (heq h).symm
      exact Or.inl (by simp [htr.2, hact, raftStep, raftStepCore, recvAppendEntriesStep_def,
        stepTermDown_eq_self (show ¬ ((ss k).servers L).currentTerm < term by omega), hct, hlt])
    case recvAppendEntriesReply term f ok mi =>
      have := hw.no_higher_aer_Q k (by omega) L hw.leader_mem term f ok mi hact
      simp only [htr.2, hact, raftStep, raftStepCore, recvAppendEntriesReplyStep, ↓reduceIte,
        show ¬ ((ss k).servers L).currentTerm < term by omega]
      split_ifs with hg hok
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨f, mi,
          by simpa [hact, raftEnabled, raftEnabledCore, hg.1, hct, hok] using htr.1, hg.2, rfl⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨f, hg.2, rfl⟩
      · exact Or.inl rfl
  · exact Or.inl (htr.2 ▸ raftStepCore_servers_ne true (ss k) (xs k) htgt.symm)

/-- Within a `RaftPostStabilizationWindow`, server `L` stays in term `t` with `votedFor = some L`
and role `.candidate` or `.leader` from `k₀ + 1` onward, preserving its `k₀` log while candidate. -/
theorem window_leader_inv (k : ℕ) (hk : k₀ + 1 ≤ k) :
    ((ss k).servers L).currentTerm = t ∧ ((ss k).servers L).votedFor = some L ∧
    (((ss k).servers L).role = .candidate ∨ ((ss k).servers L).role = .leader) ∧
    (((ss k).servers L).role = .candidate → ((ss k).servers L).log = ((ss k₀).servers L).log) :=
  Nat.le_induction
    (by simp [(hexec k₀).2, hw.start_election, raftStep, raftStepCore, startElectionStep,
      hw.term_eq])
    (fun k hk ⟨hct, hvf, hrole, hlog⟩ => by
      rcases window_leader_step hexec hw hk hct hvf with heq | ⟨_, _, heq⟩ | ⟨_, heq⟩ |
        ⟨_, hrL, heq⟩ | ⟨_, hrL, heq⟩ | ⟨_, _, _, hrL, heq⟩ | ⟨_, _, heq⟩
      case inr.inr.inl => simp [heq, becomeLeaderStep, hct, hvf]
      case inr.inr.inr.inl => simp [heq, clientRequestStep, hct, hvf, hrL]
      case inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inl => simp [heq, hct, hvf, hrL]
      all_goals exact heq ▸ ⟨hct, hvf, hrole, hlog⟩) k hk

/-- While `L` is in term `t` from `k₀ + 1` onward, `L`'s `votesGranted` grows monotonically. -/
theorem window_votesGranted_mono {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    ((ss k₁).servers L).votesGranted ⊆ ((ss k₂).servers L).votesGranted :=
  Nat.le_induction Finset.Subset.rfl (fun k hk ih => by
    obtain ⟨hct, hvf, _, _⟩ := window_leader_inv hexec hw k (hk₁.trans hk)
    rcases window_leader_step hexec hw (hk₁.trans hk) hct hvf with heq | ⟨v, _, heq⟩ | ⟨_, heq⟩ |
      ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, heq⟩
    case inr.inl => exact ih.trans (heq ▸ Finset.subset_insert v _)
    all_goals exact heq ▸ ih) k₂ hle

/-- While `L` is leader in term `t` inside a `RaftPostStabilizationWindow`, `L`'s own
`matchIndex L` is at least its current log length. -/
theorem window_leader_log_le_matchIndex (k : ℕ) (hk : k₀ + 1 ≤ k) :
    ((ss k).servers L).role = .leader →
    ((ss k).servers L).log.length ≤ ((ss k).servers L).matchIndex L :=
  Nat.le_induction (fun h => absurd ((window_role_cand_base hexec hw).symm.trans h) (by decide))
    (fun k hk ih hlead => by
      obtain ⟨hct, hvf, _, _⟩ := window_leader_inv hexec hw k hk
      rcases window_leader_step hexec hw hk hct hvf with heq | ⟨_, hc, heq⟩ | ⟨_, heq⟩ |
        ⟨_, _, heq⟩ | ⟨_, hlk, heq⟩ | ⟨f, _, _, hlk, heq⟩ | ⟨_, _, heq⟩
      case inr.inl => exact absurd (heq ▸ hlead) (by simp [hc])
      case inr.inr.inl => simp [heq, becomeLeaderStep]
      case inr.inr.inr.inl => simp [heq, clientRequestStep]
      case inr.inr.inr.inr.inl => exact heq ▸ ih hlk
      case inr.inr.inr.inr.inr.inl =>
        exact if h : L = f then heq ▸ (ih hlk).trans (by simp [h])
          else by simpa [heq, h] using ih hlk
      all_goals exact heq ▸ ih (by simpa [heq] using hlead)) k hk

/-- Every follower `p ∈ Q \ {L}` keeps `currentTerm ≤ t` from stabilization step `k₀` onward. -/
theorem window_follower_term_le {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L) (k : ℕ) (hk : k₀ ≤ k) :
    ((ss k).servers p).currentTerm ≤ t :=
  Nat.le_induction (le_of_lt (hw.terms_lt p hpQ)) (fun k hk ih => by
    rcases eq_or_ne (some p) (xs k).target? with htgt | htgt
    · rw [(hexec k).2]
      cases hact : xs k <;>
        simp only [hact, RaftAction.target?, Option.some.injEq, reduceCtorEq] at htgt
      all_goals subst htgt
      case startElection =>
        exact (eq_or_lt_of_le hk).elim
          (fun h => absurd (hw.start_election.symm.trans (h ▸ hact)) (by simp [hpL.symm]))
          (fun h => absurd hact (hw.no_other_election_Q k h p hpQ))
      case recvRequestVote | recvAppendEntries =>
        simp only [raftStep, raftStepCore, ↓reduceIte, recvRequestVoteStep_def,
          recvAppendEntriesStep_def]
        split_ifs <;> exact stepTermDown_ct_le ih (by
          first | exact (hw.no_competing_rv_Q k hk p hpQ _ _ _ _ hact).1
                | exact (hw.no_competing_ae_Q k hk p hpQ _ _ _ _ _ _ hact).1)
      case recvRequestVoteReply | recvAppendEntriesReply =>
        simp only [raftStep, raftStepCore, recvRequestVoteReplyStep, recvAppendEntriesReplyStep,
          ↓reduceIte]
        split_ifs <;>
          (first | exact hw.no_higher_rvr_Q k hk p hpQ _ _ _ hact
                 | exact hw.no_higher_aer_Q k hk p hpQ _ _ _ _ hact
                 | exact ih)
      case becomeLeader | clientRequest | advanceCommitIndex | restart =>
        simp [raftStep, raftStepCore, becomeLeaderStep, clientRequestStep, ih]
    · exact (hexec k).2 ▸ raftStepCore_servers_ne true (ss k) (xs k) htgt.symm ▸ ih) k hk

/-- Post-state invariants of a leader `.clientRequest L v` at `k_req ≥ k₀` in a window. -/
theorem window_clientRequest_post {k_req : ℕ} {v : V}
    (hk_req : k₀ ≤ k_req) (hreq : xs k_req = .clientRequest L v) :
    k₀ < k_req ∧ ((ss (k_req + 1)).servers L).role = .leader ∧
      logEntry? ((ss (k_req + 1)).servers L).log (((ss k_req).servers L).log.length + 1) =
        some ⟨t, v⟩ :=
  have hk_gt : k₀ < k_req :=
    Nat.lt_of_le_of_ne hk_req fun h => absurd (hw.start_election.symm.trans (h ▸ hreq)) (by simp)
  ⟨hk_gt, by simp [(hexec k_req).2, hreq, raftStep, raftStepCore, clientRequestStep,
      (by simpa [hreq, raftEnabled, raftEnabledCore] using (hexec k_req).1 :
        ((ss k_req).servers L).role = .leader), (window_leader_inv hexec hw k_req hk_gt).1]⟩

end BasicWindowInvariants

section ReachableWindowInvariants

open ServerState

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {Q : Finset P} {L : P} {t k₀ : ℕ} {ss : ωSequence (RaftState P V)}
  {xs : ωSequence (RaftAction P V)} (hr₀ : RaftReachable (ss 0))
  (hexec : raftLts.OmegaExecution ss xs) (hw : RaftPostStabilizationWindow Q L t k₀ ss xs)
include hr₀ hexec hw

/-- Once `L` is `.leader` at `k₁ ≥ k₀ + 1`, `L` stays `.leader` in term `t` at every `k₂ ≥ k₁`,
with prefix-monotone `log` and monotone `commitIndex` and `matchIndex`. -/
theorem window_leader_persists {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (hlead : ((ss k₁).servers L).role = .leader) :
    ((ss k₂).servers L).role = .leader ∧ ((ss k₂).servers L).currentTerm = t ∧
      ((ss k₁).servers L).log <+: ((ss k₂).servers L).log ∧
      ((ss k₁).servers L).commitIndex ≤ ((ss k₂).servers L).commitIndex ∧
      ∀ q, ((ss k₁).servers L).matchIndex q ≤ ((ss k₂).servers L).matchIndex q :=
  Nat.le_induction
    ⟨hlead, (window_leader_inv hexec hw k₁ hk₁).1, List.prefix_rfl, le_rfl, fun _ => le_rfl⟩
    (fun k hk ⟨hrole, hct, hpref, hci, hmi⟩ => by
      rcases window_leader_step hexec hw (hk₁.trans hk) hct
        (window_leader_inv hexec hw k (hk₁.trans hk)).2.1 with heq | ⟨_, hc, _⟩ | ⟨hc, _⟩ |
        ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨f, _, _, _, heq⟩ | ⟨_, hadv, heq⟩
      case inr.inl | inr.inr.inl => exact absurd (hc.symm.trans hrole) (by decide)
      case inr.inr.inr.inl =>
        obtain ⟨_, hinv, _, hsrv⟩ := shadow_of_reachable (raftReachable_of_omega hr₀ hexec k)
        have hmiL : ((ss k).servers L).matchIndex L ≤ ((ss k).servers L).log.length :=
          if hpos : 1 ≤ ((ss k).servers L).matchIndex L then
            (hinv.commit.matchIndex_inv L L (hsrv ▸ hrole) (hsrv ▸ hpos)).elim (hsrv ▸ ·.2)
              fun ⟨_, hle_m, hm⟩ =>
                let ⟨_, _, _, hL', hmL⟩ := hinv.log.ae_reply_inv _ L L _ hm
                (hsrv ▸ hle_m).trans (by
                  have hll := Option.some.inj (hL'.symm.trans (hinv.term.leader_log (hsrv ▸ hrole)))
                  simpa [hsrv, hll] using hmL)
          else by omega
        exact ⟨heq ▸ hrole, heq ▸ hct, heq ▸ hpref.trans (List.prefix_append _ _), heq ▸ hci,
          fun q => by by_cases hq : q = L <;> simp [heq, clientRequestStep, hq, hmi q,
            Nat.le_succ_of_le ((hmi L).trans hmiL)]⟩
      case inr.inr.inr.inr.inr.inl => exact ⟨heq ▸ hrole, heq ▸ hct, heq ▸ hpref, heq ▸ hci,
        fun q => by by_cases hq : q = f <;> simp [heq, hq, hmi]⟩
      case inr.inr.inr.inr.inr.inr => exact ⟨heq ▸ hrole, heq ▸ hct, heq ▸ hpref,
        le_trans hci (heq ▸ le_of_lt hadv.2.1), heq ▸ hmi⟩
      all_goals exact heq ▸ ⟨hrole, hct, hpref, hci, hmi⟩) k₂ hle

private lemma window_elected_none_before_leader {k : ℕ} (hk : k₀ ≤ k)
    (hnotL : ((ss k).servers L).role ≠ .leader) :
    ∃ sh : RaftShadow P V, RaftInvariant sh ∧ (ss k).msgs ⊆ sh.state.msgs ∧
      (ss k).servers = sh.state.servers ∧ sh.elected t ≠ some L :=
  let ⟨_, hmtr₀⟩ := raftReachable_of_omega hr₀ hexec k₀
  let h1 := mTr_sim_shadow hmtr₀ shadowInit Finset.Subset.rfl rfl
  let hinv₀ := raftInvariant_of_mTr h1.mtr raftInvariant_init
  let h2 := mTr_sim_shadow (hexec.extract_mTr hk) _ h1.msgs_sub h1.servers_eq
  have hstep : ∀ {sh₁ sh₂ : RaftShadow P V} {yl : List (RaftAction P V)},
      shadowLts.MTr sh₁ yl sh₂ → (∀ a ∈ yl, a ≠ .becomeLeader L) →
      sh₁.elected t ≠ some L → sh₂.elected t ≠ some L := fun hmtr => hmtr.recOn
    (fun _ hne => hne) (fun {u a _ _ _} htr _ ih hyl hne =>
      ih (fun b hb => hyl b (List.mem_cons_of_mem a hb)) <| htr.2 ▸
        (shadowStep_election_eq u a t).elim (fun h => h.1 ▸ hne)
          fun ⟨_, hbl, _, heq, _⟩ h => hyl _ List.mem_cons_self (Option.some.inj (heq ▸ h) ▸ hbl))
  ⟨_, raftInvariant_of_mTr h2.mtr hinv₀, h2.msgs_sub, h2.servers_eq, hstep h2.mtr
    (fun a ha hbl => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [xs.get_extract (by simpa [ωSequence.length_extract] using hi)] at hbl
      simp only [ωSequence.length_extract] at hi
      exact hnotL (window_leader_persists hr₀ hexec hw (by omega) (by omega : k₀ + i + 1 ≤ k) (by
        simp [(hexec (k₀ + i)).2, hbl, raftStep, raftStepCore, becomeLeaderStep])).1)
    (by simp [elected_none_of_majority_terms_lt hinv₀ h1.servers_eq hw.quorum_maj hw.terms_lt])⟩

private lemma window_follower_inv {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L) (k : ℕ) (hk : k₀ ≤ k) :
    (((ss k).servers p).currentTerm = t →
      ((ss k).servers p).votedFor = none ∨ ((ss k).servers p).votedFor = some L) ∧
    (((ss k).servers L).role ≠ .leader → ((ss k).servers p).log = ((ss k₀).servers p).log) :=
  ⟨Nat.le_induction (fun h => absurd h (ne_of_lt (hw.terms_lt p hpQ))) (fun k hk ih hct => by
      cases hvf : ((ss (k + 1)).servers p).votedFor with
      | none => exact Or.inl rfl
      | some c =>
        have hsh : (ss (k + 1)).servers = (shadowStep (mkShadow (ss k)) (xs k)).state.servers :=
          (congrArg RaftState.servers (hexec k).2).trans (raftStep_servers_eq_shadow _ _)
        rcases shadowStep_votedFor_eq_some (hsh ▸ hvf) with
            ⟨hact, _, _⟩ | ⟨term, idx, lt, hact, _, ht_eq⟩ | ⟨hct_eq, hvf_k⟩
        · exact (eq_or_lt_of_le hk).elim
            (fun h => absurd (hw.start_election.symm.trans (h ▸ hact)) (by simp [hpL.symm]))
            (fun h => absurd hact (hw.no_other_election_Q k h p hpQ))
        · exact Or.inr <| congrArg some
            ((hw.no_competing_rv_Q k hk p hpQ term c idx lt hact).2 (ht_eq.symm.trans (hsh ▸ hct)))
        · exact Or.inr <| hvf_k.symm.trans
            ((ih (hct_eq.symm.trans (hsh ▸ hct))).resolve_left fun h =>
              by cases h.symm.trans hvf_k))
      k hk,
    Nat.le_induction (fun _ => rfl) (fun k hk ih hnotL => by
      have hnotL_k : ((ss k).servers L).role ≠ .leader := fun hl => (eq_or_lt_of_le hk).elim
        (fun h => (by simpa [h ▸ hw.start_election, raftEnabled, raftEnabledCore] using
          (hexec k).1 : _ ≠ _) hl)
        (fun h => hnotL (window_leader_persists hr₀ hexec hw h (Nat.le_succ k) hl).1)
      rw [← ih hnotL_k, (hexec k).2, raftStep_servers_eq_shadow]
      rcases shadowStep_log_eq_or (mkShadow (ss k)) (xs k) p with h | ⟨cmd, hact, _⟩ |
          ⟨_, _, _, _, _, _, hact, hle, _, _, _⟩
      · exact h
      · exact absurd hact (hw.no_stale_clientRequest_Q k hk p hpQ hpL cmd)
      · obtain ⟨rfl, rfl⟩ := window_recvAE_term_leader hw hpQ hk hact hle
        let ⟨_, hinv, hsub, _, hnel⟩ := window_elected_none_before_leader hr₀ hexec hw hk hnotL_k
        exact absurd (hinv.log.ae_msg_inv _ _ _ _ _ _ _ (hsub
          (by simpa [hact, raftEnabled, raftEnabledCore] using (hexec k).1 : _ ∧ _).2)).1 hnel)
      k hk⟩

/-- When follower `p ∈ Q \ {L}` receives `L`'s term-`t` `RequestVote` before `L` becomes leader,
`p` grants its vote (`recvRequestVoteStep.2 = .requestVoteReply t p L true`) and emits it. -/
theorem window_follower_vote_of_recvRequestVote {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k : ℕ} (hk : k₀ ≤ k) (hnotL : ((ss k).servers L).role ≠ .leader)
    (hact : xs k = .recvRequestVote p t L (lastLogIndex ((ss k₀).servers L).log)
      (lastLogTerm ((ss k₀).servers L).log)) :
    (((ss k).servers p).recvRequestVoteStep p t L (lastLogIndex ((ss k₀).servers L).log)
      (lastLogTerm ((ss k₀).servers L).log)).2 = .requestVoteReply t p L true ∧
      RaftMsg.requestVoteReply t p L true ∈ (ss (k + 1)).msgs :=
  have hct := window_follower_term_le hexec hw hpQ hpL k hk
  let ⟨hvf, hlog⟩ := window_follower_inv hr₀ hexec hw hpQ hpL k hk
  have hgr : rvGrantPred ((ss k).servers p) t L (lastLogIndex ((ss k₀).servers L).log)
      (lastLogTerm ((ss k₀).servers L).log) := ⟨(stepTermDown_ct_eq hct).symm,
    if hlt : ((ss k).servers p).currentTerm < t then Or.inl (by simp [stepTermDown, hlt])
    else by simpa [stepTermDown_eq_self hlt] using hvf (le_antisymm hct (not_lt.mp hlt)),
    by simpa [stepTermDown_log] using hlog hnotL ▸ hw.log_upToDate p hpQ⟩
  ⟨by simp [recvRequestVoteStep_def, hgr, ← hgr.1],
    by simp [(hexec k).2, hact, raftStep, raftStepCore, recvRequestVoteStep_def, hgr, ← hgr.1]⟩

/-- In a `RaftPostStabilizationWindow`, `AppliedAt (ss k₁) p idx e` persists for all `k₂ ≥ k₁`. -/
theorem window_appliedAt_persists {p : P} (hpQ : p ∈ Q) {k₁ k₂ : ℕ} (hk₁ : k₀ ≤ k₁)
    (hle : k₁ ≤ k₂) {idx : ℕ} {e : LogEntry V} (happ : AppliedAt (ss k₁) p idx e) :
    AppliedAt (ss k₂) p idx e :=
  raft_appliedAt_mono_of_noRestart (raftReachable_of_omega hr₀ hexec k₁) (hexec.extract_mTr hle)
    (fun hmem => let ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      hw.no_restart_Q (k₁ + i) (by omega) p hpQ
        ((xs.get_extract (by simpa [ωSequence.length_extract] using hi)).symm.trans hget)) happ

private lemma window_ae_msg_props {k : ℕ} (hk : k₀ + 1 ≤ k)
    (hlead : ((ss k).servers L).role = .leader) {p : P} {pi pt lc : ℕ} {es : List (LogEntry V)}
    (hmem : RaftMsg.appendEntries t L p pi pt es lc ∈ (ss k).msgs) :
    pi + es.length ≤ ((ss k).servers L).log.length ∧ pt = logTerm ((ss k).servers L).log pi ∧
      es = (((ss k).servers L).log.drop pi).take es.length :=
  let ⟨_, hinv, hsub, hsrv⟩ := shadow_of_reachable (raftReachable_of_omega hr₀ hexec k)
  let ⟨_, _, hLL, hlen, hpt, hes⟩ := hinv.log.ae_msg_inv t L p pi pt es lc (hsub hmem)
  Option.some.inj (hLL.symm.trans
    (shadow_leaderLog_eq hinv hsrv hlead (window_leader_inv hexec hw k hk).1)) ▸ ⟨hlen, hpt, hes⟩

/-- When follower `p ∈ Q \ {L}` receives a term-`t` `AppendEntries` from leader `L` with
`pi ≤ lcpLen p.log L.log`, `p`'s log matches `L`'s through `pi + es.length`, `p` emits
`appendEntriesReply t p L true (pi + es.length)`, and `p.commitIndex ≥ min lc (pi + es.length)`. -/
theorem window_recvAE_succeeds {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L) {k : ℕ} (hk : k₀ + 1 ≤ k)
    (hlead : ((ss k).servers L).role = .leader) {pi pt lc : ℕ} {es : List (LogEntry V)}
    (hact : xs k = .recvAppendEntries p t L pi pt es lc)
    (hpi : pi ≤ lcpLen ((ss k).servers p).log ((ss k).servers L).log) :
    pi + es.length ≤ lcpLen ((ss (k + 1)).servers p).log ((ss k).servers L).log ∧
      RaftMsg.appendEntriesReply t p L true (pi + es.length) ∈ (ss (k + 1)).msgs ∧
      min lc (pi + es.length) ≤ ((ss (k + 1)).servers p).commitIndex := by
  obtain ⟨_, hinv, _, hsrv⟩ := shadow_of_reachable (raftReachable_of_omega hr₀ hexec k)
  obtain ⟨hlen, hpt, hes⟩ := window_ae_msg_props hr₀ hexec hw hk hlead
    (by simpa [hact, raftEnabled, raftEnabledCore] using (hexec k).1 : _ ∧ _).2
  have hmat : LogMatchAt ((ss k).servers p).log pi pt := hpt ▸ logMatchAt_of_le_lcpLen hpi
  have ⟨_, htk, _⟩ := (hsrv ▸ (hinv.log.server_goodLog p).1).mergeLog_dichotomy
    (hsrv ▸ (hinv.log.server_goodLog L).1) (hpt ▸ hmat) hlen hes
  simp only [(hexec k).2, hact, raftStep, raftStepCore, recvAppendEntriesStep_def,
    stepTermDown_ct_eq (window_follower_term_le hexec hw hpQ hpL k (by omega)),
    lt_self_iff_false, ↓reduceIte, stepTermDown_log, hmat]
  exact ⟨le_lcpLen_iff.mpr ⟨le_length_mergeLog hmat.1, hlen, htk⟩,
    Finset.mem_insert_self _ _, le_max_right _ _⟩

/-- While `L` is leader in term `t`, `lcpLen ((ss k).servers p).log ((ss k).servers L).log`
is monotone non-decreasing for every follower `p ∈ Q \ {L}`. -/
theorem window_lcpLen_mono {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂) (hlead : ((ss k₁).servers L).role = .leader) :
    lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log ≤
      lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log :=
  Nat.le_induction le_rfl (fun k hk ih => by
    have hlead_k := (window_leader_persists hr₀ hexec hw hk₁ hk hlead).1
    obtain ⟨_, hr⟩ :=
      (window_leader_persists hr₀ hexec hw (hk₁.trans hk) (Nat.le_succ k) hlead_k).2.2.1
    obtain ⟨h₁, h₂, htk⟩ := le_lcpLen_iff.mp
      (le_refl (lcpLen ((ss k).servers p).log ((ss k).servers L).log))
    refine ih.trans ?_
    have hlog_p : ((ss (k + 1)).servers p).log =
        ((shadowStep (mkShadow (ss k)) (xs k)).state.servers p).log := by
      rw [(hexec k).2, raftStep_servers_eq_shadow]
    rw [hlog_p]
    rcases shadowStep_log_eq_or (mkShadow (ss k)) (xs k) p with h | ⟨cmd, hact, _⟩ |
        ⟨_, _, _, _, _, _, hact, hle_p, hmat, _, hlog⟩
    · rw [h, ← hr]
      exact le_lcpLen_iff.mpr
        ⟨h₁, h₂.trans (by simp), (List.take_append_of_le_length h₂).symm ▸ htk⟩
    · exact absurd hact (hw.no_stale_clientRequest_Q k (by omega) p hpQ hpL cmd)
    · obtain ⟨rfl, rfl⟩ := window_recvAE_term_leader hw hpQ (by omega) hact hle_p
      obtain ⟨_, _, hes⟩ := window_ae_msg_props hr₀ hexec hw (hk₁.trans hk) hlead_k
        (by simpa [hact, raftEnabled, raftEnabledCore] using (hexec k).1 : _ ∧ _).2
      have ⟨hm₁, hm₂⟩ := mergeLog_preserves_common_prefix hmat.1 hes h₁ htk
      rw [hlog, (hexec k).2, hact, step_servers_ne_of_recvAE hpL]
      exact le_lcpLen_iff.mpr ⟨hm₁, h₂, hm₂.trans htk⟩) k₂ hle

private lemma window_ae_reply_le_lcpLen {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    (k : ℕ) (hk : k₀ + 1 ≤ k) : ((ss k).servers L).role = .leader →
    ∀ m, RaftMsg.appendEntriesReply t p L true m ∈ (ss k).msgs →
      m ≤ lcpLen ((ss k).servers p).log ((ss k).servers L).log :=
  Nat.le_induction (fun hlead => absurd ((window_role_cand_base hexec hw).symm.trans hlead)
      (by decide)) (fun k hk ih _ m hm =>
    have hm_sh : RaftMsg.appendEntriesReply t p L true m ∈
        (shadowStep (mkShadow (ss k)) (xs k)).state.msgs := shadowStep_state (mkShadow (ss k))
      (xs k) ▸ (by cases xs k <;> simp [raftStep, raftStepCore, Finset.erase_subset] :
        (raftStep (ss k) (xs k)).msgs ⊆ (raftStepCore false (ss k) (xs k)).msgs) ((hexec k).2 ▸ hm)
    if hlead_k : ((ss k).servers L).role = .leader then
      (shadowStep_mem_appendEntriesReply_true hm_sh).elim
        (fun hold => (ih hlead_k m hold).trans
          (window_lcpLen_mono hr₀ hexec hw hpQ hpL hk (Nat.le_succ k) hlead_k))
        (fun ⟨_, _, _, _, hact, _, hmat, hmeq⟩ => by
          obtain ⟨_, hpt, _⟩ := window_ae_msg_props hr₀ hexec hw hk hlead_k
            (by simpa [hact, raftEnabled, raftEnabledCore] using (hexec k).1 : _ ∧ _).2
          rw [hmeq, (hexec k).2, hact, step_servers_ne_of_recvAE hpL, ← hact, ← (hexec k).2]
          exact (window_recvAE_succeeds hr₀ hexec hw hpQ hpL hk hlead_k hact
            ((logMatchAt_iff_le_lcpLen (raftReachable_of_omega hr₀ hexec k)).mp
              (hpt ▸ hmat))).1)
    else
      let ⟨_, hinv, hsub, _, hnel⟩ :=
        window_elected_none_before_leader hr₀ hexec hw (by omega : k₀ ≤ k) hlead_k
      (shadowStep_mem_appendEntriesReply_true hm_sh).elim
        (fun hold => absurd (hinv.log.ae_reply_inv t p L m (hsub hold)).1 hnel)
        (fun ⟨pi, pt, es, lc, hact, _, _, _⟩ => absurd (hinv.log.ae_msg_inv t L p pi pt es lc (hsub
          (by simpa [hact, raftEnabled, raftEnabledCore] using (hexec k).1 : _ ∧ _).2)).1 hnel))
    k hk

private lemma window_nextIndex_bounds (p : P) (k : ℕ) (hk : k₀ + 1 ≤ k) :
    ((ss k).servers L).role = .leader → 1 ≤ ((ss k).servers L).nextIndex p ∧
      ((ss k).servers L).nextIndex p ≤ ((ss k).servers L).log.length + 1 :=
  Nat.le_induction (fun hl => absurd ((window_role_cand_base hexec hw).symm.trans hl) (by decide))
    (fun k hk ih hlead => by
      obtain ⟨hct, hvf, _, _⟩ := window_leader_inv hexec hw k hk
      rcases window_leader_step hexec hw hk hct hvf with heq | ⟨_, hc, heq⟩ | ⟨_, heq⟩ |
        ⟨_, hlk, heq⟩ | ⟨f, hlk, heq⟩ | ⟨f, mi, hmem, hlk, heq⟩ | ⟨_, _, heq⟩
      case inr.inl => exact absurd (heq ▸ hlead) (by simp [hc])
      case inr.inr.inl => simp [heq, becomeLeaderStep]
      case inr.inr.inr.inl =>
        simpa [heq, clientRequestStep] using And.imp_right Nat.le_succ_of_le (ih hlk)
      case inr.inr.inr.inr.inl =>
        exact if hpf : p = f then
          by simpa [heq, hpf] using max_le (Nat.succ_pos _) ((Nat.sub_le _ _).trans (ih hlk).2)
        else by simpa [heq, hpf] using ih hlk
      case inr.inr.inr.inr.inr.inl =>
        rcases eq_or_ne p f with rfl | hpf
        · obtain ⟨_, hinv, hsub, hsrv⟩ := shadow_of_reachable (raftReachable_of_omega hr₀ hexec k)
          obtain ⟨_, _, _, hL', hmi⟩ := hinv.log.ae_reply_inv t p L mi (hsub hmem)
          obtain rfl := Option.some.inj (hL'.symm.trans (shadow_leaderLog_eq hinv hsrv hlk hct))
          simpa [heq] using ⟨(ih hlk).2, hmi⟩
        · simpa [heq, hpf] using ih hlk
      all_goals exact heq ▸ ih (by simpa [heq] using hlead)) k hk

/-- Multi-step bound: `nextIndex p - 1` at `k₂ ≥ k₁` is at most
`max (((ss k₁).servers L).nextIndex p - 1) (lcpLen (ss k₂))`. -/
theorem window_nextIndex_le_max_lcp {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (hlead : ((ss k₁).servers L).role = .leader) :
    ((ss k₂).servers L).nextIndex p - 1 ≤ max (((ss k₁).servers L).nextIndex p - 1)
      (lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log) :=
  Nat.le_induction (le_max_left _ _) (fun k hk ih => by
    have hlk := (window_leader_persists hr₀ hexec hw hk₁ hk hlead).1
    have hmono :=
      window_lcpLen_mono hr₀ hexec hw hpQ hpL (hk₁.trans hk) (Nat.le_add_right k 1) hlk
    suffices hstep : ((ss (k + 1)).servers L).nextIndex p - 1 ≤ max (((ss k).servers L).nextIndex p
        - 1) (lcpLen ((ss (k + 1)).servers p).log ((ss (k + 1)).servers L).log) from
      hstep.trans (max_le (ih.trans (max_le_max_left _ hmono)) (le_max_right _ _))
    obtain ⟨hct, hvf, _, _⟩ := window_leader_inv hexec hw k (hk₁.trans hk)
    rcases window_leader_step hexec hw (hk₁.trans hk) hct hvf with heq | ⟨_, hc, _⟩ | ⟨hc, _⟩ |
      ⟨_, _, heq⟩ | ⟨f, _, heq⟩ | ⟨f, mi, hmem, _, heq⟩ | ⟨_, _, heq⟩
    case inr.inl | inr.inr.inl => exact absurd (hc.symm.trans hlk) (by decide)
    case inr.inr.inr.inr.inl =>
      rcases eq_or_ne p f with rfl | hpf
      · simp only [heq, ↓reduceIte]
        omega
      · simp [heq, hpf]
    case inr.inr.inr.inr.inr.inl =>
      rcases eq_or_ne p f with rfl | hpf
      · have := window_ae_reply_le_lcpLen hr₀ hexec hw hpQ hpL k (hk₁.trans hk) hlk mi hmem
        simp only [heq, ↓reduceIte] at hmono ⊢
        omega
      · simp [heq, hpf]
    all_goals exact heq ▸ le_max_left _ _) k₂ hle

/-- Excess backtracking distance `nextIndex p - 1 - lcpLen` is non-increasing. -/
theorem window_backtrackDist_mono {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂) (hlead : ((ss k₁).servers L).role = .leader) :
    ((ss k₂).servers L).nextIndex p - 1 -
        lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log ≤
      ((ss k₁).servers L).nextIndex p - 1 -
        lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log := by
  have := window_lcpLen_mono hr₀ hexec hw hpQ hpL hk₁ hle hlead
  rcases le_max_iff.mp (window_nextIndex_le_max_lcp hr₀ hexec hw hpQ hpL hk₁ hle hlead) with
    h | h <;> omega

/-- Multi-step persistence of `nextIndex p - 1 ≤ lcpLen` once achieved. -/
theorem window_caughtUp_persists {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ k₂ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ k₂) (hlead : ((ss k₁).servers L).role = .leader)
    (hcu : ((ss k₁).servers L).nextIndex p - 1 ≤
      lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log) :
    ((ss k₂).servers L).nextIndex p - 1 ≤
      lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log := by
  have := window_backtrackDist_mono hr₀ hexec hw hpQ hpL hk₁ hle hlead
  omega

/-- Executing `.sendAppendEntries L p c` while leader `L` is in term `t` emits an `AppendEntries`
packet with `prevIdx = ((ss j).servers L).nextIndex p - 1`. -/
theorem window_sendAE_mem {p : P} {j c : ℕ} (hj : k₀ + 1 ≤ j)
    (hlead : ((ss j).servers L).role = .leader) (hact : xs j = .sendAppendEntries L p c) :
    let pi := ((ss j).servers L).nextIndex p - 1
    pi ≤ ((ss j).servers L).log.length ∧
      RaftMsg.appendEntries t L p pi (logTerm ((ss j).servers L).log pi)
        ((((ss j).servers L).log.drop pi).take c) ((ss j).servers L).commitIndex ∈
        (ss (j + 1)).msgs :=
  have := window_nextIndex_bounds hr₀ hexec hw p j hj hlead
  ⟨by omega, by simp [(hexec j).2, hact, raftStep, raftStepCore, makeAppendEntries,
    (window_leader_inv hexec hw j hj).1, Nat.min_eq_left
      (by omega : ((ss j).servers L).nextIndex p - 1 ≤ ((ss j).servers L).log.length)]⟩

/-- When follower `p ∈ Q \ {L}` receives a term-`t` `AppendEntries` whose `prevIdx` exceeds
`lcpLen`, `p` rejects it and emits `.appendEntriesReply t p L false 0`. -/
theorem window_recvAE_fails {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {j₁ j₂ pi lc : ℕ} {es : List (LogEntry V)} (hj₁ : k₀ + 1 ≤ j₁) (hle : j₁ ≤ j₂)
    (hlead₁ : ((ss j₁).servers L).role = .leader)
    (hact : xs j₂ = .recvAppendEntries p t L pi (logTerm ((ss j₁).servers L).log pi) es lc)
    (hgt : ¬ pi ≤ lcpLen ((ss j₂).servers p).log ((ss j₂).servers L).log) :
    (((ss j₂).servers p).recvAppendEntriesStep p t L pi
      (logTerm ((ss j₁).servers L).log pi) es lc).2 = .appendEntriesReply t p L false 0 ∧
      RaftMsg.appendEntriesReply t p L false 0 ∈ (ss (j₂ + 1)).msgs := by
  obtain ⟨_, hsuf⟩ := (window_leader_persists hr₀ hexec hw hj₁ hle hlead₁).2.2.1
  have hnotmat : ¬ LogMatchAt ((ss j₂).servers p).log pi (logTerm ((ss j₁).servers L).log pi) :=
    fun hmat => if hpi_len : pi ≤ ((ss j₁).servers L).log.length then hgt <|
      (logMatchAt_iff_le_lcpLen (raftReachable_of_omega hr₀ hexec j₂)).mp <| by
        rwa [← hsuf, logTerm_append_left hpi_len]
    else
      let ⟨e, he⟩ := logEntry?_isSome_of_bounds (by omega) hmat.1
      let ⟨_, hinv, _, hsrv⟩ := shadow_of_reachable (raftReachable_of_omega hr₀ hexec j₂)
      have := (hsrv ▸ (hinv.log.server_goodLog p).1).pos pi e he
      have := (logTerm_eq_of_logEntry?_some he).symm.trans (hmat.2.trans
        (match h : logEntry? ((ss j₁).servers L).log pi with
        | none => by simp [logTerm, h] | some _ => absurd (logEntry?_some_le h) hpi_len :
        logTerm ((ss j₁).servers L).log pi = 0))
      by omega
  have hct := stepTermDown_ct_eq (window_follower_term_le hexec hw hpQ hpL j₂ (by omega))
  exact ⟨by simp [recvAppendEntriesStep_def, hct, stepTermDown_log, hnotmat],
    by simp [(hexec j₂).2, hact, raftStep, raftStepCore, recvAppendEntriesStep_def, hct,
      stepTermDown_log, hnotmat]⟩

/-- Delivering a false `AppendEntriesReply` at step `j₃ ≥ k₁` strictly decreases positive
backtracking distance `nextIndex p - 1 - lcpLen` by step `j₃ + 1`. -/
theorem window_backtrack_dec_of_false_reply {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ j₃ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hle : k₁ ≤ j₃) (hlead : ((ss k₁).servers L).role = .leader)
    (hpos : 0 < ((ss k₁).servers L).nextIndex p - 1 -
      lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log)
    (hact₃ : xs j₃ = .recvAppendEntriesReply L t p false 0) :
    ((ss (j₃ + 1)).servers L).nextIndex p - 1 -
      lcpLen ((ss (j₃ + 1)).servers p).log ((ss (j₃ + 1)).servers L).log <
    ((ss k₁).servers L).nextIndex p - 1 -
      lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log := by
  have hlead₃ := (window_leader_persists hr₀ hexec hw hk₁ hle hlead).1
  have := window_backtrackDist_mono hr₀ hexec hw hpQ hpL hk₁ hle hlead
  have := window_lcpLen_mono hr₀ hexec hw hpQ hpL (hk₁.trans hle)
    (Nat.le_add_right j₃ 1) hlead₃
  have hni : ((ss (j₃ + 1)).servers L).nextIndex p = max 1 (((ss j₃).servers L).nextIndex p - 1) :=
    by simp [(hexec j₃).2, hact₃, raftStep, raftStepCore, recvAppendEntriesReplyStep,
      (window_leader_inv hexec hw j₃ (hk₁.trans hle)).1, hlead₃]
  rw [hni, Nat.max_def]
  split_ifs <;> omega

end ReachableWindowInvariants

/-! ### Universal fair-execution election and commit liveness -/

section FairLivenessTheorems

open ServerState

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {Q : Finset P} {L : P} {t k₀ : ℕ} {ss : ωSequence (RaftState P V)}
  {xs : ωSequence (RaftAction P V)} (hr₀ : RaftReachable (ss 0))
  (hexec : raftLts.OmegaExecution ss xs) (hf : RaftPostStabilizationFair Q L t k₀ ss xs)
include hr₀ hexec hf

/-- **Universal Fair-Execution Election Liveness** ([OngaroOusterhout2014], §§5.2, 5.4.1, 5.6):
along every reachable execution satisfying `RaftPostStabilizationFair Q L t k₀ ss xs`, candidate
`L` eventually becomes leader in term `t` and retains leadership forever after. -/
theorem raft_fair_election_liveness :
    ∃ k_lead, k₀ < k_lead ∧ ∀ k, k_lead ≤ k →
      ((ss k).servers L).role = .leader ∧ ((ss k).servers L).currentTerm = t := by
  let hw := hf.toRaftPostStabilizationWindow
  by_contra hno
  have hnotL (k : ℕ) (hk : k₀ + 1 ≤ k) (hl : ((ss k).servers L).role = .leader) : False :=
    hno ⟨k, hk, fun k' hk' =>
      let h := window_leader_persists hr₀ hexec hw hk hk' hl
      ⟨h.1, h.2.1⟩⟩
  have hvotes : ∀ p ∈ Q, ∃ k_p, k₀ + 1 ≤ k_p ∧ p ∈ ((ss k_p).servers L).votesGranted :=
    fun p hpQ => if hpL : p = L then ⟨k₀ + 1, le_rfl, by simp [hpL, (hexec k₀).2, hf.start_election,
        raftStep, raftStepCore, startElectionStep]⟩ else by
      obtain ⟨j₁, hj₁, hact₁⟩ := hf.fair_requestVote (k₀ + 1) (by omega)
        (lastLogIndex ((ss k₀).servers L).log) (lastLogTerm ((ss k₀).servers L).log)
        (by simp [(hexec k₀).2, hf.start_election, raftStep, raftStepCore,
          startElectionStep, hf.term_eq]) p hpQ hpL
      obtain ⟨j₂, hj₂, hact₂⟩ := hf.fair_requestVoteReply (j₁ + 1) (by omega) p hpQ true
        (window_follower_vote_of_recvRequestVote hr₀ hexec hw hpQ hpL
          (by omega) (hnotL j₁ hj₁) hact₁).2
      obtain ⟨hct₂, _, hrole₂, _⟩ := window_leader_inv hexec hw j₂ (by omega)
      exact ⟨j₂ + 1, by omega, by simp [(hexec j₂).2, hact₂, raftStep, raftStepCore,
        recvRequestVoteReplyStep, hct₂, hrole₂.resolve_right (hnotL j₂ (by omega))]⟩
  choose! stepOf hstep₁ hstepV using hvotes
  let k_all := max (k₀ + 1) (Q.sup stepOf)
  obtain ⟨j_bl, _, hact_bl⟩ := hf.fair_becomeLeader k_all (by omega)
    ⟨(window_leader_inv hexec hw k_all (le_max_left _ _)).2.2.1.resolve_right
        (hnotL k_all (le_max_left _ _)),
      lt_of_lt_of_le hf.quorum_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hpQ =>
        window_votesGranted_mono hexec hw (hstep₁ p hpQ)
          ((Finset.le_sup hpQ).trans (le_max_right _ _)) (hstepV p hpQ)))⟩
  exact hnotL (j_bl + 1) (by omega)
    (by simp [(hexec j_bl).2, hact_bl, raftStep, raftStepCore, becomeLeaderStep])

private lemma fair_send_deliver_ae {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hlead : ((ss k₁).servers L).role = .leader) :
    ∃ j₁ j₂ c, k₁ ≤ j₁ ∧ j₁ < j₂ ∧ ((ss j₁).servers L).log.length ≤ c ∧
      let pi := ((ss j₁).servers L).nextIndex p - 1
      pi ≤ ((ss j₁).servers L).log.length ∧
      xs j₂ = .recvAppendEntries p t L pi (logTerm ((ss j₁).servers L).log pi)
        ((((ss j₁).servers L).log.drop pi).take c) ((ss j₁).servers L).commitIndex :=
  let hw := hf.toRaftPostStabilizationWindow
  let ⟨j₁, hj₁, c, hc, hact₁⟩ :=
    hf.fair_sendAppendEntries k₁ (by omega) hlead (window_leader_inv hexec hw k₁ hk₁).1 p hpQ hpL
  let ⟨hpi_len, hae⟩ := window_sendAE_mem hr₀ hexec hw (hk₁.trans hj₁)
    (window_leader_persists hr₀ hexec hw hk₁ hj₁ hlead).1 hact₁
  let ⟨j₂, hj₂, hact₂⟩ := hf.fair_appendEntries (j₁ + 1) (by omega) p hpQ hpL _ _ _ _ hae
  ⟨j₁, j₂, c, hj₁, by omega, hc, hpi_len, hact₂⟩

private lemma fair_backtrack_step {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hlead : ((ss k₁).servers L).role = .leader)
    (hpos : 0 < ((ss k₁).servers L).nextIndex p - 1 -
      lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log) :
    ∃ k₂, k₁ ≤ k₂ ∧
      ((ss k₂).servers L).nextIndex p - 1 -
        lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log <
      ((ss k₁).servers L).nextIndex p - 1 -
        lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log :=
  let hw := hf.toRaftPostStabilizationWindow
  let ⟨j₁, j₂, _, hj₁, hj₂, _, _, hact₂⟩ := fair_send_deliver_ae hr₀ hexec hf hpQ hpL hk₁ hlead
  let hlead₁ := (window_leader_persists hr₀ hexec hw hk₁ hj₁ hlead).1
  if hpi_le : ((ss j₁).servers L).nextIndex p - 1 ≤
      lcpLen ((ss j₂).servers p).log ((ss j₂).servers L).log then
    (le_max_iff.mp (window_nextIndex_le_max_lcp hr₀ hexec hw hpQ hpL (hk₁.trans hj₁)
      (le_of_lt hj₂) hlead₁)).elim (fun _ => ⟨j₂, by omega, by omega⟩)
      fun _ => ⟨j₂, by omega, by omega⟩
  else
    let ⟨j₃, hj₃, hact₃⟩ := hf.fair_appendEntriesReply (j₂ + 1) (by omega) p hpQ hpL false 0
      (window_recvAE_fails hr₀ hexec hw hpQ hpL (hk₁.trans hj₁) (le_of_lt hj₂)
        hlead₁ hact₂ hpi_le).2
    ⟨j₃ + 1, by omega, window_backtrack_dec_of_false_reply hr₀ hexec hw hpQ hpL hk₁
      (by omega) hlead hpos hact₃⟩

/-- **Universal Fair Backtracking Termination:** under `RaftPostStabilizationFair`, every follower
`p ∈ Q \ {L}` eventually catches up its `nextIndex p - 1` to at most `lcpLen`. -/
theorem raft_fair_follower_catchUp {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hlead : ((ss k₁).servers L).role = .leader) :
    ∃ k₂, k₁ ≤ k₂ ∧ ((ss k₂).servers L).nextIndex p - 1 ≤
      lcpLen ((ss k₂).servers p).log ((ss k₂).servers L).log := by
  generalize hd : ((ss k₁).servers L).nextIndex p - 1 -
    lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log = d
  induction d using Nat.strong_induction_on generalizing k₁ with
  | ind d ih =>
    if hd0 : d = 0 then exact ⟨k₁, le_rfl, by omega⟩
    else
      obtain ⟨k₂, hk₂, hlt⟩ :=
        fair_backtrack_step hr₀ hexec hf hpQ hpL hk₁ hlead (hd.symm ▸ Nat.pos_of_ne_zero hd0)
      obtain ⟨k₃, hk₃, hcu⟩ := ih _ (hd ▸ hlt) (hk₁.trans hk₂)
        (window_leader_persists hr₀ hexec hf.toRaftPostStabilizationWindow hk₁ hk₂ hlead).1 rfl
      exact ⟨k₃, hk₂.trans hk₃, hcu⟩

private lemma fair_follower_send_recv {p : P} (hpQ : p ∈ Q) (hpL : p ≠ L)
    {k₁ idx : ℕ} (hk₁ : k₀ + 1 ≤ k₁) (hlead : ((ss k₁).servers L).role = .leader)
    (hidx : idx ≤ ((ss k₁).servers L).log.length)
    (hcu : ((ss k₁).servers L).nextIndex p - 1 ≤
      lcpLen ((ss k₁).servers p).log ((ss k₁).servers L).log) :
    ∃ j₂ m, k₁ ≤ j₂ ∧ idx ≤ m ∧
      RaftMsg.appendEntriesReply t p L true m ∈ (ss (j₂ + 1)).msgs ∧
      min ((ss k₁).servers L).commitIndex idx ≤ ((ss (j₂ + 1)).servers p).commitIndex ∧
      idx ≤ lcpLen ((ss (j₂ + 1)).servers p).log ((ss (j₂ + 1)).servers L).log := by
  let hw := hf.toRaftPostStabilizationWindow
  obtain ⟨j₁, j₂, c, hj₁, hj₂, hc, _, hact₂⟩ := fair_send_deliver_ae hr₀ hexec hf hpQ hpL hk₁ hlead
  obtain ⟨hlead₁, _, hpref₁, hci₁, _⟩ := window_leader_persists hr₀ hexec hw hk₁ hj₁ hlead
  have ⟨hcpl, hrep, hci_p⟩ := window_recvAE_succeeds hr₀ hexec hw hpQ hpL (by omega)
    (window_leader_persists hr₀ hexec hw (hk₁.trans hj₁) (le_of_lt hj₂) hlead₁).1 hact₂
    ((window_caughtUp_persists hr₀ hexec hw hpQ hpL hk₁ hj₁ hlead hcu).trans
      (window_lcpLen_mono hr₀ hexec hw hpQ hpL (hk₁.trans hj₁) (le_of_lt hj₂) hlead₁))
  have hidx_le : idx ≤ ((ss j₁).servers L).nextIndex p - 1 +
      ((((ss j₁).servers L).log.drop (((ss j₁).servers L).nextIndex p - 1)).take c).length := by
    have := hpref₁.length_le
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨j₂, _, by omega, hidx_le, hrep, (min_le_min hci₁ hidx_le).trans hci_p, ?_⟩
  rw [(hexec j₂).2, hact₂, step_servers_ne_of_recvAE hpL, ← hact₂, ← (hexec j₂).2]
  exact hidx_le.trans hcpl

private lemma raft_fair_commit_advance {k₁ idx : ℕ} {v : V} (hk₁ : k₀ + 1 ≤ k₁)
    (hlead₁ : ((ss k₁).servers L).role = .leader)
    (hlog₁ : logEntry? ((ss k₁).servers L).log idx = some ⟨t, v⟩) :
    ∃ k_c, k₁ ≤ k_c ∧ idx ≤ ((ss k_c).servers L).commitIndex ∧
      ∀ p ∈ Q, p ≠ L → ((ss k_c).servers L).nextIndex p - 1 ≤
        lcpLen ((ss k_c).servers p).log ((ss k_c).servers L).log := by
  let hw := hf.toRaftPostStabilizationWindow
  have hidx_len₁ := logEntry?_some_le hlog₁
  have hmiL₁ := hidx_len₁.trans (window_leader_log_le_matchIndex hexec hw k₁ hk₁ hlead₁)
  have hmatch_Q : ∀ p ∈ Q, ∃ k_p, k₁ ≤ k_p ∧ idx ≤ ((ss k_p).servers L).matchIndex p ∧
      (p ≠ L → ((ss k_p).servers L).nextIndex p - 1 ≤
        lcpLen ((ss k_p).servers p).log ((ss k_p).servers L).log) := fun p hpQ =>
    if hpL : p = L then ⟨k₁, le_rfl, hpL ▸ hmiL₁, fun h => absurd hpL h⟩ else by
      obtain ⟨k_cu, hk_cu, hcu⟩ := raft_fair_follower_catchUp hr₀ hexec hf hpQ hpL hk₁ hlead₁
      have hpers := window_leader_persists hr₀ hexec hw hk₁ hk_cu hlead₁
      obtain ⟨j₂, m, hj₂, _, hrep, _, _⟩ := fair_follower_send_recv hr₀ hexec hf hpQ hpL
        (hk₁.trans hk_cu) hpers.1 (hidx_len₁.trans hpers.2.2.1.length_le) hcu
      obtain ⟨j₃, hj₃, hact₃⟩ :=
        hf.fair_appendEntriesReply (j₂ + 1) (by omega) p hpQ hpL true m hrep
      refine ⟨j₃ + 1, by omega, by
          simp [(hexec j₃).2, hact₃, raftStep, raftStepCore, recvAppendEntriesReplyStep,
            (window_leader_inv hexec hw j₃ (by omega)).1,
            (window_leader_persists hr₀ hexec hw hk₁ (by omega : k₁ ≤ j₃) hlead₁).1]
          omega,
        fun _ => window_caughtUp_persists hr₀ hexec hw hpQ hpL (hk₁.trans hk_cu) (by omega)
          hpers.1 hcu⟩
  choose! mStep hm₁ hmIdx hmCU using hmatch_Q
  let k_m := max k₁ (Q.sup mStep)
  have hcu_at (k_c : ℕ) (hk_c : k_m ≤ k_c) (p : P) (hpQ : p ∈ Q) (hpL : p ≠ L) :=
    window_caughtUp_persists hr₀ hexec hw hpQ hpL (hk₁.trans (hm₁ p hpQ))
      ((Finset.le_sup hpQ).trans ((le_max_right _ _).trans hk_c))
      (window_leader_persists hr₀ hexec hw hk₁ (hm₁ p hpQ) hlead₁).1 (hmCU p hpQ hpL)
  if hci : idx ≤ ((ss k_m).servers L).commitIndex then
    exact ⟨k_m, le_max_left _ _, hci, hcu_at _ le_rfl⟩
  else
    obtain ⟨hlead_m, hct_m, ⟨_, hsuf⟩, _, _⟩ :=
      window_leader_persists hr₀ hexec hw hk₁ (le_max_left k₁ _) hlead₁
    obtain ⟨j_c, _, _, hk', hact_c⟩ := hf.fair_advanceCommit k_m (by omega) idx
      ⟨hlead_m, by omega, hidx_len₁.trans (hsuf ▸ by simp),
        fun _ => by rw [← hsuf, logTerm_append_left hidx_len₁, logTerm_eq_of_logEntry?_some hlog₁,
          hct_m],
        lt_of_lt_of_le hf.quorum_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, (hmIdx q hq).trans
            ((window_leader_persists hr₀ hexec hw (hk₁.trans (hm₁ q hq))
              ((Finset.le_sup hq).trans (le_max_right _ _))
              (window_leader_persists hr₀ hexec hw hk₁ (hm₁ q hq) hlead₁).1).2.2.2.2 q)⟩))⟩
    exact ⟨j_c + 1, by omega, by simpa [(hexec j_c).2, hact_c, raftStep, raftStepCore] using hk',
      hcu_at (j_c + 1) (by omega)⟩

/-- **Universal Fair-Execution Commit Liveness** ([OngaroOusterhout2014], §§5.3, 5.4.2, 5.6):
along every reachable execution satisfying `RaftPostStabilizationFair Q L t k₀ ss xs`, if leader
`L` appends command `v` at `k_req ≥ k₀`, there exists `k_comm > k_req` such that every `p ∈ Q` has
committed (`AppliedAt`) `⟨t, v⟩` at index `((ss k_req).servers L).log.length + 1` for all
`k ≥ k_comm`. -/
theorem raft_fair_commit_liveness {k_req : ℕ} {v : V} (hk_req : k₀ ≤ k_req)
    (hreq : xs k_req = .clientRequest L v) :
    ∃ k_comm, k_req < k_comm ∧ ∀ p ∈ Q, ∀ k, k_comm ≤ k →
      AppliedAt (ss k) p (((ss k_req).servers L).log.length + 1) ⟨t, v⟩ := by
  let hw := hf.toRaftPostStabilizationWindow
  obtain ⟨hk_gt, hlead₁, hlog₁⟩ := window_clientRequest_post hexec hw hk_req hreq
  have hidx_len₁ := logEntry?_some_le hlog₁
  obtain ⟨k_c, hk_c, hci_L, hcu_c⟩ := raft_fair_commit_advance hr₀ hexec hf
    (by omega : k₀ + 1 ≤ k_req + 1) hlead₁ hlog₁
  have happ_Q : ∀ p ∈ Q, ∃ k_p, k_c ≤ k_p ∧
      AppliedAt (ss k_p) p (((ss k_req).servers L).log.length + 1) ⟨t, v⟩ := fun p hpQ => by
    obtain ⟨hlead_c, _, hpref_c, _, _⟩ :=
      window_leader_persists hr₀ hexec hw (by omega : k₀ + 1 ≤ k_req + 1) hk_c hlead₁
    if hpL : p = L then
      let ⟨_, hsuf⟩ := hpref_c
      exact ⟨k_c, le_rfl, by omega, hpL ▸ hci_L,
        by rw [hpL, ← hsuf, logEntry?_append_left hidx_len₁, hlog₁]⟩
    else
      let ⟨j₂, _, hj₂, _, _, hci_p, hcpl⟩ := fair_follower_send_recv hr₀ hexec hf hpQ hpL
        (by omega) hlead_c (hidx_len₁.trans hpref_c.length_le) (hcu_c p hpQ hpL)
      let ⟨_, hsuf⟩ := (window_leader_persists hr₀ hexec hw
        (by omega : k₀ + 1 ≤ k_req + 1) (by omega : k_req + 1 ≤ j₂ + 1) hlead₁).2.2.1
      exact ⟨j₂ + 1, by omega, by omega, (le_min hci_L le_rfl).trans hci_p,
        by rw [← logEntry?_take_of_le le_rfl, (le_lcpLen_iff.mp hcpl).2.2,
          logEntry?_take_of_le le_rfl, ← hsuf, logEntry?_append_left hidx_len₁, hlog₁]⟩
  choose! appStep happ_ge happAt using happ_Q
  exact ⟨max k_c (Q.sup appStep), by omega, fun p hpQ k hk =>
    window_appliedAt_persists hr₀ hexec hw hpQ (le_trans (by omega : k₀ ≤ k_c) (happ_ge p hpQ))
      ((Finset.le_sup hpQ).trans ((le_max_right _ _).trans hk)) (happAt p hpQ)⟩

end FairLivenessTheorems

/-! ### Constructive non-vacuity witness on a 3-server cluster -/

section NonVacuityWitness

private def witnessPref : List (RaftAction (Fin 3) Unit) :=
  [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
   .becomeLeader 0, .clientRequest 0 (), .sendAppendEntries 0 1 1,
   .recvAppendEntries 1 1 0 0 0 [⟨1, ()⟩] 0, .recvAppendEntriesReply 0 1 1 true 1,
   .advanceCommitIndex 0 1, .sendAppendEntries 0 1 1,
   .recvAppendEntries 1 1 0 1 1 [] 1, .recvRequestVote 1 1 0 0 0]

private def witnessLoop : List (RaftAction (Fin 3) Unit) :=
  [.recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
   .recvRequestVoteReply 0 1 1 false, .sendAppendEntries 0 1 1,
   .recvAppendEntries 1 1 0 0 0 [⟨1, ()⟩] 0, .recvAppendEntries 1 1 0 1 1 [] 1,
   .recvAppendEntriesReply 0 1 1 true 1]

private def witnessPreState (n : ℕ) : RaftState (Fin 3) Unit :=
  (witnessPref.take n).foldl raftStep raftInitState

private def witnessFP : RaftState (Fin 3) Unit := witnessPreState 12

private def wActOk : RaftAction (Fin 3) Unit → Bool
  | .drop _ | .restart _ | .startElection _ => false
  | .clientRequest p _ => p == 0
  | .recvRequestVote _ tm c _ _ => tm == 1 && c == 0
  | .recvRequestVoteReply _ tm _ _ | .recvAppendEntriesReply _ tm _ _ _ => tm == 1
  | .recvAppendEntries _ tm l _ _ _ _ => tm == 1 && l == 0
  | _ => true

private def witnessMsgAct : RaftMsg (Fin 3) Unit → RaftAction (Fin 3) Unit
  | .requestVote t c idx lt => .recvRequestVote 1 t c idx lt
  | .requestVoteReply t v c g => .recvRequestVoteReply c t v g
  | .appendEntries t l p pi pt es lc => .recvAppendEntries p t l pi pt es lc
  | .appendEntriesReply t f l ok mi => .recvAppendEntriesReply l t f ok mi

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p, P p
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma witnessPreState_succ {n : ℕ} (hn : n < witnessPref.length) :
    raftStep (witnessPreState n) witnessPref[n] = witnessPreState (n + 1) := by
  simp only [witnessPreState, List.take_succ_eq_append_getElem hn,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma witnessPref_mTr : raftLts.MTr (raftInitState (P := Fin 3)) witnessPref witnessFP := by
  have hen : ∀ i : Fin 12, raftEnabled (witnessPreState i) witnessPref[i] := by decide
  refine (Nat.rec (motive := fun d => d ≤ 12 → raftLts.MTr (witnessPreState (12 - d))
      (witnessPref.drop (12 - d)) witnessFP) (fun _ => .refl) (fun d ih hd => ?_) 12) le_rfl
  have hlt : 12 - (d + 1) < witnessPref.length := show 12 - (d + 1) < 12 by omega
  rw [List.drop_eq_getElem_cons hlt]
  exact .stepL ⟨hen ⟨_, hlt⟩, (witnessPreState_succ hlt).symm⟩
    (show 12 - (d + 1) + 1 = 12 - d by omega ▸ ih (by omega))

private lemma witnessLoop_step {a : RaftAction (Fin 3) Unit} (ha : a ∈ witnessLoop ∨ a = .stutter) :
    raftEnabled witnessFP a ∧ raftStep witnessFP a = witnessFP := by
  rcases by simpa [witnessLoop] using ha with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  all_goals refine ⟨by decide, RaftState.eq_of_fields (by decide) (forall_fin3 ?_ ?_ ?_)⟩
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    forall_fin3 (by decide) (by decide) (by decide),
    forall_fin3 (by decide) (by decide) (by decide)⟩

private lemma witness_state_eq {ss ss_t : ωSequence (RaftState (Fin 3) Unit)}
    {xs_t : ωSequence (RaftAction (Fin 3) Unit)} (hs0 : ss 0 = raftInitState)
    (hs0_t : ss_t 0 = witnessFP) (hexec : raftLts.OmegaExecution ss (witnessPref ++ω xs_t))
    (hexec_t : raftLts.OmegaExecution ss_t xs_t)
    (hact_t : ∀ n, xs_t n ∈ witnessLoop ∨ xs_t n = .stutter)
    (hdrop : ss.drop witnessPref.length = ss_t) (j : ℕ) : ss j = witnessPreState (min j 12) :=
  have hpre : ∀ j ≤ 12, ss j = witnessPreState j := Nat.rec (fun _ => hs0) fun m ih hm => by
    have hlt : m < witnessPref.length := show m < 12 by omega
    rw [(hexec m).2, ih (by omega), get_append_left m witnessPref xs_t hlt, witnessPreState_succ]
  have hss_t (n : ℕ) : ss (12 + n) = witnessFP := (get_drop n witnessPref.length ss).symm.trans <|
    hdrop.symm ▸ Nat.rec hs0_t
      (fun m ih => (hexec_t m).2.trans (ih ▸ (witnessLoop_step (hact_t m)).2)) n
  if hj : j ≤ 12 then (Nat.min_eq_left hj).symm ▸ hpre j hj
  else (Nat.min_eq_right (show 12 ≤ j by omega)).symm ▸
    (show 12 + (j - 12) = j by omega) ▸ hss_t (j - 12)

private lemma witness_window {ss : ωSequence (RaftState (Fin 3) Unit)}
    {xs_t : ωSequence (RaftAction (Fin 3) Unit)} (hs0 : ss 0 = raftInitState)
    (hact_t : ∀ n, xs_t n ∈ witnessLoop ∨ xs_t n = .stutter) :
    RaftPostStabilizationWindow ({0, 1} : Finset (Fin 3)) 0 1 0 ss (witnessPref ++ω xs_t) :=
  have hok (j : ℕ) (hj : 0 < j) : wActOk ((witnessPref ++ω xs_t) j) = true :=
    if hlt : j < 12 then (get_append_left j witnessPref xs_t hlt).symm ▸
      (by decide : ∀ i : Fin 12, i.val ≠ 0 → wActOk witnessPref[i] = true)
        ⟨j, hlt⟩ (Nat.ne_of_gt hj)
    else ((show witnessPref.length + (j - 12) = j from show 12 + (j - 12) = j by omega) ▸
      get_append_right (j - 12) witnessPref xs_t).symm ▸ (hact_t (j - 12)).elim
        ((by decide : ∀ a ∈ witnessLoop, wActOk a = true) _) fun h => by simp [h, wActOk]
  have ok {j : ℕ} {a : RaftAction (Fin 3) Unit} (h : (witnessPref ++ω xs_t) j = a)
      (hne : a ≠ .startElection 0) : wActOk a = true :=
    h ▸ hok j (Nat.pos_of_ne_zero fun hj0 => hne (h.symm.trans (hj0 ▸ rfl)))
  ⟨by decide, by decide, rfl, by simp [hs0, raftInitState, raftInitServer],
    fun _ _ => by simp [hs0, raftInitState, raftInitServer],
    fun _ _ => by simp [hs0, raftInitState, raftInitServer, LogUpToDate.refl],
    fun _ _ _ _ h => by simpa [wActOk] using ok h (by simp),
    fun j hj _ _ h => by simpa [h, wActOk] using hok j hj,
    fun _ _ _ _ p _ h => by simpa [wActOk, p] using ok h (by simp),
    fun _ _ _ _ _ _ _ _ h =>
      (by simpa [wActOk] using ok h (by simp) : _ ∧ _).imp le_of_eq fun c _ => c,
    fun _ _ _ _ _ _ _ h => le_of_eq (by simpa [wActOk] using ok h (by simp)),
    fun _ _ _ _ _ _ _ _ _ _ h => let ⟨ht, hl⟩ := (by simpa [wActOk] using ok h (by simp) : _ ∧ _)
      ⟨le_of_eq ht, fun _ => hl, fun hlt => absurd ht (ne_of_lt hlt)⟩,
    fun _ _ _ _ _ _ _ _ h => le_of_eq (by simpa [wActOk] using ok h (by simp))⟩

/-- **Constructive Non-Vacuity Witness for `RaftPostStabilizationFair`:** on a 3-server cluster
with strict-majority quorum `Q = {0, 1}` and isolated leader `0`, there exists an infinite
`raftLts` execution from `raftInitState` satisfying `RaftPostStabilizationFair {0, 1} 0 1 0 ss xs`
(constructed via `Cslib.Distributed.exists_fair_omegaExecution_of_phase`) with
`xs 4 = .clientRequest 0 ()`. -/
theorem exists_fair_raft_omegaExecution :
    ∃ (ss : ωSequence (RaftState (Fin 3) Unit)) (xs : ωSequence (RaftAction (Fin 3) Unit)),
      ss 0 = raftInitState ∧ raftLts.OmegaExecution ss xs ∧
      RaftPostStabilizationFair ({0, 1} : Finset (Fin 3)) 0 1 0 ss xs ∧
      xs 4 = .clientRequest 0 () := by
  obtain ⟨ss_t, xs_t, hs0_t, hexec_t, hfair_t, hact_t⟩ :=
    exists_fair_omegaExecution_of_phase (lts := raftLts) (Inv := fun u => u = witnessFP)
      (ActPred := fun a => a ∈ witnessLoop ∨ a = .stutter)
      (Pending := fun (a : RaftAction (Fin 3) Unit) _ => a ∈ witnessLoop)
      (Serves := fun a b => b = a) .stutter (fun _ => (witnessLoop, witnessFP)) rfl
      (fun _ _ => ⟨trivial, rfl⟩) (Or.inr rfl)
      (fun _ hu => hu.symm ▸ ⟨(List.rec (motive := fun l => (∀ a ∈ l, a ∈ witnessLoop) →
          raftLts.MTr witnessFP l witnessFP) (fun _ => .refl)
          (fun a _ ih hl => let hs := witnessLoop_step (Or.inl (hl a List.mem_cons_self))
            .stepL ⟨hs.1, hs.2.symm⟩ (ih fun b hb => hl b (List.mem_cons_of_mem a hb)))
          witnessLoop) fun _ ha => ha, rfl, fun _ => Or.inl, fun a ha => ⟨a, ha, rfl⟩⟩)
      fun _ hP _ => hP
  obtain ⟨ss, hexec, hs0, _, hdrop⟩ := LTS.OmegaExecution.append witnessPref_mTr hexec_t hs0_t
  let xs := witnessPref ++ω xs_t
  have hxs_t (n : ℕ) : xs (12 + n) = xs_t n := get_append_right n witnessPref xs_t
  have hss_eq := witness_state_eq hs0 hs0_t hexec hexec_t hact_t hdrop
  have hlen_le : ∀ i : Fin 13, ((witnessPreState i).servers 0).log.length ≤ 1 := by decide
  have hmsg_hit (j : ℕ) (m : RaftMsg (Fin 3) Unit) (hm : m ∈ (ss j).msgs) :=
    let ⟨d', _, hact⟩ := hfair_t (witnessMsgAct m) (j - 12)
      ((by decide : ∀ m ∈ witnessFP.msgs, witnessMsgAct m ∈ witnessLoop) m
        ((by decide : ∀ i : Fin 13, (witnessPreState i).msgs ⊆ witnessFP.msgs)
          ⟨min j 12, by omega⟩ (hss_eq j ▸ hm)))
    (⟨12 + d', by omega, hxs_t d' ▸ hact⟩ : ∃ j', j ≤ j' ∧ xs j' = witnessMsgAct m)
  have hmem1 {p : Fin 3} (hp : p ∈ ({0, 1} : Finset (Fin 3))) (hp0 : p ≠ 0) : p = 1 :=
    Finset.mem_singleton.mp ((Finset.mem_insert.mp hp).resolve_left hp0)
  exact ⟨ss, xs, hs0, hexec,
    { toRaftPostStabilizationWindow := witness_window hs0 hact_t
      fair_requestVote := fun j _ idx lt hm _ hp hp0 =>
        (hmem1 hp hp0).symm ▸ hmsg_hit j (.requestVote 1 0 idx lt) hm
      fair_requestVoteReply := fun j _ p _ g hm => hmsg_hit j (.requestVoteReply 1 p 0 g) hm
      fair_becomeLeader := fun j _ hen => if hj : j ≤ 3 then ⟨3, hj, rfl⟩ else absurd
        ((show min j 12 - 4 + 4 = min j 12 by omega) ▸ hss_eq j ▸ hen)
        ((by decide : ∀ i : Fin 9, ¬ raftEnabled (witnessPreState (i + 4)) (.becomeLeader 0))
          ⟨min j 12 - 4, by omega⟩)
      fair_sendAppendEntries := fun j _ _ _ _ hp hp0 =>
        let ⟨d', _, hact⟩ := hfair_t (.sendAppendEntries 0 1 1) (j - 12) (by decide)
        ⟨12 + d', by omega, 1, hss_eq _ ▸ hlen_le ⟨min (12 + d') 12, by omega⟩,
          (hmem1 hp hp0).symm ▸ hxs_t d' ▸ hact⟩
      fair_appendEntries := fun j _ p _ _ pi pt es lc hm =>
        hmsg_hit j (.appendEntries 1 0 p pi pt es lc) hm
      fair_appendEntriesReply := fun j _ p _ _ ok mi hm =>
        hmsg_hit j (.appendEntriesReply 1 p 0 ok mi) hm
      fair_advanceCommit := fun j _ k hk => if hj : j ≤ 8 then
          ⟨8, hj, 1, hk.2.2.1.trans (hss_eq j ▸ hlen_le ⟨min j 12, by omega⟩), rfl⟩
        else absurd (hk.2.1.trans_le hk.2.2.1) (not_lt.mpr <|
          (hss_eq j).symm ▸ (show min j 12 - 9 + 9 = min j 12 by omega) ▸
            (by decide : ∀ i : Fin 4, ((witnessPreState (i + 9)).servers 0).log.length ≤
              ((witnessPreState (i + 9)).servers 0).commitIndex) ⟨min j 12 - 9, by omega⟩) }, rfl⟩

end NonVacuityWitness

/-! ### Negative witness: crash-free drop-free infinite split-vote livelock -/

section SplitVoteLivelock

open ServerState

private def splitVoteRound (k : ℕ) : List (RaftAction (Fin 2) Unit) :=
  [.startElection 0, .startElection 1, .recvRequestVote 1 (k + 1) 0 0 0,
   .recvRequestVote 0 (k + 1) 1 0 0, .recvRequestVoteReply 0 (k + 1) 1 false,
   .recvRequestVoteReply 1 (k + 1) 0 false]

private def SplitVoteBoundary (k : ℕ) (s : RaftState (Fin 2) Unit) : Prop :=
  ∀ p : Fin 2, (s.servers p).currentTerm = k ∧ (s.servers p).role ≠ .leader ∧
    (s.servers p).log = [] ∧ (s.servers p).commitIndex = 0

private def SplitVoteMsgOk (k : ℕ) (m : RaftMsg (Fin 2) Unit) : Prop :=
  ∃ r < k, (∃ c : Fin 2, m = .requestVote (r + 1) c 0 0) ∨
    (∃ v c : Fin 2, v ≠ c ∧ m = .requestVoteReply (r + 1) v c false)

private lemma splitVote_rv_reject {k : ℕ} {s : RaftState (Fin 2) Unit} {v c : Fin 2} (hne : v ≠ c)
    (hct : (s.servers v).currentTerm = k + 1) (hvf : (s.servers v).votedFor = some v) :
    (raftStep s (.recvRequestVote v (k + 1) c 0 0)).servers = s.servers ∧
      (raftStep s (.recvRequestVote v (k + 1) c 0 0)).msgs =
        insert (.requestVoteReply (k + 1) v c false) s.msgs := by
  have hsd : stepTermDown (s.servers v) (k + 1) = s.servers v := stepTermDown_eq_self (by omega)
  have hngr : ¬ rvGrantPred (s.servers v) (k + 1) c 0 0 := fun ⟨_, h, _⟩ => by
    simp only [hsd, hvf, reduceCtorEq, Option.some.injEq, false_or] at h
    exact hne h
  exact ⟨funext fun q => if hq : q = v then by
      simp [hq, raftStep, raftStepCore, recvRequestVoteStep_def, hngr, hsd]
    else raftStepCore_servers_ne true s _ (by simp [RaftAction.target?, Ne.symm hq]),
    by simp [raftStep, raftStepCore, recvRequestVoteStep_def, hngr, hsd, hct]⟩

private lemma splitVote_rvr_noop {k : ℕ} {s : RaftState (Fin 2) Unit} {c v : Fin 2}
    (hct : (s.servers c).currentTerm = k + 1) :
    raftStep s (.recvRequestVoteReply c (k + 1) v false) = s :=
  RaftState.ext rfl <| funext fun q => if hq : q = c then by
    simp [hq, raftStep, raftStepCore, recvRequestVoteReplyStep, hct]
  else raftStepCore_servers_ne true s _ (by simp [RaftAction.target?, Ne.symm hq])

private lemma splitVoteRound_spec (k : ℕ) (s : RaftState (Fin 2) Unit)
    (hs : SplitVoteBoundary k s) (hmsg : ∀ m ∈ s.msgs, SplitVoteMsgOk k m) :
    let s' := (splitVoteRound k).foldl raftStep s
    raftLts.MTr s (splitVoteRound k) s' ∧ SplitVoteBoundary (k + 1) s' ∧
      ∀ m ∈ s'.msgs, SplitVoteMsgOk (k + 1) m := by
  let s1 := raftStep s (.startElection 0)
  let s2 := raftStep s1 (.startElection 1)
  let s3 := raftStep s2 (.recvRequestVote 1 (k + 1) 0 0 0)
  let s4 := raftStep s3 (.recvRequestVote 0 (k + 1) 1 0 0)
  have h1_1 : s1.servers 1 = s.servers 1 :=
    raftStepCore_servers_ne true s _ (by simp [RaftAction.target?])
  have hs2_srv : ∀ p : Fin 2, s2.servers p = { s.servers p with
      currentTerm := k + 1, role := .candidate, votedFor := some p, votesGranted := {p} }
    | 0 => (raftStepCore_servers_ne true s1 _ (by simp [RaftAction.target?])).trans
        (by simp [s1, raftStep, raftStepCore, startElectionStep, (hs 0).1])
    | 1 => by simp [s2, raftStep, raftStepCore, startElectionStep, h1_1, (hs 1).1]
  have hs2_msg : s2.msgs = insert (.requestVote (k + 1) 1 0 0)
      (insert (.requestVote (k + 1) 0 0 0) s.msgs) := by
    simp [s2, s1, raftStep, raftStepCore, startElectionStep,
      (hs 0).1, (hs 0).2.2.1, (hs 1).1, (hs 1).2.2.1]
  have hs3 : s3.servers = _ ∧ s3.msgs = _ := splitVote_rv_reject (k := k) (s := s2) (v := 1)
    (c := 0) (by decide) (by simp [hs2_srv 1]) (by simp [hs2_srv 1])
  have hs4 : s4.servers = _ ∧ s4.msgs = _ := splitVote_rv_reject (k := k) (s := s3) (v := 0)
    (c := 1) (by decide) (by simp [hs3.1, hs2_srv 0]) (by simp [hs3.1, hs2_srv 0])
  have hs5 := splitVote_rvr_noop (k := k) (s := s4) (c := 0) (v := 1)
    (by simp [hs4.1, hs3.1, hs2_srv 0])
  have hs6 := splitVote_rvr_noop (k := k) (s := s4) (c := 1) (v := 0)
    (by simp [hs4.1, hs3.1, hs2_srv 1])
  have hfold : (splitVoteRound k).foldl raftStep s = s4 := by
    change raftStep (raftStep s4 (.recvRequestVoteReply 0 (k + 1) 1 false))
      (.recvRequestVoteReply 1 (k + 1) 0 false) = s4
    rw [hs5, hs6]
  exact ⟨hfold.symm ▸
      .stepL ⟨by simpa [raftEnabled, raftEnabledCore] using (hs 0).2.1, show s1 = _ from rfl⟩
      (.stepL ⟨by simpa [raftEnabled, raftEnabledCore, h1_1] using (hs 1).2.1,
        show s2 = _ from rfl⟩
      (.stepL ⟨by simp [raftEnabled, raftEnabledCore, hs2_msg], show s3 = _ from rfl⟩
      (.stepL ⟨by simp [raftEnabled, raftEnabledCore, hs3.2, hs2_msg], show s4 = _ from rfl⟩
      (.stepL ⟨by simp [raftEnabled, raftEnabledCore, hs4.2, hs3.2], hs5.symm⟩
      (.stepL ⟨by simp [raftEnabled, raftEnabledCore, hs4.2], hs6.symm⟩ .refl))))),
    fun p => by simp [hfold, hs4.1, hs3.1, hs2_srv p, (hs p).2.2.1, (hs p).2.2.2], fun m hm => by
      rcases by simpa only [hfold, hs4.2, hs3.2, hs2_msg, Finset.mem_insert] using hm with
        rfl | rfl | rfl | rfl | h0
      · exact ⟨k, Nat.lt_succ_self k, Or.inr ⟨0, 1, by decide, rfl⟩⟩
      · exact ⟨k, Nat.lt_succ_self k, Or.inr ⟨1, 0, by decide, rfl⟩⟩
      · exact ⟨k, Nat.lt_succ_self k, Or.inl ⟨1, rfl⟩⟩
      · exact ⟨k, Nat.lt_succ_self k, Or.inl ⟨0, rfl⟩⟩
      · exact (hmsg m h0).imp fun _ ⟨hr, hok⟩ => ⟨Nat.lt_succ_of_lt hr, hok⟩⟩

private lemma splitVote_step_no_lead_ci {s : RaftState (Fin 2) Unit} {k : ℕ}
    {a : RaftAction (Fin 2) Unit} (ha : a ∈ splitVoteRound k)
    (h : ∀ p, (s.servers p).role ≠ .leader ∧ (s.servers p).commitIndex = 0) (p : Fin 2) :
    ((raftStep s a).servers p).role ≠ .leader ∧ ((raftStep s a).servers p).commitIndex = 0 := by
  rcases by simpa [splitVoteRound] using ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [raftStep, raftStepCore, startElectionStep, recvRequestVoteStep_def,
      recvRequestVoteReplyStep, stepTermDown] <;> split_ifs <;> simp [h]

/-- **Negative Witness: Crash-Free, Drop-Free Infinite Split-Vote Livelock**
([OngaroOusterhout2014], §5.2, p. 310; §5.6, p. 313): on `Fin 2`, without staggered election
timeouts there exists an infinite `raftLts` execution from `raftInitState` that is crash-free,
drop-free, and stutter-free, delivers every emitted `RequestVote` to its peer and every
`RequestVoteReply` to its candidate, and yet never elects any leader and never commits any entry. -/
theorem exists_raft_splitVote_livelock :
    ∃ (ss : ωSequence (RaftState (Fin 2) Unit)) (xs : ωSequence (RaftAction (Fin 2) Unit)),
      ss 0 = raftInitState ∧ raftLts.OmegaExecution ss xs ∧
      (∀ n p, xs n ≠ .restart p) ∧ (∀ n m, xs n ≠ .drop m) ∧ (∀ n, xs n ≠ .stutter) ∧
      (∀ n t c idx lt, RaftMsg.requestVote t c idx lt ∈ (ss n).msgs →
        ∀ p : Fin 2, p ≠ c → ∃ j, xs j = .recvRequestVote p t c idx lt) ∧
      (∀ n t v c g, RaftMsg.requestVoteReply t v c g ∈ (ss n).msgs →
        ∃ j, xs j = .recvRequestVoteReply c t v g) ∧
      (∀ n p, ((ss n).servers p).role ≠ .leader) ∧
      (∀ n p i e, ¬ AppliedAt (ss n) p i e) := by
  let stateSeq : ℕ → RaftState (Fin 2) Unit :=
    Nat.rec raftInitState fun k s => (splitVoteRound k).foldl raftStep s
  have hinv : ∀ k, SplitVoteBoundary k (stateSeq k) ∧ ∀ m ∈ (stateSeq k).msgs, SplitVoteMsgOk k m :=
    Nat.rec ⟨fun _ => by simp [stateSeq, raftInitState, raftInitServer],
      fun _ => by simp [stateSeq, raftInitState]⟩
      fun k ih => (splitVoteRound_spec k (stateSeq k) ih.1 ih.2).2
  let xls : ωSequence (List (RaftAction (Fin 2) Unit)) := ωSequence.mk splitVoteRound
  have hpos : ∀ k, 0 < (xls k).length := fun _ => by simp [xls, splitVoteRound]
  let : Inhabited (RaftAction (Fin 2) Unit) := ⟨.stutter⟩
  obtain ⟨ss, hexec, hts⟩ := LTS.OmegaExecution.flatten_mTr (ts := ωSequence.mk stateSeq)
    (fun k => (splitVoteRound_spec k (stateSeq k) (hinv k).1 (hinv k).2).1) hpos
  let xs := xls.flatten
  have h0 : ss 0 = raftInitState := by simpa [cumLen_zero, stateSeq] using hts 0
  have hact_mem (n : ℕ) : ∃ k, xs n ∈ splitVoteRound k :=
    (forall_flatten_iff hpos (fun a => ∃ k, a ∈ splitVoteRound k)).mpr
      (fun k => List.forall_iff_forall_mem.mpr fun a ha => ⟨k, ha⟩) n
  have hno_bad (n : ℕ) : (∀ p, xs n ≠ .restart p) ∧ (∀ m, xs n ≠ .drop m) ∧ xs n ≠ .stutter := by
    obtain ⟨_, hm⟩ := hact_mem n
    rcases by simpa [splitVoteRound] using hm with h | h | h | h | h | h <;> simp [h]
  have hno_lc : ∀ n p, ((ss n).servers p).role ≠ .leader ∧ ((ss n).servers p).commitIndex = 0 :=
    Nat.rec (fun _ => by simp [h0, raftInitState, raftInitServer]) fun n ih p =>
      (hexec n).2 ▸ splitVote_step_no_lead_ci (hact_mem n).choose_spec ih p
  have hmsg_ok (n : ℕ) (m : RaftMsg (Fin 2) Unit) (hm : m ∈ (ss n).msgs) : SplitVoteMsgOk n m :=
    (hinv n).2 m <| by
      simpa [hts n] using omega_msgs_mono_of_no_drop hexec (fun r => (hno_bad r).2.1)
        ((cumLen_strictMono hpos).id_le n) hm
  have hhit (k : ℕ) (a : RaftAction (Fin 2) Unit) (ha : a ∈ splitVoteRound k) : ∃ j, xs j = a :=
    let ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    ⟨xls.cumLen k + i, (xls.flatten_get_add hi hpos).trans hget⟩
  refine ⟨ss, xs, h0, hexec, fun n => (hno_bad n).1, fun n => (hno_bad n).2.1,
    fun n => (hno_bad n).2.2, fun n t c idx lt hm p hpc => ?_, fun n t v c g hm => ?_,
    fun n p => (hno_lc n p).1, fun n p i e happ =>
      absurd ((hno_lc n p).2 ▸ happ.2.1) (not_le_of_gt happ.1)⟩
  · rcases hmsg_ok n _ hm with ⟨k, _, ⟨_, h⟩ | ⟨_, _, _, h⟩⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := RaftMsg.requestVote.inj h
      exact match c, p with
        | 0, 1 | 1, 0 => hhit k _ (by simp [splitVoteRound]) | 0, 0 | 1, 1 => absurd rfl hpc
    · cases h
  · rcases hmsg_ok n _ hm with ⟨k, _, ⟨_, h⟩ | ⟨_, _, hne, h⟩⟩
    · cases h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := RaftMsg.requestVoteReply.inj h
      exact match v, c with
        | 1, 0 | 0, 1 => hhit k _ (by simp [splitVoteRound]) | 0, 0 | 1, 1 => absurd rfl hne

end SplitVoteLivelock

end Cslib.Distributed.Raft
