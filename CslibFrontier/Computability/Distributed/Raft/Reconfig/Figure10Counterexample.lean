/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs

/-!
# Raft Figure-10 Counterexample (Unsafe Direct Configuration Switch)

Formalizes the counterexample of [OngaroOusterhout2014] (§6, Figure 10, p. 314) on `Fin 5` servers
(`0..4` corresponding to `Server 1..Server 5`), demonstrating that switching directly from
`C_old = {0, 1, 2}` to `C_new = {0, 1, 2, 3, 4}` without an intermediate joint configuration
`C_{old,new}` violates Election Safety: two distinct leaders can be elected in the same term.

**Figure-10 transition fidelity:** Every step in the execution witness uses exact operational Raft
transitions except for the single unsafe direct-switch proposal
`.proposeConfig 2 (.single {0, 1, 2, 3, 4})`:
1. In term `1`, `Server 3` (`2`) is elected leader in `C_old = {0, 1, 2}` with majority `{0, 2}`
   (`reconfigLts (.single {0, 1, 2})` reaches `sPre`).
2. `DirectReconfigLts` permits `Server 3` (`2`) to append `.config (.single {0, 1, 2, 3, 4})`
   directly (`sPre ⟶ s₁`), whereas safe joint-consensus `reconfigLts` rejects that proposal
   (`¬ reconfigEnabled (.single {0, 1, 2}) sPre (.proposeConfig 2 (.single {0, 1, 2, 3, 4}))`).
3. Using only safe `reconfigLts` transitions from `s₁`, `Server 3` replicates the new configuration
   only to `Server 4` (`3`) and `Server 5` (`4`), leaving `Server 1` (`0`) and `Server 2` (`1`) on
   `C_old = {0, 1, 2}` while `{2, 3, 4}` switch immediately to `C_new = {0, 1, 2, 3, 4}`.
4. In term `2`, `Server 1` (`0`) wins election under `C_old` from disjoint majority `{0, 1}`, and
   `Server 4` (`3`) simultaneously wins election in the same term `2` under `C_new` from disjoint
   majority `{2, 3, 4}`, yielding two distinct active leaders in term `2` in a single reachable
   state `s₂`.

## Main definitions

* `Cslib.Distributed.Raft.DirectReconfigLts`: paired unsafe Raft reconfiguration LTS identical to
  `reconfigLts` except that `.proposeConfig` permits direct `.single C_old → .single C_new`
  switches (`reconfigEnabledCore true`).
* `Cslib.Distributed.Raft.DirectReconfigReachable`: reachability from `raftInitState` in
  `DirectReconfigLts`.

## Main results

* `Cslib.Distributed.Raft.exists_direct_reconfig_split_brain`: explicit reachable execution on
  `Fin 5` servers migrating `C_old = {0, 1, 2} → C_new = {0, 1, 2, 3, 4}` (Figure 10, p. 314)
  where a single direct-switch step rejected by `reconfigLts` leads via otherwise safe steps to a
  state with two distinct leaders (`0 ≠ 3`) simultaneously leading in term `2`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §6, Figure 10, p. 314
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Unsafe direct-switch reconfiguration LTS -/

/-- Paired unsafe Raft reconfiguration LTS identical to `reconfigLts` except that `.proposeConfig`
permits switching directly from `.single C_old` to `.single C_new` without an intermediate joint
configuration `C_{old,new}` (`allowDirect = true`; [OngaroOusterhout2014], §6, Figure 10,
p. 314). -/
@[expose] def DirectReconfigLts {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) :
    LTS (RaftState P (ReconfigPayload V P)) (ReconfigAction P V) where
  Tr s act s' := reconfigEnabledCore true initCfg s act ∧ s' = reconfigStep initCfg s act

/-- Reachability from `raftInitState` in `DirectReconfigLts initCfg`. -/
@[expose] def DirectReconfigReachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (initCfg : RaftConfig P) (s : RaftState P (ReconfigPayload V P)) : Prop :=
  (DirectReconfigLts initCfg).CanReach raftInitState s

/-! ### Flat closure-normalizing trace checker on `Fin 5` -/

private abbrev Fig10State := RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5))
private abbrev Fig10Action := ReconfigAction (Fin 5) ℕ

private def fig10OldMembers : Finset (Fin 5) := {0, 1, 2}
private def fig10NewMembers : Finset (Fin 5) := {0, 1, 2, 3, 4}
private def fig10InitCfg : RaftConfig (Fin 5) := .single fig10OldMembers
private def fig10NewCfg : RaftConfig (Fin 5) := .single fig10NewMembers

private def stepNorm (s : Fig10State) (act : Fig10Action) : Fig10State :=
  normFin5State (reconfigStep fig10InitCfg s act)

private def validSafeTrace (s : Fig10State) : List Fig10Action → Bool
  | [] => true
  | act :: rest =>
    decide (reconfigEnabled fig10InitCfg s act) && validSafeTrace (stepNorm s act) rest

private def runTrace (s : Fig10State) (xl : List Fig10Action) : Fig10State :=
  xl.foldl stepNorm s

private lemma safe_mTr_of_valid (s : Fig10State) (xl : List Fig10Action)
    (hv : validSafeTrace s xl = true) :
    (reconfigLts fig10InitCfg).MTr s xl (runTrace s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [validSafeTrace, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact LTS.MTr.stepL ⟨hv.1, normFin5State_eq _⟩ (ih (stepNorm s act) hv.2)

private lemma direct_tr_of_safe {s s' : Fig10State} {act : Fig10Action}
    (htr : (reconfigLts fig10InitCfg).Tr s act s') :
    (DirectReconfigLts fig10InitCfg).Tr s act s' := by
  refine ⟨?_, htr.2⟩
  cases act with
  | proposeConfig p cfg =>
    cases cfg with
    | single C_new => exact Or.inl (by simpa [reconfigEnabled, reconfigEnabledCore] using htr.1)
    | joint C_old C_new => exact htr.1
  | _ => exact htr.1

private lemma direct_mTr_of_safe {s s' : Fig10State} {xl : List Fig10Action}
    (hmtr : (reconfigLts fig10InitCfg).MTr s xl s') :
    (DirectReconfigLts fig10InitCfg).MTr s xl s' := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih => exact LTS.MTr.stepL (direct_tr_of_safe htr) ih

/-! ### Explicit Figure-10 split-brain witness on `Fin 5` -/

private def fig10SetupActions : List Fig10Action :=
  [ -- Term 1: Server 3 (`2`) wins election in `C_old = {0, 1, 2}` with majority `{0, 2}`
    .startElection 2
  , .recvRequestVote 0 1 2 0 0
  , .drop (.requestVote 1 2 0 0)
  , .recvRequestVoteReply 2 1 0 true
  , .drop (.requestVoteReply 1 0 2 true)
  , .becomeLeader 2 ]

private def fig10DirectAct : Fig10Action :=
  .proposeConfig 2 fig10NewCfg

private def fig10ReplicateActions : List Fig10Action :=
  [ -- Server 3 (`2`) replicates `C_new = {0, 1, 2, 3, 4}` only to Server 4 (`3`) and Server 5 (`4`)
    .sendAppendEntries 2 3 1
  , .recvAppendEntries 3 1 2 0 0 [⟨1, .config fig10NewCfg⟩] 0
  , .drop (.appendEntries 1 2 3 0 0 [⟨1, .config fig10NewCfg⟩] 0)
  , .drop (.appendEntriesReply 1 3 2 true 1)
  , .sendAppendEntries 2 4 1
  , .recvAppendEntries 4 1 2 0 0 [⟨1, .config fig10NewCfg⟩] 0
  , .drop (.appendEntries 1 2 4 0 0 [⟨1, .config fig10NewCfg⟩] 0)
  , .drop (.appendEntriesReply 1 4 2 true 1) ]

private def fig10SplitElectionActions : List Fig10Action :=
  [ -- Term 2 (C_old side): Server 1 (`0`) wins election with `C_old` majority `{0, 1}`
    .startElection 0
  , .recvRequestVote 1 2 0 0 0
  , .drop (.requestVote 2 0 0 0)
  , .recvRequestVoteReply 0 2 1 true
  , .drop (.requestVoteReply 2 1 0 true)
  , .becomeLeader 0
    -- Term 2 (C_new side): Server 4 (`3`) wins election in the SAME term 2 with `C_new` majority
    -- `{2, 3, 4}`
  , .startElection 3
  , .recvRequestVote 2 2 3 1 1
  , .recvRequestVote 4 2 3 1 1
  , .drop (.requestVote 2 3 1 1)
  , .recvRequestVoteReply 3 2 2 true
  , .recvRequestVoteReply 3 2 4 true
  , .drop (.requestVoteReply 2 2 3 true)
  , .drop (.requestVoteReply 2 4 3 true)
  , .becomeLeader 3 ]

private def fig10State0 : Fig10State := normFin5State raftInitState
private def fig10Pre : Fig10State := runTrace fig10State0 fig10SetupActions
private def fig10PostDirect : Fig10State := stepNorm fig10Pre fig10DirectAct
private def fig10PostRepl : Fig10State := runTrace fig10PostDirect fig10ReplicateActions
private def fig10Final : Fig10State := runTrace fig10PostRepl fig10SplitElectionActions

/-- **Figure-10 Counterexample** ([OngaroOusterhout2014], §6, Figure 10, p. 314):
directly switching from `C_old = {0, 1, 2}` to `C_new = {0, 1, 2, 3, 4}` on `Fin 5` servers without
an intermediate joint configuration `C_{old,new}` breaks Election Safety.

In the reachable execution `raftInitState ⟶* sPre ⟶ s₁ ⟶* s₂`:
* `sPre` is reachable in safe `reconfigLts (.single {0, 1, 2})`;
* `DirectReconfigLts (.single {0, 1, 2})` permits the single direct switch
  `.proposeConfig 2 (.single {0, 1, 2, 3, 4})` (`sPre ⟶ s₁`), which safe `reconfigLts` rejects;
* from `s₁` to `s₂`, every step is valid even in safe `reconfigLts (.single {0, 1, 2})`;
* in `s₂`, two distinct servers (`p₁ ≠ p₂`, namely `0` under `C_old` and `3` under `C_new`) are
  simultaneously `.leader` in the same term `t = 2`. -/
theorem exists_direct_reconfig_split_brain :
    ∃ (sPre s₁ s₂ : RaftState (Fin 5) (ReconfigPayload ℕ (Fin 5)))
      (p₁ p₂ : Fin 5) (t : ℕ),
      ReconfigReachable (.single ({0, 1, 2} : Finset (Fin 5))) sPre ∧
      DirectReconfigReachable (.single ({0, 1, 2} : Finset (Fin 5))) sPre ∧
      (DirectReconfigLts (.single ({0, 1, 2} : Finset (Fin 5)))).Tr
        sPre (.proposeConfig 2 (.single ({0, 1, 2, 3, 4} : Finset (Fin 5)))) s₁ ∧
      ¬ reconfigEnabled (.single ({0, 1, 2} : Finset (Fin 5)))
        sPre (.proposeConfig 2 (.single ({0, 1, 2, 3, 4} : Finset (Fin 5)))) ∧
      (reconfigLts (.single ({0, 1, 2} : Finset (Fin 5)))).CanReach s₁ s₂ ∧
      (DirectReconfigLts (.single ({0, 1, 2} : Finset (Fin 5)))).CanReach s₁ s₂ ∧
      DirectReconfigReachable (.single ({0, 1, 2} : Finset (Fin 5))) s₂ ∧
      (s₂.servers p₁).role = .leader ∧
      (s₂.servers p₁).currentTerm = t ∧
      (s₂.servers p₂).role = .leader ∧
      (s₂.servers p₂).currentTerm = t ∧
      p₁ ≠ p₂ ∧
      activeConfig (.single ({0, 1, 2} : Finset (Fin 5))) (s₂.servers p₁).log =
        .single ({0, 1, 2} : Finset (Fin 5)) ∧
      activeConfig (.single ({0, 1, 2} : Finset (Fin 5))) (s₂.servers p₂).log =
        .single ({0, 1, 2, 3, 4} : Finset (Fin 5)) := by
  have hmPreSafe : (reconfigLts fig10InitCfg).MTr raftInitState fig10SetupActions fig10Pre := by
    rw [← normFin5State_eq raftInitState]
    exact safe_mTr_of_valid fig10State0 fig10SetupActions (by decide)
  have hmPostSafe : (reconfigLts fig10InitCfg).MTr fig10PostDirect
      (fig10ReplicateActions ++ fig10SplitElectionActions) fig10Final :=
    LTS.MTr.comp (reconfigLts fig10InitCfg)
      (safe_mTr_of_valid fig10PostDirect fig10ReplicateActions (by decide))
      (safe_mTr_of_valid fig10PostRepl fig10SplitElectionActions (by decide))
  have htrDirect : (DirectReconfigLts fig10InitCfg).Tr fig10Pre fig10DirectAct fig10PostDirect :=
    ⟨by decide, normFin5State_eq _⟩
  have hmPreDirect := direct_mTr_of_safe hmPreSafe
  have hmPostDirect := direct_mTr_of_safe hmPostSafe
  have hmAllDirect := LTS.MTr.comp (DirectReconfigLts fig10InitCfg) hmPreDirect
    (LTS.MTr.stepL htrDirect hmPostDirect)
  exact ⟨fig10Pre, fig10PostDirect, fig10Final, 0, 3, 2,
    ⟨_, hmPreSafe⟩, ⟨_, hmPreDirect⟩, htrDirect, by decide,
    ⟨_, hmPostSafe⟩, ⟨_, hmPostDirect⟩, ⟨_, hmAllDirect⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Cslib.Distributed.Raft
