/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentDefs
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentStep
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-World Binding for Arbitrary Native Push Adversaries

This module proves the ideal-world equivocation binding inequality
`succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one` for `pushCorruptCommitterEnv`
against `ucPushProtocol fcom.toProtocol {0}` over *every* native `PushCommitmentSim` `S₀` (with
no call, cascade, or halting restriction) and *every* scheduler fuel `fuel`.

It is consumed by `CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/Commitment.lean`.

## Main results

* `succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one`:
  ideal-world binding for every `S₀` and `fuel`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section IdealBinding

variable {CommitMsg OpenMsg : Type}

/-- Whether `pushCorruptCommitterEnv` is still before the opening phase (`.start`,
`.afterDeliverCommit`, or `.afterRecQuery`). -/
private def commEnvBeforeOpen {St : Type} : CommEnvState St → Bool
  | .start | .afterDeliverCommit _ _ | .afterRecQuery _ _ => true
  | _ => false

private abbrev commEnvAfterReceipt {St : Type} (s : CommEnvState St) : Prop :=
  commEnvBeforeOpen s = false

private def FcomReceiptLocked {AdvQ AdvR : Type}
    (ts : SchedulerState (ucEnvSig 2 CommitmentInput CommitmentOutput AdvQ AdvR)
      (ucNodeSig 2 CommitmentInput CommitmentOutput
        CommitmentBackdoor (Option CommitmentOutput) AdvQ AdvR))
    (sP : CommitmentState) : Prop :=
  ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩) →
    ∃ bStar phase, sP = .active bStar phase

private theorem mem_support_close_sample_pure {α : Type} {a x : α}
    (h : x ∈ (Machine.closeProgram (ProbOracleComp.sample (pure a))).eval.support) : x = a := by
  rw [Machine.closeProgram_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact h

/-- Once `fcom` at `C = {0}` is active on bit `bStar`, every network query preserves the locked
bit `bStar`. -/
private theorem fcom_active_step_preserves (κ : ℕ) (bStar : Bool) (phase : CommitmentPhase)
    (q : UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
    (x : UC.RoutedNetR CommitmentOutput (Option CommitmentOutput) × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inr q)).run
        (.active bStar phase))).eval.support) :
    ∃ phase', x.2 = .active bStar phase' := by
  rcases q with ⟨i, y⟩ | q
  · fin_cases i <;> cases y <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepInput, ValComState.applyOpen, StateT.run, Pure.pure, StateT.pure] at hx
       have h := mem_support_close_sample_pure hx
       subst h
       exact ⟨_, rfl⟩)
  · cases q <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepBackdoor, ValComState.applyDeliverCommit, ValComState.applyDeliverOpen,
        StateT.run, Pure.pure, StateT.pure] at hx
       have h := mem_support_close_sample_pure hx
       subst h
       exact ⟨_, rfl⟩)

/-- Once `fcom` at `C = {0}` is active on bit `bStar`, every party query preserves `bStar` and can
never emit `some (.opened (!bStar))`. -/
private theorem fcom_active_party_preserves (κ : ℕ) (bStar : Bool) (phase : CommitmentPhase)
    (i : Fin 2) (y : CommitmentInput)
    (x : Option CommitmentOutput × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inl (i, y))).run
        (.active bStar phase))).eval.support) :
    x.1 ≠ some (.opened (!bStar)) ∧ ∃ phase', x.2 = .active bStar phase' := by
  fin_cases i <;> cases y <;> rcases phase with ⟨_ | _, _ | _, _ | _⟩ <;> cases bStar <;>
    (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
      ValComState.stepInput, ValComState.receiverView, ValComState.applyOpen, StateT.run,
      Pure.pure, StateT.pure] at hx
     have h := mem_support_close_sample_pure hx
     subst h
     exact ⟨by simp, _, rfl⟩)

/-- Any party query on `fcom` at `C = {0}` returning `some .receipt` leaves `fcom` in an active
state locked to a single bit `bStar`. -/
private theorem fcom_receipt_implies_active (κ : ℕ) (sP : CommitmentState)
    (i : Fin 2) (y : CommitmentInput)
    (x : Option CommitmentOutput × CommitmentState)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {0} (fcom.toProtocol κ {0})).handle (.inl (i, y))).run sP)).eval.support)
    (hrec : x.1 = some .receipt) :
    ∃ bStar phase, x.2 = .active bStar phase := by
  cases sP with
  | idle =>
    fin_cases i <;> cases y <;>
      (dsimp only [UC.corruptRouter, fcom, fcomVal, IdealFunctionality.toProtocol,
        ValComState.stepInput, ValComState.receiverView, ValComState.applyOpen, StateT.run,
        Pure.pure, StateT.pure] at hx
       have h := mem_support_close_sample_pure hx
       subst h
       simp at hrec)
  | active bStar phase =>
    obtain ⟨_, phase', hp'⟩ := fcom_active_party_preserves κ bStar phase i y x hx
    exact ⟨bStar, phase', hp'⟩

private theorem pushCommEnv_beforeOpen_spec
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (κ : ℕ)
    (d : EnvDelivery (ucEnvSig 2 CommitmentInput CommitmentOutput
      (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))))
    (sE : CommEnvState (S₁ κ {1}).State)
    (hbef : commEnvBeforeOpen sE = true)
    (hntrig : ∀ st₁ rd, sE = .afterRecQuery st₁ rd →
      d ≠ .deliver ⟨PushEnvIn.partyReply, some .receipt⟩) :
    (pushCorruptCommitterEnv S₁ false κ).handle d sE =
      (pushCorruptCommitterEnv S₁ true κ).handle d sE ∧
    (∀ o e', (o, e') ∈ ((pushCorruptCommitterEnv S₁ false κ).handle d sE).eval.support →
      (∃ p q, o = .emit p q ∧ commEnvBeforeOpen e' = true) ∨ o = .decide false) := by
  refine ⟨?_, fun o e' hmem => ?_⟩
  · cases sE with
    | start | afterDeliverCommit _ _ =>
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
        first | rfl | (rcases r with _ | (_ | _) <;> rfl)
    | afterRecQuery st₁ rd =>
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
        first | rfl | (rcases r with _ | (_ | _) <;>
          first | rfl | exact (hntrig st₁ rd rfl rfl).elim)
    | afterDeliverOpen | afterOpenQuery | done => simp [commEnvBeforeOpen] at hbef
  · cases sE with
    | start =>
      rcases d with _ | ⟨p, r⟩ | _
      · supp_cases hmem [pushCorruptCommitterEnv] with ⟨⟨⟨r₁, st₁⟩, recDel₁⟩, _, hEq⟩
        rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;>
          (rcases (PMF.mem_support_pure_iff _ _).mp hEq with ⟨rfl, rfl⟩
           first | exact Or.inl ⟨_, _, rfl, rfl⟩ | exact Or.inr rfl)
      · cases p <;>
          (supp_cases hmem [pushCorruptCommitterEnv]
           exact Or.inr rfl)
      · supp_cases hmem [pushCorruptCommitterEnv]
        exact Or.inr rfl
    | afterDeliverCommit _ _ =>
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
        (supp_cases hmem [pushCorruptCommitterEnv]
         first | exact Or.inl ⟨_, _, rfl, rfl⟩ | exact Or.inr rfl)
    | afterRecQuery st₁ rd =>
      rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p)
      case deliver.partyReply =>
        rcases r with _ | (_ | _)
        case some.receipt => exact (hntrig st₁ rd rfl rfl).elim
        all_goals
          supp_cases hmem [pushCorruptCommitterEnv]
          exact Or.inr rfl
      all_goals
        supp_cases hmem [pushCorruptCommitterEnv]
        exact Or.inr rfl
    | afterDeliverOpen | afterOpenQuery | done => simp [commEnvBeforeOpen] at hbef

private theorem pushCommEnv_afterReceipt_step
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (bStar : Bool) (κ : ℕ)
    (d : EnvDelivery (ucEnvSig 2 CommitmentInput CommitmentOutput
      (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))))
    (sE : CommEnvState (S₁ κ {1}).State)
    (hpost : commEnvAfterReceipt sE)
    (htok : d ≠ .deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩)
    {o : EnvOutcome (ucEnvSig 2 CommitmentInput CommitmentOutput
      (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
      (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)))}
    {e' : CommEnvState (S₁ κ {1}).State}
    (hmem : (o, e') ∈ ((pushCorruptCommitterEnv S₁ (!bStar) κ).handle d sE).eval.support) :
    o ≠ .decide true ∧ commEnvAfterReceipt e' := by
  cases sE with
  | start | afterDeliverCommit _ _ | afterRecQuery _ _ =>
    simp [commEnvAfterReceipt, commEnvBeforeOpen] at hpost
  | afterDeliverOpen | done =>
    rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;>
      (supp_cases hmem [pushCorruptCommitterEnv]
       exact ⟨by simp, by simp [commEnvAfterReceipt, commEnvBeforeOpen]⟩)
  | afterOpenQuery =>
    rcases d with _ | ⟨p, r⟩ | _ <;> (try cases p) <;> supp_cases hmem [pushCorruptCommitterEnv]
    case deliver.partyReply =>
      exact ⟨fun h => htok (by simp_all), by simp [commEnvAfterReceipt, commEnvBeforeOpen]⟩
    all_goals exact ⟨by simp, by simp [commEnvAfterReceipt, commEnvBeforeOpen]⟩

private theorem lockedPostInv_step
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) {ts ts' : SchedulerState _ _}
    {st st' : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ (!bStar) κ))}
    (ho : ts.output ≠ some true)
    (hact : ∃ phase, st.node .proto = .active bStar phase)
    (hpost : commEnvAfterReceipt st.env)
    (htok : ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩))
    (hst : (ts', st') ∈ (step _ ts st).eval.support) :
    ts'.output ≠ some true ∧ (∃ phase, st'.node .proto = .active bStar phase) ∧
      commEnvAfterReceipt st'.env ∧
      ts'.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩) := by
  unfold step at hst
  cases h0 : ts.output with
  | some _ =>
    simp only [h0, ProbComp.eval_pure] at hst
    supp_cases hst
    exact ⟨ho, hact, hpost, htok⟩
  | none =>
    cases h1 : ts.token with
    | env d =>
      simp only [h0, h1] at hst
      supp_cases hst with ⟨⟨o, e'⟩, hhand, rfl, rfl⟩
      obtain ⟨hne, hpost'⟩ := pushCommEnv_afterReceipt_step S₁ bStar κ d st.env hpost
        (fun h => htok (h1 ▸ congrArg ActiveToken.env h)) hhand
      cases o with
      | emit p _ => cases p <;> exact ⟨by simp [SchedulerState.stepEnv, ho], hact, hpost',
          by simp [SchedulerState.stepEnv, execSystem, pushWiring, ActiveToken.ofDest]⟩
      | decide _ => exact ⟨by simpa [SchedulerState.stepEnv] using hne, hact, hpost',
          by simpa [SchedulerState.stepEnv] using htok⟩
    | node i inp =>
      by_cases hh : i ∈ ts.halted
      · simp only [h0, h1, hh, ↓reduceIte, ProbComp.eval_pure] at hst
        supp_cases hst
        exact ⟨by simp, hact, hpost, by simp⟩
      · simp only [h0, h1, hh, ↓reduceIte] at hst
        supp_cases hst with ⟨⟨o, s'⟩, hhand, rfl, rfl⟩
        cases i with
        | adv =>
          refine ⟨by cases o <;> simp [SchedulerState.stepNode, h0], by simpa using hact, hpost, ?_⟩
          cases o with
          | emit p _ =>
            cases p <;> simp [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]
          | yield | halt => simp [SchedulerState.stepNode]
        | proto =>
          obtain ⟨phase, hph⟩ := hact
          rcases inp with ⟨_ | _, q⟩ <;>
            (dsimp only [execSystem, ucProtoComp] at hhand
             supp_cases hhand with ⟨x, hx, hEq⟩
             cases hEq)
          · obtain ⟨hne, p', hp'⟩ := fcom_active_party_preserves κ bStar phase q.1 q.2 x (hph ▸ hx)
            exact ⟨by simp [SchedulerState.stepNode, h0],
              ⟨p', SystemState.updateNode_node_self st _ _ ▸ hp'⟩, hpost,
              by simpa [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]
                using hne⟩
          · obtain ⟨p', hp'⟩ := fcom_active_step_preserves κ bStar phase q x (hph ▸ hx)
            exact ⟨by simp [SchedulerState.stepNode, h0],
              ⟨p', SystemState.updateNode_node_self st _ _ ▸ hp'⟩, hpost,
              by simp [SchedulerState.stepNode, execSystem, pushWiring, ActiveToken.ofDest]⟩

/-- Once `fcom` at `C = {0}` is active on `bStar` and `pushCorruptCommitterEnv S₁ (!bStar)` is
past receipt, the probability of deciding `true` is `0` for every adversary `S₀` and fuel. -/
private theorem eval_runFrom_pushCommitter_locked_not
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (bStar : Bool) (κ : ℕ) :
    ∀ (fuel : ℕ) (ts : SchedulerState _ _)
      (st : SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ (!bStar) κ))),
      ts.output ≠ some true → (∃ phase, st.node .proto = .active bStar phase) →
      commEnvBeforeOpen st.env = false →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some (.opened (!bStar))⟩) →
      Game.succProbability (((runFrom _ fuel ts st).eval).map
        fun x => x.1.output.getD false) = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts _ ho _ _ _
    rw [runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rcases h : ts.output with _ | (_ | _) <;>
      [exact Game.succProbability_pure_false; exact Game.succProbability_pure_false;
       exact (ho h).elim]
  | succ fuel ih =>
    intro ts st ho hact hpost htok
    rw [runFrom_succ, ProbComp.eval_bind, PMF.map_bind]
    refine Game.succProbability_bind_eq_of_support _ fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := lockedPostInv_step S₁ S₀ bStar κ ho hact hpost htok hx
    exact ih x.1 x.2 h1 h2 h3 h4

private theorem commTrigger_zero
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (b bStar : Bool) (hb : b ≠ bStar) (κ fuel : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State)
    (phase : CommitmentPhase) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool)
    (ho : ts.output = none)
    (htok : ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)) :
    Game.succProbability (((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
      (pushCorruptCommitterEnv S₁ b κ)) (fuel + 1) ts
      ⟨.afterRecQuery st₁ recDel₁,
        fun i => PushRole.casesOn i sA (.active bStar phase)⟩).eval).map
      fun y => y.1.output.getD false) = 0 := by
  have hb' : b = !bStar := by cases b <;> cases bStar <;> simp_all
  subst hb'
  rw [runFrom_succ_env _ fuel ho htok]
  dsimp only [execSystem, pushCorruptCommitterEnv]
  rw [ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine Game.succProbability_bind_eq_of_support _ fun r₂ _ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.openMsg.some =>
    exact eval_runFrom_pushCommitter_locked_not S₁ S₀ bStar κ fuel _ _
      (by simp [SchedulerState.stepEnv, ho]) ⟨phase, rfl⟩ rfl
      (by simp [SchedulerState.stepEnv, pushWiring, ActiveToken.ofDest])
  all_goals
    rw [runFrom_of_output_isSome _ fuel (by simp [SchedulerState.stepEnv]),
      ProbComp.eval_pure, PMF.pure_map]
    simp [SchedulerState.stepEnv, Game.succProbability_pure_false]

private abbrev commStepProj (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (S₀ : PushCommitmentSim CommitMsg OpenMsg) (κ : ℕ) (b : Bool)
    (x : SchedulerState
        (ucEnvSig 2 CommitmentInput CommitmentOutput
          (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
          (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)))
        (ucNodeSig 2 CommitmentInput CommitmentOutput CommitmentBackdoor (Option CommitmentOutput)
          (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
          (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))) ×
      SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0})
        (S₀ κ) (pushCorruptCommitterEnv S₁ b κ))) :=
  (x.1, x.2.env, x.2.node PushRole.adv, x.2.node PushRole.proto)

private theorem runFrom_succ_commProj
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ fuel : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State) (sP : CommitmentState)
    (sE : CommEnvState (S₁ κ {1}).State) (b : Bool) :
    ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ b κ)) (fuel + 1) ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map
      (fun y => y.1.output.getD false) =
    ((step (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ b κ)) ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map
      (commStepProj S₁ S₀ κ b)).bind fun q =>
        ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
          (pushCorruptCommitterEnv S₁ b κ)) fuel q.1
          ⟨q.2.1, fun i => PushRole.casesOn i q.2.2.1 q.2.2.2⟩).eval).map
          fun y => y.1.output.getD false := by
  rw [runFrom_succ _, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun ⟨_, st'⟩ => ?_)
  have hst' : (⟨st'.env, fun i => PushRole.casesOn i (st'.node .adv) (st'.node .proto)⟩ :
      SystemState (execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ)
        (pushCorruptCommitterEnv S₁ b κ))) = st' := by
    cases st' with | mk e nd =>
      exact congrArg (SystemState.mk e) (funext fun i => by cases i <;> rfl)
  dsimp only [commStepProj, Function.comp_def]
  rw [hst']

private abbrev commSys (S₁ : PlainCommitmentSim CommitMsg OpenMsg)
    (S₀ : PushCommitmentSim CommitMsg OpenMsg) (κ : ℕ) (b : Bool) :=
  execSystem (ucProtoComp fcom.toProtocol κ {0}) (S₀ κ) (pushCorruptCommitterEnv S₁ b κ)

private theorem commStep_proj_eq
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State) (sP : CommitmentState)
    (sE : CommEnvState (S₁ κ {1}).State) (ho : ts.output = none)
    (hbef : commEnvBeforeOpen sE = true)
    (hntrig : ∀ st₁ rd, sE = .afterRecQuery st₁ rd →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)) :
    (step (commSys S₁ S₀ κ false) ts ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map
      (commStepProj S₁ S₀ κ false) =
    (step (commSys S₁ S₀ κ true) ts ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map
      (commStepProj S₁ S₀ κ true) := by
  cases htok : ts.token with
  | env d =>
    have hmap b (h : (pushCorruptCommitterEnv S₁ b κ).handle d sE =
        (pushCorruptCommitterEnv S₁ false κ).handle d sE) :
        (step (commSys S₁ S₀ κ b) ts ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval.map
          (commStepProj S₁ S₀ κ b) =
        ((pushCorruptCommitterEnv S₁ false κ).handle d sE).eval.map fun x =>
          (SchedulerState.stepEnv (pushWiring _ _ _ _ _ _) ts x.1, x.2, sA, sP) := by
      unfold step
      rw [ho, htok]
      refine (congrArg (PMF.map (commStepProj S₁ S₀ κ b))
        ((congrArg (fun p => ProbComp.eval (p >>= _)) h).trans (ProbComp.eval_bind _ _))).trans
        ((PMF.map_bind _ _ _).trans ?_)
      simp only [ProbComp.eval_pure, PMF.pure_map, commStepProj]
      rfl
    exact (hmap false rfl).trans (hmap true (pushCommEnv_beforeOpen_spec S₁ κ d sE hbef
      fun st₁ rd hs hd => hntrig st₁ rd hs (htok.trans (congrArg ActiveToken.env hd))).1.symm).symm
  | node i _ =>
    by_cases hh : i ∈ ts.halted
    · simp only [step, ho, htok, hh, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, commStepProj]
      rfl
    · simp only [step, ho, htok, hh, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      exact congrArg _ (funext fun ⟨_, _⟩ => by
        rw [ProbComp.eval_pure, PMF.pure_map, ProbComp.eval_pure, PMF.pure_map]
        rfl)

private theorem pushCommitter_beforeOpen_step
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) {ts ts' : SchedulerState _ _} {st st' : SystemState (commSys S₁ S₀ κ false)}
    (ho : ts.output = none) (hbef : commEnvBeforeOpen st.env = true)
    (hntrig : ∀ st₁ recDel₁, st.env = .afterRecQuery st₁ recDel₁ →
      ts.token ≠ .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩))
    (hst : (ts', st') ∈ (step _ ts st).eval.support) :
    (ts'.output = none ∧ commEnvBeforeOpen st'.env = true ∧
      FcomReceiptLocked ts' (st'.node .proto)) ∨ ts'.output = some false := by
  rw [step, ho] at hst
  cases htok : ts.token with
  | env d =>
    rw [htok] at hst
    supp_cases hst with ⟨⟨o, e'⟩, hhand, rfl, rfl⟩
    rcases (pushCommEnv_beforeOpen_spec S₁ κ d st.env hbef fun st₁ rd hs hd =>
      hntrig st₁ rd hs (htok.trans (congrArg ActiveToken.env hd))).2 o e' hhand with
      ⟨p, _, rfl, hbef'⟩ | rfl
    · exact Or.inl ⟨by cases p <;> simp [SchedulerState.stepEnv, ho], hbef',
        by cases p <;> simp [FcomReceiptLocked, SchedulerState.stepEnv, commSys, execSystem,
          pushWiring, ActiveToken.ofDest]⟩
    · exact Or.inr (by simp [SchedulerState.stepEnv])
  | node i inp =>
    rw [htok] at hst
    by_cases hh : i ∈ ts.halted
    · simp only [hh, ↓reduceIte, ProbComp.eval_pure] at hst
      supp_cases hst
      exact Or.inl ⟨rfl, hbef, by simp [FcomReceiptLocked]⟩
    · simp only [hh, ↓reduceIte] at hst
      supp_cases hst with ⟨⟨o, _⟩, hhand, rfl, rfl⟩
      refine Or.inl ⟨by cases o <;> exact ho, hbef, ?_⟩
      cases i with
      | adv => cases o with
        | emit p _ => cases p <;> simp [FcomReceiptLocked, SchedulerState.stepNode, commSys,
            execSystem, pushWiring, ActiveToken.ofDest]
        | yield | halt => simp [FcomReceiptLocked, SchedulerState.stepNode]
      | proto =>
        rcases inp with ⟨_ | _, q⟩ <;>
          (dsimp only [commSys, execSystem, ucProtoComp] at hhand
           supp_cases hhand with ⟨x, hx, rfl, _⟩)
        · exact fun h => SystemState.updateNode_node_self st PushRole.proto _ ▸
            fcom_receipt_implies_active κ (st.node .proto) q.1 q.2 x hx (by
              simpa [SchedulerState.stepNode, commSys, execSystem, pushWiring,
                ActiveToken.ofDest] using h)
        · simp [FcomReceiptLocked, SchedulerState.stepNode, commSys, execSystem,
            pushWiring, ActiveToken.ofDest]

private theorem succProb_pushCommitter_add_le_one_aux
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) :
    ∀ (fuel : ℕ) (ts : SchedulerState _ _) (sA : (S₀ κ).State) (sP : CommitmentState)
      (sE : CommEnvState (S₁ κ {1}).State),
      ts.output = none → commEnvBeforeOpen sE = true → FcomReceiptLocked ts sP →
      Game.succProbability (((runFrom (commSys S₁ S₀ κ false) fuel ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map fun x => x.1.output.getD false) +
      Game.succProbability (((runFrom (commSys S₁ S₀ κ true) fuel ts
        ⟨sE, fun i => PushRole.casesOn i sA sP⟩).eval).map fun x => x.1.output.getD false) ≤ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ts _ _ _ ho _ _
    simp [runFrom_zero, ho, PMF.pure_map, Game.succProbability_pure_false]
  | succ fuel ih =>
    intro ts sA sP sE ho hbef hlock
    by_cases htrig : ∃ st₁ recDel₁, sE = .afterRecQuery st₁ recDel₁ ∧
        ts.token = .env (.deliver ⟨PushEnvIn.partyReply, some .receipt⟩)
    · obtain ⟨st₁, recDel₁, rfl, htok⟩ := htrig
      obtain ⟨bStar, phase, rfl⟩ := hlock htok
      cases bStar
      · rw [commTrigger_zero S₁ S₀ true false (by decide) κ fuel ts sA phase st₁ recDel₁ ho htok,
          add_zero]
        exact Game.succProbability_le_one _
      · rw [commTrigger_zero S₁ S₀ false true (by decide) κ fuel ts sA phase st₁ recDel₁ ho htok,
          zero_add]
        exact Game.succProbability_le_one _
    · rw [runFrom_succ_commProj S₁ S₀ κ fuel ts sA sP sE false,
        runFrom_succ_commProj S₁ S₀ κ fuel ts sA sP sE true,
        ← commStep_proj_eq S₁ S₀ κ ts sA sP sE ho hbef fun st₁ rd hs ht =>
          htrig ⟨st₁, rd, hs, ht⟩]
      refine Game.succProbability_bind_add_le_of_support _ _ _ fun ⟨ts', e', a', p'⟩ hmem => ?_
      obtain ⟨⟨ts₁, st₁⟩, hst, hproj⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      obtain ⟨rfl, rfl, rfl, rfl⟩ : ts₁ = ts' ∧ st₁.env = e' ∧ st₁.node .adv = a' ∧
          st₁.node .proto = p' := by simpa [commStepProj] using hproj
      rcases pushCommitter_beforeOpen_step S₁ S₀ κ ho hbef
        (fun st₁ rd hs ht => htrig ⟨st₁, rd, hs, ht⟩) hst with ⟨h0, hbef', hlock'⟩ | hfalse
      · exact ih ts₁ _ _ _ h0 hbef' hlock'
      · rw [runFrom_of_output_isSome _ fuel (by simp [hfalse]),
          runFrom_of_output_isSome _ fuel (by simp [hfalse])]
        simp [hfalse, PMF.pure_map, Game.succProbability_pure_false]

/-- **Ideal-world binding in native `UC.TypedPush`:** for *every* native push adversary `S₀`
(with no call, cascade, or halting restriction) and *every* scheduler fuel `fuel`, the ideal
success probabilities of `pushCorruptCommitterEnv S₁ false` and `pushCorruptCommitterEnv S₁ true`
against `fcom` sum to at most `1`. -/
theorem succProbability_pushExec_fcom_pushCorruptCommitterEnv_add_le_one
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (S₀ : PushCommitmentSim CommitMsg OpenMsg)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
      (pushCorruptCommitterEnv S₁ false) κ z fuel).eval +
    Game.succProbability (pushExec (ucPushProtocol fcom.toProtocol {0}) S₀
      (pushCorruptCommitterEnv S₁ true) κ z fuel).eval ≤ 1 := by
  rw [eval_pushExec_ucPush_eq_bind, eval_pushExec_ucPush_eq_bind]
  simp only [pushCorruptCommitterEnv, fcom, fcomVal, IdealFunctionality.toProtocol,
    ProbComp.eval_pure, PMF.pure_bind]
  exact Game.succProbability_bind_add_le_of_support (S₀ κ).init.eval _ _ fun sA _ =>
    succProb_pushCommitter_add_le_one_aux S₁ S₀ κ fuel (SchedulerState.initial z) sA .idle .start
      rfl rfl (fun h => by simp [SchedulerState.initial] at h)

end IdealBinding

end Cslib.Crypto.Protocols.UC.TypedPush
