/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentDefs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentStep
import CslibFrontier.Probability.PMF.Bind

/-!
# Execution Laws for Native Push Commitment Impossibility

This module proves the exact real, ideal, and man-in-the-middle equivocation execution laws in
`pushExec` for the native four-emission environments `pushCorruptReceiverEnv` (`C = {1}`) and
`pushCorruptCommitterEnv` (`C = {0}`) defined in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentDefs.lean`.

It is consumed by `CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/Commitment.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_real_pushCorruptReceiverEnv`: real execution
  with `C = {1}` and `pushDummyAdversary` equals `scheme.acceptGame κ b`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_fcom_pushCorruptReceiverEnv`: ideal execution
  with `fcom`, `C = {1}`, and any cascade-bounded native push simulator `S₁` equals the pull-model
  execution with `pullOfPushSim S₁ t₁`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom`:
  man-in-the-middle equivocation identity between the corrupted-committer real execution (`C = {0}`)
  and the corrupted-receiver ideal execution (`C = {1}`) with native push simulator `S₁`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

section ExecutionLaws

variable {CommitMsg OpenMsg : Type}

private abbrev plainDummyAdv (CommitMsg OpenMsg : Type) :=
  pushDummyAdversary
    (UC.RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
    (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))

private theorem ucProtoComp_handle_commit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) (κ : ℕ) :
    (ucProtoComp scheme.toProtocol κ {1}).handle ⟨.partyQuery, (0, .commit b)⟩
      (.idle, .waiting) =
    scheme.commit κ b >>= fun co =>
      pure (.emit .partyReply none, (.committed co.1 co.2, .waiting)) := by
  simp only [ucProtoComp, UC.corruptRouter_handle_inl_of_notMem _ _
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    PlainCommitmentScheme.toProtocol, StateT.run,
    (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))), ↓reduceIte]
  change (Machine.closeProgram
    (ProbOracleComp.sample (scheme.commit κ b) >>= fun co =>
      pure (none, CommitterState.committed co.1 co.2, ReceiverState.waiting)) >>=
    fun y : Option CommitmentOutput ×
        (CommitterState CommitMsg OpenMsg × ReceiverState CommitMsg) =>
      pure (PushOutcome.emit
        (sig := ucProtoSig 2 CommitmentInput CommitmentOutput
          (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg))
        PushProtoOut.partyReply y.1, y.2)) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    bind_assoc, pure_bind]

private theorem ucProtoComp_handle_deliverOpen [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (cs : CommitterState CommitMsg OpenMsg) (c : CommitMsg) (o : OpenMsg)
    (sP : (scheme.toProtocol κ {0}).State) (hP : sP = (cs, .committed c)) :
    (ucProtoComp scheme.toProtocol κ {0}).handle ⟨.netQuery, .inr (.deliverOpen o)⟩ sP =
    scheme.verify κ c o >>= fun res =>
      pure (.emit .netReply (.inr .ack), (cs, .finished res)) := by
  rw [ucProtoComp_handle_net_inr]
  subst hP
  change (fun y => (PushOutcome.emit
      (sig := ucProtoSig 2 CommitmentInput CommitmentOutput
        (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg))
      PushProtoOut.netReply (Sum.inr y.1), y.2)) <$>
    Machine.closeProgram (ProbOracleComp.sample (scheme.verify κ c o) >>= fun res =>
      pure (PlainNetR.ack, (cs, ReceiverState.finished res))) = _
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_bind, map_pure]

/-- In the real execution with `C = {1}` and `pushDummyAdversary`, `pushCorruptReceiverEnv scheme b`
evaluates to `scheme.acceptGame κ b` for every fuel at least `pushExecFuel 4 0`. -/
theorem eval_pushExec_real_pushCorruptReceiverEnv [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (b : Bool) (κ : ℕ) (z : List Bool)
    {fuel : ℕ} (hfuel : pushExecFuel 4 0 ≤ fuel) :
    (pushExec (ucPushProtocol scheme.toProtocol {1}) (pushDummyAdversary _ _)
      (pushCorruptReceiverEnv scheme b) κ z fuel).eval = scheme.acceptGame κ b := by
  obtain ⟨d, rfl⟩ : ∃ d, fuel = d + 13 := ⟨fuel - 13, by
    simp only [pushExecFuel, reactiveGlobalFuel] at hfuel
    omega⟩
  let A := plainDummyAdv CommitMsg OpenMsg κ
  let Z := pushCorruptReceiverEnv scheme b κ
  rw [eval_pushExec_pure_init scheme.toProtocol (plainDummyAdv CommitMsg OpenMsg) {1}
      (pushCorruptReceiverEnv scheme b) κ z (d + 13) .start () (.idle, .waiting) rfl rfl rfl,
    uc_stepEnv_pure scheme.toProtocol κ {1} A Z (d + 12) _ .start .afterCommit () (.idle, .waiting)
      (.start z) _ rfl rfl rfl,
    uc_stepProto_bind_eq scheme.toProtocol κ {1} A Z (d + 11) _ .afterCommit () (.idle, .waiting)
      ⟨.partyQuery, (0, .commit b)⟩
      (scheme.commit κ b >>= fun co =>
        pure (.emit .partyReply none, (.committed co.1 co.2, .waiting)))
      rfl rfl rfl (ucProtoComp_handle_commit scheme b κ),
    ProbComp.eval_bind, PMF.bind_bind]
  simp only [ProbComp.eval_pure, PMF.pure_bind, PlainCommitmentScheme.acceptGame,
    ProbComp.eval_bind]
  refine congrArg ((scheme.commit κ b).eval.bind) (funext fun co => ?_)
  rw [uc_stepEnv_pure scheme.toProtocol κ {1} A Z (d + 10) _ .afterCommit .afterReadCommit ()
      (.committed co.1 co.2, .waiting) (.deliver ⟨.partyReply, none⟩) _ rfl rfl rfl]
  refine uc_stepDummyAdv_pure scheme.toProtocol κ {1} Z (d + 7) _ .afterReadCommit
    (.committed co.1 co.2, .waiting) (.committed co.1 co.2, .waiting)
    (.inr .readCommit) (.inr (.commitMsg (some co.1))) rfl rfl rfl rfl _ fun ts₁ ho₁ hh₁ ht₁ => ?_
  rw [uc_stepEnv_pure scheme.toProtocol κ {1} A Z (d + 6) ts₁ .afterReadCommit (.afterOpen co.1) ()
      (.committed co.1 co.2, .waiting) _ _ ho₁ ht₁ rfl,
    uc_stepProto_pure scheme.toProtocol κ {1} A Z (d + 5) _ (.afterOpen co.1) ()
      (.committed co.1 co.2, .waiting) (.opened co.1 co.2, .waiting)
      ⟨.partyQuery, (0, .openCom)⟩ _ (by simpa [SchedulerState.stepEnv] using ho₁) rfl
      (by simpa [SchedulerState.stepEnv] using hh₁) rfl,
    uc_stepEnv_pure scheme.toProtocol κ {1} A Z (d + 4) _ (.afterOpen co.1) (.afterReadOpen co.1) ()
      (.opened co.1 co.2, .waiting) (.deliver ⟨.partyReply, none⟩) _
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho₁) rfl rfl]
  refine uc_stepDummyAdv_pure scheme.toProtocol κ {1} Z (d + 1) _ (.afterReadOpen co.1)
    (.opened co.1 co.2, .waiting) (.opened co.1 co.2, .waiting)
    (.inr .readOpen) (.inr (.openMsg (some co.2)))
    (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho₁)
    (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using hh₁) rfl rfl _
    fun ts₂ ho₂ _ ht₂ => ?_
  rw [uc_stepEnv_bind scheme.toProtocol κ {1} A Z d ts₂ (.afterReadOpen co.1) ()
    (.opened co.1 co.2, .waiting) _ ho₂ ht₂]
  simp only [Z, pushCorruptReceiverEnv, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  exact congrArg ((scheme.verify κ co.1 co.2).eval.bind) (funext fun res =>
    uc_decide scheme.toProtocol κ {1} A Z d _ .done () (.opened co.1 co.2, .waiting) _ rfl)

private noncomputable def fcomOpenCont
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (c : CommitMsg) (sA₁ : (S₁ κ).State) (rd : Bool) : PMF Bool :=
  (Machine.closeProgram ((UC.corruptRouter {1} (fcom.toProtocol κ {1})).runFrom
    (UC.liftNet (pullOfPushAdvLoop? (S₁ κ) (t₁ κ + 2) ⟨.advQuery, .inr .readOpen⟩ sA₁))
    (.opened b rd))).eval.bind fun ((o₂, _), _) => match o₂ with
      | some (.inr (.openMsg (some o))) =>
        (scheme.verify κ c o).eval.map fun res => decide (res = some b)
      | _ => PMF.pure false

private theorem eval_pushExec_fcom_open_phase
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) {InvA : ℕ → (S₁ κ).State → Prop}
    (hStepA : CascadeStep (S₁ κ) (pushAdvCascadeSpec _ _ _ _) (t₁ κ) InvA)
    (c : CommitMsg) (sA₁ : (S₁ κ).State) (recDel₁ : Bool) (f : ℕ)
    (hf : 2 * (t₁ κ) + 8 ≤ f) (ts₁ : SchedulerState _ _)
    (ho : ts₁.output = none) (hh : ts₁.halted = ∅)
    (ht : ts₁.token = .env (.deliver ⟨PushEnvIn.advReply, Sum.inr (.commitMsg (some c))⟩))
    (hI : InvA (t₁ κ) sA₁) :
    ((runFrom (execSystem (ucProtoComp fcom.toProtocol κ {1}) (S₁ κ)
      (pushCorruptReceiverEnv scheme b κ)) f ts₁
      (ucState fcom.toProtocol κ {1} (S₁ κ) (pushCorruptReceiverEnv scheme b κ)
        .afterReadCommit sA₁ (.committed b recDel₁))).eval).map
      (fun x => x.1.output.getD false) =
    fcomOpenCont scheme S₁ t₁ b κ c sA₁ recDel₁ := by
  let π := fcom.toProtocol
  let A := S₁ κ
  let Z := pushCorruptReceiverEnv scheme b κ
  obtain ⟨f₁, rfl⟩ : ∃ f₁, f = f₁ + 3 := ⟨f - 3, by omega⟩
  rw [uc_stepEnv_pure π κ {1} A Z (f₁ + 2) ts₁ .afterReadCommit (.afterOpen c) sA₁
      (.committed b recDel₁) _ _ ho ht rfl,
    uc_stepProto_pure π κ {1} A Z (f₁ + 1) _ (.afterOpen c) sA₁ (.committed b recDel₁)
      (.opened b recDel₁) ⟨.partyQuery, (0, .openCom)⟩ _
      (by simpa [SchedulerState.stepEnv] using ho) rfl
      (by simpa [SchedulerState.stepEnv] using hh) rfl,
    uc_stepEnv_pure π κ {1} A Z f₁ _ (.afterOpen c) (.afterReadOpen c) sA₁
      (.opened b recDel₁) (.deliver ⟨.partyReply, none⟩) _
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho) rfl rfl]
  refine (eval_runFrom_adv_query_eq_loop π κ {1} A Z (fun e => ⟨.done, by cases e <;> rfl⟩)
    hStepA (fun _ => True) (fun _ _ _ _ _ => trivial) 1 (.afterReadOpen c)
    (fun (r, _, _) => match r with
      | .inr (.openMsg (some o)) => (scheme.verify κ c o).eval.map fun res => decide (res = some b)
      | _ => PMF.pure false)
    (fun r sA' sP' f' _ _ hf' ts' ho' _ ht' => by
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      rw [uc_stepEnv_bind π κ {1} A Z f'' ts' (.afterReadOpen c) sA' sP' _ ho' ht']
      rcases r with _ | ⟨_ | (_ | o) | _⟩ <;>
        (simp only [Z, pushCorruptReceiverEnv, ProbComp.eval_bind, PMF.bind_bind,
           ProbComp.eval_pure, PMF.pure_bind]
         try exact uc_decide π κ {1} A Z f'' _ .done sA' sP' false rfl)
      exact PMF.bind_congr_on_support _ _ _ fun res _ =>
        uc_decide π κ {1} A Z f'' _ .done sA' sP' _ rfl)
    (.inr .readOpen) sA₁ (.opened b recDel₁) f₁ _ hI trivial
    (by simpa [SchedulerState.stepEnv, SchedulerState.stepNode] using ho)
    (by simpa [SchedulerState.stepEnv, SchedulerState.stepNode] using hh) rfl (by omega)).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₂, _⟩, _⟩ _ => ?_
  rcases o₂ with _ | (_ | ⟨_ | (_ | o) | _⟩) <;> rfl

private theorem runFrom_map_bind {ι : Type} {E : OracleSpec ι} {α β γ : Type}
    (M : Machine OracleSpec.empty E) (f : α → β) (p : ProbOracleComp E α) (s : M.State)
    (g : β × M.State → PMF γ) :
    (Machine.closeProgram (M.runFrom (f <$> p) s)).eval.bind g =
      (Machine.closeProgram (M.runFrom p s)).eval.bind (fun x => g (f x.1, x.2)) := by
  have hm := congrArg (fun q => (Machine.closeProgram q).eval) (Machine.runFrom_map M f p s)
  refine (congrFun (congrArg PMF.bind hm) g).trans ?_
  rw [Machine.closeProgram_map, ProbComp.eval_map]
  change ((Machine.closeProgram (M.runFrom p s)).eval.bind (PMF.pure ∘ Prod.map f id)).bind g = _
  rw [PMF.bind_bind]
  simp only [Function.comp_def, PMF.pure_bind, Prod.map, id_eq]

private theorem fcom_committed_step_preserves (b : Bool) (κ : ℕ)
    (nq : UC.RoutedNetQ 2 CommitmentInput CommitmentBackdoor) (s : CommitmentState)
    (x : UC.RoutedNetR CommitmentOutput (Option CommitmentOutput) × CommitmentState)
    (hs : ∃ rd, s = .committed b rd)
    (hx : x ∈ (Machine.closeProgram
      (((UC.corruptRouter {1} (fcom.toProtocol κ {1})).handle (.inr nq)).run s)).eval.support) :
    ∃ rd', x.2 = .committed b rd' := by
  obtain ⟨rd, rfl⟩ := hs
  rw [handle_corruptRouter_fcom_committed] at hx
  dsimp only [fcomCommittedView, StateT.run] at hx
  simp only [map_pure, Machine.closeProgram_pure, ProbComp.eval_pure] at hx
  have hx' : x = Prod.map _root_.id (ValComState.committed b) (fcomCommittedStep nq rd) :=
    (PMF.mem_support_pure_iff _ _).mp hx
  subst hx'
  exact ⟨_, rfl⟩

/-- **Ideal corrupted-receiver bridge:** for any native push simulator `S₁` with cascade budget
`t₁ κ` and any `fuel ≥ pushExecFuel 4 (t₁ κ)`, running `pushCorruptReceiverEnv scheme b` against
`fcom` with `S₁` has the exact same distribution as pull-model `UC.exec` against `fcom` with
`pullOfPushSim S₁ t₁`. -/
theorem eval_pushExec_fcom_pushCorruptReceiverEnv
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) {fuel : ℕ}
    (hC : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hfuel : pushExecFuel 4 (t₁ κ) ≤ fuel) :
    (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
      (pushCorruptReceiverEnv scheme b) κ z fuel).eval =
      (UC.exec fcom.toProtocol (pullOfPushSim S₁ t₁) {1}
        (corruptReceiverEnv scheme b) κ z).eval := by
  obtain ⟨InvA, hInitA, hStepA⟩ := hC
  let A := S₁ κ
  let Z := pushCorruptReceiverEnv scheme b κ
  have hf' : 4 * (t₁ κ) + 15 ≤ fuel := by
    simp only [pushExecFuel, reactiveGlobalFuel] at hfuel
    omega
  obtain ⟨f₀, rfl⟩ : ∃ f₀, fuel = f₀ + 3 := ⟨fuel - 3, by omega⟩
  rw [eval_pushExec_pure_env_proto fcom.toProtocol S₁ {1} (pushCorruptReceiverEnv scheme b)
      κ z (f₀ + 3) .start .idle rfl rfl, exec_fcom_corruptReceiverEnv_eq]
  simp only [simulatedTranscriptGame, simCommit, simOpen, pullOfPushSim, ProbComp.eval_bind,
    PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sA₀ hsA₀ => ?_
  rw [uc_stepEnv_pure fcom.toProtocol κ {1} A Z (f₀ + 2) _ .start .afterCommit sA₀ .idle (.start z)
      _ rfl rfl rfl,
    uc_stepProto_pure fcom.toProtocol κ {1} A Z (f₀ + 1) _ .afterCommit sA₀ .idle
      (.committed b false) ⟨.partyQuery, (0, .commit b)⟩ _ rfl rfl rfl rfl,
    uc_stepEnv_pure fcom.toProtocol κ {1} A Z f₀ _ .afterCommit .afterReadCommit sA₀
      (.committed b false) (.deliver ⟨.partyReply, none⟩) _ rfl rfl rfl,
    eval_runFrom_adv_query_eq_loop fcom.toProtocol κ {1} A Z (fun e => ⟨.done, by cases e <;> rfl⟩)
      hStepA (fun s => ∃ rd, s = .committed b rd) (fcom_committed_step_preserves b κ)
      (2 * (t₁ κ) + 8) .afterReadCommit
      (fun (r, sA₁, sP₁) => match r, sP₁ with
        | .inr (.commitMsg (some c)), .committed b' rd =>
          if b' = b then fcomOpenCont scheme S₁ t₁ b κ c sA₁ rd else PMF.pure false
        | _, _ => PMF.pure false)
      (fun r sA₁ sP₁ f' hI ⟨rd, hrd⟩ hf'' ts' ho' hh' ht' => by
        subst hrd
        rcases r with _ | ⟨(_ | c) | o | _⟩
        case inr.commitMsg.some =>
          simpa only [ValComState.committed, ↓reduceIte] using eval_pushExec_fcom_open_phase
            scheme S₁ t₁ b κ hStepA c sA₁ rd f' (by omega) ts' ho' hh' ht' hI
        all_goals
          obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
          rw [uc_stepEnv_pure fcom.toProtocol κ {1} A Z f'' ts' .afterReadCommit .done sA₁
              (.committed b rd) _ (.decide false) ho' ht' (by first | rfl | (cases o <;> rfl)),
            uc_decide fcom.toProtocol κ {1} A Z f'' _ .done sA₁ (.committed b rd) false rfl])
      (.inr .readCommit) sA₀ (.committed b false) f₀ _ (hInitA sA₀ hsA₀) ⟨false, rfl⟩
      rfl rfl rfl (by omega),
    runFrom_fcom_committed κ b]
  simp only [Machine.closeProgram_map, ProbComp.eval_map, StateT.run]
  let getD := fun x : Option (UC.RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg)) ×
      A.State => (x.1.getD (.inl none), x.2)
  refine (Eq.trans ?_ (runFrom_map_bind fcomCommittedView getD _ false _).symm)
  refine (PMF.bind_bind _ _ _).trans (PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₁, sA₁⟩, rd⟩ _ => ?_)
  simp only [Function.comp_def, PMF.pure_bind, Prod.map, id_eq, getD]
  rcases o₁ with _ | (_ | ⟨(_ | c) | _ | _⟩) <;> try rfl
  simp only [Option.getD_some, ValComState.committed, ↓reduceIte, fcomOpenCont, UC.liftNet,
    Machine.liftRightProgram_map, ProbComp.eval_map, ProbComp.eval_bind]
  refine (Eq.trans ?_ (PMF.bind_bind _ _ _).symm)
  simp only [Function.comp_def, PMF.pure_bind]
  refine (Eq.trans ?_ (runFrom_map_bind (UC.corruptRouter {1} (fcom.toProtocol κ {1}))
    getD _ (.opened b rd) _).symm)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨o₂, _⟩, _⟩ _ => ?_
  rcases o₂ with _ | (_ | ⟨_ | (_ | o) | _⟩) <;> try rfl
  simp only [getD, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

private theorem eval_runFrom_real_committer_open [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) (κ : ℕ)
    (c : CommitMsg) (o : OpenMsg) (d : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, Sum.inr (.deliverOpen o)⟩) :
    ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ)) (d + 7) ts
      (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv S₁ b κ) .afterDeliverOpen () (.idle, .committed c))).eval).map
      (fun x => x.1.output.getD false) =
    (scheme.verify κ c o).eval.map fun res => decide (res = some b) := by
  let π := scheme.toProtocol
  let A := plainDummyAdv CommitMsg OpenMsg κ
  let Z := pushCorruptCommitterEnv S₁ b κ
  refine uc_stepDummyAdv_bind_eq π κ {0} Z (d + 4) ts .afterDeliverOpen (.idle, .committed c)
    (.inr (.deliverOpen o)) (scheme.verify κ c o) (fun _ => .inr .ack)
    (fun res => (.idle, .finished res)) ho hh ht
    (ucProtoComp_handle_deliverOpen scheme κ .idle c o _ rfl)
    (fun res => PMF.pure (decide (res = some b))) fun res ts₁ ho₁ hh₁ ht₁ => ?_
  let outO : Option CommitmentOutput :=
    match res with | some b' => some (.opened b') | none => some .receipt
  rw [uc_stepEnv_pure π κ {0} A Z (d + 3) ts₁ .afterDeliverOpen .afterOpenQuery ()
      (.idle, .finished res) (.deliver ⟨.advReply, .inr .ack⟩) _ ho₁ ht₁ rfl,
    uc_stepProto_pure π κ {0} A Z (d + 2) _ .afterOpenQuery () (.idle, .finished res)
      (.idle, .finished res) ⟨.partyQuery, (1, .query)⟩ (.emit .partyReply outO)
      (by simpa [SchedulerState.stepEnv] using ho₁) rfl
      (by simpa [SchedulerState.stepEnv] using hh₁) (by rcases res with _ | _ <;> rfl),
    uc_stepEnv_pure π κ {0} A Z (d + 1) _ .afterOpenQuery .done () (.idle, .finished res)
      (.deliver ⟨.partyReply, outO⟩) (.decide (decide (outO = some (.opened b))))
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho₁) rfl
      (by rcases res with _ | _ <;> rfl),
    uc_decide π κ {0} A Z (d + 1) _ .done () (.idle, .finished res)
      (decide (outO = some (.opened b)))
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode])]
  rcases res with _ | (_ | _) <;> cases b <;> rfl

private theorem eval_runFrom_real_committer_commit [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PlainCommitmentSim CommitMsg OpenMsg) (b : Bool) (κ : ℕ)
    (c : CommitMsg) (st₁ : (S₁ κ {1}).State) (recDel₁ : Bool) (d : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, Sum.inr (.deliverCommit c)⟩) :
    ((runFrom (execSystem (ucProtoComp scheme.toProtocol κ {0}) (pushDummyAdversary _ _ κ)
      (pushCorruptCommitterEnv S₁ b κ)) (d + 13) ts
      (ucState scheme.toProtocol κ {0} (pushDummyAdversary _ _ κ)
        (pushCorruptCommitterEnv S₁ b κ) (.afterDeliverCommit st₁ recDel₁) ()
        (.idle, .waiting))).eval).map (fun x => x.1.output.getD false) =
    (simOpen S₁ b κ st₁ recDel₁).eval.bind fun r₂ => match r₂ with
      | .inr (.openMsg (some o)) =>
        (scheme.verify κ c o).eval.map fun res => decide (res = some b)
      | _ => PMF.pure false := by
  let π := scheme.toProtocol
  let A := plainDummyAdv CommitMsg OpenMsg κ
  let Z := pushCorruptCommitterEnv S₁ b κ
  refine uc_stepDummyAdv_pure π κ {0} Z (d + 10) ts (.afterDeliverCommit st₁ recDel₁)
    (.idle, .waiting) (.idle, .committed c) (.inr (.deliverCommit c)) (.inr .ack)
    ho hh ht rfl _ fun ts₁ ho₁ hh₁ ht₁ => ?_
  rw [uc_stepEnv_pure π κ {0} A Z (d + 9) ts₁ (.afterDeliverCommit st₁ recDel₁)
      (.afterRecQuery st₁ recDel₁) () (.idle, .committed c) _ _ ho₁ ht₁ rfl,
    uc_stepProto_pure π κ {0} A Z (d + 8) _ (.afterRecQuery st₁ recDel₁) ()
      (.idle, .committed c) (.idle, .committed c) ⟨.partyQuery, (1, .query)⟩ _
      (by simpa [SchedulerState.stepEnv] using ho₁) rfl
      (by simpa [SchedulerState.stepEnv] using hh₁) rfl,
    uc_stepEnv_bind π κ {0} A Z (d + 7) _ (.afterRecQuery st₁ recDel₁) ()
      (.idle, .committed c) (.deliver ⟨.partyReply, some .receipt⟩)
      (by simpa [SchedulerState.stepNode, SchedulerState.stepEnv] using ho₁) rfl]
  dsimp only [Z, pushCorruptCommitterEnv]
  rw [ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r₂ _ => ?_
  rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.openMsg.some =>
    exact eval_runFrom_real_committer_open scheme S₁ b κ c o d _
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode, ho₁])
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode, hh₁]) rfl
  all_goals
    exact uc_decide π κ {0} A Z (d + 7) _ .done () (.idle, .committed c) false
      (by simp [SchedulerState.stepEnv, SchedulerState.stepNode])

/-- In the real execution with `C = {0}` and `pushDummyAdversary`, running
`pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b` agrees identically with running
`pushCorruptReceiverEnv scheme b` against `fcom` and native push simulator `S₁`. -/
theorem eval_pushExec_real_pushCorruptCommitterEnv_eq_fcom
    [DecidableEq CommitMsg] [DecidableEq OpenMsg]
    (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (S₁ : PushCommitmentSim CommitMsg OpenMsg) (t₁ : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z₁ z₂ : List Bool) {fuel₁ fuel₂ : ℕ}
    (hC : (S₁ κ).CascadeBounded (pushAdvCascadeSpec _ _ _ _) (t₁ κ))
    (hf₁ : pushExecFuel 4 0 ≤ fuel₁) (hf₂ : pushExecFuel 4 (t₁ κ) ≤ fuel₂) :
    (pushExec (ucPushProtocol scheme.toProtocol {0}) (pushDummyAdversary _ _)
      (pushCorruptCommitterEnv (pullOfPushSim S₁ t₁) b) κ z₁ fuel₁).eval =
      (pushExec (ucPushProtocol fcom.toProtocol {1}) S₁
        (pushCorruptReceiverEnv scheme b) κ z₂ fuel₂).eval := by
  let π := scheme.toProtocol
  let S₁' := pullOfPushSim S₁ t₁
  let A := plainDummyAdv CommitMsg OpenMsg κ
  let Z := pushCorruptCommitterEnv S₁' b κ
  rw [eval_pushExec_fcom_pushCorruptReceiverEnv scheme S₁ t₁ b κ z₂ hC hf₂,
    exec_fcom_corruptReceiverEnv_eq,
    eval_pushExec_pure_init π (plainDummyAdv CommitMsg OpenMsg) {0} (pushCorruptCommitterEnv S₁' b)
      κ z₁ fuel₁ .start () (.idle, .waiting) rfl rfl rfl]
  simp only [simulatedTranscriptGame]
  obtain ⟨d, hd⟩ : ∃ d, fuel₁ = d + 14 := ⟨fuel₁ - 14, by
    simp only [pushExecFuel, reactiveGlobalFuel] at hf₁
    omega⟩
  rw [hd, show d + 14 = (d + 13) + 1 from rfl,
    uc_stepEnv_bind π κ {0} A Z (d + 13) _ .start () (.idle, .waiting) (.start z₁) rfl rfl]
  dsimp only [Z, pushCorruptCommitterEnv]
  rw [ProbComp.eval_bind, PMF.bind_bind]
  conv_rhs => rw [ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨r₁, st₁⟩, recDel₁⟩ _ => ?_
  rcases r₁ with _ | ⟨(_ | c) | _ | _⟩ <;> simp only [ProbComp.eval_pure, PMF.pure_bind]
  case inr.commitMsg.some =>
    refine (eval_runFrom_real_committer_commit
      scheme S₁' b κ c st₁ recDel₁ d _ rfl rfl rfl).trans ?_
    rw [ProbComp.eval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun r₂ _ => ?_
    rcases r₂ with _ | ⟨_ | (_ | o) | _⟩ <;> try exact (ProbComp.eval_pure false).symm
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  all_goals exact uc_decide π κ {0} A Z (d + 13) _ .done () (.idle, .waiting) false rfl

end ExecutionLaws

end Cslib.Crypto.Protocols.UC.TypedPush
