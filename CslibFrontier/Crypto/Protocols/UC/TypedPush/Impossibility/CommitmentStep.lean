/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Impossibility.CommitmentDefs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Generic UC Push-Execution Step Laws

This module provides reusable single-step, dummy-adversary, and cascade-loop evaluation lemmas for
`pushExec (ucPushProtocol π C)` and `runFrom (execSystem (ucProtoComp π κ C) A Z)`.

It is consumed by
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentLaws.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/Impossibility/CommitmentBinding.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucState`: bundled three-role `SystemState` for
  `execSystem (ucProtoComp P κ C) A Z`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_pushExec_ucPush_eq_bind`: unfolds
  `pushExec (ucPushProtocol π C)` into sequential binds of the initializers followed by `runFrom`.
* `Cslib.Crypto.Protocols.UC.TypedPush.uc_stepEnv_bind`,
  `Cslib.Crypto.Protocols.UC.TypedPush.uc_stepProto_pure`,
  `Cslib.Crypto.Protocols.UC.TypedPush.uc_stepProto_bind_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.uc_stepDummyAdv_pure`,
  `Cslib.Crypto.Protocols.UC.TypedPush.uc_stepDummyAdv_bind_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.uc_decide`: single-step, three-step dummy-adversary, and
  decision lemmas for `runFrom`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_runFrom_adv_query_eq_loop`: cascade-bounded native
  adversary activation law equating `runFrom` with `pullOfPushAdvLoop?`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Probability

section StepLaws

/-- Bundled three-role `SystemState` for `execSystem (ucProtoComp P κ C) A Z`. -/
@[expose] def ucState {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State) :
    SystemState (execSystem (ucProtoComp P κ C) A Z) :=
  ⟨sE, fun i => PushRole.casesOn i sA sP⟩

private theorem updateNode_uc_adv {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (sE : Z.State) (sA sA' : A.State)
    (sP : (P κ C).State) :
    (ucState P κ C A Z sE sA sP).updateNode PushRole.adv sA' = ucState P κ C A Z sE sA' sP :=
  congrArg (SystemState.mk (S := execSystem (ucProtoComp P κ C) A Z) sE) (funext fun i => by
    cases i
    · exact SystemState.updateNode_node_self (ucState P κ C A Z sE sA sP) PushRole.adv sA'
    · exact SystemState.updateNode_node_ne (ucState P κ C A Z sE sA sP)
        (by decide : PushRole.proto ≠ PushRole.adv) sA')

private theorem updateNode_uc_proto {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (sE : Z.State) (sA : A.State)
    (sP sP' : (P κ C).State) :
    (ucState P κ C A Z sE sA sP).updateNode PushRole.proto sP' = ucState P κ C A Z sE sA sP' :=
  congrArg (SystemState.mk (S := execSystem (ucProtoComp P κ C) A Z) sE) (funext fun i => by
    cases i
    · exact SystemState.updateNode_node_ne (ucState P κ C A Z sE sA sP)
        (by decide : PushRole.adv ≠ PushRole.proto) sP'
    · exact SystemState.updateNode_node_self (ucState P κ C A Z sE sA sP) PushRole.proto sP')

/-- Step `runFrom` across a pure environment transition. -/
theorem uc_stepEnv_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE sE' : Z.State) (sA : A.State) (sP : (P κ C).State) (d : EnvDelivery _) (out : EnvOutcome _)
    (ho : ts.output = none) (ht : ts.token = .env d) (hh : Z.handle d sE = pure (out, sE')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepEnv (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) ts out)
        (ucState P κ C A Z sE' sA sP) :=
  runFrom_succ_env_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht hh

/-- Unfold one probabilistic environment transition in `runFrom` as a `PMF.bind`. -/
theorem uc_stepEnv_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State) (d : EnvDelivery _)
    (ho : ts.output = none) (ht : ts.token = .env d) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (Z.handle d sE).eval.bind fun (out, sE') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepEnv (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) ts out)
        (ucState P κ C A Z sE' sA sP)).eval).map fun x => x.1.output.getD false := by
  rw [runFrom_succ_env (execSystem (ucProtoComp P κ C) A Z) f ho ht, ProbComp.eval_bind,
    PMF.map_bind]
  rfl

/-- Step `runFrom` across a pure adversary transition. -/
private theorem uc_stepAdv_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA sA' : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR)) (out : PushOutcome _)
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅)
    (hstep : A.handle inp sA = pure (out, sA')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts out)
        (ucState P κ C A Z sE sA' sP) := by
  have hs : ((execSystem (ucProtoComp P κ C) A Z).comp PushRole.adv).handle inp
      ((ucState P κ C A Z sE sA sP).node PushRole.adv) = pure (out, sA') := hstep
  rw [runFrom_succ_node_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]) hs]
  exact congrArg (runFrom (execSystem (ucProtoComp P κ C) A Z) f _)
    (updateNode_uc_adv P κ C A Z sE sA sA' sP)

/-- Unfold one probabilistic adversary transition in `runFrom` as a `PMF.bind`. -/
private theorem uc_stepAdv_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (A.handle inp sA).eval.bind fun (out, sA') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .adv ts out)
        (ucState P κ C A Z sE sA' sP)).eval).map fun x => x.1.output.getD false := by
  rw [runFrom_succ_node (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]),
    ProbComp.eval_bind, PMF.map_bind]
  exact congrArg _ (funext fun ⟨_, sA'⟩ =>
    congrArg (fun st => ((runFrom (execSystem (ucProtoComp P κ C) A Z) f _ st).eval).map _)
      (updateNode_uc_adv P κ C A Z sE sA sA' sP))

/-- Step `runFrom` across a pure protocol transition. -/
theorem uc_stepProto_pure {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (f : ℕ) (ts : SchedulerState _ _)
    (sE : Z.State) (sA : A.State) (sP sP' : (P κ C).State)
    (inp : PortInput (ucProtoSig n In Out NetQ NetR)) (out : PushOutcome _)
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (hstep : (ucProtoComp P κ C).handle inp sP = pure (out, sP')) :
    runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts (ucState P κ C A Z sE sA sP) =
      runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto ts out)
        (ucState P κ C A Z sE sA sP') := by
  have hs : ((execSystem (ucProtoComp P κ C) A Z).comp PushRole.proto).handle inp
      ((ucState P κ C A Z sE sA sP).node PushRole.proto) = pure (out, sP') := hstep
  rw [runFrom_succ_node_of_pure (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]) hs]
  exact congrArg (runFrom (execSystem (ucProtoComp P κ C) A Z) f _)
    (updateNode_uc_proto P κ C A Z sE sA sP sP')

/-- Unfold one probabilistic protocol transition in `runFrom` against a rewritten `rhs`. -/
theorem uc_stepProto_bind_eq {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (inp : PortInput (ucProtoSig n In Out NetQ NetR))
    (rhs : ProbComp (PushOutcome (ucProtoSig n In Out NetQ NetR) × (P κ C).State))
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (hstep : (ucProtoComp P κ C).handle inp sP = rhs) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f + 1) ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    rhs.eval.bind fun (out, sP') =>
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f
        (SchedulerState.stepNode (pushWiring (Fin n × In) (Option Out) AdvQ AdvR
          (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) .proto ts out)
        (ucState P κ C A Z sE sA sP')).eval).map fun x => x.1.output.getD false := by
  rw [← hstep, runFrom_succ_node (execSystem (ucProtoComp P κ C) A Z) f ho ht (by simp [hh]),
    ProbComp.eval_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨out, sP'⟩ => ?_)
  exact congrArg (fun st => ((runFrom (execSystem (ucProtoComp P κ C) A Z) f _ st).eval).map _)
    (updateNode_uc_proto P κ C A Z sE sA sP sP')

/-- Collapse `runFrom` to `PMF.pure bit` once `ts.output = some bit`. -/
theorem uc_decide {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sA : A.State) (sP : (P κ C).State)
    (bit : Bool) (ho : ts.output = some bit) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) = PMF.pure bit := by
  rw [runFrom_of_output_isSome _ f (by simp [ho]), ProbComp.eval_pure, PMF.pure_map]
  simp [ho]

/-- Step three activations through `pushDummyAdversary`, a probabilistic `ucProtoComp` network
query handler, and back through `pushDummyAdversary` to the environment. -/
theorem uc_stepDummyAdv_bind_eq {n : ℕ} {In Out NetQ NetR α : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (Z : EnvComponent (ucEnvSig n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sP : (P κ C).State)
    (q : UC.RoutedNetQ n In NetQ) (comp : ProbComp α)
    (nr : α → UC.RoutedNetR Out NetR) (sP' : α → (P κ C).State)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, q⟩)
    (hstep : (ucProtoComp P κ C).handle ⟨.netQuery, q⟩ sP =
      comp >>= fun y => pure (.emit .netReply (nr y), sP' y))
    (cont : α → PMF Bool)
    (hcont : ∀ y ts', ts'.output = none → ts'.halted = ∅ →
      ts'.token = .env (.deliver ⟨PushEnvIn.advReply, nr y⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) (pushDummyAdversary _ _ κ) Z) f ts'
        (ucState P κ C (pushDummyAdversary _ _ κ) Z sE () (sP' y))).eval).map
          (fun x => x.1.output.getD false) = cont y) :
    ((runFrom (execSystem (ucProtoComp P κ C) (pushDummyAdversary _ _ κ) Z) (f + 3) ts
      (ucState P κ C (pushDummyAdversary _ _ κ) Z sE () sP)).eval).map
        (fun x => x.1.output.getD false) =
      comp.eval.bind cont := by
  rw [show f + 3 = (f + 2) + 1 from rfl,
    uc_stepAdv_pure P κ C (pushDummyAdversary _ _ κ) Z (f + 2) ts sE () () sP
      ⟨.advQuery, q⟩ (.emit .netQuery q) ho ht hh rfl,
    show f + 2 = (f + 1) + 1 from rfl,
    uc_stepProto_bind_eq P κ C (pushDummyAdversary _ _ κ) Z (f + 1) _ sE () sP
      ⟨.netQuery, q⟩ _ (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) hstep,
    ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg comp.eval.bind (funext fun y => ?_)
  dsimp only
  rw [ProbComp.eval_pure, PMF.pure_bind]
  dsimp only
  rw [uc_stepAdv_pure P κ C (pushDummyAdversary _ _ κ) Z f _ sE () () (sP' y)
      ⟨.netReply, nr y⟩ (.emit .advReply (nr y))
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) rfl]
  exact hcont y _ (by simpa [SchedulerState.stepNode] using ho)
    (by simpa [SchedulerState.stepNode] using hh) rfl

/-- Step three activations through `pushDummyAdversary`, a pure `ucProtoComp` network query
handler, and back through `pushDummyAdversary` to the environment. -/
theorem uc_stepDummyAdv_pure {n : ℕ} {In Out NetQ NetR : Type}
    (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (Z : EnvComponent (ucEnvSig n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)))
    (f : ℕ) (ts : SchedulerState _ _) (sE : Z.State) (sP sP' : (P κ C).State)
    (q : UC.RoutedNetQ n In NetQ) (nr : UC.RoutedNetR Out NetR)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, q⟩)
    (hstep : (ucProtoComp P κ C).handle ⟨.netQuery, q⟩ sP = pure (.emit .netReply nr, sP'))
    (rhs : PMF Bool)
    (hrhs : ∀ ts', ts'.output = none → ts'.halted = ∅ →
      ts'.token = .env (.deliver ⟨PushEnvIn.advReply, nr⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) (pushDummyAdversary _ _ κ) Z) f ts'
        (ucState P κ C (pushDummyAdversary _ _ κ) Z sE () sP')).eval).map
          (fun x => x.1.output.getD false) = rhs) :
    ((runFrom (execSystem (ucProtoComp P κ C) (pushDummyAdversary _ _ κ) Z) (f + 3) ts
      (ucState P κ C (pushDummyAdversary _ _ κ) Z sE () sP)).eval).map
        (fun x => x.1.output.getD false) = rhs := by
  rw [uc_stepDummyAdv_bind_eq P κ C Z f ts sE sP q (pure ()) (fun _ => nr) (fun _ => sP')
    ho hh ht (by simpa using hstep) (fun _ => rhs) (fun _ => hrhs), ProbComp.eval_pure,
    PMF.pure_bind]

/-- Unfold `pushExec (ucPushProtocol π C)` into sequential binds of the initializers followed by
`runFrom`. -/
theorem eval_pushExec_ucPush_eq_bind {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      (Z κ).init.eval.bind fun sE => (A κ).init.eval.bind fun sA =>
        (π κ C).init.eval.bind fun sP =>
          ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
            (SchedulerState.initial z) (ucState π κ C (A κ) (Z κ) sE sA sP)).eval).map
              fun x => x.1.output.getD false := by
  simp only [pushExec, ucPushProtocol, eval_exec, eval_run, eval_initSystem_execSystem, pmf_norm]
  rfl

/-- Simplify `eval_pushExec_ucPush_eq_bind` when environment, adversary, and protocol have pure
initializers. -/
theorem eval_pushExec_pure_init {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (sE : (Z κ).State) (sA : (A κ).State) (sP : (π κ C).State)
    (hE : (Z κ).init = pure sE) (hA : (A κ).init = pure sA) (hP : (π κ C).init = pure sP) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
        (SchedulerState.initial z) (ucState π κ C (A κ) (Z κ) sE sA sP)).eval).map
          fun x => x.1.output.getD false := by
  rw [eval_pushExec_ucPush_eq_bind, hE, hA, hP]
  simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Simplify `eval_pushExec_ucPush_eq_bind` when the environment and protocol have pure
initializers. -/
theorem eval_pushExec_pure_env_proto {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : PushAdversary AdvQ AdvR
      (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ)
    (sE : (Z κ).State) (sP : (π κ C).State)
    (hE : (Z κ).init = pure sE) (hP : (π κ C).init = pure sP) :
    (pushExec (ucPushProtocol π C) A Z κ z fuel).eval =
      (A κ).init.eval.bind fun sA =>
        ((runFrom (execSystem (ucProtoComp π κ C) (A κ) (Z κ)) fuel
          (SchedulerState.initial z) (ucState π κ C (A κ) (Z κ) sE sA sP)).eval).map
            fun x => x.1.output.getD false := by
  rw [eval_pushExec_ucPush_eq_bind, hE, hP]
  simp only [ProbComp.eval_pure, PMF.pure_bind]

end StepLaws

section CascadeLoop

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  (P : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
  (A : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
  (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
  (hresume : ∀ e, ∃ e', Z.handle .resume e = pure (.decide false, e'))
  {t : ℕ} {InvA : ℕ → A.State → Prop}
  (hStepA : CascadeStep A (pushAdvCascadeSpec AdvQ AdvR
    (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) t InvA)
  (P_st : (P κ C).State → Prop)
  (hPstep : ∀ nq s x, P_st s → x ∈ (Machine.closeProgram
    (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run s)).eval.support → P_st x.2)
  (fMin : ℕ) (sE : Z.State)
  (cont : AdvR × A.State × (P κ C).State → PMF Bool)

include hresume in
private theorem eval_runFrom_resume_false (sA : A.State) (sP : (P κ C).State)
    {f : ℕ} (hf : 1 ≤ f) (ts : SchedulerState _ _) (ho : ts.output = none)
    (ht : ts.token = .env .resume) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
      PMF.pure false := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨e', he'⟩ := hresume sE
  rw [uc_stepEnv_pure P κ C A Z f' ts sE e' sA sP .resume (.decide false) ho ht he',
    uc_decide P κ C A Z f' _ e' sA sP false rfl]

private theorem eval_runFrom_adv_netQuery_eq (k : ℕ)
    (m : UC.RoutedNetQ n In NetQ) (sA' : A.State) (sP : (P κ C).State) (f'' : ℕ)
    (ts : SchedulerState _ _) (ho : ts.output = none) (hh : ts.halted = ∅)
    (hrec : ∀ nr' sP',
      (nr', sP') ∈ (Machine.closeProgram
        (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP)).eval.support →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f''
        (SchedulerState.stepNode (pushWiring _ _ _ _ _ _) .proto
          (SchedulerState.stepNode (pushWiring _ _ _ _ _ _) .adv ts (.emit .netQuery m))
          (.emit .netReply nr'))
        (ucState P κ C A Z sE sA' sP')).eval).map (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨.netReply, nr'⟩ sA')) sP')).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) (f'' + 1)
      (SchedulerState.stepNode (pushWiring _ _ _ _ _ _) .adv ts (.emit .netQuery m))
      (ucState P κ C A Z sE sA' sP)).eval).map (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (ProbOracleComp.query
        (spec := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) m >>=
        fun nr => pullOfPushAdvLoop? A k ⟨.netReply, nr⟩ sA')) sP)).eval.bind
      fun ((o, sA''), sP'') => match o with
        | some r => cont (r, sA'', sP'') | none => PMF.pure false := by
  have hnet : (ucProtoComp P κ C).handle ⟨.netQuery, m⟩ sP =
      Machine.closeProgram (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP) >>=
        fun y => pure (.emit .netReply y.1, y.2) := by
    rw [ucProtoComp_handle_net P C κ m sP, map_eq_bind_pure_comp]
    rfl
  rw [uc_stepProto_bind_eq P κ C A Z f'' _ sE sA' sP ⟨.netQuery, m⟩ _
      (by simpa [SchedulerState.stepNode] using ho) rfl
      (by simpa [SchedulerState.stepNode] using hh) hnet]
  have hR : (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (ProbOracleComp.query
        (spec := UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) m >>=
        fun nr => pullOfPushAdvLoop? A k ⟨.netReply, nr⟩ sA')) sP)).eval.bind
      (fun ((o, sA''), sP'') => match o with
        | some r => cont (r, sA'', sP'') | none => PMF.pure false) =
    (Machine.closeProgram (((UC.corruptRouter C (P κ C)).handle (.inr m)).run sP)).eval.bind
      fun y => (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨.netReply, y.1⟩ sA')) y.2)).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false := by
    dsimp only [UC.liftNet]
    rw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.runFrom_call_bind (UC.corruptRouter C (P κ C)) (.inr m) _ sP,
      Machine.closeProgram_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine (congrFun (congrArg PMF.bind (ProbComp.eval_bind _ _)) _).trans
    ((PMF.bind_bind _ _ _).trans ((PMF.bind_congr_on_support _ _ _ fun y hsup => ?_).trans hR.symm))
  exact (PMF.pure_bind _ _).trans (hrec y.1 y.2 hsup)

include hresume hPstep in
/-- Unfold one native adversary activation `inp` in `runFrom` against `ucProtoComp P κ C` to one
step of `pullOfPushAdvLoop? A (k + 1) inp sA`, given handlers for immediate `advReply` and
recursive `netQuery` continuations. -/
private theorem eval_runFrom_adv_step (k : ℕ)
    (inp : PortInput (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (sA : A.State) (sP : (P κ C).State) (fuel : ℕ) (ts : SchedulerState _ _)
    (hP : P_st sP) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv inp) (hf : fMin + 2 * (k + 1) ≤ fuel)
    (hret : ∀ r sA' f', (.emit PushAdvOut.advReply r, sA') ∈ (A.handle inp sA).eval.support →
      fMin ≤ f' → ∀ ts', ts'.output = none → ts'.halted = ∅ →
      ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f' ts'
        (ucState P κ C A Z sE sA' sP)).eval).map (fun x => x.1.output.getD false) =
        cont (r, sA', sP))
    (hrec : ∀ nq sA' nr' sP' f'',
      (.emit PushAdvOut.netQuery nq, sA') ∈ (A.handle inp sA).eval.support →
      (nr', sP') ∈ (Machine.closeProgram
        (((UC.corruptRouter C (P κ C)).handle (.inr nq)).run sP)).eval.support →
      P_st sP' → fMin + 2 * k ≤ f'' → ∀ ts'', ts''.output = none → ts''.halted = ∅ →
      ts''.token = .node .adv ⟨PushAdvIn.netReply, nr'⟩ →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f'' ts''
        (ucState P κ C A Z sE sA' sP')).eval).map (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A k ⟨PushAdvIn.netReply, nr'⟩ sA')) sP')).eval.bind
        fun ((o, sA''), sP'') => match o with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (pullOfPushAdvLoop? A (k + 1) inp sA)) sP)).eval.bind
      fun ((o, sA'), sP') => match o with
        | some r => cont (r, sA', sP') | none => PMF.pure false := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [uc_stepAdv_bind P κ C A Z f' ts sE sA sP inp ho ht hh, pullOfPushAdvLoop?, UC.liftNet,
    Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample_bind (UC.corruptRouter C (P κ C)) _ _ sP, Machine.closeProgram_bind,
    Machine.closeProgram_sample, ProbComp.eval_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, sA'⟩ hmem => ?_
  have hpure (o : Option AdvR) : (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pure (o, sA'))) sP)).eval.bind
        (fun ((o', sA''), sP'') => match o' with
          | some r => cont (r, sA'', sP'') | none => PMF.pure false) =
      match o with | some r => cont (r, sA', sP) | none => PMF.pure false := by
    rw [UC.liftNet, Machine.liftRightProgram_pure,
      show (UC.corruptRouter C (P κ C)).runFrom (pure (o, sA')) sP = pure ((o, sA'), sP) from rfl]
    exact (congrFun (congrArg PMF.bind (show (Machine.closeProgram
      (pure ((o, sA'), sP) : ProbOracleComp OracleSpec.empty _)).eval =
        PMF.pure ((o, sA'), sP) from ProbComp.eval_pure _)) _).trans (PMF.pure_bind _ _)
  rcases out with ⟨p, m⟩ | _ | _
  · cases p
    · exact (hpure (some m)).symm ▸ hret m sA' f' hmem (by omega) _
        (by simpa [SchedulerState.stepNode] using ho) (by simpa [SchedulerState.stepNode] using hh)
        rfl
    · obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      exact eval_runFrom_adv_netQuery_eq P κ C A Z sE cont k m sA' sP f'' ts ho hh
        fun nr' sP' hsup => hrec m sA' nr' sP' f'' hmem hsup (hPstep m sP (nr', sP') hP hsup)
          (by omega) _ (by simpa [SchedulerState.stepNode] using ho)
          (by simpa [SchedulerState.stepNode] using hh) rfl
  · exact (hpure none).symm ▸ eval_runFrom_resume_false P κ C A Z hresume sE sA' sP (by omega) _
      (by simpa [SchedulerState.stepNode] using ho) rfl
  · exact (hpure none).symm ▸ eval_runFrom_resume_false P κ C A Z hresume sE sA' sP (by omega) _
      (by simpa [SchedulerState.stepNode] using ho) rfl

include hresume hStepA hPstep in
/-- Equate a `netReply` activation of a cascade-bounded native adversary `A` (with remaining
cascade budget `k`) in `runFrom` against `ucProtoComp P κ C` with running
`pullOfPushAdvLoop? A (k + 1)` inside `UC.corruptRouter C (P κ C)`. -/
private theorem eval_runFrom_adv_reply_eq_loop
    (hcont : ∀ r sA' sP' f, InvA t sA' → P_st sP' → fMin ≤ f → ∀ ts',
      ts'.output = none → ts'.halted = ∅ → ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts'
        (ucState P κ C A Z sE sA' sP')).eval).map
        (fun x => x.1.output.getD false) = cont (r, sA', sP')) :
    ∀ k (nr : UC.RoutedNetR Out NetR) (sA : A.State) (sP : (P κ C).State)
      (fuel : ℕ) (ts : SchedulerState _ _),
      InvA k sA → P_st sP → ts.output = none → ts.halted = ∅ →
      ts.token = .node .adv ⟨PushAdvIn.netReply, nr⟩ → fMin + 2 * (k + 1) ≤ fuel →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
        (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
      (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
        (UC.liftNet (pullOfPushAdvLoop? A (k + 1) ⟨PushAdvIn.netReply, nr⟩ sA)) sP)).eval.bind
        fun ((o, sA'), sP') => match o with
          | some r => cont (r, sA', sP') | none => PMF.pure false := by
  intro k
  induction k with
  | zero =>
    intro nr sA sP fuel ts hInv hP ho hh ht hf
    exact eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin sE cont 0
      ⟨.netReply, nr⟩ sA sP fuel ts hP ho hh ht hf
      (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
      (fun _ _ _ _ _ hm => by
        have hs := hStepA hInv hm
        simp [pushAdvCascadeSpec] at hs)
  | succ k ih =>
    intro nr sA sP fuel ts hInv hP ho hh ht hf
    exact eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin sE cont (k + 1)
      ⟨.netReply, nr⟩ sA sP fuel ts hP ho hh ht hf
      (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
      (fun _ sA' nr' sP' f'' hm _ hP' hfb _ ho'' hh'' ht'' =>
        ih nr' sA' sP' f'' _ (by simpa [pushAdvCascadeSpec] using (hStepA hInv hm).2)
          hP' ho'' hh'' ht'' hfb)

include hresume hStepA hPstep in
/-- Equate an adversarial query activation of a cascade-bounded native adversary `A` in `runFrom`
against `ucProtoComp P κ C` with running `pullOfPushAdvLoop? A (t + 2)` inside
`UC.corruptRouter C (P κ C)`. -/
theorem eval_runFrom_adv_query_eq_loop
    (hcont : ∀ r sA' sP' f, InvA t sA' → P_st sP' → fMin ≤ f → ∀ ts',
      ts'.output = none → ts'.halted = ∅ → ts'.token = .env (.deliver ⟨PushEnvIn.advReply, r⟩) →
      ((runFrom (execSystem (ucProtoComp P κ C) A Z) f ts'
        (ucState P κ C A Z sE sA' sP')).eval).map
        (fun x => x.1.output.getD false) = cont (r, sA', sP'))
    (q : AdvQ) (sA : A.State) (sP : (P κ C).State) (fuel : ℕ) (ts : SchedulerState _ _)
    (hInv : InvA t sA) (hP : P_st sP) (ho : ts.output = none) (hh : ts.halted = ∅)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, q⟩) (hf : fMin + 2 * (t + 2) ≤ fuel) :
    ((runFrom (execSystem (ucProtoComp P κ C) A Z) fuel ts
      (ucState P κ C A Z sE sA sP)).eval).map (fun x => x.1.output.getD false) =
    (Machine.closeProgram ((UC.corruptRouter C (P κ C)).runFrom
      (UC.liftNet (pullOfPushAdvLoop? A (t + 2) ⟨PushAdvIn.advQuery, q⟩ sA)) sP)).eval.bind
      fun ((o, sA'), sP') => match o with
        | some r => cont (r, sA', sP') | none => PMF.pure false :=
  eval_runFrom_adv_step P κ C A Z hresume P_st hPstep fMin sE cont (t + 1)
    ⟨.advQuery, q⟩ sA sP fuel ts hP ho hh ht hf
    (fun r sA' f' hm => hcont r sA' sP f' (by simpa [pushAdvCascadeSpec] using hStepA hInv hm) hP)
    (fun _ sA' nr' sP' f'' hm _ hP' hfb _ ho'' hh'' ht'' =>
      eval_runFrom_adv_reply_eq_loop P κ C A Z hresume hStepA P_st hPstep fMin sE cont
        hcont t nr' sA' sP' f'' _ (by simpa [pushAdvCascadeSpec] using hStepA hInv hm)
        hP' ho'' hh'' ht'' hfb)

end CascadeLoop

end Cslib.Crypto.Protocols.UC.TypedPush
