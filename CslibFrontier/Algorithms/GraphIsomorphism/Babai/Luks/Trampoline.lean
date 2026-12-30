/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.MaxBlocks
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.Reductions
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.CosetStep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option -- shake: keep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Reusable DFS Stack-Frame Trampoline for String Isomorphism

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It builds a reusable, dispatcher-parameterized DFS stack-frame
trampoline directly over `Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile`,
preserving the Schreier-Sims generator cap `gens.length ≤ deg ^ 2` across all transitions whenever
direct `.done` dispatcher answers respect the cap.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.capGroup`, `SeqFrame`, `BranchFrame`,
  `CosetFrame`, `StackFrame`, `TrampolineMode`, `TrampolineState`, `SeqDispatch`,
  `BranchDispatch`, `DispatchAction` and framed encodings (`encStackFrame`, `encStackFrameList`,
  `encTrampolineMode`, `encTrampolineState`, `encOptionTrampolineState`, `encDispatchAction`).
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.launchBranches`, `trampolineInit`,
  `trampolineStep`, `trampolineFin`, `GenCapState`, `retStateBound`, `RunsTo`.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.computableInPolyTime_trampolineInit`,
  `computableInPolyTime_trampolineStep`, `computableInPolyTime_trampolineFin`: polytime transitions.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.trampolineInit_genCap`, `trampolineStep_genCap`,
  `length_encTrampolineState`, `length_encStackFrameList_cons`, `length_encTrampolineState_ret_le`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.RunsTo.done`, `RunsTo.restrict`, `RunsTo.seq`,
  `RunsTo.branch`, `RunsTo.cosetBranch`, `exists_computableInTimeAndSpace_trampoline`.

## References

* Pure-native `Turing.MultiTapeTM` `iterateWhile` DFS trampoline built on `Luks.Reductions` and
  `Sims.CosetStep` (which adapt reduction combinators from Troy Lee's Apache-2.0 Lean 4
  formalization [Lee2026GraphIso], `https://github.com/troyjlee/graph-iso-lean`, license:
  Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`; no external code is copied here).
* [Babai2017GraphIsomorphism]: string-isomorphism recursion (`cslib-frontier` issue #23324).
* [DixonMortimer1996]: permutation-group actions, Schreier-Sims bounds, and coset enumeration.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Luks

open Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open scoped Cslib.Algorithms.GraphIsomorphism.Babai.Sims

/-! ### 1. Idempotent Schreier-Sims generator-cap guard -/

/-- Compress `K` via `Sims.generate` only when `K.gens.length > K.deg ^ 2`, guaranteeing
`gens.length ≤ deg ^ 2` unconditionally while acting as the identity on already-capped groups. -/
@[expose] def capGroup (K : PermGroupGen) : PermGroupGen :=
  if K.gens.length ≤ K.deg ^ 2 then K else Sims.generate K

/-- `capGroup` preserves the group degree. -/
@[simp, scoped grind =] theorem capGroup_deg (K : PermGroupGen) : (capGroup K).deg = K.deg := by
  by_cases h : K.gens.length ≤ K.deg ^ 2 <;> simp only [capGroup, h, ↓reduceIte, Sims.generate_deg]

/-- `capGroup` unconditionally enforces `gens.length ≤ deg ^ 2`. -/
theorem capGroup_gens_length_le (K : PermGroupGen) : (capGroup K).gens.length ≤ K.deg ^ 2 := by
  by_cases h : K.gens.length ≤ K.deg ^ 2 <;> simp only [capGroup, h, ↓reduceIte]
  exact Sims.generate_gens_length_le K

/-- `capGroup` is the identity on already-capped generator lists. -/
theorem capGroup_eq_of_le {K : PermGroupGen} (h : K.gens.length ≤ K.deg ^ 2) :
    capGroup K = K := by
  simp only [capGroup, h, ↓reduceIte]

/-- `capGroup` preserves `PermGroupGen.Valid`. -/
theorem capGroup_valid {K : PermGroupGen} (hK : K.Valid) : (capGroup K).Valid := by
  by_cases h : K.gens.length ≤ K.deg ^ 2 <;> simp only [capGroup, h, ↓reduceIte]
  · exact hK
  · exact Sims.generate_valid hK

/-- `capGroup` preserves the generated subgroup `toSubgroupAt`. -/
theorem toSubgroupAt_capGroup {n : ℕ} {K : PermGroupGen} (hK_deg : K.deg = n) (hK : K.Valid) :
    (capGroup K).toSubgroupAt ((capGroup_deg K).trans hK_deg) (capGroup_valid hK) =
      K.toSubgroupAt hK_deg hK := by
  unfold capGroup
  split_ifs
  · rfl
  · exact Sims.toSubgroupAt_generate hK_deg hK

/-- `capGroup` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_capGroup {γ : Type} {encIn : γ ↪ List Bool}
    {K : γ → PermGroupGen} (hK : ComputableInPolyTime K encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => capGroup (K x)) encIn encPermGroupGen := by
  have hle : ComputableInPolyTime (fun x => decide ((K x).gens.length ≤ (K x).deg * (K x).deg))
      encIn encBool := by polytime
  exact (hle.ite' hK (Sims.computableInPolyTime_generate hK)).of_enc_eq fun x => by
    simp only [capGroup, sq, decide_eq_true_eq]

/-! ### 2. Named-field stack frames, execution modes, and dispatcher actions -/

/-- Continuation frame for sequential sub-window reduction (`withWindow` / `seqNextInstance`). -/
@[ext] structure SeqFrame where
  /-- Ambient string-isomorphism instance kept across sub-windows. -/
  inst : StringIsoInstance
  /-- Remaining duplicate-free invariant sub-windows yet to be solved sequentially. -/
  rest : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SeqFrame`. -/
enc_structure encSeqFrame : SeqFrame where
  inst : encStringIsoInstance, rest : encBlockList

/-- Continuation frame for incremental subgroup branching (`branchInstance` /
`mergeBranchAnswer`). -/
@[ext] structure BranchFrame where
  /-- Ambient string-isomorphism instance. -/
  inst : StringIsoInstance
  /-- Generator-capped subgroup `K ≤ inst.group`. -/
  subgroup : PermGroupGen
  /-- Remaining coset representatives yet to be solved. -/
  reps : List FinPerm
  /-- Running Schreier-Sims-compressed coset answer accumulator. -/
  acc : Option IsoCoset
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BranchFrame`. -/
enc_structure encBranchFrame : BranchFrame where
  inst : encStringIsoInstance, subgroup : encPermGroupGen,
  reps : (encList encFinPerm), acc : encOptionIsoCoset

/-- Active coset-enumeration mode payload stepping `Sims.CosetTrampoline` one BFS tick at a time. -/
@[ext] structure CosetFrame where
  /-- Ambient string-isomorphism instance. -/
  inst : StringIsoInstance
  /-- Generator-capped subgroup `K ≤ inst.group` whose cosets are enumerated. -/
  subgroup : PermGroupGen
  /-- Active Schreier-Sims coset-BFS trampoline state. -/
  trampoline : Sims.CosetTrampoline
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `CosetFrame`. -/
enc_structure encCosetFrame : CosetFrame where
  inst : encStringIsoInstance, subgroup : encPermGroupGen, trampoline : Sims.encCosetTrampoline

/-- Continuation frame on the DFS trampoline stack waiting for a child `Option IsoCoset` answer. -/
inductive StackFrame where
  /-- Sequential sub-window continuation. -/
  | seq (frame : SeqFrame)
  /-- Incremental subgroup-branching continuation. -/
  | branch (frame : BranchFrame)
  /-- Domain-restriction lifting continuation on ambient instance `inst`. -/
  | restrict (inst : StringIsoInstance)
  deriving DecidableEq, Repr, Inhabited

/-- Framed `Turing.MultiTapeTM` encoding of `StackFrame`. -/
enc_inductive encStackFrame : StackFrame where
  | seq : encSeqFrame
  | branch : encBranchFrame
  | restrict : encStringIsoInstance

attribute [nolint defsWithUnderscore] encStackFrame_toSum encStackFrame_elim

/-- Framed list encoding of the DFS continuation stack `List StackFrame`. -/
abbrev encStackFrameList : List StackFrame ↪ List Bool := encList encStackFrame

/-- Active execution mode of the DFS trampoline above its continuation stack. -/
inductive TrampolineMode where
  /-- Evaluate `inst` via the configured reduction dispatcher. -/
  | eval (inst : StringIsoInstance)
  /-- Advance `frame.trampoline` by one `Sims.cosetStep` BFS tick, then launch branches. -/
  | coset (frame : CosetFrame)
  /-- Deliver a computed answer `ans` to the innermost open frame (or halt on empty stack). -/
  | ret (ans : Option IsoCoset)
  deriving DecidableEq, Repr, Inhabited

/-- Framed `Turing.MultiTapeTM` encoding of `TrampolineMode`. -/
enc_inductive encTrampolineMode : TrampolineMode where
  | eval : encStringIsoInstance
  | coset : encCosetFrame
  | ret : encOptionIsoCoset

attribute [nolint defsWithUnderscore] encTrampolineMode_toSum encTrampolineMode_elim

/-- Self-contained DFS stack-frame trampoline state: current mode paired with open frames. -/
@[ext] structure TrampolineState where
  /-- Active execution mode (`eval`, `coset`, or `ret`). -/
  mode : TrampolineMode
  /-- Open continuation frames, innermost first. -/
  stack : List StackFrame
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `TrampolineState`. -/
enc_structure encTrampolineState : TrampolineState where
  mode : encTrampolineMode, stack : encStackFrameList

/-- Silent-option encoding of `Option TrampolineState` for `iterateWhile`. -/
abbrev encOptionTrampolineState : Option TrampolineState ↪ List Bool :=
  encSilentOption encTrampolineState

/-- Payload for a sequential-splitting dispatch action. -/
@[ext] structure SeqDispatch where
  /-- First sub-window to solve immediately. -/
  first : List ℕ
  /-- Remaining sub-windows to solve sequentially after `first`. -/
  rest : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `SeqDispatch`. -/
enc_structure encSeqDispatch : SeqDispatch where
  first : (encList encUnary), rest : encBlockList

/-- Payload for an explicit subgroup-branching dispatch action. -/
@[ext] structure BranchDispatch where
  /-- Subgroup `K ≤ I.group` (automatically generator-capped by `capGroup`). -/
  subgroup : PermGroupGen
  /-- Explicit list of left coset representatives covering `I.group` over `K`. -/
  reps : List FinPerm
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BranchDispatch`. -/
enc_structure encBranchDispatch : BranchDispatch where
  subgroup : encPermGroupGen, reps : (encList encFinPerm)

/-- Reduction decision returned by a pluggable dispatcher on a `StringIsoInstance`. -/
inductive DispatchAction where
  /-- Return a concrete answer directly without recursing. -/
  | done (ans : Option IsoCoset)
  /-- Split sequentially into `data.first` followed by `data.rest`. -/
  | seq (data : SeqDispatch)
  /-- Branch over explicit coset representatives `data.reps` of `data.subgroup`. -/
  | branch (data : BranchDispatch)
  /-- Enumerate cosets of `subgroup` in `I.group` via `Sims.CosetTrampoline`, then branch. -/
  | cosetBranch (subgroup : PermGroupGen)
  /-- Restrict `I` to `Fin I.window.length` via `restrictInstance` and lift the answer back. -/
  | restrict
  deriving DecidableEq, Repr, Inhabited

/-- Framed `Turing.MultiTapeTM` encoding of `DispatchAction`. -/
enc_inductive encDispatchAction : DispatchAction where
  | done : encOptionIsoCoset
  | seq : encSeqDispatch
  | branch : encBranchDispatch
  | cosetBranch : encPermGroupGen
  | restrict

attribute [nolint defsWithUnderscore] encDispatchAction_toSum encDispatchAction_elim

/-! ### 3. DFS Trampoline transition system and polynomial-time certificates -/

/-- Launch a subgroup-branching loop over representatives `reps` of `K` above caller stack `st`. -/
@[expose] def launchBranches (I : StringIsoInstance) (K : PermGroupGen) (reps : List FinPerm)
    (st : List StackFrame) : TrampolineState :=
  match reps with
  | [] => ⟨.ret none, st⟩
  | r :: rs => ⟨.eval (branchInstance I K r), .branch ⟨I, K, rs, none⟩ :: st⟩

/-- Initialize the DFS trampoline on `I`: enters `.eval I` on valid inputs and `.ret none` on
malformed inputs. -/
@[expose] def trampolineInit (I : StringIsoInstance) : Option TrampolineState :=
  if I.isValid then some ⟨.eval I, []⟩ else some ⟨.ret none, []⟩

/-- One step from `.eval I` using `dispatch`. -/
@[expose] def stepEval (dispatch : StringIsoInstance → DispatchAction) (I : StringIsoInstance)
    (st : List StackFrame) : TrampolineState :=
  match dispatch I with
  | .done ans => ⟨.ret ans, st⟩
  | .seq d => ⟨.eval (withWindow I d.first), .seq ⟨I, d.rest⟩ :: st⟩
  | .branch d => launchBranches I (capGroup d.subgroup) d.reps st
  | .cosetBranch K =>
    let K' := capGroup K
    ⟨.coset ⟨I, K', Sims.CosetTrampoline.init I.group K'⟩, st⟩
  | .restrict => ⟨.eval (restrictInstance I), .restrict I :: st⟩

/-- One step from `.coset f`: advances `f.trampoline` via `Sims.CosetTrampoline.step` until `queue`
is empty, then enters `BranchFrame` on all enumerated coset representatives. -/
@[expose] def stepCoset (f : CosetFrame) (st : List StackFrame) : TrampolineState :=
  if f.trampoline.search.queue.isEmpty then
    launchBranches f.inst f.subgroup f.trampoline.search.reps st
  else ⟨.coset ⟨f.inst, f.subgroup, f.trampoline.step⟩, st⟩

/-- One step from `.ret ans`: delivers `ans` to the top stack frame or halts (`none`) on `[]`. -/
@[expose] def stepRet (ans : Option IsoCoset) : List StackFrame → Option TrampolineState
  | [] => none
  | .seq f :: st =>
    match ans with
    | none => some ⟨.ret none, st⟩
    | some c =>
      match f.rest with
      | [] => some ⟨.ret (some c), st⟩
      | w :: ws => some ⟨.eval (seqNextInstance f.inst w c), .seq ⟨f.inst, ws⟩ :: st⟩
  | .branch f :: st =>
    let acc' := mergeBranchAnswer f.inst.deg f.acc ans
    match f.reps with
    | [] => some ⟨.ret acc', st⟩
    | r :: rs =>
      some ⟨.eval (branchInstance f.inst f.subgroup r),
        .branch ⟨f.inst, f.subgroup, rs, acc'⟩ :: st⟩
  | .restrict I :: st => some ⟨.ret (liftRestrictedAnswer I ans), st⟩

/-- Single `iterateWhile`-compatible transition of the DFS stack-frame trampoline. Returns `none`
when a final answer is ready on an empty stack. -/
@[expose] def trampolineStep (dispatch : StringIsoInstance → DispatchAction) :
    Option TrampolineState → Option TrampolineState
  | none => none
  | some ⟨.eval I, st⟩ => some (stepEval dispatch I st)
  | some ⟨.coset f, st⟩ => some (stepCoset f st)
  | some ⟨.ret ans, st⟩ => stepRet ans st

/-- Extract the final `Option IsoCoset` answer from a terminal `Option TrampolineState`. -/
@[expose] def trampolineFin : Option TrampolineState → Option IsoCoset
  | some ⟨.ret ans, []⟩ => ans
  | _ => none

section StepPolyTime

private structure EvalIn where
  stack : List StackFrame
  inst : StringIsoInstance
private enc_structure encEvalIn : EvalIn where
  stack : encStackFrameList, inst : encStringIsoInstance

private structure RetCtx where
  ans : Option IsoCoset
  tail : List StackFrame
private enc_structure encRetCtx : RetCtx where
  ans : encOptionIsoCoset, tail : encStackFrameList

@[local fun_prop] private theorem computableInPolyTime_launchBranches {γ : Type}
    {encIn : γ ↪ List Bool} {I : γ → StringIsoInstance} {K : γ → PermGroupGen}
    {reps : γ → List FinPerm} {st : γ → List StackFrame}
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hreps : ComputableInPolyTime reps encIn (encList encFinPerm))
    (hst : ComputableInPolyTime st encIn encStackFrameList) :
    ComputableInPolyTime (fun x => launchBranches (I x) (K x) (reps x) (st x))
      encIn encTrampolineState := by
  have h : ComputableInPolyTime
      (fun x => if (reps x).isEmpty then TrampolineState.mk (.ret none) (st x)
        else ⟨.eval (branchInstance (I x) (K x) ((reps x).headD default)),
          .branch ⟨I x, K x, (reps x).tail, none⟩ :: st x⟩)
      encIn encTrampolineState := by polytime
  exact h.of_enc_eq fun x => by cases reps x <;> rfl

/-- `trampolineInit` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_trampolineInit {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => trampolineInit (I x)) encIn encOptionTrampolineState := by
  polytime [trampolineInit]

private theorem computableInPolyTime_stepEval {dispatch : StringIsoInstance → DispatchAction}
    (hdisp : ComputableInPolyTime dispatch encStringIsoInstance encDispatchAction) :
    ComputableInPolyTime (fun p : TrampolineState × StringIsoInstance =>
        some (stepEval dispatch p.2 p.1.stack))
      (encProd encTrampolineState encStringIsoInstance) encOptionTrampolineState := by
  have hev : ComputableInPolyTime (fun e : EvalIn => stepEval dispatch e.inst e.stack)
      encEvalIn encTrampolineState := by
    refine ((encDispatchAction_elim_polyTime (encE := encTrampolineState)
      (g0 := fun q : EvalIn × Option IsoCoset => ⟨.ret q.2, q.1.stack⟩)
      (g1 := fun q : EvalIn × SeqDispatch =>
        ⟨.eval (withWindow q.1.inst q.2.first), .seq ⟨q.1.inst, q.2.rest⟩ :: q.1.stack⟩)
      (g2 := fun q : EvalIn × BranchDispatch =>
        launchBranches q.1.inst (capGroup q.2.subgroup) q.2.reps q.1.stack)
      (g3 := fun q : EvalIn × PermGroupGen =>
        ⟨.coset ⟨q.1.inst, capGroup q.2, Sims.CosetTrampoline.init q.1.inst.group (capGroup q.2)⟩,
          q.1.stack⟩)
      (g4 := fun q : EvalIn × Unit =>
        ⟨.eval (restrictInstance q.1.inst), .restrict q.1.inst :: q.1.stack⟩)
      ?_ ?_ ?_ ?_ ?_).comp (id'.prod (hdisp.comp (encEvalIn_inst_polyTime id')))).of_enc_eq
        fun e => by cases hd : dispatch e.inst <;> simp only [Function.comp_apply, stepEval, hd,
          encDispatchAction_elim, encDispatchAction_toSum, Sum.elim_inl, Sum.elim_inr]
    all_goals polytime
  exact (optionSome encTrampolineState).comp (hev.comp (by polytime : ComputableInPolyTime
    (fun p : TrampolineState × StringIsoInstance => EvalIn.mk p.1.stack p.2) _ _))

private theorem computableInPolyTime_stepCoset :
    ComputableInPolyTime (fun p : TrampolineState × CosetFrame => some (stepCoset p.2 p.1.stack))
      (encProd encTrampolineState encCosetFrame) encOptionTrampolineState :=
  (optionSome encTrampolineState).comp (by polytime [stepCoset])

private theorem computableInPolyTime_stepRet :
    ComputableInPolyTime (fun p : TrampolineState × Option IsoCoset => stepRet p.2 p.1.stack)
      (encProd encTrampolineState encOptionIsoCoset) encOptionTrampolineState := by
  have hfr : ComputableInPolyTime
      (fun q : RetCtx × StackFrame => stepRet q.1.ans (q.2 :: q.1.tail))
      (encProd encRetCtx encStackFrame) encOptionTrampolineState := by
    refine (encStackFrame_elim_polyTime (encE := encOptionTrampolineState)
      (g0 := fun q : RetCtx × SeqFrame =>
        if q.1.ans.isNone then some ⟨.ret none, q.1.tail⟩
        else if q.2.rest.isEmpty then some ⟨.ret q.1.ans, q.1.tail⟩
        else some ⟨.eval (seqNextInstance q.2.inst (q.2.rest.headD default)
          (q.1.ans.getD default)), .seq ⟨q.2.inst, q.2.rest.tail⟩ :: q.1.tail⟩)
      (g1 := fun q : RetCtx × BranchFrame =>
        let acc' := mergeBranchAnswer q.2.inst.deg q.2.acc q.1.ans
        if q.2.reps.isEmpty then some ⟨.ret acc', q.1.tail⟩
        else some ⟨.eval (branchInstance q.2.inst q.2.subgroup (q.2.reps.headD default)),
          .branch ⟨q.2.inst, q.2.subgroup, q.2.reps.tail, acc'⟩ :: q.1.tail⟩)
      (g2 := fun q : RetCtx × StringIsoInstance =>
        some ⟨.ret (liftRestrictedAnswer q.2 q.1.ans), q.1.tail⟩)
      ?_ ?_ ?_).of_enc_eq fun ⟨⟨ans, tail⟩, fr⟩ => by
        rcases fr with ⟨I, rest⟩ | ⟨I, K, reps, acc⟩ | I
        · cases ans <;> cases rest <;> rfl
        · cases reps <;> rfl
        · rfl
    all_goals polytime
  have hstep := hfr.comp (by polytime : ComputableInPolyTime
    (fun p : TrampolineState × Option IsoCoset =>
      (RetCtx.mk p.2 p.1.stack.tail, p.1.stack.headD default)) _ _)
  exact ((by polytime : ComputableInPolyTime
    (fun p : TrampolineState × Option IsoCoset => p.1.stack.isEmpty) _ encBool).ite'
    (const none) hstep).of_enc_eq fun ⟨⟨_, st⟩, _⟩ => by
      cases st <;> simp only [Function.comp_apply, stepRet, List.isEmpty_nil, List.isEmpty_cons,
        List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]

/-- `trampolineStep dispatch` is computable in polynomial time whenever `dispatch` is. -/
theorem computableInPolyTime_trampolineStep {dispatch : StringIsoInstance → DispatchAction}
    (hdisp : ComputableInPolyTime dispatch encStringIsoInstance encDispatchAction) :
    ComputableInPolyTime (trampolineStep dispatch) encOptionTrampolineState
      encOptionTrampolineState := by
  have hsome : ComputableInPolyTime (fun s : TrampolineState => trampolineStep dispatch (some s))
      encTrampolineState encOptionTrampolineState :=
    ((encTrampolineMode_elim_polyTime (computableInPolyTime_stepEval hdisp)
      computableInPolyTime_stepCoset computableInPolyTime_stepRet).comp
      (by polytime : ComputableInPolyTime (fun s : TrampolineState => (s, s.mode)) _ _)).of_enc_eq
        fun ⟨m, _⟩ => by cases m <;> rfl
  exact (optionElimWithInput (body := fun _ s => trampolineStep dispatch (some s))
    id' (const none) (hsome.comp (snd _ _))).of_enc_eq fun o => by cases o <;> rfl

/-- `trampolineFin` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_trampolineFin :
    ComputableInPolyTime trampolineFin encOptionTrampolineState encOptionIsoCoset := by
  have hsome : ComputableInPolyTime (fun s : TrampolineState => trampolineFin (some s))
      encTrampolineState encOptionIsoCoset :=
    ((encTrampolineMode_elim_polyTime
      (g0 := fun _ : TrampolineState × StringIsoInstance => (none : Option IsoCoset))
      (g1 := fun _ : TrampolineState × CosetFrame => (none : Option IsoCoset))
      (g2 := fun p : TrampolineState × Option IsoCoset => if p.1.stack.isEmpty then p.2 else none)
      (const none) (const none) (by polytime)).comp
      (id'.prod (encTrampolineState_mode_polyTime id'))).of_enc_eq fun ⟨m, st⟩ => by
        cases m <;> cases st <;> rfl
  exact (optionElimWithInput (body := fun _ s => trampolineFin (some s))
    id' (const none) (hsome.comp (snd _ _))).of_enc_eq fun o => by cases o <;> rfl

end StepPolyTime

/-! ### 4. Generator-cap invariant and additive stack bit-length decomposition -/

/-- Generator-count cap `autGens.gens.length ≤ autGens.deg ^ 2` on an optional coset answer. -/
@[expose] def GenCapCoset (oc : Option IsoCoset) : Prop :=
  ∀ c, oc = some c → c.autGens.gens.length ≤ c.autGens.deg ^ 2

/-- Generator-count cap invariant on a single continuation stack frame. -/
@[expose] def GenCapFrame : StackFrame → Prop
  | .seq f => f.inst.group.gens.length ≤ f.inst.group.deg ^ 2
  | .branch f => f.inst.group.gens.length ≤ f.inst.group.deg ^ 2 ∧
      f.subgroup.gens.length ≤ f.subgroup.deg ^ 2 ∧ GenCapCoset f.acc
  | .restrict I => I.group.gens.length ≤ I.group.deg ^ 2

/-- Generator-count cap invariant on the active trampoline mode. -/
@[expose] def GenCapMode : TrampolineMode → Prop
  | .eval I => I.group.gens.length ≤ I.group.deg ^ 2
  | .coset f => f.inst.group.gens.length ≤ f.inst.group.deg ^ 2 ∧
      f.subgroup.gens.length ≤ f.subgroup.deg ^ 2 ∧
      f.trampoline.group.gens.length ≤ f.trampoline.group.deg ^ 2
  | .ret ans => GenCapCoset ans

/-- Generator-count cap invariant across an entire `TrampolineState`. -/
@[expose] def GenCapState (s : TrampolineState) : Prop :=
  GenCapMode s.mode ∧ ∀ fr ∈ s.stack, GenCapFrame fr

/-- `trampolineInit I` establishes `GenCapState` unconditionally on every input `I`. -/
theorem trampolineInit_genCap (I : StringIsoInstance) {s : TrampolineState}
    (hs : trampolineInit I = some s) : GenCapState s := by
  unfold trampolineInit at hs
  split_ifs at hs with hv <;> cases hs
  · have hI := (StringIsoInstance.isValid_eq_true_iff I).1 hv
    exact ⟨by simpa only [GenCapMode, hI.group_deg] using hI.group_gens_length_le,
      (fun _ h => nomatch h)⟩
  · exact ⟨(fun _ hc => nomatch hc), (fun _ h => nomatch h)⟩

private theorem launchBranches_genCap {I : StringIsoInstance} {K : PermGroupGen}
    {reps : List FinPerm} {st : List StackFrame}
    (hI : I.group.gens.length ≤ I.group.deg ^ 2) (hK : K.gens.length ≤ K.deg ^ 2)
    (hst : ∀ fr ∈ st, GenCapFrame fr) : GenCapState (launchBranches I K reps st) := by
  cases reps with
  | nil => exact ⟨(fun _ hc => nomatch hc), hst⟩
  | cons _ _ => exact ⟨hK, List.forall_mem_cons.2 ⟨⟨hI, hK, (fun _ hc => nomatch hc)⟩, hst⟩⟩

private theorem mergeBranchAnswer_genCap (n : ℕ) (acc next : Option IsoCoset) :
    GenCapCoset (mergeBranchAnswer n acc next) := fun c hc => by
  have hlen := mergeBranchAnswer_autGens_length_le hc
  cases acc <;> cases next <;>
    simp only [mergeBranchAnswer, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  all_goals simpa only [Sims.generate_deg] using hlen

private theorem liftRestrictedAnswer_genCap (I : StringIsoInstance) (ans : Option IsoCoset) :
    GenCapCoset (liftRestrictedAnswer I ans) := fun c hc => by
  have hlen := liftRestrictedAnswer_autGens_length_le hc
  rcases ans with _ | c' <;>
    simp only [liftRestrictedAnswer, Option.map_none, Option.map_some, Option.some.injEq,
      reduceCtorEq] at hc
  subst hc
  simpa only [Sims.generate_deg] using hlen

/-- **Generator-cap preservation:** every transition of `trampolineStep dispatch` preserves
`GenCapState` whenever the dispatcher's direct `.done` answers satisfy `GenCapCoset`. -/
theorem trampolineStep_genCap {dispatch : StringIsoInstance → DispatchAction}
    (hdone : ∀ I ans, dispatch I = .done ans → GenCapCoset ans) {s s' : TrampolineState}
    (hs : GenCapState s) (hstep : trampolineStep dispatch (some s) = some s') :
    GenCapState s' := by
  rcases s with ⟨m, st⟩
  obtain ⟨hm, hst⟩ := hs
  cases m with
  | eval I =>
    cases hstep
    unfold stepEval
    rcases hd : dispatch I with ans | d | d | K | _
    · exact ⟨hdone I ans hd, hst⟩
    · exact ⟨hm, List.forall_mem_cons.2 ⟨hm, hst⟩⟩
    · exact launchBranches_genCap hm
        (by simpa only [capGroup_deg] using capGroup_gens_length_le d.subgroup) hst
    · exact ⟨⟨hm, by simpa only [capGroup_deg] using capGroup_gens_length_le K,
        Sims.CosetTrampoline.init_gens_length_le I.group (capGroup K)⟩, hst⟩
    · exact ⟨by simpa only [GenCapMode, restrictInstance, Sims.restrictGroup_deg] using
        Sims.restrictGroup_gens_length_le I.window I.group, List.forall_mem_cons.2 ⟨hm, hst⟩⟩
  | coset f =>
    cases hstep
    unfold stepCoset
    by_cases hq : f.trampoline.search.queue.isEmpty = true
    · rw [ite_eq_left hq]
      exact launchBranches_genCap hm.1 hm.2.1 hst
    · rw [ite_eq_right hq]
      exact ⟨hm, hst⟩
  | ret ans =>
    cases st with
    | nil => cases hstep
    | cons fr rest =>
      obtain ⟨hfr, hrest⟩ := List.forall_mem_cons.1 hst
      cases fr with
      | seq f =>
        rcases ans with _ | c
        · cases hstep
          exact ⟨(fun _ hc => nomatch hc), hrest⟩
        · rcases hrest' : f.rest with _ | ⟨w, ws⟩ <;>
            simp only [trampolineStep, stepRet, hrest', Option.some.injEq] at hstep <;> subst hstep
          · exact ⟨hm, hrest⟩
          · exact ⟨hm c rfl, List.forall_mem_cons.2 ⟨hfr, hrest⟩⟩
      | branch f =>
        rcases hreps : f.reps with _ | ⟨r, rs⟩ <;>
          simp only [trampolineStep, stepRet, hreps, Option.some.injEq] at hstep <;> subst hstep
        · exact ⟨mergeBranchAnswer_genCap f.inst.deg f.acc ans, hrest⟩
        · exact ⟨hfr.2.1, List.forall_mem_cons.2
            ⟨⟨hfr.1, hfr.2.1, mergeBranchAnswer_genCap f.inst.deg f.acc ans⟩, hrest⟩⟩
      | restrict I =>
        cases hstep
        exact ⟨liftRestrictedAnswer_genCap I ans, hrest⟩

/-- Exact additive decomposition of `(encTrampolineState ⟨m, st⟩).length` into mode overhead plus
encoded continuation-stack length. -/
theorem length_encTrampolineState (m : TrampolineMode) (st : List StackFrame) :
    (encTrampolineState ⟨m, st⟩).length =
      (encTrampolineState ⟨m, []⟩).length + (encStackFrameList st).length := by
  enc_len [encTrampolineState_apply, encTrampolineStateFields]

/-- Exact bit-length contribution of pushing one frame onto `st`. -/
theorem length_encStackFrameList_cons (fr : StackFrame) (st : List StackFrame) :
    (encStackFrameList (fr :: st)).length =
      2 * (encStackFrame fr).length + 1 + (encStackFrameList st).length := by
  enc_len

/-- Uniform bit-length bound on `(encTrampolineState ⟨.ret oc, []⟩).length` for any valid
degree-`n` optional solution coset `oc`, derived from `PermSizeBound` and the Schreier-Sims
generator-count cap `autGens.gens.length ≤ n ^ 2`. -/
@[expose] def retStateBound (n : ℕ) : ℕ :=
  let P := 2 * n + 1 + n * (2 * n + 1)
  2 * (2 * n + 1 + (2 * P + 1 + (2 * n + 1 + n ^ 2 * (2 * P + 1))) + 1) + 5

/-- Every valid degree-`n` `Option IsoCoset` answer has empty-stack `.ret` encoding length at most
`retStateBound n`. -/
theorem length_encTrampolineState_ret_le {n : ℕ} {oc : Option IsoCoset}
    (hoc : ∀ c, oc = some c → c.deg = n ∧ c.Valid) :
    (encTrampolineState ⟨.ret oc, []⟩).length ≤ retStateBound n := by
  rcases oc with _ | c
  · dsimp only [retStateBound]
    enc_len [encTrampolineState_apply, encTrampolineStateFields, encTrampolineMode_apply,
      encTrampolineMode_toSum, encTrampolineModePayload]
  · obtain ⟨hdeg, hc⟩ := hoc c rfl
    set P := 2 * n + 1 + n * (2 * n + 1)
    have hperm {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) : (encFinPerm p).length ≤ P :=
      PermSizeBound.enc_length_le
        ⟨hp_deg.le, hp.1 ▸ hp_deg.le, fun v hv => (hp.2.2 v hv).le.trans hp_deg.le⟩
    have hrep : (encFinPerm c.rep).length ≤ P := hperm (hc.rep_deg.trans hdeg) hc.rep_valid
    have hgens : (encList encFinPerm c.autGens.gens).length ≤ n ^ 2 * (2 * P + 1) :=
      length_encList_le_mul encFinPerm (hdeg ▸ hc.autGens_length_le) fun g hg =>
        hperm ((hc.autGens_valid g hg).1.trans (hc.autGens_deg.trans hdeg))
          (hc.autGens_valid g hg).2
    have hcd : c.deg = n := hdeg
    have hgd : c.autGens.deg = n := hc.autGens_deg.trans hdeg
    dsimp only [P] at hrep hgens
    dsimp only [retStateBound]
    enc_len [encTrampolineState_apply, encTrampolineStateFields, encTrampolineMode_apply,
      encTrampolineMode_toSum, encTrampolineModePayload, encIsoCoset_apply, encIsoCosetFields,
      encPermGroupGen_apply, encPermGroupGenFields]

/-! ### 5. Compositional `RunsTo` trajectory calculus and `iterateWhile` bridge -/

private abbrev Traj (dispatch : StringIsoInstance → DispatchAction)
    (o₀ o₁ : Option TrampolineState) (r L : ℕ) : Prop :=
  (trampolineStep dispatch)^[r] o₀ = o₁ ∧
    ∀ t ≤ r, ∃ s : TrampolineState,
      (trampolineStep dispatch)^[t] o₀ = some s ∧ (encTrampolineState s).length ≤ L

private abbrev ValidAns (n : ℕ) (oc : Option IsoCoset) : Prop :=
  ∀ c, oc = some c → c.deg = n ∧ c.Valid

private theorem traj_mono {dispatch o₀ o₁ r L} (L' : ℕ) (h : Traj dispatch o₀ o₁ r L)
    (hL : L ≤ L') : Traj dispatch o₀ o₁ r L' :=
  ⟨h.1, fun t ht => let ⟨s, hs, hl⟩ := h.2 t ht; ⟨s, hs, hl.trans hL⟩⟩

private theorem traj_trans {dispatch o₀ o₁ o₂ r₁ r₂ L}
    (h1 : Traj dispatch o₀ o₁ r₁ L) (h2 : Traj dispatch o₁ o₂ r₂ L) :
    Traj dispatch o₀ o₂ (r₁ + r₂) L := by
  refine ⟨by rw [Nat.add_comm, Function.iterate_add_apply, h1.1, h2.1], fun t ht => ?_⟩
  by_cases ht1 : t ≤ r₁
  · exact h1.2 t ht1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show r₁ ≤ t by omega)
    rw [Nat.add_comm r₁ k, Function.iterate_add_apply, h1.1]
    exact h2.2 k (by omega)

private theorem traj_one {dispatch} (s₀ s₁ : TrampolineState) {L : ℕ}
    (hstep : trampolineStep dispatch (some s₀) = some s₁)
    (hl₀ : (encTrampolineState s₀).length ≤ L) (hl₁ : (encTrampolineState s₁).length ≤ L) :
    Traj dispatch (some s₀) (some s₁) 1 L :=
  ⟨hstep, fun t ht => by
    rcases t with _ | _ | _
    · exact ⟨s₀, rfl, hl₀⟩
    · exact ⟨s₁, hstep, hl₁⟩
    · omega⟩

private theorem traj_cons {dispatch} (s₀ : TrampolineState) {s₁ : TrampolineState}
    {o₂ : Option TrampolineState} {r L : ℕ} (hstep : trampolineStep dispatch (some s₀) = some s₁)
    (hl₀ : (encTrampolineState s₀).length ≤ L) (hrest : Traj dispatch (some s₁) o₂ r L) :
    Traj dispatch (some s₀) o₂ (1 + r) L :=
  traj_trans (traj_one s₀ s₁ hstep hl₀
    (by obtain ⟨_, hs, hl⟩ := hrest.2 0 (Nat.zero_le _); cases hs; exact hl)) hrest

private theorem traj_step_trans {dispatch o₀} {s₁ s₂ : TrampolineState}
    {o₃ : Option TrampolineState} {r₁ r₂ L : ℕ} (h1 : Traj dispatch o₀ (some s₁) r₁ L)
    (hstep : trampolineStep dispatch (some s₁) = some s₂)
    (h2 : Traj dispatch (some s₂) o₃ r₂ L) :
    Traj dispatch o₀ o₃ (r₁ + (1 + r₂)) L := by
  have hl₁ : (encTrampolineState s₁).length ≤ L := by
    obtain ⟨_, hs, hl⟩ := h1.2 r₁ le_rfl
    rw [h1.1] at hs
    cases hs
    exact hl
  exact traj_trans h1 (traj_cons s₁ hstep hl₁ h2)

/-- Stack-polymorphic trajectory specification for one DFS trampoline call on `I`: above any
caller stack `st`, `r` transitions take `some ⟨.eval I, st⟩` to `some ⟨.ret ans, st⟩` while
staying `some _` with encoded length at most `B + (encStackFrameList st).length`. -/
def RunsTo (dispatch : StringIsoInstance → DispatchAction) (I : StringIsoInstance)
    (ans : Option IsoCoset) (r B : ℕ) : Prop :=
  ∀ st : List StackFrame,
    (trampolineStep dispatch)^[r] (some ⟨.eval I, st⟩) = some ⟨.ret ans, st⟩ ∧
    ∀ t ≤ r, ∃ s : TrampolineState,
      (trampolineStep dispatch)^[t] (some ⟨.eval I, st⟩) = some s ∧
      (encTrampolineState s).length ≤ B + (encStackFrameList st).length

/-- Monotonicity of `RunsTo` in the bit-length overhead bound `B`. -/
theorem RunsTo.mono {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {ans : Option IsoCoset} {r B B' : ℕ} (h : RunsTo dispatch I ans r B) (hB : B ≤ B') :
    RunsTo dispatch I ans r B' := fun st =>
  traj_mono _ (h st) (Nat.add_le_add_right hB _)

/-- Final-step mode-size bound `(encTrampolineState ⟨.ret ans, []⟩).length ≤ B` from `RunsTo`. -/
theorem RunsTo.ret_length_le {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {ans : Option IsoCoset} {r B : ℕ} (h : RunsTo dispatch I ans r B) :
    (encTrampolineState ⟨.ret ans, []⟩).length ≤ B := by
  obtain ⟨hend, hbd⟩ := h []
  obtain ⟨s, hs, hl⟩ := hbd r le_rfl
  rw [hend] at hs
  cases hs
  simpa only [Cslib.Encoding.encList_nil, List.length_nil, Nat.add_zero] using hl

private theorem runsTo_pushFrame {dispatch I ans r BSub BFrame} (fr : StackFrame)
    (h : RunsTo dispatch I ans r BSub) (hfr : 2 * (encStackFrame fr).length + 1 ≤ BFrame)
    (st : List StackFrame) :
    Traj dispatch (some ⟨.eval I, fr :: st⟩) (some ⟨.ret ans, fr :: st⟩) r
      (BSub + BFrame + (encStackFrameList st).length) :=
  traj_mono _ (h (fr :: st)) (by rw [length_encStackFrameList_cons]; omega)

private theorem valid_recompress_coset {n : ℕ} {a : IsoCoset} (had : a.deg = n) (hav : a.Valid) :
    (⟨n, a.rep, Sims.generate ⟨n, a.autGens.gens⟩⟩ : IsoCoset).Valid :=
  ⟨hav.rep_deg.trans had, hav.rep_valid, Sims.generate_deg _,
    Sims.generate_valid fun g hg =>
      ⟨(hav.autGens_valid g hg).1.trans (hav.autGens_deg.trans had), (hav.autGens_valid g hg).2⟩,
    Sims.generate_gens_length_le _⟩

/-- `mergeBranchAnswer` preserves degree agreement and `IsoCoset.Valid`. -/
theorem mergeBranchAnswer_valid {n : ℕ} {acc next : Option IsoCoset}
    (hacc : ∀ a, acc = some a → a.deg = n ∧ a.Valid)
    (hnext : ∀ b, next = some b → b.deg = n ∧ b.Valid) :
    ∀ c, mergeBranchAnswer n acc next = some c → c.deg = n ∧ c.Valid := by
  intro c hc
  rcases acc with _ | a <;> rcases next with _ | b <;>
    simp only [mergeBranchAnswer, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  · exact ⟨rfl, valid_recompress_coset (hnext b rfl).1 (hnext b rfl).2⟩
  · exact ⟨rfl, valid_recompress_coset (hacc a rfl).1 (hacc a rfl).2⟩
  · obtain ⟨had, hav⟩ := hacc a rfl
    obtain ⟨hbd, hbv⟩ := hnext b rfl
    have hinv_d : a.rep.inv.deg = n := (FinPerm.inv_deg _).trans (hav.rep_deg.trans had)
    refine ⟨rfl, hav.rep_deg.trans had, hav.rep_valid, Sims.generate_deg _,
      Sims.generate_valid fun g hgm => ?_, Sims.generate_gens_length_le _⟩
    rcases List.mem_append.1 hgm with hgm | hgm
    · rcases List.mem_append.1 hgm with hgm | hgm
      · exact ⟨(hav.autGens_valid g hgm).1.trans (hav.autGens_deg.trans had),
          (hav.autGens_valid g hgm).2⟩
      · exact ⟨(hbv.autGens_valid g hgm).1.trans (hbv.autGens_deg.trans hbd),
          (hbv.autGens_valid g hgm).2⟩
    · obtain rfl := List.mem_singleton.1 hgm
      exact ⟨(FinPerm.comp_deg _ _).trans hinv_d,
        FinPerm.comp_valid (hinv_d.trans (hbv.rep_deg.trans hbd).symm)
          (FinPerm.inv_valid hav.rep_valid) hbv.rep_valid⟩

/-- **Direct-answer rule (`RunsTo.done`):** when `dispatch I = .done ans`, the trampoline resolves
`I` to `ans` in `1` step. -/
theorem RunsTo.done {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {ans : Option IsoCoset} (hd : dispatch I = .done ans) :
    RunsTo dispatch I ans 1
      (max (encTrampolineState ⟨.eval I, []⟩).length (encTrampolineState ⟨.ret ans, []⟩).length) :=
  fun st =>
    traj_one ⟨.eval I, st⟩ ⟨.ret ans, st⟩ (by simp only [trampolineStep, stepEval, hd])
      (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_left _ _) _)
      (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_right _ _) _)

/-- **Restriction rule (`RunsTo.restrict`):** when `dispatch I = .restrict` and `restrictInstance I`
runs to `ans'` in `r'` steps with overhead `B'`, `I` runs to `liftRestrictedAnswer I ans'` in
`r' + 2` steps. -/
theorem RunsTo.restrict {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {ans' : Option IsoCoset} {r' B' : ℕ} (hd : dispatch I = .restrict)
    (hsub : RunsTo dispatch (restrictInstance I) ans' r' B') :
    RunsTo dispatch I (liftRestrictedAnswer I ans') (r' + 2)
      (max (encTrampolineState ⟨.eval I, []⟩).length
        (max (B' + (2 * (encStackFrame (.restrict I)).length + 1))
          (encTrampolineState ⟨.ret (liftRestrictedAnswer I ans'), []⟩).length)) := fun st => by
  set B := max (encTrampolineState ⟨.eval I, []⟩).length
    (max (B' + (2 * (encStackFrame (.restrict I)).length + 1))
      (encTrampolineState ⟨.ret (liftRestrictedAnswer I ans'), []⟩).length)
  have hmid := traj_mono (B + (encStackFrameList st).length)
    (runsTo_pushFrame (.restrict I) hsub le_rfl st)
    (Nat.add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) _)
  have hpre := traj_cons ⟨.eval I, st⟩ (by simp only [trampolineStep, stepEval, hd])
    (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_left _ _) _) hmid
  have hdone : Traj dispatch (some ⟨.ret (liftRestrictedAnswer I ans'), st⟩)
      (some ⟨.ret (liftRestrictedAnswer I ans'), st⟩) 0 (B + (encStackFrameList st).length) :=
    ⟨rfl, fun j hj => by
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact ⟨_, rfl, by
        rw [length_encTrampolineState]
        exact Nat.add_le_add_right (le_trans (le_max_right _ _) (le_max_right _ _)) _⟩⟩
  simpa only [show 1 + r' + (1 + 0) = r' + 2 by omega] using
    traj_step_trans hpre (s₂ := ⟨.ret (liftRestrictedAnswer I ans'), st⟩) rfl hdone

private theorem seqFold_none {I : StringIsoInstance} {solve : StringIsoInstance → Option IsoCoset} :
    ∀ l : List (List ℕ),
      l.foldl (fun a w => a.bind fun c => solve (seqNextInstance I w c)) none = none
  | [] => rfl | _ :: tl => seqFold_none tl

private theorem length_encStackFrame_seq_tail (I : StringIsoInstance) (w : List ℕ)
    (ws : List (List ℕ)) :
    (encStackFrame (.seq ⟨I, ws⟩)).length ≤ (encStackFrame (.seq ⟨I, w :: ws⟩)).length := by
  enc_len [encStackFrame_apply, encStackFrame_toSum, encStackFramePayload,
    encSeqFrame_apply, encSeqFrameFields, encBlockList]

private theorem seqLoop_runsTo {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} {solve : StringIsoInstance → Option IsoCoset}
    {Good : IsoCoset → Prop} {rMax : List ℕ → ℕ} {BSub : ℕ} :
    ∀ (ws : List (List ℕ)) (acc : Option IsoCoset),
      (encTrampolineState ⟨.ret acc, []⟩).length ≤ BSub → (∀ c, acc = some c → Good c) →
      (∀ w ∈ ws, ∀ c, Good c →
        (∃ r ≤ rMax w, RunsTo dispatch (seqNextInstance I w c) (solve (seqNextInstance I w c)) r
          BSub) ∧ (∀ c', solve (seqNextInstance I w c) = some c' → Good c')) →
      ∃ r ≤ 1 + (ws.map fun w => rMax w + 1).sum,
        let finalAns := ws.foldl (fun a w => a.bind fun c => solve (seqNextInstance I w c)) acc
        ∀ st : List StackFrame,
          Traj dispatch (some ⟨.ret acc, .seq ⟨I, ws⟩ :: st⟩) (some ⟨.ret finalAns, st⟩) r
            (BSub + (2 * (encStackFrame (.seq ⟨I, ws⟩)).length + 1) + (encStackFrameList st).length)
  | [], acc, haccB, _, _ => by
    refine ⟨1, by simp only [List.map_nil, List.sum_nil, Nat.add_zero, le_refl], fun st => ?_⟩
    simpa only [List.foldl_nil] using
      traj_one ⟨.ret acc, .seq ⟨I, []⟩ :: st⟩ ⟨.ret acc, st⟩ (by cases acc <;> rfl)
        (by rw [length_encTrampolineState, length_encStackFrameList_cons]; omega)
        (by rw [length_encTrampolineState]; omega)
  | w :: ws, none, haccB, _, _ => by
    refine ⟨1, by omega, fun st => ?_⟩
    simpa only [List.foldl_cons, Option.bind_none, seqFold_none] using
      traj_one ⟨.ret none, .seq ⟨I, w :: ws⟩ :: st⟩ ⟨.ret none, st⟩ rfl
        (by rw [length_encTrampolineState, length_encStackFrameList_cons]; omega)
        (by rw [length_encTrampolineState]; omega)
  | w :: ws, some c, haccB, hgood, hsub => by
    obtain ⟨⟨r₁, hr₁, hrun₁⟩, hgood₁⟩ := hsub w List.mem_cons_self c (hgood c rfl)
    obtain ⟨r₂, hr₂, hloop₂⟩ := seqLoop_runsTo ws (solve (seqNextInstance I w c))
      hrun₁.ret_length_le hgood₁ (fun w' hw' => hsub w' (List.mem_cons_of_mem _ hw'))
    have htail := length_encStackFrame_seq_tail I w ws
    refine ⟨1 + r₁ + r₂, by simp only [List.map_cons, List.sum_cons]; omega, fun st => ?_⟩
    exact traj_trans (traj_cons ⟨.ret (some c), .seq ⟨I, w :: ws⟩ :: st⟩ rfl
        (by rw [length_encTrampolineState, length_encStackFrameList_cons]; omega)
        (runsTo_pushFrame (.seq ⟨I, ws⟩) hrun₁ (by omega) st))
      (traj_mono _ (hloop₂ st) (by omega))

/-- **Sequential-splitting rule (`RunsTo.seq`):** runs `dispatch I = .seq ⟨w₀, ws⟩` to the
sequential fold answer in at most `2 + rMax w₀ + (ws.map (fun w => rMax w + 1)).sum` steps. -/
theorem RunsTo.seq {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {w₀ : List ℕ} {ws : List (List ℕ)} {solve : StringIsoInstance → Option IsoCoset}
    {Good : IsoCoset → Prop} {rMax : List ℕ → ℕ} {BSub : ℕ}
    (hd : dispatch I = .seq ⟨w₀, ws⟩)
    (h0 : ∃ r₀ ≤ rMax w₀, RunsTo dispatch (withWindow I w₀) (solve (withWindow I w₀)) r₀ BSub)
    (hg0 : ∀ c, solve (withWindow I w₀) = some c → Good c)
    (hsub : ∀ w ∈ ws, ∀ c, Good c →
      (∃ r ≤ rMax w, RunsTo dispatch (seqNextInstance I w c) (solve (seqNextInstance I w c)) r
        BSub) ∧ (∀ c', solve (seqNextInstance I w c) = some c' → Good c')) :
    let ans₀ := solve (withWindow I w₀)
    let finalAns := ws.foldl (fun acc w => acc.bind fun c => solve (seqNextInstance I w c)) ans₀
    ∃ r ≤ 2 + rMax w₀ + (ws.map fun w => rMax w + 1).sum,
      RunsTo dispatch I finalAns r
        (max (encTrampolineState ⟨.eval I, []⟩).length
          (BSub + (2 * (encStackFrame (.seq ⟨I, ws⟩)).length + 1))) := by
  obtain ⟨r₀, hr₀, hrun₀⟩ := h0
  obtain ⟨rLoop, hrLoop, hloop⟩ := seqLoop_runsTo ws (solve (withWindow I w₀))
    hrun₀.ret_length_le hg0 hsub
  refine ⟨1 + r₀ + rLoop, by omega, fun st => ?_⟩
  set B := max (encTrampolineState ⟨.eval I, []⟩).length
    (BSub + (2 * (encStackFrame (.seq ⟨I, ws⟩)).length + 1))
  exact traj_trans
    (traj_cons ⟨.eval I, st⟩ (by simp only [trampolineStep, stepEval, hd])
      (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_left _ _) _)
      (traj_mono (B + (encStackFrameList st).length)
        (runsTo_pushFrame (.seq ⟨I, ws⟩) hrun₀ le_rfl st)
        (Nat.add_le_add_right (le_max_right _ _) _)))
    (traj_mono (B + (encStackFrameList st).length) (hloop st)
      (Nat.add_le_add_right (le_max_right _ _) _))

private theorem length_encStackFrame_branch_acc (I : StringIsoInstance) (K : PermGroupGen)
    (rs : List FinPerm) (a : Option IsoCoset) :
    2 * (encStackFrame (.branch ⟨I, K, rs, a⟩)).length + 1 ≤
      (2 * (encStackFrame (.branch ⟨I, K, rs, none⟩)).length + 1) +
        (encTrampolineState ⟨.ret a, []⟩).length := by
  enc_len [encStackFrame_apply, encStackFrame_toSum, encStackFramePayload,
    encBranchFrame_apply, encBranchFrameFields, encTrampolineState_apply, encTrampolineStateFields,
    encTrampolineMode_apply, encTrampolineMode_toSum, encTrampolineModePayload]

private theorem length_encStackFrame_branch_tail (I : StringIsoInstance) (K : PermGroupGen)
    (r : FinPerm) (rs : List FinPerm) :
    (encStackFrame (.branch ⟨I, K, rs, none⟩)).length ≤
      (encStackFrame (.branch ⟨I, K, r :: rs, none⟩)).length := by
  enc_len [encStackFrame_apply, encStackFrame_toSum, encStackFramePayload,
    encBranchFrame_apply, encBranchFrameFields]

private theorem branchLoop_runsTo {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} {K : PermGroupGen} {solve : StringIsoInstance → Option IsoCoset}
    {rMax BSub : ℕ} :
    ∀ (rs : List FinPerm) (acc ans₀ : Option IsoCoset),
      ValidAns I.deg acc → ValidAns I.deg ans₀ →
      (encTrampolineState ⟨.ret ans₀, []⟩).length ≤ BSub →
      (∀ r ∈ rs, (∃ t ≤ rMax, RunsTo dispatch (branchInstance I K r)
          (solve (branchInstance I K r)) t BSub) ∧
        ValidAns I.deg (solve (branchInstance I K r))) →
      ∃ t ≤ 1 + rs.length * (rMax + 1),
        let finalAns := (rs.map fun r => solve (branchInstance I K r)).foldl
          (mergeBranchAnswer I.deg) (mergeBranchAnswer I.deg acc ans₀)
        ∀ st : List StackFrame,
          Traj dispatch (some ⟨.ret ans₀, .branch ⟨I, K, rs, acc⟩ :: st⟩)
            (some ⟨.ret finalAns, st⟩) t
            (BSub + (2 * (encStackFrame (.branch ⟨I, K, rs, none⟩)).length + 1) +
              retStateBound I.deg + (encStackFrameList st).length)
  | [], acc, ans₀, hacc, hans₀, hansB, _ => by
    have hfa := length_encStackFrame_branch_acc I K [] acc
    have haccR := length_encTrampolineState_ret_le hacc
    have hfinR := length_encTrampolineState_ret_le (mergeBranchAnswer_valid hacc hans₀)
    refine ⟨1, by simp only [List.length_nil, zero_mul, Nat.add_zero, le_refl], fun st => ?_⟩
    simpa only [List.map_nil, List.foldl_nil] using
      traj_one ⟨.ret ans₀, .branch ⟨I, K, [], acc⟩ :: st⟩
        ⟨.ret (mergeBranchAnswer I.deg acc ans₀), st⟩ rfl
        (by rw [length_encTrampolineState, length_encStackFrameList_cons]; omega)
        (by rw [length_encTrampolineState]; omega)
  | r :: rs, acc, ans₀, hacc, hans₀, hansB, hsub => by
    set acc' := mergeBranchAnswer I.deg acc ans₀
    have hacc' := mergeBranchAnswer_valid hacc hans₀
    obtain ⟨⟨t₁, ht₁, hrun₁⟩, hval₁⟩ := hsub r List.mem_cons_self
    obtain ⟨t₂, ht₂, hloop₂⟩ := branchLoop_runsTo rs acc' (solve (branchInstance I K r))
      hacc' hval₁ hrun₁.ret_length_le (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    have hfa := length_encStackFrame_branch_acc I K (r :: rs) acc
    have hfa' := length_encStackFrame_branch_acc I K rs acc'
    have htail := length_encStackFrame_branch_tail I K r rs
    have haccR := length_encTrampolineState_ret_le hacc
    have haccR' : (encTrampolineState ⟨.ret acc', []⟩).length ≤ retStateBound I.deg :=
      length_encTrampolineState_ret_le hacc'
    refine ⟨1 + t₁ + t₂, by rw [List.length_cons]; nlinarith, fun st => ?_⟩
    simpa only [List.map_cons, List.foldl_cons] using traj_trans
      (traj_cons ⟨.ret ans₀, .branch ⟨I, K, r :: rs, acc⟩ :: st⟩ rfl
        (by rw [length_encTrampolineState, length_encStackFrameList_cons]; omega)
        (traj_mono _ (runsTo_pushFrame (.branch ⟨I, K, rs, acc'⟩) hrun₁ le_rfl st) (by omega)))
      (traj_mono _ (hloop₂ st) (by omega))

private theorem launchBranches_runsTo {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} {K : PermGroupGen} {reps : List FinPerm}
    {solve : StringIsoInstance → Option IsoCoset} {rMax BSub : ℕ}
    (hsub : ∀ r ∈ reps, (∃ t ≤ rMax, RunsTo dispatch (branchInstance I K r)
        (solve (branchInstance I K r)) t BSub) ∧
      ValidAns I.deg (solve (branchInstance I K r))) :
    let finalAns := (reps.map fun r => solve (branchInstance I K r)).foldl
      (mergeBranchAnswer I.deg) none
    ∃ t ≤ reps.length * (rMax + 1),
      ∀ st : List StackFrame,
        Traj dispatch (some (launchBranches I K reps st)) (some ⟨.ret finalAns, st⟩) t
          (BSub + (2 * (encStackFrame (.branch ⟨I, K, reps, none⟩)).length + 1) +
            retStateBound I.deg + (encStackFrameList st).length) := by
  cases reps with
  | nil =>
    refine ⟨0, Nat.zero_le _, fun st => ⟨rfl, fun j hj => ?_⟩⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    have hnone := length_encTrampolineState_ret_le (n := I.deg) (oc := none) fun _ hc => nomatch hc
    exact ⟨⟨.ret none, st⟩, rfl, by rw [length_encTrampolineState]; omega⟩
  | cons r₀ rs =>
    obtain ⟨⟨t₀, ht₀, hrun₀⟩, hval₀⟩ := hsub r₀ List.mem_cons_self
    obtain ⟨tL, htL, hloop⟩ := branchLoop_runsTo rs none (solve (branchInstance I K r₀))
      (fun _ hc => nomatch hc) hval₀ hrun₀.ret_length_le
      (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    have htail := length_encStackFrame_branch_tail I K r₀ rs
    refine ⟨t₀ + tL, by rw [List.length_cons]; nlinarith, fun st => ?_⟩
    simpa only [launchBranches, List.map_cons, List.foldl_cons] using traj_trans
      (traj_mono _ (runsTo_pushFrame (.branch ⟨I, K, rs, none⟩) hrun₀ le_rfl st) (by omega))
      (traj_mono _ (hloop st) (by omega))

/-- **Explicit subgroup-branching rule (`RunsTo.branch`):** runs `dispatch I = .branch ⟨K, reps⟩`
to the merged `mergeBranchAnswer` fold in at most `1 + reps.length * (rMax + 1)` steps. -/
theorem RunsTo.branch {dispatch : StringIsoInstance → DispatchAction} {I : StringIsoInstance}
    {K : PermGroupGen} {reps : List FinPerm} {solve : StringIsoInstance → Option IsoCoset}
    {rMax BSub : ℕ} (hd : dispatch I = .branch ⟨K, reps⟩)
    (hsub : ∀ r ∈ reps, (∃ t ≤ rMax, RunsTo dispatch (branchInstance I (capGroup K) r)
        (solve (branchInstance I (capGroup K) r)) t BSub) ∧
      ∀ c, solve (branchInstance I (capGroup K) r) = some c → c.deg = I.deg ∧ c.Valid) :
    let finalAns := (reps.map fun r => solve (branchInstance I (capGroup K) r)).foldl
      (mergeBranchAnswer I.deg) none
    ∃ r ≤ 1 + reps.length * (rMax + 1),
      RunsTo dispatch I finalAns r
        (max (encTrampolineState ⟨.eval I, []⟩).length
          (BSub + (2 * (encStackFrame (.branch ⟨I, capGroup K, reps, none⟩)).length + 1) +
            retStateBound I.deg)) := by
  obtain ⟨tL, htL, hlaunch⟩ := launchBranches_runsTo hsub
  refine ⟨1 + tL, by omega, fun st => ?_⟩
  set B := max (encTrampolineState ⟨.eval I, []⟩).length
    (BSub + (2 * (encStackFrame (.branch ⟨I, capGroup K, reps, none⟩)).length + 1) +
      retStateBound I.deg)
  exact traj_cons ⟨.eval I, st⟩ (by simp only [trampolineStep, stepEval, hd])
    (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_left _ _) _)
    (traj_mono (B + (encStackFrameList st).length) (hlaunch st)
      (Nat.add_le_add_right (le_max_right _ _) _))

private theorem iterate_stepCoset_of_trampoline {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} {K : PermGroupGen} {ct₀ : Sims.CosetTrampoline} :
    ∀ (t : ℕ) (st : List StackFrame),
      (∀ i < t, ∃ ct', Sims.cosetTrampolineStep^[i] (some ct₀) = some ct' ∧
        ct'.search.queue ≠ []) →
      ∃ ct, Sims.cosetTrampolineStep^[t] (some ct₀) = some ct ∧
        (trampolineStep dispatch)^[t] (some ⟨.coset ⟨I, K, ct₀⟩, st⟩) =
          some ⟨.coset ⟨I, K, ct⟩, st⟩
  | 0, _, _ => ⟨ct₀, rfl, rfl⟩
  | t + 1, st, hne => by
    obtain ⟨ct, hct, htr⟩ := iterate_stepCoset_of_trampoline t st
      (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    obtain ⟨ct', hct', hq⟩ := hne t (Nat.lt_succ_self t)
    rw [hct] at hct'
    cases hct'
    have hemp : ct.search.queue.isEmpty = false := by
      cases h : ct.search.queue with | nil => exact absurd h hq | cons _ _ => rfl
    refine ⟨ct.step, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hct]
      simp only [Sims.cosetTrampolineStep, hemp, Bool.false_eq_true, ↓reduceIte]
    · rw [Function.iterate_succ_apply', htr]
      simp only [trampolineStep, stepCoset, hemp, Bool.false_eq_true, ↓reduceIte]

private theorem cosetBfs_runsTo {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} (hI : I.Valid) {K : PermGroupGen} (hK_deg : K.deg = I.deg)
    (hK : K.Valid) (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI) {bound : ℕ}
    (hbound : Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound) :
    let idx := Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK)
    ∃ rBfs ≤ idx, ∃ ctEnd : Sims.CosetTrampoline, ctEnd.search.queue = [] ∧
      ctEnd.search.reps = Sims.cosetRepsBounded (Sims.generate I.group) K bound ∧
      ∀ st : List StackFrame,
        Traj dispatch (some ⟨.coset ⟨I, K, Sims.CosetTrampoline.init I.group K⟩, st⟩)
          (some ⟨.coset ⟨I, K, ctEnd⟩, st⟩) rBfs
          ((encTrampolineState ⟨.coset ⟨I, K, Sims.CosetTrampoline.init I.group K⟩, []⟩).length +
            2 * (idx * Sims.cosetStepSlack (Sims.generate I.group)) +
            (encStackFrameList st).length) := by
  intro idx
  obtain ⟨rBfs, hrBfs_le, hrBfs_ne, hrBfs_nil, hrBfs_traj, hrBfs_fin⟩ :=
    Sims.cosetTrampoline_trajectory_spec hI.group_deg hI.group_valid hK_deg hK hK_le
  obtain ⟨ctEnd, hctEnd, -, -⟩ := hrBfs_traj rBfs le_rfl
  have hctEnd_nil : ctEnd.search.queue = [] := by
    rw [Function.iterate_succ_apply', hctEnd] at hrBfs_nil
    simp only [Sims.cosetTrampolineStep] at hrBfs_nil
    split_ifs at hrBfs_nil with hq
    · exact List.isEmpty_iff.1 hq
    · exact absurd (encSilentOption_some _ ▸ hrBfs_nil) (List.cons_ne_nil _ _)
  have hne_q : ∀ i < rBfs, ∃ ct',
      Sims.cosetTrampolineStep^[i] (some (Sims.CosetTrampoline.init I.group K)) =
        some ct' ∧ ct'.search.queue ≠ [] := fun i hi => by
    obtain ⟨ct', hct', -, -⟩ := hrBfs_traj i hi.le
    refine ⟨ct', hct', fun hnil => hrBfs_ne i hi ?_⟩
    rw [Function.iterate_succ_apply', hct']
    simp only [Sims.cosetTrampolineStep, hnil, List.isEmpty_nil, ↓reduceIte, encSilentOption_none]
  refine ⟨rBfs, hrBfs_le, ctEnd, hctEnd_nil,
    by have h := hrBfs_fin bound (hrBfs_le.trans hbound); rwa [hctEnd] at h, fun st => ?_⟩
  obtain ⟨ctF, hctF, hbfs_end⟩ := iterate_stepCoset_of_trampoline (dispatch := dispatch)
    (I := I) (K := K) rBfs st hne_q
  rw [Sims.cosetTrampolineInit, hctF] at hctEnd
  cases hctEnd
  refine ⟨hbfs_end, fun j hj => ?_⟩
  obtain ⟨ct, hct, htr⟩ := iterate_stepCoset_of_trampoline (dispatch := dispatch) (I := I)
    (K := K) j st fun i hi => hne_q i (lt_of_lt_of_le hi hj)
  obtain ⟨ct', hct', -, hlen'⟩ := hrBfs_traj j hj
  rw [Sims.cosetTrampolineInit, hct] at hct'
  cases hct'
  rw [Sims.cosetTrampolineInit, encSilentOption_some, encSilentOption_some,
    List.length_cons, List.length_cons] at hlen'
  have hlen_ct : (Sims.encCosetTrampoline ct).length ≤
      (Sims.encCosetTrampoline (Sims.CosetTrampoline.init I.group K)).length +
        idx * Sims.cosetStepSlack (Sims.generate I.group) := by
    dsimp only [idx, StringIsoInstance.groupSubgroup]
    omega
  exact ⟨⟨.coset ⟨I, K, ct⟩, st⟩, htr, by
    enc_len [encTrampolineState_apply, encTrampolineStateFields, encTrampolineMode_apply,
      encTrampolineMode_toSum, encTrampolineModePayload, encCosetFrame_apply,
      encCosetFrameFields]⟩

/-- **Incremental coset-BFS + branching rule (`RunsTo.cosetBranch`):** steps
`Sims.CosetTrampoline` one BFS tick at a time and branches over `Sims.cosetRepsBounded`, taking at
most `2 + idx + idx * (rMax + 1)` steps. -/
theorem RunsTo.cosetBranch {dispatch : StringIsoInstance → DispatchAction}
    {I : StringIsoInstance} (hI : I.Valid) {K : PermGroupGen} (hK_deg : K.deg = I.deg)
    (hK : K.Valid) (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI)
    (hd : dispatch I = .cosetBranch K) {bound : ℕ}
    (hbound : Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound)
    {solve : StringIsoInstance → Option IsoCoset} {rMax BSub : ℕ}
    (hsub : ∀ r ∈ Sims.cosetRepsBounded (Sims.generate I.group) (capGroup K) bound,
      (∃ t ≤ rMax, RunsTo dispatch (branchInstance I (capGroup K) r)
          (solve (branchInstance I (capGroup K) r)) t BSub) ∧
        ∀ c, solve (branchInstance I (capGroup K) r) = some c → c.deg = I.deg ∧ c.Valid) :
    let K' := capGroup K
    let reps := Sims.cosetRepsBounded (Sims.generate I.group) K' bound
    let finalAns := (reps.map fun r => solve (branchInstance I K' r)).foldl
      (mergeBranchAnswer I.deg) none
    let idx := Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK)
    ∃ r ≤ 2 + idx + idx * (rMax + 1),
      RunsTo dispatch I finalAns r
        (max (encTrampolineState ⟨.eval I, []⟩).length
          (max ((encTrampolineState
                ⟨.coset ⟨I, K', Sims.CosetTrampoline.init I.group K'⟩, []⟩).length +
              2 * (idx * Sims.cosetStepSlack (Sims.generate I.group)))
            (BSub + (2 * (encStackFrame (.branch ⟨I, K', reps, none⟩)).length + 1) +
              retStateBound I.deg))) := by
  intro K' reps finalAns idx
  have hK'_eq := toSubgroupAt_capGroup hK_deg hK
  have hG'_eq := Sims.toSubgroupAt_generate hI.group_deg hI.group_valid
  have hreps_len : reps.length = idx := by
    have h := Sims.cosetRepsBounded_length_eq_index
      ((Sims.generate_deg I.group).trans hI.group_deg)
      (Sims.generate_valid hI.group_valid) ((capGroup_deg K).trans hK_deg) (capGroup_valid hK)
      (by simpa only [StringIsoInstance.groupSubgroup, hG'_eq, hK'_eq] using hK_le)
      (by simpa only [StringIsoInstance.groupSubgroup, hG'_eq, hK'_eq] using hbound)
    simpa only [idx, StringIsoInstance.groupSubgroup, hG'_eq, hK'_eq] using h
  obtain ⟨rBfs, hrBfs_le, ctEnd, hctEnd_nil, hctEnd_reps, hbfs⟩ :=
    cosetBfs_runsTo (dispatch := dispatch) hI ((capGroup_deg K).trans hK_deg) (capGroup_valid hK)
      (hK'_eq.symm ▸ hK_le) (hK'_eq.symm ▸ hbound)
  rw [hK'_eq] at hrBfs_le hbfs
  obtain ⟨tL, htL, hlaunch⟩ := launchBranches_runsTo hsub
  refine ⟨1 + rBfs + (1 + tL), ?_, fun st => ?_⟩
  · have hmul := Nat.mul_le_mul_right (rMax + 1) hreps_len.le
    dsimp only [reps, K'] at hmul
    omega
  set B := max (encTrampolineState ⟨.eval I, []⟩).length
    (max ((encTrampolineState ⟨.coset ⟨I, K', Sims.CosetTrampoline.init I.group K'⟩, []⟩).length +
        2 * (idx * Sims.cosetStepSlack (Sims.generate I.group)))
      (BSub + (2 * (encStackFrame (.branch ⟨I, K', reps, none⟩)).length + 1) + retStateBound I.deg))
  have hpart1 := traj_cons ⟨.eval I, st⟩ (by simp only [trampolineStep, stepEval, hd])
    (by rw [length_encTrampolineState]; exact Nat.add_le_add_right (le_max_left _ _) _)
    (traj_mono (B + (encStackFrameList st).length) (hbfs st)
      (Nat.add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) _))
  exact traj_step_trans hpart1
    (by
      simp only [trampolineStep, stepCoset, hctEnd_nil, List.isEmpty_nil, ↓reduceIte, hctEnd_reps])
    (traj_mono (B + (encStackFrameList st).length) (hlaunch st)
      (Nat.add_le_add_right (le_trans (le_max_right _ _) (le_max_right _ _)) _))

/-- **Generic `iterateWhile` certification theorem:** any `ComputableInPolyTime` dispatcher whose
valid trajectories satisfy `RunsTo` certifies `solve` on a multi-tape TM in time
`c * (r I + 1) * (B I + |enc I| + 1) ^ d` and space `c * (B I + |enc I| + 1) ^ d`. -/
theorem exists_computableInTimeAndSpace_trampoline
    {dispatch : StringIsoInstance → DispatchAction}
    (hdisp : ComputableInPolyTime dispatch encStringIsoInstance encDispatchAction)
    {solve : StringIsoInstance → Option IsoCoset} {r B : StringIsoInstance → ℕ}
    (hinvalid : ∀ I, ¬ I.Valid → solve I = none)
    (hrun : ∀ I, I.Valid → RunsTo dispatch I (solve I) (r I) (B I)) :
    ∃ c d, ComputableInTimeAndSpace solve encStringIsoInstance encOptionIsoCoset
      (fun I => c * (r I + 1) * (B I + (encStringIsoInstance I).length + 1) ^ d)
      (fun I => c * (B I + (encStringIsoInstance I).length + 1) ^ d) := by
  let K₀ := (encOptionTrampolineState (some ⟨.ret none, []⟩)).length + 1
  let r' (I : StringIsoInstance) : ℕ := if I.Valid then r I else 0
  let l' (I : StringIsoInstance) : ℕ := B I + K₀
  have hval (I : StringIsoInstance) (hI : I.Valid) : trampolineInit I = some ⟨.eval I, []⟩ :=
    ite_eq_left ((StringIsoInstance.isValid_eq_true_iff I).2 hI)
  have hinv (I : StringIsoInstance) (hI : ¬ I.Valid) : trampolineInit I = some ⟨.ret none, []⟩ :=
    ite_eq_right fun h => hI ((StringIsoInstance.isValid_eq_true_iff I).1 h)
  have hl' (I : StringIsoInstance) (t : ℕ) (ht : t ≤ r' I) :
      (encOptionTrampolineState ((trampolineStep dispatch)^[t] (trampolineInit I))).length ≤
        l' I := by
    by_cases hI : I.Valid
    · obtain ⟨s, hs, hl⟩ := (hrun I hI []).2 t (by simpa only [r', hI, ↓reduceIte] using ht)
      rw [hval I hI, hs, encSilentOption_some, List.length_cons]
      simp only [Cslib.Encoding.encList_nil, List.length_nil, Nat.add_zero] at hl
      dsimp only [l', K₀]
      omega
    · obtain rfl : t = 0 := Nat.eq_zero_of_le_zero (by simpa only [r', hI, ↓reduceIte] using ht)
      rw [Function.iterate_zero, id_eq, hinv I hI]
      dsimp only [l', K₀]
      omega
  have hne' (I : StringIsoInstance) (t : ℕ) (ht : t < r' I) :
      encOptionTrampolineState ((trampolineStep dispatch)^[t + 1] (trampolineInit I)) ≠ [] := by
    by_cases hI : I.Valid
    · obtain ⟨s, hs, -⟩ := (hrun I hI []).2 (t + 1)
        (Nat.succ_le_of_lt (by simpa only [r', hI, ↓reduceIte] using ht))
      rw [hval I hI, hs, encSilentOption_some]
      exact List.cons_ne_nil _ _
    · exact absurd (by simpa only [r', hI, ↓reduceIte] using ht) (Nat.not_lt_zero _)
  have hnil' (I : StringIsoInstance) :
      encOptionTrampolineState ((trampolineStep dispatch)^[r' I + 1] (trampolineInit I)) = [] := by
    by_cases hI : I.Valid
    · rw [show r' I = r I from ite_eq_left hI, Function.iterate_succ_apply', hval I hI,
        (hrun I hI []).1]
      rfl
    · rw [show r' I = 0 from ite_eq_right hI, Nat.zero_add, Function.iterate_one, hinv I hI]
      rfl
  obtain ⟨c₀, d₀, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile
    (computableInPolyTime_trampolineInit id') (computableInPolyTime_trampolineStep hdisp)
    computableInPolyTime_trampolineFin hl' hne' hnil'
  have hfun : (fun I => trampolineFin ((trampolineStep dispatch)^[r' I] (trampolineInit I))) =
      solve := funext fun I => by
    by_cases hI : I.Valid
    · rw [show r' I = r I from ite_eq_left hI, hval I hI, (hrun I hI []).1]
      rfl
    · rw [show r' I = 0 from ite_eq_right hI, Function.iterate_zero, id_eq, hinv I hI,
        hinvalid I hI]
      rfl
  rw [hfun] at hcomp
  have hpow (I : StringIsoInstance) : (l' I + (encStringIsoInstance I).length + 1) ^ d₀ ≤
      (K₀ + 1) ^ d₀ * (B I + (encStringIsoInstance I).length + 1) ^ d₀ :=
    (mul_pow (K₀ + 1) _ d₀).symm ▸ Nat.pow_le_pow_left (by dsimp only [l']; nlinarith) d₀
  refine ⟨c₀ * (K₀ + 1) ^ d₀, d₀, ComputableInTimeAndSpace.mono hcomp (fun I => ?_) (fun I => ?_)⟩
  · have hrle : r' I + 1 ≤ r I + 1 := by dsimp only [r']; split_ifs <;> omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left c₀ hrle) (hpow I)).trans_eq (by ring)
  · exact (Nat.mul_le_mul_left c₀ (hpow I)).trans_eq (by ring)

end Cslib.Algorithms.GraphIsomorphism.Babai.Luks
