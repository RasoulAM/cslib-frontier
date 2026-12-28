/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowEstimateDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.TestBranch

/-!
# The guarded row estimate as a digit procedure

The digit of a row estimate (`rowEstimateDigit`) asks the output request of the task
(`RowTaskData.estimateRequest`). The request is present if the task is open at its rank, and is a
preparation, a score or fits its terminal; its branch is the correction bit. The procedure tests
these by primitives on the fields of the task in its registers (`primFoldBody`): the open test
subtracts the parts of the cost from the budget, so every value stays below the budget. The fit
of the terminal is a test procedure. A present request asks the row output, or for a correction
the compiled narrow product of the row output, the incoming gate and the terminal multiplier.

## Main definitions

* `RowEstimateProcs`, `RowEstimateProcs.Wired`: the procedures of the estimate and their bodies.
* `estimateOpen`: the open test of the task in the registers.

## Main results

* `rowEstimate_digitProc`: from procedures of the three operands and of the fit test, the entry
  answers the digits of the row estimate of the call.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-- **The procedures of the row estimate.** -/
structure RowEstimateProcs where
  /-- The entry: the open test, then the branch. -/
  top : ℕ
  /-- The open test. -/
  topen : ℕ
  /-- The primitives of the open test. -/
  ko : Fin 5 → ℕ
  /-- The branch on a preparation or a score. -/
  br : ℕ
  /-- The test of a preparation or a score. -/
  tps : ℕ
  /-- The primitive of that test. -/
  kps : ℕ
  /-- The fit gate. -/
  fit : ℕ
  /-- The fit test. -/
  tfit : ℕ
  /-- The branch on the correction bit. -/
  sel : ℕ
  /-- The correction test. -/
  tcor : ℕ
  /-- The primitive of that test. -/
  kc : ℕ
  /-- The nodes of the narrow product. -/
  narrow : List ℕ → ℕ
  /-- The leaves of the narrow product; the leaf `row` is the row output. -/
  lf : NarrowOutputInput → ℕ

/-- The primitives of the open test on the registers `A` of the task and the budget. -/
@[expose] def RowEstimateProcs.openPrims (V : RowEstimateProcs) (A : RowArgIdx) :
    List (ℕ × ℕ) :=
  [(A.task.kind, V.ko 0), (A.task.roles, V.ko 1), (A.task.stage, V.ko 2), (A.task.a, V.ko 3),
    (A.task.u, V.ko 3), (A.budget, V.ko 4)]

/-- **The bodies of the row estimate** in the program `Q`, for the task in the registers `A`, the
alphabet bound `m`, the rounds and the budget factor `A₀`. The open test starts with the budget
and subtracts the cost of the kind, of the preparation, of the stage and of the two exponents;
the row output is the leaf `row` of the narrow product. -/
structure RowEstimateProcs.Wired (V : RowEstimateProcs) (Q : WithCalls) (A : RowArgIdx)
    (pl m rounds A₀ : ℕ) : Prop where
  top : Q.body V.top = gateBody V.topen V.br
  topen : Q.body V.topen = primFoldBody A.budget (V.openPrims A)
  ko₀ : PrimComputes Q (V.ko 0) fun a κ =>
    a - 16 * A₀ * (1 + (RowCall.kindOfCode m κ).depth rounds)
  ko₁ : PrimComputes Q (V.ko 1) fun a r => a - 16 * A₀ * if decide (r / 9 = 1) then 0 else 1
  ko₂ : PrimComputes Q (V.ko 2) fun a i => a - 16 * A₀ * (stageLag rounds * i)
  ko₃ : PrimComputes Q (V.ko 3) fun a e => a - 32 * e
  ko₄ : PrimComputes Q (V.ko 4) fun a _ => if a = 0 then 0 else 1
  br : Q.body V.br = testBranchBody V.tps V.fit V.sel
  tps : Q.body V.tps = primFoldBody A.task.kind [(A.task.roles, V.kps)]
  kps : PrimComputes Q V.kps fun κ r =>
    if r / 9 = 1 ∨ (RowCall.kindOfCode m κ).isScore = true then 1 else 0
  fit : Q.body V.fit = gateBody V.tfit V.sel
  sel : Q.body V.sel = testBranchBody V.tcor (V.lf .row) (V.narrow [])
  tcor : Q.body V.tcor = primFoldBody A.task.kind [(A.task.kind, V.kc)]
  kc : PrimComputes Q V.kc fun _ κ => if (RowCall.kindOfCode m κ).isCorrection then 1 else 0
  narrow : Compiled Q pl V.narrow V.lf [] narrowOutputExpr

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- **The open test of the estimate**: the task of the call in the registers is open at its rank,
at the budget in its register. -/
@[expose] def estimateOpen (A : RowArgIdx) (m rounds A₀ : ℕ) (Y : RowCallIdx)
    (g : List ℕ) : Bool :=
  (A.call m Y g).task.isOpen rounds A₀ (g.getD A.budget 0)

/-- The open fold answers the open test. -/
private theorem openPrims_fold {V : RowEstimateProcs} {A : RowArgIdx} {m rounds A₀ : ℕ}
    (hV : V.Wired Q A pl m rounds A₀) (Y : RowCallIdx) (g : List ℕ) :
    primFold Q w g (V.openPrims A) (g.getD A.budget 0) =
      if estimateOpen A m rounds A₀ Y g then 1 else 0 := by
  simp only [primFold, RowEstimateProcs.openPrims, List.foldl_cons, List.foldl_nil, hV.ko₀,
    hV.ko₁, hV.ko₂, hV.ko₃, hV.ko₄, List.getD_cons_zero, List.getD_cons_succ, estimateOpen,
    RowTaskData.isOpen, RowTaskData.rank, Open, RowArgIdx.call, RowCall.ofArgs, RowTaskArgs.task,
    RowTaskArgs.map]
  by_cases hr : g.getD A.task.roles 0 / 9 = 1 <;>
    simp only [hr, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one, Nat.mul_zero, decide_eq_true_eq] <;>
    split_ifs <;> omega

/-- The digits of a present request in the branch of its correction bit. -/
private noncomputable def selDigits (A : RowArgIdx) (m : ℕ) (Y : RowCallIdx)
    (op : List ℕ → NarrowOutputInput → ℕ → Dig) (g : List ℕ) (t : ℕ) : ℤ :=
  (if (A.call m Y g).task.kind.isCorrection then narrowOutputExpr.digits (op g) t
    else op g .row t).val

/-- **The branch on the correction bit** answers the row output, or for a correction the narrow
product, wherever `Ok` holds. The leaves other than the row output are asked only for a
correction. -/
private theorem sel_digitProc {V : RowEstimateProcs} {A : RowArgIdx} {Y : RowCallIdx}
    {m rounds A₀ J J' D b B s : ℕ} {Ok : List ℕ → Prop}
    {op : List ℕ → NarrowOutputInput → ℕ → Dig} (hV : V.Wired Q A pl m rounds A₀)
    (hrow : DigitProc Q w W G pl (V.lf .row) Ok (fun g t => (op g .row t).val) J D b)
    (hlf : ∀ i, DigitProc Q w W G pl (V.lf i)
      (fun g => Ok g ∧ (A.call m Y g).task.kind.isCorrection = true) (fun g t => (op g i t).val)
      J D b)
    (hx : ∀ g, Ok g → (A.call m Y g).task.kind.isCorrection = true →
      ∀ i, |streamVal fun t => (op g i t).val| ≤ 1)
    (hG : ∀ g, Ok g → ∀ j ≤ J', width (write g pl j) ≤ G)
    (hk : ∀ g, Ok g → g.getD A.task.kind 0 < 2 ^ s) (hpl : pl ≠ A.task.kind)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hWs : 2 * (2 * s + 1) ≤ W)
    (hs : 2 ≤ 2 ^ s) (hJ : J' + exprNeed narrowOutputExpr ≤ J) :
    DigitProc Q w W G pl V.sel Ok (selDigits A m Y op) J' D
      (b + exprCost D narrowOutputExpr + 4) := by
  have hW12 : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ W :=
    (by decide : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ 36).trans (by omega)
  have hcor : TestProc Q w W G pl V.tcor Ok
      (fun g => (A.call m Y g).task.kind.isCorrection) J' 0 :=
    primFoldBody_valProc (s := s) hV.tcor (fun g _ => by
      simp only [primFold, List.foldl_cons, List.foldl_nil, hV.kc, List.getD_cons_zero,
        List.getD_cons_succ]
      rfl) hG
      (fun g h => ⟨hk g h, by simpa using hk g h⟩)
      ⟨hpl, by simpa using hpl⟩ (fun e he a b ha _ => by
        simp only [List.mem_singleton] at he
        subst he
        rw [hV.kc]
        dsimp only
        split_ifs <;> omega) hWs
  have hn := Compiled.digitProc (L := fun _ => True) (fun i _ => hlf i) hD
    (fun _ h _ hj => (hlf .row).width_write_le h hj) hW hB narrowOutputExpr [] J'
    ⟨trivial, trivial, trivial⟩ hV.narrow
    (fun g h => ⟨hx g h.1 h.2 .row, hx g h.1 h.2 .gate, hx g h.1 h.2 .multiplier⟩) hJ
  have h₀ := ((hrow.le (show J' ≤ J by omega)).mono
    (show b ≤ b + exprCost D narrowOutputExpr by omega)).of_imp
    (Ok' := fun g => Ok g ∧ (A.call m Y g).task.kind.isCorrection = false) (fun g h => h.1)
  refine (testBranchBody_digitProc hV.sel hcor (h₀.congr fun g h => ?_) (hn.congr fun g h => ?_)
    (fun g _ => isSignedStream_val _) hW12).mono (by omega)
  · funext t
    simp [h.2]
  · funext t
    simp [h.2]

/-- **The guarded row estimate.** Let the task `τf` agree with the registers in the fields that the
open, score and correction tests read (`hτ`); the environment `σf` and the position `yf` enter only
the fit of the terminal, which `tfit` tests. Each procedure is asked only where the entry runs it.
Where the task of the registers is open (`estimateOpen`) and neither a preparation nor a score, let
`tfit` test the fit of the terminal of `τf` at the position `yf`. Where it is open and a
preparation, a score or fits, let the leaf `row` answer the row output; there, for a correction, let
the leaves of the narrow product answer the row output, the incoming gate and the terminal
multiplier `op` in `[-1, 1]`. With the six registers that the tests read below `2 ^ s` (`hsm`) and
apart from the place register (`hpl`), and the place requests in the width `G` (`hG`), the entry
answers the digits of the row estimate of `τf` at the budget in its register. -/
theorem rowEstimate_digitProc {V : RowEstimateProcs} {A : RowArgIdx} {Y : RowCallIdx}
    {m rounds A₀ P J J' D b n B s : ℕ} {Ok : List ℕ → Prop} {τf : List ℕ → RowTaskData m}
    {σf : List ℕ → EnvData 3} {yf : List ℕ → ℕ} {op : List ℕ → NarrowOutputInput → ℕ → Dig}
    (hV : V.Wired Q A pl m rounds A₀)
    (hτ : ∀ g, Ok g → (τf g).kind = (A.call m Y g).task.kind ∧
      (τf g).prep = (A.call m Y g).task.prep ∧ (τf g).stage = (A.call m Y g).task.stage ∧
      (τf g).frame.a = (A.call m Y g).task.frame.a ∧ (τf g).frame.u = (A.call m Y g).task.frame.u)
    (hlf : ∀ i, DigitProc Q w W G pl (V.lf i) (fun g => Ok g ∧
      estimateOpen A m rounds A₀ Y g = true ∧ ((A.call m Y g).task.prep ||
        (A.call m Y g).task.kind.isScore ||
          (τf g).frame.terminalFits P m (τf g).frame.t [] (σf g) (yf g)) = true ∧
      (i = .row ∨ (A.call m Y g).task.kind.isCorrection = true)) (fun g t => (op g i t).val) J D b)
    (hx : ∀ g, Ok g → estimateOpen A m rounds A₀ Y g = true → ((A.call m Y g).task.prep ||
      (A.call m Y g).task.kind.isScore ||
        (τf g).frame.terminalFits P m (τf g).frame.t [] (σf g) (yf g)) = true →
      (A.call m Y g).task.kind.isCorrection = true →
      ∀ i, |streamVal fun t => (op g i t).val| ≤ 1)
    (hfit : TestProc Q w W G pl V.tfit (fun g => Ok g ∧ estimateOpen A m rounds A₀ Y g = true ∧
      ((A.call m Y g).task.prep || (A.call m Y g).task.kind.isScore) = false)
      (fun g => (τf g).frame.terminalFits P m (τf g).frame.t [] (σf g) (yf g)) J' n)
    (hG : ∀ g, Ok g → ∀ j ≤ J', width (write g pl j) ≤ G)
    (hsm : ∀ g, Ok g → ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u,
      A.budget], g.getD r 0 < 2 ^ s)
    (hpl : ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u, A.budget],
      pl ≠ r)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hWs : 2 * (2 * s + 1) ≤ W)
    (hJ : J' + exprNeed narrowOutputExpr ≤ J) :
    DigitProc Q w W G pl V.top Ok (fun g t => (rowEstimateDigit
      ((τf g).estimateRequest P rounds A₀ (g.getD A.budget 0) (σf g) (yf g) t) (op g)).val) J' D
      (b + exprCost D narrowOutputExpr + n + 16) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpl
  obtain ⟨hpk, hpr, hpi, hpa, hpu, hpb⟩ := hpl
  obtain ⟨s, hsm, hWs, hs⟩ : ∃ t, (∀ g, Ok g → ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage,
      A.task.a, A.task.u, A.budget], g.getD r 0 < 2 ^ t) ∧ 2 * (2 * t + 1) ≤ W ∧ 2 ≤ 2 ^ t :=
    ⟨max s 1, fun g h r q => (hsm g h r q).trans_le (Nat.pow_le_pow_right two_pos (le_max_left ..)),
      by omega, Nat.pow_le_pow_right (n := 2) two_pos (le_max_right s 1)⟩
  have hW12 : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ W :=
    (by decide : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ 36).trans (by omega)
  set ps : List ℕ → Bool := fun g => (A.call m Y g).task.prep || (A.call m Y g).task.kind.isScore
  set ft : List ℕ → Bool := fun g => (τf g).frame.terminalFits P m (τf g).frame.t [] (σf g) (yf g)
  set Ok₀ : List ℕ → Prop := fun g => Ok g ∧ estimateOpen A m rounds A₀ Y g = true
  have hsel := sel_digitProc (Y := Y) (Ok := fun g => Ok₀ g ∧ (ps g || ft g) = true) hV
    ((hlf .row).of_imp fun g h => ⟨h.1.1, h.1.2, h.2, .inl rfl⟩)
    (fun i => (hlf i).of_imp fun g h => ⟨h.1.1.1, h.1.1.2, h.1.2, .inr h.2⟩)
    (fun g h hc => hx g h.1.1 h.1.2 h.2 hc) (fun g h => hG g h.1.1)
    (fun g h => hsm g h.1.1 _ List.mem_cons_self) hpk hD hW hB hWs hs hJ
  have hps : TestProc Q w W G pl V.tps Ok ps J' 0 :=
    primFoldBody_valProc (s := s) hV.tps (fun g _ => by
      have hp : (A.call m Y g).task.prep = decide (g.getD A.task.roles 0 / 9 = 1) := rfl
      have hk : (A.call m Y g).task.kind = RowCall.kindOfCode m (g.getD A.task.kind 0) := rfl
      simp only [primFold, List.foldl_cons, List.foldl_nil, hV.kps, List.getD_cons_zero,
        List.getD_cons_succ, ps, Bool.or_eq_true, decide_eq_true_eq, hp, hk])
      hG (fun g h => ⟨hsm g h _ (by simp), by simpa using hsm g h _ (by simp)⟩)
      ⟨hpk, by simpa using hpr⟩ (fun e he a b ha _ => by
        obtain rfl := List.mem_singleton.1 he
        simp only [hV.kps]
        split_ifs <;> omega) hWs
  have hopen : TestProc Q w W G pl V.topen Ok (estimateOpen A m rounds A₀ Y) J' 0 :=
    primFoldBody_valProc (s := s) hV.topen (fun g _ => openPrims_fold hV Y g) hG
      (fun g h => ⟨hsm g h _ (by simp), fun e he => hsm g h _ (by
        simpa [RowEstimateProcs.openPrims] using List.mem_map_of_mem (f := Prod.fst) he)⟩)
      ⟨hpb, by simpa [RowEstimateProcs.openPrims] using ⟨hpk, hpr, hpi, hpa, hpu, hpb⟩⟩
      (fun e he a b ha _ => by
        simp only [RowEstimateProcs.openPrims, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hV.ko₀, hV.ko₁, hV.ko₂, hV.ko₃, hV.ko₄, List.getD_cons_zero,
            List.getD_cons_succ] <;> (try split_ifs) <;> omega) hWs
  have hss : ∀ g, IsSignedStream (selDigits A m Y op g) := fun g => isSignedStream_val _
  have hfitP := gateBody_digitProc (Ok := fun g => Ok₀ g ∧ ps g = false) (T := ft) hV.fit
    (fun g h => hfit g ⟨h.1.1, h.1.2, h.2⟩)
    (hsel.of_imp fun g h => ⟨h.1.1, by simp [h.1.2, h.2]⟩) (fun g _ _ => hss g) hW12
  set xb : List ℕ → ℕ → ℤ := fun g j =>
    if ps g then selDigits A m Y op g j else if ft g then selDigits A m Y op g j else 0
  have hxb : ∀ g, Ok g → IsSignedStream (xb g) := fun g _ j => by
    simp only [xb]
    split_ifs <;> first | exact hss g j | norm_num [IsSignedDigit]
  have hbr := testBranchBody_digitProc (Ok := Ok₀) (x := xb) hV.br (fun g h => hps g h.1)
    (hfitP.congr fun g h => funext fun j => by simp [xb, h.2])
    ((hsel.mono (show _ ≤ max (b + exprCost D narrowOutputExpr + 4) n + 4 by omega)).of_imp
      (Ok' := fun g => Ok₀ g ∧ ps g = true) (fun g h => ⟨h.1, by simp [h.2]⟩)
      |>.congr fun g h => funext fun j => by simp [xb, h.2]) (fun g h => hxb g h.1) hW12
  refine ((gateBody_digitProc hV.top hopen hbr
    (fun g h _ => hxb g h) hW12).mono (by omega)).congr fun g h => funext fun t => ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hτ g h
  have ho : (τf g).isOpen rounds A₀ (g.getD A.budget 0) = estimateOpen A m rounds A₀ Y g := by
    unfold estimateOpen RowTaskData.isOpen RowTaskData.rank
    rw [h₁, h₂, h₃, h₄, h₅]
  rw [RowTaskData.estimateRequest_eq, ho, h₁, h₂]
  simp only [xb, ps, ft, selDigits]
  split_ifs <;> simp_all [rowEstimateDigit_some, rowEstimateDigit_none, zeroDig]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
