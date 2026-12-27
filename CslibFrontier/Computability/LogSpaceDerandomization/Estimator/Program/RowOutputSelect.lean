/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskOutputDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.PrimSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The selection of the row output by the task

The row output expression of a task (`RowTaskData.outputExpr`) is one of finitely many fixed
expressions, selected by two small codes (`RowTaskData.outputExpr_eq_select`): the first from the
kind and the preparation bit, the second from the bin exponent and the stage. A program sets each
code by a primitive on two registers of the task (`withPrimsBody`) and switches on it
(`switch_digitProc`), first on the first code, then on the second.

## Main definitions

* `RowOutputSelect`, `RowOutputSelect.Wired`: the procedures of the two switches and their
  bodies.

## Main results

* `rowOutputSelect_digitProc`: if the leaf of the codes `j` and `k` answers the digits of the
  expression `selectOutputExpr … j k` over some operands, the entry answers the digits of the
  output expression of the task of the call.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- The procedures and registers of the selection of the row output. -/
structure RowOutputSelect where
  /-- The entry: set the first code and switch on it. -/
  top : ℕ
  /-- The global register of the first code. -/
  f₁ : ℕ
  /-- The global register of the second code. -/
  f₂ : ℕ
  /-- The primitive of the first code. -/
  k₁ : ℕ
  /-- The primitive of the second code. -/
  k₂ : ℕ
  /-- The chain of the switch on the first code. -/
  s₁ : ℕ → ℕ
  /-- The case of the first code `j`: set the second code and switch on it. -/
  d₁ : ℕ → ℕ
  /-- The chain of the switch on the second code in the case `j`. -/
  s₂ : ℕ → ℕ → ℕ
  /-- The leaf of the codes `j` and `k`. -/
  e : ℕ → ℕ → ℕ

/-- The bodies of the selection, for the task in the registers `A` and the alphabet bound `m`. -/
structure RowOutputSelect.Wired (V : RowOutputSelect) (Q : WithCalls) (A : RowArgIdx) (m : ℕ) :
    Prop where
  top : Q.body V.top = withPrimsBody [(V.f₁, V.k₁)] A.task.kind A.task.roles (V.s₁ 0)
  k₁ : PrimComputes Q V.k₁ fun κ r =>
    RowTaskData.outputCode (RowCall.kindOfCode m κ) (decide (r / 9 = 1))
  s₁ : ∀ j < 5, Q.body (V.s₁ j) = rangeBody V.f₁ j (V.d₁ j) (V.s₁ (j + 1))
  s₁R : V.s₁ 5 = V.d₁ 5
  d₁ : ∀ j ≤ 5, Q.body (V.d₁ j) = withPrimsBody [(V.f₂, V.k₂)] A.task.a A.task.stage (V.s₂ j 0)
  k₂ : PrimComputes Q V.k₂ binCode
  s₂ : ∀ j ≤ 5, ∀ k < 3, Q.body (V.s₂ j k) = rangeBody V.f₂ k (V.e j k) (V.s₂ j (k + 1))
  s₂R : ∀ j ≤ 5, V.s₂ j 3 = V.e j 3

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- **A switch on a code set by a primitive.** The entry `p` sets the global register `fr` to
the code `f` of the registers `ra` and `rb` and switches on it, so it answers the digits of the
case of the code. -/
private theorem codeSwitch_digitProc {p k ra rb fr R J D b L sb : ℕ} {f : ℕ → ℕ → ℕ}
    {s d : ℕ → ℕ} {Ok : List ℕ → Prop} {sel : ℕ → List ℕ → ℕ → Dig}
    (hp : Q.body p = withPrimsBody [(fr, k)] ra rb (s 0)) (hk : PrimComputes Q k f)
    (hs : ∀ j < R, Q.body (s j) = rangeBody fr j (d j) (s (j + 1))) (hR : s R = d R)
    (hd : ∀ j ≤ R, DigitProc Q w W G pl (d j)
      (fun g => Ok g ∧ f (g.getD ra 0) (g.getD rb 0) = j) (fun g t => (sel j g t).val) J D b)
    (hf : ∀ u v, f u v ≤ R) (hR12 : R ≤ 12)
    (hOk : ∀ g v, Ok g → v ≤ R → Ok (write g fr v) ∧ ∀ j, sel j (write g fr v) = sel j g)
    (hsm : ∀ g, Ok g → Small L sb g ∧ fr < g.length) (hra : ra ≠ fr) (hrb : rb ≠ fr)
    (hfp : fr ≠ pl) (hrap : ra ≠ pl) (hrbp : rb ≠ pl) (hL : pl < L) (hJ : J < 2 ^ sb)
    (hs16 : 16 ≤ 2 ^ sb) (hW : 4 * (2 * sb + 1) ≤ W) (hG : L * (2 * sb + 1) ≤ G) :
    DigitProc Q w W G pl p Ok (fun g t => (sel (f (g.getD ra 0) (g.getD rb 0)) g t).val) J D
      (b + 4 * R + 4 * (2 * sb + 1) + 1) := by
  have hsb : 4 ≤ sb := by
    by_contra h
    have : 2 ^ sb ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hW12 : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ W :=
    (by decide : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ 36).trans (by omega)
  have hsw := switch_digitProc (P := Q) (w := w) (W := W) (G := G) (J := J) (D := D) (b := b)
    (V := 12) (d := d) (Ok := fun g => Ok g ∧ g.getD fr 0 = f (g.getD ra 0) (g.getD rb 0))
    (x := fun g t => (sel (g.getD fr 0) g t).val) hs hR hfp.symm
    (fun j hj g hg => by
      have h := hd j hj g ⟨hg.1.1, hg.1.2 ▸ hg.2⟩
      simpa only [hg.2] using h) (fun g h => h.2 ▸ hf _ _) (fun g _ => isSignedStream_val _)
    hR12 le_rfl hW12
  refine (withPrimsBody_digitProc (L := L) (s := sb) (l := [(fr, k)])
    (x := fun g t => sel (g.getD fr 0) g t) hp hsw (fun g h => ?_) (fun g h => ?_)
    (by simpa using hfp) hrap hrbp hL hJ hs16 (by simpa using hW) hG).congr fun g h => ?_
  · have hv := hf (g.getD ra 0) (g.getD rb 0)
    simp only [List.map_cons, List.map_nil, writes, hk, List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨(hOk g _ h hv).1, ?_⟩
    rw [getD_write_self, getD_write_ne hra, getD_write_ne hrb]
  · refine ⟨(hsm g h).1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, hk, List.getD_cons_zero,
      List.getD_cons_succ]
    exact ⟨(hsm g h).2, (hf _ _).trans_lt (by omega)⟩
  · funext t
    simp only [List.map_cons, List.map_nil, writes, hk, getD_write_self, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [(hOk g _ h (hf _ _)).2]

/-- **The selection of the row output.** Let the leaf of the codes `j ≤ 5` and `k ≤ 3` answer
the digits of `selectOutputExpr … j k` over the operands `x`. If writing either code register
keeps the requests and the operands, the entry answers the digits of the output expression of the
task of the call, at the cost of the two primitive frames and the two switches. -/
theorem rowOutputSelect_digitProc {V : RowOutputSelect} {A : RowArgIdx} {Y : RowCallIdx}
    {m s c ζBits rounds J D b L sb : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → RowOutputInput → ℕ → Dig} (hV : V.Wired Q A m)
    (he : ∀ j ≤ 5, ∀ k ≤ 3, DigitProc Q w W G pl (V.e j k) Ok
      (fun g t => ((selectOutputExpr m s c ζBits rounds j k).digits (x g) t).val) J D b)
    (hOk : ∀ g v, Ok g → v ≤ 5 → Ok (write g V.f₁ v) ∧ Ok (write g V.f₂ v) ∧
      x (write g V.f₁ v) = x g ∧ x (write g V.f₂ v) = x g)
    (hreg : ∀ r ∈ [A.task.kind, A.task.roles, A.task.a, A.task.stage], r ≠ V.f₁ ∧ r ≠ V.f₂ ∧
      r ≠ pl)
    (hsm : ∀ g, Ok g → Small L sb g ∧ V.f₁ < g.length ∧ V.f₂ < g.length)
    (hfp : V.f₁ ≠ pl ∧ V.f₂ ≠ pl) (hL : pl < L) (hJ : J < 2 ^ sb) (hs16 : 16 ≤ 2 ^ sb)
    (hW : 4 * (2 * sb + 1) ≤ W) (hG : L * (2 * sb + 1) ≤ G) :
    DigitProc Q w W G pl V.top Ok
      (fun g t => (((A.call m Y g).task.outputExpr s c ζBits rounds).digits (x g) t).val) J D
      (b + 32 + 8 * (2 * sb + 1) + 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hreg
  obtain ⟨⟨hk1, hk2, hkp⟩, ⟨hr1, hr2, hrp⟩, ⟨ha1, ha2, hap⟩, ⟨hs1, hs2, hsp⟩⟩ := hreg
  have h₂ : ∀ j ≤ 5, DigitProc Q w W G pl (V.d₁ j)
      (fun g => Ok g ∧ RowTaskData.outputCode (RowCall.kindOfCode m (g.getD A.task.kind 0))
        (decide (g.getD A.task.roles 0 / 9 = 1)) = j)
      (fun g t => ((selectOutputExpr m s c ζBits rounds j
        (binCode (g.getD A.task.a 0) (g.getD A.task.stage 0))).digits (x g) t).val) J D
      (b + 4 * 3 + 4 * (2 * sb + 1) + 1) := fun j hj =>
    codeSwitch_digitProc (sel := fun k g => (selectOutputExpr m s c ζBits rounds j k).digits (x g))
      (hV.d₁ j hj) hV.k₂ (hV.s₂ j hj) (hV.s₂R j hj)
      (fun k hk => (he j hj k hk).of_imp fun g h => h.1.1)
      (fun u v => by unfold binCode; split_ifs <;> omega)
      (by omega) (fun g v h hv => ⟨⟨(hOk g v h.1 (by omega)).2.1, by
        rw [getD_write_ne hk2, getD_write_ne hr2]; exact h.2⟩, fun k => by
          rw [(hOk g v h.1 (by omega)).2.2.2]⟩)
      (fun g h => ⟨(hsm g h.1).1, (hsm g h.1).2.2⟩) ha2 hs2 hfp.2 hap hsp hL hJ hs16 hW hG
  refine ((codeSwitch_digitProc (sel := fun j g => (selectOutputExpr m s c ζBits rounds j
    (binCode (g.getD A.task.a 0) (g.getD A.task.stage 0))).digits (x g))
    (b := b + 4 * 3 + 4 * (2 * sb + 1) + 1) hV.top hV.k₁ hV.s₁ hV.s₁R h₂ (fun u v => ?_) (by omega)
    (fun g v h hv => ⟨(hOk g v h (by omega)).1, fun j => by
      rw [(hOk g v h (by omega)).2.2.1, getD_write_ne ha1, getD_write_ne hs1]⟩)
    (fun g h => ⟨(hsm g h).1, (hsm g h).2.1⟩) hk1 hr1 hfp.1 hkp hrp hL hJ hs16 hW
    hG).mono (by omega)).congr fun g _ => ?_
  · unfold RowTaskData.outputCode
    split <;> (try split) <;> omega
  · rw [RowTaskData.outputExpr_eq_select]
    rfl

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
