/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedFrame
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Globals

/-!
# The frame of the root row in registers

The row procedures of the capped descent read the row they work on from the registers of a row
call (`RowArgIdx`, `RowCallIdx`), while the layout of the tour (`CtxRb`) keeps those registers at
`0`. Before a row procedure runs, the frame of the root row of the tour is written to them: the
root row of the context `v` (`CtxRoot`) is the outermost root for `v = 0`, whose frame the kept
registers hold (`OuterFrame`), and otherwise the root of a lower row, whose packed frame is the
second number of the context (`CtxRoot.push`). Afterwards the registers are cleared again.

## Main definitions

* `frameList`, `frameCode`: the frame of a row, as a list of numbers and packed.
* `frameRegs`: the registers of a frame: the task arguments, the budget, the two suffix stacks
  and the three channels of the environment.
* `OuterFrame`: the kept registers hold the frame of the outermost root.
* `rootFrameBody`: write the frame of the root row of the context to the frame registers.
* `frameClearBody`: set the frame registers back to `0`.
* `rootFrameSpec`, `frameClearSpec`: their specifications as procedures.
* `withFrameBody`: run a row procedure between writing and clearing the frame.

## Main results

* `rootFrameBody_triple`, `rootFrameBody_ctx`: the frame registers then hold the frame of the
  root row.
* `frameClearBody_triple`, `writes_frame_clear`: clearing them restores the registers.
* `call_writes_frame`: registers that hold the frame of a row give the call of that row.
* `rootFrameSpec_holdsAt`, `frameClearSpec_holdsAt`: the two procedures meet their
  specifications.
* `withFrameBody_triple`: a row procedure that runs inside its frame.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-! ### Copying and unpacking registers -/

/-- Copy the global registers `xs` to the global registers `js`, one by one through the local
register `0`. -/
def copyStmt : List ℕ → List ℕ → Stmt
  | x :: xs, j :: js => .seq (.load 0 x) (.seq (.store j (.reg 0)) (copyStmt xs js))
  | _, _ => .skip

/-- Store the numbers `i`, `i + 1`, … of the packed list in the local register `0` to the global
registers `js`, through the local register `1`, with the primitive `nth` for
`Turing.CounterProgram.WithCalls.Nums.nth`. -/
def unpackStmt (nth i : ℕ) : List ℕ → Stmt
  | [] => .skip
  | j :: js => .seq (.prim 1 nth [.const i, .reg 0])
      (.seq (.store j (.reg 1)) (unpackStmt nth (i + 1) js))

variable {Q : WithCalls} {w : List Bool} {W G n L s : ℕ}

/-- **Copying registers** writes the values of `xs` to `js`, if no target is a source. -/
theorem copyStmt_triple (hW : 2 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    ∀ (xs js g r : List ℕ), Small L s g → Small 2 s r → (∀ j ∈ js, j < L) →
      (∀ j ∈ js, j ∉ xs) →
      Q.Triple w W G n (· = (g, r)) (copyStmt xs js) fun y =>
        y.1 = writes g (js.zip (xs.map (g.getD · 0))) ∧ Small 2 s y.2
  | x :: xs, j :: js, g, r, hg, hr, hL, hX => by
    have hj : j ∉ xs := fun h => hX j List.mem_cons_self (List.mem_cons_of_mem x h)
    have hv := hg.getD_lt x
    have hg₁ : Small L s (write g j (g.getD x 0)) := hg.write (hL j List.mem_cons_self) hv
    have e : (Expr.reg 0).eval (write r 0 (g.getD x 0)) = g.getD x 0 := by
      simp [getD_write_self]
    refine Triple.load_seq_of_small hW (hg.width_le.trans hG) hr (i := 0) (by omega) hv
      fun hr₁ => Triple.store_seq_of_small hW (hg.width_le.trans hG)
        (e ▸ hg₁.width_le.trans hG) hr₁ ?_
    rw [e]
    have hm : xs.map ((write g j (g.getD x 0)).getD · 0) = xs.map (g.getD · 0) :=
      List.map_congr_left fun y hy => getD_write_ne fun h => hj (h ▸ hy)
    refine (copyStmt_triple hW hG xs js _ _ hg₁ hr₁ (fun i hi => hL i (List.mem_cons_of_mem j hi))
      fun i hi h => hX i (List.mem_cons_of_mem j hi) (List.mem_cons_of_mem x h)).conseq
        (fun _ h => h) fun y hy => ?_
    rw [hy.1, hm]
    exact ⟨rfl, hy.2⟩
  | [], js, g, r, hg, hr, _, _ => Triple.skip fun _ h => by
    subst h
    exact ⟨fits_of_small hW (hg.width_le.trans hG) hr, by simp [writes], hr⟩
  | _ :: _, [], g, r, hg, hr, _, _ => Triple.skip fun _ h => by
    subst h
    exact ⟨fits_of_small hW (hg.width_le.trans hG) hr, by simp [writes], hr⟩

/-- **Unpacking a packed list** writes its numbers from `i` on to the registers `js`. -/
theorem unpackStmt_triple {nth : ℕ} (hnth : PrimComputes Q nth Nums.nth)
    (hW : 2 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    ∀ (i : ℕ) (js g r : List ℕ), Small L s g → Small 2 s r → (∀ j ∈ js, j < L) →
      Q.Triple w W G n (· = (g, r)) (unpackStmt nth i js) fun y =>
        y.1 = writes g (js.zip ((List.range' i js.length).map (Nums.nth · (r.getD 0 0)))) ∧
          Small 2 s y.2
  | i, j :: js, g, r, hg, hr, hL => by
    have hv : Nums.nth i (r.getD 0 0) < 2 ^ s := (Nums.nth_le _ _).trans_lt (hr.getD_lt 0)
    have ep : (Q.prim nth).f ([Expr.const i, .reg 0].map (·.eval r), w) =
        Nums.nth i (r.getD 0 0) := by simp [hnth]
    have hg₁ : Small L s (write g j (Nums.nth i (r.getD 0 0))) :=
      hg.write (hL j List.mem_cons_self) hv
    refine Triple.prim_seq_of_small hW (hg.width_le.trans hG) hr (i := 1) (by omega)
      (ep ▸ hv) fun hr₁ => ?_
    rw [ep] at hr₁ ⊢
    have e : (Expr.reg 1).eval (write r 1 (Nums.nth i (r.getD 0 0))) =
        Nums.nth i (r.getD 0 0) := by simp [getD_write_self]
    have e₀ : (write r 1 (Nums.nth i (r.getD 0 0))).getD 0 0 = r.getD 0 0 :=
      getD_write_ne (by norm_num)
    refine Triple.store_seq_of_small hW (hg.width_le.trans hG) (e ▸ hg₁.width_le.trans hG)
      hr₁ ?_
    rw [e]
    refine (unpackStmt_triple hnth hW hG (i + 1) js _ _ hg₁ hr₁
      fun k hk => hL k (List.mem_cons_of_mem j hk)).conseq (fun _ h => h) fun y hy => ?_
    rw [hy.1, e₀]
    exact ⟨rfl, hy.2⟩
  | _, [], g, r, hg, hr, _ => Triple.skip fun _ h => by
    subst h
    exact ⟨fits_of_small hW (hg.width_le.trans hG) hr, by simp [writes], hr⟩

/-! ### The frame of the root row -/

/-- **The registers of a frame**: the arguments of the task, the budget, the two suffix stacks
and the three channels of the environment, in the order of `frameList`. -/
def frameRegs (A : RowArgIdx) (Y : RowCallIdx) : List ℕ :=
  A.task.toList ++ [A.budget, Y.sourceStack, Y.terminalStack] ++ List.ofFn Y.env

variable {P : ℕ}

/-- **The frame of a row**: the arguments of its task, its budget, the codes of its two suffixes
and the codes of the three channels of its environment, in the order of `frameRegs`. -/
noncomputable def frameList (r : DescentRow P) : List ℕ :=
  (RowTaskArgs.ofTask (RowTaskData.ofTask r.task)).toList ++
    [r.budget, RowCall.suffixCode concreteParams.m (RowTaskData.ofTask r.task).frame.ss,
      RowCall.suffixCode concreteParams.m (RowTaskData.ofTask r.task).frame.st] ++
    List.ofFn fun j : Fin 3 => RowCall.channelCode (ofEnv r.env j)

/-- The frame of a row, packed as a list (`Turing.CounterProgram.WithCalls.Nums.enc`): the value
that the context carries for the root row of the tour of a lower row (`CtxRoot`). -/
noncomputable def frameCode (r : DescentRow P) : ℕ := Nums.enc (frameList r)

/-- **The outermost frame in the kept registers**: the registers `XF` hold the frame of the
outermost root row `root₀` (a hypothesis on the layout of the kept registers). -/
def OuterFrame (XF : List ℕ) (root₀ : DescentRow P) (g : List ℕ) : Prop :=
  XF.map (g.getD · 0) = frameList root₀

/-- **Write the frame of the root row of the context** in register `ctx` to the frame registers
`FR`: copy it from the kept registers `XF` for the context `0`, and otherwise unpack the second
number of the context. -/
def rootFrameBody (ctx nth : ℕ) (XF FR : List ℕ) : Stmt :=
  .seq (.load 0 ctx) (.ite (.const 0) (.reg 0)
    (.seq (.prim 0 nth [.const 1, .reg 0]) (unpackStmt nth 0 FR)) (copyStmt XF FR))

/-- Set the frame registers `FR` back to `0`. -/
def frameClearBody (FR : List ℕ) : Stmt :=
  storesStmt (FR.map fun j => (j, .const 0))

/-- The numbers of a packed list, in order, are the list. -/
private theorem map_range'_nth_enc (l : List ℕ) :
    (List.range' 0 l.length).map (Nums.nth · (Nums.enc l)) = l :=
  List.ext_getElem (by simp) fun k h₁ h₂ => by
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul]
    exact Nums.nth_enc k l h₂

/-- **The frame of the root row** goes to the frame registers `FR`: the values `vals` of the
kept registers `XF` for the context `0`, and otherwise the list that the second number of the
context packs. -/
theorem rootFrameBody_triple {ctx nth : ℕ} {XF FR vals : List ℕ}
    (hnth : PrimComputes Q nth Nums.nth) (hW : 2 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    {g r : List ℕ} (hg : Small L s g) (hr : Small 2 s r) (hL : ∀ j ∈ FR, j < L)
    (hX : ∀ j ∈ FR, j ∉ XF) (hlen : vals.length = FR.length)
    (h₀ : g.getD ctx 0 = 0 → XF.map (g.getD · 0) = vals)
    (h₁ : g.getD ctx 0 ≠ 0 → Nums.nth 1 (g.getD ctx 0) = Nums.enc vals) :
    Q.Triple w W G n (· = (g, r)) (rootFrameBody ctx nth XF FR) fun y =>
      y.1 = writes g (FR.zip vals) ∧ Small 2 s y.2 := by
  refine Triple.load_seq_of_small hW (hg.width_le.trans hG) hr (i := 0) (by omega)
    (hg.getD_lt ctx) fun hr₁ => ?_
  have e : (write r 0 (g.getD ctx 0)).getD 0 0 = g.getD ctx 0 := getD_write_self _ _ _
  rcases Nat.eq_zero_or_pos (g.getD ctx 0) with hv | hv
  · refine Triple.ite_of_ge (by simp only [Expr.eval_reg, Expr.eval_const, e]; omega)
      ((copyStmt_triple hW hG XF FR g _ hg hr₁ hL hX).conseq (fun _ h => h) fun y hy => ?_)
    rw [hy.1, h₀ hv]
    exact ⟨rfl, hy.2⟩
  · have hn : Nums.nth 1 (g.getD ctx 0) < 2 ^ s := (Nums.nth_le _ _).trans_lt (hg.getD_lt ctx)
    have ep : (Q.prim nth).f ([Expr.const 1, .reg 0].map (·.eval (write r 0 (g.getD ctx 0))),
        w) = Nums.nth 1 (g.getD ctx 0) := by simp [hnth, e]
    refine Triple.ite_of_lt (by simpa only [Expr.eval_reg, Expr.eval_const, e] using hv)
      (Triple.prim_seq_of_small hW (hg.width_le.trans hG) hr₁ (i := 0) (by omega) (ep ▸ hn)
        fun hr₂ => ?_)
    rw [ep] at hr₂ ⊢
    refine (unpackStmt_triple hnth hW hG 0 FR g _ hg hr₂ hL).conseq (fun _ h => h)
      fun y hy => ?_
    rw [hy.1, getD_write_self, h₁ hv.ne', ← hlen, map_range'_nth_enc]
    exact ⟨rfl, hy.2⟩

/-- **Clearing the frame registers** writes `0` to each of them. -/
theorem frameClearBody_triple {FR g r : List ℕ} (hG : L * (2 * s + 1) ≤ G) (hg : Small L s g)
    (hr : width r ≤ W) (hL : ∀ j ∈ FR, j < L) :
    Q.Triple w W G n (· = (g, r)) (frameClearBody FR) fun y =>
      y.1 = writes g (FR.map fun j => (j, 0)) ∧ y.2 = r := by
  rintro _ rfl
  have h := runs_storesStmt (P := Q) (w := w) (n := n) hr
    (Base := Small L s) (fun g' hg' => hg'.width_le.trans hG) (FR.map fun j => (j, .const 0)) g
    hg fun g' hg' p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      exact hg'.write (hL j hj) (Nat.two_pow_pos s)
  refine ⟨_, h, ?_, rfl⟩
  simp [Function.comp_def]

/-- **Clearing restores the registers**: writing `0` to frame registers that held `0` before a
frame was written to them, and that nothing else changed, gives back the registers. -/
theorem writes_frame_clear {FR vals g : List ℕ}
    (h : ∀ j ∈ FR, j < g.length ∧ g.getD j 0 = 0) :
    writes (writes g (FR.zip vals)) (FR.map fun j => (j, 0)) = g := by
  refine writes_restore (by simpa using fun j hj => (h j hj).1) (fun j hj => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    simpa [Function.comp_def] using (List.of_mem_zip hp).1
  · simpa using fun j hj => ((h j hj).2).symm

/-! ### The call of a frame -/

/-- A frame has as many numbers as there are frame registers. -/
private theorem frameList_length (r : DescentRow P) (A : RowArgIdx) (Y : RowCallIdx) :
    (frameList r).length = (frameRegs A Y).length := by
  simp [frameList, frameRegs, RowTaskArgs.toList]

/-- **The suffix and channel registers of a frame store the row**: registers that hold the codes
of the channels and of the suffixes of the frame of a row with `SymOk` store its task and
environment. -/
private theorem stores_of_frame {r : DescentRow P} (hr : SymOk r.task) {Y : RowCallIdx}
    {g : List ℕ} (henv : ∀ j, g.getD (Y.env j) 0 = RowCall.channelCode (ofEnv r.env j))
    (hs : g.getD Y.sourceStack 0 =
      RowCall.suffixCode concreteParams.m (RowTaskData.ofTask r.task).frame.ss)
    (ht : g.getD Y.terminalStack 0 =
      RowCall.suffixCode concreteParams.m (RowTaskData.ofTask r.task).frame.st) :
    Y.Stores (RowTaskData.ofTask r.task) (ofEnv r.env) g := by
  have hm : ∀ s ∈ (RowTaskData.ofTask r.task).frame.ss ++ (RowTaskData.ofTask r.task).frame.st,
      s ≤ concreteParams.m := by
    simp only [RowTaskData.ofTask, RowFrameData.ofFrame, ← List.map_append, List.mem_map]
    rintro _ ⟨s, hs, rfl⟩
    exact hr s hs
  refine ⟨henv, [], [], fun s h => hm s ?_, fun s h => hm s ?_, by simpa using hs,
    by simpa using ht⟩
  · exact List.mem_append_left _ (by simpa using h)
  · exact List.mem_append_right _ (by simpa using h)

/-- The task arguments of registers that hold the arguments of a task. -/
private theorem RowTaskArgs.map_of_zip {x y : RowTaskArgs ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ x.toList.zip y.toList, f p.1 = p.2) : x.map f = y := by
  cases x
  cases y
  simp only [RowTaskArgs.toList, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [RowTaskArgs.map, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **The call of a frame**: if the frame registers hold the frame of a row with `SymOk`, the
arguments in the registers `A` are the call of that row at the port in `A.port`. -/
private theorem call_of_frame {r : DescentRow P} (hr : SymOk r.task) {A : RowArgIdx}
    {Y : RowCallIdx} {g : List ℕ}
    (h : ∀ p ∈ (frameRegs A Y).zip (frameList r), g.getD p.1 0 = p.2) :
    A.call concreteParams.m Y g = r.call (g.getD A.port 0) := by
  simp only [frameRegs, frameList] at h
  rw [List.zip_append (by simp [RowTaskArgs.toList]),
    List.zip_append (by simp [RowTaskArgs.toList])] at h
  simp only [List.mem_append] at h
  have hc : ∀ j : Fin 3, g.getD (Y.env j) 0 = RowCall.channelCode (ofEnv r.env j) := by
    intro j
    refine h (Y.env j, RowCall.channelCode (ofEnv r.env j)) (.inr ?_)
    have := List.getElem_mem (l := (List.ofFn Y.env).zip
      (List.ofFn fun j => RowCall.channelCode (ofEnv r.env j))) (n := j.val) (by simp)
    simpa only [List.getElem_zip, List.getElem_ofFn, Fin.eta] using this
  have hb := h (A.budget, r.budget) (.inl (.inr List.mem_cons_self))
  have hs := h (Y.sourceStack, _) (.inl (.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ht := h (Y.terminalStack, _)
    (.inl (.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact RowArgIdx.call_of_stores (RowTaskArgs.map_of_zip fun p hp => h p (.inl (.inl hp))) hb rfl
    (stores_of_frame hr hc hs ht)

/-- The registers of a write of distinct registers hold the written values. -/
private theorem getD_writes_zip {FR vals g : List ℕ} (hnd : FR.Nodup)
    (hlen : vals.length = FR.length) :
    ∀ p ∈ FR.zip vals, (writes g (FR.zip vals)).getD p.1 0 = p.2 := fun p hp =>
  getD_writes_of_mem (by rwa [List.map_fst_zip (by omega)]) hp

/-- **The call of a written frame**: after the frame of a row with `SymOk` is written to distinct
frame registers, the arguments in the registers `A` are the call of that row at the port, which is
not a frame register. -/
theorem call_writes_frame {r : DescentRow P} (hr : SymOk r.task) {A : RowArgIdx}
    {Y : RowCallIdx} {g : List ℕ} (hnd : (frameRegs A Y).Nodup) (hp : A.port ∉ frameRegs A Y) :
    A.call concreteParams.m Y (writes g ((frameRegs A Y).zip (frameList r))) =
      r.call (g.getD A.port 0) := by
  rw [call_of_frame hr (getD_writes_zip hnd (frameList_length r A Y)), getD_writes_of_not_mem]
  rwa [List.map_fst_zip (by rw [frameList_length])]

/-! ### The root of a context -/

/-- **The frame of the root row of a context**: the root row is the outermost root for the
context `0`, and otherwise its packed frame is the second number of the context. -/
theorem CtxRoot.frame {D : PositionDescent (DescentRow P) ℕ} {B : ℕ}
    {lowRoot : DescentRow P → Node → Option (DescentRow P)} {root₀ r : DescentRow P} {v : ℕ}
    (h : CtxRoot D B lowRoot frameCode root₀ v r) :
    (v = 0 → r = root₀) ∧ (v ≠ 0 → Nums.nth 1 v = Nums.enc (frameList r)) := by
  rcases ctxRoot_iff.mp h with ⟨rfl, rfl⟩ | ⟨v', root, k, rfl, -, -⟩
  · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h (Nums.cons_pos_lt _ _).ne', fun _ => ?_⟩
    simp [frameCode]

variable {D : PositionDescent (DescentRow P) ℕ} {B : ℕ}
  {lowRoot : DescentRow P → Node → Option (DescentRow P)} {root₀ : DescentRow P}

/-- **The frame of the root row of a context** goes to the frame registers, if for the context `0`
the kept registers `XF` hold the outermost frame (`OuterFrame`). -/
theorem rootFrameBody_ctx {ctx nth : ℕ} {XF : List ℕ} {A : RowArgIdx} {Y : RowCallIdx}
    {r : DescentRow P} (hnth : PrimComputes Q nth Nums.nth) (hW : 2 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) {g l : List ℕ} (hg : Small L s g) (hl : Small 2 s l)
    (hL : ∀ j ∈ frameRegs A Y, j < L) (hX : ∀ j ∈ frameRegs A Y, j ∉ XF)
    (hc : CtxRoot D B lowRoot frameCode root₀ (g.getD ctx 0) r)
    (hO : g.getD ctx 0 = 0 → OuterFrame XF root₀ g) :
    Q.Triple w W G n (· = (g, l)) (rootFrameBody ctx nth XF (frameRegs A Y)) fun y =>
      y.1 = writes g ((frameRegs A Y).zip (frameList r)) ∧ Small 2 s y.2 :=
  rootFrameBody_triple hnth hW hG hg hl hL hX (frameList_length r A Y)
    (fun h => by rw [hc.frame.1 h]; exact hO h) hc.frame.2

variable (D B lowRoot root₀) in
/-- **The specification of the root frame procedure**, on `[]`: at registers below `2 ^ s` whose
context names a root row, and whose kept registers `XF` hold the outermost frame if the context is
`0`, it writes the frame of the root row of the context to the frame registers. -/
def rootFrameSpec (ctx L s : ℕ) (XF : List ℕ) (A : RowArgIdx) (Y : RowCallIdx) : Spec where
  pre _ g args := args = [] ∧ Small L s g ∧ (g.getD ctx 0 = 0 → OuterFrame XF root₀ g) ∧
    ∃ r, CtxRoot D B lowRoot frameCode root₀ (g.getD ctx 0) r
  post _ g _ g' v := v < 2 ^ s ∧ ∀ r, CtxRoot D B lowRoot frameCode root₀ (g.getD ctx 0) r →
    g' = writes g ((frameRegs A Y).zip (frameList r))
  need _ _ _ := 0

/-- **The root frame procedure meets its specification** (`rootFrameSpec`). -/
theorem rootFrameSpec_holdsAt {ctx nth fr : ℕ} {XF : List ℕ} {A : RowArgIdx}
    {Y : RowCallIdx} (hnth : PrimComputes Q nth Nums.nth) (hW : 2 * (2 * s + 1) ≤ W)
    (hG : L * (2 * s + 1) ≤ G) (hL : ∀ j ∈ frameRegs A Y, j < L)
    (hX : ∀ j ∈ frameRegs A Y, j ∉ XF) (hfr : Q.body fr = rootFrameBody ctx nth XF (frameRegs A Y))
    (g args : List ℕ) :
    (rootFrameSpec D B lowRoot root₀ ctx L s XF A Y).HoldsAt Q w W G fr g args := by
  rintro ⟨rfl, hg, hO, r, hc⟩
  rw [hfr]
  refine (rootFrameBody_ctx hnth hW hG hg ⟨by simp, by simp⟩ hL hX hc hO).conseq (fun _ h => h)
    fun y hy => ⟨hy.2.getD_lt 0, fun r' hc' => ?_⟩
  have e : frameList r = frameList r' := by
    by_cases h : g.getD ctx 0 = 0
    · rw [hc.frame.1 h, hc'.frame.1 h]
    · exact Nums.enc_injective ((hc.frame.2 h).symm.trans (hc'.frame.2 h))
  rw [hy.1, e]

/-- **The specification of the clearing procedure**, on `[]`: it writes `0` to the frame
registers `FR` and answers `0`. -/
def frameClearSpec (L s : ℕ) (FR : List ℕ) : Spec where
  pre _ g args := args = [] ∧ Small L s g
  post _ g _ g' v := v = 0 ∧ g' = writes g (FR.map fun j => (j, 0))
  need _ _ _ := 0

/-- **The clearing procedure meets its specification** (`frameClearSpec`). -/
theorem frameClearSpec_holdsAt {FR : List ℕ} {cl : ℕ} (hG : L * (2 * s + 1) ≤ G)
    (hL : ∀ j ∈ FR, j < L) (hcl : Q.body cl = frameClearBody FR) (g args : List ℕ) :
    (frameClearSpec L s FR).HoldsAt Q w W G cl g args := by
  rintro ⟨rfl, hg⟩
  rw [hcl]
  refine (frameClearBody_triple hG hg (by simp) hL).conseq (fun _ h => h)
    fun y hy => ⟨?_, hy.1⟩
  rw [hy.2]
  rfl

/-! ### A row procedure inside its frame -/

/-- **A row procedure inside its frame**: write the frame (procedure `fr`), run the procedure `d`
on the arguments `args`, clear the frame (procedure `cl`), and answer the value of `d`, which the
local register `k` keeps meanwhile. -/
def withFrameBody (fr d cl k : ℕ) (args : List Expr) : Stmt :=
  .seq (.call k fr []) (.seq (.call k d args) (.seq (.call (k + 1) cl []) (.assign 0 (.reg k))))

/-- A call that meets its specification, whose value is below `2 ^ s`, from small local
registers: the widths of the global registers come from the run of the procedure. -/
private theorem call_of_call {S : Spec} {c i p m : ℕ} {args : List Expr} {vals g r : List ℕ}
    {Post : List ℕ × List ℕ → Prop} {Qc : List ℕ → ℕ → Prop} (hW : c * (2 * s + 1) ≤ W)
    (hn : c * (2 * s + 1) + 1 + m ≤ n) (hargs : args.map (·.eval r) = vals)
    (hC : S.Call Q w W G p g vals m Qc) (hr : Small c s r) (hi : i < c)
    (k : ∀ g' v, Qc g' v → width g' ≤ G → v < 2 ^ s ∧
      (Small c s (write r i v) → Post (g', write r i v))) :
    Q.Triple w W G n (· = (g, r)) (.call i p args) Post := by
  subst hargs
  obtain ⟨hS, hpre, hneed, hQ⟩ := hC
  rintro _ rfl
  obtain ⟨⟨g', r'⟩, hrun, hp⟩ := hS hpre _ rfl
  have hk := k g' _ (hQ g' _ hp) hrun.fits_end.1
  have hs := hr.write hi hk.1
  exact ⟨_, .call (fits_of_small hW hrun.fits_start.1 hr) hrun
    (fits_of_small hW hrun.fits_end.1 hs) (by have := hr.width_le; omega), hk.2 hs⟩

/-- **A row procedure inside its frame meets the postcondition** `post` of the value of `d` and
the registers after clearing, if the frame procedure leads to the registers `g₁`, `d` meets its
specification there with the postcondition `Qd`, and the clearing procedure leads from the
registers after `d` to `post`. The arguments do not read the local register `k`. -/
theorem withFrameBody_triple {S : Spec} {fr d cl k c m₁ m₂ m₃ : ℕ} {args : List Expr}
    {g g₁ r vals : List ℕ} {Qd post : List ℕ → ℕ → Prop} (hW : c * (2 * s + 1) ≤ W)
    (hk : k + 1 < c) (hr : Small c s r) (hn : c * (2 * s + 1) + 1 + max m₁ (max m₂ m₃) ≤ n)
    (hargs : ∀ v, args.map (·.eval (write r k v)) = vals)
    (hfr : S.Call Q w W G fr g [] m₁ fun g' v => g' = g₁ ∧ v < 2 ^ s)
    (hd : S.Call Q w W G d g₁ vals m₂ Qd)
    (hcl : ∀ g₂ v, Qd g₂ v → v < 2 ^ s ∧
      S.Call Q w W G cl g₂ [] m₃ fun g₃ v' => v' < 2 ^ s ∧ post g₃ v) :
    Q.Triple w W G n (· = (g, r)) (withFrameBody fr d cl k args) fun y =>
      post y.1 (y.2.getD 0 0) := by
  refine Triple.seq (mid := fun x => ∃ v₁, x = (g₁, write r k v₁) ∧ Small c s x.2)
    (call_of_call hW (by omega) rfl hfr hr (by omega) fun g' v h _ =>
      ⟨h.2, fun hs => ⟨v, by rw [h.1], hs⟩⟩) fun x hx => ?_
  obtain ⟨v₁, rfl, hr₁⟩ := hx
  refine Triple.seq (mid := fun x => ∃ g₂ v, Qd g₂ v ∧ x = (g₂, write (write r k v₁) k v) ∧
      Small c s x.2)
    (call_of_call hW (by omega) (hargs v₁) hd hr₁ (by omega) fun g₂ v h _ =>
      ⟨(hcl g₂ v h).1, fun hs => ⟨g₂, v, h, rfl, hs⟩⟩) (fun x hx => ?_) _ rfl
  obtain ⟨g₂, v, hq, rfl, hr₂⟩ := hx
  obtain ⟨hv, hc⟩ := hcl g₂ v hq
  refine Triple.seq (mid := fun x => ∃ g₃ v', post g₃ v ∧ width g₃ ≤ G ∧
      x = (g₃, write (write (write r k v₁) k v) (k + 1) v') ∧ Small c s x.2)
    (call_of_call hW (by omega) rfl hc hr₂ (by omega) fun g₃ v' h hg₃ =>
      ⟨h.1, fun hs => ⟨g₃, v', h.2, hg₃, rfl, hs⟩⟩) (fun x hx => ?_) _ rfl
  obtain ⟨g₃, v', hp, hg₃, rfl, hr₃⟩ := hx
  have ev : (Expr.reg k).eval (write (write (write r k v₁) k v) (k + 1) v') = v := by
    rw [Expr.eval_reg, getD_write_ne (by omega), getD_write_self]
  refine Triple.assign_of_small hW hg₃ hr₃ (i := 0) (by omega) (by rw [ev]; exact hv)
    (fun _ => ?_) _ rfl
  rw [ev, getD_write_self]
  exact hp

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
