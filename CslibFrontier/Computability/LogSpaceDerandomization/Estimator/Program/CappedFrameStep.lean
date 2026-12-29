/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedFrameBody
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.LineArgs

/-!
# One record of the frame of a row

The frame procedure of a row of the capped descent writes the frame of the row of the held node
to the frame registers (`frameRegs`): it starts from the root row of the context
(`rootFrameBody`) and follows the records of the node from the outermost one. This file does one
record: from registers that hold the frame of a row `r` (`FrameAt`), the record of the line of
the term `e` of the group `ℓ` leads to registers that hold the frame of the child row of that line.

The step decodes the descriptor, moves the environment, and writes the arguments of the child
task in place, with the writers of the line calls (`productArgsBody`, `copyArgsBody`,
`otherArgsBody`), chosen by the kind flags. The decoding, the move and the writers are procedures
that set global registers (`SetGlobals`); the move stays abstract (`mvF`), as in the line calls.

## Main definitions

* `FrameAt`: the registers hold the frame of a row, with possibly more on the suffix stacks.
* `frameArgsAt`: the writes of the child arguments in place, by the kind of the descriptor.
* `frameArgsBody`: write the child arguments by the kind flags.
* `frameStepBody`: one record: decode, move, write the child arguments, clear the scratch
  registers.

## Main results

* `frameAt_unique`: registers hold the frame of at most one row.
* `descentLine_child_task`: the child row of a line is the right factor, a copy or the first
  task of the stored task, at the budget and the moved environment of the descriptor.
* `frameAt_frameArgsAt`: the child arguments hold the frame of the child row.
* `frameStepBody_triple`: one record step leads to the frame of the child row and keeps the
  registers outside the frame registers.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

attribute [-simp] List.getD_eq_getElem?_getD

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N : ℕ} {base : Move ℕ} {low : RowCallData concreteParams.m → Move ℕ} {M₀ : ℕ}

/-- **The child row of a line from the stored task**: the child row of a line of the capped
descent has the budget and the moved environment of the descriptor, and its task is the right
factor (product), a copy, or the first task (preparation, direct, negative) of the stored task. -/
theorem descentLine_child_task {r c' : DescentRow P} {ℓ e q : ℕ}
    {l : DescentLine (DescentRow P) ℕ} (h : descentLine p N base low M₀ r ℓ e = some l)
    (hc : l.child = some (c', q)) :
    let D := Desc.ofNat concreteParams.m N (r.slack ℓ) e
    let k := D.exponent r.task.frame.a (r.slack ℓ)
    c'.budget = D.budget r.task.frame.a r.budget (r.slack ℓ) ∧
      c'.env = D.move r.task p.walk r.budget (r.slack ℓ) r.env ∧
      ((D.kind = .product ∧ (∃ κ, r.task.kind.leftFactor concreteParams.k = some κ) ∧
          RowTaskData.ofTask c'.task = (RowTaskData.ofTask r.task).right k) ∨
        (∃ i j, D.kind = .copy i j ∧
          RowTaskData.ofTask c'.task = (RowTaskData.ofTask r.task).copy P k i j) ∨
        ((D.kind = .prep ∨ D.kind = .direct ∨ D.kind = .neg) ∧
          D.kind.firstRowTask (.ofTask r.task) concreteParams.k P k = some (.ofTask c'.task))) := by
  intro D k
  unfold descentLine at h
  dsimp only at h
  split at h
  swap
  · cases h
  revert h
  rw [DescKind.firstRowTask_ofTask]
  cases hD : D.kind with
  | product =>
    intro h
    obtain ⟨κ, hκ, rfl⟩ := Option.map_eq_some_iff.mp h
    cases hc
    exact ⟨rfl, rfl, .inl ⟨rfl, ⟨κ, hκ⟩, rfl⟩⟩
  | exact =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    cases hc
  | copy i j =>
    intro h
    dsimp only at h
    split_ifs at h
    cases h
    cases hc
    exact ⟨rfl, rfl, .inr (.inl ⟨i, j, rfl, RowTaskData.ofTask_copy _ _ _ _⟩)⟩
  | _ =>
    intro h
    dsimp only at h
    split_ifs at h <;> cases h <;> cases hc
    exact ⟨rfl, rfl, .inr (.inr ⟨by simp, by first | rfl | simp [*]⟩)⟩

/-! ### The frame of a row in registers -/

/-- **The registers hold the frame of the row `r`**: the arguments `A` hold its task and budget,
and the registers `Y` store its suffixes (possibly with more below) and its environment. -/
def FrameAt (A : RowArgIdx) (Y : RowCallIdx) (r : DescentRow P) (g : List ℕ) : Prop :=
  (A.task.map (g.getD · 0)) = .ofTask (.ofTask r.task) ∧ g.getD A.budget 0 = r.budget ∧
    Y.Stores (.ofTask r.task) (ofEnv r.env) g

/-- **Registers hold the frame of at most one row**: the call of the arguments
(`RowArgIdx.call_of_stores`) gives the task, the budget and the environment of the row. -/
theorem frameAt_unique {A : RowArgIdx} {Y : RowCallIdx} {r r' : DescentRow P} {g : List ℕ}
    (h : FrameAt A Y r g) (h' : FrameAt A Y r' g) : r = r' := by
  obtain ⟨hτ, hb, hσ, -⟩ := RowCallData.mk.inj ((RowArgIdx.call_of_stores h.1 h.2.1 rfl
    h.2.2).symm.trans (RowArgIdx.call_of_stores h'.1 h'.2.1 rfl h'.2.2))
  have hT : r.task = r'.task := (RowTaskData.toTask_ofTask r.task).symm.trans (by
    simp only [hτ]
    exact RowTaskData.toTask_ofTask r'.task)
  have hE : r.env = r'.env := (toEnv_ofEnv r.env).symm.trans
    ((congrArg (toEnv P) hσ).trans (toEnv_ofEnv r'.env))
  cases r
  cases r'
  simp_all

/-- **The writes of the child arguments in place**, by the kind of the descriptor: the right
factor (with the left factor in `AL`), the copy (with the pushed stacks), or the first task go to
the task and budget registers of `A`, and the port to the register `q`. -/
noncomputable def frameArgsAt (A AL : RowArgIdx) (q : ℕ) (R : DecodeIdx) (Y : RowCallIdx)
    (κ : DescKind (Fin (concreteParams.m + 1))) (g : List ℕ) : List ℕ :=
  match κ with
  | .product => productArgsAt concreteParams.k A AL { A with port := q } R g
  | .copy _ _ => writes g (loadStoreWrites (lineArgsIns A R Y)
      (copyArgsStores concreteParams.m { A with port := q } Y) g)
  | _ => writes g (loadStoreWrites (lineArgsIns A R Y)
      (otherArgsStores concreteParams.k { A with port := q }) g)

/-- The registers that `frameArgsAt` writes. -/
noncomputable def frameArgsOutputs (A AL : RowArgIdx) (q : ℕ) (Y : RowCallIdx)
    (κ : DescKind (Fin (concreteParams.m + 1))) : List ℕ :=
  match κ with
  | .product => productArgsOutputs AL { A with port := q }
  | .copy _ _ => copyArgsOutputs { A with port := q } Y
  | _ => RowArgIdx.outputs { A with port := q }

/-- `frameArgsAt` keeps the registers it does not write. -/
theorem getD_frameArgsAt_of_not_mem {A AL : RowArgIdx} {q : ℕ} {R : DecodeIdx}
    {Y : RowCallIdx} {κ : DescKind (Fin (concreteParams.m + 1))} {g : List ℕ} {x : ℕ}
    (hx : x ∉ frameArgsOutputs A AL q Y κ) :
    (frameArgsAt A AL q R Y κ g).getD x 0 = g.getD x 0 := by
  cases κ <;> simp only [frameArgsAt, frameArgsOutputs, productArgsAt] at hx ⊢
  all_goals refine getD_writes_of_not_mem ?_
  all_goals rw [loadStoreWrites, List.map_map]
  all_goals first
    | exact (map_fst_productArgsStores _ _ _).symm ▸ hx
    | exact (map_fst_copyArgsStores _ _ _).symm ▸ hx
    | exact (map_fst_otherArgsStores _ _).symm ▸ hx

/-- The registers that `frameArgsAt` writes are distinct, and they are no channel registers, and
no stack registers unless the kind is a copy. -/
private theorem frameArgsOutputs_nodup {A AL : RowArgIdx} {q : ℕ} {Y : RowCallIdx}
    (hnd : (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++ Y.stackRegs ++
      List.ofFn Y.env).Nodup) (κ : DescKind (Fin (concreteParams.m + 1))) :
    (frameArgsOutputs A AL q Y κ).Nodup ∧ (∀ j, Y.env j ∉ frameArgsOutputs A AL q Y κ) ∧
      (κ.isCopy = false → ∀ x ∈ Y.stackRegs, x ∉ frameArgsOutputs A AL q Y κ) := by
  simp only [List.nodup_append, List.mem_append, List.mem_ofFn] at hnd
  cases κ <;> simp only [frameArgsOutputs, productArgsOutputs, copyArgsOutputs,
    RowArgIdx.outputs, List.nodup_append, List.mem_append, DescKind.isCopy] at hnd ⊢ <;> grind

/-- **The child arguments hold the frame of the child row.** At registers `g` whose arguments
`A` hold the task of the row `r`, whose registers `Y` store it with the environment of the child
row `c'` of the line of the term `e` of the group `ℓ`, and that hold the fields of the descriptor
decoded from the registers `g₀`, the writes of the child arguments hold the frame of `c'`. -/
theorem frameAt_frameArgsAt {A AL : RowArgIdx} {q : ℕ} {R : DecodeIdx} {Y : RowCallIdx}
    {r c' : DescentRow P} {ℓ e q' : ℕ} {l : DescentLine (DescentRow P) ℕ}
    (h : descentLine p N base low M₀ r ℓ e = some l) (hc : l.child = some (c', q'))
    {g₀ g : List ℕ} (hnd : (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++
      Y.stackRegs ++ List.ofFn Y.env).Nodup)
    (ht : (A.task.map (g.getD · 0)) = .ofTask (.ofTask r.task))
    (hst : Y.Stores (.ofTask r.task) (ofEnv c'.env) g)
    (hdec : ∀ x ∈ R.fieldsAt concreteParams.m g₀, g.getD x.1 0 = x.2)
    (hin : ∀ x ∈ [R.budget, R.slack, R.ports, R.prime], g.getD x 0 = g₀.getD x 0)
    (hidx : g₀.getD R.idx 0 = e) (hN : g₀.getD R.ports 0 = N)
    (hd : g₀.getD R.slack 0 = r.slack ℓ) (ha : g₀.getD R.task 0 = r.task.frame.a)
    (hP : g₀.getD R.prime 0 = P) (hM : g₀.getD R.budget 0 = r.budget) :
    FrameAt A Y c'
      (frameArgsAt A AL q R Y (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind g) := by
  set D := Desc.ofNat concreteParams.m N (r.slack ℓ) e with hD
  have hF : R.fieldsAt concreteParams.m g₀ = R.fields D P r.task.frame.a r.budget
      (g₀.getD R.walk 0) (g₀.getD R.zeta 0) (g₀.getD R.margin 0) (g₀.getD R.unit 0)
      (r.slack ℓ) := by
    simp only [DecodeIdx.fieldsAt, DecodeIdx.desc, hN, hd, hidx, ha, hP, hM, hD]
  rw [hF] at hdec
  have hk : g.getD R.exponent 0 = D.exponent r.task.frame.a (r.slack ℓ) :=
    hdec (R.exponent, D.exponent r.task.frame.a (r.slack ℓ)) (by simp [DecodeIdx.fields])
  have hs : g.getD R.sign 0 = if D.sign then 1 else 0 :=
    hdec (R.sign, if D.sign then 1 else 0) (by simp [DecodeIdx.fields])
  have hkn : g.getD R.kind 0 = (kindEquiv _ D.kind).val :=
    hdec (R.kind, (kindEquiv _ D.kind).val) (by simp [DecodeIdx.fields])
  have hdiff : g.getD R.diff 0 = D.diff := hdec (R.diff, D.diff) (by simp [DecodeIdx.fields])
  have hl : g.getD R.left 0 = D.left := hdec (R.left, D.left) (by simp [DecodeIdx.fields])
  have hr : g.getD R.right 0 = D.right := hdec (R.right, D.right) (by simp [DecodeIdx.fields])
  have hfst : g.getD R.first 0 = D.kind.copySymbols.1 :=
    hdec (R.first, D.kind.copySymbols.1) (by simp [DecodeIdx.fields])
  have hsnd : g.getD R.second 0 = D.kind.copySymbols.2 :=
    hdec (R.second, D.kind.copySymbols.2) (by simp [DecodeIdx.fields])
  have hM' := (hin R.budget (by simp)).trans hM
  have hd' := (hin R.slack (by simp)).trans hd
  have hN' := (hin R.ports (by simp)).trans hN
  have hP' := (hin R.prime (by simp)).trans hP
  obtain ⟨hb, -, hcase⟩ := descentLine_child_task h hc
  obtain ⟨hndO, henvO, hsfxO⟩ := frameArgsOutputs_nodup hnd D.kind
  have henv : ∀ j, (frameArgsAt A AL q R Y D.kind g).getD (Y.env j) 0 =
      RowCall.channelCode (ofEnv c'.env j) := fun j =>
    (getD_frameArgsAt_of_not_mem (henvO j)).trans (hst.1 j)
  have hsfx : D.kind.isCopy = false → ∀ x ∈ Y.stackRegs,
      (frameArgsAt A AL q R Y D.kind g).getD x 0 = g.getD x 0 := fun hk x hx =>
    getD_frameArgsAt_of_not_mem (hsfxO hk x hx)
  rcases hcase with ⟨hkind, ⟨κ, hκ⟩, hct⟩ | ⟨i, j, hkind, hct⟩ | ⟨hok, hct⟩
  · have hsfx := hsfx (hkind ▸ rfl)
    rw [hkind] at hndO henv hsfx ⊢
    obtain ⟨-, -, -, hRt, hRb, -⟩ := productArgs_writes (AL := AL) (AR := { A with port := q })
      (κ := κ) hndO ht hκ hk hM' hd' hdiff hs hl hr hN'
    exact ⟨hct ▸ hRt, hb ▸ hRb, hct ▸ hst.right _ henv hsfx⟩
  · rw [hkind] at hndO henv ⊢
    obtain ⟨hLt, hLb, -, hSt⟩ := copyArgs_writes (AL := { A with port := q }) (N := N)
      (σ' := ofEnv c'.env) hndO hkind ht hst hk hM' hd' hdiff hs hl hN' (hkind ▸ hfst)
      (hkind ▸ hsnd) hP'
    exact ⟨hct ▸ hLt, hb ▸ hLb, hct ▸ hSt _ henv fun _ _ => rfl⟩
  · obtain ⟨hss, hstt⟩ := DescKind.firstRowTask_suffixes hok hct
    have hch : D.kind.firstRowTask (.ofTask r.task) concreteParams.k (g.getD R.prime 0)
        (D.exponent r.task.frame.a (r.slack ℓ)) = some (.ofTask c'.task) := by
      rw [hP']
      exact hct
    rcases hok with h | h | h
    all_goals
      have hsfx := hsfx (h ▸ rfl)
      rw [h] at hndO henv hsfx ⊢
      obtain ⟨hLt, hLb, -⟩ := otherArgs_writes (D := D) (AL := { A with port := q }) (Y := Y)
        hndO (by first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)) ht hch hk hM'
        hd' hdiff hs hl hN' hkn
      exact ⟨hLt, hb ▸ hLb, hst.of_suffixes hss hstt henv hsfx⟩

/-! ### One record step -/

variable {Q : WithCalls} {w : List Bool} {W G n L s : ℕ}

/-- **A call of a procedure that sets global registers** (`SetGlobals`, with no write to the
register `pl`) from registers it admits leads to the set registers. -/
private theorem call_setGlobals {Ok : List ℕ → Prop} {F : List ℕ → List ℕ} {pl d c k m : ℕ}
    (hd : SetGlobals Q w W G pl d Ok (fun g => g) F 0 m) {g r : List ℕ} (hOk : Ok g)
    (hpl : write g pl 0 = g) (hpl' : write (F g) pl 0 = F g) (hW : c * (2 * s + 1) ≤ W)
    (hn : c * (2 * s + 1) + 1 + m ≤ n) (hg : width g ≤ G) (hF : width (F g) ≤ G)
    (hr : Small c s r) (hk : k < c) :
    Q.Triple w W G n (· = (g, r)) (.call k d []) fun y =>
      y = (F g, write r k 0) ∧ Small c s y.2 := by
  let S : Spec := ⟨fun _ g' a => a = [] ∧ g' = g, fun _ _ _ g' v => g' = F g ∧ v = 0,
    fun _ _ _ => m⟩
  have hS : S.HoldsAt Q w W G d g [] := by
    rintro -
    have h := hd g hOk 0 le_rfl
    rw [hpl, hpl'] at h
    exact h
  refine Triple.call_of_small (S := S) hW hS ⟨rfl, rfl⟩ hg hr hn hk fun g' v hv => ?_
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨hF, Nat.two_pow_pos s, fun hs => ⟨rfl, hs⟩⟩

/-- **Write the child arguments by the kind flags**: the product writer if the product flag is
set, else the copy writer if the copy flag is set, else the writer of the first task. The local
register `0` holds the flags, and the calls write their answers to the local register `k`. -/
def frameArgsBody (pa ca oa k : ℕ) (R : DecodeIdx) : Stmt :=
  .seq (.load 0 R.product) (.ite (.const 0) (.reg 0) (.call k pa [])
    (.seq (.load 0 R.copy) (.ite (.const 0) (.reg 0) (.call k ca []) (.call k oa []))))

/-- **The child arguments are written by the kind flags** of the descriptor kind `κ`. -/
theorem frameArgsBody_triple {Ok : List ℕ → Prop} {pa ca oa k c pl m : ℕ}
    {A AL : RowArgIdx} {q : ℕ} {R : DecodeIdx} {Y : RowCallIdx}
    (hW : c * (2 * s + 1) ≤ W) (hn : c * (2 * s + 1) + 1 + m ≤ n) (hk : k < c)
    (hG : L * (2 * s + 1) ≤ G) (hOk : ∀ g, Ok g → Small L s g ∧ write g pl 0 = g)
    (hpa : SetGlobals Q w W G pl pa Ok (fun g => g)
      (productArgsAt concreteParams.k A AL { A with port := q } R) 0 m)
    (hca : SetGlobals Q w W G pl ca Ok (fun g => g) (fun g => writes g (loadStoreWrites
      (lineArgsIns A R Y) (copyArgsStores concreteParams.m { A with port := q } Y) g)) 0 m)
    (hoa : SetGlobals Q w W G pl oa Ok (fun g => g) (fun g => writes g (loadStoreWrites
      (lineArgsIns A R Y) (otherArgsStores concreteParams.k { A with port := q }) g)) 0 m)
    {κ : DescKind (Fin (concreteParams.m + 1))} {g r : List ℕ} (hg : Ok g)
    (hg' : Ok (frameArgsAt A AL q R Y κ g)) (hr : Small c s r)
    (hp : g.getD R.product 0 = if κ = .product then 1 else 0)
    (hc : g.getD R.copy 0 = if κ.isCopy then 1 else 0) :
    Q.Triple w W G n (· = (g, r)) (frameArgsBody pa ca oa k R) fun y =>
      y.1 = frameArgsAt A AL q R Y κ g ∧ Small c s y.2 := by
  obtain ⟨hs, hpl⟩ := hOk g hg
  obtain ⟨hs', hpl'⟩ := hOk _ hg'
  have hw := hs.width_le.trans hG
  have hw' := hs'.width_le.trans hG
  have post : ∀ (l : List ℕ) (y : List ℕ × List ℕ), (y = (frameArgsAt A AL q R Y κ g, l) ∧
      Small c s y.2) → y.1 = frameArgsAt A AL q R Y κ g ∧ Small c s y.2 :=
    fun _ y hy => ⟨by rw [hy.1], hy.2⟩
  refine Triple.load_seq_of_small hW hw hr (i := 0) (by omega) (hs.getD_lt _) fun hr₁ => ?_
  by_cases hκp : κ = .product
  · subst hκp
    refine Triple.ite_of_lt (by simp [hp, getD_write_self])
      ((call_setGlobals hpa hg hpl hpl' hW hn hw hw' hr₁ hk).conseq (fun _ h => h) (post _))
  refine Triple.ite_of_ge (by simp [hp, hκp, getD_write_self]) ?_
  refine Triple.load_seq_of_small hW hw hr₁ (i := 0) (by omega) (hs.getD_lt _) fun hr₂ => ?_
  cases κ with
  | copy i j =>
    refine Triple.ite_of_lt (by simp [hc, DescKind.isCopy, getD_write_self])
      ((call_setGlobals hca hg hpl hpl' hW hn hw hw' hr₂ hk).conseq (fun _ h => h) (post _))
  | product => exact absurd rfl hκp
  | _ =>
    refine Triple.ite_of_ge (by simp [hc, DescKind.isCopy, getD_write_self])
      ((call_setGlobals hoa hg hpl hpl' hW hn hw hw' hr₂ hk).conseq (fun _ h => h) (post _))

omit [Fact P.Prime] in
/-- The frame of a row depends only on the frame registers. -/
private theorem FrameAt.congr {A : RowArgIdx} {Y : RowCallIdx} {r : DescentRow P}
    {g g' : List ℕ} (h : FrameAt A Y r g)
    (hfr : ∀ x ∈ frameRegs A Y, g'.getD x 0 = g.getD x 0) : FrameAt A Y r g' := by
  simp only [frameRegs, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil,
    or_false] at hfr
  refine ⟨?_, (hfr _ (.inl (.inr (.inl rfl)))).trans h.2.1, h.2.2.of_suffixes rfl rfl
    (fun j => (hfr _ (.inr ⟨j, rfl⟩)).trans (h.2.2.1 j)) fun x hx => hfr x ?_⟩
  · rw [← h.1]
    exact RowTaskArgs.map_congr fun x hx => hfr x (.inl (.inl hx))
  · simp only [RowCallIdx.stackRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp

/-- Writes of values below `2 ^ s` to registers below `L` keep the registers small. -/
private theorem small_writes :
    ∀ {g : List ℕ} {l : List (ℕ × ℕ)}, Small L s g → (∀ p ∈ l, p.1 < L ∧ p.2 < 2 ^ s) →
      Small L s (writes g l)
  | _, [], hg, _ => hg
  | _, p :: l, hg, h => small_writes (l := l) (hg.write (h p List.mem_cons_self).1
      (h p List.mem_cons_self).2) fun p' hp' => h p' (List.mem_cons_of_mem p hp')

/-- **One record of the frame of a row**: decode the descriptor (procedure `dc`), move the
environment (procedure `mv`), write the child arguments in place (`frameArgsBody`), and clear the
decoded fields, the port `q` and the left arguments `AL`. -/
def frameStepBody (dc mv pa ca oa k : ℕ) (R : DecodeIdx) (AL : RowArgIdx) (q : ℕ) : Stmt :=
  .seq (.call k dc []) (.seq (.call k mv []) (.seq (frameArgsBody pa ca oa k R)
    (frameClearBody (q :: AL.outputs ++ R.outputs))))

/-- **The registers of one record step**: after the decoding and the move, the child arguments
hold the frame of the child row, and the kind flags are those of the descriptor. -/
private theorem frameStep_args {mvF : List ℕ → List ℕ} {A AL : RowArgIdx} {q : ℕ}
    {R : DecodeIdx} {Y : RowCallIdx}
    (hnd : (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++ Y.stackRegs ++
      List.ofFn Y.env ++ R.outputs).Nodup)
    (hin : ∀ x ∈ [R.budget, R.slack, R.ports, R.prime], x ∉ R.outputs ∧ x ∉ List.ofFn Y.env)
    {r c' : DescentRow P} {ℓ e q' : ℕ} {l : DescentLine (DescentRow P) ℕ}
    (h : descentLine p N base low M₀ r ℓ e = some l) (hc : l.child = some (c', q'))
    {g : List ℕ} (hf : FrameAt A Y r g) (hidx : g.getD R.idx 0 = e)
    (hN : g.getD R.ports 0 = N) (hd : g.getD R.slack 0 = r.slack ℓ)
    (ha : g.getD R.task 0 = r.task.frame.a) (hP : g.getD R.prime 0 = P)
    (hM : g.getD R.budget 0 = r.budget)
    (hmvK : ∀ x ∉ List.ofFn Y.env, (mvF (R.decoded concreteParams.m g)).getD x 0 =
      (R.decoded concreteParams.m g).getD x 0)
    (hmvE : ∀ j, (mvF (R.decoded concreteParams.m g)).getD (Y.env j) 0 =
      RowCall.channelCode (ofEnv ((Desc.ofNat concreteParams.m N (r.slack ℓ) e).move r.task
        p.walk r.budget (r.slack ℓ) r.env) j)) :
    let D := Desc.ofNat concreteParams.m N (r.slack ℓ) e
    let g₂ := mvF (R.decoded concreteParams.m g)
    FrameAt A Y c' (frameArgsAt A AL q R Y D.kind g₂) ∧
      g₂.getD R.product 0 = (if D.kind = .product then 1 else 0) ∧
      g₂.getD R.copy 0 = if D.kind.isCopy then 1 else 0 := by
  intro D g₂
  have hR : R.outputs.Nodup ∧ (∀ o ∈ R.outputs, o ∉ List.ofFn Y.env) ∧
      ∀ x ∈ A.task.toList ++ Y.stackRegs ++ [R.budget, R.slack, R.ports, R.prime],
        x ∉ R.outputs ∧ x ∉ List.ofFn Y.env := by
    simp only [RowArgIdx.outputs, RowCallIdx.stackRegs, List.nodup_append, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnd hin ⊢
    grind
  have hfld : ∀ x ∈ R.fieldsAt concreteParams.m g, g₂.getD x.1 0 = x.2 := fun x hx =>
    (hmvK _ (hR.2.1 _ (List.mem_map_of_mem (f := Prod.fst) hx))).trans (R.getD_decoded hR.1 hx)
  have hkeep : ∀ x ∈ A.task.toList ++ Y.stackRegs ++ [R.budget, R.slack, R.ports, R.prime],
      g₂.getD x 0 = g.getD x 0 := fun x hx =>
    (hmvK x (hR.2.2 x hx).2).trans (getD_writes_of_not_mem (hR.2.2 x hx).1)
  have hD : R.desc concreteParams.m g = D := by simp only [DecodeIdx.desc, hN, hd, hidx, D]
  have hst : Y.Stores (.ofTask r.task) (ofEnv c'.env) g₂ := hf.2.2.of_suffixes rfl rfl
    (fun j => by rw [hmvE, (descentLine_child_task h hc).2.1])
    fun x hx => hkeep x (by simp [hx])
  refine ⟨frameAt_frameArgsAt h hc (hnd.sublist (List.sublist_append_left _ _)) ?_ hst hfld
    (fun x hx => hkeep x (List.mem_append_right _ hx)) hidx hN hd ha hP hM, ?_, ?_⟩
  · rw [← hf.1]
    exact RowTaskArgs.map_congr fun x hx =>
      hkeep x (List.mem_append_left _ (List.mem_append_left _ hx))
  · rw [← hD]
    exact hfld (R.product, if (R.desc concreteParams.m g).kind = .product then 1 else 0)
      (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields])
  · rw [← hD]
    exact hfld (R.copy, if (R.desc concreteParams.m g).kind.isCopy then 1 else 0)
      (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields])

omit [Fact P.Prime] in
/-- The frame registers are no scratch registers. -/
private theorem frameRegs_disjoint {A AL : RowArgIdx} {q : ℕ} {R : DecodeIdx} {Y : RowCallIdx}
    (hnd : (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++ Y.stackRegs ++
      List.ofFn Y.env ++ R.outputs).Nodup) :
    ∀ x ∈ frameRegs A Y, x ∉ q :: AL.outputs ++ R.outputs := by
  have hp : (frameRegs A Y ++ (q :: AL.outputs ++ R.outputs)).Perm
      (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++ Y.stackRegs ++
        List.ofFn Y.env ++ R.outputs) := List.perm_iff_count.mpr fun x => by
    simp only [frameRegs, RowArgIdx.outputs, RowCallIdx.stackRegs, List.count_append,
      List.count_cons, List.count_nil, List.cons_append]
    omega
  exact fun x hx => List.disjoint_of_nodup_append (hp.nodup_iff.mpr hnd) hx

/-- The child arguments go to frame registers, the port `q` and the left arguments `AL`. -/
private theorem frameArgsOutputs_sub {A AL : RowArgIdx} {q : ℕ} {Y : RowCallIdx}
    {κ : DescKind (Fin (concreteParams.m + 1))} :
    ∀ x ∈ frameArgsOutputs A AL q Y κ, x ∈ frameRegs A Y ∨ x ∈ q :: AL.outputs := fun x hx => by
  simp only [frameRegs, RowArgIdx.outputs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  cases κ <;>
    simp only [frameArgsOutputs, productArgsOutputs, copyArgsOutputs, RowArgIdx.outputs,
      RowCallIdx.stackRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    tauto

/-- **One record step meets the frame of the child row.** At registers that hold the frame of
the row `r`, the term `e` and the slack of the group `ℓ` in the decoding inputs, and zeros in the
scratch registers (`q`, `AL`, the decoded fields), the record step leads to registers that hold
the frame of the child row `c'` of the line and agree with the start outside the frame registers.
The procedures `dc`, `mv`, `pa`, `ca`, `oa` set the global registers (`SetGlobals`): the decoding,
the move of the environment by the descriptor (D-Q4, kept abstract by `mvF`) and the three writers
of the child arguments. `Ok` admits the registers along the way. -/
theorem frameStepBody_triple {Ok : List ℕ → Prop} {mvF : List ℕ → List ℕ}
    {dc mv pa ca oa k c pl m : ℕ} {A AL : RowArgIdx} {q : ℕ} {R : DecodeIdx} {Y : RowCallIdx}
    (hW : c * (2 * s + 1) ≤ W) (hn : c * (2 * s + 1) + 1 + m ≤ n) (hk : k < c)
    (hG : L * (2 * s + 1) ≤ G) (hOk : ∀ g, Ok g → Small L s g ∧ write g pl 0 = g)
    (hdc : SetGlobals Q w W G pl dc Ok (fun g => g) (R.decoded concreteParams.m) 0 m)
    (hmv : SetGlobals Q w W G pl mv Ok (fun g => g) mvF 0 m)
    (hpa : SetGlobals Q w W G pl pa Ok (fun g => g)
      (productArgsAt concreteParams.k A AL { A with port := q } R) 0 m)
    (hca : SetGlobals Q w W G pl ca Ok (fun g => g) (fun g => writes g (loadStoreWrites
      (lineArgsIns A R Y) (copyArgsStores concreteParams.m { A with port := q } Y) g)) 0 m)
    (hoa : SetGlobals Q w W G pl oa Ok (fun g => g) (fun g => writes g (loadStoreWrites
      (lineArgsIns A R Y) (otherArgsStores concreteParams.k { A with port := q }) g)) 0 m)
    (hnd : (RowArgIdx.outputs { A with port := q } ++ AL.outputs ++ Y.stackRegs ++
      List.ofFn Y.env ++ R.outputs).Nodup)
    (hin : ∀ x ∈ [R.budget, R.slack, R.ports, R.prime], x ∉ R.outputs ∧ x ∉ List.ofFn Y.env)
    (hsc : ∀ x ∈ q :: AL.outputs ++ R.outputs, x < L)
    {r c' : DescentRow P} {ℓ e q' : ℕ} {l : DescentLine (DescentRow P) ℕ}
    (h : descentLine p N base low M₀ r ℓ e = some l) (hc : l.child = some (c', q'))
    {g lr : List ℕ} (hf : FrameAt A Y r g)
    (hz : ∀ x ∈ q :: AL.outputs ++ R.outputs, g.getD x 0 = 0) (hidx : g.getD R.idx 0 = e)
    (hN : g.getD R.ports 0 = N) (hd : g.getD R.slack 0 = r.slack ℓ)
    (ha : g.getD R.task 0 = r.task.frame.a) (hP : g.getD R.prime 0 = P)
    (hM : g.getD R.budget 0 = r.budget)
    (hmvK : ∀ x ∉ List.ofFn Y.env, (mvF (R.decoded concreteParams.m g)).getD x 0 =
      (R.decoded concreteParams.m g).getD x 0)
    (hmvE : ∀ j, (mvF (R.decoded concreteParams.m g)).getD (Y.env j) 0 =
      RowCall.channelCode (ofEnv ((Desc.ofNat concreteParams.m N (r.slack ℓ) e).move r.task
        p.walk r.budget (r.slack ℓ) r.env) j))
    (hOk₀ : Ok g) (hOk₁ : Ok (R.decoded concreteParams.m g))
    (hOk₂ : Ok (mvF (R.decoded concreteParams.m g)))
    (hOk₃ : Ok (frameArgsAt A AL q R Y (Desc.ofNat concreteParams.m N (r.slack ℓ) e).kind
      (mvF (R.decoded concreteParams.m g))))
    (hr : Small c s lr) :
    Q.Triple w W G n (· = (g, lr)) (frameStepBody dc mv pa ca oa k R AL q) fun y =>
      FrameAt A Y c' y.1 ∧ Small L s y.1 ∧ (∀ x ∉ frameRegs A Y, y.1.getD x 0 = g.getD x 0) ∧
        Small c s y.2 := by
  obtain ⟨hF₃, hp, hcp⟩ := frameStep_args (AL := AL) (q := q) hnd hin h hc hf hidx hN hd ha hP
    hM hmvK hmvE
  have hw : ∀ g, Ok g → width g ≤ G := fun g h => (hOk g h).1.width_le.trans hG
  have hs₃ := (hOk _ hOk₃).1
  refine Triple.seq (call_setGlobals hdc hOk₀ (hOk _ hOk₀).2 (hOk _ hOk₁).2 hW hn (hw _ hOk₀)
    (hw _ hOk₁) hr hk) fun x hx => ?_
  obtain ⟨rfl, hr₁⟩ := hx
  refine Triple.seq (call_setGlobals hmv hOk₁ (hOk _ hOk₁).2 (hOk _ hOk₂).2 hW hn (hw _ hOk₁)
    (hw _ hOk₂) hr₁ hk) (fun x hx => ?_) _ rfl
  obtain ⟨rfl, hr₂⟩ := hx
  refine Triple.seq (frameArgsBody_triple hW hn hk hG hOk hpa hca hoa hOk₂ hOk₃ hr₂ hp hcp)
    (fun x hx => ?_) _ rfl
  obtain ⟨⟨g₃, r₃⟩, rfl, hr₃⟩ : ∃ x' : List ℕ × List ℕ, x' = x ∧ Small c s x.2 := ⟨x, rfl, hx.2⟩
  obtain rfl : g₃ = _ := hx.1
  refine ⟨_, runs_storesStmt (P := Q) (w := w) (n := n) (hr₃.width_le.trans hW)
    (Base := Small L s) (fun g' hg' => hg'.width_le.trans hG) _ _ hs₃ fun g' hg' p hp => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact hg'.write (hsc j hj) (Nat.two_pow_pos s)
  simp only [List.map_map, Function.comp_def, Expr.eval_const]
  have hkeys : ((q :: AL.outputs ++ R.outputs).map fun j => (j, 0)).map Prod.fst =
      q :: AL.outputs ++ R.outputs := by simp [Function.comp_def]
  refine ⟨hF₃.congr fun x hx => getD_writes_of_not_mem (hkeys ▸ frameRegs_disjoint hnd x hx),
    small_writes hs₃ fun p hp => ?_, fun x hx => ?_, hr₃⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    exact ⟨hsc j hj, Nat.two_pow_pos s⟩
  by_cases hxs : x ∈ q :: AL.outputs ++ R.outputs
  · rw [getD_writes_of_forall (v := 0) (hkeys ▸ hxs) fun p hp _ => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      rfl, hz x hxs]
  rw [getD_writes_of_not_mem (hkeys ▸ hxs), getD_frameArgsAt_of_not_mem fun h' =>
    (frameArgsOutputs_sub x h').elim hx fun h'' => hxs (List.mem_append_left _ h''),
    hmvK _ fun h' => hx (List.mem_append_right _ h')]
  exact getD_writes_of_not_mem fun h' => hxs (List.mem_append_right _ h')

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
