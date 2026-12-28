/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SegmentIndex
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Slot
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkLayout
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.GraphInput

/-!
# Copying a compact signature into a fresh instance

A use site knows the base and capacity of its block, but the root and
child indices only become available at run time. The program reads the
global index, redirects children into local addresses, and exchanges the
root with entry zero. A guarded read leaves all surplus slots as fresh
variables. There is no copying or traversal of a type tree.

## Main results

* `Slot.copy_eval` proves one field of a new solver input. Its time and
  register bounds are independent of the type and its number of uses.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM ScopedRow

namespace Slot

variable {n b M w N : ℕ}

/-- Move an index between the compacted and caller conventions. -/
private def swapCode (root i : PRAM.Expr) : PRAM.Expr :=
  .select (.equal i root) (.literal 0)
    (.select (.equal i (.literal 0)) root i)

variable {mem : Memory M w}

private theorem swap_eval {t u r v : ℕ} {root i : Fin (b + 1)} {e f : PRAM.Expr}
    (one : WordRAM.Fits w 1) (x : Evaluates mem e root.val t r)
    (y : Evaluates mem f i.val u v) :
    Evaluates mem (swapCode e f) (Equiv.swap root 0 i).val
      (u + t + 2 + (u + 3 + max t u)) (max (r + 1) (max v 2)) := by
  have zero := Evaluates.literal mem (WordRAM.fits_zero w)
  have left := y.equal x one
  have right := y.equal zero one
  rw [Equiv.swap_apply_def]
  simp only [Fin.val_eq_val] at left
  refine (left.select (t₂ := u + 3 + max t u) (r₂ := max (max v 2) (max r v)) ?_).mono
    (by omega) (by omega)
  by_cases same : i = root
  · simp only [same, ite_true, one_ne_zero, ite_false]
    exact zero.mono (by omega) (by omega)
  simp only [ite_eq_right same, ite_true]
  apply right.select (t₂ := max t u) (r₂ := max r v)
  by_cases z : i = 0
  · simp only [z, Fin.val_zero, ite_true, one_ne_zero, ite_false]
    exact x.mono (by omega) (by omega)
  · have ne : i.val ≠ 0 := fun h => z (Fin.ext h)
    simp only [ite_eq_right z, ite_eq_right ne, ite_true]
    exact y.mono (by omega) (by omega)

variable (q : Segment n) (idx : LiveIndex n M) (src : Marking.Source n M)

/-- The root's compact address, before the exchange with zero. -/
private def compactRoot := q.address idx (.readAt src.root)

private def redirect (base : ℕ) (col : Block n M) (old : PRAM.Expr) : PRAM.Expr :=
  .bin .add (.literal base) (swapCode (compactRoot q idx src)
    (q.address idx (.readIndexed col.base old)))

private def leafCode (base i : ℕ) (j : Fin 3) : PRAM.Expr :=
  if j.val = 1 then .literal (base + i) else .literal 0

private def active (base i : ℕ) (old : PRAM.Expr) (j : Fin 3) : PRAM.Expr :=
  let col := if j.val = 1 then src.table.left else src.table.right
  .select (.readIndexed src.table.tag.base old)
    (if j.val = 0 then .literal 3 else redirect q idx src base col old)
    (leafCode base i j)

/-- Field `j` of a fresh instance at `base`, for the processor writing row `i`. -/
def copy (base i : ℕ) (j : Fin 3) : PRAM.Expr :=
  let k := swapCode (compactRoot q idx src) (.literal i)
  .select (.less k (q.lengthCode idx))
    (active q idx src base i (q.old idx k) j) (leafCode base i j)

variable {s : Signature} {q : Segment s.size} {idx : LiveIndex s.size M}
  {src : Marking.Source s.size M} {mask : Fin s.size → Bool} {base : ℕ}
  {atRow : Fin (b + 1) → Fin N}

private theorem leaf_eval (size : ∀ i, WordRAM.Fits w (atRow i).val)
    (loc : ∀ i, (atRow i).val = base + i.val)
    (i : Fin (b + 1)) (j : Fin 3) :
    Evaluates mem (leafCode base i.val j) ((leaf (atRow i)).field j) 1 1 := by
  have fit := size i
  change Evaluates mem (leafCode base i.val j) ((ScopedRow.bound (atRow i)).field j) 1 1
  rw [loc] at fit
  simp only [leafCode, ScopedRow.field, loc]
  by_cases h : j.val = 1
  · simpa [h] using! Evaluates.literal mem fit
  · simpa [h] using! Evaluates.literal mem (WordRAM.fits_zero w)

variable (width : M ≤ 2 ^ w) (three : WordRAM.Fits w 3) (size : ∀ i, WordRAM.Fits w (atRow i).val)
  (maps : idx.Maps mask mem) (ok : q.Restricts mask s.mask.get)
  (desc : Marking.Source.Reads s src mem) (loc : ∀ i, (atRow i).val = base + i.val)
  (fits : s.trim.size ≤ b + 1)

include width maps ok desc fits in
private theorem root_eval :
    Evaluates mem (compactRoot q idx src) (s.trim.root.castLE fits).val 25 3 := by
  have read := Evaluates.readAt mem src.root (Fin.val_lt_of_le _ width)
  rw [desc.2] at read
  exact q.root_eval width maps ok read

include width three size maps ok desc loc fits in
private theorem redirect_eval {col : Block s.size M} {old : PRAM.Expr}
    {k z : Fin s.trim.size} (here : Evaluates mem old (s.origin k).val 133 5)
    (data : (mem (col.cell (s.origin k))).val = (s.origin z).val) :
    Evaluates mem (redirect q idx src base col old)
      (atRow (Equiv.swap (s.trim.root.castLE fits) 0 (z.castLE fits))).val 911 7 := by
  have child := here.readIndexed (base := col.base) (addr := col.cell (s.origin k))
    rfl (Fin.val_lt_of_le _ width)
  rw [data] at child
  have read := q.address_eval width maps ok child
  have addr := swap_eval (three.of_le (by decide : 1 ≤ 3))
    (root_eval width maps ok desc fits) (i := z.castLE fits) read
  have fit := size (Equiv.swap (s.trim.root.castLE fits) 0 (z.castLE fits))
  rw [loc] at fit ⊢
  exact (Evaluates.literal mem (fit.of_le (Nat.le_add_right _ _))).bin (op := .add) addr fit

include width three size maps ok desc loc fits in
private theorem active_eval {old : PRAM.Expr} {i : Fin (b + 1)} {k : Fin s.trim.size}
    (here : Evaluates mem old (s.origin k).val 133 5)
    (eq : Equiv.swap (s.trim.root.castLE fits) 0 i = k.castLE fits) (j : Fin 3) :
    Evaluates mem (active q idx src base i.val old j)
      (((save s.trim fits s.trim_live).edges.row atRow i).field j) 1048 7 := by
  have tag := here.readIndexed (base := src.table.tag.base)
    (addr := src.table.tag.cell (s.origin k)) rfl (Fin.val_lt_of_le _ width)
  have data := desc.1 (s.origin k)
  rw [← s.origin_edges] at data
  unfold Arrows.row active
  simp only [save_edges, eq]
  erw [Signature.pad_edges fits k]
  cases edge : s.trim.edges k with
  | none =>
    simp only [edge, Option.map_none] at data
    rw [data] at tag
    exact tag.select (t₂ := 911) (r₂ := 7) (by
      rw [ite_eq_left rfl]
      exact (leaf_eval size loc i j).mono (by decide) (by decide))
  | some pair =>
    obtain ⟨a, c⟩ := pair
    simp only [edge, Option.map_some, Prod.map] at data
    obtain ⟨one, left, right⟩ := data
    rw [one] at tag
    apply tag.select (t₂ := 911) (r₂ := 7)
    rw [ite_eq_right (by decide)]
    simp only [Option.map_some, Prod.map, ScopedRow.field]
    split_ifs
    · exact (Evaluates.literal _ three).mono (by decide) (by decide)
    · exact redirect_eval width three size maps ok desc loc fits here left
    · exact redirect_eval width three size maps ok desc loc fits here right

include width three size maps ok desc loc fits in
theorem copy_eval (i : Fin (b + 1)) (j : Fin 3) :
    Evaluates mem (copy q idx src base i.val j)
      (((save s.trim fits s.trim_live).edges.row atRow i).field j)
      1118 7 := by
  let k := Equiv.swap (s.trim.root.castLE fits) 0 i
  have fit := size i
  rw [loc] at fit
  have small := fit.of_le (Nat.le_add_left _ _)
  have swapped := swap_eval (three.of_le (by decide : 1 ≤ 3))
    (root_eval width maps ok desc fits) (i := i) (.literal mem small)
  have test := swapped.less (q.length_eval width maps ok)
  apply test.select (t₂ := 1048) (r₂ := 7)
  by_cases hi : k.val < s.trim.size
  · let x : Fin s.trim.size := ⟨k.val, hi⟩
    rw [ite_eq_left hi, ite_eq_right (by decide)]
    have old := q.old_eval width maps ok (i := x) swapped
    exact active_eval width three size maps ok desc loc fits old rfl j
  · rw [ite_eq_right hi, ite_eq_left rfl]
    have pad : (save s.trim fits s.trim_live).edges i = none := by
      rw [save_edges]
      change Option.map _ ((s.trim.pad fits).edges k) = none
      simp [Signature.pad, hi]
    rw [Arrows.row, pad]
    exact (leaf_eval size loc i j).mono (by decide) (by decide)

end Slot

end Cslib.LambdaCalculus.HindleyMilner
