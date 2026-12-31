/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.ColePermutation
public import CslibFrontier.Foundations.Data.Fin.SortedRuns
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Keeping the first occurrence of every positive key

Reserve key zero for inactive records. In stable sorted order a single
strict comparison with the preceding key, or with zero at the first
position, tests both activity and uniqueness. Scatter this bit to the
original input position.
-/

public section

namespace Cslib.PRAM.Cole

open Cslib.ForMathlib.Fin.SortedRuns
open WordRAM (Fits)

variable {n M P w : ℕ} {key : Fin n → ℕ} {i : Fin n}

/-- Original slots at the heads of all positive runs. -/
noncomputable def heads (key : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < key i ∧
    IsHead (key ∘ Tuple.sort key) ((Tuple.sort key).symm i)

theorem mem_heads : i ∈ heads key ↔ 0 < key i ∧
    IsHead (key ∘ Tuple.sort key) ((Tuple.sort key).symm i) := by
  simp [heads]

theorem heads_injective (key : Fin n → ℕ) : Set.InjOn key ↑(heads key) := by
  intro a ha b hb h
  apply (Tuple.sort key).symm.injective
  apply head_unique (Tuple.monotone_sort key) (mem_heads.1 ha).2 (mem_heads.1 hb).2
  simpa using h

theorem earlier_of_notMem_heads (pos : 0 < key i) (skip : i ∉ heads key) :
    ∃ j < i, key j = key i := by
  let p := Tuple.sort key
  obtain ⟨k, rfl⟩ := p.surjective i
  obtain ⟨l, hl, head, same⟩ := exists_head (key ∘ p) k
  have le : p l ≤ p k := Tuple.isStable_sort key hl same
  refine ⟨p l, le.lt_of_ne ?_, same⟩
  intro eq
  have he := p.injective eq
  subst l
  refine skip (mem_heads.2 ⟨pos, ?_⟩)
  change IsHead (key ∘ p) (p.symm (p k))
  rwa [Equiv.symm_apply_apply]

/-- Value to scatter at sorted position `i`. -/
private def headCode (scratch : Block (permutationWords n) M) (i : Fin n) : Expr :=
  let prev := if i.val = 0 then Expr.literal 0 else keyAt scratch (Order.pred i)
  .less prev (keyAt scratch i)

/-- Stable sort and scatter the positive run-head flags. -/
def headProgram (scratch : Block (permutationWords n) M) (output : Block n M)
    (keyCode : Fin n → Expr) (maxKey : ℕ) : Program P :=
  (permutationProgram scratch keyCode maxKey).seq
    (.stage (output.scatter (sourceCode scratch) (headCode scratch)))

/-- One comparison and scatter after the sort. -/
@[expose] def headLimit (n M keyTime keySpace : ℕ) : Usage :=
  (permutationLimit n M keyTime keySpace).thenDo ⟨17, 1 + n * 16, M + n * 4⟩

private theorem head_eval {scratch : Block (permutationWords n) M} {memory : Memory M w}
    (read : ∀ i, Evaluates memory (keyAt scratch i) (key (Tuple.sort key i)) 4 2) (i : Fin n) :
    Evaluates memory (headCode scratch i)
      (if Tuple.sort key i ∈ heads key then 1 else 0) 9 3 := by
  let p := Tuple.sort key
  let v := if i.val = 0 then 0 else key (p (Order.pred i))
  have prev : Evaluates memory
      (if i.val = 0 then .literal 0 else keyAt scratch (Order.pred i)) v 4 2 := by
    unfold v
    split
    · exact (Evaluates.literal _ (Nat.two_pow_pos w)).mono (by decide) (by decide)
    · exact read _
  have le : key (p (Order.pred i)) ≤ key (p i) := Tuple.monotone_sort key (Order.pred_le i)
  have test : v < key (p i) ↔ p i ∈ heads key := by
    rw [mem_heads]
    change v < key (p i) ↔ 0 < key (p i) ∧ IsHead (key ∘ p) (p.symm (p i))
    rw [Equiv.symm_apply_apply, IsHead]
    by_cases h : i.val = 0
    · simp [v, h]
    · simp only [Function.comp_apply, v, ite_eq_right h, h, false_or]
      omega
  simp only [← show v < key (Tuple.sort key i) ↔ Tuple.sort key i ∈ heads key from test]
  exact prev.less (read i)

/-- In one run produce a Boolean at every input slot, including zero keys. -/
theorem headProgram_spec (scratch : Block (permutationWords n) M) (output : Block n M)
    (memory : Memory M w) (workers : 7 * bankSize (Nat.clog 2 n) ≤ P) (width : M ≤ 2 ^ w)
    {maxKey : ℕ} (packWidth : maxKey * padded n + padded n ≤ 2 ^ w)
    {keyCode : Fin n → Expr} (bounded : ∀ i, key i ≤ maxKey) (keyTime keySpace : ℕ)
    (read : ∀ j, Evaluates memory (keyCode j) (key j) keyTime keySpace) :
    (headProgram scratch output keyCode maxKey : Program P).FramedSpec .crew memory
      (Set.range scratch.cell ∪ Set.range output.cell) (headLimit n M keyTime keySpace)
      (fun m => ∀ i, (m (output.cell i)).val = if i ∈ heads key then 1 else 0) := by
  refine (permutationProgram_spec scratch memory workers width packWidth bounded keyTime
    keySpace read).seq ?_
  intro mem sorted
  obtain ⟨src, keys⟩ := permutation_reads (scratch := scratch) width sorted
  have lanes : n ≤ P := by simpa using fieldLanes (f := 1) workers (by decide)
  refine (output.scatter_spec lanes (fun i => Fin.val_lt_of_le (output.cell i) width)
    (Tuple.sort key).injective src (head_eval keys) .crew).map ?_
  intro after done i
  simpa only [Equiv.apply_symm_apply] using done ((Tuple.sort key).symm i)

end Cslib.PRAM.Cole
