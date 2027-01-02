/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.ColePermutation
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Linking equal keys in input order

Sort the keys stably, compare adjacent slots, and scatter the successor slots back to the
original positions. The length of the array stands for the end of a run. In particular the
last slot needs no read beyond the real prefix of the sort, even when a padding key agrees
with a real key.

## Main results

* `linkProgram_spec` proves that the CREW program builds all links in input order.
* `nextSlot_cases` and `nextSlot_le` characterize the result at each slot.
-/

public section

namespace Cslib.PRAM.Cole

open WordRAM (Fits)

variable {n M P w : ℕ}

-- The input slot following the slot at sorted position `i` in the same run, or `n`.
private noncomputable def runNext (key : Fin n → ℕ) (i : Fin n) : ℕ :=
  if h : i.val + 1 < n then
    let j : Fin n := ⟨i.val + 1, h⟩
    if key (Tuple.sort key j) = key (Tuple.sort key i) then (Tuple.sort key j).val else n
  else n

/-- The result at an original input slot after scattering the links. -/
noncomputable def nextSlot (key : Fin n → ℕ) (x : Fin n) : ℕ :=
  runNext key ((Tuple.sort key).symm x)

private theorem sort_lt_iff {key : Fin n → ℕ} {i j : Fin n}
    (same : key (Tuple.sort key i) = key (Tuple.sort key j)) :
    Tuple.sort key i < Tuple.sort key j ↔ i < j := by
  constructor
  · exact fun h => lt_of_not_ge fun he => h.not_ge (Tuple.isStable_sort key he same.symm)
  · exact fun h => lt_of_le_of_ne (Tuple.isStable_sort key h.le same)
      (fun he => h.ne ((Tuple.sort key).injective he))

/-- The link either ends a run or is a larger input position with the same key. -/
theorem nextSlot_cases (key : Fin n → ℕ) (x : Fin n) :
    nextSlot key x = n ∨
      ∃ y : Fin n, nextSlot key x = y ∧ x < y ∧ key y = key x := by
  obtain ⟨i, rfl⟩ := (Tuple.sort key).surjective x
  rw [nextSlot, Equiv.symm_apply_apply, runNext]
  split
  · dsimp only
    split
    · rename_i h
      exact .inr ⟨_, rfl, (sort_lt_iff h.symm).2 (Nat.lt_succ_self _), h⟩
    · exact .inl rfl
  · exact .inl rfl

/-- No equal key is skipped by a link. -/
theorem nextSlot_le {key : Fin n → ℕ} {x y : Fin n} (lt : x < y) (same : key x = key y) :
    nextSlot key x ≤ y := by
  obtain ⟨i, rfl⟩ := (Tuple.sort key).surjective x
  obtain ⟨j, rfl⟩ := (Tuple.sort key).surjective y
  have hij := (sort_lt_iff same).1 lt
  have h : i.val + 1 < n := Nat.lt_of_le_of_lt hij j.isLt
  let k : Fin n := ⟨i.val + 1, h⟩
  have eq : key (Tuple.sort key k) = key (Tuple.sort key i) :=
    (Tuple.monotone_sort key).eq_of_ge_of_le (a₁ := i) (a₂ := j) same (Nat.le_succ _) hij
  rw [nextSlot, Equiv.symm_apply_apply, runNext, dite_eq_left h]
  exact (ite_eq_left eq).trans_le (Tuple.isStable_sort key (show k ≤ j from hij) (eq.trans same))

private def nextCode (scratch : Block (permutationWords n) M) (i : Fin n) : Expr :=
  if h : i.val + 1 < n then
    let j : Fin n := ⟨i.val + 1, h⟩
    .select (.equal (keyAt scratch j) (keyAt scratch i)) (sourceCode scratch j) (.literal n)
  else .literal n

/-- Sort packed keys and scatter links to the original input slots. The output block can
overlap the sorting scratch, since the scatter reads a single snapshot. -/
def linkProgram (scratch : Block (permutationWords n) M) (output : Block n M)
    (keyCode : Fin n → Expr) (maxKey : ℕ) : Program P :=
  (permutationProgram scratch keyCode maxKey).seq
    (.stage (output.scatter (sourceCode scratch) (nextCode scratch)))

/-- Cost of sorting and one scatter, with the cost of reading each key supplied by the caller. -/
@[expose] def linkLimit (n M keyTime keySpace : ℕ) : Usage :=
  (permutationLimit n M keyTime keySpace).thenDo ⟨22, 1 + n * 21, M + n * 4⟩

private theorem next_eval {scratch : Block (permutationWords n) M} {memory : Memory M w}
    {key : Fin n → ℕ} (size : Fits w (padded n))
    (source : ∀ i, Evaluates memory (sourceCode scratch i) (Tuple.sort key i).val 4 2)
    (read : ∀ i, Evaluates memory (keyAt scratch i) (key (Tuple.sort key i)) 4 2) (i : Fin n) :
    Evaluates memory (nextCode scratch i) (runNext key i) 14 3 := by
  have last := Evaluates.literal memory (size.of_le (Nat.le_pow_clog Nat.one_lt_two n))
  have one := size.of_le (show 1 ≤ padded n from Nat.two_pow_pos _)
  unfold nextCode runNext
  split
  · rename_i h
    let j : Fin n := ⟨i.val + 1, h⟩
    refine ((read j).equal (read i) one).select (t₂ := 4) (r₂ := 2) ?_
    by_cases same : key (Tuple.sort key j) = key (Tuple.sort key i)
    · simpa only [j, same, ↓reduceIte, one_ne_zero] using source j
    · simpa only [j, same, ↓reduceIte] using last.mono (t₂ := 4) (r₂ := 2) (by decide) (by decide)
  · exact last.mono (by decide) (by decide)

/-- For each input position, write the next larger position with the same key, or `n`.
See `nextSlot_cases` and `nextSlot_le` for the two defining properties. -/
theorem linkProgram_spec (scratch : Block (permutationWords n) M) (output : Block n M)
    (memory : Memory M w) (workers : 7 * bankSize (Nat.clog 2 n) ≤ P) (width : M ≤ 2 ^ w)
    {maxKey : ℕ} (packWidth : maxKey * padded n + padded n ≤ 2 ^ w)
    {keyCode : Fin n → Expr} {key : Fin n → ℕ} (bounded : ∀ i, key i ≤ maxKey)
    (keyTime keySpace : ℕ)
    (read : ∀ j, Evaluates memory (keyCode j) (key j) keyTime keySpace) :
    (linkProgram scratch output keyCode maxKey : Program P).FramedSpec .crew memory
      (Set.range scratch.cell ∪ Set.range output.cell) (linkLimit n M keyTime keySpace)
      (fun m => ∀ i, (m (output.cell i)).val = nextSlot key i) := by
  refine (permutationProgram_spec scratch memory workers width packWidth bounded keyTime
    keySpace read).seq ?_
  intro mem sorted
  have size := padded_fits scratch width
  obtain ⟨src, keys⟩ := permutation_reads (scratch := scratch) width sorted
  have lanes : n ≤ P := by simpa using fieldLanes (f := 1) workers (by decide)
  refine (output.scatter_spec lanes (fun i => Fin.val_lt_of_le (output.cell i) width)
    (Tuple.sort key).injective src (next_eval size src keys) .crew).map ?_
  intro after done i
  simpa only [Equiv.apply_symm_apply, nextSlot] using done ((Tuple.sort key).symm i)

end Cslib.PRAM.Cole
