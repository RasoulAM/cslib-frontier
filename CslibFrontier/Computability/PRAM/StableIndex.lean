/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.PrefixSum
public import Mathlib.Data.List.FinRange
import CslibFrontier.Foundations.Data.List.SortedCount

/-!
# Stable indices for a filtered array

Scan selection bits in place. The word at each selected entry is one plus
its new address, relative to the output block. Every address in the output
prefix has exactly one owner. The input can be any mask, including the all-zero
mask. Entries that are absent need no address.

## Main results

* `count_get` gives the position of a selected element in input order.
* `Block.prefixSum_bits` obtains the index from a block of bits.
-/

public section

namespace Cslib.PRAM

namespace StableIndex

variable {n : ℕ} (keep : Fin n → Bool)

/-- Number of retained entries among the first `j`. -/
@[expose] def count (j : ℕ) : ℕ :=
  (((List.finRange n).take j).filter keep).length

theorem count_le (j : ℕ) : count keep j ≤ n :=
  (List.length_filter_le ..).trans (by simp)

theorem count_lt (i : Fin n) : count keep i.val < n :=
  ((List.length_filter_le ..).trans (List.length_take_le ..)).trans_lt i.isLt

theorem count_mono {i j : ℕ} (h : i ≤ j) : count keep i ≤ count keep j :=
  ((List.take_sublist_take_left (l := List.finRange n) h).filter keep).length_le

theorem count_end : count keep n = ((List.finRange n).filter keep).length := by
  rw [count, List.take_of_length_le (by simp)]

theorem count_next (i : Fin n) :
    count keep (i.val + 1) = count keep i.val + (keep i).toNat := by
  have lt : i.val < (List.finRange n).length := by simp
  rw [count, count, List.take_succ_eq_append_getElem lt, List.filter_append,
    List.length_append, List.getElem_finRange]
  change _ + ([i].filter keep).length = _ + (keep i).toNat
  cases eq : keep i <;> simp [eq]

/-- Equality of two scan entries tests that the intervening interval is empty. -/
theorem count_eq_iff {l h : ℕ} (le : l ≤ h) :
    count keep l = count keep h ↔ ∀ i, l ≤ i.val → i.val < h → keep i = false := by
  constructor
  · intro same i lo hi
    have a := count_mono keep lo
    have b := count_mono keep (show i.val + 1 ≤ h from hi)
    rw [count_next] at b
    cases e : keep i with
    | false => rfl
    | true => rw [e, Bool.toNat_true] at b; omega
  · intro empty
    induction le with
    | refl => exact rfl
    | @step h old ih =>
      rw [ih (fun j a b => empty j a (Nat.lt_succ_of_lt b))]
      by_cases lt : h < n
      · let i : Fin n := ⟨h, lt⟩
        rw [count_next keep i, empty i old (Nat.lt_succ_self _), Bool.toNat_false, Nat.add_zero]
      · have full : (List.finRange n).length ≤ h := by simpa using Nat.le_of_not_gt lt
        rw [count, count, List.take_of_length_le full,
          List.take_of_length_le (full.trans (Nat.le_succ h))]

theorem count_get (i : Fin n) (ok : keep i) :
    ((List.finRange n).filter keep)[count keep i.val]? = some i := by
  have lt : i.val < (List.finRange n).length := by simp
  have atIndex : (List.finRange n)[i.val] = i := List.getElem_finRange lt
  simpa only [count, List.countP_eq_length_filter, atIndex] using!
    ForMathlib.List.getElem?_filter_countP_take keep lt (by rwa [atIndex])

theorem count_inj {i j : Fin n} (hi : keep i) (hj : keep j)
    (eq : count keep i.val = count keep j.val) : i = j := by
  have a := count_get keep i hi
  rw [eq, count_get keep j hj] at a
  exact (Option.some.inj a).symm

theorem count_of_get (j : Fin ((List.finRange n).filter keep).length) :
    count keep (((List.finRange n).filter keep).get j).val = j.val := by
  let l := (List.finRange n).filter keep
  have ok : keep (l.get j) := (List.mem_filter.mp (List.get_mem _ j)).2
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (count_get keep _ ok)
  have same : (⟨_, lt⟩ : Fin l.length) = j :=
    ((List.nodup_finRange _).filter keep).get_inj_iff.mp eq
  exact congrArg Fin.val same

end StableIndex

open StableIndex

variable {n M w P : ℕ}

/-- Inclusive counts stored in a block. The last word gives the output
size, and a selected entry can be relocated by subtracting one. -/
@[expose] def Block.Ranks (b : Block n M) (keep : Fin n → Bool) (mem : Memory M w) :=
  ∀ i, (mem (b.cell i)).val = count keep (i.val + 1)

/-- Inclusive scan read as a count before position `k`. -/
def Block.countBefore (a : Block n M) (k : ℕ) : PRAM.Expr :=
  if h : 0 < k ∧ k ≤ n then .readAt (a.cell ⟨k - 1, by omega⟩) else .literal 0

theorem Block.Ranks.countBefore {a : Block n M} {mask : Fin n → Bool}
    {mem : Memory M w} (width : M ≤ 2 ^ w) (maps : a.Ranks mask mem)
    {k : ℕ} (le : k ≤ n) : Evaluates mem (a.countBefore k) (count mask k) 2 1 := by
  cases k with
  | zero =>
    simp only [Block.countBefore, lt_self_iff_false, false_and, dite_false]
    have eq : count mask 0 = 0 := by simp [count]
    rw [eq]
    exact (Evaluates.literal mem (WordRAM.fits_zero w)).mono (by decide) le_rfl
  | succ k =>
    have get := Evaluates.readAt mem (a.cell ⟨k, le⟩) (Fin.val_lt_of_le _ width)
    rw [maps] at get
    rw [Block.countBefore, dite_eq_left (And.intro (Nat.succ_pos k) le)]
    exact get

/-- Two disjoint blocks of the same length leave enough bits to store
the length, even when the whole address space is in use. -/
theorem Block.fits_length_of_disjoint {b work : Block n M} (width : M ≤ 2 ^ w)
    (apart : Disjoint (Set.range b.cell) (Set.range work.cell)) : WordRAM.Fits w n := by
  by_cases pos : 0 < n
  · have lt : n < M := by
      by_contra! h
      have endB := b.bounds
      have endW := work.bounds
      have eq : b.cell ⟨0, pos⟩ = work.cell ⟨0, pos⟩ := by
        apply Fin.ext
        simp only [Block.cell]
        omega
      exact Set.disjoint_left.mp apart ⟨_, eq⟩ ⟨_, rfl⟩
    exact lt.trans_le width
  · simp [show n = 0 by omega]

theorem Block.prefixSum_bits (b work : Block n M) (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (apart : Disjoint (Set.range b.cell) (Set.range work.cell))
    {mem : Memory M w} {keep : Fin n → Bool}
    (bits : ∀ i, (mem (b.cell i)).val = (keep i).toNat) (rule : WriteRule) :
    (b.prefixSum work : Program P).FramedSpec rule mem (Set.range b.cell ∪ Set.range work.cell)
      ⟨16 * Nat.clog 2 n, 24 * n, M + 3 * n⟩ (b.Ranks keep) := by
  have fit := fits_length_of_disjoint width apart
  exact b.prefixSum_spec work lanes width apart
    ⟨by simp [count], fun i => ⟨by rw [bits, count_next], fit.of_le (count_le _ _)⟩⟩ rule
end Cslib.PRAM
