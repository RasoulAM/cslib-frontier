/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Finite-array permutations and ranks

Use ordinary `List.Perm` on `List.ofFn` to transport predicates and their multiplicities.
If an entry has a unique key, its sorted position is the number of strictly smaller keys;
other keys may repeat. The key order need only be a partial order.

## Main results

* `List.Perm.exists_ofFn_iff`, `List.Perm.existsUnique_ofFn_iff`: predicate transport.
* `List.Perm.card_filter_ofFn_eq`: preservation of predicate counts.
* `List.countP_range_eq_card_filter`: counting the numbers below `n` that pass a test is counting
  the elements of `Fin n` that pass it.
* `List.countP_eq_card_filter_getElem`: elements of a list `xs` passing `p` are counted by the
  indices in `Fin xs.length` where `p` holds.
* `List.sum_map_range`, `List.sum_map_drop_range`, `List.sum_map_drop_range_fin`: sums over
  `List.range n` and its tails as `Fin` or interval sums.
* `Fin.card_lt_of_monotone_of_unique`: a unique value in a monotone array has its index many
  smaller entries.
* `List.Perm.key_ofFn_eq_of_rank`: a unique key occurs at its rank after sorting.
* `List.Perm.apply_ofFn_eq_of_rank`: identify an entire entry at its sorted position.
* `Cslib.ForMathlib.List.drop_ofFn_finSumFinEquiv`,
  `Cslib.ForMathlib.List.take_drop_ofFn_finSumFinEquiv`,
  `Cslib.ForMathlib.List.getD_ofFn_finProd`, `Cslib.ForMathlib.List.flatten_ofFn_ofFn`:
  dropping prefixes, extracting contiguous blocks, reading row-major entries, and flattening nested
  `List.ofFn` via `finSumFinEquiv` and `finProdFinEquiv`.

## References

* The rank argument supports the two-sort routing construction in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
* [OpenAI2026RationalHitting]
-/

public section

open Finset

/-- Permuting a finite array preserves whether any entry satisfies a predicate. -/
theorem List.Perm.exists_ofFn_iff {α : Type*} {m n : ℕ} {f : Fin m → α} {g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) :
    (∃ i, p (f i)) ↔ ∃ i, p (g i) := by
  have h : (∃ x ∈ List.ofFn f, p x) ↔ ∃ x ∈ List.ofFn g, p x :=
    exists_congr fun _ => and_congr_left fun _ => perm.mem_iff
  simpa [List.mem_ofFn] using h

/-- The numbers below `n` that pass a test are as many as the elements of `Fin n` that pass it. -/
theorem List.countP_range_eq_card_filter (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = #{j : Fin n | p j = true} := by
  rw [← List.map_coe_finRange_eq_range, ← List.ofFn_eq_map, List.countP_ofFn]

/-- Elements of `xs` satisfying `p` are counted by the indices in `Fin xs.length` where `p`
holds. -/
theorem List.countP_eq_card_filter_getElem {α : Type*} (xs : List α) (p : α → Bool) :
    xs.countP p = #{i : Fin xs.length | p xs[i] = true} := by
  conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
  rw [List.countP_ofFn]
  rfl

/-- A product over `List.range n` is a product over `Fin n`. -/
@[to_additive /-- A sum over `List.range n` is a sum over `Fin n`. -/]
theorem List.prod_map_range {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
  rfl

/-- A tail of `List.range n`, summed as a list, is the sum over `Finset.Ico lo n`. -/
theorem List.sum_map_drop_range {M : Type*} [AddCommMonoid M] (n lo : ℕ) (f : ℕ → M) :
    (((List.range n).drop lo).map f).sum = ∑ k ∈ Finset.Ico lo n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : lo ≤ n
    · rw [List.range_succ, List.drop_append_of_le_length (by simpa using h), List.map_append,
        List.sum_append, ih, List.map_singleton, List.sum_singleton,
        Nat.Ico_succ_right_eq_insert_Ico h, Finset.sum_insert (by simp), add_comm]
    · have hle : n + 1 ≤ lo := by omega
      rw [List.drop_eq_nil_of_le (by simpa using hle), Finset.Ico_eq_empty_of_le hle,
        List.map_nil, List.sum_nil, Finset.sum_empty]

/-- A tail of `List.range n` after `i : Fin n`, summed as a list, is the sum over
`Finset.Ioi i`. -/
theorem List.sum_map_drop_range_fin {M : Type*} [AddCommMonoid M] {n : ℕ} (i : Fin n)
    (f : ℕ → M) :
    (((List.range n).drop (i.val + 1)).map f).sum = ∑ k ∈ Finset.Ioi i, f k.val := by
  rw [List.sum_map_drop_range]
  calc _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by
         congr 1
         ext
         simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
         lia
       _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
       _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
       _ = _ := by simp [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

/-- Permuting a finite array preserves the number of entries satisfying a predicate. -/
theorem List.Perm.card_filter_ofFn_eq {α : Type*} {n : ℕ} {f g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) [DecidablePred p] :
    #{i | p (f i)} = #{i | p (g i)} := by
  simpa only [List.countP_ofFn, decide_eq_true_eq] using perm.countP_eq (decide <| p ·)

/-- Permuting a finite array preserves unique occurrence of a predicate. -/
theorem List.Perm.existsUnique_ofFn_iff {α : Type*} {n : ℕ} {f g : Fin n → α}
    (perm : (List.ofFn f).Perm (List.ofFn g)) (p : α → Prop) :
    (∃! i, p (f i)) ↔ ∃! i, p (g i) := by
  classical
  simpa only [Finset.card_eq_one_iff_existsUnique, Finset.mem_filter, Finset.mem_univ, true_and]
    using (congrArg (· = 1) (perm.card_filter_ofFn_eq p)).to_iff

/-- A unique value in a monotone finite array has exactly its index many smaller entries. -/
theorem Fin.card_lt_of_monotone_of_unique {α : Type*} [PartialOrder α] [DecidableLT α] {n : ℕ}
    {f : Fin n → α} (sorted : Monotone f) (j : Fin n)
    (unique : ∀ i, f i = f j → i = j) : #{i | f i < f j} = j.val := by
  have lt_iff (i : Fin n) : f i < f j ↔ i < j :=
    ⟨fun h => lt_of_not_ge fun hn => (sorted hn).not_gt h,
      fun h => (sorted h.le).lt_of_ne fun he => h.ne (unique i he)⟩
  calc #{i | f i < f j}
      = #(Finset.Iio j) := congrArg Finset.card (Finset.ext fun i => by simp [lt_iff])
    _ = j.val := Fin.card_Iio j

/-- A unique key occurs at its rank after a finite array is sorted by that key. -/
theorem List.Perm.key_ofFn_eq_of_rank {α β : Type*} [PartialOrder β] [DecidableLT β] {n : ℕ}
    {f g : Fin n → α} (perm : (List.ofFn f).Perm (List.ofFn g))
    (key : α → β) (sorted : Monotone (key ∘ g)) (target : β)
    (unique : ∃! i, key (f i) = target) (j : Fin n)
    (rank : #{i | key (f i) < target} = j.val) : key (g j) = target := by
  obtain ⟨i, hi, hu⟩ := (perm.existsUnique_ofFn_iff (key · = target)).mp unique
  have ri := Fin.card_lt_of_monotone_of_unique sorted i fun k hk => hu k (hk.trans hi)
  have preserve := perm.card_filter_ofFn_eq (key · < target)
  simp only [Function.comp_apply, hi] at ri
  exact Fin.ext (by lia : i.val = j.val) ▸ hi

/-- Sorting places an entry with a unique key at the number of strictly smaller keys. -/
theorem List.Perm.apply_ofFn_eq_of_rank {α β : Type*} [PartialOrder β] [DecidableLT β] {n : ℕ}
    {f g : Fin n → α} (perm : (List.ofFn f).Perm (List.ofFn g))
    (key : α → β) (sorted : Monotone (key ∘ g)) (source j : Fin n)
    (unique : ∀ i, key (f i) = key (f source) → i = source)
    (rank : #{i | key (f i) < key (f source)} = j.val) : g j = f source := by
  have hj := perm.key_ofFn_eq_of_rank key sorted (key (f source)) ⟨source, rfl, unique⟩ j rank
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ((perm.mem_iff (a := g j)).mpr (by simp))
  exact unique i ((congrArg key hi).trans hj) ▸ hi.symm

namespace Cslib.ForMathlib.List

/-- Dropping the first `a` elements of `List.ofFn f` on `Fin (a + b)` leaves the `Fin b` suffix
indexed via `finSumFinEquiv (.inr ·)`. -/
theorem drop_ofFn_finSumFinEquiv {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    (List.ofFn f).drop a = List.ofFn fun i : Fin b => f (finSumFinEquiv (.inr i)) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hib : i < b := by simpa using hi
  simp [finSumFinEquiv, Fin.natAdd]

/-- Taking the `j`-th contiguous `m`-element block from `List.ofFn f` on `Fin (trials * m + mVer)`
extracts the slice indexed via `finSumFinEquiv (.inl (finProdFinEquiv (j, ·)))`. -/
theorem take_drop_ofFn_finSumFinEquiv {α : Type*} {trials m mVer : ℕ}
    (f : Fin (trials * m + mVer) → α) (j : Fin trials) :
    ((List.ofFn f).drop (j.val * m)).take m =
      List.ofFn fun k : Fin m => f (finSumFinEquiv (.inl (finProdFinEquiv (j, k)))) := by
  have hle : j.val * m + m ≤ trials * m + mVer := by
    have h1 : (j.val + 1) * m ≤ trials * m := Nat.mul_le_mul_right m j.isLt
    rw [Nat.add_one_mul] at h1
    omega
  refine List.ext_getElem (by
    rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn,
      min_eq_left (by omega)]) fun k hk _ => ?_
  have hkm : k < m := by
    rw [List.length_take, List.length_drop, List.length_ofFn, min_eq_left (by omega)] at hk
    exact hk
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp [finSumFinEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm])

/-- Reading flat row-major index `i * b + j` from a `finProdFinEquiv`-flattened `List.ofFn`
recovers `f (⟨i, hi⟩, ⟨j, hj⟩)`. -/
theorem getD_ofFn_finProd {α : Type*} {a b : ℕ} (f : Fin a × Fin b → α) (d : α)
    {i j : ℕ} (hi : i < a) (hj : j < b) :
    (List.ofFn fun k : Fin (a * b) => f (finProdFinEquiv.symm k)).getD (i * b + j) d =
      f (⟨i, hi⟩, ⟨j, hj⟩) := by
  have hidx : i * b + j < a * b := by
    have h1 : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    rw [Nat.add_one_mul] at h1
    omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some]
  rw [show (⟨i * b + j, hidx⟩ : Fin (a * b)) = finProdFinEquiv (⟨i, hi⟩, ⟨j, hj⟩) from
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]),
    finProdFinEquiv.symm_apply_apply]

/-- Flattening a nested `List.ofFn` over `Fin m` and `Fin n` equals a single `List.ofFn` over
`Fin (m * n)` indexed via `finProdFinEquiv.symm`. -/
theorem flatten_ofFn_ofFn {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α) :
    (List.ofFn fun i : Fin m => List.ofFn (f i)).flatten =
      List.ofFn fun k : Fin (m * n) =>
        f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  symm
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i =>
    congrArg List.ofFn (funext fun j => ?_)))
  have hlt : i.val * n + j.val < m * n := by
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
    rw [Nat.add_one_mul] at h1
    omega
  rw [show (⟨i.val * n + j.val, hlt⟩ : Fin (m * n)) = finProdFinEquiv (i, j) from
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]),
    finProdFinEquiv.symm_apply_apply]

end Cslib.ForMathlib.List
