/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Basic
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Ranks and blocks in sorted lists

In a list sorted by a key, the entries with a given key form one contiguous block, which starts
right after the entries with smaller keys. These facts underlie counting-sort and rank arguments,
such as the LF-mapping of the Burrows–Wheeler transform.

## Main results

* `Cslib.ForMathlib.List.countP_lt_add_count_eq_countP_le`: the right endpoint of a key block
  counts all entries at most that key, even before sorting.
* `Cslib.ForMathlib.List.getElem?_filter_countP_take`: among the entries satisfying `p`, entry `r`
  sits at the number of earlier entries satisfying `p`.
* `Cslib.ForMathlib.List.Pairwise.filter_eq_takeWhile`: filtering by a predicate whose true entries
  precede its false entries keeps a prefix.
* `Cslib.ForMathlib.List.Pairwise.filter_key_eq`: in a list sorted by a key `f`, the entries with
  key `g` are the block that starts after the entries with smaller key.
* `Cslib.ForMathlib.List.Pairwise.count_take_countP_lt_add`: in a sorted list, the prefix that ends
  `k` places into the block of `c` contains `min k (l.count c)` copies of `c`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

/-- Counting entries strictly below a pivot and then all its ties counts exactly the
entries at most the pivot. This locates the end of a symbol block in the FM-index and
accounts for the entries excluded from both recursive calls of three-way quicksort.
The list need not be sorted. Incomparable entries contribute to neither side. -/
theorem countP_lt_add_count_eq_countP_le {α : Type*} [PartialOrder α] [DecidableLT α]
    [DecidableLE α] [DecidableEq α] (xs : List α) (a : α) :
    xs.countP (· < a) + xs.count a = xs.countP (· ≤ a) := by
  rw [count_eq_countP]
  refine Eq.trans ?_ (countP_and_not_add_countP_and (· ≤ a) (· = a) xs)
  refine congrArg₂ Nat.add (countP_congr ?_) (countP_congr ?_)
  · intro x _
    simp only [decide_eq_true_eq, lt_iff_le_and_ne, and_comm]
  · intro x _
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => ⟨le_of_eq h, h⟩, And.right⟩

/-- Filtering keeps a prefix if every entry satisfying `p` forces earlier entries to satisfy it. -/
theorem Pairwise.filter_eq_takeWhile {α : Type*} {p : α → Bool} {l : List α}
    (h : l.Pairwise fun a b => p b → p a) : l.filter p = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairwise_cons] at h
    by_cases ha : p a
    · rw [filter_cons_of_pos ha, takeWhile_cons_of_pos ha, ih h.2]
    · rw [filter_cons_of_neg ha, takeWhile_cons_of_neg ha]
      exact filter_eq_nil_iff.mpr fun b hb hpb => ha (h.1 b hb hpb)

/-- Among the entries satisfying `p`, entry `r` is preceded by exactly the matching entries of
`l.take r`. -/
theorem getElem?_filter_countP_take {α : Type*} (p : α → Bool) {l : List α} {r : ℕ}
    (hr : r < l.length) (hp : p l[r]) :
    (l.filter p)[(l.take r).countP p]? = some l[r] := by
  rw [← Nat.add_zero ((l.take r).countP p), ← getElem?_drop, ← filter_drop_eq_drop_countP,
    drop_eq_getElem_cons hr, filter_cons_of_pos hp, getElem?_cons_zero]

/-- In a list sorted by a key `f`, the entries with key `g` form one block, which starts after
the entries with smaller key. -/
theorem Pairwise.filter_key_eq {α β : Type*} [LinearOrder β] (f : α → β) (g : β) :
    ∀ {l : List α}, l.Pairwise (fun x y => f x ≤ f y) →
      l.filter (fun x => f x = g) =
        (l.drop (l.countP (fun x => f x < g))).take (l.countP (fun x => f x = g))
  | [], _ => by simp
  | x :: l, h => by
    rw [pairwise_cons] at h
    have ih := Pairwise.filter_key_eq f g h.2
    rcases lt_trichotomy (f x) g with hx | hx | hx
    · rw [filter_cons_of_neg (by simpa using hx.ne), countP_cons_of_neg (by simpa using hx.ne),
        countP_cons_of_pos (by simpa using hx), drop_succ_cons]
      exact ih
    · have hlt : l.countP (fun x => f x < g) = 0 :=
        countP_eq_zero.mpr fun y hy => by simpa [← hx] using h.1 y hy
      rw [hlt, drop_zero] at ih
      rw [filter_cons_of_pos (by simpa using hx), countP_cons_of_pos (by simpa using hx),
        countP_cons_of_neg (by simp [hx]), hlt, drop_zero, ih, take_succ_cons]
    · have hgt : ∀ y ∈ l, g < f y := fun y hy => lt_of_lt_of_le hx (h.1 y hy)
      have h1 : l.countP (fun x => f x < g) = 0 :=
        countP_eq_zero.mpr fun y hy => by simpa using not_lt.mpr (hgt y hy).le
      have h2 : l.countP (fun x => f x = g) = 0 :=
        countP_eq_zero.mpr fun y hy => by simpa using (hgt y hy).ne'
      have h3 : l.filter (fun x => f x = g) = [] :=
        filter_eq_nil_iff.mpr fun y hy => by simpa using (hgt y hy).ne'
      simp [hx.ne', not_lt.mpr hx.le, h1, h2, h3]

/-- In a sorted list, the prefix that ends `k` places into the block of `c` contains
`min k (l.count c)` copies of `c`. -/
theorem Pairwise.count_take_countP_lt_add {α : Type*} [LinearOrder α] (c : α) (k : ℕ) :
    ∀ {l : List α}, l.Pairwise (· ≤ ·) →
      (l.take (l.countP (· < c) + k)).count c = min k (l.count c)
  | [], _ => by simp
  | x :: l, h => by
    rw [pairwise_cons] at h
    rcases lt_trichotomy x c with hx | rfl | hx
    · rw [countP_cons_of_pos (by simpa using hx), Nat.add_right_comm, take_succ_cons,
        count_cons_of_ne hx.ne, count_cons_of_ne hx.ne,
        Pairwise.count_take_countP_lt_add c k h.2]
    · have hlt : l.countP (· < x) = 0 :=
        countP_eq_zero.mpr fun y hy => by simpa using h.1 y hy
      rw [countP_cons_of_neg (by simp), hlt, Nat.zero_add, count_cons_self]
      cases k with
      | zero => simp
      | succ k =>
        have := Pairwise.count_take_countP_lt_add x k h.2
        rw [hlt, Nat.zero_add] at this
        rw [take_succ_cons, count_cons_self, this, Nat.succ_min_succ]
    · have hgt : ∀ y ∈ x :: l, c < y :=
        forall_mem_cons.mpr ⟨hx, fun y hy => lt_of_lt_of_le hx (h.1 y hy)⟩
      have h1 : (x :: l).countP (· < c) = 0 :=
        countP_eq_zero.mpr fun y hy => by simpa using not_lt.mpr (hgt y hy).le
      rw [h1, Nat.zero_add, count_eq_zero.mpr fun hy => (hgt c hy).ne' rfl, Nat.min_zero]
      exact count_eq_zero.mpr fun hy => (hgt c (take_subset _ _ hy)).ne' rfl

end Cslib.ForMathlib.List
