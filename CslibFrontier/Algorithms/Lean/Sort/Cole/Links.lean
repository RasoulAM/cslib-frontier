/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Ranks

/-!
# Ordered links for Cole's merge

Use positive integers as keys, with zero standing for a missing key. A cut at `x` stores
the last key at most `x`. The cut at zero is a virtual pivot whose successor is the first
key. This representation allows a search in a bounded rank window to follow links,
without translating a computed rank to an array address.

## Main results

* `seek_iff` locates a key a prescribed number of links after a pivot.
* `gap_le_four` bounds the number of new keys between consecutive pivots.
-/

public section

namespace Cslib.Algorithms.Cole.Links

open Finset

variable {A B : Finset ℕ} {x y z p q k : ℕ}

/-- The largest key at most `x`, or zero. -/
def cut (A : Finset ℕ) (x : ℕ) : ℕ := (A.filter (· ≤ x)).sup id

/-- The least key strictly above `x`, or zero. -/
def next (A : Finset ℕ) (x : ℕ) : ℕ :=
  if h : (A.filter (x < ·)).Nonempty then (A.filter (x < ·)).min' h else 0

/-- The predecessor of a positive key, fixing zero. -/
@[expose] def prev (A : Finset ℕ) (x : ℕ) : ℕ := cut A (x - 1)

/-- The one-based position counting from the end, at a key of `A`. -/
@[expose] def remaining (A : Finset ℕ) (x : ℕ) : ℕ := A.card - A.orderedRank x

theorem cut_le (A : Finset ℕ) (x : ℕ) : cut A x ≤ x :=
  Finset.sup_le fun _ h => (mem_filter.1 h).2

theorem le_cut (hy : y ∈ A) (le : y ≤ x) : y ≤ cut A x :=
  Finset.le_sup (f := id) (mem_filter.2 ⟨hy, le⟩)

theorem cut_self (hx : x ∈ A) : cut A x = x := le_antisymm (cut_le A x) (le_cut hx le_rfl)

theorem cut_mem (h : cut A x ≠ 0) : cut A x ∈ A := by
  unfold cut at *
  by_cases he : (A.filter (· ≤ x)).Nonempty
  · obtain ⟨a, ha, eq⟩ := Finset.sup_mem_of_nonempty (f := id) he
    rw [← eq]
    exact (mem_filter.1 ha).1
  · rw [not_nonempty_iff_eq_empty.1 he, Finset.sup_empty] at h
    exact absurd rfl h

theorem cut_mono (A : Finset ℕ) : Monotone (cut A) := by
  intro x y h
  by_cases hz : cut A x = 0
  · rw [hz]
    exact Nat.zero_le _
  exact le_cut (cut_mem hz) ((cut_le _ _).trans h)

theorem next_mem (h : next A x ≠ 0) : next A x ∈ A ∧ x < next A x := by
  unfold next at *
  split
  · exact mem_filter.1 (Finset.min'_mem _ _)
  · rename_i he
    rw [dite_eq_right he] at h
    exact absurd rfl h

theorem next_bound (hy : y ∈ A) (lt : x < y) : x < next A x ∧ next A x ≤ y := by
  have mem : y ∈ A.filter (x < ·) := mem_filter.2 ⟨hy, lt⟩
  rw [next, dite_eq_left (show (A.filter (x < ·)).Nonempty from ⟨_, mem⟩)]
  exact ⟨(mem_filter.1 (min'_mem _ _)).2, min'_le _ y mem⟩

theorem next_eq_zero_iff : next A x = 0 ↔ ∀ y ∈ A, y ≤ x := by
  constructor
  · intro h y hy
    exact le_of_not_gt fun lt => (Nat.not_lt_zero x) ((next_bound hy lt).1.trans_eq h)
  · intro h
    by_contra ne
    exact (next_mem ne).2.not_ge (h _ (next_mem ne).1)

theorem next_cut (A : Finset ℕ) (x : ℕ) : next A (cut A x) = next A x := by
  have h : A.filter (cut A x < ·) = A.filter (x < ·) := by
    ext y
    simp only [mem_filter]
    exact and_congr_right fun hy =>
      ⟨fun lt => lt_of_not_ge fun le => lt.not_ge (le_cut hy le), (cut_le A x).trans_lt⟩
  simp only [next, h]

/-- Number of keys in the half-open interval `(x,y]`. -/
@[expose] def gap (A : Finset ℕ) (x y : ℕ) : ℕ :=
  intervalCount A (x + 1) (y + 1)

theorem rank_succ (A : Finset ℕ) (x : ℕ) :
    A.orderedRank (x + 1) = A.orderedRank x + if x ∈ A then 1 else 0 := by
  unfold orderedRank
  rw [← card_filter_add_card_filter_not (s := A.filter (· < x + 1)) (p := (· < x)),
    filter_filter, filter_filter,
    filter_congr (show ∀ y ∈ A, y < x + 1 ∧ y < x ↔ y < x from fun _ _ => by omega),
    filter_congr (show ∀ y ∈ A, y < x + 1 ∧ ¬ y < x ↔ y = x from fun _ _ => by omega),
    filter_eq']
  split <;> simp

theorem rank_cut (A : Finset ℕ) (x : ℕ) :
    A.orderedRank (cut A x + 1) = A.orderedRank (x + 1) := by
  rw [orderedRank_eq_iff_disjoint_Ico (Nat.succ_le_succ (cut_le A x))]
  exact Set.disjoint_left.2 fun _ hy h => (Nat.lt_of_succ_le h.1).not_ge
    (le_cut hy (Nat.le_of_lt_succ h.2))

theorem rank_next (h : next A p ≠ 0) :
    A.orderedRank (next A p) = A.orderedRank (p + 1) := by
  symm
  rw [orderedRank_eq_iff_disjoint_Ico (next_mem h).2]
  exact Set.disjoint_left.2 fun _ hy h => h.2.not_ge (next_bound hy h.1).2

theorem gap_zero : gap A p x = 0 ↔ cut A x ≤ p := by
  rw [gap, intervalCount, Nat.sub_eq_zero_iff_le, ← rank_cut A x]
  refine ⟨fun ranks => le_of_not_gt fun lt => ?_, fun h => A.orderedRank_mono (Nat.succ_le_succ h)⟩
  have mem := cut_mem (Nat.ne_of_gt (Nat.zero_lt_of_lt lt))
  exact ((A.orderedRank_mono lt).trans_lt ((rank_lt_iff mem).2 (Nat.lt_succ_self _))).not_ge ranks

theorem gap_next (hn : next A p ≠ 0) (hle : next A p ≤ x) :
    gap A p x = gap A (next A p) x + 1 := by
  have h := A.orderedRank_mono (Nat.add_le_add_right hle 1)
  simp only [gap, intervalCount, rank_succ A (next A p), (next_mem hn).1, ↓reduceIte,
    rank_next hn] at h ⊢
  omega

/-- The `(j+1)`-st key strictly above the starting cursor. Do not wrap around after
reaching the end. -/
@[expose] def seek (link : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, p => link p
  | j + 1, p => if link p = 0 then 0 else seek link j (link p)

private theorem gap_one_iff : x ∈ A ∧ p < x ∧ gap A p x = 1 ↔
    next A p = x ∧ x ≠ 0 := by
  constructor
  · rintro ⟨hx, lt, h⟩
    obtain ⟨hl, hu⟩ := next_bound hx lt
    rw [gap_next (Nat.ne_of_gt (Nat.zero_lt_of_lt hl)) hu] at h
    have le := (gap_zero (A := A) (x := x) (p := next A p)).1 (by omega)
    rw [cut_self hx] at le
    exact ⟨hu.antisymm le, Nat.ne_of_gt (Nat.zero_lt_of_lt lt)⟩
  · rintro ⟨rfl, hn⟩
    exact ⟨(next_mem hn).1, (next_mem hn).2, by
      rw [gap_next hn le_rfl, gap_zero.2 (cut_le _ _)]⟩

/-- A nonzero result has exactly the requested rank offset, and every such key is reached. -/
theorem seek_iff : seek (next A) k p = x ∧ x ≠ 0 ↔
    x ∈ A ∧ p < x ∧ gap A p x = k + 1 := by
  induction k generalizing p with
  | zero => exact gap_one_iff.symm
  | succ k ih =>
    rw [seek]
    by_cases hn : next A p = 0
    · refine iff_of_false ?_ fun ⟨mem, lt, _⟩ => lt.not_ge (next_eq_zero_iff.1 hn x mem)
      rw [ite_eq_left hn]
      exact fun h => h.2 h.1.symm
    rw [ite_eq_right hn, ih]
    constructor
    · rintro ⟨hx, lt, h⟩
      exact ⟨hx, (next_mem hn).2.trans lt, by rw [gap_next hn lt.le, h]⟩
    · rintro ⟨hx, lt, h⟩
      have hu := (next_bound hx lt).2
      rw [gap_next hn hu] at h
      refine ⟨hx, hu.lt_of_ne fun eq => ?_, Nat.succ.inj h⟩
      rw [eq, gap_zero.2 (cut_le _ _)] at h
      omega

theorem seek_cut (A : Finset ℕ) (k p : ℕ) :
    seek (next A) k (cut A p) = seek (next A) k p := by
  cases k <;> simp only [seek, next_cut]

/-- Test the upper endpoint of the pivot's interval. The sender's forward
search already ensures the candidate lies strictly above the pivot. -/
@[expose] def owns (link : ℕ → ℕ) (p x : ℕ) : Prop :=
  link p = 0 ∨ x < link p

theorem owns_iff (hp : p ∈ A) (le : p ≤ x) :
    owns (next A) p x ↔ p = cut A x := by
  constructor
  · intro h
    refine (le_cut hp le).antisymm (le_of_not_gt fun gt => ?_)
    have mem := cut_mem (Nat.ne_of_gt (Nat.zero_lt_of_lt gt))
    have := next_bound mem gt
    have := cut_le A x
    rcases h with h | h <;> omega
  · rintro rfl
    rw [owns, next_cut]
    exact or_iff_not_imp_left.2 fun hn => (next_mem hn).2

/-- Between the last parent pivot at or below a key and that key, the
previous child sample is empty. Density allows at most four new keys. -/
theorem gap_le_four {old : Finset ℕ} (h : HasDensity old A) (sub : old ⊆ B)
    (x : ℕ) : gap A (cut B x) x ≤ 4 := by
  have le := cut_le B x
  have small : cut old x ≤ cut B x := by
    by_cases hz : cut old x = 0
    · simp [hz]
    exact le_cut (sub (cut_mem hz)) (cut_le old x)
  have hd : gap A (cut B x) x ≤ 2 * gap old (cut B x) x + 4 := h (Nat.succ_le_succ le)
  rwa [gap_zero.2 small] at hd

end Cslib.Algorithms.Cole.Links
