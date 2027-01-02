/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Group/List/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# Sums of list slices as interval sums

The sum of the slice `(s.take r).drop l` of a list is the sum of `s.getD i 0` over
`i ∈ Finset.Ico l r`.

## Main results

* `Cslib.ForMathlib.List.sum_drop_take_eq_sum_Ico`: the slice sum as an interval sum.
-/

public section

namespace Cslib.ForMathlib.List

private theorem sum_drop_take_eq_sum_Ico_of_le {α : Type*} [AddCommMonoid α]
    (s : List α) {l r : ℕ} (hr : r ≤ s.length) :
    ((s.take r).drop l).sum = ∑ i ∈ Finset.Ico l r, s.getD i 0 := by
  induction r with
  | zero =>
    rw [List.take_zero, List.drop_nil, List.sum_nil, Finset.Ico_eq_empty (by omega),
      Finset.sum_empty]
  | succ r ih =>
    rcases le_or_gt (r + 1) l with hle | hlt
    · rw [List.drop_eq_nil_of_le ((List.length_take_le (r + 1) s).trans hle), List.sum_nil,
        Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · have hrl : l ≤ r := by omega
      have hrs : r < s.length := by omega
      have htake : s.take (r + 1) = s.take r ++ [s[r]'hrs] := by
        rw [List.take_add_one, getElem?_pos s r hrs, Option.toList_some]
      have hlen_r : (s.take r).length = r := List.length_take_of_le (Nat.le_of_lt hrs)
      rw [htake, List.drop_append_of_le_length (by rw [hlen_r]; exact hrl),
        List.sum_append, List.sum_singleton, ih (Nat.le_of_lt hrs),
        Nat.Ico_succ_right_eq_insert_Ico hrl, Finset.sum_insert Finset.right_notMem_Ico,
        List.getD_eq_getElem _ _ hrs, add_comm]

/-- The sum of the slice `(s.take r).drop l` is the sum of the entries `s.getD i 0` with
`l ≤ i < r`; entries past the end of `s` count as `0`. -/
theorem sum_drop_take_eq_sum_Ico {α : Type*} [AddCommMonoid α] (s : List α) {l r : ℕ} :
    ((s.take r).drop l).sum = ∑ i ∈ Finset.Ico l r, s.getD i 0 := by
  rcases le_total r s.length with hr | hr
  · exact sum_drop_take_eq_sum_Ico_of_le s hr
  have h := sum_drop_take_eq_sum_Ico_of_le s (l := l) le_rfl
  rw [List.take_length] at h
  rw [List.take_of_length_le hr, h]
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right hr) fun i hi hni => ?_
  have : s.length ≤ i := by simp only [Finset.mem_Ico] at hi hni; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

end Cslib.ForMathlib.List
