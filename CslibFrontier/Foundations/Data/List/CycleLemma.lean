/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Rotate.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# The cycle lemma

The cycle lemma (Dvoretzky–Motzkin; Raney's lemma): a list of integers with sum `-1` has exactly
one rotation whose proper prefixes all have nonnegative sum. It is the standard tool for counting
Łukasiewicz words, and so Fuss–Catalan numbers, plane trees and ballot sequences.

## Main results

* `Cslib.ForMathlib.List.exists_rotate_forall_sum_take_nonneg`: a list with sum `-1` has a
  rotation by some `k ∈ [1, length]` whose proper prefixes all have nonnegative sum.
* `Cslib.ForMathlib.List.not_forall_sum_take_rotate_nonneg`: if the proper prefixes of a list
  with negative sum all have nonnegative sum, then no proper rotation has this property.
-/

public section

namespace Cslib.ForMathlib.List

open Finset

/-- The cycle lemma, existence: a list of integers with sum `-1` has a rotation by some
`k ∈ [1, l.length]` all of whose proper prefixes have nonnegative sum. The rotation starts after
the first position where the prefix sum is minimal. -/
theorem exists_rotate_forall_sum_take_nonneg {l : List ℤ} (hl : l.sum = -1) :
    ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ ∀ j < l.length, 0 ≤ ((l.rotate k).take j).sum := by
  classical
  set s : ℕ → ℤ := fun j => (l.take j).sum
  have hex : ∃ k, k ≤ l.length ∧ ∀ j ≤ l.length, s k ≤ s j := by
    obtain ⟨k, hk, hmin⟩ := (range (l.length + 1)).exists_min_image s ⟨0, by simp⟩
    exact ⟨k, by simpa [Nat.lt_succ_iff] using hk, fun j hj => hmin j (by simp; omega)⟩
  obtain ⟨hkN, hkmin⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hlt : ∀ j < k, s k < s j := fun j hj => by
    have := Nat.find_min hex hj
    push Not at this
    obtain ⟨j', hj', hj'lt⟩ := this (by omega)
    linarith [hkmin j' hj']
  have hsN : s l.length = -1 := by simpa [s] using hl
  have hk1 : 1 ≤ k := by
    by_contra h0
    have := hkmin l.length le_rfl
    rw [hsN, show k = 0 by omega] at this
    simp [s] at this
  refine ⟨k, hk1, hkN, fun j hj => ?_⟩
  have hsplit : s (k + j) = s k + ((l.drop k).take j).sum := by
    change (l.take (k + j)).sum = (l.take k).sum + _
    rw [List.take_add, List.sum_append]
  rw [List.rotate_eq_drop_append_take hkN, List.take_append, List.sum_append, List.take_take,
    List.length_drop]
  by_cases hjk : j ≤ l.length - k
  · have := hkmin (k + j) (by omega)
    simp only [show j - (l.length - k) = 0 by omega, Nat.zero_min, List.take_zero,
      List.sum_nil]
    linarith
  · have hfull : s (k + j) = -1 := by
      rw [← hsN]
      change (l.take (k + j)).sum = (l.take l.length).sum
      rw [List.take_of_length_le (by omega), List.take_length]
    have := hlt (j - (l.length - k)) (by omega)
    rw [min_eq_left (by omega)]
    simp only [s] at this hsplit hfull
    omega

/-- The cycle lemma, uniqueness: if a list with negative sum has all proper prefixes of
nonnegative sum, then no proper rotation of it has this property. -/
theorem not_forall_sum_take_rotate_nonneg {l : List ℤ} (hl : l.sum < 0)
    (h : ∀ j < l.length, 0 ≤ (l.take j).sum) {d : ℕ} (hd : 0 < d) (hdl : d < l.length) :
    ¬ ∀ j < l.length, 0 ≤ ((l.rotate d).take j).sum := fun h' => by
  have h1 := h' (l.length - d) (by omega)
  rw [List.rotate_eq_drop_append_take hdl.le, List.take_left' (by simp)] at h1
  have h2 := h d hdl
  have e := congrArg List.sum (List.take_append_drop d l)
  rw [List.sum_append] at e
  omega

end Cslib.ForMathlib.List
