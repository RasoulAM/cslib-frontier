/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Quantizers given by a table

The speech codecs of Project 25 have quantizers whose levels or vectors are a table. The code of a
value is the place of a nearest entry. To bound the error of the nearest level, one looks for two
neighboring levels around the value.

## Main definitions

* `Cslib.nearestCode`: the place of a nearest vector in a codebook.

## Main results

* `Cslib.exists_le_le_succ`: a value between the first and the last level is between two neighboring
  levels. The levels need not be monotone.
* `Cslib.sum_sq_nearestCode_le`: no vector is nearer than the chosen one.
* `Cslib.nearestCode_eq`: the search finds a vector of the codebook, if no other vector is equal
  to it on the elements that are compared.
-/

public section

open Finset

namespace Cslib

/-- If `x` is between `f 0` and `f (n + 1)`, it is between `f i` and `f (i + 1)` for some `i ≤ n`.
For a decreasing table, use the order dual. -/
theorem exists_le_le_succ {α : Type*} [LinearOrder α] {f : ℕ → α} {x : α} {n : ℕ} (h0 : f 0 ≤ x)
    (hn : x ≤ f (n + 1)) : ∃ i ≤ n, f i ≤ x ∧ x ≤ f (i + 1) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, h0, hn⟩
  | succ n ih =>
    rcases le_total x (f (n + 1)) with h | h
    · obtain ⟨i, hi, h⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, h⟩
    · exact ⟨n + 1, Nat.le_refl _, h, hn⟩

variable {ι κ R : Type*} [Fintype ι] [Nonempty ι] [Ring R] [LinearOrder R]

/-- The number of a vector of the codebook `y` with the least squared distance to `x`, over the
elements in `s`. If several are as near, it is one of them. -/
noncomputable def nearestCode (s : Finset κ) (y : ι → κ → R) (x : κ → R) : ι :=
  (exists_min_image univ (fun i => ∑ k ∈ s, (y i k - x k) ^ 2) univ_nonempty).choose

/-- No vector of the codebook is nearer than the chosen one. -/
theorem sum_sq_nearestCode_le (s : Finset κ) (y : ι → κ → R) (x : κ → R) (i : ι) :
    ∑ k ∈ s, (y (nearestCode s y x) k - x k) ^ 2 ≤ ∑ k ∈ s, (y i k - x k) ^ 2 :=
  (exists_min_image univ (fun i => ∑ k ∈ s, (y i k - x k) ^ 2)
    univ_nonempty).choose_spec.2 i (mem_univ i)

variable [IsStrictOrderedRing R]

/-- If `x` agrees with the vector `i` of the codebook on `s`, and no other vector does, the search
finds `i`. -/
theorem nearestCode_eq {s : Finset κ} {y : ι → κ → R} {x : κ → R} {i : ι}
    (hx : ∀ k ∈ s, x k = y i k) (hy : ∀ j, (∀ k ∈ s, y j k = y i k) → j = i) :
    nearestCode s y x = i := by
  have h := sum_sq_nearestCode_le s y x i
  rw [sum_eq_zero (f := fun k => (y i k - x k) ^ 2) fun k hk => by simp [hx k hk]] at h
  refine hy _ fun k hk => ?_
  have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1
    (h.antisymm (sum_nonneg fun k _ => sq_nonneg _)) k hk
  simpa [hx k hk, sub_eq_zero] using this

end Cslib
