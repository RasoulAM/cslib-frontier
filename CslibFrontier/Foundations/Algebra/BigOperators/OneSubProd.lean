/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bounding the difference between products

`Cslib.ForMathlib.Finset.prod_sub_sum_le_prod` bounds the loss from reducing several
nonnegative factors by the sum of the losses from reducing each factor alone.

`Finset.one_sub_prod_le_sum_one_sub`: if every `b i` lies in `[0, 1]`, then
`1 - ∏ b i ≤ ∑ (1 - b i)` (a union bound: the event that some independent trial fails has
probability at most the sum of the failure probabilities).
-/

public section

open Finset

/-- Reducing nonnegative factors from `y` to `x` costs at most the sum of the losses
from reducing one factor at a time, with all other factors at their original values. -/
theorem Cslib.ForMathlib.Finset.prod_sub_sum_le_prod {ι R : Type*} [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsOrderedRing R] (s : Finset ι) {x y : ι → R}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    (∏ i ∈ s, y i) - ∑ i ∈ s, (y i - x i) * ∏ j ∈ s.erase i, y j ≤ ∏ i ∈ s, x i := by
  rw [sub_le_comm]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₀ : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have h₁ : ∀ i ∈ s, x i ≤ y i := fun i hi => hxy i (mem_insert_of_mem hi)
    have h := hxy a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    calc
      _ = (y a - x a) * (∏ i ∈ s, x i) +
          y a * ((∏ i ∈ s, y i) - ∏ i ∈ s, x i) := by ring
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left (prod_le_prod₀ h₀ h₁) (sub_nonneg.mpr h))
          ((mul_le_mul_of_nonneg_left (ih h₀ h₁)
            ((hx a (mem_insert_self a s)).trans h)).trans_eq ?_)
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [erase_insert_of_ne (ne_of_mem_of_not_mem hi ha).symm,
          prod_insert (mt mem_of_mem_erase ha), mul_left_comm]

namespace Finset

/-- `1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i)` when every `b i` lies in `[0, 1]`. -/
theorem one_sub_prod_le_sum_one_sub {ι R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) {b : ι → R} (h0 : ∀ i ∈ s, 0 ≤ b i)
    (h1 : ∀ i ∈ s, b i ≤ 1) : 1 - ∏ i ∈ s, b i ≤ ∑ i ∈ s, (1 - b i) := by
  classical
  simpa using sub_le_comm.mp (Cslib.ForMathlib.Finset.prod_sub_sum_le_prod s h0 h1)

end Finset
