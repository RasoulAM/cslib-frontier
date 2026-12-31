/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IntegralTransportation
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Rational convex hull of bounded transportation plans

Clearing denominators and applying integral transportation layers expresses every feasible
rational matrix as an average of feasible integral matrices. This is an independent application
of `Cslib.Matrix.exists_integral_transportation_layers`.

## Main results

* `Cslib.Matrix.convexHull_integral_transportation` identifies the rational convex hull of
  the entrywise casts of integral plans with the rational plans for the same box and margins.
-/

public section

namespace Cslib.Matrix

open scoped BigOperators _root_.Matrix

/-- The rational convex hull of the integral matrices in the prescribed entrywise box with
the prescribed row and column sums consists of all rational matrices with those constraints.
The bounds and margins may be signed, and either index type may be empty. -/
theorem convexHull_integral_transportation {L R : Type*} [Fintype L] [Fintype R]
    (l u : Matrix L R ℤ) (a : L → ℤ) (b : R → ℤ) :
    convexHull ℚ ((fun y : Matrix L R ℤ => ((fun i j => (y i j : ℚ)) : Matrix L R ℚ)) ''
      {y | (∀ i j, l i j ≤ y i j ∧ y i j ≤ u i j) ∧
        (∀ i, ∑ j, y i j = a i) ∧ (∀ j, ∑ i, y i j = b j)}) =
      {x : Matrix L R ℚ | (∀ i j, (l i j : ℚ) ≤ x i j ∧ x i j ≤ (u i j : ℚ)) ∧
        (∀ i, ∑ j, x i j = (a i : ℚ)) ∧ (∀ j, ∑ i, x i j = (b j : ℚ))} := by
  classical
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨y, ⟨hy, hrow, hcol⟩, rfl⟩
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · change (l i j : ℚ) ≤ (y i j : ℚ) ∧ (y i j : ℚ) ≤ (u i j : ℚ)
        exact_mod_cast hy i j
      · change ∑ j, (y i j : ℚ) = (a i : ℚ)
        exact_mod_cast hrow i
      · change ∑ i, (y i j : ℚ) = (b j : ℚ)
        exact_mod_cast hcol j
    · rintro x ⟨hx, hxrow, hxcol⟩ y ⟨hy, hyrow, hycol⟩ c d hc hd hcd
      refine ⟨fun i j => convex_Icc (l i j : ℚ) (u i j : ℚ) (hx i j) (hy i j) hc hd hcd,
        fun i => ?_, fun j => ?_⟩
      · change ∑ j, (c * x i j + d * y i j) = (a i : ℚ)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxrow i, hyrow i,
          ← add_mul, hcd, one_mul]
      · change ∑ i, (c * x i j + d * y i j) = (b j : ℚ)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hxcol j, hycol j,
          ← add_mul, hcd, one_mul]
  · rintro x ⟨hx, hrow, hcol⟩
    let n : ℕ := _root_.Matrix.den x
    let z : Matrix L R ℤ := _root_.Matrix.num x
    have hn : 0 < n := Nat.pos_of_ne_zero (_root_.Matrix.den_ne_zero x)
    have hnq : 0 < (n : ℚ) := Nat.cast_pos.mpr hn
    have hz (i : L) (j : R) : (z i j : ℚ) = (n : ℚ) * x i j := by
      rw [mul_comm]
      exact (div_eq_iff hnq.ne').mp (_root_.Matrix.num_div_den x i j)
    have hzbox (i : L) (j : R) :
        (n : ℤ) * l i j ≤ z i j ∧ z i j ≤ (n : ℤ) * u i j := by
      exact_mod_cast (show (n : ℚ) * (l i j : ℚ) ≤ (z i j : ℚ) ∧
          (z i j : ℚ) ≤ (n : ℚ) * (u i j : ℚ) from by
        rw [hz]
        exact ⟨mul_le_mul_of_nonneg_left (hx i j).1 hnq.le,
          mul_le_mul_of_nonneg_left (hx i j).2 hnq.le⟩)
    have hzrow (i : L) : ∑ j, z i j = (n : ℤ) * a i := by
      exact_mod_cast (show ∑ j, (z i j : ℚ) = (n : ℚ) * (a i : ℚ) by
        simp only [hz, ← Finset.mul_sum, hrow i])
    have hzcol (j : R) : ∑ i, z i j = (n : ℤ) * b j := by
      exact_mod_cast (show ∑ i, (z i j : ℚ) = (n : ℚ) * (b j : ℚ) by
        simp only [hz, ← Finset.mul_sum, hcol j])
    obtain ⟨y, hsum, hy⟩ := exists_integral_transportation_layers n l u z a b hzbox hzrow hzcol
    let layers : Fin n → Matrix L R ℚ := fun k i j => (y k i j : ℚ)
    refine mem_convexHull_of_exists_fintype (E := Matrix L R ℚ) (fun _ => (n : ℚ)⁻¹)
      layers (fun _ => inv_nonneg.mpr hnq.le) ?_
      (fun k => ⟨y k, hy k, rfl⟩) ?_
    · simp [hnq.ne']
    · ext i j
      have hentry := congrArg (fun m : Matrix L R ℤ => m i j) hsum
      simp only [Matrix.sum_apply] at hentry
      change (∑ k : Fin n, (n : ℚ)⁻¹ • layers k) i j = x i j
      rw [Matrix.sum_apply]
      change ∑ k : Fin n, (n : ℚ)⁻¹ * (y k i j : ℚ) = x i j
      rw [← Finset.mul_sum, ← Int.cast_sum, hentry, hz, inv_mul_cancel_left₀ hnq.ne']

-- The third column is fixed at zero, and the remaining entries are genuinely fractional.
private example :
    let x : Matrix (Fin 2) (Fin 3) ℚ := !![-1 / 2, -1 / 2, 0; -1 / 2, -1 / 2, 0]
    let l : Matrix (Fin 2) (Fin 3) ℤ := !![-1, -1, 0; -1, -1, 0]
    let u : Matrix (Fin 2) (Fin 3) ℤ := 0
    let a : Fin 2 → ℤ := fun _ => -1
    let b : Fin 3 → ℤ := ![-1, -1, 0]
    x ∈ convexHull ℚ
      ((fun y : Matrix (Fin 2) (Fin 3) ℤ =>
          ((fun i j => (y i j : ℚ)) : Matrix (Fin 2) (Fin 3) ℚ)) ''
        {y | (∀ i j, l i j ≤ y i j ∧ y i j ≤ u i j) ∧
          (∀ i, ∑ j, y i j = a i) ∧ (∀ j, ∑ i, y i j = b j)}) ∧
      ¬ ∃ y : Matrix (Fin 2) (Fin 3) ℤ, (fun i j => (y i j : ℚ)) = x := by
  intro x l u a b
  refine ⟨?_, ?_⟩
  · rw [convexHull_integral_transportation l u a b]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [x, l, u]
    · intro i
      fin_cases i <;> norm_num [x, a, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [x, b, Fin.sum_univ_succ]
  · rintro ⟨y, hy⟩
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 3) ℚ => (m 0 0).den) hy
    change ((y 0 0 : ℤ) : ℚ).den = (-1 / 2 : ℚ).den at h
    have hden : (-1 / 2 : ℚ).den = 2 := by
      rw [neg_div, Rat.neg_den, one_div]
      exact Rat.inv_natCast_den_of_pos (by decide : 0 < (2 : ℕ))
    rw [Rat.den_intCast, hden] at h
    exact (by decide : (1 : ℕ) ≠ 2) h

-- With no rows, a nonzero margin at the surviving column makes the hull empty.
private example :
    convexHull ℚ
        ((fun y : Matrix (Fin 0) Unit ℤ => ((fun i j => (y i j : ℚ)) : Matrix (Fin 0) Unit ℚ)) ''
          {y | (∀ i j, 0 ≤ y i j ∧ y i j ≤ 0) ∧
            (∀ i, ∑ j, y i j = 0) ∧ (∀ j, ∑ i, y i j = 1)}) = ∅ := by
  rw [convexHull_integral_transportation (L := Fin 0) (R := Unit)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 1)]
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨_, _, hcol⟩
  simpa using hcol ()

end Cslib.Matrix
