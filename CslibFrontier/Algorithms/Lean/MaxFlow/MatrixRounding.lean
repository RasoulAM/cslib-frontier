/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteDegrees
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Floor

/-!
# Controlled rounding of finite matrices

To publish a rounded two-way table with consistent totals, round the entries together with the
margins and grand total. The proof adjoins the negated margins and the grand total as an extra row
and column. The fractional parts of the resulting matrix certify exact bipartite degrees, which
determine which entries to round up while preserving the zero margins.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.exists_matrix_rounding` rounds each entry, row sum, column sum
  and grand total of a signed matrix over an ordered floor ring to its floor or ceiling.

## References

[Ernst1990], §2, gives background on controlled rounding and credits Cox and Ernst (1982) for
existence. The signed floor-ring statement here is proved independently.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open scoped BigOperators

variable {L R K : Type*} [Fintype L] [Fintype R]
variable [Ring K] [LinearOrder K] [FloorRing K]

private theorem sum_fract_of_sum_eq_zero {ι : Type*} [Fintype ι] (x : ι → K)
    (h : ∑ i, x i = 0) : ∑ i, Int.fract (x i) = ((-∑ i, ⌊x i⌋ : ℤ) : K) := by
  simp only [Int.fract, Finset.sum_sub_distrib, ← Int.cast_sum, h, zero_sub, Int.cast_neg]

variable [IsOrderedAddMonoid K]

private theorem cast_toNat_neg_sum_floor {ι : Type*} [Fintype ι] (v : ι → K)
    (hv : ∑ i, v i = 0) : ((-∑ i, ⌊v i⌋ : ℤ).toNat : ℤ) = -∑ i, ⌊v i⌋ := by
  apply Int.toNat_of_nonneg
  apply (FloorRing.intCast_le_iff (α := K)).mp
  rw [Int.cast_zero, ← sum_fract_of_sum_eq_zero v hv]
  exact Finset.sum_nonneg fun i _ => Int.fract_nonneg (v i)

private theorem sum_fract_eq_natCast_of_sum_eq_zero {ι : Type*} [Fintype ι]
    (v : ι → K) (hv : ∑ i, v i = 0) :
    ∑ i, Int.fract (v i) = ((-∑ i, ⌊v i⌋ : ℤ).toNat : K) := by
  rw [← Int.cast_natCast, cast_toNat_neg_sum_floor v hv, sum_fract_of_sum_eq_zero v hv]

private theorem exists_matrix_rounding_of_zero_margins (x : Matrix L R K)
    (hrow : ∀ i, ∑ j, x i j = 0) (hcol : ∀ j, ∑ i, x i j = 0) :
    ∃ y : Matrix L R ℤ,
      (∀ i j, y i j = ⌊x i j⌋ ∨ y i j = ⌈x i j⌉) ∧
      (∀ i, ∑ j, y i j = 0) ∧ (∀ j, ∑ i, y i j = 0) := by
  classical
  let G : Finset (L × R) := Finset.univ.filter fun p => Int.fract (x p.1 p.2) ≠ 0
  have hbound (i : L) (j : R) :
      Int.fract (x i j) ≤ if (i, j) ∈ G then 1 else 0 := by
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : Int.fract (x i j) = 0
    · simp [h]
    · rw [ite_eq_left h]
      exact (Int.fract_lt_one _).le
  obtain ⟨M, hMG, hleft, hright⟩ :=
    (exists_fractional_bipartite_degrees_iff (K := K) G
      (fun i => (-∑ j, ⌊x i j⌋).toNat) (fun j => (-∑ i, ⌊x i j⌋).toNat)).mp
        ⟨fun i j => Int.fract (x i j), fun i j => ⟨Int.fract_nonneg _, hbound i j⟩,
          fun i => sum_fract_eq_natCast_of_sum_eq_zero (x i) (hrow i),
          fun j => sum_fract_eq_natCast_of_sum_eq_zero (fun i => x i j) (hcol j)⟩
  obtain ⟨hleftSum, hrightSum⟩ := sum_degree_indicators (A := ℤ) M
  refine ⟨fun i j => ⌊x i j⌋ + (if (i, j) ∈ M then 1 else 0), ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    by_cases h : (i, j) ∈ M
    · have hn : Int.fract (x i j) ≠ 0 := (Finset.mem_filter.mp (hMG h)).2
      exact Or.inr (by rw [ite_eq_left h, (Int.ceil_eq_floor_add_one_iff_notMem _).mpr
        (Int.fract_ne_zero_iff.mp hn)])
    · exact Or.inl (by rw [ite_eq_right h, add_zero])
  · intro i
    rw [Finset.sum_add_distrib, hleftSum, hleft, cast_toNat_neg_sum_floor (x i) (hrow i),
      add_neg_cancel]
  · intro j
    rw [Finset.sum_add_distrib, hrightSum, hright,
      cast_toNat_neg_sum_floor (fun i => x i j) (hcol j), add_neg_cancel]

private def extendWithMargins {A : Type*} [AddCommGroup A] (x : Matrix L R A) :
    Matrix (Option L) (Option R) A
  | some i, some j => x i j
  | some i, none => -∑ j, x i j
  | none, some j => -∑ i, x i j
  | none, none => ∑ i, ∑ j, x i j

private theorem rounding_neg {x : K} {z : ℤ}
    (h : z = ⌊-x⌋ ∨ z = ⌈-x⌉) : -z = ⌊x⌋ ∨ -z = ⌈x⌉ := by
  rcases h with h | h
  · exact Or.inr (by rw [h, Int.floor_neg, neg_neg])
  · exact Or.inl (by rw [h, Int.ceil_neg, neg_neg])

/-- A signed matrix over an ordered floor ring has an integer rounding in which every entry,
row sum, column sum and the grand total is either the floor or the ceiling of its original value.
In particular, all integral entries and totals are preserved exactly. -/
theorem exists_matrix_rounding (x : Matrix L R K) :
    ∃ y : Matrix L R ℤ,
      (∀ i j, y i j = ⌊x i j⌋ ∨ y i j = ⌈x i j⌉) ∧
      (∀ i, (∑ j, y i j) = ⌊∑ j, x i j⌋ ∨ (∑ j, y i j) = ⌈∑ j, x i j⌉) ∧
      (∀ j, (∑ i, y i j) = ⌊∑ i, x i j⌋ ∨ (∑ i, y i j) = ⌈∑ i, x i j⌉) ∧
      ((∑ i, ∑ j, y i j) = ⌊∑ i, ∑ j, x i j⌋ ∨ (∑ i, ∑ j, y i j) = ⌈∑ i, ∑ j, x i j⌉) := by
  have hrow (i : Option L) : ∑ j, extendWithMargins x i j = 0 := by
    cases i with
    | none =>
      simp only [Fintype.sum_option, extendWithMargins, Finset.sum_neg_distrib]
      rw [Finset.sum_comm (f := fun i j => x i j), add_neg_cancel]
    | some i =>
      simp only [Fintype.sum_option, extendWithMargins, neg_add_cancel]
  have hcol (j : Option R) : ∑ i, extendWithMargins x i j = 0 := by
    cases j <;>
      simp only [Fintype.sum_option, extendWithMargins, Finset.sum_neg_distrib,
        add_neg_cancel, neg_add_cancel]
  obtain ⟨y, hy, hyrow, hycol⟩ :=
    exists_matrix_rounding_of_zero_margins (extendWithMargins x) hrow hcol
  have row (i : L) : ∑ j : R, y (some i) (some j) = -y (some i) none := by
    have h := hyrow (some i)
    rwa [Fintype.sum_option, add_eq_zero_iff_eq_neg'] at h
  have col (j : R) : ∑ i : L, y (some i) (some j) = -y none (some j) := by
    have h := hycol (some j)
    rwa [Fintype.sum_option, add_eq_zero_iff_eq_neg'] at h
  have total : ∑ i : L, ∑ j : R, y (some i) (some j) = y none none := by
    simp only [row, Finset.sum_neg_distrib]
    have h := hycol none
    rw [Fintype.sum_option, add_eq_zero_iff_eq_neg'] at h
    rw [h, neg_neg]
  exact ⟨fun i j => y (some i) (some j), fun i j => hy (some i) (some j),
    fun i => by
      rw [row]
      exact rounding_neg (hy (some i) none),
    fun j => by
      rw [col]
      exact rounding_neg (hy none (some j)),
    by
      rw [total]
      exact hy none none⟩

-- A signed table with a fractional block, an isolated integral column, and exact margins.
private example :
    ∃ y : Matrix (Fin 2) (Fin 3) ℤ,
      (y 0 0 = -1 ∨ y 0 0 = 0) ∧ y 0 2 = -2 ∧
      (∑ j, y 0 j) = -3 ∧ (∑ j, y 1 j) = 1 ∧
      (∀ j, (∑ i, y i j) = if j = 2 then -2 else 0) ∧ (∑ i, ∑ j, y i j) = -2 := by
  let x : Matrix (Fin 2) (Fin 3) ℚ := fun i j =>
    if j = 2 then (if i = 0 then -2 else 0) else (if i = 0 then -1 / 2 else 1 / 2)
  obtain ⟨y, hentry, hrow, hcol, htotal⟩ := exists_matrix_rounding x
  refine ⟨y, ?_, ?_, ?_, ?_, fun j => ?_, ?_⟩
  · simpa only [show ⌊x 0 0⌋ = -1 by decide +kernel,
      show ⌈x 0 0⌉ = 0 by decide +kernel] using hentry 0 0
  · simpa only [show ⌊x 0 2⌋ = -2 by decide +kernel,
      show ⌈x 0 2⌉ = -2 by decide +kernel, or_self] using hentry 0 2
  · simpa only [show ⌊∑ j, x 0 j⌋ = -3 by decide +kernel,
      show ⌈∑ j, x 0 j⌉ = -3 by decide +kernel, or_self] using hrow 0
  · simpa only [show ⌊∑ j, x 1 j⌋ = 1 by decide +kernel,
      show ⌈∑ j, x 1 j⌉ = 1 by decide +kernel, or_self] using hrow 1
  · have hf : ∀ k, ⌊∑ i, x i k⌋ = if k = 2 then -2 else 0 := by decide +kernel
    have hc : ∀ k, ⌈∑ i, x i k⌉ = if k = 2 then -2 else 0 := by decide +kernel
    simpa only [hf, hc, or_self] using hcol j
  · simpa only [show ⌊∑ i, ∑ j, x i j⌋ = -2 by decide +kernel,
      show ⌈∑ i, ∑ j, x i j⌉ = -2 by decide +kernel, or_self] using htotal

-- On a constant two-by-two table of thirds, an all-zero rounding would violate the total.
private example :
    ∃ y : Matrix (Fin 2) (Fin 2) ℤ, (∀ i j, y i j = 0 ∨ y i j = 1) ∧
      ((∑ i, ∑ j, y i j) = 1 ∨ (∑ i, ∑ j, y i j) = 2) := by
  let x : Matrix (Fin 2) (Fin 2) ℚ := fun _ _ => 1 / 3
  obtain ⟨y, hentry, _, _, htotal⟩ := exists_matrix_rounding x
  refine ⟨y, fun i j => ?_, ?_⟩
  · have hf : ∀ i j, ⌊x i j⌋ = 0 := by decide +kernel
    have hc : ∀ i j, ⌈x i j⌉ = 1 := by decide +kernel
    simpa only [hf, hc] using hentry i j
  · simpa only [show ⌊∑ i, ∑ j, x i j⌋ = 1 by decide +kernel,
      show ⌈∑ i, ∑ j, x i j⌉ = 2 by decide +kernel] using htotal

-- The empty dimension forces every surviving margin and the grand total to zero.
private example :
    (∃ y : Matrix (Fin 0) Unit ℤ, (∑ i, y i ()) = 0 ∧ (∑ i, ∑ j, y i j) = 0) ∧
    (∃ y : Matrix Unit (Fin 0) ℤ, (∑ j, y () j) = 0 ∧ (∑ i, ∑ j, y i j) = 0) := by
  obtain ⟨y, _, _, hcol, htotal⟩ :=
    exists_matrix_rounding (fun _ _ => 0 : Matrix (Fin 0) Unit ℤ)
  obtain ⟨z, _, hrow, _, htotal'⟩ :=
    exists_matrix_rounding (fun _ _ => 0 : Matrix Unit (Fin 0) ℤ)
  refine ⟨⟨y, ?_, ?_⟩, ⟨z, ?_, ?_⟩⟩
  · simpa only [Finset.sum_const_zero, Int.floor_zero, Int.ceil_zero, or_self] using hcol ()
  · simpa only [Finset.sum_const_zero, Int.floor_zero, Int.ceil_zero, or_self] using htotal
  · simpa only [Finset.sum_const_zero, Int.floor_zero, Int.ceil_zero, or_self] using hrow ()
  · simpa only [Finset.sum_const_zero, Int.floor_zero, Int.ceil_zero, or_self] using htotal'

end Cslib.Algorithms.Lean.MaxFlow
