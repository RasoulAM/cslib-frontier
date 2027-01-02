/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Transshipment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Integral transportation with entrywise bounds

Rational feasibility of a matrix with integral entrywise bounds and integral row and column
margins implies integral feasibility. Rows and columns form the two vertex classes of the
network, with one arc directed from its row to its column for each entry.

## Main results

* `Cslib.Matrix.exists_integral_transportation` applies
  `Cslib.Matrix.TotalUnimodularity.exists_integral_transshipment` with the row margins as net
  outflows and the column margins as net inflows. The balance equations follow from
  `Cslib.ForMathlib.Matrix.signedIncidence_mulVec`.
* `Cslib.Matrix.exists_integral_transportation_layers` decomposes a matrix with scaled bounds
  and margins into layers with the original bounds and margins.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §20.1a, p. 322, for background on regular bipartite edge coloring.
-/

public section

namespace Cslib.Matrix

open Cslib.ForMathlib.Matrix
open scoped BigOperators _root_.Matrix

private theorem mulVec_transportation {L R K : Type*} [Fintype L] [Fintype R]
    [DecidableEq (L ⊕ R)] [Ring K] (x : Matrix L R K) :
    signedIncidence K (fun p : L × R => Sum.inl p.1) (fun p => Sum.inr p.2) *ᵥ
      (fun p => x p.1 p.2) =
        Sum.elim (fun i => ∑ j, x i j) (fun j => -(∑ i, x i j)) := by
  classical
  funext v
  rw [signedIncidence_mulVec]
  cases v with
  | inl i => simp [Fintype.sum_prod_type]
  | inr j => simp [Fintype.sum_prod_type_right]

/-- A rational matrix with integral entrywise bounds and integral margins admits an integer
matrix within the same bounds and with the same row and column sums. -/
theorem exists_integral_transportation {L R : Type*} [Fintype L] [Fintype R]
    (l u : Matrix L R ℤ) (a : L → ℤ) (b : R → ℤ) (x : Matrix L R ℚ)
    (hx : ∀ i j, (l i j : ℚ) ≤ x i j ∧ x i j ≤ (u i j : ℚ))
    (hrow : ∀ i, ∑ j, x i j = (a i : ℚ)) (hcol : ∀ j, ∑ i, x i j = (b j : ℚ)) :
    ∃ y : Matrix L R ℤ, (∀ i j, l i j ≤ y i j ∧ y i j ≤ u i j) ∧
      (∀ i, ∑ j, y i j = a i) ∧ (∀ j, ∑ i, y i j = b j) := by
  classical
  have hbalance :
      signedIncidence ℚ (fun p : L × R => Sum.inl p.1) (fun p => Sum.inr p.2) *ᵥ
        (fun p => x p.1 p.2) = fun v => ((Sum.elim a (fun j => -b j) v : ℤ) : ℚ) := by
    rw [mulVec_transportation]
    funext v
    cases v with
    | inl i => exact hrow i
    | inr j => simpa only [Sum.elim_inr, Int.cast_neg] using congrArg Neg.neg (hcol j)
  obtain ⟨z, hz, hbalance_z⟩ := TotalUnimodularity.exists_integral_transshipment
    (fun p : L × R => Sum.inl p.1) (fun p => Sum.inr p.2)
    (fun p => l p.1 p.2) (fun p => u p.1 p.2) (Sum.elim a (fun j => -b j))
    (fun p => x p.1 p.2) (fun p => hx p.1 p.2) hbalance
  let y : Matrix L R ℤ := fun i j => z (i, j)
  change signedIncidence ℤ (fun p : L × R => Sum.inl p.1) (fun p => Sum.inr p.2) *ᵥ
    (fun p => y p.1 p.2) = _ at hbalance_z
  rw [mulVec_transportation] at hbalance_z
  refine ⟨y, fun i j => hz (i, j), fun i => congrFun hbalance_z (.inl i), fun j => ?_⟩
  exact neg_injective (congrFun hbalance_z (.inr j))

/-- An integral transportation matrix with entrywise bounds and margins scaled by `n`
is the sum of `n` integral layers with the original bounds and margins.
The successor step rounds the rational average within bounds tightened to leave a feasible
remainder. -/
theorem exists_integral_transportation_layers {L R : Type*} [Fintype L] [Fintype R]
    (n : ℕ) (l u x : Matrix L R ℤ) (a : L → ℤ) (b : R → ℤ)
    (hx : ∀ i j, (n : ℤ) * l i j ≤ x i j ∧ x i j ≤ (n : ℤ) * u i j)
    (hrow : ∀ i, ∑ j, x i j = (n : ℤ) * a i)
    (hcol : ∀ j, ∑ i, x i j = (n : ℤ) * b j) :
    ∃ y : Fin n → Matrix L R ℤ, (∑ k, y k) = x ∧
      ∀ k, (∀ i j, l i j ≤ y k i j ∧ y k i j ≤ u i j) ∧
        (∀ i, ∑ j, y k i j = a i) ∧ (∀ j, ∑ i, y k i j = b j) := by
  induction n generalizing x with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun k => by exact Fin.elim0 k⟩
    ext i j
    have h := hx i j
    simp only [Nat.cast_zero, zero_mul] at h
    simpa using le_antisymm h.1 h.2
  | succ n ih =>
    have hpos : 0 < (n : ℚ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
    let avg : Matrix L R ℚ := fun i j => (x i j : ℚ) / ((n : ℚ) + 1)
    let lower : Matrix L R ℤ := fun i j => max (l i j) (x i j - (n : ℤ) * u i j)
    let upper : Matrix L R ℤ := fun i j => min (u i j) (x i j - (n : ℤ) * l i j)
    have havg (i : L) (j : R) : (lower i j : ℚ) ≤ avg i j ∧ avg i j ≤ (upper i j : ℚ) := by
      have hscaled : ((n : ℚ) + 1) * (l i j : ℚ) ≤ (x i j : ℚ) ∧
          (x i j : ℚ) ≤ ((n : ℚ) + 1) * (u i j : ℚ) := by
        exact_mod_cast hx i j
      have hl : (l i j : ℚ) ≤ avg i j := by
        change (l i j : ℚ) ≤ (x i j : ℚ) / ((n : ℚ) + 1)
        rw [le_div_iff₀ hpos, mul_comm]
        exact hscaled.1
      have hu : avg i j ≤ (u i j : ℚ) := by
        change (x i j : ℚ) / ((n : ℚ) + 1) ≤ (u i j : ℚ)
        rw [div_le_iff₀ hpos, mul_comm]
        exact hscaled.2
      have hmul : avg i j * ((n : ℚ) + 1) = (x i j : ℚ) :=
        div_mul_cancel₀ _ hpos.ne'
      have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      simp only [lower, upper, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, max_le_iff, le_min_iff]
      exact ⟨⟨hl, by linarith only [hmul, mul_le_mul_of_nonneg_right hu hn]⟩,
        ⟨hu, by linarith only [hmul, mul_le_mul_of_nonneg_right hl hn]⟩⟩
    obtain ⟨z, hz, hzrow, hzcol⟩ := exists_integral_transportation lower upper a b avg havg
      (fun i => by simp only [avg, ← Finset.sum_div, ← Int.cast_sum, hrow i, Int.cast_mul,
        Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one,
        mul_div_cancel_left₀ _ hpos.ne'])
      (fun j => by simp only [avg, ← Finset.sum_div, ← Int.cast_sum, hcol j, Int.cast_mul,
        Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one,
        mul_div_cancel_left₀ _ hpos.ne'])
    have hzLower (i : L) (j : R) := max_le_iff.mp (hz i j).1
    have hzUpper (i : L) (j : R) := le_min_iff.mp (hz i j).2
    obtain ⟨ys, hsum, hys⟩ := ih (x - z) (fun i j => by
      change (n : ℤ) * l i j ≤ x i j - z i j ∧ x i j - z i j ≤ (n : ℤ) * u i j
      exact ⟨le_sub_comm.mp (hzUpper i j).2, sub_le_comm.mp (hzLower i j).2⟩)
      (fun i => by simp only [_root_.Matrix.sub_apply, Finset.sum_sub_distrib, hrow i, hzrow i,
        Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right])
      (fun j => by simp only [_root_.Matrix.sub_apply, Finset.sum_sub_distrib, hcol j, hzcol j,
        Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right])
    refine ⟨Fin.cons z ys, ?_, ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum, add_sub_cancel]
    · refine Fin.cases ?_ (fun k => ?_)
      · exact ⟨fun i j => ⟨(hzLower i j).1, (hzUpper i j).1⟩, hzrow, hzcol⟩
      · simpa only [Fin.cons_succ] using hys k

-- Two signed layers on a rectangular box with a forbidden column.
private example :
    let x : Matrix (Fin 2) (Fin 3) ℤ := !![3, -1, 0; -1, 3, 0]
    let l : Matrix (Fin 2) (Fin 3) ℤ := !![-1, -1, 0; -1, -1, 0]
    let u : Matrix (Fin 2) (Fin 3) ℤ := !![2, 2, 0; 2, 2, 0]
    ∃ y : Fin 2 → Matrix (Fin 2) (Fin 3) ℤ, (∑ k, y k) = x ∧
      ∀ k, (∀ i j, l i j ≤ y k i j ∧ y k i j ≤ u i j) ∧
        (∀ i, ∑ j, y k i j = 1) ∧ (∀ j, ∑ i, y k i j = ![1, 1, 0] j) :=
  exists_integral_transportation_layers 2 _ _ _ (fun _ => 1) ![1, 1, 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> decide) (by decide) (by decide)

-- Zero layers allow a reversed box and incompatible nonzero margins on nonempty axes.
private example :
    ∃ y : Fin 0 → Matrix (Fin 1) (Fin 1) ℤ, (∑ k, y k) = 0 ∧
      ∀ k, (∀ i j, 2 ≤ y k i j ∧ y k i j ≤ -1) ∧
        (∀ i, ∑ j, y k i j = -3) ∧ (∀ j, ∑ i, y k i j = 5) :=
  exists_integral_transportation_layers 0 (fun _ _ => 2) (fun _ _ => -1) 0
    (fun _ => -3) (fun _ => 5) (by intro i j; fin_cases i; fin_cases j; decide)
    (by decide) (by decide)

-- Two layers with no rows have zero margin at the isolated column.
private example :
    ∃ y : Fin 2 → Matrix (Fin 0) (Fin 1) ℤ, (∑ k, y k) = 0 ∧
      ∀ k, (∀ i j, 0 ≤ y k i j ∧ y k i j ≤ 1) ∧
        (∀ i, ∑ j, y k i j = 0) ∧ (∀ j, ∑ i, y k i j = 0) :=
  exists_integral_transportation_layers 2 (fun _ _ => 0) (fun _ _ => 1) 0
    (fun _ => 0) (fun _ => 0) (fun i => i.elim0) (fun i => i.elim0) (by decide)

-- Two layers with no columns have zero margin at the isolated row.
private example :
    ∃ y : Fin 2 → Matrix (Fin 1) (Fin 0) ℤ, (∑ k, y k) = 0 ∧
      ∀ k, (∀ i j, 0 ≤ y k i j ∧ y k i j ≤ 1) ∧
        (∀ i, ∑ j, y k i j = 0) ∧ (∀ j, ∑ i, y k i j = 0) :=
  exists_integral_transportation_layers 2 (fun _ _ => 0) (fun _ _ => 1) 0
    (fun _ => 0) (fun _ => 0) (fun _ j => j.elim0) (by decide) (fun j => j.elim0)

-- With no rows, the unique column is an isolated vertex with zero margin.
private example :
    ∃ y : Matrix (Fin 0) Unit ℤ, (∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) ∧
      (∀ i, ∑ j, y i j = 0) ∧ (∀ j, ∑ i, y i j = 0) := by
  exact exists_integral_transportation (fun _ _ => 0) (fun _ _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ _ => 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)

-- A rectangular multiplicity matrix with prescribed margins and a forbidden entry.
private example :
    let x : Matrix (Fin 2) (Fin 4) ℤ := !![2, 2, 2, 2; 2, 2, 2, 0]
    ∃ y : Fin 2 → Matrix (Fin 2) (Fin 4) ℤ, (∀ i j, ∑ k, y k i j = x i j) ∧
      ∀ k, (∀ i j, 0 ≤ y k i j) ∧ 1 ≤ y k 0 0 ∧ y k 0 1 = 1 ∧ y k 1 3 = 0 ∧
        (∀ i, ∑ j, y k i j = ![4, 3] i) ∧ (∀ j, ∑ i, y k i j = ![2, 2, 2, 1] j) := by
  intro x
  let lower : Matrix (Fin 2) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 0, 0, 0]
  let upper : Matrix (Fin 2) (Fin 4) ℤ := !![2, 1, 2, 2; 2, 2, 2, 0]
  obtain ⟨y, hsum, hy⟩ := exists_integral_transportation_layers 2 lower upper x
    ![4, 3] ![2, 2, 2, 1] (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    (by decide) (by decide)
  have recombine (i : Fin 2) (j : Fin 4) : (∑ k, y k i j) = x i j := by
    simpa only [_root_.Matrix.sum_apply] using congrFun (congrFun hsum i) j
  have cap (k : Fin 2) : y k 0 1 ≤ 1 := ((hy k).1 0 1).2
  have total : y 0 0 1 + y 1 0 1 = 2 := calc
    _ = x 0 1 := by simpa only [Fin.sum_univ_two] using recombine 0 1
    _ = 2 := by decide
  have saturated (k : Fin 2) : y k 0 1 = 1 := by
    have h₀ := cap 0
    have h₁ := cap 1
    fin_cases k
    · change y 0 0 1 = 1
      omega
    · change y 1 0 1 = 1
      omega
  have nonneg (i : Fin 2) (j : Fin 4) : 0 ≤ lower i j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨y, recombine, fun k => ⟨fun i j => (nonneg i j).trans ((hy k).1 i j).1,
    ((hy k).1 0 0).1, saturated k, ?_, (hy k).2⟩⟩
  exact le_antisymm ((hy k).1 1 3).2 ((hy k).1 1 3).1

end Cslib.Matrix
