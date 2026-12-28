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
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalUnimodularity.Transshipment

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

-- With no rows, the unique column is an isolated vertex with zero margin.
private example :
    ∃ y : Matrix (Fin 0) Unit ℤ, (∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) ∧
      (∀ i, ∑ j, y i j = 0) ∧ (∀ j, ∑ i, y i j = 0) := by
  exact exists_integral_transportation (fun _ _ => 0) (fun _ _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ _ => 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)

end Cslib.Matrix
