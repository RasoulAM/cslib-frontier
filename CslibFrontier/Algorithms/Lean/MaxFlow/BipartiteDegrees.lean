/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Exact degrees in bipartite subgraphs

A matrix over a partially ordered additive commutative monoid with one, bounded by the indicator
of the allowed edges and with natural row and column margins, certifies a subgraph with those
exact degrees when addition is monotone, zero is at most one, and natural casts are injective.
The matrix implies the capacitated Hall inequalities and equality of the degree totals.
Hall gives exact right degrees. Equal totals force each left degree to reach its bound.
Conversely, a subgraph supplies its indicator matrix.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.exists_fractional_bipartite_degrees_iff` characterizes fractional
  feasibility by the existence of an exact-degree subgraph.
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open scoped BigOperators

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

/-- Row and column sums of a bipartite edge indicator are the corresponding vertex degrees,
cast into the additive monoid of the entries. -/
theorem sum_degree_indicators [Fintype L] [Fintype R] {A : Type*} [AddCommMonoidWithOne A]
    (M : Finset (L × R)) :
    (∀ i : L, (∑ j : R, if (i, j) ∈ M then 1 else 0 : A) = (M.filter fun p => p.1 = i).card) ∧
    (∀ j : R, (∑ i : L, if (i, j) ∈ M then 1 else 0 : A) = (M.filter fun p => p.2 = j).card) := by
  constructor
  · intro i
    rw [Finset.card_eq_sum_ite (Finset.subset_univ _), Nat.cast_sum, Fintype.sum_prod_type]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mem_filter,
      and_comm (a := _ ∈ M), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Fintype.sum_ite_eq']
  · intro j
    rw [Finset.card_eq_sum_ite (Finset.subset_univ _), Nat.cast_sum, Fintype.sum_prod_type_right]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mem_filter,
      and_comm (a := _ ∈ M), ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Fintype.sum_ite_eq']

/-- A matrix over `K` supported on the allowed edges `G`, with entries in `[0, 1]` and
margins `degL` and `degR`, exists exactly when a subgraph of `G` has those degrees on both sides.
The scalar type is a partially ordered additive commutative monoid with monotone addition,
`0 ≤ 1`, and injective natural casts. -/
theorem exists_fractional_bipartite_degrees_iff
    {K : Type*} [AddCommMonoidWithOne K] [PartialOrder K]
    [AddLeftMono K] [ZeroLEOneClass K] [CharZero K]
    [Fintype L] [Fintype R] (G : Finset (L × R)) (degL : L → ℕ) (degR : R → ℕ) :
    (∃ x : Matrix L R K, (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ G then 1 else 0) ∧
      (∀ i, ∑ j, x i j = (degL i : K)) ∧ (∀ j, ∑ i, x i j = (degR j : K))) ↔
    ∃ M : Finset (L × R), M ⊆ G ∧
      (∀ i : L, (M.filter fun p => p.1 = i).card = degL i) ∧
      (∀ j : R, (M.filter fun p => p.2 = j).card = degR j) := by
  constructor
  · rintro ⟨x, hx, hrow, hcol⟩
    have htotal : ∑ i, degL i = ∑ j, degR j := by
      apply Nat.cast_injective (R := K)
      simp only [Nat.cast_sum, ← hrow, ← hcol]
      exact Finset.sum_comm
    have hHall (U : Finset R) : ∑ j ∈ U, degR j ≤
        ∑ i, min (degL i) (U.filter fun j => (i, j) ∈ G).card := by
      rw [← Nat.cast_le (α := K), Nat.cast_sum, Nat.cast_sum]
      simp only [← hcol]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [min_def]
      split
      · rw [← hrow]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          (hx i j).1
      · rw [Finset.card_filter, Nat.cast_sum]
        simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
          Finset.sum_le_sum (s := U) (fun j _ => (hx i j).2)
    obtain ⟨M, hMG, hleft, hright⟩ :=
      (exists_capacitated_subgraph_iff G degL degR).mpr hHall
    have hsum : ∑ i : L, (M.filter fun p => p.1 = i).card = ∑ i, degL i := calc
      _ = M.card := (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
      _ = ∑ j : R, (M.filter fun p => p.2 = j).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      _ = ∑ j, degR j := Finset.sum_congr rfl fun j _ => hright j
      _ = ∑ i, degL i := htotal.symm
    exact ⟨M, hMG, fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hleft i)).mp
      hsum i (Finset.mem_univ i), hright⟩
  · rintro ⟨M, hMG, hrow, hcol⟩
    obtain ⟨hrows, hcols⟩ := sum_degree_indicators (A := K) M
    refine ⟨fun i j => if (i, j) ∈ M then 1 else 0, fun i j => ?_, ?_, ?_⟩
    · by_cases hM : (i, j) ∈ M
      · simp [hM, hMG hM]
      · simp only [hM, ite_false, le_refl, true_and]
        split <;> simp [zero_le_one]
    · intro i
      rw [hrows, hrow]
    · intro j
      rw [hcols, hcol]

-- A fully fractional matrix on the complete bipartite graph certifies degree two at every vertex.
private example :
    ∃ M : Finset (Fin 3 × Fin 3),
      (∀ i : Fin 3, (M.filter fun p => p.1 = i).card = 2) ∧
      (∀ j : Fin 3, (M.filter fun p => p.2 = j).card = 2) := by
  obtain ⟨M, _, hrow, hcol⟩ :=
    (exists_fractional_bipartite_degrees_iff (K := ℚ) (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun _ => 2) (fun _ => 2)).mp
      ⟨fun _ _ => 2 / 3, by
        intro i j
        norm_num, by
        intro i
        norm_num [Finset.sum_const, nsmul_eq_mul], by
        intro j
        norm_num [Finset.sum_const, nsmul_eq_mul]⟩
  exact ⟨M, hrow, hcol⟩

-- With only diagonal edges allowed, unit margins saturate both disconnected edges.
private example :
    ∃ x : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ ({(0, 0), (1, 1)} : Finset _) then 1 else 0) ∧
      (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j = 1) := by
  exact (exists_fractional_bipartite_degrees_iff ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))
    (fun _ => 1) (fun _ => 1)).mpr
    ⟨_, Finset.Subset.rfl, by decide, by decide⟩

-- Equal totals cannot compensate for a forbidden pair at an isolated vertex.
private example :
    ¬ ∃ x : Matrix (Fin 2) (Fin 2) ℚ,
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ if (i, j) ∈ ({(1, 0)} : Finset _) then 1 else 0) ∧
      (∀ i, ∑ j, x i j = (if i = 0 then 1 else 0)) ∧
      (∀ j, ∑ i, x i j = (if j = 1 then 1 else 0)) := by
  intro h
  obtain ⟨M, hMG, hrow, _⟩ :=
    (exists_fractional_bipartite_degrees_iff (K := ℚ) ({(1, 0)} : Finset (Fin 2 × Fin 2))
      (fun i => if i = 0 then 1 else 0) (fun j => if j = 1 then 1 else 0)).mp (by
        simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h)
  have hle := Finset.card_le_card (Finset.filter_subset_filter (fun p => p.1 = 0) hMG)
  rw [hrow 0] at hle
  exact (by decide : ¬ (1 : ℕ) ≤
    (({(1, 0)} : Finset (Fin 2 × Fin 2)).filter fun p => p.1 = 0).card) hle

-- Even on the complete bipartite graph, unequal totals are infeasible.
private example :
    ¬ ∃ M : Finset (Unit × Unit),
      (∀ i : Unit, (M.filter fun p => p.1 = i).card = 1) ∧
      (∀ j : Unit, (M.filter fun p => p.2 = j).card = 0) := by
  rintro ⟨M, hrow, hcol⟩
  obtain ⟨x, _, hxrow, hxcol⟩ :=
    (exists_fractional_bipartite_degrees_iff (K := ℚ) Finset.univ (fun _ => 1) (fun _ => 0)).mpr
      ⟨M, Finset.subset_univ _, hrow, hcol⟩
  simpa using (hxrow ()).symm.trans (hxcol ())

-- With no left vertices the isolated right vertex has degree zero.
private example :
    ∃ x : Matrix (Fin 0) Unit ℚ, (∀ i j, 0 ≤ x i j ∧ x i j ≤ 0) ∧
      (∀ i, ∑ j, x i j = 0) ∧ (∀ j, ∑ i, x i j = 0) := by
  simpa only [Finset.notMem_empty, ite_false, Nat.cast_zero] using
    (exists_fractional_bipartite_degrees_iff (∅ : Finset (Fin 0 × Unit)) (fun _ => 0)
      (fun _ => 0)).mpr ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

end Cslib.Algorithms.Lean.MaxFlow
