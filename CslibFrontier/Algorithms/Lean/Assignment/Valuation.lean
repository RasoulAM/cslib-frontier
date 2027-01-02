/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Assignment.Tropical
public import CslibFrontier.Algorithms.Lean.Matroid.TropicalPlucker
public import CslibFrontier.Foundations.Combinatorics.Matroid.Uniform
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation

/-!
# Assignment valuations from the Hungarian method

Select as many columns as there are rows in a complete integer cost matrix.
The minimum matching costs are tropical maximal minors. Their negatives form
a basis valuation on the uniform matroid.

We use the Hungarian potentials to certify optimality among unit transport plans.
Exchanging two demand indicators then gives the valuated exchange inequality.
-/

public section

namespace Cslib.Algorithms.Lean.Assignment

open Finset MaxFlow Cslib.Algorithms.Lean.Matroid Cslib.ForMathlib.Matroid

variable {E : Type*} [LinearOrder E] {n : ℕ} {S : Finset E}

/-- Minimum assignment cost on a selection of columns, computed in increasing
column order. The value zero off the cardinality layer is ignored by the valuation. -/
def assignmentCost (c : Fin n → E → ℤ) (S : Finset E) : ℤ :=
  if h : S.card = n then
    let d := fun e : Fin n × Fin n => c e.1 (S.orderEmbOfFin h e.2)
    matchingCost d (hungarian d).matching
  else 0

/-- The Hungarian evaluation is the min-plus permanent of the selected minor. -/
theorem permanent_eq_assignmentCost (c : Fin n → E → ℤ) (h : S.card = n) :
    (tropicalCostMatrix (fun e : Fin n × Fin n => c e.1 (S.orderEmbOfFin h e.2))).permanent =
      MinTropical.trop (↑(assignmentCost c S) : WithTop ℤ) := by
  rw [assignmentCost, dite_eq_left h]
  exact permanent_eq_hungarian _

private def demand (S : Finset E) (j : E) : ℕ := if j ∈ S then 1 else 0

private theorem demand_swap {i j : E} (hi : i ∈ S) (hj : j ∉ S) :
    demand (insert j (S.erase i)) =
      fun b => demand S b + (if b = j then 1 else 0) - (if b = i then 1 else 0) := by
  funext b
  by_cases h : b = i
  · subst b
    simp [demand, hi, ne_of_mem_of_not_mem hi hj]
  by_cases g : b = j
  · subst b
    simp [demand, hj, h]
  simp [demand, h, g]

private theorem swap_card {i j : E} (h : S.card = n) (hi : i ∈ S) (hj : j ∉ S) :
    (insert j (S.erase i)).card = n := by
  rw [card_insert_of_notMem (mt mem_of_mem_erase hj), card_erase_add_one hi, h]

variable [Fintype E]

private theorem sum_columns {W : Type*} [AddCommMonoid W] (h : S.card = n)
    (f : E → W) (hz : ∀ j ∉ S, f j = 0) :
    ∑ j, f (S.orderEmbOfFin h j) = ∑ j, f j := by
  rw [← sum_image (S.orderEmbOfFin h).injective.injOn, image_orderEmbOfFin_univ]
  exact sum_subset (subset_univ S) (fun j _ => hz j)

private theorem assignment_plan (c : Fin n → E → ℤ) (h : S.card = n) :
    ∃ X : Fin n → E → ℕ, IsIntegralTransportPlan (fun _ => 1) (demand S) X ∧
      (∑ i, ∑ j, X i j • c i j) = assignmentCost c S := by
  let d := fun e : Fin n × Fin n => c e.1 (S.orderEmbOfFin h e.2)
  obtain ⟨σ, hσ⟩ := exists_eq_permMatching (hungarian_correct d).1.1
  refine ⟨fun i j => if S.orderEmbOfFin h (σ i) = j then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro j
    rw [Equiv.sum_comp σ (fun k => if S.orderEmbOfFin h k = j then 1 else (0 : ℕ))]
    rw [← sum_image (f := fun k => if k = j then 1 else (0 : ℕ))
      (S.orderEmbOfFin h).injective.injOn, image_orderEmbOfFin_univ]
    simp [demand]
  · rw [assignmentCost, dite_eq_left h]
    change _ = matchingCost d (hungarian d).matching
    rw [hσ, matchingCost_permMatching]
    simp [d]

private theorem assignmentCost_le (c : Fin n → E → ℤ) (h : S.card = n)
    {X : Fin n → E → ℕ} (hx : IsIntegralTransportPlan (fun _ => 1) (demand S) X) :
    assignmentCost c S ≤ ∑ i, ∑ j, X i j • c i j := by
  let e := S.orderEmbOfFin h
  let d := fun p : Fin n × Fin n => c p.1 (e p.2)
  have hz (i : Fin n) (j : E) (hj : j ∉ S) : X i j = 0 := by
    have hle := (single_le_sum (f := fun a => X a j) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq (hx.col_sum j)
    simpa [demand, hj] using hle
  have hp : IsIntegralTransportPlan (fun _ => 1) (fun _ => 1)
      (fun i j : Fin n => X i (e j)) := by
    constructor
    · intro i
      exact (sum_columns h (X i) (hz i)).trans (hx.row_sum i)
    · intro j
      exact (hx.col_sum (e j)).trans (ite_eq_left (orderEmbOfFin_mem S h j))
  obtain ⟨_, prices, eq⟩ := hungarian_correct d
  rw [assignmentCost, dite_eq_left h]
  change matchingCost d (hungarian d).matching ≤ _
  rw [eq]
  have hl := hp.dualValue_le_cost (c := fun i j => c i (e j))
    (y := (hungarian d).y) (z := (hungarian d).z) (fun i j => prices i j rfl)
  simp only [one_smul] at hl
  exact hl.trans_eq (sum_congr rfl fun i _ =>
    sum_columns h (fun j => X i j • c i j) (fun j hj => by rw [hz i j hj, zero_smul]))

/-- Maximizing the negative Hungarian cost on all size-`n` selections is a
valuated matroid problem. The receiver marginals are the selection indicators,
so the transport exchange partner is a column of the opposite difference. -/
theorem isBasisValuation_neg_assignmentCost (c : Fin n → E → ℤ) (hn : n ≤ Fintype.card E) :
    IsBasisValuation (uniformMatroid E n) (-assignmentCost c) := by
  refine ⟨inferInstance, ?_⟩
  intro A B ha hb i hi hiB
  have bases := uniformMatroid_isBase_finset_iff hn
  have hA := (bases A).mp ha
  have hB := (bases B).mp hb
  obtain ⟨X, hx, ex⟩ := assignment_plan c hA
  obtain ⟨Y, hy, ey⟩ := assignment_plan c hB
  have hlt : demand B i < demand A i := by simp [demand, hi, hiB]
  obtain ⟨j, hj, _, _, U, V, hu, hv, _, _, h⟩ :=
    hy.exists_minCost_exchange hx c hlt
  have hjA : j ∉ A := by
    intro hjA
    simp only [demand, hjA, ↓reduceIte] at hj
    split at hj <;> omega
  have hjB : j ∈ B := by
    by_contra hnot
    simp [demand, hnot] at hj
  have hA' := swap_card hA hi hjA
  have hB' := swap_card hB hjB hiB
  refine ⟨j, hjB, hjA, (bases _).mpr hA', (bases _).mpr hB', ?_⟩
  have hU := assignmentCost_le c hB' (X := U) (by
    rw [demand_swap hjB hiB]
    convert hu using 1
    funext b
    congr 3)
  have hV := assignmentCost_le c hA' (X := V) (by
    rw [demand_swap hi hjA]
    convert hv using 1
    funext b
    congr 3)
  rw [ex, ey] at h
  simp only [Pi.neg_apply, ← neg_add, neg_le_neg_iff]
  rw [add_comm, add_comm (assignmentCost c A)]
  exact (add_le_add hU hV).trans h

/-- The minimum assignment costs on the maximal minors satisfy every tropical
Plücker relation, with no uniqueness assumption on the Hungarian solutions. -/
theorem assignmentCost_tropicalPlucker (c : Fin n → E → ℤ) (hn : n ≤ Fintype.card E) :
    SatisfiesTropicalPlucker (uniformMatroid E n) (assignmentCost c) := by
  simpa only [neg_neg] using (isBasisValuation_neg_assignmentCost c hn).tropicalPlucker

end Cslib.Algorithms.Lean.Assignment
