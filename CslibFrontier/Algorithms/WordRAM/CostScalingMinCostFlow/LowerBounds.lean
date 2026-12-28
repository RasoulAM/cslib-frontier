/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Solver
import Mathlib.Algebra.BigOperators.Fin

/-!
# Minimum-cost flow with lower bounds

This independent formulation reduces minimum-cost flow with per-arc lower bounds to the
existing integral solver. Assign the lower bounds first, then subtract their capacity use
and net outflow from the instance. Restoring the lower bounds adds a fixed cost to every
feasible solution of the shifted instance.

## Main definitions

* `CostFlowInstance.solveWithLowerBounds` checks the lower bounds against capacities and
  returns a flow matrix using the shifted instance.

## Main results

* `CostFlowInstance.solveWithLowerBounds_eq_none_iff` characterizes failure by infeasibility.
* `CostFlowInstance.solveWithLowerBounds_some_isMinCost` certifies feasibility and minimum
  cost among flows satisfying the lower bounds.

## References

* The local `CostFlowInstance.solve` API supplies feasibility and optimality for the shifted
  instance through `CostFlowInstance.solve_eq_none_iff` and `CostFlowInstance.solve_some_isMinCost`.
* The local `CostNetwork.Flow` API supplies capacity and balance constraints and `Flow.totalCost`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance

open Cslib.Algorithms.Lean.MaxFlow
open scoped BigOperators

private abbrev shiftedInstance (inst : CostFlowInstance) (lower : Fin inst.n → Fin inst.n → ℕ) :
    CostFlowInstance where
  n := inst.n
  cap u v := inst.cap u v - lower u v
  cost := inst.cost
  balance v := inst.balance v - (∑ w, (lower v w : ℤ)) + ∑ u, (lower u v : ℤ)

/-- Return a minimum-cost flow matrix satisfying the lower bounds, or `none` if no such
flow exists. -/
def solveWithLowerBounds (inst : CostFlowInstance) (lower : Fin inst.n → Fin inst.n → ℕ) :
    Option (Fin inst.n → Fin inst.n → ℕ) :=
  if ∀ u v, lower u v ≤ inst.cap u v then
    (shiftedInstance inst lower).solve.map fun res u v => lower u v + res.fst u v
  else none

variable {inst : CostFlowInstance} {lower : Fin inst.n → Fin inst.n → ℕ}

private def restoreFlow (hcap : ∀ u v, lower u v ≤ inst.cap u v)
    (f : (shiftedInstance inst lower).toCostNetwork.Flow) : inst.toCostNetwork.Flow where
  toFun u v := lower u v + f u v
  le_cap u v :=
    (Nat.add_le_add_left (f.le_cap u v) (lower u v)).trans_eq (Nat.add_sub_of_le (hcap u v))
  balance_eq v := by
    have hf : (∑ w : Fin inst.n, (f.toFun v w : ℤ)) - (∑ u : Fin inst.n, (f.toFun u v : ℤ)) =
        inst.balance v - (∑ w, (lower v w : ℤ)) + ∑ u, (lower u v : ℤ) :=
      f.balance_eq v
    change (∑ w : Fin inst.n, ((lower v w + f.toFun v w : ℕ) : ℤ)) -
      (∑ u : Fin inst.n, ((lower u v + f.toFun u v : ℕ) : ℤ)) = inst.balance v
    simp only [Nat.cast_add, Finset.sum_add_distrib]
    omega

private def subtractLower (g : inst.toCostNetwork.Flow) (hg : ∀ u v, lower u v ≤ g u v) :
    (shiftedInstance inst lower).toCostNetwork.Flow where
  toFun u v := g u v - lower u v
  le_cap u v := Nat.sub_le_sub_right (g.le_cap u v) _
  balance_eq v := by
    have hb := g.balance_eq v
    change (∑ w, (g.toFun v w : ℤ)) - (∑ u, (g.toFun u v : ℤ)) = inst.balance v at hb
    change (∑ w, ((g.toFun v w - lower v w : ℕ) : ℤ)) -
      (∑ u, ((g.toFun u v - lower u v : ℕ) : ℤ)) =
        inst.balance v - (∑ w, (lower v w : ℤ)) + ∑ u, (lower u v : ℤ)
    have hcast (u w : Fin inst.n) :
        ((g.toFun u w - lower u w : ℕ) : ℤ) = (g.toFun u w : ℤ) - (lower u w : ℤ) :=
      Nat.cast_sub (hg u w)
    simp only [hcast, Finset.sum_sub_distrib]
    omega

private theorem restoreFlow_totalCost (hcap : ∀ u v, lower u v ≤ inst.cap u v)
    (f : (shiftedInstance inst lower).toCostNetwork.Flow) :
    (restoreFlow hcap f).totalCost =
      (∑ u, ∑ v, lower u v • inst.cost u v) + f.totalCost := by
  change (∑ u, ∑ v, (lower u v + f.toFun u v) • inst.cost u v) =
    (∑ u, ∑ v, lower u v • inst.cost u v) + ∑ u, ∑ v, f.toFun u v • inst.cost u v
  simp only [add_smul, Finset.sum_add_distrib]

/-- The adapter fails exactly when no feasible flow meets all lower bounds. -/
theorem solveWithLowerBounds_eq_none_iff (inst : CostFlowInstance)
    (lower : Fin inst.n → Fin inst.n → ℕ) :
    inst.solveWithLowerBounds lower = none ↔
      ¬ ∃ f : inst.toCostNetwork.Flow, ∀ u v, lower u v ≤ f u v := by
  by_cases hcap : ∀ u v, lower u v ≤ inst.cap u v
  · rw [solveWithLowerBounds, ite_eq_left hcap, Option.map_eq_none_iff, solve_eq_none_iff]
    constructor
    · rintro hnone ⟨g, hg⟩
      exact hnone ⟨subtractLower g hg⟩
    · rintro hnone ⟨f⟩
      exact hnone ⟨restoreFlow hcap f, fun u v => Nat.le_add_right (lower u v) (f u v)⟩
  · rw [solveWithLowerBounds, ite_eq_right hcap]
    refine ⟨fun _ ⟨f, hf⟩ => hcap (fun u v => (hf u v).trans (f.le_cap u v)), fun _ => rfl⟩

/-- A returned matrix is feasible, meets the lower bounds, and has minimum cost among all
flows meeting those bounds. -/
theorem solveWithLowerBounds_some_isMinCost {x : Fin inst.n → Fin inst.n → ℕ}
    (h : inst.solveWithLowerBounds lower = some x) :
    ∃ f : inst.toCostNetwork.Flow, f.toFun = x ∧ (∀ u v, lower u v ≤ f u v) ∧
      ∀ g : inst.toCostNetwork.Flow, (∀ u v, lower u v ≤ g u v) → f.totalCost ≤ g.totalCost := by
  unfold solveWithLowerBounds at h
  split at h
  next hcap =>
    obtain ⟨res, hres, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f, hmatrix, hmin, _, _⟩ := solve_some_isMinCost hres
    refine ⟨restoreFlow hcap f, ?_, fun u v => Nat.le_add_right (lower u v) (f u v), ?_⟩
    · change (fun u v => lower u v + f.toFun u v) = _
      rw [hmatrix]
    · intro g hg
      have hrestore : restoreFlow hcap (subtractLower g hg) = g := by
        apply CostNetwork.Flow.ext
        funext u v
        exact Nat.add_sub_of_le (hg u v)
      rw [← hrestore, restoreFlow_totalCost, restoreFlow_totalCost]
      exact add_le_add_right (hmin (subtractLower g hg)) _
  next => cases h

private def oneArc : Fin 2 → Fin 2 → ℕ :=
  fun u v => if u = 0 ∧ v = 1 then 1 else 0

private abbrev oneArcInstance (balance : Fin 2 → ℤ) : CostFlowInstance where
  n := 2
  cap := oneArc
  cost _ _ := -1
  balance := balance

-- The required unit on the only arc meets a unit supply and a unit demand.
private example :
    (oneArcInstance (fun v => if v = 0 then 1 else -1)).solveWithLowerBounds oneArc =
      some oneArc := by
  let inst := oneArcInstance (fun v => if v = 0 then 1 else -1)
  have hfeas : ∃ f : inst.toCostNetwork.Flow, ∀ u v, oneArc u v ≤ f u v :=
    ⟨⟨oneArc, fun _ _ => le_rfl, by decide⟩, fun _ _ => le_rfl⟩
  have hsome : inst.solveWithLowerBounds oneArc ≠ none :=
    fun h => (solveWithLowerBounds_eq_none_iff inst oneArc).mp h hfeas
  change inst.solveWithLowerBounds oneArc = some oneArc
  cases h : inst.solveWithLowerBounds oneArc with
  | none => exact (hsome h).elim
  | some x =>
    obtain ⟨f, rfl, hf, _⟩ := solveWithLowerBounds_some_isMinCost h
    congr 1
    funext u v
    exact le_antisymm (f.le_cap u v) (hf u v)

-- Two units on the only arc exceed its capacity of one.
private example :
    (oneArcInstance (fun _ => 0)).solveWithLowerBounds (fun u v => 2 * oneArc u v) = none := by
  apply (solveWithLowerBounds_eq_none_iff _ _).mpr
  rintro ⟨f, hf⟩
  have h : 2 ≤ 1 := (hf 0 1).trans (f.le_cap 0 1)
  omega

-- Requiring one unit on the only arc is within capacity but violates zero balance.
private example : (oneArcInstance (fun _ => 0)).solveWithLowerBounds oneArc = none := by
  apply (solveWithLowerBounds_eq_none_iff _ _).mpr
  rintro ⟨f, hf⟩
  have hout : 1 ≤ f.toFun 0 1 := hf 0 1
  have hin : f.toFun 1 0 = 0 := Nat.eq_zero_of_le_zero (f.le_cap 1 0)
  have hb := f.balance_eq 0
  change (∑ w : Fin 2, (f.toFun 0 w : ℤ)) - (∑ u : Fin 2, (f.toFun u 0 : ℤ)) = 0 at hb
  simp only [Fin.sum_univ_two, hin, Nat.cast_zero, add_zero] at hb
  omega

-- A loop contributes to cost but cancels from the balance. With cost -1,
-- sending two units is cheaper than stopping at the lower bound of one.
private example :
    let inst : CostFlowInstance := ⟨1, fun _ _ => 2, fun _ _ => -1, fun _ => 0⟩
    inst.solveWithLowerBounds (fun _ _ => 1) = some (fun _ _ => 2) := by
  intro inst
  let full : inst.toCostNetwork.Flow := ⟨fun _ _ => 2, by decide, by decide⟩
  cases h : inst.solveWithLowerBounds (fun _ _ => 1) with
  | none => exact ((solveWithLowerBounds_eq_none_iff _ _).mp h ⟨full, by decide⟩).elim
  | some x =>
    obtain ⟨f, rfl, _, hmin⟩ := solveWithLowerBounds_some_isMinCost h
    have hcost := hmin full (by decide)
    change (∑ u : Fin 1, ∑ v : Fin 1, f.toFun u v • (-1 : ℤ)) ≤
      ∑ _ : Fin 1, ∑ _ : Fin 1, (2 : ℕ) • (-1 : ℤ) at hcost
    simp only [Fin.sum_univ_one, Int.nsmul_eq_mul, mul_neg, mul_one] at hcost
    congr 1
    funext u v
    have hcap : f.toFun 0 0 ≤ 2 := f.le_cap 0 0
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
    omega

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.CostFlowInstance
