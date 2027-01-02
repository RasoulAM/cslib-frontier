/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
import CslibFrontier.Foundations.Analysis.Convex.IntegerLocalOptimality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option
meta import Mathlib.Tactic.Linarith

/-!
# Local optimality for anchored integer temporal schedules

## Main results

* `differenceCost_le_on_anchor_iff_unit_moves` characterizes optimality for a feasible schedule
  anchored at `none` by unit moves on subsets of the free events.

## References

[Murota, *Discrete Convex Analysis*][Murota2003], §7.5, Theorem 7.14(2), p. 185.
The zero-increment L-convex cost on `Option V` is the lift of its slice at reference time zero,
as in §7.1, equation (7.2). The lifted objective is `differenceCost`: real duration penalties
sum on the feasible domain, and a hard-bound violation gives `⊤`. Subtracting the reference
time from every coordinate sends any schedule to the slice with the same cost.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

open Classical in
/-- A feasible schedule with reference time zero minimizes the difference cost on the anchored
slice if and only if raising or lowering any subset of free events by one cannot improve it.
Infeasible moves satisfy the inequality automatically because their cost is `⊤`. -/
theorem differenceCost_le_on_anchor_iff_unit_moves
    {V ι : Type*} [Finite V] [Fintype ι]
    (D : Option V → Option V → WithTop ℤ) (src dst : ι → Option V) (penalty : ι → ℤ → ℝ)
    {s : Option V → ℤ} (hanchor : s none = 0)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    (∀ t : Option V → ℤ, t none = 0 →
      differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t) ↔
    ∀ S : Set (Option V), none ∉ S →
      (differenceCost D src dst penalty s ≤
        differenceCost D src dst penalty (fun v => s v + (if v ∈ S then 1 else 0))) ∧
      (differenceCost D src dst penalty s ≤
        differenceCost D src dst penalty (fun v => s v - (if v ∈ S then 1 else 0))) := by
  refine ⟨fun h S hS => ⟨h _ (by simp [hS, hanchor]), h _ (by simp [hS, hanchor])⟩, ?_⟩
  intro h t ht
  obtain ⟨_, hsub, hshift⟩ := differenceCost_lConvex D src dst penalty ⟨s, hs⟩ hpenalty
  have hfinite : differenceCost D src dst penalty s ≠ ⊤ := by
    rw [differenceCost_of_feasible src dst penalty hs]
    exact WithTop.coe_ne_top
  refine (Cslib.ForMathlib.le_cost_on_anchor_iff_unit_moves hsub hshift hfinite).2
    (fun u hu hunit => ?_) t (ht.trans hanchor.symm)
  rcases hunit with ⟨hle, hgap⟩ | ⟨hle, hgap⟩
  · let S : Set (Option V) := {v | s v < u v}
    have hS : none ∉ S := by simp [S, hu]
    have hmove : (fun v => s v + @ite ℤ (v ∈ S) (Classical.propDecidable _) 1 0) = u := by
      funext v
      have hv₀ : s v ≤ u v := hle v
      have hv₁ := hgap v
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]
        change s v < u v at hv
        omega
      · rw [ite_eq_right hv]
        change ¬ (s v < u v) at hv
        omega
    rw [← hmove]
    exact (h S hS).1
  · let S : Set (Option V) := {v | u v < s v}
    have hS : none ∉ S := by simp [S, hu]
    have hmove : (fun v => s v - @ite ℤ (v ∈ S) (Classical.propDecidable _) 1 0) = u := by
      funext v
      have hv₀ : u v ≤ s v := hle v
      have hv₁ := hgap v
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]
        change u v < s v at hv
        omega
      · rw [ite_eq_right hv]
        change ¬ (u v < s v) at hv
        omega
    rw [← hmove]
    exact (h S hS).2

section TiedUnitMoves

private def tiedBounds : Option Bool → Option Bool → WithTop ℤ
  | some false, some true | some true, some false => (0 : ℤ)
  | _, _ => ⊤

private def tiedSchedule (z : ℤ) : Option Bool → ℤ
  | none => 0
  | some _ => z

private theorem tiedSchedule_feasible (z : ℤ) :
    (distanceGraph tiedBounds).IsFeasiblePotential (fun _ => True) (tiedSchedule z) := by
  rw [isFeasiblePotential_distanceGraph_iff]
  rintro (_ | (_ | _)) (_ | (_ | _)) <;>
    norm_num [tiedBounds, tiedSchedule, ← WithTop.coe_add]

private theorem tied_eq {s : Option Bool → ℤ}
    (hs : (distanceGraph tiedBounds).IsFeasiblePotential (fun _ => True) s) :
    s (some false) = s (some true) := by
  have h := isFeasiblePotential_distanceGraph_iff.mp hs
  have h₀ := h (some true) (some false)
  have h₁ := h (some false) (some true)
  change (↑(s (some false)) : WithTop ℤ) ≤ ↑(s (some true)) + ↑(0 : ℤ) at h₀
  change (↑(s (some true)) : WithTop ℤ) ≤ ↑(s (some false)) + ↑(0 : ℤ) at h₁
  simp only [← WithTop.coe_add, add_zero, WithTop.coe_le_coe] at h₀ h₁
  exact le_antisymm h₀ h₁

private def preferredTime (z : ℤ) : ℝ := ((z : ℝ) - 1)^2

private theorem preferredTime_slope :
    Monotone fun z => preferredTime (z + 1) - preferredTime z := by
  intro a b hab
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  simp only [preferredTime, Int.cast_add, Int.cast_one]
  nlinarith

private noncomputable def tiedCost : (Option Bool → ℤ) → WithTop ℝ :=
  differenceCost tiedBounds (fun _ : Unit => none) (fun _ => some false) (fun _ => preferredTime)

private theorem tiedCost_schedule (z : ℤ) : tiedCost (tiedSchedule z) = ↑(preferredTime z) := by
  rw [tiedCost, differenceCost_of_feasible _ _ _ (tiedSchedule_feasible z)]
  simp [tiedSchedule]

-- Equality ties the free events. Both singleton signs pass, but the joint upward move improves.
open Classical in
private example :
    (Monotone fun z => preferredTime (z + 1) - preferredTime z) ∧
    (∀ b : Bool, ∀ d : ℤ, d = 1 ∨ d = -1 →
      tiedCost (tiedSchedule 0) ≤ tiedCost (fun v => if v = some b then d else 0)) ∧
      tiedCost (tiedSchedule 1) < tiedCost (tiedSchedule 0) ∧
      tiedCost (tiedSchedule 0) ≤ tiedCost (tiedSchedule (-1)) ∧
      tiedCost (tiedSchedule 1) < tiedCost (tiedSchedule 2) := by
  refine ⟨preferredTime_slope, fun b d hd => ?_, ?_, ?_, ?_⟩
  · have hi : ¬ (distanceGraph tiedBounds).IsFeasiblePotential (fun _ => True)
        (fun v => if v = some b then d else 0) := by
      intro h
      have he := tied_eq h
      cases b <;> simp at he <;> omega
    rw [tiedCost, differenceCost_of_not_feasible _ _ _ hi]
    exact le_top
  · norm_num [tiedCost_schedule, preferredTime]
  · norm_num [tiedCost_schedule, preferredTime]
  · norm_num [tiedCost_schedule, preferredTime]

end TiedUnitMoves

section EmptyFreeEvents

-- With only the reference event, both local signs leave the incumbent fixed.
open Classical in
private example {ι : Type*} [Fintype ι]
    (D : Option Empty → Option Empty → WithTop ℤ) (src dst : ι → Option Empty)
    (penalty : ι → ℤ → ℝ) {s : Option Empty → ℤ} (ha : s none = 0)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hp : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) :
    ∀ t : Option Empty → ℤ, t none = 0 →
      differenceCost D src dst penalty s ≤ differenceCost D src dst penalty t := by
  apply (differenceCost_le_on_anchor_iff_unit_moves D src dst penalty ha hs hp).2
  intro S hS
  have hEmpty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v =>
    match v with
    | none => hS
    | some v => v.elim
  simp [hEmpty]

end EmptyFreeEvents

end Cslib.Algorithms.TemporalNetworks
