/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCutAdapter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Minimum weighted deviations in integer temporal schedules

A preference charges separate per-unit weights below and above a target duration. A
preference whose source is the origin charges deviations from a preferred event time
relative to that origin. Preferences are indexed independently, so parallel preferences
contribute separately.

From a feasible start, `minimizePreferredDurationSchedule_spec` proves that the executable
solver returns a feasible global minimizer with the starting origin value. The feasible slice
may be unbounded. This independently derived application uses the signed cut descent formalized
in `DifferenceCostCutAdapter` (cslib-frontier #24994).

`preferredDurationCost_nonneg` and `preferredDurationCost_eq_zero_iff` characterize
the lower bound on the objective and when it is attained.
-/

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

public section

/-- A weighted preference for the schedule difference from `src` to `dst`. -/
structure DurationPreference (V : Type*) where
  /-- The starting time point, with `none` denoting the origin. -/
  src : Option V
  /-- The ending time point, with `none` denoting the origin. -/
  dst : Option V
  /-- The preferred value of the ending time minus the starting time. -/
  target : ℤ
  /-- The cost per unit of shortfall from the target. -/
  belowWeight : ℕ
  /-- The cost per unit of excess over the target. -/
  aboveWeight : ℕ

/-- The asymmetric weighted deviation of a duration from its target. -/
@[expose] def DurationPreference.penalty {V : Type*} (p : DurationPreference V) (z : ℤ) : ℤ :=
  (p.belowWeight : ℤ) * max 0 (p.target - z) + (p.aboveWeight : ℤ) * max 0 (z - p.target)

private theorem DurationPreference.penalty_nonneg {V : Type*} (p : DurationPreference V) (z : ℤ) :
    0 ≤ p.penalty z :=
  add_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _))
    (mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _))

private theorem DurationPreference.penalty_eq_zero_iff {V : Type*}
    (p : DurationPreference V) (z : ℤ) :
    p.penalty z = 0 ↔ (0 < p.belowWeight → p.target ≤ z) ∧
      (0 < p.aboveWeight → z ≤ p.target) := by
  rw [penalty, add_eq_zero_iff_of_nonneg_left
    (mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _))
    (mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _))]
  simp only [mul_eq_zero, Int.natCast_eq_zero, max_eq_left_iff]
  omega

private theorem DurationPreference.penalty_slope {V : Type*} (p : DurationPreference V) (z : ℤ) :
    p.penalty (z + 1) - p.penalty z =
      if z < p.target then -(p.belowWeight : ℤ) else (p.aboveWeight : ℤ) := by
  split_ifs with h
  · simp only [penalty,
      max_eq_right (show 0 ≤ p.target - (z + 1) by omega),
      max_eq_right (show 0 ≤ p.target - z by omega),
      max_eq_left (show z + 1 - p.target ≤ 0 by omega),
      max_eq_left (show z - p.target ≤ 0 by omega)]
    ring
  · simp only [penalty,
      max_eq_left (show p.target - (z + 1) ≤ 0 by omega),
      max_eq_left (show p.target - z ≤ 0 by omega),
      max_eq_right (show 0 ≤ z + 1 - p.target by omega),
      max_eq_right (show 0 ≤ z - p.target by omega)]
    ring

private theorem DurationPreference.monotone_penalty_slope {V : Type*} (p : DurationPreference V) :
    Monotone fun z => p.penalty (z + 1) - p.penalty z := by
  intro x y hxy
  simp only [p.penalty_slope]
  split <;> split
  · exact le_rfl
  · exact (neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  · omega
  · exact le_rfl

/-- The integer difference cost of all the schedule's indexed preferences. -/
@[expose] def preferredDurationCost {V ι : Type*} [Fintype ι]
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) : ℤ :=
  integerDifferenceCost (fun i => (preferences i).src) (fun i => (preferences i).dst)
    (fun i => (preferences i).penalty) s

/-- The total weighted deviation of any schedule is nonnegative. -/
theorem preferredDurationCost_nonneg {V ι : Type*} [Fintype ι]
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) :
    0 ≤ preferredDurationCost preferences s :=
  Finset.sum_nonneg fun i _ => (preferences i).penalty_nonneg _

/-- Zero total deviation means that each positively weighted side of every preference holds. -/
theorem preferredDurationCost_eq_zero_iff {V ι : Type*} [Fintype ι]
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) :
    preferredDurationCost preferences s = 0 ↔
      ∀ i, let p := preferences i
        (0 < p.belowWeight → p.target ≤ s p.dst - s p.src) ∧
        (0 < p.aboveWeight → s p.dst - s p.src ≤ p.target) := by
  simp only [preferredDurationCost, integerDifferenceCost,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (preferences i).penalty_nonneg _),
    Finset.mem_univ, true_implies, DurationPreference.penalty_eq_zero_iff]

/-- Minimize the total weighted deviation by signed cut descent from a starting schedule. -/
@[nospecialize]
def minimizePreferredDurationSchedule {V ι : Type*} [Fintype ι] {n : ℕ} (e : V ≃ Fin n)
    (D : Option V → Option V → WithTop ℤ) (preferences : ι → DurationPreference V)
    (start : Option V → ℤ) : Option (Option V → ℤ) :=
  minimizeDifferenceCostByCuts e D (fun i => (preferences i).src)
    (fun i => (preferences i).dst) (fun i => (preferences i).penalty) 0 start

/-- From a feasible start, the solver returns a feasible schedule of minimum total weighted
deviation among feasible schedules with the starting origin value. -/
theorem minimizePreferredDurationSchedule_spec {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n)
    (D : Option V → Option V → WithTop ℤ) (preferences : ι → DurationPreference V)
    (start : Option V → ℤ)
    (hstart : (distanceGraph D).IsFeasiblePotential (fun _ => True) start) :
    ∃ t, minimizePreferredDurationSchedule e D preferences start = some t ∧
      t none = start none ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      ∀ u, u none = start none → (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
        preferredDurationCost preferences t ≤ preferredDurationCost preferences u :=
  minimizeDifferenceCostByCuts_spec e D (fun i => (preferences i).src)
    (fun i => (preferences i).dst) (fun i => (preferences i).penalty) start 0 hstart
    (fun i => (preferences i).monotone_penalty_slope)
    (fun s _ _ => preferredDurationCost_nonneg preferences s)

end

section Examples

/-- The only hard bound caps the duration from event zero to event one at two. -/
private def cappedDuration : Option (Fin 2) → Option (Fin 2) → WithTop ℤ :=
  fun i j => if i = some 0 ∧ j = some 1 then (2 : ℤ) else ⊤

/-- The first event prefers time one relative to the origin, and the duration has
two parallel preferences for lengths three and four. -/
private def cappedPreferences : Fin 3 → DurationPreference (Fin 2) :=
  ![⟨none, some 0, 1, 1, 4⟩, ⟨some 0, some 1, 3, 2, 5⟩, ⟨some 0, some 1, 4, 1, 0⟩]

private theorem cappedDuration_feasible (s : Option (Fin 2) → ℤ)
    (h : s (some 1) ≤ s (some 0) + 2) :
    (distanceGraph cappedDuration).IsFeasiblePotential (fun _ => True) s := by
  apply isFeasiblePotential_distanceGraph_iff.mpr
  intro i j
  unfold cappedDuration
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩
    exact_mod_cast h
  · simp

-- Both duration targets are unattainable. The optimal cost is four, attained at duration two.
private example : ∃ t, minimizePreferredDurationSchedule (Equiv.refl (Fin 2)) cappedDuration
    cappedPreferences (fun _ => 7) = some t ∧
    t none = 7 ∧ preferredDurationCost cappedPreferences t = 4 := by
  let witness : Option (Fin 2) → ℤ := fun
    | none => 7
    | some i => if i = 0 then 8 else 10
  obtain ⟨t, ht, horigin, hfeasible, hbest⟩ :=
    minimizePreferredDurationSchedule_spec (Equiv.refl (Fin 2)) cappedDuration
      cappedPreferences (fun _ => 7) (cappedDuration_feasible _ (by decide))
  refine ⟨t, ht, horigin, le_antisymm ?_ ?_⟩
  · have hw := hbest witness rfl (cappedDuration_feasible witness (by decide))
    have hcost : preferredDurationCost cappedPreferences witness = 4 := by decide
    exact hw.trans_eq hcost
  · have hcap := isFeasiblePotential_distanceGraph_iff.mp hfeasible (some 0) (some 1)
    have hduration : t (some 1) ≤ t (some 0) + 2 := by
      exact_mod_cast (show (↑(t (some 1)) : WithTop ℤ) ≤ ↑(t (some 0) + 2) from
        by simpa [cappedDuration] using hcap)
    have htime := (cappedPreferences 0).penalty_nonneg (t (some 0) - t none)
    rw [preferredDurationCost, integerDifferenceCost, Fin.sum_univ_three]
    let duration := t (some 1) - t (some 0)
    have hle : duration ≤ 2 := by dsimp [duration]; omega
    change 4 ≤ (cappedPreferences 0).penalty (t (some 0) - t none) +
      (2 * max 0 (3 - duration) + 5 * max 0 (duration - 3)) +
      (1 * max 0 (4 - duration) + 0 * max 0 (duration - 4))
    rw [max_eq_right (show 0 ≤ 3 - duration by omega),
      max_eq_right (show 0 ≤ 4 - duration by omega),
      max_eq_left (show duration - 3 ≤ 0 by omega)]
    omega

-- At elapsed time two, the first preference has an uncharged excess of one and the
-- second has an uncharged shortfall of one.
private example :
    let oneSidedPreferences : Fin 2 → DurationPreference (Fin 1) :=
      ![⟨none, some 0, 1, 2, 0⟩, ⟨none, some 0, 3, 0, 3⟩]
    let elapsedTwo : Option (Fin 1) → ℤ := fun
      | none => 7
      | some _ => 9
    preferredDurationCost oneSidedPreferences elapsedTwo = 0 ∧
      ∃ t, minimizePreferredDurationSchedule (Equiv.refl (Fin 1)) (fun _ _ => ⊤)
        oneSidedPreferences elapsedTwo = some t ∧
        t none = 7 ∧ preferredDurationCost oneSidedPreferences t = 0 := by
  intro preferences start
  have hcost : preferredDurationCost preferences start = 0 := by decide
  have hstart : (distanceGraph (fun _ _ => (⊤ : WithTop ℤ))).IsFeasiblePotential
      (fun _ => True) start :=
    isFeasiblePotential_distanceGraph_iff.mpr (by simp)
  obtain ⟨t, ht, horigin, _, hbest⟩ :=
    minimizePreferredDurationSchedule_spec (Equiv.refl (Fin 1)) (fun _ _ => ⊤)
      preferences start hstart
  exact ⟨hcost, t, ht, horigin, le_antisymm ((hbest start rfl hstart).trans_eq hcost)
    (preferredDurationCost_nonneg preferences t)⟩

-- A preference from an event to itself charges two for its fixed one-unit shortfall.
private example :
    let loopPreference : Fin 1 → DurationPreference (Fin 1) :=
      fun _ => ⟨some 0, some 0, 1, 2, 1⟩
    ∃ t, minimizePreferredDurationSchedule (Equiv.refl (Fin 1)) (fun _ _ => ⊤)
      loopPreference (fun _ => 7) = some t ∧
      t none = 7 ∧ preferredDurationCost loopPreference t = 2 := by
  intro loopPreference
  obtain ⟨t, ht, horigin, _, _⟩ :=
    minimizePreferredDurationSchedule_spec (Equiv.refl (Fin 1)) (fun _ _ => ⊤)
      loopPreference (fun _ => 7) (isFeasiblePotential_distanceGraph_iff.mpr (by simp))
  refine ⟨t, ht, horigin, ?_⟩
  rw [preferredDurationCost, integerDifferenceCost, Fin.sum_univ_one]
  change (loopPreference 0).penalty (t (some 0) - t (some 0)) = 2
  rw [sub_self]
  decide

-- Empty preferences and an empty set of events preserve the nonzero origin.
private example : minimizePreferredDurationSchedule (Equiv.refl (Fin 0)) (fun _ _ => ⊤)
    (Fin.elim0 : Fin 0 → DurationPreference (Fin 0)) (fun _ => 7) = some (fun _ => 7) := by
  obtain ⟨t, ht, horigin, _, _⟩ :=
    minimizePreferredDurationSchedule_spec (Equiv.refl (Fin 0)) (fun _ _ => ⊤)
      (Fin.elim0 : Fin 0 → DurationPreference (Fin 0)) (fun _ => 7)
      (isFeasiblePotential_distanceGraph_iff.mpr (by simp))
  rw [ht]
  congr 1
  funext i
  cases i with
  | none => exact horigin
  | some i => exact i.elim0

end Examples

end Cslib.Algorithms.TemporalNetworks
