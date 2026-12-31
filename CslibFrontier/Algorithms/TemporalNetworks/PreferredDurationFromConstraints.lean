/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.PreferredDurationSchedule
import CslibFrontier.Algorithms.TemporalNetworks.Saturation
import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import Mathlib.Logic.Equiv.Fin.Basic
meta import CslibFrontier.Algorithms.ShortestPaths.Closure
meta import CslibFrontier.Algorithms.TemporalNetworks.PreferredDurationSchedule
meta import CslibFrontier.Algorithms.TemporalNetworks.Saturation
meta import Mathlib.Data.Fintype.Basic

/-!
# Preferred durations from integer temporal constraints

This independently derived application finds a minimum-cost schedule of an integer simple
temporal network with indexed weighted duration preferences. It closes the hard constraints,
shifts the schedule read off from the closure to put the origin at zero, and uses
`minimizePreferredDurationSchedule` with the original hard bounds.

## Main definitions

* `minimizePreferredDurationFromConstraints`: solve from a matrix of hard bounds and indexed
  preferences, with `none` as the origin time point.

## Main results

* `minimizePreferredDurationFromConstraints_spec`: failure certifies inconsistency, and success
  gives an origin-zero global minimizer among all feasible origin-zero schedules.

## References

* `SimpleTemporalNetwork` for path consistency and schedule read-off, following
  [DechterMeiriPearl1991].
* `PreferredDurationSchedule` for the weighted deviation objective and signed cut descent.
-/

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

public section

private def preferredTimePointIndex {V : Type*} {n : ℕ} (e : V ≃ Fin n) :
    Option V ≃ Fin (n + 1) :=
  e.optionCongr.trans (finSuccEquiv n).symm

/-- Find an origin-zero schedule of minimum total weighted deviation for an integer STN.
An entry `D i j` bounds the difference from `i` to `j` above, with `⊤` for an absent bound.
Return `none` exactly when the hard bounds have no feasible schedule. -/
@[nospecialize]
def minimizePreferredDurationFromConstraints {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) : Option (Option V → ℤ) :=
  let index := preferredTimePointIndex e
  match close D (listAll index) with
  | .inl _ => none
  | .inr closed =>
    let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) index.symm
    let s := schedule closed
    minimizePreferredDurationSchedule e D preferences (fun v => s v + -s none)

/-- The solver fails exactly when the hard bounds are inconsistent. Its successful result is
feasible, has origin zero, and minimizes the total weighted deviation over all feasible schedules
with origin zero. -/
theorem minimizePreferredDurationFromConstraints_spec {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) :
    match minimizePreferredDurationFromConstraints e D preferences with
    | none => ¬ ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s
    | some t => t none = 0 ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      ∀ u, u none = 0 → (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
        preferredDurationCost preferences t ≤ preferredDurationCost preferences u := by
  unfold minimizePreferredDurationFromConstraints
  dsimp only
  have hall := mem_listAll (preferredTimePointIndex e)
  cases hclose : close D (listAll (preferredTimePointIndex e)) with
  | inl k =>
    intro hfeasible
    obtain ⟨closed, hclosed⟩ :=
      (exists_isFeasiblePotential_iff_close_eq_inr hall).mp hfeasible
    rw [hclose] at hclosed
    contradiction
  | inr closed =>
    let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) (preferredTimePointIndex e).symm
    let s := schedule closed
    let start := fun v => s v + -s none
    have hstart : (distanceGraph D).IsFeasiblePotential (fun _ => True) start :=
      (ArcGraph.isFeasiblePotential_add_const_iff (-s none)).mpr
        (isFeasiblePotential_schedule hall hclose)
    have hzero : start none = 0 := add_neg_cancel _
    obtain ⟨t, ht, horigin, hfeasible, hmin⟩ :=
      minimizePreferredDurationSchedule_spec e D preferences start hstart
    dsimp only
    rw [ht]
    exact ⟨horigin.trans hzero, hfeasible, fun u hu => hmin u (hu.trans hzero.symm)⟩

end

section Examples

-- The first event must lie in [2, 4]. The second event is disconnected.
private def durationWindow : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some 0 => 4
  | some 0, none => (-2 : ℤ)
  | _, _ => ⊤

private def laterPreference : Fin 1 → DurationPreference (Fin 2) :=
  fun _ => ⟨none, some 0, 5, 2, 1⟩

-- All-zero times violate the lower bound.
private example : ¬ (distanceGraph durationWindow).IsFeasiblePotential (fun _ => True)
    (fun _ => 0) := by
  intro h
  have hbound := isFeasiblePotential_distanceGraph_iff.mp h (some 0) none
  exact (by decide : ¬ ((0 : WithTop ℤ) ≤ (0 : ℤ) + durationWindow (some 0) none)) hbound

-- The closest feasible time to five is four, with two units of penalty.
/-- info: some (0, 4, 2) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow laterPreference).map
    (fun t => (t none, t (some 0), preferredDurationCost laterPreference t))

-- Changing the upper bound to one makes the two bounds inconsistent.
private def inconsistentWindow : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some 0 => 1
  | i, j => durationWindow i j

private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    inconsistentWindow laterPreference).isNone = true := by decide

-- The origin is still a pivot when there are no events or preferences.
private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 0)) (fun _ _ => ⊤)
    (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))).map (fun t => t none) = some 0 := by
  have hspec := minimizePreferredDurationFromConstraints_spec (Equiv.refl (Fin 0))
    (fun _ _ => ⊤) (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))
  split at hspec <;> rename_i hresult
  · exact (hspec ⟨fun _ => 0, isFeasiblePotential_distanceGraph_iff.mpr (by simp)⟩).elim
  · rw [hresult]
    exact congrArg some hspec.1

private example : (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 0)) (fun _ _ => -1)
    (Fin.elim0 : Fin 0 → DurationPreference (Fin 0))).isNone = true := by decide

end Examples

end Cslib.Algorithms.TemporalNetworks
