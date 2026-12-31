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
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Logic.Equiv.Fin.Basic
meta import CslibFrontier.Algorithms.ShortestPaths.Closure
meta import CslibFrontier.Algorithms.TemporalNetworks.PreferredDurationSchedule
meta import CslibFrontier.Algorithms.TemporalNetworks.Saturation
meta import Mathlib.Data.Fintype.Basic

/-!
# Preferred durations from integer temporal constraints

This independently derived application finds a minimum-cost schedule of an integer simple
temporal network with indexed weighted duration preferences. It first closes the hard bounds
intersected with the positively weighted sides of the preferences. If successful, the schedule
read off from that closure has zero penalty. Otherwise it closes the original hard bounds and
uses `minimizePreferredDurationSchedule` from the resulting schedule. Both branches normalize the
read-off schedule to put the origin at zero.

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

-- Use two successive intersections so both sides contribute even at coincident endpoints.
private def zeroPenaltyBounds {V : Type*} [DecidableEq V] (p : DurationPreference V) :
    Option V → Option V → WithTop ℤ :=
  tightenArc (tightenArc (fun _ _ => ⊤) p.src p.dst
    (if 0 < p.aboveWeight then ↑p.target else ⊤)) p.dst p.src
    (if 0 < p.belowWeight then ↑(-p.target) else ⊤)

private def tightenForZeroPenalty {V ι : Type*} [DecidableEq V] [Fintype ι]
    (D : Option V → Option V → WithTop ℤ) (preferences : ι → DurationPreference V) :
    Option V → Option V → WithTop ℤ :=
  fun i j => min (D i j) (Finset.univ.inf fun k => zeroPenaltyBounds (preferences k) i j)

private theorem le_zeroPenaltyBounds_iff {V : Type*} [DecidableEq V]
    (p : DurationPreference V) (s : Option V → ℤ) :
    (∀ i j, ((s j - s i : ℤ) : WithTop ℤ) ≤ zeroPenaltyBounds p i j) ↔
      (0 < p.belowWeight → p.target ≤ s p.dst - s p.src) ∧
      (0 < p.aboveWeight → s p.dst - s p.src ≤ p.target) := by
  simp only [zeroPenaltyBounds, le_tightenArc_iff, le_top, implies_true, true_and]
  by_cases hb : 0 < p.belowWeight <;> by_cases ha : 0 < p.aboveWeight <;>
    simp only [hb, ha, ite_true, ite_false, le_top, WithTop.coe_le_coe, true_implies,
      false_implies, and_true, true_and]
  · rw [and_comm, ← neg_sub, neg_le_neg_iff]
  · rw [← neg_sub, neg_le_neg_iff]

private theorem isFeasiblePotential_tightenForZeroPenalty_iff {V ι : Type*}
    [DecidableEq V] [Fintype ι] (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) (s : Option V → ℤ) :
    (distanceGraph (tightenForZeroPenalty D preferences)).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧
      preferredDurationCost preferences s = 0 := by
  rw [isFeasiblePotential_distanceGraph_iff, isFeasiblePotential_distanceGraph_iff]
  simp only [Cslib.ForMathlib.WithTop.coe_le_coe_add_iff, tightenForZeroPenalty, le_min_iff,
    Finset.le_inf_iff, Finset.mem_univ, true_implies, forall_and]
  rw [preferredDurationCost_eq_zero_iff]
  exact and_congr Iff.rfl ⟨
    fun h k => (le_zeroPenaltyBounds_iff (preferences k) s).mp (fun i j => h i j k),
    fun h i j k => (le_zeroPenaltyBounds_iff (preferences k) s).mpr (h k) i j⟩

private def originZeroSchedule {V : Type*} [Fintype (Option V)]
    (closed : Option V → Option V → WithTop ℤ) : Option V → ℤ :=
  let s := schedule closed
  fun v => s v + -s none

private theorem isFeasiblePotential_originZeroSchedule {V : Type*} [Fintype (Option V)]
    {D closed : Option V → Option V → WithTop ℤ} {ks : List (Option V)}
    (hall : ∀ v, v ∈ ks) (hclose : close D ks = .inr closed) :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (originZeroSchedule closed) :=
  (ArcGraph.isFeasiblePotential_add_const_iff (-(schedule closed) none)).mpr
    (isFeasiblePotential_schedule hall hclose)

/-- Find an origin-zero schedule of minimum total weighted deviation for an integer STN.
An entry `D i j` bounds the difference from `i` to `j` above, with `⊤` for an absent bound.
If the positively weighted sides of all preferences are feasible together with the hard bounds,
return a zero-cost schedule directly from their closure.
Return `none` exactly when the hard bounds have no feasible schedule. -/
@[nospecialize]
def minimizePreferredDurationFromConstraints {V ι : Type*} [Fintype ι] {n : ℕ}
    (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
    (preferences : ι → DurationPreference V) : Option (Option V → ℤ) :=
  let index := preferredTimePointIndex e
  let : DecidableEq V := e.decidableEq
  let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) index.symm
  match close (tightenForZeroPenalty D preferences) (listAll index) with
  | .inr closed => some (originZeroSchedule closed)
  | .inl _ =>
    match close D (listAll index) with
    | .inl _ => none
    | .inr closed => minimizePreferredDurationSchedule e D preferences (originZeroSchedule closed)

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
  let index := preferredTimePointIndex e
  let : DecidableEq V := e.decidableEq
  let : Fintype (Option V) := Fintype.ofEquiv (Fin (n + 1)) index.symm
  unfold minimizePreferredDurationFromConstraints
  dsimp only
  have hall := mem_listAll index
  cases hzeroClose : close (tightenForZeroPenalty D preferences) (listAll index) with
  | inr closed =>
    have ⟨hfeasible, hcost⟩ :=
      (isFeasiblePotential_tightenForZeroPenalty_iff D preferences _).mp
        (isFeasiblePotential_originZeroSchedule hall hzeroClose)
    exact ⟨add_neg_cancel _, hfeasible, fun u _ _ =>
      hcost ▸ preferredDurationCost_nonneg preferences u⟩
  | inl k =>
    cases hclose : close D (listAll index) with
    | inl j =>
      intro hfeasible
      obtain ⟨closed, hclosed⟩ :=
        (exists_isFeasiblePotential_iff_close_eq_inr hall).mp hfeasible
      rw [hclose] at hclosed
      contradiction
    | inr closed =>
      have hzero : originZeroSchedule closed none = 0 := add_neg_cancel _
      obtain ⟨t, ht, horigin, hfeasible, hmin⟩ := minimizePreferredDurationSchedule_spec e D
        preferences (originZeroSchedule closed) (isFeasiblePotential_originZeroSchedule hall hclose)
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

private def oneSidedPreference : Fin 1 → DurationPreference (Fin 2) :=
  fun _ => ⟨none, some 0, 3, 2, 0⟩

private example : (close (tightenForZeroPenalty durationWindow oneSidedPreference)
    (listAll (preferredTimePointIndex (Equiv.refl (Fin 2))))).isRight = true := by decide

-- The first event is delayed to three at zero cost, with the second event disconnected.
/-- info: some (0, 3, 0) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow oneSidedPreference).map
    (fun t => (t none, t (some 0), preferredDurationCost oneSidedPreference t))

-- The hard window is feasible, but the preferences ask for time at least four and at most two.
private def incompatiblePreferences : Fin 2 → DurationPreference (Fin 2) :=
  ![⟨none, some 0, 4, 2, 0⟩, ⟨none, some 0, 2, 0, 1⟩]

private example : (close (tightenForZeroPenalty durationWindow incompatiblePreferences)
    (listAll (preferredTimePointIndex (Equiv.refl (Fin 2))))).isRight = false := by decide

/-- info: some (0, 4, 2) -/
#guard_msgs in
#eval (minimizePreferredDurationFromConstraints (Equiv.refl (Fin 2))
    durationWindow incompatiblePreferences).map
    (fun t => (t none, t (some 0), preferredDurationCost incompatiblePreferences t))

-- Repeated endpoints keep the strongest bound, and the uncharged preference adds no entry.
private example :
    let preferences : Fin 3 → DurationPreference (Fin 2) :=
      ![⟨none, some 0, 3, 2, 0⟩, ⟨none, some 0, 1, 1, 0⟩, ⟨none, some 1, -9, 0, 0⟩]
    let tightened := tightenForZeroPenalty (fun _ _ => ⊤) preferences
    tightened (some 0) none = (-3 : ℤ) ∧ tightened none (some 0) = ⊤ ∧
      tightened none (some 1) = ⊤ ∧ tightened (some 1) none = ⊤ := by
  decide

-- The reversed lower bound wins at positive targets, and the upper bound wins at negative ones.
private example :
    let preferences : Fin 2 → DurationPreference (Fin 2) :=
      ![⟨some 0, some 0, 2, 1, 1⟩, ⟨some 1, some 1, -3, 1, 1⟩]
    let tightened := tightenForZeroPenalty (fun _ _ => ⊤) preferences
    tightened (some 0) (some 0) = (-2 : ℤ) ∧ tightened (some 1) (some 1) = (-3 : ℤ) := by
  decide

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
