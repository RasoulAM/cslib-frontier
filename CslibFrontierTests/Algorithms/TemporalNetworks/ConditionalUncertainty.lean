/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
meta import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCutAdapter
meta import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCutAdapter
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostDescent
meta import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostDescent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Temporal network regression tests

Compiled `#guard` checks exercising `CSTNU.isControllable` and `CSTNU.isControllableDirect` on:

* well-formed controllable and uncontrollable networks (`some true` and `some false`, plus
  agreement with `CSTNU.isControllableDirect`);
* all five isolated `CSTNU.WellFormed` failure modes (`0 = lower < upper`, `upper < lower`,
  duplicate `obs`, duplicate `tgt`, and `obs p = tgt k`), each returning `none`.

Theorem-level boundary witnesses (including the constructive `0 = lower` strategy, vacuous
`upper < lower` controllability, and the `g = 0` scaling counterexample) live beside the checker
as `private example`s in `ConditionalUncertainty.Checker`.

The signed cut step checks a coupled upward move that preserves the origin and rules out
both singleton moves, a cheaper disconnected downward move, an improving tie resolved upward,
a stop with no free events, and a stop despite a feasible improvement when adjacent curvature fails.
Cut descent is exercised on an unbounded slice with coupled events and on an empty event
set. The coupled check compares with bounded enumeration and exercises fuel exhaustion.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty

open Cslib.Algorithms.TemporalNetworks

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and deadline
`t(1) ≤ t(0) + 2` (`isControllable = some true`). -/
def deadlineControllable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((2 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 2-vertex, 0-proposition, 1-link network with link duration `[1, 2]` and impossible
deadline `t(1) ≤ t(0) + 1` (`isControllable = some false`). -/
def deadlineUncontrollable : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con x y _ := if x = 0 ∧ y = 1 then ((1 : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- Well-formed 3-vertex, 1-proposition, 1-link network with proposition `0` observed at `0` and
branching constraint on vertex `2`. -/
def condControllable : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if x = 1 ∧ y = 2 ∧ l 0 = some true then (0 : WithTop ℤ)
    else if x = 0 ∧ y = 2 ∧ l 0 = some false then (0 : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

/-- 5-vertex, 0-proposition, 2-link network over `ℤ` with non-empty `[0, 1]` duration intervals
(`0 = lower < upper`, injective `obs`, injective `tgt`, `obs_ne_tgt`) violating `0 < lower`. -/
def overlapZ : CSTNU (Fin 5) (Fin 0) (Fin 2) ℤ where
  zero := 4
  obs := Fin.elim0
  con x y _ :=
    if x = 2 ∧ y = 0 then (-1 : ℤ)
    else if x = 3 ∧ y = 2 then (1 : ℤ)
    else ⊤
  act := ![1, 0]
  tgt := ![2, 3]
  lower := ![0, 0]
  upper := ![1, 1]

/-- 2-vertex, 0-proposition, 1-link network with inverted bounds `lower = 3 > 1 = upper`. -/
def invertedLinkCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 1) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![3]
  upper := ![1]

/-- Ill-formed network where two distinct propositions share observation vertex `1`. -/
def dupObsCSTNU : CSTNU (Fin 2) (Fin 2) (Fin 0) ℤ where
  zero := 0
  obs := ![1, 1]
  con _ _ _ := ⊤
  act := Fin.elim0
  tgt := Fin.elim0
  lower := Fin.elim0
  upper := Fin.elim0

/-- Ill-formed network where two distinct contingent links share target vertex `1`. -/
def dupTgtCSTNU : CSTNU (Fin 2) (Fin 0) (Fin 2) ℤ where
  zero := 0
  obs := Fin.elim0
  con _ _ _ := ⊤
  act := ![0, 0]
  tgt := ![1, 1]
  lower := ![1, 1]
  upper := ![2, 2]

/-- Ill-formed network where proposition `0` is observed at contingent target vertex `1`. -/
def obsEqTgtCSTNU : CSTNU (Fin 2) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![1]
  con _ _ _ := ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![2]

#guard deadlineControllable.isControllable == some true
#guard deadlineControllable.isControllableDirect == true
#guard deadlineUncontrollable.isControllable == some false
#guard deadlineUncontrollable.isControllableDirect == false
#guard condControllable.isControllable == some true

#guard overlapZ.isControllable == none
#guard invertedLinkCSTNU.isControllable == none
#guard dupObsCSTNU.isControllable == none
#guard dupTgtCSTNU.isControllable == none
#guard obsEqTgtCSTNU.isControllable == none

/-! ## Signed difference-cost cut regressions -/

open Cslib.Algorithms.ShortestPaths

private def coupledBounds (u v : Option (Fin 2)) : WithTop ℤ :=
  if u.isSome && v.isSome then 0 else ⊤

-- The tight bounds couple the events. Both must rise together, with the origin at seven.
private def coupledUpwardCheck : Bool :=
  let src : Unit → Option (Fin 2) := fun _ => none
  let dst : Unit → Option (Fin 2) := fun _ => some 0
  (differenceCostCutStep (Equiv.refl _) coupledBounds src dst (fun _ z => -z) (fun _ => 7)).map
    (fun t => (t none, t (some 0), t (some 1))) == some (7, 8, 8)

/-- info: true -/
#guard_msgs in
#eval coupledUpwardCheck

private example : ∀ v, ¬ (distanceGraph coupledBounds).IsFeasiblePotential (fun _ => True)
    (anchoredScheduleMove (fun w => w == v) 1 (fun _ => 7)) := by
  intro v hf
  have hv := Fin.forall_fin_two (p := fun k => k = 0 ∨ k = 1) |>.mpr ⟨Or.inl rfl, Or.inr rfl⟩ v
  rcases hv with rfl | rfl
  · exact (by decide : ¬ _) (isFeasiblePotential_distanceGraph_iff.mp hf (some 1) (some 0))
  · exact (by decide : ¬ _) (isFeasiblePotential_distanceGraph_iff.mp hf (some 0) (some 1))

private def coupledSchedule (anchor time : ℤ) : Option (Fin 2) → ℤ
  | none => anchor
  | some _ => time

-- Every integer time for the two events is feasible, even with the origin fixed at seven.
private theorem coupledSchedule_feasible (time : ℤ) :
    (distanceGraph coupledBounds).IsFeasiblePotential (fun _ => True) (coupledSchedule 7 time) := by
  apply isFeasiblePotential_distanceGraph_iff.mpr
  intro u v
  cases u <;> cases v <;> simp [coupledBounds, coupledSchedule]

private def coupledPenalty (_ : Unit) (z : ℤ) : ℤ := (z - 3) ^ 2

private def coupledSrc (_ : Unit) : Option (Fin 2) := none
private def coupledDst (_ : Unit) : Option (Fin 2) := some 0

private theorem coupledCost_floor (t : Option (Fin 2) → ℤ) :
    0 ≤ integerDifferenceCost coupledSrc coupledDst coupledPenalty t := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private example :
    ∃ t, minimizeDifferenceCostByCuts (Equiv.refl _) coupledBounds coupledSrc coupledDst
      coupledPenalty 0 (coupledSchedule 7 7) = some t ∧
      t none = 7 ∧ integerDifferenceCost coupledSrc coupledDst coupledPenalty t = 0 := by
  have hpenalty i : Monotone fun z => coupledPenalty i (z + 1) - coupledPenalty i z := by
    intro a b hab
    dsimp only [coupledPenalty]
    nlinarith only [hab]
  obtain ⟨t, ht, ha, _, hbest⟩ := minimizeDifferenceCostByCuts_spec (Equiv.refl _) coupledBounds
    coupledSrc coupledDst coupledPenalty (coupledSchedule 7 7) 0 (coupledSchedule_feasible 7)
    hpenalty (fun u _ _ => coupledCost_floor u)
  exact ⟨t, ht, ha, le_antisymm (hbest (coupledSchedule 7 10) rfl (coupledSchedule_feasible 10))
    (coupledCost_floor t)⟩

private def boundedCoupledBounds : Option (Fin 2) → Option (Fin 2) → WithTop ℤ
  | none, some _ => 3
  | some _, none => 0
  | u, v => coupledBounds u v

-- The cut run needs three coupled increases. Compare durations with the zero-origin
-- enumeration run on the box containing the same optimum.
private def coupledDescentCheck : Bool :=
  let solve floor := minimizeDifferenceCostByCuts (Equiv.refl _) coupledBounds coupledSrc coupledDst
    coupledPenalty floor (coupledSchedule 7 7)
  let reference := minimizeDifferenceCost [0, 1] boundedCoupledBounds coupledSrc coupledDst
    coupledPenalty (fun _ => 0) (fun _ => 3) (coupledSchedule 0 0)
  let result := solve 0
  result.map (fun t => (t none, t (some 0), t (some 1))) == some (7, 10, 10) &&
    result.map (fun t => (t (some 0) - t none, t (some 1) - t none)) ==
      some (reference (some 0), reference (some 1)) &&
    (solve 9).isNone

/-- info: true -/
#guard_msgs in
#eval coupledDescentCheck

private def disconnectedStep (downWeight : ℤ) : Option (ℤ × ℤ × ℤ) :=
  let D : Option (Fin 2) → Option (Fin 2) → WithTop ℤ := fun _ _ => ⊤
  let src : Fin 2 → Option (Fin 2) := fun _ => none
  let dst : Fin 2 → Option (Fin 2) := some
  let penalty : Fin 2 → ℤ → ℤ := fun i z => if i = 0 then -z else downWeight * z
  (differenceCostCutStep (Equiv.refl _) D src dst penalty (fun _ => 0)).map
    (fun t => (t none, t (some 0), t (some 1)))

-- Each sign improves a different event. The disconnected downward move saves more.
private def disconnectedDownwardCheck : Bool :=
  disconnectedStep 2 == some (0, 0, -1)

/-- info: true -/
#guard_msgs in
#eval disconnectedDownwardCheck

-- Both signs save one unit. The step chooses the upward move.
private def improvingTieCheck : Bool :=
  disconnectedStep 1 == some (0, 1, 0)

/-- info: true -/
#guard_msgs in
#eval improvingTieCheck

-- With no free events, both decoded schedules tie the incumbent.
private def emptyStopCheck : Bool :=
  let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => ⊤
  let endpoint : Unit → Option (Fin 0) := fun _ => none
  (differenceCostCutStep (Equiv.refl _) D endpoint endpoint (fun _ z => z)
    (fun _ => 0)).isNone &&
    (minimizeDifferenceCostByCuts (Equiv.refl _) D endpoint endpoint (fun _ z => z) 0
      (fun _ => 0)).map (fun t => t none) == some 0

/-- info: true -/
#guard_msgs in
#eval emptyStopCheck

-- Without adjacent curvature, the step can miss an improvement from a feasible incumbent.
private def nonconvexStopCheck : Bool :=
  let D : Option (Fin 2) → Option (Fin 2) → WithTop ℤ :=
    fun u v => if u.isSome && v.isNone then 0 else ⊤
  let src : Unit → Option (Fin 2) := fun _ => some 0
  let dst : Unit → Option (Fin 2) := fun _ => some 1
  let penalty : Unit → ℤ → ℤ := fun _ z => if z = -1 then -10 else 0
  let s : Option (Fin 2) → ℤ := fun _ => 0
  let t := anchoredScheduleMove (fun v => v == 0) 1 s
  let cost := integerDifferenceCost src dst penalty
  let feasible := (distanceGraph D).IsFeasiblePotential (fun _ => True)
  letI (r : Option (Fin 2) → ℤ) : Decidable (feasible r) :=
    decidable_of_iff _ isFeasiblePotential_distanceGraph_iff.symm
  (differenceCostCutStep (Equiv.refl _) D src dst penalty s).isNone &&
    decide (feasible s ∧ ¬ (2 * penalty () 0 ≤ penalty () (-1) + penalty () 1) ∧
      feasible t ∧ cost t < cost s)

/-- info: true -/
#guard_msgs in
#eval nonconvexStopCheck

end CslibFrontierTests.Algorithms.TemporalNetworks.ConditionalUncertainty
