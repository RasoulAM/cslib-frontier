/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCost
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostCut
import CslibFrontier.Algorithms.TemporalNetworks.DifferenceCostOptimality
import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Executable signed cut descent for integer schedules

## Main definitions

* `differenceCostCutStep` computes one minimum cut for each sign and returns the cheaper
  decoded schedule if its crossing-arc score is negative. It returns `none` on a stop.
* `minimizeDifferenceCostByCuts` iterates the signed cut step with fuel computed from an
  objective floor.

## Main results

* With a feasible incumbent and adjacent curvature at its penalty durations,
  `differenceCostCutStep_spec` certifies that a returned schedule is a feasible, strictly
  improving signed unit subset move that preserves the origin and minimizes cost over both
  signs. A stop is equivalent to the absence of a feasible improving move in this neighborhood.
* `minimizeDifferenceCostByCuts_spec` proves that, from a feasible start with convex integer
  penalties and a valid floor, the solver returns a feasible global minimizer with the same origin.

## References

`DifferenceCostCut` supplies the fixed-sign encoding and decoding theorem. `MaxFlow.Indexed`
aggregates parallel arcs, and `MaxFlow.EdmondsKarp` supplies the pure dense solver and its
correctness theorem. The proof transports its minimum cut back through `MaxFlow.Basic`.

The direction and stopping rule follow [Murota, §10.3.1][Murota2003], pp. 305–307.
The book also specifies extremal subset tie-breaking. The use of two executable cuts and fuel
from an explicit objective floor is an original application to temporal networks.
`DifferenceCostDescent` (#24498) gives the bounded first-improvement enumeration reference
with an interval-box contract.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.Lean.MaxFlow Cslib.Algorithms.ShortestPaths

variable {V ι : Type*} {n : ℕ} [Fintype ι]
variable (e : V ≃ Fin n) (D : Option V → Option V → WithTop ℤ)
variable (src dst : ι → Option V) (penalty : ι → ℤ → ℤ) (s : Option V → ℤ)

private def cutVertexEquiv : Option (Option V) ≃ Fin (n + 2) :=
  (e.optionCongr.trans (finSuccEquiv n).symm).optionCongr.trans (finSuccEquiv (n + 1)).symm

private def fixedSignMove (q : ℤ) : Finset V :=
  letI : DecidableEq V := e.decidableEq
  letI : Fintype V := Fintype.ofEquiv (Fin n) e.symm
  let N := (differenceCostCutNetwork D src dst penalty s q).aggregate
  let index := cutVertexEquiv e
  let cut := Network.cutOfReindex index (edmondsKarpDense (N.reindex index)).cut
  differenceCostMoveOfCut cut

private theorem fixedSignSchedule_spec (q : ℤ) (hq : q = 1 ∨ q = -1)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    letI : DecidableEq V := e.decidableEq
    let moved := fixedSignMove e D src dst penalty s q
    let t := anchoredScheduleMove (fun v => decide (v ∈ moved)) q s
    (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      (∃ S : Finset V, t = anchoredScheduleMove (fun v => decide (v ∈ S)) q s) ∧
      ∀ S : Finset V, let u := anchoredScheduleMove (fun v => decide (v ∈ S)) q s
        (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
          integerDifferenceCost src dst penalty t ≤ integerDifferenceCost src dst penalty u := by
  let : DecidableEq V := e.decidableEq
  let : Fintype V := Fintype.ofEquiv (Fin n) e.symm
  let N := differenceCostCutNetwork D src dst penalty s q
  let index := cutVertexEquiv e
  have hst : (N.aggregate.reindex index).s ≠ (N.aggregate.reindex index).t :=
    index.injective.ne (show N.s ≠ N.t by simp [N])
  have hmin := Network.isMinCut_cutOfReindex index (edmondsKarpDense_correct hst).2.1
  have hcapacity T hT := hmin.2 T hT
  simp only [IndexedNetwork.aggregate_cutCapacity] at hcapacity
  obtain ⟨hf, hbest⟩ := differenceCostCut_decode_minimum D src dst penalty s q
    hmin.1 hcapacity hq hs hcurvature
  exact ⟨hf, ⟨_, rfl⟩, hbest⟩

-- Keep specialization from exposing the private solver imports to callers.
/-- Solve the upward and downward cut problems using the supplied event numbering. Return the
cheaper decoded schedule on strict improvement, preferring the upward schedule on ties. -/
@[nospecialize]
def differenceCostCutStep : Option (Option V → ℤ) :=
  letI : DecidableEq V := e.decidableEq
  -- Materialize the move sets so schedule lookups only test membership.
  let upMoved := fixedSignMove e D src dst penalty s 1
  let downMoved := fixedSignMove e D src dst penalty s (-1)
  let upSelected := fun v => decide (v ∈ upMoved)
  let downSelected := fun v => decide (v ∈ downMoved)
  let upScore := anchoredMoveScore src dst penalty upSelected 1 s
  let downScore := anchoredMoveScore src dst penalty downSelected (-1) s
  let (bestScore, best) :=
    if upScore ≤ downScore then (upScore, anchoredScheduleMove upSelected 1 s)
    else (downScore, anchoredScheduleMove downSelected (-1) s)
  if bestScore < 0 then some best else none

/-- With a feasible incumbent and adjacent curvature at its penalty durations, a returned
schedule is a feasible, strictly improving signed unit subset move that preserves the origin
and minimizes cost over both signs. A stop is equivalent to absence of such an improvement. -/
theorem differenceCostCutStep_spec
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hcurvature : ∀ i, let z := s (dst i) - s (src i)
      2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1)) :
    letI : DecidableEq V := e.decidableEq
    let cost := integerDifferenceCost src dst penalty
    let feasible := (distanceGraph D).IsFeasiblePotential (fun _ => True)
    let move := fun (q : ℤ) (S : Finset V) => anchoredScheduleMove (fun v => decide (v ∈ S)) q s
    let result := differenceCostCutStep e D src dst penalty s
    (result = none ↔ ∀ q : ℤ, q = 1 ∨ q = -1 → ∀ S : Finset V,
      feasible (move q S) → cost s ≤ cost (move q S)) ∧
    ∀ t, result = some t → feasible t ∧ t none = s none ∧ cost t < cost s ∧
      (∃ (q : ℤ) (S : Finset V), (q = 1 ∨ q = -1) ∧ t = move q S) ∧
      ∀ q : ℤ, q = 1 ∨ q = -1 → ∀ S : Finset V,
        feasible (move q S) → cost t ≤ cost (move q S) := by
  let : DecidableEq V := e.decidableEq
  let upMoved := fixedSignMove e D src dst penalty s 1
  let downMoved := fixedSignMove e D src dst penalty s (-1)
  let up := anchoredScheduleMove (fun v => decide (v ∈ upMoved)) 1 s
  let down := anchoredScheduleMove (fun v => decide (v ∈ downMoved)) (-1) s
  let cost := integerDifferenceCost src dst penalty
  let best := if cost up ≤ cost down then up else down
  obtain ⟨hup, ⟨U, hU⟩, hup_le⟩ := fixedSignSchedule_spec e D src dst penalty s 1
    (Or.inl rfl) hs hcurvature
  obtain ⟨hdown, ⟨L, hL⟩, hdown_le⟩ := fixedSignSchedule_spec e D src dst penalty s (-1)
    (Or.inr rfl) hs hcurvature
  have hbest_up : cost best ≤ cost up := by
    dsimp only [best]
    split <;> omega
  have hbest_down : cost best ≤ cost down := by
    dsimp only [best]
    split <;> omega
  have hbest_le (q : ℤ) (hq : q = 1 ∨ q = -1) (S : Finset V)
      (hf : (distanceGraph D).IsFeasiblePotential (fun _ => True)
        (anchoredScheduleMove (fun v => decide (v ∈ S)) q s)) :
      cost best ≤ cost (anchoredScheduleMove (fun v => decide (v ∈ S)) q s) := by
    rcases hq with rfl | rfl
    · exact hbest_up.trans (hup_le S hf)
    · exact hbest_down.trans (hdown_le S hf)
  have hresult : differenceCostCutStep e D src dst penalty s =
      if cost best < cost s then some best else none := by
    simp only [differenceCostCutStep, anchoredMoveScore_eq_sub, sub_le_sub_iff_right]
    change (let (score, t) := if cost up ≤ cost down then (cost up - cost s, up)
      else (cost down - cost s, down)
      if score < 0 then some t else none) = _
    by_cases h : cost up ≤ cost down
    · simp only [best, ite_eq_left h, sub_neg]
    · simp only [best, ite_eq_right h, sub_neg]
  dsimp only
  rw [hresult]
  by_cases himprove : cost best < cost s
  · rw [ite_eq_left himprove]
    have hbest : (distanceGraph D).IsFeasiblePotential (fun _ => True) best ∧
        ∃ (q : ℤ) (S : Finset V), (q = 1 ∨ q = -1) ∧
          best = anchoredScheduleMove (fun v => decide (v ∈ S)) q s := by
      dsimp only [best]
      split
      · exact ⟨hup, 1, U, Or.inl rfl, hU⟩
      · exact ⟨hdown, -1, L, Or.inr rfl, hL⟩
    obtain ⟨hf, q, S, hq, hmove⟩ := hbest
    refine ⟨⟨(fun h => by cases h), fun h => ?_⟩, ?_⟩
    · have hle := h q hq S (hmove ▸ hf)
      rw [← hmove] at hle
      exact ((not_le_of_gt himprove) hle).elim
    · intro t ht
      cases ht
      refine ⟨hf, ?_, himprove, ⟨q, S, hq, hmove⟩, hbest_le⟩
      rw [hmove]
      rfl
  · rw [ite_eq_right himprove]
    exact ⟨⟨fun _ q hq S hf => (le_of_not_gt himprove).trans (hbest_le q hq S hf),
      fun _ => rfl⟩, fun _ h => by cases h⟩

private def cutDescend : ℕ → (Option V → ℤ) → Option (Option V → ℤ)
  | 0, _ => none
  | fuel + 1, t =>
    match differenceCostCutStep e D src dst penalty t with
    | none => some t
    | some u => cutDescend fuel u

/-- Iterate the signed cut oracle using one more than the natural part of the initial cost
minus the supplied floor as fuel. Return the schedule at a stop, or `none` if fuel runs out.
The floor is unchecked at runtime. An invalid floor can cause exhaustion. -/
@[nospecialize]
def minimizeDifferenceCostByCuts (floor : ℤ) (start : Option V → ℤ) : Option (Option V → ℤ) :=
  cutDescend e D src dst penalty ((integerDifferenceCost src dst penalty start - floor).toNat + 1)
    start

omit [Fintype ι] in
private theorem adjacentCurvature
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z) (i : ι) (z : ℤ) :
    2 * penalty i z ≤ penalty i (z - 1) + penalty i (z + 1) := by
  have h := hpenalty i (show z - 1 ≤ z by omega)
  dsimp only at h
  rw [sub_add_cancel] at h
  omega

private theorem cutDescend_stops (floor : ℤ)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z)
    (fuel : ℕ) (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hfloor : ∀ t : Option V → ℤ, t none = s none →
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t →
        floor ≤ integerDifferenceCost src dst penalty t)
    (hfuel : (integerDifferenceCost src dst penalty s - floor).toNat < fuel) :
    ∃ t, cutDescend e D src dst penalty fuel s = some t ∧ t none = s none ∧
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
        differenceCostCutStep e D src dst penalty t = none := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [cutDescend]
    split
    next hstop => exact ⟨s, rfl, rfl, hs, hstop⟩
    next u hstep =>
      obtain ⟨hu, ha, hlt, _, _⟩ :=
        (differenceCostCutStep_spec e D src dst penalty s hs
          (fun i => adjacentCurvature penalty hpenalty i _)).2 u hstep
      have hlo := hfloor u ha hu
      obtain ⟨t, ht, hta, htf, hstop⟩ :=
        ih u hu (fun v hv => hfloor v (hv.trans ha)) (by omega)
      exact ⟨t, ht, hta.trans ha, htf, hstop⟩

private theorem integerDifferenceCost_le_of_cutStop
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z)
    (hstop : differenceCostCutStep e D src dst penalty s = none)
    {t : Option V → ℤ} (hta : t none = s none)
    (ht : (distanceGraph D).IsFeasiblePotential (fun _ => True) t) :
    integerDifferenceCost src dst penalty s ≤ integerDifferenceCost src dst penalty t := by
  classical
  let : DecidableEq V := e.decidableEq
  let : Fintype V := Fintype.ofEquiv (Fin n) e.symm
  let p : ι → ℤ → ℝ := fun i z => penalty i z
  let shift (u : Option V → ℤ) (v : Option V) := u v + (-s none)
  have hp i : Monotone fun z => p i (z + 1) - p i z := by
    intro a b hab
    simpa only [p, ← Int.cast_sub, Int.cast_le] using hpenalty i hab
  have hlocal := (differenceCostCutStep_spec e D src dst penalty s hs
    (fun i => adjacentCurvature penalty hpenalty i _)).1.mp hstop
  have hshift := (differenceCost_lConvex D src dst p ⟨s, hs⟩ hp).2.2
  have hcast {u v : Option V → ℤ}
      (hu : (distanceGraph D).IsFeasiblePotential (fun _ => True) u)
      (hv : (distanceGraph D).IsFeasiblePotential (fun _ => True) v) :
      differenceCost D src dst p u ≤ differenceCost D src dst p v ↔
        integerDifferenceCost src dst penalty u ≤ integerDifferenceCost src dst penalty v := by
    rw [differenceCost_of_feasible src dst p hu, differenceCost_of_feasible src dst p hv,
      WithTop.coe_le_coe]
    simp only [p, integerDifferenceCost, ← Int.cast_sum, Int.cast_le]
  have hmove (S : Set (Option V)) (hS : none ∉ S) (q : ℤ) (hq : q = 1 ∨ q = -1) :
      differenceCost D src dst p (shift s) ≤
        differenceCost D src dst p (fun v => shift s v + if v ∈ S then q else 0) := by
    let moved := Finset.univ.filter fun v : V => some v ∈ S
    let u := anchoredScheduleMove (fun v => decide (v ∈ moved)) q s
    have heq : (fun v => shift s v + if v ∈ S then q else 0) = shift u := by
      funext v
      cases v <;> simp [shift, u, anchoredScheduleMove, moved, hS, add_right_comm]
    rw [heq, hshift s, hshift u]
    by_cases hu : (distanceGraph D).IsFeasiblePotential (fun _ => True) u
    · exact (hcast hs hu).2 (hlocal q hq moved hu)
    · rw [differenceCost_of_not_feasible src dst p hu]
      exact le_top
  have hbest := (differenceCost_le_on_anchor_iff_unit_moves D src dst p
    (s := shift s) (by simp [shift]) ((ArcGraph.isFeasiblePotential_add_const_iff _).2 hs) hp).2
    (fun S hS => ⟨hmove S hS 1 (Or.inl rfl), by
      simpa only [sub_eq_add_neg, neg_ite, neg_zero] using hmove S hS (-1) (Or.inr rfl)⟩)
    (shift t) (by simp [shift, hta])
  rw [hshift s, hshift t] at hbest
  exact (hcast hs ht).1 hbest

/-- From a feasible start, monotone first differences and an objective floor on its origin slice
guarantee that cut descent returns a feasible global minimizer on that slice without exhausting
its fuel. The feasible schedules on the slice may be unbounded. -/
theorem minimizeDifferenceCostByCuts_spec (floor : ℤ)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s)
    (hpenalty : ∀ i, Monotone fun z => penalty i (z + 1) - penalty i z)
    (hfloor : ∀ t : Option V → ℤ, t none = s none →
      (distanceGraph D).IsFeasiblePotential (fun _ => True) t →
        floor ≤ integerDifferenceCost src dst penalty t) :
    ∃ t, minimizeDifferenceCostByCuts e D src dst penalty floor s = some t ∧
      t none = s none ∧ (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧
      ∀ u : Option V → ℤ, u none = s none →
        (distanceGraph D).IsFeasiblePotential (fun _ => True) u →
          integerDifferenceCost src dst penalty t ≤ integerDifferenceCost src dst penalty u := by
  obtain ⟨t, hresult, ha, ht, hstop⟩ :=
    cutDescend_stops e D src dst penalty s floor hpenalty _ hs hfloor (Nat.lt_succ_self _)
  exact ⟨t, hresult, ha, ht, fun u hu hf =>
    integerDifferenceCost_le_of_cutStop e D src dst penalty t ht hpenalty hstop
      (hu.trans ha.symm) hf⟩

end Cslib.Algorithms.TemporalNetworks
