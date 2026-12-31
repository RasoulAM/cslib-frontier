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
import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Executable signed cut step for integer schedules

## Main definitions

* `differenceCostCutStep` computes one minimum cut for each sign and returns the cheaper
  decoded schedule if it strictly improves the incumbent. It returns `none` on a stop.

## Main results

* With a feasible incumbent and adjacent curvature at its penalty durations,
  `differenceCostCutStep_spec` certifies that a returned schedule is a feasible, strictly
  improving signed unit subset move that preserves the origin and minimizes cost over both
  signs. A stop is equivalent to the absence of a feasible improving move in this neighborhood.

## References

`DifferenceCostCut` supplies the fixed-sign encoding and decoding theorem. `MaxFlow.Indexed`
aggregates parallel arcs, and `MaxFlow.EdmondsKarp` supplies the pure dense solver and its
correctness theorem. The proof transports its minimum cut back through `MaxFlow.Basic`.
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
  let up := anchoredScheduleMove (fun v => decide (v ∈ upMoved)) 1 s
  let down := anchoredScheduleMove (fun v => decide (v ∈ downMoved)) (-1) s
  let cost := integerDifferenceCost src dst penalty
  let best := if cost up ≤ cost down then up else down
  if cost best < cost s then some best else none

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
      if cost best < cost s then some best else none := rfl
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

end Cslib.Algorithms.TemporalNetworks
