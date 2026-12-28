/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation
public import CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork
meta import CslibFrontier.Algorithms.Lean.MaxFlow.Transportation
import CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int -- shake: keep (ordered additive monoid instance on ℤ)

/-!
# Greatest total width of integer time windows

When each event has finite shortest distances to and from the reference, each lower-to-upper
shortest distance in the endpoint network is finite. Using these distances as assignment costs,
the least permutation cost is the greatest total width of attained decoupling windows.
For natural weights on events, the minimum integral transport cost with those weights
as both margins equals the greatest weighted width of attained windows.

## Main definitions

* `weightedWidthValue`: computes the minimum integral transport cost for the supplied integer
  costs, with the event weights as both margins. This cost is the greatest attained weighted
  width when the costs are finite lower-to-upper shortest distances in the window network,
  as specified by `weightedWidthValue_correct`.

## Main results

* `exists_perm_isGreatest_totalWidth`: a least-cost permutation with shortest-distance costs
  and an attained greatest total width.
* `exists_transport_isGreatest_weightedWidth`: a least-cost integral transport plan with
  shortest-distance costs and an attained greatest weighted width.
* `weightedWidthValue_correct`: the computed value is the greatest attained weighted width
  when the supplied costs are lower-to-upper shortest distances in the endpoint network.

## References

This independent formulation combines the window characterization in
`CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork` with the assignment and transport
theorems in `CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment`.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths
open scoped BigOperators

private theorem exists_windowNetwork_costs {V ι : Type*} [Finite V] [DecidableEq V]
    [DecidableEq ι] (owner : Option V → ι) {D d : Option V → Option V → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ c : V → V → ℤ, IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      ∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j) := by
  obtain ⟨e, he, hbound⟩ := exists_isShortestDistanceMatrix_windowNetwork owner hd
  have hfinite (i j : V) : e (some (.inl i)) (some (.inr j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hto i, hfrom j⟩) (hbound i j)
  choose c hc using fun i j => WithTop.ne_top_iff_exists.mp (hfinite i j)
  exact ⟨e, c, he, fun i j => (hc i j).symm⟩

private theorem weightedWidths_eq {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (owner : Option V → ι) (D : Option V → Option V → WithTop ℤ) (w : V → ℕ) :
    {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a} =
      (fun h : Option (V ⊕ V) → ℤ => ∑ i, w i • (h (some (.inr i)) - h (some (.inl i)))) ''
        {h | (distanceGraph (windowNetwork owner D)).IsFeasiblePotential (fun _ => True) h} := by
  ext a
  constructor
  · rintro ⟨C, L, U, hC, hw, rfl⟩
    obtain ⟨h, hh, hl, hu⟩ :=
      (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mp ⟨C, hC, hw⟩
    exact ⟨h, hh, by simp only [hl, hu, Option.map, sub_sub_sub_cancel_right]⟩
  · rintro ⟨h, hh, rfl⟩
    let L (i : Option V) := h (i.map Sum.inl) - h none
    let U (i : Option V) := h (i.map Sum.inr) - h none
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mpr
      ⟨h, hh, fun _ => rfl, fun _ => rfl⟩
    exact ⟨C, L, U, hC, hw, by simp only [L, U, Option.map, sub_sub_sub_cancel_right]⟩

/-- If each event has finite shortest distances to and from the reference, then the greatest total
width of attained integer decoupling windows equals the minimum assignment cost from lower
endpoints to upper endpoints in the window network. -/
theorem exists_perm_isGreatest_totalWidth {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι)
    {D d : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ c : Fin n × Fin n → ℤ, ∃ σ : Equiv.Perm (Fin n),
      IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      (∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c (i, j))) ∧
      (∀ τ : Equiv.Perm (Fin n), (∑ i, c (i, σ i)) ≤ ∑ i, c (i, τ i)) ∧
      IsGreatest {w : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
        (∑ i, (U (some i) - L (some i))) = w} (∑ i, c (i, σ i)) := by
  obtain ⟨e, cost, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  let c : Fin n × Fin n → ℤ := fun p => cost p.1 p.2
  obtain ⟨σ, hmin, hbest⟩ := he.exists_perm_isGreatest_sum_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) c hc
  refine ⟨e, c, σ, he, hc, hmin, ?_⟩
  have hwidths := weightedWidths_eq owner D (fun _ => 1)
  simp only [one_nsmul] at hwidths
  rw [hwidths]
  exact hbest

/-- If each event has finite shortest distances to and from the reference, then the greatest
weighted width of attained integer decoupling windows equals the minimum transport cost from
lower to upper endpoints, with natural event weights as both margins. -/
theorem exists_transport_isGreatest_weightedWidth {V ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] (owner : Option V → ι) (w : V → ℕ)
    {D d : Option V → Option V → WithTop ℤ} (hd : IsShortestDistanceMatrix D d)
    (hto : ∀ i, d (some i) none ≠ ⊤) (hfrom : ∀ i, d none (some i) ≠ ⊤) :
    ∃ e, ∃ (c : V → V → ℤ) (X : V → V → ℕ),
      IsShortestDistanceMatrix (windowNetwork owner D) e ∧
      (∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j)) ∧
      Lean.MaxFlow.IsIntegralTransportPlan w w X ∧
      (∀ Y : V → V → ℕ, Lean.MaxFlow.IsIntegralTransportPlan w w Y →
        (∑ i, ∑ j, X i j • c i j) ≤ ∑ i, ∑ j, Y i j • c i j) ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
        (∑ i, w i • (U (some i) - L (some i))) = a} (∑ i, ∑ j, X i j • c i j) := by
  obtain ⟨e, c, he, hc⟩ := exists_windowNetwork_costs owner hd hto hfrom
  obtain ⟨X, hX, hmin, hbest⟩ := he.exists_transport_isGreatest_sum_nsmul_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) w c hc
  exact ⟨e, c, X, he, hc, hX, hmin, (weightedWidths_eq owner D w).symm ▸ hbest⟩

/-- Compute the minimum integral transport cost for the supplied integer costs, using the
natural event weights as both margins. When the costs are finite lower-to-upper shortest
distances in the window network, this value is the greatest attained weighted width of
integer decoupling windows, by `weightedWidthValue_correct`. -/
def weightedWidthValue {n : ℕ} (w : Fin n → ℕ) (c : Fin n → Fin n → ℤ) : ℤ :=
  let out := Lean.MaxFlow.minCostTransport w c
  ∑ i, ∑ j, out.plan i j • c i j

/-- With finite lower-to-upper shortest distances as costs, `weightedWidthValue` gives the
greatest weighted width of attained integer decoupling windows. -/
theorem weightedWidthValue_correct {ι : Type*} [DecidableEq ι] {n : ℕ}
    (owner : Option (Fin n) → ι) (w : Fin n → ℕ)
    {D : Option (Fin n) → Option (Fin n) → WithTop ℤ}
    {e : Option (Fin n ⊕ Fin n) → Option (Fin n ⊕ Fin n) → WithTop ℤ}
    (he : IsShortestDistanceMatrix (windowNetwork owner D) e) (c : Fin n → Fin n → ℤ)
    (hc : ∀ i j, e (some (.inl i)) (some (.inr j)) = ↑(c i j)) :
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i, w i • (U (some i) - L (some i))) = a} (weightedWidthValue w c) := by
  obtain ⟨X, hX, hmin, hbest⟩ := he.exists_transport_isGreatest_sum_nsmul_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) w c hc
  obtain ⟨hplan, hopt, _, _⟩ := Lean.MaxFlow.minCostTransport_correct w c
  have hvalue : weightedWidthValue w c = ∑ i, ∑ j, X i j • c i j :=
    le_antisymm (hopt X hX) (hmin _ hplan)
  rwa [← hvalue, ← weightedWidths_eq owner D w] at hbest

private def twoEventCosts (i j : Option (Fin 2)) : WithTop ℤ :=
  if j = none ∨ i = j then 0 else if i = none then 4 else 1

private theorem twoEventCosts_shortest :
    IsShortestDistanceMatrix twoEventCosts (zeroDiag twoEventCosts) :=
  isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none, some 0, some 1])
    (by decide) (close_eq_inr_self (by decide) _)

-- The reference allows [0, 4] at each event. The two cross-owner constraints of weight 1
-- reduce the greatest total width to 2, attained by [0, 1] at both events.
private theorem twoEvent_totalWidth :
    IsGreatest {w : ℤ | ∃ C L U, IsDecoupling none id twoEventCosts C ∧
      HasTimeWindows none C L U ∧ (∑ i : Fin 2, (U (some i) - L (some i))) = w} 2 := by
  obtain ⟨e, c, σ, he, hc, hmin, hbest⟩ :=
    exists_perm_isGreatest_totalWidth id twoEventCosts_shortest (by decide) (by decide)
  have h01 : c (0, 1) ≤ 1 := WithTop.coe_le_coe.mp <| by
    rw [← hc]
    exact (he.le (some (.inl 0)) (some (.inr 1))).trans (by decide)
  have h10 : c (1, 0) ≤ 1 := WithTop.coe_le_coe.mp <| by
    rw [← hc]
    exact (he.le (some (.inl 1)) (some (.inr 0))).trans (by decide)
  have hupper : (∑ i, c (i, σ i)) ≤ 2 := by
    apply (hmin (Equiv.swap 0 1)).trans
    rw [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega
  have hlower : 2 ≤ ∑ i, c (i, σ i) := by
    let L : Option (Fin 2) → ℤ := fun _ => 0
    let U : Option (Fin 2) → ℤ := fun i => if i = none then 0 else 1
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L U).mpr
      (by decide)
    exact hbest.2 ⟨C, L, U, hC, hw, by decide⟩
  rwa [le_antisymm hupper hlower] at hbest

private def twoEventWeights (i : Fin 2) : ℕ := if i = 0 then 2 else 1

private def twoEventEndpoints : List (Option (Fin 2 ⊕ Fin 2)) :=
  [none, some (.inl 0), some (.inl 1), some (.inr 0), some (.inr 1)]

private def twoEventDisconnectedCosts (i j : Option (Fin 2)) : WithTop ℤ :=
  if i = none ∨ j = none then if i = j then 0 else ⊤ else twoEventCosts i j

private def twoEventEndpointClosure :=
  close (windowNetwork id twoEventDisconnectedCosts) twoEventEndpoints

private def twoEventEndpointDistances : Option (Fin 2 ⊕ Fin 2) → Option (Fin 2 ⊕ Fin 2) →
    WithTop ℤ :=
  match twoEventEndpointClosure with
  | .inl _ => fun _ _ => ⊤
  | .inr e => zeroDiag e

private theorem twoEventEndpointDistances_shortest :
    IsShortestDistanceMatrix (windowNetwork id twoEventDisconnectedCosts)
      twoEventEndpointDistances := by
  have hr : twoEventEndpointClosure.isRight = true := by decide
  cases hc : twoEventEndpointClosure with
  | inl k => simp [hc] at hr
  | inr e =>
    simp only [twoEventEndpointDistances, hc]
    exact isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (by decide) hc

private def twoEventCrossCosts (i j : Fin 2) : ℤ := if i = j then 2 else 1

-- Both events lie outside the reference component, but the cross costs are finite.
private example :
    (∀ i, twoEventEndpointDistances (some (.inl i)) none = ⊤ ∧
      twoEventEndpointDistances none (some (.inr i)) = ⊤) ∧
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id twoEventDisconnectedCosts C ∧
      HasTimeWindows none C L U ∧ (∑ i, (2 : ℕ) • (U (some i) - L (some i))) = a}
      (weightedWidthValue (fun _ => 2) twoEventCrossCosts) :=
  ⟨by decide, weightedWidthValue_correct id (fun _ => 2) twoEventEndpointDistances_shortest
    twoEventCrossCosts (by decide)⟩

-- With equal priorities of two, the computed value uses the cheaper off-diagonal routes.
/-- info: 4 -/
#guard_msgs in
#eval weightedWidthValue (fun _ => 2) twoEventCrossCosts

-- The evaluator also handles zero margins and an empty event type.
/-- info: (0, 0) -/
#guard_msgs in
#eval (weightedWidthValue (fun _ => 0) twoEventCrossCosts,
  weightedWidthValue (fun _ : Fin 0 => 2) (fun _ _ => 0))

-- The weighted optimum is attained by [0, 2] and [1, 1].
private example :
    let L : Option (Fin 2) → ℤ := fun i => if i = some 1 then 1 else 0
    let U : Option (Fin 2) → ℤ := fun i => if i = none then 0 else if i = some 0 then 2 else 1
    (∃ C, IsDecoupling none id twoEventCosts C ∧ HasTimeWindows none C L U ∧
      (∑ i, twoEventWeights i • (U (some i) - L (some i))) = 4) ∧
      IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id twoEventCosts C ∧
        HasTimeWindows none C L U ∧
        (∑ i, twoEventWeights i • (U (some i) - L (some i))) = a} 4 := by
  intro L U
  obtain ⟨C, hC, hw⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L U).mpr (by decide)
  refine ⟨⟨C, hC, hw, by decide⟩, ?_⟩
  obtain ⟨e, c, X, he, hc, hX, hmin, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id twoEventWeights twoEventCosts_shortest
      (by decide) (by decide)
  have hlo : 4 ≤ ∑ i, ∑ j, X i j • c i j := hbest.2 ⟨C, L, U, hC, hw, by decide⟩
  obtain ⟨C', L', U', hC', hw', hcost⟩ := hbest.1
  obtain ⟨_, _, hord, _, hcross⟩ :=
    (exists_isDecoupling_hasTimeWindows_iff none id twoEventCosts L' U').mp ⟨C', hC', hw'⟩
  have h01 : U' (some 1) - L' (some 0) ≤ 1 :=
    WithTop.coe_le_coe.mp (hcross (some 0) (some 1) (by decide))
  have h10 : U' (some 0) - L' (some 1) ≤ 1 :=
    WithTop.coe_le_coe.mp (hcross (some 1) (some 0) (by decide))
  have hw0 : twoEventWeights 0 = 2 := rfl
  have hw1 : twoEventWeights 1 = 1 := rfl
  have hhi : (∑ i, ∑ j, X i j • c i j) ≤ 4 := by
    rw [← hcost]
    simp only [Fin.sum_univ_two, hw0, hw1, two_nsmul, one_nsmul]
    have := hord (some 1)
    omega
  rwa [le_antisymm hhi hlo] at hbest

private example :
    ∃ (c : Fin 2 → Fin 2 → ℤ) (X : Fin 2 → Fin 2 → ℕ),
      Lean.MaxFlow.IsIntegralTransportPlan (fun _ => 1) (fun _ => 1) X ∧
        (∑ i, ∑ j, X i j • c i j) = 2 := by
  obtain ⟨_, c, X, _, _, hX, _, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id (fun _ => 1) twoEventCosts_shortest
      (by decide) (by decide)
  simp only [one_nsmul] at hbest
  exact ⟨c, X, hX, le_antisymm (twoEvent_totalWidth.2 hbest.1) (hbest.2 twoEvent_totalWidth.1)⟩

private example :
    ∃ (c : Fin 2 → Fin 2 → ℤ) (X : Fin 2 → Fin 2 → ℕ),
      Lean.MaxFlow.IsIntegralTransportPlan (fun _ => 0) (fun _ => 0) X ∧
        (∑ i, ∑ j, X i j • c i j) = 0 := by
  obtain ⟨_, c, X, _, _, hX, _, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id (fun _ => 0) twoEventCosts_shortest
      (by decide) (by decide)
  obtain ⟨C, L, U, _, _, hcost⟩ := hbest.1
  exact ⟨c, X, hX, by simpa only [zero_nsmul, Finset.sum_const_zero] using hcost.symm⟩

private example :
    let D : Option (Fin 0) → Option (Fin 0) → WithTop ℤ := fun _ _ => 0
    IsGreatest {a : ℤ | ∃ C L U, IsDecoupling none id D C ∧ HasTimeWindows none C L U ∧
      (∑ i : Fin 0, (2 : ℕ) • (U (some i) - L (some i))) = a} 0 := by
  intro D
  have hd : IsShortestDistanceMatrix D (zeroDiag D) :=
    isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none])
      (by decide) (close_eq_inr_self (by decide) _)
  obtain ⟨_, _, _, _, _, _, _, hbest⟩ :=
    exists_transport_isGreatest_weightedWidth id (fun _ => 2) hd
      (fun i => i.elim0) (fun i => i.elim0)
  simpa only [Fin.sum_univ_zero] using hbest

end Cslib.Algorithms.TemporalNetworks
