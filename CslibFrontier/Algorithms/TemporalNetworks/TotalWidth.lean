/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork
import CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment
import CslibFrontier.Algorithms.ShortestPaths.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int -- shake: keep (ordered additive monoid instance on ℤ)

/-!
# Greatest total width of integer time windows

When each event has finite shortest distances to and from the reference, each lower-to-upper
shortest distance in the endpoint network is finite. Using these distances as assignment costs,
the least permutation cost is the greatest total width of attained decoupling windows.

## Main results

* `exists_perm_isGreatest_totalWidth`: a least-cost permutation with shortest-distance costs
  and an attained greatest total width.

## References

This independent formulation combines the window characterization in
`CslibFrontier.Algorithms.TemporalNetworks.WindowNetwork` with the assignment theorem in
`CslibFrontier.Algorithms.ShortestPaths.PotentialAssignment`.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths
open scoped BigOperators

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
  obtain ⟨e, he, hbound⟩ := exists_isShortestDistanceMatrix_windowNetwork owner hd
  have hfinite (i j : Fin n) : e (some (.inl i)) (some (.inr j)) ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨hto i, hfrom j⟩) (hbound i j)
  choose cost hcost using fun i j => WithTop.ne_top_iff_exists.mp (hfinite i j)
  let c : Fin n × Fin n → ℤ := fun p => cost p.1 p.2
  have hc (i j : Fin n) : e (some (.inl i)) (some (.inr j)) = ↑(c (i, j)) :=
    (hcost i j).symm
  obtain ⟨σ, hmin, hbest⟩ := he.exists_perm_isGreatest_sum_sub
    (fun i => some (.inl i)) (fun i => some (.inr i)) c hc
  refine ⟨e, c, σ, he, hc, hmin, ?_, ?_⟩
  · obtain ⟨h, hh, heq⟩ := hbest.1
    let L (i : Option (Fin n)) := h (i.map Sum.inl) - h none
    let U (i : Option (Fin n)) := h (i.map Sum.inr) - h none
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mpr
      ⟨h, hh, fun _ => rfl, fun _ => rfl⟩
    refine ⟨C, L, U, hC, hw, ?_⟩
    simpa only [L, U, Option.map, sub_sub_sub_cancel_right] using heq
  · rintro _ ⟨C, L, U, hC, hw, rfl⟩
    obtain ⟨h, hh, hl, hu⟩ :=
      (exists_isDecoupling_hasTimeWindows_iff_windowNetwork owner D L U).mp ⟨C, hC, hw⟩
    exact hbest.2 ⟨h, hh, by simp only [hl, hu, Option.map, sub_sub_sub_cancel_right]⟩

-- The reference allows [0, 4] at each event. The two cross-owner constraints of weight 1
-- reduce the greatest total width to 2, attained by [0, 1] at both events.
private example :
    let owner : Option (Fin 2) → Option (Fin 2) := id
    let D (i j : Option (Fin 2)) : WithTop ℤ :=
      if j = none ∨ i = j then 0 else if i = none then 4 else 1
    IsGreatest {w : ℤ | ∃ C L U, IsDecoupling none owner D C ∧ HasTimeWindows none C L U ∧
      (∑ i : Fin 2, (U (some i) - L (some i))) = w} 2 := by
  intro owner D
  have hd : IsShortestDistanceMatrix D (zeroDiag D) :=
    isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (ks := [none, some 0, some 1])
      (by decide) (close_eq_inr_self (by decide) _)
  obtain ⟨e, c, σ, he, hc, hmin, hbest⟩ :=
    exists_perm_isGreatest_totalWidth owner hd (by decide) (by decide)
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
    obtain ⟨C, hC, hw⟩ := (exists_isDecoupling_hasTimeWindows_iff none owner D L U).mpr
      (by decide)
    exact hbest.2 ⟨C, L, U, hC, hw, by decide⟩
  rwa [le_antisymm hupper hlower] at hbest

end Cslib.Algorithms.TemporalNetworks
