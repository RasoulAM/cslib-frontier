/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
import CslibFrontier.Foundations.Algebra.Order.WithTop
-- The order on `ℤ` in the examples is found by instance search only.
import Mathlib.Algebra.Order.Group.Int -- shake: keep

/-!
# Time windows of temporal decouplings

A time window records the least and greatest attainable time of a point relative to the reference
point. On a local pair, the lower schedule and the upper schedule must each meet the original
constraint. Across owners, the largest possible gap combines a lower endpoint at the source with
an upper endpoint at the destination. In the converse direction, cap every local entry
`D i j` by `U j - L i` and drop the nonlocal entries. The reference row and column enforce
the windows, and the lower and upper schedules show that all endpoints are attained.
Points of the same owner can still constrain one another inside their windows.

## Main definitions

* `HasTimeWindows`: finite attained bounds for times relative to the reference point.

## Main results

* `exists_isDecoupling_hasTimeWindows_iff`: exact conditions for realizing time windows by a
  decoupling. This is an independent formulation.

## References

* `CslibFrontier.Algorithms.TemporalNetworks.Decoupling` defines `IsDecoupling` and proves
  `isDecoupling_iff_merge` for schedules chosen independently by each owner.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

variable {V ι G : Type*}

/-- The times relative to `z` in schedules of `C` have attained lower and upper bounds
`L` and `U` at each point. Each endpoint may have its own witnessing schedule. -/
structure HasTimeWindows [AddCommGroup G] [LinearOrder G] (z : V)
    (C : V → V → WithTop G) (L U : V → G) : Prop where
  /-- Every schedule stays within the windows. -/
  bounds : ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
    ∀ i, L i ≤ s i - s z ∧ s i - s z ≤ U i
  /-- Each lower endpoint is attained. -/
  lower : ∀ i, ∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s ∧ s i - s z = L i
  /-- Each upper endpoint is attained. -/
  upper : ∀ i, ∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s ∧ s i - s z = U i

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem isFeasiblePotential_iff_relative_sub_le {z : V} {C : V → V → WithTop G}
    {s : V → G} :
    (distanceGraph C).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i j, (((s j - s z) - (s i - s z) : G) : WithTop G) ≤ C i j := by
  simp only [isFeasiblePotential_distanceGraph_iff, coe_le_coe_add_iff, sub_sub_sub_cancel_right]

private theorem relative_bounds_of_ref_entries {z : V} {C : V → V → WithTop G}
    {L U s : V → G} (hs : (distanceGraph C).IsFeasiblePotential (fun _ => True) s)
    (hl : ∀ i, C i z ≤ (↑(-L i) : WithTop G)) (hu : ∀ i, C z i ≤ (↑(U i) : WithTop G))
    (i : V) : L i ≤ s i - s z ∧ s i - s z ≤ U i := by
  have h := (isFeasiblePotential_iff_relative_sub_le (z := z)).mp hs
  have hlo := WithTop.coe_le_coe.mp ((h i z).trans (hl i))
  have hup := WithTop.coe_le_coe.mp ((h z i).trans (hu i))
  simp only [sub_self, zero_sub, neg_le_neg_iff] at hlo
  simpa only [sub_self, sub_zero] using And.intro hlo hup

/-- The windows realizable by a decoupling are exactly the ordered windows fixed at zero at `z`
whose two endpoint schedules obey every local constraint and whose largest cross-owner gaps
obey every nonlocal constraint. -/
theorem exists_isDecoupling_hasTimeWindows_iff (z : V) (owner : V → ι)
    (D : V → V → WithTop G) (L U : V → G) :
    (∃ C, IsDecoupling z owner D C ∧ HasTimeWindows z C L U) ↔
      L z = 0 ∧ U z = 0 ∧ (∀ i, L i ≤ U i) ∧
      (∀ i j, IsLocalPair z owner i j →
        (↑(L j - L i) : WithTop G) ≤ D i j ∧ (↑(U j - U i) : WithTop G) ≤ D i j) ∧
      (∀ i j, ¬ IsLocalPair z owner i j → (↑(U j - L i) : WithTop G) ≤ D i j) := by
  constructor
  · rintro ⟨C, hC, hw⟩
    obtain ⟨s, _, hs⟩ := hw.lower z
    obtain ⟨t, _, ht⟩ := hw.upper z
    refine ⟨hs.symm.trans (sub_self _), ht.symm.trans (sub_self _), ?_, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hC.consistent
      exact fun i => (hw.bounds s hs i).1.trans (hw.bounds s hs i).2
    · intro i j _
      obtain ⟨s, hs, hsi⟩ := hw.lower i
      obtain ⟨t, ht, htj⟩ := hw.upper j
      have hsd := (isFeasiblePotential_iff_relative_sub_le (z := z)).mp
        (hC.isFeasiblePotential s hs) i j
      have htd := (isFeasiblePotential_iff_relative_sub_le (z := z)).mp
        (hC.isFeasiblePotential t ht) i j
      rw [hsi] at hsd
      rw [htj] at htd
      exact ⟨(WithTop.coe_le_coe.mpr (sub_le_sub_right (hw.bounds s hs j).1 _)).trans hsd,
        (WithTop.coe_le_coe.mpr (sub_le_sub_left (hw.bounds t ht i).2 _)).trans htd⟩
    · intro i j hn
      obtain ⟨s, hs, hsi⟩ := hw.lower i
      obtain ⟨t, ht, htj⟩ := hw.upper j
      have h := hC.sub_le_of_owner_ne (i := i) (j := j) (fun he => hn (Or.inr (Or.inr he)))
        (fun x y _ _ => isFeasiblePotential_distanceGraph_iff.mp hs x y)
        (fun x y _ _ => isFeasiblePotential_distanceGraph_iff.mp ht x y)
      simpa only [hsi, htj] using h
  · rintro ⟨hLz, hUz, hLU, hlocal, hcross⟩
    classical
    let C (i j : V) : WithTop G :=
      if IsLocalPair z owner i j then min (D i j) ↑(U j - L i) else ⊤
    have hsched (s : V → G) (hs : ∀ i, L i ≤ s i ∧ s i ≤ U i)
        (hd : ∀ i j, IsLocalPair z owner i j → (↑(s j - s i) : WithTop G) ≤ D i j) :
        (distanceGraph C).IsFeasiblePotential (fun _ => True) s := by
      simp only [isFeasiblePotential_distanceGraph_iff, coe_le_coe_add_iff]
      intro i j
      unfold C
      split
      · exact le_min (hd i j ‹_›) (WithTop.coe_le_coe.mpr (sub_le_sub (hs j).2 (hs i).1))
      · exact le_top
    have hL := hsched L (fun i => ⟨le_rfl, hLU i⟩) (fun i j h => (hlocal i j h).1)
    have hU := hsched U (fun i => ⟨hLU i, le_rfl⟩) (fun i j h => (hlocal i j h).2)
    have hb s (hs : (distanceGraph C).IsFeasiblePotential (fun _ => True) s) i :
        L i ≤ s i - s z ∧ s i - s z ≤ U i :=
      relative_bounds_of_ref_entries hs (fun i => by simp [C, IsLocalPair, hUz])
        (fun j => by simp [C, IsLocalPair, hLz]) i
    have hlocalC : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j :=
      fun _ _ h => Classical.byContradiction fun hn => h (ite_eq_right hn)
    refine ⟨C, ⟨hlocalC, ⟨L, hL⟩, ?_⟩,
      ⟨hb, fun i => ⟨L, hL, by rw [hLz, sub_zero]⟩,
        fun i => ⟨U, hU, by rw [hUz, sub_zero]⟩⟩⟩
    intro s hs
    apply (isFeasiblePotential_iff_relative_sub_le (z := z)).mpr
    intro i j
    by_cases h : IsLocalPair z owner i j
    · have hij := (isFeasiblePotential_iff_relative_sub_le (z := z)).mp hs i j
      simp only [C, h, ite_true] at hij
      exact hij.trans (min_le_left _ _)
    · exact (WithTop.coe_le_coe.mpr (sub_le_sub (hb s hs j).2 (hb s hs i).1)).trans
        (hcross i j h)

/-! ### Examples -/

private example : ∃ C, IsDecoupling (0 : Fin 3) ![false, false, true]
    ![![⊤, 4, 4], ![0, ⊤, 1], ![0, 0, ⊤]] C ∧
    HasTimeWindows 0 C (![0, 2, 2] : Fin 3 → ℤ) ![0, 2, 3] := by
  apply (exists_isDecoupling_hasTimeWindows_iff _ _ _ _ _).mpr
  decide

-- The reverse constraint from point 2 to point 1 excludes these windows.
private example : ¬ ∃ C, IsDecoupling (0 : Fin 3) ![false, false, true]
    ![![⊤, 4, 4], ![0, ⊤, 1], ![0, 0, ⊤]] C ∧
    HasTimeWindows 0 C (![0, 1, 0] : Fin 3 → ℤ) ![0, 4, 2] := by
  rw [exists_isDecoupling_hasTimeWindows_iff]
  rintro ⟨_, _, _, _, hcross⟩
  exact (by decide : ¬ ((4 : ℤ) : WithTop ℤ) ≤ 0) (hcross 2 1 (by decide))

private example : ∃ C, IsDecoupling (0 : Fin 3) ![false, false, true]
    ![![⊤, 4, 4], ![0, ⊤, 1], ![0, ⊤, ⊤]] C ∧
    HasTimeWindows 0 C (![0, 1, 0] : Fin 3 → ℤ) ![0, 4, 2] := by
  apply (exists_isDecoupling_hasTimeWindows_iff _ _ _ _ _).mpr
  decide

end Cslib.Algorithms.TemporalNetworks
