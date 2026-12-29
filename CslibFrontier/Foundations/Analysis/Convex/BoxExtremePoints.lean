/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Binary points of matrix subsets of the unit box

## Main results

* `mem_extremePoints_of_binary_entries` gives extremality of a binary matrix in any subset of
  the unit box containing it.

## References

* Mathlib's `extremePoints_pi` and `Set.extremePoints_Icc`.
-/

public section

namespace Cslib.ForMathlib

/-- A real matrix with binary entries is extreme in any subset of the unit box containing it. -/
theorem mem_extremePoints_of_binary_entries {L R : Type*} {s : Set (L → R → ℝ)}
    {x : L → R → ℝ} (hx : x ∈ s)
    (hbox : ∀ y ∈ s, ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1)
    (hx01 : ∀ i j, x i j = 0 ∨ x i j = 1) : x ∈ s.extremePoints ℝ := by
  let box : Set (L → R → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1
  have hs : s ⊆ box := fun y hy =>
    Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr (hbox y hy i)
  refine inter_extremePoints_subset_extremePoints_of_subset hs ⟨hx, ?_⟩
  change x ∈ (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1).extremePoints ℝ
  rw [extremePoints_pi, Set.mem_univ_pi]
  intro i
  rw [extremePoints_pi, Set.mem_univ_pi]
  intro j
  simpa only [Set.extremePoints_Icc zero_le_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    using hx01 i j

end Cslib.ForMathlib
