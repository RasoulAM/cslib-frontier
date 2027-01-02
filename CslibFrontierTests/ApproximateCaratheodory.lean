/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (client checks for approximate Caratheodory)

import CslibFrontier.Foundations.Analysis.Convex.ApproximateCaratheodory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Representative client and boundary checks for `Cslib.Convex.approx_caratheodory_linf`,
`Cslib.Convex.approx_caratheodory_linf_uniform`,
`Cslib.Convex.signCube_approx_caratheodory_lower_bound`, and
`Cslib.Convex.walsh_approx_caratheodory_lower_bound`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ApproximateCaratheodory

open Cslib.Convex

/-- Empty ambient dimension (`ι = Empty`) boundary witness for `approx_caratheodory_linf_uniform`
and `approx_caratheodory_linf`. -/
example :
    ∃ y : Fin 1 → (Empty → ℝ), (∀ j, y j ∈ ({0} : Set (Empty → ℝ))) ∧
      (((1 : ℕ) : ℝ)⁻¹ • ∑ j, y j) ∈ convexHull ℝ ({0} : Set (Empty → ℝ)) ∧
      ‖(0 : Empty → ℝ) - ((1 : ℕ) : ℝ)⁻¹ • ∑ j, y j‖ ≤ 1 := by
  refine approx_caratheodory_linf_uniform (S := {0}) (x := 0) (δ := 1) (k := 1)
    (fun y hy => by simp [Set.mem_singleton_iff.mp hy]) (subset_convexHull ℝ _ rfl)
    zero_lt_one Nat.one_pos ?_
  simp

/-- One-dimensional concrete client of `approx_caratheodory_linf`. -/
example :
    let S : Set (Fin 1 → ℝ) := {fun _ => -1, fun _ => 1}
    let k := ⌊2 * Real.log (2 * (max (Fintype.card (Fin 1)) 1 : ℕ)) / (1 : ℝ) ^ 2⌋₊ + 1
    ∃ (t : Finset (Fin 1 → ℝ)) (x' : Fin 1 → ℝ),
      (t : Set (Fin 1 → ℝ)) ⊆ S ∧ t.card ≤ k ∧
      x' ∈ convexHull ℝ (t : Set (Fin 1 → ℝ)) ∧ ‖(0 : Fin 1 → ℝ) - x'‖ ≤ 1 := by
  intro S
  have hS : ∀ y ∈ S, ‖y‖ ≤ 1 := by
    intro y hy
    rcases hy with rfl | rfl <;>
      rw [pi_norm_le_iff_of_nonneg zero_le_one] <;>
      intro _ <;> norm_num
  have h0 : (0 : Fin 1 → ℝ) ∈ convexHull ℝ S := by
    have hcomb : (1 / 2 : ℝ) • (fun _ : Fin 1 => (-1 : ℝ)) +
        (1 / 2 : ℝ) • (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
      ext _; norm_num
    rw [← hcomb]
    exact (convex_convexHull ℝ S)
      (subset_convexHull ℝ S (Set.mem_insert_self _ _))
      (subset_convexHull ℝ S (Set.mem_insert_of_mem _ rfl))
      (by norm_num) (by norm_num) (by norm_num)
  exact approx_caratheodory_linf hS h0 zero_lt_one

/-- Concrete witness for `signCube_approx_caratheodory_lower_bound` at `m = 2`: any singleton
approximation to the barycenter incurs `ℓ_∞` error at least `1`. -/
example :
    ∃ (S : Finset (Fin (2 ^ 2) → ℝ)) (x : Fin (2 ^ 2) → ℝ),
      S.card = 2 ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ 2) → ℝ)) ∧
      ∀ y ∈ S, 1 ≤ ‖x - y‖ := by
  obtain ⟨S, x, hcard, hnorm, hx, hlb⟩ :=
    signCube_approx_caratheodory_lower_bound (m := 2) (by decide)
  refine ⟨S, x, hcard, hnorm, hx, fun y hy => ?_⟩
  have h := hlb {y} y ‖x - y‖
    (by simpa [Set.singleton_subset_iff] using hy)
    (subset_convexHull ℝ _ (by simp))
    le_rfl
  norm_num at h
  exact h

/-- Concrete witness for `walsh_approx_caratheodory_lower_bound` at `r = 2` (`n = 4`): any
singleton approximation to the barycenter satisfies `3 / 4 ≤ ‖x - y‖ ^ 2`. -/
example :
    ∃ (S : Finset (Fin (2 ^ 2) → ℝ)) (x : Fin (2 ^ 2) → ℝ),
      S.card = 4 ∧ (∀ y ∈ S, ‖y‖ ≤ 1) ∧ x ∈ convexHull ℝ (S : Set (Fin (2 ^ 2) → ℝ)) ∧
      ∀ y ∈ S, (3 / 4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨S, x, hcard, hnorm, hx, hlb⟩ := walsh_approx_caratheodory_lower_bound 2
  refine ⟨S, x, hcard, hnorm, hx, fun y hy => ?_⟩
  have h := (hlb {y} y ‖x - y‖
    (by simpa [Set.singleton_subset_iff] using hy)
    (subset_convexHull ℝ _ (by simp))
    le_rfl).2
  norm_num at h
  linarith

end CslibFrontierTests.ApproximateCaratheodory
