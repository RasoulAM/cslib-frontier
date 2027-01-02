/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Maximum recurring score

A finite automaton can track recurring states. A game with infinitely many vertices and
bounded natural priorities can instead track the priorities themselves. In both cases the
largest recurring score occurs arbitrarily late and bounds every sufficiently late score.
-/

public section

open Finset

namespace Cslib.ForMathlib.Finset

open scoped Classical in
/-- If a sequence eventually stays in a finite set, the maximum score of its recurring
elements is attained arbitrarily late and eventually bounds all scores. The ambient type
may be infinite. Without finite support, even the sequence `x n = n` has no recurring value. -/
theorem sup_recurrent_spec {α β : Type*} [LinearOrder β] [OrderBot β]
    (s : Finset α) (x : ℕ → α) (f : α → β) (hs : ∃ N, ∀ k ≥ N, x k ∈ s) :
    ∃ p, p = (s.filter fun v => ∀ N, ∃ k ≥ N, x k = v).sup f ∧
      (∀ N, ∃ k ≥ N, f (x k) = p) ∧ ∃ N, ∀ k ≥ N, f (x k) ≤ p := by
  let I := s.filter fun v => ∀ N, ∃ k ≥ N, x k = v
  have hex : ∀ v, ∃ M, ∀ k ≥ M, x k = v → ∀ N, ∃ j ≥ N, x j = v := by
    intro v
    by_cases h : ∀ N, ∃ j ≥ N, x j = v
    · exact ⟨0, fun _ _ _ => h⟩
    simp only [not_forall, not_exists, not_and] at h
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun k hk he => absurd he (hM k hk)⟩
  obtain ⟨bound, hbound⟩ := Classical.axiomOfChoice hex
  obtain ⟨N, hN⟩ := hs
  have hI : ∀ k ≥ max N (s.sup bound), x k ∈ I := by
    intro k hk
    have hm := hN k (le_trans (le_max_left _ _) hk)
    have hb : bound (x k) ≤ k :=
      le_trans (le_sup (f := bound) hm) (le_trans (le_max_right _ _) hk)
    exact mem_filter.mpr ⟨hm, hbound (x k) k hb rfl⟩
  obtain ⟨v, hv, heq⟩ := exists_mem_eq_sup I ⟨_, hI _ le_rfl⟩ f
  refine ⟨I.sup f, rfl, fun N => ?_, max N (s.sup bound),
    fun k hk => le_sup (f := f) (hI k hk)⟩
  obtain ⟨k, hk, hkv⟩ := (mem_filter.mp hv).2 N
  exact ⟨k, hk, by rw [hkv, heq]⟩

end Cslib.ForMathlib.Finset
