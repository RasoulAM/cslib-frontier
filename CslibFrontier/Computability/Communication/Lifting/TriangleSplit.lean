/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Finset.Quantile

/-!
# Splitting a rectangle covered by two triangles

If every pair of a rectangle lies in one of two triangles `a₁ x < b₁ y` or `a₂ x < b₂ y`, a
median of `a₁` yields a subrectangle inside a single triangle that keeps at least half of each
side. This half-by-half extraction is the descent step of the library's DAG lifting proofs
through triangle DAGs, the protocol model of [GargGoosKamathSokolov2020, Sections 6.2 and 7.2].
It does not depend on the gadget or the search problem.

## Main results

* `Cslib.Communication.Lifting.exists_subrectangle_of_triangle_union`: the half-size
  subrectangle inside one of the two triangles.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Finset

/-- A binary triangle cover admits a monochromatic subrectangle retaining
at least half of each side. -/
theorem exists_subrectangle_of_triangle_union {X Y : Type*}
    {P₀ : Finset X} {Q₀ : Finset Y} (a₁ a₂ : X → ℤ) (b₁ b₂ : Y → ℤ)
    (hcov : ∀ x ∈ P₀, ∀ y ∈ Q₀, a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    ∃ (useFirst : Bool) (A' : Finset X) (B' : Finset Y),
      A' ⊆ P₀ ∧ B' ⊆ Q₀ ∧ P₀.card ≤ 2 * A'.card ∧ Q₀.card ≤ 2 * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', (if useFirst then a₁ x < b₁ y else a₂ x < b₂ y) := by
  classical
  rcases P₀.eq_empty_or_nonempty with rfl | hP₀
  · exact ⟨true, ∅, Q₀, empty_subset _, Subset.rfl, by simp, by omega, by simp⟩
  obtain ⟨p, -, hle_θ, hge_θ⟩ := P₀.exists_median hP₀ a₁
  generalize a₁ p = θ at hle_θ hge_θ
  by_cases hQ1 : Q₀.card ≤ 2 * (Q₀.filter fun y => θ < b₁ y).card
  · refine ⟨true, P₀.filter (fun x => a₁ x ≤ θ), Q₀.filter (fun y => θ < b₁ y),
      filter_subset _ _, filter_subset _ _, hle_θ, hQ1, fun x hx y hy => ?_⟩
    simp only [↓reduceIte]
    exact lt_of_le_of_lt (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · have hQpart : (Q₀.filter fun y => θ < b₁ y).card +
        (Q₀.filter fun y => b₁ y ≤ θ).card = Q₀.card := by
      simpa only [not_lt] using card_filter_add_card_filter_not (s := Q₀) (fun y => θ < b₁ y)
    refine ⟨false, P₀.filter (fun x => θ ≤ a₁ x), Q₀.filter (fun y => b₁ y ≤ θ),
      filter_subset _ _, filter_subset _ _, hge_θ, by omega, fun x hx y hy => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    rcases hcov x hx'.1 y hy'.1 with h1 | h2
    · exact absurd h1 (by omega)
    · exact h2

end Cslib.Communication.Lifting
