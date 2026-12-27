/-
Copyright (c) 2026 Uladzislau Artsemyeu, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Fintype.Option

/-!
# Extension-closed families of partial assignments

Fixing the same set of coordinates to the same values preserves the extension
relation. Both switching and formula shrinkage use events that remain true
when more coordinates are fixed.

## Main definitions

* `Cslib.BitString.PartialAssignment.IsFilter`: a finite family closed under extension.

## Main results

* `Extends.assign` preserves extension when overwriting a common set of coordinates.
* `fill_assign_piecewise` evaluates a completion after fixing free coordinates.
* `isFilter_univ` and `isFilter_inter` give the full family and closure under intersection.

## References

* [J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*][Hastad1998], Definition 2.1.
-/

public section

namespace Cslib.BitString.PartialAssignment

open Finset

variable {ι : Type*} {ρ σ : PartialAssignment ι}

/-- Fixing the same coordinates to the same values preserves extension. -/
theorem Extends.assign [DecidableEq ι] (h : σ.Extends ρ) (S : Finset ι) (a : ι → Bool) :
    (σ.assign S a).Extends (ρ.assign S a) := by
  intro i b hb
  by_cases hi : i ∈ S
  · simpa [hi] using hb
  · rw [assign_of_notMem hi] at hb ⊢
    exact h _ _ hb

/-- After fixing free coordinates in `S` to `a`, completion from `x` reads
`a` on `S` and `x` on the remaining free coordinates. -/
theorem fill_assign_piecewise [Fintype ι] [DecidableEq ι] {S : Finset ι} (hs : S ⊆ ρ.free)
    (a x : ι → Bool) : (ρ.assign S a).fill x = ρ.fill (S.piecewise a x) := by
  funext i
  by_cases hi : i ∈ S
  · simp [fill, hi, mem_free.mp (hs hi)]
  · simp [fill, hi]

/-- A family of partial assignments is a *filter* [Håstad][Hastad1998], Definition 2.1,
if it contains every extension of each of its members. -/
@[expose] def IsFilter (Δ : Finset (PartialAssignment ι)) : Prop :=
  ∀ ⦃ρ σ : PartialAssignment ι⦄, ρ ∈ Δ → σ.Extends ρ → σ ∈ Δ

theorem isFilter_univ [Fintype ι] [DecidableEq ι] :
    IsFilter (univ : Finset (PartialAssignment ι)) :=
  fun _ _ _ _ => mem_univ _

theorem isFilter_inter [DecidableEq (PartialAssignment ι)] {Δ₁ Δ₂ : Finset (PartialAssignment ι)}
    (h₁ : IsFilter Δ₁) (h₂ : IsFilter Δ₂) : IsFilter (Δ₁ ∩ Δ₂) := fun _ _ hρ hext =>
  mem_inter.mpr ⟨h₁ (mem_inter.mp hρ).1 hext, h₂ (mem_inter.mp hρ).2 hext⟩

end Cslib.BitString.PartialAssignment
