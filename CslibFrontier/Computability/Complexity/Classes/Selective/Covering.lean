/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Selective

/-!
# Covering relations of Boolean selectors

An instance covers another when the selector picks it in at least one of the two argument orders.
Covering is reflexive and total. If the covered instance is a member of the selected language,
so is the instance that covers it.

## Main definitions

* `Cslib.Complexity.selectorCovers`: the total covering relation induced by a Boolean selector.

## Main results

* `Cslib.Complexity.selectorCovers_total`: at least one of any two instances covers the other.
* `Cslib.Complexity.selectorCovers_mem`: covering propagates membership.
-/

public section

namespace Cslib.Complexity

/-- With respect to a Boolean selector `g`, `x` *covers* `y` when `g` picks `x` from `(x, y)` or
picks `x` from `(y, x)`. -/
@[expose] def selectorCovers {α : Type*} (g : α × α → Bool) (x y : α) : Bool :=
  g (x, y) || !g (y, x)

/-- Every instance covers itself. -/
theorem selectorCovers_refl {α : Type*} (g : α × α → Bool) (x : α) :
    selectorCovers g x x = true := by
  cases h : g (x, x) <;> simp [selectorCovers, h]

/-- Covering is total: between any two instances, at least one covers the other. -/
theorem selectorCovers_total {α : Type*} (g : α × α → Bool) (x y : α) :
    selectorCovers g x y = true ∨ selectorCovers g y x = true := by
  cases h : g (x, y) <;> simp [selectorCovers, h]

/-- If `g` is a Boolean selector for `A`, covering propagates membership in `A` downward. -/
theorem selectorCovers_mem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hcov : selectorCovers g x y = true) (hy : y ∈ A) : x ∈ A := by
  unfold selectorCovers at hcov
  cases hxy : g (x, y)
  · simp only [hxy, Bool.false_or, Bool.not_eq_true'] at hcov
    simpa [hcov] using hsel y x (.inl hy)
  · simpa [hxy] using hsel x y (.inr hy)

/-- Contrapositive of `selectorCovers_mem`: non-membership propagates upward along covering. -/
theorem selectorCovers_notMem {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hcov : selectorCovers g x y = true) (hx : x ∉ A) : y ∉ A :=
  fun hy => hx (selectorCovers_mem hsel hcov hy)

/-- Mutually covering instances have identical membership in `A`. -/
theorem selectorCovers_iff {α : Type*} {A : Set α} {g : α × α → Bool}
    (hsel : ∀ x y, x ∈ A ∨ y ∈ A → (if g (x, y) then x else y) ∈ A)
    {x y : α} (hxy : selectorCovers g x y = true) (hyx : selectorCovers g y x = true) :
    x ∈ A ↔ y ∈ A :=
  ⟨selectorCovers_mem hsel hyx, selectorCovers_mem hsel hxy⟩

end Cslib.Complexity
