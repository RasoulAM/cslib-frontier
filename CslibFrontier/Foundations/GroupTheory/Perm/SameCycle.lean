/-
Copyright (c) 2026 Win Wang, Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang, Vincent Liew, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/GroupTheory/Perm/Cycle/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Induction along the cycles of a permutation

Two points of one cycle of a permutation `g` are related by every equivalence that relates
each point to its image under `g`. No finiteness is needed: the proof is by induction on
the integer power that takes one point to the other. The other statements are its cases
for the cycles of a second permutation, for a function and for a predicate.

For finite types, `Equiv.Perm.SameCycle.map_of_semiconj` is the case of the relation
pulled back along a semiconjugacy.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.SameCycle.rel_of_equivalence`: the induction.
* `Cslib.ForMathlib.Equiv.Perm.SameCycle.of_forall_sameCycle_apply`: a permutation that
  moves every point within its cycle of `σ` has its cycles inside the cycles of `σ`.
* `Cslib.ForMathlib.Equiv.Perm.apply_eq_of_sameCycle`: a function that a permutation
  preserves is constant on each of its cycles.
* `Cslib.ForMathlib.Equiv.Perm.SameCycle.iff_of_forall_apply_iff`: the same for a predicate.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

variable {α β : Type*}

/-- An equivalence relation that relates every point to its image under a permutation
relates the points of every cycle of the permutation. -/
theorem SameCycle.rel_of_equivalence {g : Perm α} {x y : α} (h : g.SameCycle x y)
    {r : α → α → Prop} (hr : Equivalence r) (step : ∀ u, r u (g u)) : r x y := by
  obtain ⟨i, rfl⟩ := h
  exact zpow_induction_left (P := fun a : Perm α => r x (a x)) (hr.refl x)
    (fun a ha => hr.trans ha (step (a x)))
    (fun a ha => hr.trans ha (hr.symm (by simpa using step (g⁻¹ (a x))))) i

/-- If `ρ` moves every point within its `σ`-cycle, then every `ρ`-cycle lies inside a
`σ`-cycle. -/
theorem SameCycle.of_forall_sameCycle_apply {σ ρ : Perm α} (h : ∀ y, σ.SameCycle y (ρ y))
    {y z : α} (hyz : ρ.SameCycle y z) : σ.SameCycle y z :=
  SameCycle.rel_of_equivalence hyz (SameCycle.equivalence σ) h

/-- A function that is invariant under `π` is constant on the orbits of `π`. -/
theorem apply_eq_of_sameCycle {π : Perm α} {f : α → β} (hf : ∀ r, f (π r) = f r)
    {x y : α} (h : π.SameCycle x y) : f x = f y :=
  SameCycle.rel_of_equivalence h (r := fun a b => f a = f b)
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ fun u => (hf u).symm

/-- A predicate that a permutation preserves is constant on every cycle. -/
theorem SameCycle.iff_of_forall_apply_iff {g : Perm α} {p : α → Prop}
    (hp : ∀ x, p (g x) ↔ p x) {x y : α} (h : g.SameCycle x y) : p x ↔ p y :=
  SameCycle.rel_of_equivalence h (r := fun a b => p a ↔ p b)
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ fun u => (hp u).symm

end Cslib.ForMathlib.Equiv.Perm
