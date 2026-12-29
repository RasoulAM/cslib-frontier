/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Order/Irreducible.lean`, `WellFoundedLT` section)

public import CslibFrontier.Init
public import Mathlib.Order.Irreducible

/-!
# Unique covers of irreducible elements in well-founded semilattices

In a meet-semilattice with a well-founded strict order (`WellFoundedLT`), every meet-irreducible
element `x` (`InfIrred x`) admits a unique least strictly greater element
(`Cslib.ForMathlib.InfIrred.exists_unique_cover`). This requires neither a top element nor
finiteness; in particular, it applies to every finite `SemilatticeInf`.

## Main results

* `Cslib.ForMathlib.InfIrred.exists_unique_cover`: every `InfIrred` element in a
  `SemilatticeInf` with `WellFoundedLT` has a unique least strict upper bound.
-/

public section

namespace Cslib.ForMathlib

/-- In a meet-semilattice with `WellFoundedLT`, every meet-irreducible element `x` has a unique
least strictly greater element (its unique upper cover). -/
theorem InfIrred.exists_unique_cover {L : Type*} [SemilatticeInf L] [WellFoundedLT L]
    {x : L} (hx : InfIrred x) :
    ∃! y : L, x < y ∧ ∀ z : L, x < z → y ≤ z := by
  obtain ⟨y, hxy, hymin⟩ := wellFounded_lt.has_min {z : L | x < z} (not_isMax_iff.mp hx.1)
  have hle : ∀ z : L, x < z → y ≤ z := fun z hxz => by
    have hlt : x < y ⊓ z := lt_of_le_of_ne (le_inf hxy.le hxz.le) fun heq =>
      (hx.2 heq.symm).elim hxy.ne' hxz.ne'
    exact inf_eq_left.mp (inf_le_left.eq_of_not_lt (hymin _ hlt))
  exact ⟨y, ⟨hxy, hle⟩, fun y' ⟨hxy', hle'⟩ => (hle' y hxy).antisymm (hle y' hxy')⟩

end Cslib.ForMathlib

end
