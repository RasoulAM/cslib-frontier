/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.Order

/-!
# Possibility for variables that do not interact

Each variable `i` has a possibility profile `π i`, which gives each of its values a degree of
possibility. If the variables do not interact, the possibility of an assignment `x` is the infimum
of the possibilities of its values `x i`, and the possibility of a set of assignments is the
supremum of the possibilities of its members ([Klir2006][Klir2006], Section 5.2).
`Cslib.Order.possibility π S` is this degree for the set `S`.

For finitely many variables, linearly ordered degrees and `α < ⊤`, everything outside `S` has
possibility at most `α` if and only if `S` contains every assignment whose values all have
possibility above `α` (`Cslib.Order.possibility_compl_le_iff`). So a bound on the possibility of
failure is success on a box, the product of the cuts of the profiles.

## Relation to the source

Klir calls `π i` a basic possibility function, and its values in decreasing order a possibility
profile (Section 5.2.1). The possibility of a set is the maximum of this function on finite sets
(Equation (5.3)) and the supremum on infinite sets (Section 5.2.5), with values in `[0, 1]`, and
the joint function is defined for two variables. Here the values are in any complete lattice, which
is a linear order for the equivalence, and there may be any number of variables. Klir requires the
maximum of the function to be `1` (Equation (5.4)), or its supremum on infinite sets (Section
5.2.5). Here it need not be. For functions that meet this, possibility at most `α` for the
complement of `S` says that `S` has necessity at least `1 - α` (Equation (5.1)). The equivalence
with a box is not stated in the cited sections.

## References

* [Klir, *Uncertainty and Information: Foundations of Generalized Information Theory*][Klir2006],
  Section 5.2: Equations (5.1), (5.3), (5.4) and (5.19), and Sections 5.2.1 and 5.2.5.
-/

public section

namespace Cslib.Order

variable {ι L : Type*} {X : ι → Type*}

/-- The possibility of a set `S` of assignments, if the variables have the possibility profiles `π`
and do not interact: the supremum over `x ∈ S` of the infimum of the possibilities of the values
`x i` ([Klir2006][Klir2006], Section 5.2.5 and Equation (5.19)). The profiles need not be
normalized. -/
noncomputable def possibility [CompleteLattice L] (π : ∀ i, X i → L) (S : Set (∀ i, X i)) : L :=
  ⨆ x ∈ S, ⨅ i, π i (x i)

/-- A set has possibility at most `α` if and only if each of its assignments has. -/
theorem possibility_le_iff [CompleteLattice L] {π : ∀ i, X i → L} {S : Set (∀ i, X i)} {α : L} :
    possibility π S ≤ α ↔ ∀ x ∈ S, ⨅ i, π i (x i) ≤ α :=
  iSup₂_le_iff

/-- The complement of `S` has possibility at most `α` if and only if `S` contains the product of the
cuts of the profiles above `α`. Without variables this needs `α < ⊤`. -/
theorem possibility_compl_le_iff [CompleteLinearOrder L] [Finite ι] {π : ∀ i, X i → L}
    {S : Set (∀ i, X i)} {α : L} (hα : α < ⊤) :
    possibility π Sᶜ ≤ α ↔ {x | ∀ i, α < π i (x i)} ⊆ S := by
  have hcut (x : ∀ i, X i) : α < ⨅ i, π i (x i) ↔ ∀ i, α < π i (x i) := by
    cases isEmpty_or_nonempty ι
    · simpa using hα
    · exact Finite.lt_ciInf_iff
  simp only [possibility_le_iff, Set.mem_compl_iff]
  exact forall_congr' fun x => by rw [← not_lt, hcut, not_imp_not]; rfl

end Cslib.Order
