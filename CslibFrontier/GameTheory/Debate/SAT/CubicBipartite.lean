/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

/-!
# Cubic bipartite relations

`CubicBipartite` gives the two degree conditions for a relation between two copies of
`Fin N`. The switch counts and the construction of a sparse parity formula both use
these conditions [HeckettCostaWaldchen2026, Section 3 and Appendix A].

The filter characterization lets switching and counting use any adjacency decisions.

## Main definitions

* `CubicBipartite`

## Main results

* `cubicBipartite_iff_card_filter`

## References

* [HeckettCostaWaldchen2026, A.1, p. 31]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset

variable {N : ℕ}

variable (G : Fin N → Fin N → Prop)

/-- `CubicBipartite G` says that every row of `G` has exactly three neighbors and every column
has exactly three neighbors. -/
@[expose] def CubicBipartite : Prop :=
  (∀ i, Set.ncard {a | G i a} = 3) ∧ (∀ a, Set.ncard {i | G i a} = 3)

/-- With any adjacency decision procedure, the two degree conditions are the
cardinalities of the filtered rows and columns. -/
theorem cubicBipartite_iff_card_filter [∀ i a, Decidable (G i a)] :
    CubicBipartite G ↔ (∀ i, #{a | G i a} = 3) ∧ (∀ a, #{i | G i a} = 3) := by
  have count (p : Fin N → Prop) [DecidablePred p] :
      Set.ncard {x | p x} = #{x | p x} := by
    rw [← Finset.coe_filter_univ p, Set.ncard_coe_finset]
  simp only [CubicBipartite, count]

end Cslib.GameTheory.Debate.SAT
