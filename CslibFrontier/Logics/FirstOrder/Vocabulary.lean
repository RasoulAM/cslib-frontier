/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.ModelTheory.Basic

/-!
# Enumerating the relation symbols of a language

A vocabulary fixes the order of the relation tables, not the order of tuples within
each table or how the tables are separated. For example, a unary symbol followed by a
binary one specifies tables of lengths `n` and `n ^ 2` on a universe of size `n`.

## Main definitions

* `Cslib.Logic.Vocabulary`: a finite enumeration of relation symbols.
* `Cslib.Logic.Vocabulary.index`, `Cslib.Logic.Vocabulary.arity`: the position of a
  symbol and the arity of the symbol at a position.
* `Cslib.Logic.Vocabulary.maxArity`: a positive bound, even for the empty vocabulary.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], §2.1.
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], §6.1.
-/

public section

universe u v

open FirstOrder

namespace Cslib.Logic

/-- A **vocabulary**: an enumeration of the relation symbols of a language, with their arities.
It fixes the order of the truth tables in encoded structures. -/
structure Vocabulary (L : Language.{u, v}) where
  /-- The number of relation symbols. -/
  count : ℕ
  /-- The enumeration of the relation symbols. -/
  symbol : Fin count ≃ Σ n, L.Relations n

namespace Vocabulary

variable {L : Language.{u, v}} (v : Vocabulary L)

/-- The position of the table of a relation symbol. -/
@[expose] def index (r : Σ n, L.Relations n) : ℕ :=
  v.symbol.symm r

/-- The table index of any relation symbol `r` is strictly less than `v.count`. -/
theorem index_lt (r : Σ n, L.Relations n) : v.index r < v.count :=
  (v.symbol.symm r).isLt

/-- The arity of the relation symbol at a position. -/
@[expose] def arity (i : Fin v.count) : ℕ :=
  (v.symbol i).1

/-- One more than the largest relation arity of `v`: a positive upper bound on all relation
arities of `v`. -/
@[expose] def maxArity : ℕ :=
  Finset.univ.sup v.arity + 1

theorem one_le_maxArity : 1 ≤ v.maxArity :=
  Nat.le_add_left 1 _

theorem arity_le_maxArity (i : Fin v.count) : v.arity i ≤ v.maxArity :=
  (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_right _ 1)

end Vocabulary

end Cslib.Logic
