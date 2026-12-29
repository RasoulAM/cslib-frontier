/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.Instructions

/-!
# Named tables in shared memory

A family of tables is a block of memory for every name, with pairwise disjoint cells.
A view `ρ : ι → ℕ → ℕ` gives the entries of every table, and `Tables.Holds` says that a
memory holds a view. A view is not constrained outside the lengths of the tables.

## Main definitions

* `Cslib.PRAM.Tables`: named tables, disjoint blocks of memory.
* `Cslib.PRAM.Tables.Holds`: a memory holds the tables of a view.

## Main results

* `Cslib.PRAM.Tables.cell_eq_iff`: a cell belongs to one entry of one table.
-/

public section

namespace Cslib.PRAM

variable {ι : Type*} {len : ι → ℕ} {M w : ℕ}

/-- Named tables in an `M`-word memory: table `a` is a block of `len a` words, and
different tables do not overlap. -/
structure Tables (len : ι → ℕ) (M : ℕ) where
  /-- The block of a table. -/
  block (a : ι) : Block (len a) M
  /-- Different tables do not overlap. -/
  disjoint : Pairwise fun a b =>
    Disjoint (Set.range (block a).cell) (Set.range (block b).cell)

namespace Tables

variable (T : Tables len M)

/-- A cell belongs to one entry of one table. -/
theorem cell_eq_iff {a b : ι} {x : Fin (len a)} {y : Fin (len b)} :
    (T.block a).cell x = (T.block b).cell y ↔ a = b ∧ x.val = y.val := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      exact ⟨rfl, congrArg Fin.val ((T.block a).cell_injective h)⟩
    · exact (Set.disjoint_left.1 (T.disjoint hab) ⟨x, rfl⟩ ⟨y, h.symm⟩).elim
  · rintro ⟨rfl, hxy⟩
    rw [Fin.ext hxy]

/-- The memory holds the tables of the view `ρ`. Values of `ρ` at indices outside a table
are not constrained. -/
@[expose] def Holds (ρ : ι → ℕ → ℕ) (memory : Memory M w) : Prop :=
  ∀ a (x : Fin (len a)), (memory ((T.block a).cell x)).val = ρ a x

end Tables

end Cslib.PRAM
