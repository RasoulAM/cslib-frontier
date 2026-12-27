/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.GraphOutput
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.SortedScatter

/-!
# Storage for a parallel reachability wave

Preserve the original tags, child columns and selected root. Separate the
previous marks and the loop flag from the proposal columns and the new
marks. A minimum scatter needs no further space. An exclusive scatter can
use the suffix for its record sort.

## Main results

* `Marking.Layout` gives consecutive addresses for the wave.
* `Marking.Layout.in_arena` locates all scatter writes.
* `Marking.Source.keep` preserves the original graph through scratch writes.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.ComponentLabeling.MinimumScatter

open TermRewriting.RankedTermGraph.Parallel

section

variable {n M w : ℕ} {mem : Memory M w}

/-- Contents of the three immutable descriptor columns. The two child
columns need only agree on nodes tagged as arrows. -/
@[expose] def Describes (table : BinaryPeelingLayout n M) (mem : Memory M w)
    (edges : Arrows n) : Prop :=
  ∀ i, match edges i with
  | none => (mem (table.tag.cell i)).val = 0
  | some (j, k) => (mem (table.tag.cell i)).val = 1 ∧
      (mem (table.left.cell i)).val = j.val ∧ (mem (table.right.cell i)).val = k.val

theorem Describes.of_reads {table : BinaryPeelingLayout n M} {Base : Type*}
    {g : TermRewriting.RankedTermGraph (typeLanguage Base) (Fin n)}
    (reads : BinaryGraphReads table mem g TypeSymbol.arrow) :
    Describes table mem (table.children mem) := by
  intro i
  rcases reads i with ⟨_, zero⟩ | ⟨args, _, one, left, right⟩
  · simp [BinaryPeelingLayout.children, zero]
  · simp only [BinaryPeelingLayout.children, one, left, right, ite_true,
      dite_eq_left (And.intro (args 0).isLt (args 1).isLt), and_self]

/-- Writing outside the descriptor columns leaves the graph readable. -/
theorem Describes.keep {table : BinaryPeelingLayout n M} {edges : Arrows n}
    {m : Memory M w} {writes : Set (Fin M)} (h : Describes table mem edges)
    (frame : Modifies writes mem m) (safe : Disjoint writes table.descriptorCells) :
    Describes table m edges := by
  have eq := frame.eqOn safe
  intro i
  have tag := eq (show table.tag.cell i ∈ table.descriptorCells from .inl (.inl ⟨i, rfl⟩))
  have left := eq (show table.left.cell i ∈ table.descriptorCells from .inl (.inr ⟨i, rfl⟩))
  have right := eq (show table.right.cell i ∈ table.descriptorCells from .inr ⟨i, rfl⟩)
  rw [tag, left, right]
  exact h i

end

namespace Marking

variable {n M w extra : ℕ}

/-- A solver graph and a word pointing at one of its vertices. -/
structure Source (n M : ℕ) where
  /-- Original descriptors. -/
  table : BinaryPeelingLayout n M
  /-- A root label in the solver's output column. -/
  root : Fin M

namespace Source

variable (src : Source n M)

/-- All words needed to recover the graph and this particular result. -/
@[expose] def cells := src.table.descriptorCells ∪ {src.root}

/-- The immutable descriptor rows and the selected class label. -/
@[expose] def Reads (s : Signature) (src : Source s.size M) (m : Memory M w) :=
  Describes src.table m s.edges ∧ (m src.root).val = s.root.val

theorem keep {s : Signature} {src : Source s.size M} {m m' : Memory M w}
    {writes : Set (Fin M)} (h : Reads s src m) (frame : Modifies writes m m')
    (safe : Disjoint writes src.cells) : Reads s src m' := by
  have root := frame.eqOn safe (show src.root ∈ src.cells from .inr rfl)
  exact ⟨h.1.keep frame (safe.mono_right Set.subset_union_left),
    (congrArg Subtype.val root).trans h.2⟩

end Source

/-- Total space for the marks, the reduction, the scatter and its scratch. -/
@[expose] def words (n extra : ℕ) := n + 2 ^ Nat.clog 2 n + (7 * n + extra)

/-- A contiguous workspace. The parameter `extra` is the sort's temporary space. -/
structure Layout (n M extra : ℕ) where
  /-- Address at which the first mark is stored. -/
  base : ℕ
  /-- All writes stay below this endpoint. -/
  capacity : base + words n extra ≤ M

namespace Layout

variable (l : Layout n M extra)

/-- The whole workspace. -/
@[expose] def space : Block (words n extra) M := ⟨l.base, l.capacity⟩

/-- Set of all writable words. -/
@[expose] def cells := Set.range l.space.cell

/-- Previous layer of marks. -/
@[expose] def marks : Block n M :=
  ⟨l.base, (Nat.add_le_add_left
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans l.capacity⟩

/-- Reduction scratch for the test that any new vertex has been reached. -/
@[expose] def flags : Block (2 ^ Nat.clog 2 n) M :=
  ⟨l.base + n, by have h := l.capacity; unfold words at h; omega⟩

/-- A zero here indicates no change. -/
@[expose] def flag := l.flags.cell ⟨0, Nat.two_pow_pos _⟩

/-- Space for a wave's output, proposals and optional sort. -/
@[expose] def arena : Block (7 * n + extra) M :=
  ⟨l.base + n + 2 ^ Nat.clog 2 n, by simpa only [words, Nat.add_assoc] using! l.capacity⟩

/-- The output marks are written here before the comparison. -/
@[expose] def next : Block n M :=
  ⟨l.arena.base, by have := l.arena.bounds; omega⟩

/-- Three proposals per row. -/
@[expose] def columns : Columns (n * 3) M :=
  ⟨⟨l.arena.base + n, by have := l.arena.bounds; omega⟩,
    ⟨l.arena.base + 4 * n, by have := l.arena.bounds; omega⟩⟩

/-- Space reserved for the exclusive scatter's sort. -/
@[expose] def scratch : Block extra M :=
  ⟨l.arena.base + 7 * n, by simpa only [Nat.add_assoc] using! l.arena.bounds⟩

theorem in_arena :
    l.columns.cells ∪ Set.range l.scratch.cell ∪ Set.range l.next.cell ⊆
      Set.range l.arena.cell := by
  intro a h
  simp only [Columns.cells, columns, scratch, next, Set.mem_union, Block.mem_range_cell] at h
  rw [Block.mem_range_cell]
  omega

theorem marks_in : Set.range l.marks.cell ⊆ l.cells :=
  Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _)

theorem flags_in : Set.range l.flags.cell ⊆ l.cells :=
  Block.cells_subset_of_bounds (Nat.le_add_right _ _) (by dsimp [flags, space, words]; omega)

theorem arena_in : Set.range l.arena.cell ⊆ l.cells :=
  Block.cells_subset_of_bounds ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (by dsimp [arena, space, words]; omega)

theorem sep_columns :
    Disjoint (Set.range l.columns.target.cell) (Set.range l.columns.candidate.cell) :=
  Block.cells_disjoint_of_before (by dsimp [columns]; omega)

theorem sep_scratch : Disjoint l.columns.cells (Set.range l.scratch.cell) := by
  rw [Columns.cells, Set.disjoint_union_left]
  constructor <;> apply Block.cells_disjoint_of_before <;> dsimp [columns, scratch] <;> omega

theorem sep_marks : Disjoint (Set.range l.marks.cell) (Set.range l.arena.cell) :=
  Block.cells_disjoint_of_before (Nat.le_add_right _ _)

theorem sep_flags : Disjoint (Set.range l.flags.cell) (Set.range l.arena.cell) :=
  Block.cells_disjoint_of_before le_rfl

theorem sep_flag_mark : Disjoint (Set.range l.marks.cell) (Set.range l.flags.cell) :=
  Block.cells_disjoint_of_before le_rfl

/-- The two scatter backends can be plugged into the same wave. -/
abbrev Scatter (rule : WriteRule) (P w : ℕ) :=
  Backend l.columns l.next (Set.range l.arena.cell) rule P w

end Layout

end Marking

end Cslib.LambdaCalculus.HindleyMilner
