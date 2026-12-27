/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LiveIndex
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.MarkLoop

/-!
# Indexing the vertices reachable from a set of roots

After convergence the scatter workspace is free. Reuse its first three
blocks for the two address maps and the prefix sum scratch. The search
reads the root labels at initialization. Only the descriptor columns
must remain available throughout the loop.

## Main results

* `Marking.Layout.fromRoots_spec` computes all retained addresses and
  preserves the original graph.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM

namespace Marking.Layout

variable {n M P w extra d : ℕ} {rule : WriteRule} (l : Layout n M extra)

/-- Keep the ranks and original addresses side by side at the start of
the former scatter workspace. -/
@[expose] def index : LiveIndex n M where
  ranks := l.next
  origin := ⟨l.arena.base + n, by have := l.arena.bounds; omega⟩
  disjoint := Block.cells_disjoint_of_before le_rfl

/-- Temporary words for constructing the index. -/
private def temp : Block n M :=
  ⟨l.arena.base + 2 * n, by have := l.arena.bounds; omega⟩

private theorem within :
    l.index.cells ∪ Set.range l.temp.cell ⊆ Set.range l.arena.cell := by
  intro a h
  simp only [LiveIndex.cells, Set.mem_union, index, temp, next, Block.mem_range_cell] at h
  rw [Block.mem_range_cell]
  omega

/-- Propagate from multiple roots and index the union in vertex order. -/
def fromRoots (table : BinaryPeelingLayout n M) (roots : Fin n → Fin M)
    (backend : l.Scatter rule P w) : Program P :=
  (l.markFrom table roots backend).seq (l.index.build l.marks l.temp)

/-- Measured phases of a compaction, including all memory writes. -/
@[expose] def limit (n M d : ℕ) (scatter : Usage) :=
  (markLimit n M d scatter).thenDo (LiveIndex.limit n M)

variable {s : Signature} {mem : Memory M w} {table : BinaryPeelingLayout s.size M}
  (l : Layout s.size M extra)

theorem fromRoots_spec (roots : Fin s.size → Fin M) (keep : Fin s.size → Bool)
    {starts : Fin s.size → Prop} (backend : l.Scatter rule P w)
    (width : M ≤ 2 ^ w) (lanes : s.size * 3 ≤ P) (size : 2 ≤ s.size)
    (safe : Disjoint l.cells table.descriptorCells) (desc : Describes table mem s.edges)
    (seeded : ∀ i, (mem (roots i)).val = i.val ↔ starts i)
    (cover : ∀ i, Marked s starts i → Wave s starts d i)
    (bits : ∀ i, keep i = true ↔ Marked s starts i) :
    (l.fromRoots table roots backend).FramedSpec rule mem l.cells
      (limit s.size M d backend.limit) (l.index.Maps keep) := by
  have separate : Disjoint (Set.range l.index.ranks.cell) (Set.range l.temp.cell) :=
    Block.cells_disjoint_of_before (by dsimp [index, next, temp]; omega)
  have mark := l.markFrom_spec roots keep backend width lanes size safe desc
    seeded cover bits
  obtain ⟨mid, execute, frame, cost, marked⟩ := mark
  obtain ⟨out, build, written, charged, live⟩ :=
    l.index.build_maps (P := P) l.marks l.temp
      (by omega) width separate (l.sep_marks.symm.mono_left
        ((Set.union_subset_union_left _ Set.subset_union_left).trans l.within)) marked rule
  exact ⟨_, Program.run_seq execute build, frame.trans (written.mono (l.within.trans l.arena_in)),
    Usage.thenDo_mono cost charged, live⟩

end Marking.Layout

end Cslib.LambdaCalculus.HindleyMilner
