/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.IndexedRead
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Moving records between memory blocks

A gather reads the indices and source values before the stage writes.
Indices may repeat, and the destination may overlap either input.
-/

public section

namespace Cslib.PRAM.Block

variable {M P w n k : ℕ} {s t : Memory M w} {a b : Block n M}
  {f : Fin n → ℕ} {U : Set (Fin M)}

/-- The physical entries of the block hold these values. -/
@[expose] def Has (a : Block n M) (s : Memory M w) (f : Fin n → ℕ) : Prop :=
  ∀ i, (s (a.cell i)).val = f i

theorem Has.keep (h : a.Has s f) (frame : Modifies U s t)
    (dis : Disjoint U (Set.range a.cell)) : a.Has t f := by
  intro i
  rw [frame.eqOn dis ⟨i, rfl⟩, h]

/-- Direct read at a statically known position. -/
@[expose] def atSlot (a : Block n M) (i : Fin n) : Expr := .readAt (a.cell i)

theorem Has.eval (h : a.Has s f) (width : M ≤ 2 ^ w) (i : Fin n) :
    Evaluates s (a.atSlot i) (f i) 2 1 := by
  rw [← h i]
  exact Evaluates.readAt s _ (Fin.val_lt_of_le _ width)

theorem Has.indexed {x : Expr} {i : Fin n} {r u : ℕ} (h : a.Has s f)
    (width : M ≤ 2 ^ w) (idx : Evaluates s x i.val r u) :
    Evaluates s (.readIndexed a.base x) (f i) (r + 3) (max u 2) := by
  rw [← h i]
  exact idx.readIndexed (addr := a.cell i) rfl (Fin.val_lt_of_le _ width)

/-- Copy records from positions supplied in an index block. -/
def gather (b : Block k M) (a : Block n M) (idx : Block k M) : Program P :=
  .stage (b.write fun i => .readIndexed a.base (idx.atSlot i))

/-- Gather one value per index, changing only the destination block. -/
theorem gather_spec {idx : Block k M} {p : Fin k → Fin n}
    (lanes : k ≤ P) (width : M ≤ 2 ^ w) (h : a.Has s f)
    (source : idx.Has s fun i => (p i).val) (b : Block k M) :
    (b.gather a idx : Program P).FramedSpec .crew s (Set.range b.cell)
      ⟨8, 1 + k * 7, M + k * 3⟩ (fun t => b.Has t (f ∘ p)) :=
  b.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
    (fun i => h.indexed width (source.eval width i)) .crew

end Cslib.PRAM.Block
