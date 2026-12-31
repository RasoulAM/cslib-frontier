/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGatheredSlotRanks
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for ranking gathered child slots

The comparison needs both lane spans, the arc count and a bound on
the slot keys. The original lane span suffices to compute all of them
from the volume in its lanes and fixed parameters.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression Geometry ShrinkVertexStep

variable {α σ : Type*} [SetLike σ (α → ℕ)] {R : Subsemiring (α → ℕ)} {A : σ}

/-- The key writer and grouped ranking pass use only the two counts,
the lane span and the four supplied array addresses. -/
theorem slotRankBank [AddMemClass σ (α → ℕ)] [WordModule R A] (j out : ℕ) (mem : α → ℕ → ℕ)
    {n r count slots desc ord key : α → ℕ}
    (hv : Word A fun x => n x * 2 ^ r x) (lanes : Word A fun x => 2 ^ r x) (hc : Word A count)
    (hs : Word A slots) (hd : Word A desc) (ho : Word A ord) (hk : Word A key) :
    Columns A fun x => (NativeGatheredSlotRanks.initial (n x) j (r x) out (count x) (slots x)
      (desc x) (ord x) (key x) (mem x)).regs := by
  have span : Word A fun x => 2 ^ shrinkBits j (r x) := by
    simp only [shrinkBits, pow_add]
    exact (Word.literal _).mul_left ((Word.literal _).mul_left ((Word.literal _).mul_left lanes))
  have arcs : Word A fun x => n x * 2 ^ j * 2 ^ shrinkBits j (r x) := by
    convert hv.mul_right (Word.literal (2 ^ j * 2 ^ shrinkBits j 0)) using 1
    funext x
    simp only [shrinkBits, pow_add]
    ring
  have bound := ((Word.literal 8).mul_left arcs).mul_right (Word.literal out)
  have dst := hk.add ((Word.literal 2).mul_left hc)
  dsimp only [NativeGatheredSlotRanks.initial, Data.banks, NativeChildSlotKeyRows.initial,
    NativeChildSlotKeyRow.initial, NativeChildSlotComparison.initial, GroupedRanks.initial]
  refine Columns.append (Columns.append (Columns.append ?_ ?_) ?_) ?_ <;>
    repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
