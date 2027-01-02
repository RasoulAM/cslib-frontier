/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArenaForms

/-!
# Public state between shrinking levels

## Main definitions

* `Cursor` records a graph, its width tape, two cursors and a width cap.
* `entryCursor` places the next graph and its labels at a given base.
* `advance` moves the workspace and guess pointers past one shrinking level.
* `CursorAllocated`: the width tape and the graph arrays of a cursor start at or below its base.

## Main results

* `entryCursor_allocated`: `entryCursor` satisfies `CursorAllocated` when its width tape starts
  at or below the `base` argument.
* `RegisterForms.advanceData` computes every successor word without
  needing expressions for the previous graph or the previous width tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM LayoutExpression ForbiddenRows

/-- The public inputs of a shrinking level. -/
structure Cursor where
  /-- Locations of the four graph arrays. -/
  graph : Tables
  /-- First free address for the level. -/
  base : ℕ
  /-- Widths indexed by arc number. -/
  widths : ℕ
  /-- First unread guess word. -/
  guesses : ℕ
  /-- Public upper bound on width values. -/
  widthBound : ℕ

/-- Allocate the base graph and labels after the numbered tapes. -/
@[expose] def entryCursor (n j base widths guesses cap : ℕ) : Cursor :=
  let darts := n * 2 ^ j
  let graph := NativeChildGraph.rawGraph base darts
  let labels := graph.inverse + darts
  ⟨(NativeNextLabels.output graph n j labels).toTables, NativeNextLabels.frontier n j labels,
    widths, guesses, cap⟩

/-- The width tape and the four graph arrays of a cursor start at or below its base. -/
structure CursorAllocated (c : Cursor) : Prop where
  /-- The width tape. -/
  widths : c.widths ≤ c.base
  /-- The color array. -/
  colors : c.graph.colors ≤ c.base
  /-- The offset array. -/
  offsets : c.graph.offsets ≤ c.base
  /-- The target array. -/
  targets : c.graph.targets ≤ c.base
  /-- The shift array. -/
  shifts : c.graph.shifts ≤ c.base

/-- `entryCursor` places the graph and its labels after `base`, so its arrays start at or below
its base, and so does its width tape when that starts at or below `base`. -/
theorem entryCursor_allocated (n j base widths guesses cap : ℕ) (hw : widths ≤ base) :
    CursorAllocated (entryCursor n j base widths guesses cap) := by
  constructor <;> dsimp only [entryCursor, NativeChildGraph.rawGraph, NativeNextLabels.output,
    NativeNextLabels.labelBase, NativeNextLabels.frontier, NativeNextLabels.scratchBase,
    Arrays.toTables] <;> omega

/-- Each motif consumes eight guess words. The restored widths and routes
precede the next graph, whose degree is `2 ^ next`. -/
@[expose] def advance (factor : ℕ) (c : Cursor) (n j next tail : ℕ) : Cursor :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let a := arena n j (shrinkBits next tail) (2 ^ next) c.base
  entryCursor nodes next (a.routes + a.count) a.widths (c.guesses + a.motifs * 8)
    ((c.widthBound + 1) * factor)

namespace RegisterForms

variable {α σ : Type*} [SetLike σ (α → ℕ)] {R : Subsemiring (α → ℕ)} {A : σ}

/-- All eight words of the cursor are available in the chosen arithmetic. -/
structure CursorData (c : α → Cursor) : Prop where
  /-- Four persistent graph addresses. -/
  graph : GraphData (A := A) (fun x => (c x).graph)
  /-- Workspace address. -/
  base : Word A fun x => (c x).base
  /-- Width address. -/
  widths : Word A fun x => (c x).widths
  /-- Guess address. -/
  guesses : Word A fun x => (c x).guesses
  /-- Width cap. -/
  widthBound : Word A fun x => (c x).widthBound

/-- The volume and base count suffice even if the lane span itself
is unavailable. The growth factor is fixed by the shrinking grid. -/
theorem advanceData [AddMemClass σ (α → ℕ)] [WordModule R A] (factor j next : ℕ)
    {c : α → Cursor} {n tail : α → ℕ}
    (nodes : Word A n) (volume : Word A fun x => n x * 2 ^ shrinkBits next (tail x))
    (base : Word A fun x => (c x).base) (guesses : Word A fun x => (c x).guesses)
    (cap : Word A fun x => (c x).widthBound) :
    CursorData (A := A) (fun x => advance factor (c x) (n x) j next (tail x)) := by
  obtain ⟨graph, frontier⟩ := advanceGraph j next nodes volume base
  have a := arenaData j (2 ^ next) volume base
  exact ⟨graph, frontier, a.widths, guesses.add (Word.mul_right a.motifs (Word.literal 8)),
    (cap.add (Word.literal 1)).mul_right (Word.literal factor)⟩

end RegisterForms

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
