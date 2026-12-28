/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoomCapacity
import CslibFrontier.Computability.WordRAM.ArrayAppend

/-!
# The schedule of a weighted iteration from its stored rows

The table driver of `NativeDecidingGraph.Block.iteration_exec_retained` reads the rows of a
weighted iteration from memory, each with its public bounds `NativeDecidingGraph.Block.RowLimits`
(`NativeDecidingGraph.Block.Schedule`). The row writer stores the rows as
`NativeDecidingGraph.Block.decisionRows`. This file shows that, for a nonempty degree list and a
positive selector width, the stored rows form the schedule once one number fits in the word
size, the largest word that the frames of the iteration ask to fit, and the rows, the guess words
and the raw refresh indices of the whole iteration end below the first cursor's base.

## Main definitions

* `NativeDecidingGraph.Block.scanBound`, `NativeDecidingGraph.Block.frameBound`: the largest word
  that the refresh admission of a visit, and the `FrameLimits` of a visit, ask to fit.
* `NativeDecidingGraph.Block.tableBound`: the largest `frameBound` along the frames of an
  iteration.

## Main results

* `NativeDecidingGraph.Block.schedule_of_rows`: if the degree list is nonempty, the selector
  width is positive, `tableBound` fits in the word size and the rows, the guess words and the
  raw refresh indices of an iteration end below a boundary at or below the first cursor's base,
  the rows `decisionRows` stored in memory form the `Schedule` of the iteration.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM NativeBlock PortRefresh

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The largest of the words that the refresh admission of a visit of frame `f` asks to fit,
in the field `FrameLimits.scan`, with the copy count bounded by `middleBound T f + 1`. -/
@[expose] def scanBound (f : FrameLayout) : ℕ :=
  let W := middleBound T f
  let ports := 2 ^ T.port
  let regions := f.nodes T * 2 ^ f.suffix
  let oldCount := 2 * (ports * ports)
  let stride := ports * Fintype.card D
  let bound := (W + 1) * T.power + (W + 1) * Finset.univ.sup fun z => (T.table z).bound
  let old := oldCount * W ^ 2
  max (max ((f.arena T).refreshArrays.maxima + regions + regions + regions * oldCount + oldCount)
      (f.raw + regions * stride + stride))
    (max (max T.resolution bound) (max old
      (max ((2 ^ T.degrees.headD T.port * T.portRate.den) * (stride * bound ^ 2) +
          ports * (-T.portRate.num).toNat * old)
        (ports * T.portRate.num.toNat * old + ports * T.portRate.den * T.portCharge))))

/-- The largest word that the `FrameLimits` of a visit of frame `f` ask to fit: the room of the
block's levels, the refresh admission, the refreshed routes and the refreshed widths. -/
@[expose] def frameBound (f : FrameLayout) : ℕ :=
  max (max (roomBound T.grid T.port f.suffix T.degrees.tail f.n (T.degrees.headD T.port)
      f.cursor) (scanBound T f))
    (max (f.frontier T) (T.fieldGrowth * (f.cursor.widthBound + 1)))

/-- The largest `frameBound` along the frames of an iteration of `k` visits with `r` final lanes
whose first visit has `n` bases, cursor `c` and raw refresh indices at `raw`. -/
@[expose] def tableBound (r shapes : ℕ) : (k n : ℕ) → Cursor → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    max (frameBound T f) (tableBound r shapes k (T.nextBases n) (f.nextCursor T)
      (raw + f.indexWords T))

/-- If `frameBound T f` fits in the word size, the selector width is positive, and the row at
`base`, the guess words and the raw refresh indices of the visit end at or below a boundary `low`
at or below the cursor's base, the row meets its `RowLimits`. -/
private theorem rowLimits_of_fits (ne : T.degrees ≠ []) (power : 0 < T.grid.power)
    {i t : Params} {w low base : ℕ} (f : FrameLayout) (row : base + rowSize T i t ≤ low)
    (guesses : f.cursor.guesses + f.guessWords T ≤ low) (indices : f.raw + f.indexWords T ≤ low)
    (below : low ≤ f.cursor.base) (fit : Fits w (frameBound T f)) :
    RowLimits T i t w low base f := by
  simp only [frameBound, scanBound, Fits, max_lt_iff] at fit
  obtain ⟨⟨room, ⟨spanOld, spanRaw⟩, ⟨digits, width⟩, oldScore, left, right⟩, writer, fields⟩ :=
    fit
  obtain ⟨j, js, degrees⟩ := List.exists_cons_of_ne_nil ne
  have nodes : f.nodes T = beforeRefresh T.degrees f.n := by
    simp only [FrameLayout.nodes, degrees, List.headD_cons, List.tail_cons]
    rfl
  refine ⟨⟨power, fits_roomBound_iff.mp room, guesses.trans below, indices.trans below,
    BundlePlan.NativeTableAdmission.Capacity.mono
      ⟨spanOld, spanRaw, digits, width, oldScore, left, right⟩
      (Nat.add_le_add_right (Nat.div_le_self ..) 1) le_rfl le_rfl, writer, fields⟩,
    below, row, (f.words_eq ne).1 ▸ guesses, nodes ▸ indices⟩

/-- The rows of an iteration of `k + 1` visits occupy a block exactly when the row of the first
visit and the rows of the remaining `k` visits occupy adjacent blocks. -/
private theorem realizes_decisionRows_succ {i t : Params} {r shapes k n base raw : ℕ}
    {c : Cursor} {mem : ℕ → ℕ} :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    (Block.mk base _).Realizes mem (decisionRows T i t r shapes (k + 1) n c raw) ↔
      (Block.mk base _).Realizes mem (rowState T i t f (nextSuffix T r k) (fun _ => 0)).regs ∧
      (Block.mk (base + rowSize T i t) _).Realizes mem
        (decisionRows T i t r shapes k (T.nextBases n) (f.nextCursor T)
          (raw + f.indexWords T)) := by
  intro f
  have size : rowSize T i t * (k + 1) = rowSize T i t + rowSize T i t * k := by
    rw [Nat.mul_succ, Nat.add_comm]
  rw [← Block.realizes_append_iff]
  simp only [Block.Realizes, Block.read, decisionRows]
  exact ⟨fun h a => by simpa using h (a.cast size.symm), fun h a => by simpa using h (a.cast size)⟩

/-- If the degree list is nonempty, `tableBound` fits in the word size, the selector width is
positive, and the rows, the guess words and the raw refresh indices of an iteration of `k` visits
end at or below a boundary `low` at or below the first cursor's base, then the rows
`decisionRows` stored in memory from `base` form the `Schedule` of the iteration. -/
theorem schedule_of_rows (ne : T.degrees ≠ []) (power : 0 < T.grid.power) {i t : Params}
    {r shapes k n base raw low w : ℕ} {c : Cursor} {mem : ℕ → ℕ}
    (rows : base + rowSize T i t * k ≤ low) (guesses : c.guesses + guessSize T r k n ≤ low)
    (indices : raw + indexSize T r k n ≤ low) (below : low ≤ c.base)
    (fit : Fits w (tableBound T r shapes k n c raw))
    (stored : (Block.mk base _).Realizes mem (decisionRows T i t r shapes k n c raw)) :
    Schedule T i t w low r shapes mem k n base c raw := by
  induction k generalizing n base c raw with
  | zero => trivial
  | succ k ih =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    obtain ⟨row, later⟩ := (realizes_decisionRows_succ T).mp stored
    obtain ⟨guessed, indexed⟩ := f.words_eq ne
    change c.guesses + (guessRows T.port f.suffix T.degrees f.n * 8 +
      guessSize T r k (T.nextBases n)) ≤ low at guesses
    change raw + (T.nextBases f.n * 2 ^ f.suffix * Fintype.card D +
      indexSize T r k (T.nextBases n)) ≤ low at indices
    rw [← guessed] at guesses
    rw [← indexed] at indices
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm] at rows
    refine ⟨⟨rowLimits_of_fits T ne power f (by omega) (show c.guesses + _ ≤ low by omega)
        (show raw + _ ≤ low by omega) below (fit.of_le (le_max_left ..)), row⟩,
      ih (n := T.nextBases n) (c := f.nextCursor T) (raw := raw + f.indexWords T) rows ?_
        (by omega) (below.trans ((f.base_le_frontier T).trans (f.frontier_le_nextCursor T)))
        (fit.of_le (le_max_right ..)) later⟩
    change c.guesses + f.guessWords T + _ ≤ _
    omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
