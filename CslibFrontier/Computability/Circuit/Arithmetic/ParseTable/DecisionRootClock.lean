/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRun

/-!
# A per-position clock for deciding a weighted iteration from the butterfly root

`BinaryLane.ButterflyRoot.DecisionRoot.programTime` is the step budget of the native decision of a
weighted iteration of `k + 1` visits: the shape grid and the root program, the preparation of the
packing configurations and rows, the bit unpacker and the decision visits. Each part is at most
linear in the number of input positions `h * 2 ^ h`, where `h` is the lane count of the iteration,
with a coefficient that depends on the tables, a degree cap, the initial width and the
preparation's per-row cost, but not on the depth: the depth `k + 1` is at most `h`, and the private
words shrink geometrically along the visits (`NativeBlock.BitInput.cost_le`,
`NativeDecidingGraph.Block.iterationClock_le`).

## Main definitions

* `BinaryLane.ButterflyRoot.DecisionRoot.positionTicks`: the steps charged per input position.

## Main results

* `BinaryLane.ButterflyRoot.DecisionRoot.programTime_le`: `programTime` is at most the number of
  input positions times `positionTicks`, at every depth and bit-string address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

open WordRAM Geometry ShrinkVertexStep PlacementTable NativeBlock NativeDecidingGraph.Block
open ForbiddenRows.NativeNextLabels (linkTime linkTime_le)

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The steps that `programTime_le` charges per input position, for degree cap `d`, a preparation
spending `per` steps per row and initial width `W`: the shape grid, the root program, the
preparation's rows, its packing generator, the bit unpacker with `16 * d + Fintype.card D` words
per position, and the decision visits. -/
@[expose] def positionTicks (i t : Params) (d per W : ℕ) : ℕ :=
  let j := T.degrees.headD T.port
  let b := stageBits T.fieldGrowth W
  let g := Nat.clog 2 (T.fieldGrowth + 1)
  let words := guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D
  (3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1) +
    (26 * 2 ^ j + linkTime 1 j + 2) + (per + 3) + ((5 * b + 82 + 5 * g) +
      (11 * (2 * words * (b + g)) + 16 * (16 * d + Fintype.card D) + 67 + (visitUnit T i t + 2)))

/-- With `h` positive, the butterfly writer and the graph and label passes cost a constant number of
steps per position of the `h`-lane butterfly. -/
private theorem rootTime_le (h j : ℕ) (pos : 0 < h) :
    rootTime h j ≤ h * 2 ^ h * (26 * 2 ^ j + linkTime 1 j + 2) := by
  have le := Nat.le_mul_of_pos_right h (Nat.two_pow_pos h)
  have graph := (linkTime_le h j pos).trans (Nat.mul_le_mul_right (linkTime 1 j) le)
  have two : 2 ≤ h * 2 ^ h * 2 := by
    simpa using Nat.mul_le_mul_right 2 (pos.trans_le le)
  calc
    _ ≤ (26 * (h * 2 ^ j * 2 ^ h) + h * 2 ^ h * 2) + h * 2 ^ h * linkTime 1 j :=
      Nat.add_le_add (Nat.add_le_add_left two _) graph
    _ = _ := by ring

/-- When the visits of `s` fit in `h` positive lanes, the preparation costs a constant number of
steps per position of the `h`-lane butterfly. -/
private theorem prepareClock_le (per W : ℕ) (s : Visit.State) {h : ℕ} (pos : 0 < h)
    (lanes : s.remaining ≤ h) :
    prepareClock T per s W ≤ h * 2 ^ h *
      (5 * stageBits T.fieldGrowth W + 82 + 5 * Nat.clog 2 (T.fieldGrowth + 1)) +
        h * 2 ^ h * (per + 3) := by
  have depth : s.remaining ≤ h * 2 ^ h :=
    lanes.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h))
  have square : s.remaining * s.remaining ≤ h * 2 ^ h :=
    Nat.mul_le_mul lanes (lanes.trans Nat.lt_two_pow_self.le)
  have one : 1 ≤ h * 2 ^ h := Nat.mul_pos pos (Nat.two_pow_pos h)
  calc
    _ = s.remaining * (5 * stageBits T.fieldGrowth W + 80) +
        s.remaining * s.remaining * (5 * Nat.clog 2 (T.fieldGrowth + 1)) + 1 * 2 +
          (s.remaining * per + 1 * 3) := by
      simp only [prepareClock]
      ring
    _ ≤ h * 2 ^ h * (5 * stageBits T.fieldGrowth W + 80) +
        h * 2 ^ h * (5 * Nat.clog 2 (T.fieldGrowth + 1)) + h * 2 ^ h * 2 +
          (h * 2 ^ h * per + h * 2 ^ h * 3) := by
      gcongr
    _ = _ := by ring

/-- At every depth `k + 1` and bit-string address `src`, the step budget `programTime` of the
native decision is at most the number `h * 2 ^ h` of input positions, for `h` the lane count of the
iteration, times `positionTicks` at any cap `d` on the degrees `2 ^ j` of the tables, provided each
block at least halves the positions (`2 ≤ divisor T.degrees`). -/
theorem programTime_le {d : ℕ} (degree : ∀ j ∈ T.degrees, 2 ^ j ≤ d)
    (factor : 2 ≤ divisor T.degrees) (i t : Params) (per src r k W : ℕ) :
    programTime T i t per src r k W ≤
      T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) * positionTicks T i t d per W := by
  let s := stateAt T i t src r (k + 1) W
  have lanes : k + 1 ≤ T.inputLanes r (k + 1) := T.depth_le_inputLanes r (k + 1)
  have pos : 0 < T.inputLanes r (k + 1) := (Nat.succ_pos k).trans_le lanes
  have volume : 0 < T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) :=
    Nat.mul_pos pos (Nat.two_pow_pos _)
  have grid := Nat.le_mul_of_pos_left
    (3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1) volume
  have root := rootTime_le (T.inputLanes r (k + 1)) (T.degrees.headD T.port) pos
  have prep := prepareClock_le T per W s pos lanes
  have packed := BitInput.cost_le T T.fieldGrowth r degree factor (k + 1) W 61 pos
  have visits := iterationClock_le T i t r s.shapes (k + 1) _ pos factor s.cursor s.raw
  have two := Nat.le_mul_of_pos_left 2 volume
  refine (Nat.add_le_add (Nat.add_le_add grid root) (Nat.add_le_add prep
    (Nat.add_le_add (Nat.add_le_add packed two) (Nat.add_le_add visits two)))).trans_eq ?_
  simp only [positionTicks]
  ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
