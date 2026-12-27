/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitAddressBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedWorkspace
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFrameLayout

/-!
# Workspace at an arbitrary linked visit

`linkedAdvance` allocates the shrinking tapes, refresh arrays and labels for
the next block. `linkedVisit_bounds` charges that whole step to the initial
volume while reserving space for the remaining visits. On tables with at least one shrinking
degree, the next cursor of every frame of `publicLayouts` starts where `linkedAdvance` puts it,
so the same bound holds for the frames of successive visits.

## Main results

* `linkedVisit_bounds` covers both the current visit and its suffix reserve.
* `nextCursor_base_le_of_mem_publicLayouts`: the next cursor of every frame of `depth`
  successive visits, plus the reserve for the positions after the frame, stays within the
  initial volume budget.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Advance the workspace past the graph of the next block, which starts
again at the first degree of the current block. -/
@[expose] def linkedAdvance (n r base : ℕ) : ℕ :=
  let j := T.degrees.headD T.port
  linkedBase T.port r T.degrees.tail n j j (Fintype.card D) base

/-- The full workspace of a visit lies above the initial base and below the
initial volume budget. The upper bound includes the suffix reserve, with
one copy of the single-position charge per remaining position. -/
theorem linkedVisit_bounds (factor : 2 ≤ divisor T.degrees) (r prefixLen rest base : ℕ)
    {n : ℕ} (hn : 0 < n) :
    let unit := linkedAdvance T 1 0 0
    let s := T.inputLanes r rest
    let start := visitBase T (linkedAdvance T) (T.inputLanes r (rest + 1)) prefixLen n base
    let stop := linkedAdvance T (T.outputBases prefixLen n) s start
    base ≤ start ∧ stop + T.outputBases (prefixLen + 1) n * 2 ^ s * unit ≤
      base + n * 2 ^ T.inputLanes r (rest + (prefixLen + 1)) * unit := by
  intro unit s start stop
  have grows (m u b : ℕ) : b ≤ linkedAdvance T m u b := by
    unfold linkedAdvance
    rw [linkedBase_eq]
    exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have step (m u b : ℕ) (pos : 0 < m) : linkedAdvance T m u b ≤ b + m * 2 ^ u * unit :=
    linkedBase_le _ _ _ _ _ _ _ _ pos
  constructor
  · simpa only [Nat.add_zero, visitBase] using
      visitBase_prefix_le T (linkedAdvance T) (T.inputLanes r (rest + 1)) grows 0 prefixLen n base
  · have last : visitBase T (linkedAdvance T) s (prefixLen + 1) n base = stop := by
      rw [Nat.add_comm prefixLen 1, visitBase_split]
      rfl
    rw [← last, T.inputLanes_add r rest (prefixLen + 1)]
    exact visitBase_le T (linkedAdvance T) s step factor (prefixLen + 1) base hn

/-- On tables with at least one shrinking degree, the next cursor of a frame starts where
`linkedAdvance` puts it. -/
private theorem nextCursor_base_eq {T : BlockTables K D} (ne : T.degrees ≠ []) (x : FrameLayout) :
    (x.nextCursor T).base = linkedAdvance T x.n x.suffix x.cursor.base := by
  obtain ⟨j, js, degrees⟩ := List.exists_cons_of_ne_nil ne
  simp only [FrameLayout.nextCursor, FrameLayout.frontier, FrameLayout.work, FrameLayout.arena,
    FrameLayout.nodes, linkedAdvance, linkedBase, BlockTables.nextBases, entryCursor, degrees,
    List.headD_cons, List.tail_cons]
  rfl

/-- On tables with divisor at least two, take `depth` successive visits from `n > 0` bases and
the cursor `c`. The base of the next cursor of each frame `x`, plus one `linkedAdvance T 1 0 0`
for each of the `T.nextBases x.n * 2 ^ x.suffix` positions after `x`, is at most `c.base` plus one
`linkedAdvance T 1 0 0` for each of the `n * 2 ^ T.inputLanes suffix depth` input positions. -/
theorem nextCursor_base_le_of_mem_publicLayouts (factor : 2 ≤ divisor T.degrees)
    {suffix shapes depth n raw : ℕ} {c : Cursor} {x : FrameLayout} (hn : 0 < n)
    (hx : x ∈ publicLayouts T suffix shapes depth n c raw) :
    (x.nextCursor T).base + T.nextBases x.n * 2 ^ x.suffix * linkedAdvance T 1 0 0 ≤
      c.base + n * 2 ^ T.inputLanes suffix depth * linkedAdvance T 1 0 0 := by
  have ne : T.degrees ≠ [] := fun nil => by simp [nil, divisor] at factor
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts] at hx
  | succ k ih =>
    let y : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    have head : (y.nextCursor T).base + T.nextBases n * 2 ^ T.inputLanes suffix k *
        linkedAdvance T 1 0 0 ≤ c.base + n * 2 ^ T.inputLanes suffix (k + 1) *
          linkedAdvance T 1 0 0 := by
      rw [nextCursor_base_eq ne]
      exact (linkedVisit_bounds T factor suffix 0 k c.base hn).2
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    exact (ih (hn.trans_le (T.le_nextBases n)) hx).trans head

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
