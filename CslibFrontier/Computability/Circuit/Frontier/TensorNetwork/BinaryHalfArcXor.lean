/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Static half-arc entries

For a fixed base and incident side, evaluate the half-arc at the zero
lane once. Its block offset and lane mask suffice for every other lane.
The entire block lies in the level's numbered arc range. Summed over all
positions and sides, the half-arcs visit every arc twice.

## Main definitions

* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.levelArcEntry`: the static entry of a base and
  an incident side.

## Main results

* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.arcNumber_halfArc_eq_xor`: the arc number of
  a half-arc from the entry of its base and side.
* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.levelArcEntry_bounds`: the block of an entry
  lies in the numbered arc range.
* `Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.sum_halfArc_eq_two_mul`: a sum over the
  half-arcs of all positions is twice the sum over the arcs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open ShrinkVertexStep

/-- Static 2-word entry `(arcBase, xorMask)` for half-arc `side` at base `b` of level `L`. -/
@[expose] def levelArcEntry {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) : ℕ × ℕ :=
  let e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  ((finProdFinEquiv e0.1).val * 2 ^ r, (BitString.equivFin r e0.2).val)

/-- The arc number of the half-arc of side `side` at `(b, s)` is the block offset of the entry of
`b` and `side` plus its lane mask XOR the lane `s`. -/
theorem arcNumber_halfArc_eq_xor {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (s : BitString r) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    (arcNumber outB deg r (L.halfArc (b, s) (finSumFinEquiv.symm side))).val =
      entry.1 + (entry.2 ^^^ (BitString.equivFin r s).val) := by
  dsimp only [levelArcEntry]
  have hsh : (b, s) = shiftNum s (b, 0) := Prod.ext rfl (zero_add s).symm
  rw [hsh, L.halfArc_shiftNum]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  change (BitString.equivFin r (e0.2 + s)).val + 2 ^ r * (finProdFinEquiv e0.1).val = _
  rw [BitString.val_equivFin_add, Nat.add_comm, Nat.mul_comm]

/-- The `2 ^ r` arc numbers from the block offset of the entry of `b` and `side` lie below
`outB * deg * 2 ^ r`, and its lane mask is below `2 ^ r`. -/
theorem levelArcEntry_bounds {outB deg r : ℕ} (L : Level outB deg r)
    (b : Fin outB) (side : Fin (deg + deg)) :
    let entry := levelArcEntry L b side
    entry.1 + 2 ^ r ≤ outB * deg * 2 ^ r ∧ entry.2 < 2 ^ r := by
  dsimp only [levelArcEntry]
  set e0 := L.halfArc (b, 0) (finSumFinEquiv.symm side)
  refine ⟨?_, (BitString.equivFin r e0.2).isLt⟩
  simpa only [Nat.succ_mul] using
    Nat.mul_le_mul_right (2 ^ r) (Nat.succ_le_of_lt (finProdFinEquiv e0.1).isLt)

/-- Summing a weight over the `deg + deg` half-arcs of every position counts each arc twice: once
at the position it departs from and once at the position it arrives at. -/
theorem sum_halfArc_eq_two_mul {M : Type*} [NonAssocSemiring M] {outB deg r : ℕ}
    (L : Level outB deg r) (f : Arc outB deg r → M) :
    (∑ x : NumberedPosition outB r, ∑ side : Fin (deg + deg),
      f (L.halfArc x (finSumFinEquiv.symm side))) = 2 * ∑ a, f a := by
  have split (x : NumberedPosition outB r) :=
    (Equiv.sum_comp finSumFinEquiv.symm (fun s => f (L.halfArc x s))).trans
      (Fintype.sum_sum_type _)
  simp_rw [split, Finset.sum_add_distrib]
  have reindex (g : Arc outB deg r → M) :
      (∑ x : NumberedPosition outB r, ∑ k : Fin deg, g ((x.1, k), x.2)) = ∑ a, g a := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [two_mul]
  exact congrArg₂ (· + ·) (reindex f)
    ((reindex (fun a => f (L.route.symm a))).trans (Equiv.sum_comp L.route.symm f))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
