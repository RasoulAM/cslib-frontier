/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRun
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLayoutStages

/-!
# The word envelope of the diagonal admission

The diagonal verifier admits a guessed iteration with `DecisionRoot.program`, whose bit string
starts at `workBase + 28 * (k + 1)`, after the packing configurations at `workBase`, and then
scans the stage table of the iteration. Two kinds of words occur: the envelope `shiftedBound` of
the decision (the shape bounds of the grid, the writer capacity and the table bound of the
iteration) and the stage words of `iterationLayoutStages`. `DiagonalAdmissionAt` bounds both by
the admission bound `diagonalAdmissionBound T C e workBase r k W = C * (B + 1) * (S + 1) ^ e`,
which is linear in the volume scale
`B = workBase + V * (stageBits + Nat.clog 2 (T.fieldGrowth + 1) + 1)`, for the volume
`V = h * 2 ^ h` of the `h` input lanes, times a power of the small scale
`S = h + d + (T.fieldGrowth + 1) ^ d * (W + 1) + T.outputBases d h + 2` at depth `d = k + 1`. It
also bounds the guess rows of a position by the constant `C`.

`fits_diagonalAdmissionBound` shows that the admission bound fits a word of `wc` bits when the
word holds the volume, the packing stage and the admission work of `DiagonalDirectoryFits`.
`DiagonalAdmissionAt.fits_words` then fits the words of the admission: the shape bounds of the
grid, the writer capacity, the table bound and the stage words, which are the word premises of
`diagonal_job_column`. A producer of `DiagonalAdmission` for valid tables comes in a later step of
the series.

## Main definitions

* `NativeLocalJob.shiftedBound`: the word envelope of the decision.
* `NativeLocalJob.diagonalAdmissionBound`: the admission bound at one layout.
* `NativeLocalJob.DiagonalAdmissionAt`: the envelope and the stage words are at most the
  admission bound at one layout.
* `NativeLocalJob.DiagonalAdmission`: the same at every layout.

## Main results

* `NativeLocalJob.fits_diagonalAdmissionBound`: the admission bound fits the word.
* `NativeLocalJob.DiagonalAdmissionAt.fits_words`: the words of the admission fit the word.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM (Fits)
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

variable {K D : Type} [Fintype D]

/-- The word envelope of `DecisionRoot.program` on an iteration of `k + 1` visits with `r` final
lanes and input width `W`, whose bit string follows the packing configurations at `workBase`: the
largest of the shape bounds of the grid, the writer capacity and the table bound of the
iteration. -/
@[expose] def shiftedBound (T : BlockTables K D) (i t : Params) (workBase r k W : ℕ) : ℕ :=
  let s := DecisionRoot.stateAt T i t (workBase + 28 * (k + 1)) r (k + 1) W
  Finset.univ.sup (![Finset.univ.sup (fun z => (T.grid.shape z).bound),
    writerCapacity T i t s, tableBound T r s.shapes (k + 1) s.n s.cursor s.raw] : Fin 3 → ℕ)

/-- The admission bound `C * (B + 1) * (S + 1) ^ e` at a layout of `k + 1` visits with `r` final
lanes, input width `W` and packing configurations at `workBase`: linear in the volume scale `B`,
which adds to `workBase` the volume `V = h * 2 ^ h` of the `h` input lanes times the stage bits,
times a power of the small scale `S`. -/
@[expose] def diagonalAdmissionBound (T : BlockTables K D) (C e workBase r k W : ℕ) : ℕ :=
  let d := k + 1
  let h := T.inputLanes r d
  let V := h * 2 ^ h
  let B := workBase + V * (stageBits T.fieldGrowth W + Nat.clog 2 (T.fieldGrowth + 1) + 1)
  let S := h + d + (T.fieldGrowth + 1) ^ d * (W + 1) + T.outputBases d h + 2
  C * (B + 1) * (S + 1) ^ e

/-- The admission at one layout is linear in the volume with constant `C` and exponent `e`: the
envelope `shiftedBound` and every stage word are at most `diagonalAdmissionBound`, and a position
has at most `C` guess rows. -/
structure DiagonalAdmissionAt (T : BlockTables K D) (i t : Params) (C e workBase r k W : ℕ) :
    Prop where
  /-- The envelope of the decision is at most the admission bound. -/
  envelope : shiftedBound T i t workBase r k W ≤ diagonalAdmissionBound T C e workBase r k W
  /-- A position has at most `C` guess rows. -/
  guesses : guessRows T.port 0 T.degrees 1 ≤ C
  /-- Every stage word of the iteration is at most the admission bound. -/
  stages :
    let s := DecisionRoot.stateAt T i t (workBase + 28 * (k + 1)) r (k + 1) W
    ∀ p ∈ iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor,
      p.2 * (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2) ≤
        diagonalAdmissionBound T C e workBase r k W

/-- The admission is linear in the volume with constant `C` and exponent `e` at every layout. -/
abbrev DiagonalAdmission (T : BlockTables K D) (i t : Params) (C e : ℕ) : Prop :=
  ∀ workBase r k W, DiagonalAdmissionAt T i t C e workBase r k W

/-- **The admission bound fits the word.** Let the volume `workBase + V * (wc + 1)` be at most
`n * R * (wc + 1) ^ 2`, and let the word width `wc` hold the packing stage (`hstage`) and the
admission work (`hdecision`), as in the fields `stage` and `decision` of `DiagonalDirectoryFits`.
Then `diagonalAdmissionBound` fits `wc` bits. -/
theorem fits_diagonalAdmissionBound {T : BlockTables K D} {C e workBase r k W wc n R : ℕ}
    (hstage : stageBits T.fieldGrowth W + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) + 2 ≤ wc)
    (hbase : workBase + T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) * (wc + 1) ≤
      n * R * (wc + 1) ^ 2)
    (hdecision : Fits wc (C * (n * R * (wc + 1) ^ 2 + 1) *
      (T.inputLanes r (k + 1) + (k + 1) + (T.fieldGrowth + 1) ^ (k + 1) * (W + 1) +
        T.outputBases (k + 1) (T.inputLanes r (k + 1)) + 10) ^ e)) :
    Fits wc (diagonalAdmissionBound T C e workBase r k W) := by
  have hg : Nat.clog 2 (T.fieldGrowth + 1) ≤ (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hB : workBase + T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) *
      (stageBits T.fieldGrowth W + Nat.clog 2 (T.fieldGrowth + 1) + 1) ≤
        n * R * (wc + 1) ^ 2 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) workBase).trans hbase
  exact hdecision.of_le (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.add_le_add_right hB 1))
    (Nat.pow_le_pow_left (by omega) e))

/-- **The admission words fit.** If the admission at a layout is at most `diagonalAdmissionBound`
and that bound fits `wc` bits, then the shape bounds of the grid, the writer capacity, the table
bound and every stage word of the iteration from `workBase + 28 * (k + 1)` fit `wc` bits. These
are the word premises `grid`, `writer`, `table` and `hFitStages` of `diagonal_job_column` at the
source `workBase + 28 * (k + 1)`. -/
theorem DiagonalAdmissionAt.fits_words {T : BlockTables K D} {i t : Params}
    {C e workBase r k W wc : ℕ} (hadm : DiagonalAdmissionAt T i t C e workBase r k W)
    (hfit : Fits wc (diagonalAdmissionBound T C e workBase r k W)) :
    let s := DecisionRoot.stateAt T i t (workBase + 28 * (k + 1)) r (k + 1) W
    (∀ z, Fits wc (T.grid.shape z).bound) ∧ Fits wc (writerCapacity T i t s) ∧
    Fits wc (tableBound T r s.shapes (k + 1) (T.inputLanes r (k + 1)) s.cursor s.raw) ∧
    let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor
    ∀ m : Fin stages.length, Fits wc (stages[m.val].2 *
      (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2)) := by
  have part (j : Fin 3) := (hfit.of_le hadm.envelope).of_le (Finset.le_sup (Finset.mem_univ j))
  exact ⟨fun z => (part 0).of_le (Finset.le_sup (f := fun z => (T.grid.shape z).bound)
    (Finset.mem_univ z)), part 1, part 2,
    fun m => hfit.of_le (hadm.stages _ (List.getElem_mem m.isLt))⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
