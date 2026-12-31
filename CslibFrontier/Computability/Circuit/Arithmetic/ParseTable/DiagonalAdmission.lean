/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRun
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLayoutStages
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowBound
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTableBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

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
`diagonal_job_column`.

`exists_diagonalAdmission` produces the admission for any block tables. As functions of the
layout, the address, the guess words and the shape table of the first visit are linear in `B` in
the sense of `LayoutExpression.linear`: since no visit raises the volume, the packing charge and
the selection tapes are at most `(k + 1) ^ 2` times a constant times `B`
(`guessBitCharge_le_mul_depth`, `selectionSize_le_mul_depth`), and `k + 1` is at most `S`. So
are the cursor base, laid out after the shape table, the table bound (`exists_tableBound_le`) and
then the writer capacity (`writerCapacity_mem_linear`). Every stage word is at most `V` times the
guess rows of a position times a polynomial in `S` (`iterationLayoutStages_motifs_sum_le`). One
pair `C`, `e` then bounds all of these at every layout.

## Main definitions

* `NativeLocalJob.shiftedBound`: the word envelope of the decision.
* `NativeLocalJob.diagonalAdmissionBound`: the admission bound at one layout.
* `NativeLocalJob.DiagonalAdmissionAt`: the envelope and the stage words are at most the
  admission bound at one layout.
* `NativeLocalJob.DiagonalAdmission`: the same at every layout.

## Main results

* `NativeLocalJob.fits_diagonalAdmissionBound`: the admission bound fits the word.
* `NativeLocalJob.DiagonalAdmissionAt.fits_words`: the words of the admission fit the word.
* `NativeLocalJob.exists_diagonalAdmission`: the admission is linear in the volume for some
  constant and exponent.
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

/-! ### Producing the admission -/

open Cslib.WordRAM.LayoutExpression (linear mem_linear Word Columns)
open Turing.MultiTapeTM (PolyBounded)

/-- Splits a layout word into sums, maxima and products with polynomial words, and closes the
leaves from the context or with `growth_poly`. -/
local macro "lin_arith" : tactic => `(tactic| (repeat' first
  | with_reducible assumption
  | with_reducible apply Word.add
  | with_reducible apply linear.max
  | ((with_reducible apply linear.of_polynomial); first | assumption | growth_poly)
  | ((with_reducible apply Word.mul_left); change PolyBounded _ _; first | assumption | growth_poly)
  | ((with_reducible apply Word.mul_right); rotate_left; change PolyBounded _ _;
      first | assumption | growth_poly)) <;> fail "lin_arith: goal left")

/-- A layout of the admission, as in `DiagonalAdmission`. -/
private structure Layout where
  /-- The start of the packing configurations. -/
  workBase : ℕ
  /-- The number of final lanes. -/
  r : ℕ
  /-- The iteration has `k + 1` visits. -/
  k : ℕ
  /-- The input width. -/
  W : ℕ

variable (T : BlockTables K D) (i t : Params)

/-- The input lanes `h` at a layout. -/
private abbrev lanesAt (p : Layout) : ℕ := T.inputLanes p.r (p.k + 1)

/-- The volume scale `B` of `diagonalAdmissionBound` at a layout. -/
private abbrev volumeAt (p : Layout) : ℕ :=
  p.workBase + lanesAt T p * 2 ^ lanesAt T p *
    (stageBits T.fieldGrowth p.W + Nat.clog 2 (T.fieldGrowth + 1) + 1)

/-- The small scale `S` of `diagonalAdmissionBound` at a layout. -/
private abbrev scaleAt (p : Layout) : ℕ :=
  lanesAt T p + (p.k + 1) + (T.fieldGrowth + 1) ^ (p.k + 1) * (p.W + 1) +
    T.outputBases (p.k + 1) (lanesAt T p) + 2

/-- The state of `DecisionRoot.program` at the first visit of a layout. -/
private abbrev startAt (p : Layout) : Visit.State :=
  DecisionRoot.stateAt T i t (p.workBase + 28 * (p.k + 1)) p.r (p.k + 1) p.W

set_option hygiene false in
local notation "Lin" => linear (volumeAt T) (scaleAt T)

/-- The input lanes of a layout times their span are a linear word: they are at most `B`. -/
private theorem volume_word : Word Lin (fun p => lanesAt T p * 2 ^ lanesAt T p) :=
  linear.of_le_volume fun _ =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left ..)

/-- The depth, the input lanes, the field-width factor and the output bases of a layout are at
most the small scale `S`. -/
private theorem scale_terms : PolyBounded (scaleAt T) (fun p => p.k + 1) ∧
    PolyBounded (scaleAt T) (lanesAt T) ∧
    PolyBounded (scaleAt T) (fun p => (T.fieldGrowth + 1) ^ (p.k + 1) * (p.W + 1)) ∧
    PolyBounded (scaleAt T) (fun p => T.outputBases (p.k + 1) (lanesAt T p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact PolyBounded.self.mono fun _ => by dsimp only [scaleAt]; omega

/-- The address, the guess words and the shape table of the first visit are linear words. -/
private theorem start_words :
    Word Lin (fun p => (startAt T i t p).address) ∧
      Word Lin (fun p => (startAt T i t p).cursor.guesses) ∧
      Word Lin (fun p => (startAt T i t p).shapes) := by
  have hB : Word Lin (volumeAt T) := linear.of_le_volume fun _ => le_rfl
  have hVol := volume_word T
  have hD := (scale_terms T).1
  have hWB : Word Lin (fun p => p.workBase) := linear.of_le_volume fun _ => Nat.le_add_right ..
  have hCharge : Word Lin (fun p =>
      guessBitCharge T T.fieldGrowth p.r (p.k + 1) (lanesAt T p) p.W) := by
    refine linear.of_le (show Word Lin (fun p => (p.k + 1) ^ 2 *
        (guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D) *
          volumeAt T p) by lin_arith)
      fun p => (guessBitCharge_le_mul_depth T T.fieldGrowth p.r _ _ p.W).trans ?_
    have bits : stageBits T.fieldGrowth p.W + (p.k + 1) * Nat.clog 2 (T.fieldGrowth + 1) ≤
        (p.k + 1) * (stageBits T.fieldGrowth p.W + Nat.clog 2 (T.fieldGrowth + 1) + 1) := by
      nlinarith
    exact (Nat.mul_le_mul_left _ bits).trans (Eq.trans_le (by ring)
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ p.workBase)))
  have hSrc : Word Lin (fun p => p.workBase + 28 * (p.k + 1)) := by lin_arith
  have hBase : Word Lin (fun p => (startAt T i t p).address) := hSrc.add hCharge
  have hGuesses : Word Lin (fun p => (startAt T i t p).cursor.guesses) := by
    change Word Lin (fun p => (startAt T i t p).address + rowSize T i t * (p.k + 1))
    lin_arith
  refine ⟨hBase, hGuesses, linear.of_le (show Word Lin (fun p => (startAt T i t p).cursor.guesses +
      (p.k + 1) * (lanesAt T p * 2 ^ lanesAt T p) *
        (8 * (T.degrees.map (2 ^ ·)).sum + Fintype.card D)) by
    lin_arith) fun p => ?_⟩
  change (startAt T i t p).cursor.guesses + guessSize T p.r (p.k + 1) (lanesAt T p) +
    indexSize T p.r (p.k + 1) (lanesAt T p) ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (selectionSize_le_mul_depth T p.r (d := (T.degrees.map (2 ^ ·)).sum)
    (fun _ hj => List.le_sum_of_mem (List.mem_map_of_mem hj)) _ _) _

/-- The graph arrays and the table bound of the first visit are linear words. -/
private theorem cursor_words :
    RegisterForms.GraphData (A := Lin) (fun p => (startAt T i t p).cursor.graph) ∧
      Word Lin (fun p => tableBound T p.r (startAt T i t p).shapes (p.k + 1) (lanesAt T p)
        (startAt T i t p).cursor (startAt T i t p).raw) := by
  have hPos (p : Layout) : 0 < lanesAt T p :=
    p.k.succ_pos.trans_le (T.depth_le_inputLanes p.r (p.k + 1))
  obtain ⟨-, hH, hF, -⟩ := scale_terms T
  have hLanes : Word Lin (fun p => 2 ^ lanesAt T p) :=
    linear.of_le (volume_word T) fun p => Nat.le_mul_of_pos_left _ (hPos p)
  obtain ⟨-, -, hShapes⟩ := start_words T i t
  have hRaw : Word Lin (fun p => (startAt T i t p).raw) :=
    linear.of_le hShapes fun _ => Nat.le_add_right ..
  have hRoot : Word Lin (fun p => rootBase (lanesAt T p) (2 ^ T.degrees.headD T.port)
      (DecisionRoot.widthBase T.grid.resolution (startAt T i t p).shapes)) := by
    dsimp only [rootBase, DecisionRoot.widthBase]; lin_arith
  obtain ⟨hGraph, hCB⟩ := RegisterForms.graphData (A := Lin) (T.degrees.headD T.port)
    (show Word Lin (lanesAt T) from linear.of_le (volume_word T) fun _ =>
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hRoot
  have hCB : Word Lin (fun p => (startAt T i t p).cursor.base) := hCB
  have hFields : PolyBounded (scaleAt T)
      (fun p => (T.fieldGrowth + 1) ^ (p.k + 1) * ((startAt T i t p).cursor.widthBound + 1)) := hF
  obtain ⟨C, hC⟩ := exists_tableBound_le T
  exact ⟨hGraph, linear.of_le (show Word Lin (fun p => (startAt T i t p).cursor.base +
      (startAt T i t p).raw + lanesAt T p * 2 ^ lanesAt T p *
        ((T.fieldGrowth + 1) ^ (p.k + 1) * ((startAt T i t p).cursor.widthBound + 1)) ^ 2 * C) by
    lin_arith) fun p => hC _ _ _ _ _ _ (hPos p)⟩

/-- **The admission is linear in the volume.** For any block tables there are a constant `C` and
an exponent `e` such that at every layout the envelope `shiftedBound` and every stage word are at
most `diagonalAdmissionBound T C e workBase r k W`, and a position has at most `C` guess rows. -/
theorem exists_diagonalAdmission : ∃ C e : ℕ, DiagonalAdmission T i t C e := by
  have hVol := volume_word T
  obtain ⟨-, -, hFields, hBases⟩ := scale_terms T
  obtain ⟨hBase, hGuesses, hShapes⟩ := start_words T i t
  obtain ⟨hGraph, hTables⟩ := cursor_words T i t
  have hRows : Word Lin (fun p => writerCapacity T i t (startAt T i t p)) :=
    writerCapacity_mem_linear T i t hBases hTables hGraph (hShapes.add (Word.literal _)) hGuesses
      hShapes hBase
  have hShifted : Word Lin (fun p => shiftedBound T i t p.workBase p.r p.k p.W) :=
    linear.sup (Columns.cons (linear.of_polynomial (.const _)) (Columns.cons hRows
      (Columns.cons hTables (Columns.constant _))))
  have hMax : Word Lin (fun p => max (shiftedBound T i t p.workBase p.r p.k p.W)
      ((lanesAt T p * 2 ^ lanesAt T p * guessRows T.port 0 T.degrees 1) *
        (41 * ((T.fieldGrowth + 1) ^ (p.k + 1) * (p.W + 1)) ^ 2))) := by lin_arith
  obtain ⟨C, e, hC⟩ := mem_linear.1 hMax
  refine ⟨max C (guessRows T.port 0 T.degrees 1), e, fun workBase r k W => ?_⟩
  let p : Layout := ⟨workBase, r, k, W⟩
  have hM : _ ≤ max C (guessRows T.port 0 T.degrees 1) * (volumeAt T p + 1) *
      (scaleAt T p + 1) ^ e :=
    (hC p).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..)))
  have hSum :=
    iterationLayoutStages_motifs_sum_le T r (k + 1) (lanesAt T p) (startAt T i t p).cursor
  exact ⟨(le_max_left ..).trans hM, le_max_right .., fun st hst => (Nat.mul_le_mul
    ((List.le_sum_of_mem (List.mem_map_of_mem hst)).trans hSum) le_rfl).trans
      ((le_max_right ..).trans hM)⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
