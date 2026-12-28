/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
public import CslibFrontier.Computability.WordRAM.SplitFieldAdvance
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitLinkedPhase
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVolumeSchedule
import CslibFrontier.Computability.WordRAM.LayoutCountedPhase
import CslibFrontier.Computability.WordRAM.ArrayInstallation
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackedDecision

/-!
# Writing the rows of a weighted iteration and deciding a charged bit string

The table driver of `NativeDecidingGraph.Block.iteration_exec_retained` reads the rows of a
weighted iteration from memory (`NativeDecidingGraph.Block.Schedule`). This file writes those
rows with one program whose register count does not depend on the depth, and runs the whole
decision on a charged bit string.

The row writer keeps the fourteen visit registers `NativeBlock.Visit.inputs` and counts the
remaining visits down in register one. Each linked row is main's
`NativeBlock.Visit.write_linked`, and the last row is `LayoutExpression.Bank.write_counted`
without a decrement, both at the row expressions `NativeDecidingGraph.Block.visit_forms`.
Preparing a decision runs main's packing-row generator `NativeBlock.BitInput.generate` and then
the row writer. The charged decision unpacks the bit string and runs the table driver
(`NativeBlock.BitInput.exec_then`).

## Main definitions

* `NativeDecidingGraph.Block.decisionRows`: the rows of an iteration, one after another.
* `NativeDecidingGraph.Block.writerCapacity`: the word bound of the row writer, the largest
  `rowBound` of its rows.
* `NativeDecidingGraph.Block.PrepProgram`: a program that writes the packing configurations and
  the rows of an iteration.
* `NativeDecidingGraph.Block.chargedCode`: the bit unpacker followed by the table driver.

## Main results

* `NativeDecidingGraph.Block.rows_program`: one program writes the rows of every iteration in
  `cost * depth + 3` steps.
* `NativeDecidingGraph.Block.prepare_program`: one program prepares every charged decision.
* `NativeDecidingGraph.Block.charged_exec_retained`: on every charged bit string, the charged
  decision returns the iteration decoder's verdict on the candidate it encodes, and on
  acceptance leaves `IterationRetained`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry ShrinkVertexStep NativeBlock LayoutExpression

section Rows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The rows of an iteration of `depth` visits with `r` final lanes, stored one after another in
the order of `Schedule`: the row of each visit is `rowState` of its frame, linked into the next
visit. -/
@[expose] def decisionRows (i t : Params) (r shapes : ℕ) :
    (depth n : ℕ) → Cursor → ℕ → Fin (rowSize T i t * depth) → ℕ
  | 0, _, _, _ => fun _ => 0
  | k + 1, n, c, raw =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    fun a => Fin.append (rowState T i t f (nextSuffix T r k) (fun _ => 0)).regs
      (decisionRows i t r shapes k (T.nextBases n) (f.nextCursor T) (raw + f.indexWords T))
      (a.cast (by rw [Nat.mul_succ, Nat.add_comm]))

/-- The visit after the linked row of `s`: the next frame of its layout, one row further on.
This is the right side of `NativeBlock.Visit.advance_eq` at the row stride. -/
@[expose] def advanceRow (i t : Params) (s : Visit.State) : Visit.State :=
  let x := Visit.layout T s (s.remaining + 1)
  { s with
    n := T.nextBases s.n
    cursor := x.nextCursor T
    raw := s.raw + x.indexWords T
    address := s.address + rowSize T i t }

/-- The words the writer of one row handles at visit `s`: the registers it leaves for the next
row (those of `advanceRow` after a linked row, those of `s` after the last row), the row, and
the end address of the row. -/
@[expose] def rowBound (i t : Params) (link : Bool) (s : Visit.State) : ℕ :=
  Finset.univ.sup (Visit.inputs (if link then advanceRow T i t s else s)) +
    Finset.univ.sup (visitWords T i t link s) + (s.address + rowSize T i t)

/-- The largest `rowBound` of the rows written from `s` with `k` linked rows left: the linked
rows with `k - 1, …, 0` further visits, then the last row. -/
@[expose] def rowPeak (i t : Params) : ℕ → Visit.State → ℕ
  | 0, s => rowBound T i t false { s with remaining := 0 }
  | k + 1, s => max (rowBound T i t true { s with remaining := k })
      (rowPeak i t k (advanceRow T i t { s with remaining := k }))

/-- The word bound of the row writer from `s`: the countdown after its first decrement, and the
`rowPeak` of its rows. -/
@[expose] def writerCapacity (i t : Params) (s : Visit.State) : ℕ :=
  match s.remaining with
  | 0 => 0
  | k + 1 => max k (rowPeak T i t k s)

/-- The registers of the row writer hold the registers of visit `s` below the scratch registers,
then zero and one. -/
private structure Live {extra : ℕ} (s : Visit.State) (x : Data ((14 + extra) + 2)) : Prop where
  words : ∀ j : Fin 14, x.regs ((j.castAdd extra).castAdd 2) = Visit.inputs s j
  zero : x.regs (Fin.natAdd (14 + extra) 0) = 0
  one : x.regs (Fin.natAdd (14 + extra) 1) = 1

/-- Some visit is left. -/
private def positive (extra : ℕ) : Cond ((14 + extra) + 2) :=
  .lt (Fin.natAdd (14 + extra) 0) (((1 : Fin 14).castAdd extra).castAdd 2)

private theorem positive_iff {extra : ℕ} {s : Visit.State} {x : Data ((14 + extra) + 2)}
    (live : Live s x) : (positive extra).Holds x ↔ 0 < s.remaining := by
  change x.regs _ < x.regs _ ↔ _
  rw [live.zero, live.words]
  rfl

/-- A word bound on the largest entry bounds every entry. -/
private theorem fits_entry {w m : ℕ} {f : Fin m → ℕ} (h : Fits w (Finset.univ.sup f))
    (a : Fin m) : Fits w (f a) :=
  h.of_le (Finset.le_sup (f := f) (Finset.mem_univ a))

/-- A linked row: main's `NativeBlock.Visit.write_linked` at the row expressions, with its
successor registers those of `advanceRow`. -/
private theorem linked_phase (i t : Params) (ne : T.degrees ≠ []) :
    ∃ need ticks : ℕ, ∀ extra ≥ need, ∃ prog : Code .exact ((14 + extra) + 2),
      ∀ s (x : Data ((14 + extra) + 2)) w,
        (∀ j : Fin 14, x.regs ((j.castAdd extra).castAdd 2) =
          Visit.inputs s j + if j = 1 then 1 else 0) →
        x.regs (Fin.natAdd (14 + extra) 1) = 1 → Fits w (rowBound T i t true s) →
        ∃ y, ExecWithin w prog x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (visitWords T i t true s)).getD · 0)
            s.address (rowSize T i t) ∧
          (∀ j : Fin 14,
            y.regs ((j.castAdd extra).castAdd 2) = Visit.inputs (advanceRow T i t s) j) ∧
          ∀ j : Fin 2, y.regs (Fin.natAdd (14 + extra) j) = x.regs (Fin.natAdd (14 + extra) j) := by
  obtain ⟨need, ticks, run⟩ := Visit.write_linked T.port (T.degrees.headD T.port)
    (T.degrees.headD T.port) (Fintype.card D) T.fieldGrowth (rowSize T i t) T.degrees.tail _
    (visit_forms T i t true)
  refine ⟨need, ticks, fun extra room => ?_⟩
  obtain ⟨prog, exec⟩ := run extra room
  refine ⟨prog, fun s x w words unit fit => ?_⟩
  have next : Visit.advance T.port (T.degrees.headD T.port) (T.degrees.headD T.port)
      (Fintype.card D) T.fieldGrowth (rowSize T i t) T.degrees.tail s (s.remaining + 1) =
      advanceRow T i t s := Visit.advance_eq ne s _ _
  simp only [rowBound, ↓reduceIte] at fit
  obtain ⟨y, go, mem, regs, keep⟩ := exec s x w words unit
    (fun j => (congrArg (Fits w <| Visit.inputs · j) next).mpr (fits_entry (by fits) j))
    (fits_entry (by fits)) (fit.of_le (by omega))
  exact ⟨y, go, mem, fun j => (regs j).trans (congrArg (Visit.inputs · j) next), keep⟩

/-- The last row: `LayoutExpression.Bank.write_counted` at the row expressions, without a
decrement. -/
private theorem last_phase (i t : Params) :
    ∃ need ticks : ℕ, ∀ extra ≥ need, ∃ prog : Code .exact ((14 + extra) + 2),
      ∀ s (x : Data ((14 + extra) + 2)) w, Live s x → Fits w (rowBound T i t false s) →
        ∃ y, ExecWithin w prog x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (visitWords T i t false s)).getD · 0)
            s.address (rowSize T i t) := by
  obtain ⟨need, ticks, run⟩ := (visit_forms T i t false).write_counted
    (dst := Visit.State.address) (Scalar.input 12) 1 false (fun j => Scalar.input j)
  refine ⟨need, ticks, fun extra room => ?_⟩
  obtain ⟨prog, exec⟩ := run extra room
  refine ⟨prog, fun s x w live fit => ?_⟩
  simp only [rowBound, Bool.false_eq_true, ↓reduceIte] at fit
  obtain ⟨y, go, mem, -⟩ := exec s x w (fun j => by simp [live.words j]) nofun nofun
    (fits_entry (by fits)) (fits_entry (by fits)) (fit.of_le (by omega))
  exact ⟨y, go, mem⟩

/-- Writing the row of the first visit, then the rows of the later visits after it, writes the
rows of the iteration. -/
private theorem install_rows (i t : Params) (r shapes k n raw base : ℕ) (c : Cursor)
    (mem : ℕ → ℕ) :
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    ScratchInput.installPrefix (ScratchInput.installPrefix mem
        ((List.ofFn (rowState T i t f (nextSuffix T r k) (fun _ => 0)).regs).getD · 0) base
        (rowSize T i t))
      ((List.ofFn (decisionRows T i t r shapes k (T.nextBases n) (f.nextCursor T)
        (raw + f.indexWords T))).getD · 0) (base + rowSize T i t) (rowSize T i t * k) =
    ScratchInput.installPrefix mem ((List.ofFn (decisionRows T i t r shapes (k + 1) n c raw)).getD
      · 0) base (rowSize T i t * (k + 1)) := by
  intro f
  have h : rowSize T i t + rowSize T i t * k = rowSize T i t * (k + 1) := by ring
  rw [ScratchInput.installPrefix_append, List.ofFn_congr h]
  exact congrArg (ScratchInput.installPrefix mem _ base) h

private theorem install_empty (R : ℕ) (mem L : ℕ → ℕ) (base : ℕ) :
    ScratchInput.installPrefix mem L base (R * 0) = mem := by
  rw [Nat.mul_zero]
  exact ScratchInput.installPrefix_zero ..

/-- From a visit with `k` linked rows left, the loop of linked rows and then the last row write
the rows of the remaining iteration. -/
private theorem loop_rows {i t : Params} {extra tl tf w : ℕ}
    {linked last : Code .exact ((14 + extra) + 2)}
    (link : ∀ s (x : Data ((14 + extra) + 2)),
      (∀ j : Fin 14, x.regs ((j.castAdd extra).castAdd 2) =
        Visit.inputs s j + if j = 1 then 1 else 0) →
      x.regs (Fin.natAdd (14 + extra) 1) = 1 → Fits w (rowBound T i t true s) →
      ∃ y, ExecWithin w linked x y tl ∧
        y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (visitWords T i t true s)).getD · 0)
          s.address (rowSize T i t) ∧
        (∀ j : Fin 14,
          y.regs ((j.castAdd extra).castAdd 2) = Visit.inputs (advanceRow T i t s) j) ∧
        ∀ j : Fin 2, y.regs (Fin.natAdd (14 + extra) j) = x.regs (Fin.natAdd (14 + extra) j))
    (final : ∀ s (x : Data ((14 + extra) + 2)), Live s x → Fits w (rowBound T i t false s) →
      ∃ y, ExecWithin w last x y tf ∧
        y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (visitWords T i t false s)).getD · 0)
          s.address (rowSize T i t))
    (k : ℕ) (s : Visit.State) (x : Data ((14 + extra) + 2))
    (live : Live { s with remaining := k } x) (fit : Fits w (rowPeak T i t k s)) :
    ∃ z y, ExecWithin w (.loop (positive extra) linked) x z ((tl + 2) * k + 2) ∧
      ExecWithin w last z y tf ∧
      y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (decisionRows T i t s.suffix s.shapes
        (k + 1) s.n s.cursor s.raw)).getD · 0) s.address (rowSize T i t * (k + 1)) := by
  induction k generalizing s x with
  | zero =>
    obtain ⟨y, run, mem⟩ := final _ x live fit
    refine ⟨x, y, ExecWithin.loop_exit (by rw [positive_iff live]; exact Nat.lt_irrefl 0), run, ?_⟩
    have rows := install_rows T i t s.suffix s.shapes 0 s.n s.raw s.address s.cursor x.mem
    dsimp only at rows
    rw [install_empty] at rows
    exact mem.trans rows
  | succ k ih =>
    let a : Visit.State := { s with remaining := k }
    have words (j : Fin 14) : x.regs ((j.castAdd extra).castAdd 2) =
        Visit.inputs a j + if j = 1 then 1 else 0 :=
      (live.words j).trans (by fin_cases j <;> rfl)
    obtain ⟨y, run, mem, regs, keep⟩ := link a x words live.one (fit.of_le (le_max_left ..))
    obtain ⟨z, u, rest, finish, image⟩ := ih (advanceRow T i t a) y
      ⟨regs, (keep 0).trans live.zero, (keep 1).trans live.one⟩ (fit.of_le (le_max_right ..))
    have go : (positive extra).Holds x := (positive_iff live).mpr (Nat.succ_pos k)
    refine ⟨z, u, (ExecWithin.loop_iter go run rest).mono (Nat.le_of_eq (by ring)), finish, ?_⟩
    rw [image, mem]
    exact install_rows T i t s.suffix s.shapes (k + 1) s.n s.raw s.address s.cursor x.mem

/-- One program, with a register count independent of the depth, writes the rows of every
iteration. It starts with the registers of visit `s` below its scratch registers, then zero and
one, and with the words of `writerCapacity` fitting. It writes `decisionRows` from `s.address`
in `cost * s.remaining + 3` steps and changes no other memory. -/
theorem rows_program (i t : Params) (ne : T.degrees ≠ []) :
    ∃ (extra cost : ℕ) (p : Code .exact ((14 + extra) + 2)), ∀ s (x : Data ((14 + extra) + 2)) w,
      (∀ j : Fin 14, x.regs ((j.castAdd extra).castAdd 2) = Visit.inputs s j) →
      x.regs (Fin.natAdd (14 + extra) 0) = 0 → x.regs (Fin.natAdd (14 + extra) 1) = 1 →
      Fits w (writerCapacity T i t s) →
      ∃ y, ExecWithin w p x y (cost * s.remaining + 3) ∧
        y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (decisionRows T i t s.suffix s.shapes
          s.remaining s.n s.cursor s.raw)).getD · 0) s.address (rowSize T i t * s.remaining) := by
  obtain ⟨nl, tl, linked⟩ := linked_phase T i t ne
  obtain ⟨nf, tf, last⟩ := last_phase T i t
  obtain ⟨pl, runL⟩ := linked (max nl nf) (le_max_left ..)
  obtain ⟨pf, runF⟩ := last (max nl nf) (le_max_right ..)
  refine ⟨max nl nf, tl + tf + 2, .branch (positive _)
    (.seq (tick 1 _ true) (.seq (.loop (positive _) pl) pf)) .skip, ?_⟩
  rintro ⟨n, suffix, d, c, raw, shapes, address⟩ x w words zero one cap
  have live : Live ⟨n, suffix, d, c, raw, shapes, address⟩ x := ⟨words, zero, one⟩
  cases d with
  | zero =>
    refine ⟨x, (ExecWithin.branch_neg (by rw [positive_iff live]; exact Nat.lt_irrefl 0)
      ⟨0, le_rfl, .skip⟩).mono (by omega), ?_⟩
    exact (install_empty ..).symm
  | succ k =>
    let s : Visit.State := ⟨n, suffix, k + 1, c, raw, shapes, address⟩
    have budget : Fits w (max k (rowPeak T i t k s)) := cap
    obtain ⟨a, dec, amem, aregs, akeep⟩ := tick_exec (w := w) (env := Visit.inputs
      { s with remaining := k }) 1 true x (fun j => (words j).trans (by fin_cases j <;> rfl))
      (fun _ => one) (fun _ => budget.of_le (le_max_left ..))
    obtain ⟨z, y, loop, finish, image⟩ :=
      loop_rows T (fun s x => runL s x w) (fun s x => runF s x w) k s a
      ⟨aregs, (akeep 0).trans zero, (akeep 1).trans one⟩ (budget.of_le (le_max_right ..))
    refine ⟨y, (ExecWithin.branch_pos ((positive_iff live).mpr (Nat.succ_pos k))
      (dec.seq (loop.seq finish))).mono ?_, image.trans (by rw [amem])⟩
    simp only [Bool.toNat_true]
    nlinarith

end Rows

section Prepare

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The initial registers of the row writer of `rows_program` at visit `s`: the registers of `s`,
`extra` zero scratch registers, then zero and one. -/
@[expose] def writerRegs (extra : ℕ) (s : Visit.State) : Fin ((14 + extra) + 2) → ℕ :=
  Fin.append (Fin.append (Visit.inputs s) (fun _ : Fin extra => 0)) ![0, 1]

/-- The initial state of the preparation at visit `s` over memory `mem`: main's packing-row
generator `NativeBlock.BitInput.generate` for the configurations at `cfg` of a bit string at
`src` with initial width `W`, then the row writer at `s`. -/
@[expose] def prepareState (extra : ℕ) (s : Visit.State) (W cfg src : ℕ) (mem : ℕ → ℕ) :
    Data (23 + ((14 + extra) + 2)) :=
  (PackedFieldStream.Rows.initial (W + 1) (Nat.clog 2 (T.fieldGrowth + 1))
    (s.n * 2 ^ T.inputLanes s.suffix s.remaining) (2 ^ laneBits T.port 0 T.degrees)
    (guessRows T.port 0 T.degrees 1 * 8) (T.nextBases 1 * Fintype.card D) src s.cursor.guesses
    s.raw cfg T.fieldGrowth (divisor T.degrees) s.remaining mem).banks (writerRegs extra s)

/-- The step budget of the preparation at visit `s` with initial width `W`: that of
`NativeBlock.BitInput.generate_rows`, then `per` steps per row and three more. -/
@[expose] def prepareClock (per : ℕ) (s : Visit.State) (W : ℕ) : ℕ :=
  (5 * (stageBits T.fieldGrowth W + s.remaining * Nat.clog 2 (T.fieldGrowth + 1)) + 80) *
    s.remaining + 2 + (per * s.remaining + 3)

/-- The memory layout of a charged decision from visit `s`, in address order: the packing
configurations at `cfg`, the bit string at `src`, the rows at `s.address`, the guess words at
the cursor, and the raw refresh indices at `s.raw`. -/
structure TapeLayout (i t : Params) (s : Visit.State) (W cfg src : ℕ) : Prop where
  /-- The packing configurations end below the bit string. -/
  configuration : cfg + 28 * s.remaining ≤ src
  /-- The bit string ends below the rows. -/
  literal : src + guessBitCharge T T.fieldGrowth s.suffix s.remaining s.n W ≤ s.address
  /-- The rows end below the guess words. -/
  schedule : s.address + rowSize T i t * s.remaining ≤ s.cursor.guesses
  /-- The guess words end below the raw refresh indices. -/
  guesses : s.cursor.guesses + guessSize T s.suffix s.remaining s.n ≤ s.raw

/-- A one-row visit has a `TapeLayout`: the packing configurations at `0`, the bit string at `28`,
then the row, the guess words and the raw refresh indices, each where the previous one ends. -/
private example (i t : Params) (n suffix shapes W : ℕ) :
    let address := 28 + guessBitCharge T T.fieldGrowth suffix 1 n W
    let guesses := address + rowSize T i t
    TapeLayout T i t ⟨n, suffix, 1, ⟨⟨0, 0, 0, 0⟩, 0, 0, guesses, 0⟩,
      guesses + guessSize T suffix 1 n, shapes, address⟩ W 0 28 :=
  ⟨by norm_num, le_rfl, by norm_num, le_rfl⟩

/-- The program `p` prepares every charged decision in `prepareClock` steps: from
`prepareState`, under `TapeLayout` and fitting words, it writes the packing configurations at
`cfg` and the rows `decisionRows` at `s.address`, and changes no other memory. -/
@[expose] def PrepProgram (i t : Params) (extra per : ℕ)
    (p : Code .exact (23 + ((14 + extra) + 2))) : Prop :=
  ∀ s W cfg src (mem : ℕ → ℕ) w, TapeLayout T i t s W cfg src →
    Fits w ((W + 2) * (T.fieldGrowth + 1) ^ s.remaining) →
    Fits w (s.raw + indexSize T s.suffix s.remaining s.n) → Fits w (writerCapacity T i t s) →
    ∃ y, ExecWithin w p (prepareState T extra s W cfg src mem) y (prepareClock T per s W) ∧
      (Block.mk cfg _).Realizes y.mem (matrixWords (Equiv.refl _) (Equiv.refl _)
        (BitInput.rows T T.fieldGrowth s.suffix s.remaining s.n W src s.cursor.guesses s.raw)) ∧
      (Block.mk s.address _).Realizes y.mem
        (decisionRows T i t s.suffix s.shapes s.remaining s.n s.cursor s.raw) ∧
      ∀ a, (a < cfg ∨ cfg + 28 * s.remaining ≤ a) →
        (a < s.address ∨ s.address + rowSize T i t * s.remaining ≤ a) → y.mem a = mem a

/-- One program prepares every charged decision: main's packing-row generator, then the row
writer of `rows_program`. -/
theorem prepare_program (i t : Params) (ne : T.degrees ≠ []) :
    ∃ (extra per : ℕ) (p : Code .exact (23 + ((14 + extra) + 2))),
      PrepProgram T i t extra per p := by
  obtain ⟨extra, per, writer, run⟩ := rows_program T i t ne
  refine ⟨extra, per, BitInput.generate.followedBy writer, ?_⟩
  rintro s W cfg src mem w ⟨cfgEnd, srcEnd, rowsEnd, gEnd⟩ width room cap
  obtain ⟨a, pack, config, keep⟩ := BitInput.generate_rows T T.fieldGrowth (w := w)
    (r := s.suffix) (n := s.n) (S := src) (A := s.cursor.guesses) (R := s.raw) (dst := cfg)
    mem le_rfl width (by fits) (by fits) room (by fits)
  obtain ⟨b, rows, image⟩ := run s ⟨writerRegs extra s, a.mem⟩ w
    (fun j => by simp only [writerRegs, Fin.append_left]) (Fin.append_right ..)
    (Fin.append_right ..) cap
  obtain ⟨y, exec, view⟩ := ExecWithin.followedBy pack rows rfl
  have ym : y.mem = b.mem := by rw [← view]; rfl
  obtain ⟨written, outside⟩ := ScratchInput.eq_installPrefix_iff.mp image
  refine ⟨y, exec, fun j => ?_, ym ▸ written, fun z hc hs => ?_⟩
  · have top : j.val < s.remaining * 28 := j.isLt
    exact (congrFun ym _).trans ((outside (cfg + j.val) (.inl (by omega))).trans (config j))
  · exact (congrFun ym z).trans ((outside z hs).trans (keep z hc))

end Prepare

section Charged

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params}
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}

/-- The charged decision: main's bit unpacker, then the table driver of
`iteration_exec_retained` over the stored rows. -/
def chargedCode (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :=
  (RegisterLoop.code PackedFieldStream.splitCode PackedFieldStream.splitCode).followedBy
    (RegisterLoop.Decision.code (linkedCode T e shrink) (lastCode T e shrink) (rowFlag T i t))

/-- On every charged bit string `tape`, the charged decision returns the iteration decoder's
verdict on the candidate that `tape` encodes. It runs within the unpacker's budget plus that of
`iteration_exec_retained`, keeps every address below `low` outside the guess and index arrays,
and on acceptance leaves `IterationRetained`. The memory holds the packing configurations at
`cfg`, the bit string at `src`, the rows below the guess array and the incoming graph outside
both arrays. -/
theorem charged_exec_retained (machine : Decides i t shrink T.degrees.tail) {r depth n W : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)} {N : L.Network K}
    {I : Type} {F : I → Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r}
    {M : (k : I) → (F k).Network K}
    {paths : (k : I) → BlockTables.VertexIteration T r depth L (F k)}
    {decoder : SelectionDecoder (T.IterationTape r depth n) I}
    (decision : T.IterationDecision v r depth L N I F M paths decoder)
    (c : Cursor) (shapes w low raw base cfg src : ℕ)
    (tape : BitString (guessBitCharge T T.fieldGrowth r depth n W)) (mem : ℕ → ℕ)
    (fit : ∀ a, Fits w (mem a)) (one : Fits w 1)
    (packing : (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (BitInput.rows T T.fieldGrowth r depth n W src c.guesses raw)))
    (bits : ∀ i, mem (src + i.val) = (tape i).toNat)
    (width : depth ≠ 0 → Nat.clog 2 (W + 1) + depth * Nat.clog 2 (T.fieldGrowth + 1) ≤ w)
    (cfgEnd : cfg + depth * 28 ≤ c.guesses)
    (srcEnd : src + guessBitCharge T T.fieldGrowth r depth n W ≤ c.guesses)
    (sep : c.guesses + guessSize T r depth n ≤ raw) (room : Fits w (raw + indexSize T r depth n))
    (schedule : Schedule T i t w low r shapes mem depth n base c raw)
    (rowsEnd : base + rowSize T i t * depth ≤ c.guesses)
    (start : Starts T r shapes mem c depth L N)
    (tables : RootTables (fun a => (a < c.guesses ∨ c.guesses + guessSize T r depth n ≤ a) ∧
      (a < raw ∨ raw + indexSize T r depth n ≤ a)) c shapes n (2 ^ T.degrees.headD T.port)
      (T.inputLanes r depth) T.grid.resolution) :
    let candidate := ((iterationBits T e T.fieldGrowth r depth n W).symm tape).val
    ∃ z, ExecWithin w (chargedCode T e shrink) ((RegisterLoop.initial cfg depth mem).banks
        (RegisterLoop.Decision.initial (r := rowSize T i t) base depth mem).regs) z
        (BitInput.cost T T.fieldGrowth r depth n W + 61 * depth + 2 +
          (iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 7) * depth + 2)) ∧
      z.regs (Fin.natAdd 31 (RegisterLoop.bank (rowFlag T i t))) =
        (decoder.read candidate).isSome.toNat ∧
      (∀ a < low, (a < c.guesses ∨ c.guesses + guessSize T r depth n ≤ a) →
        (a < raw ∨ raw + indexSize T r depth n ≤ a) → z.mem a = mem a) ∧
      ∀ idx, decoder.read candidate = some idx →
        IterationRetained T v r z.mem (paths idx) N (M idx) c := by
  intro candidate
  have bounded : (RegisterLoop.initial (r := 28) cfg depth mem).Bounded w :=
    RegisterLoop.initial_bounded_iff.2 ⟨by fits, one, fit⟩
  obtain ⟨z, run, result⟩ := BitInput.exec_then T e tape mem packing bits width
    cfgEnd srcEnd sep room bounded
    (RegisterLoop.Decision.code (linkedCode T e shrink) (lastCode T e shrink) (rowFlag T i t))
    (RegisterLoop.Decision.initial (r := rowSize T i t) base depth mem).regs
    (fun tape (y : Data (rowSize T i t + 3)) =>
      y.regs (RegisterLoop.bank (rowFlag T i t)) = (decoder.read tape).isSome.toNat ∧
      (∀ a < low, (a < c.guesses ∨ c.guesses + guessSize T r depth n ≤ a) →
        (a < raw ∨ raw + indexSize T r depth n ≤ a) → y.mem a = mem a) ∧
      ∀ idx, decoder.read tape = some idx →
        IterationRetained T v r y.mem (paths idx) N (M idx) c)
    fun packed fit frame => by
      obtain ⟨y, check, flag, kept, retained⟩ := iteration_exec_retained T v e machine decision
        c shapes w low raw base packed
        (schedule.of_frame fun a _ hi => frame a (.inl (by omega)) (.inl (by omega)))
        (start.of_frame (fun a h => frame a h.1 h.2) tables) fit
      exact ⟨y, check, flag, fun a ha h₁ h₂ => (kept a ha).trans (frame a h₁ h₂), retained⟩
  simp only [Data.comap_regs, Data.comap_mem] at result
  exact ⟨z, run, result⟩

end Charged

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
