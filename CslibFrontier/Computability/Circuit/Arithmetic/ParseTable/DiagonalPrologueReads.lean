/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnSingleton
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusCartierEntry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Start state and prepared reads of the diagonal verifier

A job column of `NativeJobColumnSingleton.program` starts from `NativeJobColumnGuess.initial` on
the caller data `NativeJobColumnSingleton.caller`. Its prologue draws the guessed index and
exponents and copies the active description by `NativeColumnGuessCopy`. At the end of the
column's tail, the Cartier entry reads its input from the static region that `packStaticRegion`
writes. The diagonal verifier places all of this at the addresses of its memory map
`DiagonalLayout`. This file states, at those addresses, what the verifier starts from, what its
prologue leaves behind, and what the Cartier entry reads from the static region.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStartRegs`: the registers of the
  prologue's initial state, from the memory map and the caller registers.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalOrigStartRow`: the row of words
  that the columns of the row adjacency observe at this start state.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStartRegs_eq`: for a stored
  description of length `storeLen`, the initial registers of the prologue are
  `diagonalStartRegs`. They depend on neither the stored words nor the caller memory.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalStartRegs_fits`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalOrigStartRow_bits`: the start
  registers fit in `w` bits once the caller registers, the address of column A and the bounds of
  the guessed words do, and then so does every word of the start row.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.verifier_prep_reads`: after the copy,
  memory below `adviceLen` is the start memory, the source and target rows and the exponents are
  boxed where the Cartier entry reads them, and the description with the guessed source index is
  copied to `dest`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionRead.cartierImage`: memory
  that holds the static region holds the input of the Cartier entry program, with the frames at
  `tier3Base`, if the region ends there.
-/
public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open NativeBoundary CartierRow

/-! ### Start registers and start row -/

/-- The registers of the initial state of the prologue for the memory map `L` and the caller
registers `regs`: the 61 registers of the guess bank of `NativeJobColumnGuess`, which draws at
`adviceLen` and copies by `L.copyLayout`, followed by the caller bank of
`NativeJobColumnSingleton.caller`, with the target index at `storeLen` and the seed index at
`seedBase`. -/
def diagonalStartRegs (w a H colL : ℕ) (L : DiagonalLayout) {q : ℕ} (regs : Fin q → ℕ) :
    Fin (61 + (q + 9)) → ℕ :=
  (NativeJobColumnGuess.initial w L.h a H colL L.adviceLen L.copyLayout
    (NativeJobColumnSingleton.caller L.h L.storeLen L.seedBase ⟨regs, fun _ => 0⟩)).regs

/-- For a stored description of length `storeLen` and any caller `x`, the registers of the
prologue's initial state are `diagonalStartRegs` of `x.regs`: they depend on neither the stored
words nor the memory of `x`. -/
theorem diagonalStartRegs_eq {rD dw q : ℕ} (D : Stored rD dw) (w a H colL : ℕ)
    (L : DiagonalLayout) (hLen : D.serialize.length = L.storeLen) (x : Data q) :
    (NativeJobColumnGuess.initial w L.h a H colL L.adviceLen
      (NativeColumnGuessCopy.layout D L.h 0 L.adviceLen L.dest)
      (NativeJobColumnSingleton.caller L.h L.storeLen L.seedBase x)).regs =
      diagonalStartRegs w a H colL L x.regs := by
  rw [L.copyLayout_eq D hLen]
  simp only [diagonalStartRegs, NativeJobColumnGuess.initial, NativeJobColumnSingleton.caller,
    PackedWords.checkedInput, Data.banks, PackedWords.initial]
  rw [congrArg Data.regs (NativeColumnGuessCopy.initial_replace_mem L.h a H colL L.adviceLen
    L.copyLayout x.mem fun _ => 0)]
  rfl

/-- The start registers fit in `w` bits when the caller registers, column A, twice the bound `H`
of an index, the field size `a` less one and the exponent bound `colL` do. -/
theorem diagonalStartRegs_fits {w a H colL q : ℕ} (L : DiagonalLayout) {regs : Fin q → ℕ}
    (hregs : ∀ j, Fits w (regs j)) (hCA : Fits w L.cABase) (hH : 2 * H < 2 ^ w)
    (ha : a ≤ 2 ^ w) (hL : colL < 2 ^ w) :
    ∀ j, Fits w (diagonalStartRegs w a H colL L regs j) := by
  have hAdv := hCA.of_le L.adviceLen_le_cABase
  have hSeed : Fits w (L.seedBase + (L.h + 2)) :=
    hAdv.of_le ((Nat.le_add_right _ L.graphAdvLen).trans (Nat.le_add_right _ (L.h + 2)))
  have hx : (⟨regs, fun _ => 0⟩ : Data q).Bounded w := ⟨hregs, fun _ => fits_zero w⟩
  have hDest : Fits w (L.adviceLen + NativeColumnGuess.words L.h) :=
    hCA.of_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact (NativeJobColumnGuess.initial_bounded_of_layout L.copyLayout _
    (NativeJobColumnSingleton.caller_bounded _ hx hAdv hSeed) (L.copyLayout_valid w hCA)
    hDest hH ha hL).1

/-- The row of words that the columns of the row adjacency observe at the start state, with
program counter `0` and the registers `diagonalStartRegs`. -/
def diagonalOrigStartRow (w a H colL : ℕ) (L : DiagonalLayout) {q : ℕ}
    (regs : Fin q → ℕ) : List ℕ :=
  let s : Registers (61 + (q + 9)) := ⟨0, diagonalStartRegs w a H colL L regs⟩
  List.ofFn fun c : Fin (61 + (q + 9) + 2) => (RowAdjacency.columnAt c).observe (some (.next s))

/-- The start row has one word per column of the row adjacency. -/
theorem diagonalOrigStartRow_length (w a H colL : ℕ) (L : DiagonalLayout) {q : ℕ}
    (regs : Fin q → ℕ) : (diagonalOrigStartRow w a H colL L regs).length = 61 + (q + 9) + 2 :=
  List.length_ofFn

/-- Entry `c` of the start row is the word observed by column `RowAdjacency.columnAt c`. -/
theorem diagonalOrigStartRow_getD (w a H colL : ℕ) (L : DiagonalLayout) {q : ℕ}
    (regs : Fin q → ℕ) (c : Fin (61 + (q + 9) + 2)) :
    (diagonalOrigStartRow w a H colL L regs).getD c.val 0 =
      (RowAdjacency.columnAt c).observe
        (some (.next ⟨0, diagonalStartRegs w a H colL L regs⟩)) := by
  simp only [diagonalOrigStartRow, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left c.isLt, Option.getD_some, Fin.eta]

/-- Every word of the start row has at most `w` bits when the start registers fit in `w`
bits. -/
theorem diagonalOrigStartRow_bits {w a H colL q : ℕ} {L : DiagonalLayout} {regs : Fin q → ℕ}
    (hregs : ∀ j, Fits w (diagonalStartRegs w a H colL L regs j)) :
    ∀ x ∈ diagonalOrigStartRow w a H colL L regs, x.bits.length ≤ w := by
  intro x hx
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
  apply Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow
  cases RowAdjacency.columnAt c with
  | status | value => exact Nat.two_pow_pos _
  | reg i => exact hregs i

/-! ### The prepared memory -/

/-- Reads of the memory `mem` prepared by the description copy at the addresses of `L`, from the
start memory `startMem` with the guesses `raw` installed at `adviceLen`, when the stored
description has length `storeLen`: below `adviceLen` it agrees with `startMem`, the source row, the
target row and the exponents are boxed at `L.entrySrc`, and the description with the source index
`src` is copied to `dest`. -/
theorem verifier_prep_reads {ι : Type*} [Fintype ι] [DecidableEq ι] {V rD dw b H colL : ℕ}
    (D : Stored rD dw) (L : DiagonalLayout) (param : ι ≃ Fin L.h)
    (target src : Index ι (Fin b) H) (m_e : ι → Fin (colL + 1)) (startMem mem : ℕ → ℕ)
    (raw : NativeColumnGuess.Raw V L.h) (hLen : D.serialize.length = L.storeLen)
    (hPrep : Prepared D param target src m_e
      (NativeColumnGuessCopy.layout D L.h 0 L.adviceLen L.dest)
      (PackedWords.install startMem L.adviceLen raw) mem) :
    (∀ q < L.adviceLen, mem q = startMem q) ∧
    TorusEntryInput.Boxed L.entrySrc param src target (fun l => (m_e l).val) mem ∧
    ∀ j < L.adviceLen, mem (L.dest + j) = (description D param src)[j]?.getD 0 := by
  rw [L.copyLayout_eq D hLen] at hPrep
  refine ⟨fun q hq => ?_, hPrep.entry, fun j hj => ?_⟩
  · rw [hPrep.image.outside q (Or.inl (hq.trans_le (Nat.le_add_right _ _))),
      PackedWords.install_outside _ _ _ (Or.inl hq)]
  · have h := hPrep.description j
    rwa [descriptionView, ite_eq_left (show j < L.copyLayout.descriptionWords from hj)] at h

/-! ### The input of the Cartier entry -/

/-- Memory that holds the static region holds the input of the Cartier entry program, as
`CartierImage` states it: the header at `cartierCfgPtr`, the bit frame with destination
`tier3Base`, the guess frame after it, and the evaluator words with the scratch sizes `sdN`, `uN`
and `seU`, provided the region ends at or below `tier3Base`. -/
theorem StaticRegionRead.cartierImage {inp : StaticRegionInput} {mem : ℕ → ℕ}
    (rd : StaticRegionRead inp mem)
    (hend : inp.topPtr + (packStaticRegion inp).rawWords.length ≤ inp.tier3Base) :
    CartierImage mem (packStaticRegion inp).tcfg.cartierCfgPtr inp.tier3Base inp.pinsBit
      inp.pinsGuess inp.sdN inp.uN inp.seU := by
  have bd := packStaticRegion_bounds inp
  have hg := inp.guessTbl_eq
  refine CartierImage.of_packed ?_ (frameTables_iff.mpr ⟨rd.bitTblMem, hg ▸ rd.guessTblMem⟩) ?_ ?_
  · rw [← hg]
    change Block.HoldsList _ ((packStaticRegion inp).cartierCfg.words ++
      (packStaticRegion inp).pipeWords) mem
    exact Block.holdsList_append_iff.mpr ⟨rd.cartierCfgMem, rd.pipeWordsMem⟩
  · have := bd.hdrEnd
    change inp.topPtr + 77 + 13 ≤ _
    omega
  · have := bd.guessTblEnd
    rw [hg] at this
    omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
