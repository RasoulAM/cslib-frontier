/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeColumnGuessCopy

/-!
# The memory map of the diagonal verifier

The diagonal verifier keeps all of its data in one word memory. `DiagonalLayout` records the
public numbers that fix where everything lies: the end of the program image, the room reserved
for the packed static words, the number of exponent words of a query, the length of the graph
advice, and the sizes of the column, guard and buffer regions. The addresses are consecutive
sums of these numbers, so they are known before the static words are packed.

In address order the memory holds:

* from address `0`, the program image, the static words, the seed index (`seedBase`) and the
  graph advice, which form the stored description of length `storeLen`, followed by the target
  index; together they are the advice, of length `adviceLen`;
* the guessed index and exponent words, from `adviceLen`;
* the copy of the active description (`dest`), followed by the copied exponents (`mBase`);
* column A (`cABase`, `Kcard` rows of `J` words);
* the guard bits, one word each (`cBBase`): `G` admission bits, a directory of `qDir` bits per
  arc (`dirBase`) and `Rc` payload bits (`payBase`);
* one width and one start word per arc (`widthBase`, `startBase`);
* from `tier3Base`, eight words, the window and lane buffers (`winBuf`, `laneBuf`), the records
  (`recsBase`, twelve words per column) and the arena (`arenaBase`).

`DiagonalLayout.copyLayout` is the argument of the description copy of
`NativeColumnGuessCopy` at these addresses (`DiagonalLayout.copyLayout_eq`), and
`DiagonalLayout.entrySrc` locates the source row, the target row and the exponents that the copy
hands to the entry packer.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.guardBitCount`: the number of guard bits.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalLayout`: the public numbers of
  the memory map, with its addresses `DiagonalLayout.dest`, `DiagonalLayout.cABase`,
  `DiagonalLayout.tier3Base`, `DiagonalLayout.arenaBase` and the others above.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalLayout.copyLayout`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalLayout.entrySrc`: the description
  copy and the entry sources at these addresses.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalLayout.copyLayout_valid`: the
  copy layout is valid at every word width that fits `cABase`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalLayout.entrySrc_below_cABase`:
  the entry sources lie below column A.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open NativeBoundary

/-- The number of bits the diagonal verifier guesses in its guard column: `G` admission bits,
`qDir` directory bits for each of the `outB * deg * 2 ^ r` arcs, and `Rc` payload bits. -/
@[expose] def guardBitCount (G outB deg r qDir Rc : ℕ) : ℕ :=
  G + outB * deg * 2 ^ r * qDir + Rc

/-- The public numbers that fix the memory map of the diagonal verifier. -/
structure DiagonalLayout where
  /-- First word after the program image, where the static words start. -/
  topPtr : ℕ
  /-- Words reserved for the packed static words. -/
  pad : ℕ
  /-- Number of exponent words of a query; an index has `h + 2` words. -/
  h : ℕ
  /-- Number of graph advice words. -/
  graphAdvLen : ℕ
  /-- Number of rows of column A. -/
  Kcard : ℕ
  /-- Number of output bases. -/
  outB : ℕ
  /-- Degree of the tables. -/
  deg : ℕ
  /-- Number of bits indexing the `2 ^ r` columns of one output base. -/
  r : ℕ
  /-- Number of admission bits. -/
  G : ℕ
  /-- Directory bits per arc. -/
  qDir : ℕ
  /-- Number of payload bits. -/
  Rc : ℕ
  /-- Words reserved for the window buffer. -/
  winCap : ℕ
  /-- Words reserved for the lane buffer. -/
  laneCap : ℕ

namespace DiagonalLayout

/-- Start of the seed index, after the static words. -/
@[expose] def seedBase (L : DiagonalLayout) : ℕ := L.topPtr + L.pad
/-- Length of the stored description, which starts at address `0`: the program image, the
static words, the seed index and the graph advice. -/
@[expose] def storeLen (L : DiagonalLayout) : ℕ := L.seedBase + (L.h + 2) + L.graphAdvLen
/-- Length of the advice, which starts at address `0`: the stored description, then the target
index from `storeLen`. The guessed index and exponent words start at `adviceLen`. -/
@[expose] def adviceLen (L : DiagonalLayout) : ℕ := L.storeLen + (L.h + 2)
/-- Start of the copy of the active description and the exponents, after the guessed words. -/
@[expose] def dest (L : DiagonalLayout) : ℕ := L.adviceLen + NativeColumnGuess.words L.h
/-- Start of the copied exponents, after the copied description. -/
@[expose] def mBase (L : DiagonalLayout) : ℕ := L.dest + L.adviceLen
/-- Start of column A, after the copy. -/
@[expose] def cABase (L : DiagonalLayout) : ℕ := L.mBase + L.h
/-- Number of columns: `2 ^ r` for each output base. -/
@[expose] def J (L : DiagonalLayout) : ℕ := L.outB * 2 ^ L.r
/-- Number of arcs: `deg * 2 ^ r` for each output base. -/
@[expose] def E (L : DiagonalLayout) : ℕ := L.outB * L.deg * 2 ^ L.r
/-- Number of guard bits. -/
@[expose] def guardBits (L : DiagonalLayout) : ℕ := guardBitCount L.G L.outB L.deg L.r L.qDir L.Rc
/-- Start of the guard bits, after the `Kcard` rows of `J` words of column A. -/
@[expose] def cBBase (L : DiagonalLayout) : ℕ := L.cABase + L.Kcard * L.J
/-- Start of the directory bits, after the admission bits. -/
@[expose] def dirBase (L : DiagonalLayout) : ℕ := L.cBBase + L.G
/-- Start of the payload bits, after the directory bits. -/
@[expose] def payBase (L : DiagonalLayout) : ℕ := L.dirBase + L.E * L.qDir
/-- Start of the arc widths, after the guard bits. -/
@[expose] def widthBase (L : DiagonalLayout) : ℕ := L.cBBase + L.guardBits
/-- Start of the arc starts, after the arc widths. -/
@[expose] def startBase (L : DiagonalLayout) : ℕ := L.widthBase + L.E
/-- Start of tier 3, the last region of the map, after the arc starts. -/
@[expose] def tier3Base (L : DiagonalLayout) : ℕ := L.startBase + L.E
/-- Start of the window buffer, eight words into tier 3. -/
@[expose] def winBuf (L : DiagonalLayout) : ℕ := L.tier3Base + 8
/-- Start of the lane buffer, after the window buffer. -/
@[expose] def laneBuf (L : DiagonalLayout) : ℕ := L.winBuf + L.winCap
/-- Start of the records, after the lane buffer. -/
@[expose] def recsBase (L : DiagonalLayout) : ℕ := L.laneBuf + L.laneCap
/-- Start of the arena, after twelve record words per column. -/
@[expose] def arenaBase (L : DiagonalLayout) : ℕ := L.recsBase + 12 * L.J

/-- The description copy at these addresses: the stored description from address `0`, the
guessed index at `adviceLen`, the guessed exponents after it, and the output at `dest`. -/
@[expose] def copyLayout (L : DiagonalLayout) : DescriptionCopy.Append.Layout :=
  ⟨0, L.adviceLen, L.adviceLen + (L.h + 2), L.dest, L.storeLen, L.h + 2, L.h⟩

/-- The source row, target row and exponents that the copy hands to the entry packer. -/
@[expose] def entrySrc (L : DiagonalLayout) : TorusEntryInput.Layout :=
  entrySources L.copyLayout

/-- For a description of length `storeLen`, the copy layout of `NativeColumnGuessCopy` with the
guesses at `adviceLen` and the output at `dest` is `copyLayout`. -/
theorem copyLayout_eq {rD dw : ℕ} (D : Stored rD dw) (L : DiagonalLayout)
    (hLen : D.serialize.length = L.storeLen) :
    NativeColumnGuessCopy.layout D L.h 0 L.adviceLen L.dest = L.copyLayout := by
  simp only [NativeColumnGuessCopy.layout, NativeBoundary.layout, copyLayout, hLen]

/-- The copy layout is valid, with exactly its active words reserved, at every word width that
fits `cABase`. -/
theorem copyLayout_valid (L : DiagonalLayout) (w : ℕ) (hFitCA : Fits w L.cABase) :
    L.copyLayout.Valid w L.copyLayout.activeWords := by
  have hEnd : L.dest + L.copyLayout.activeWords = L.cABase := by
    simp only [copyLayout, DescriptionCopy.Append.Layout.activeWords,
      DescriptionCopy.Append.Layout.descriptionWords, cABase, mBase, adviceLen, Nat.add_assoc]
  refine ⟨?_, ?_, ?_, le_rfl, hEnd ▸ hFitCA⟩ <;>
    simp only [copyLayout, dest, adviceLen, NativeColumnGuess.words] <;> omega

/-- The source row, the target row and the exponents handed to the entry packer lie below
column A. -/
theorem entrySrc_below_cABase (L : DiagonalLayout) :
    L.entrySrc.source + (L.h + 2) ≤ L.cABase ∧
    L.entrySrc.target + (L.h + 2) ≤ L.cABase ∧
    L.entrySrc.exponent + L.h ≤ L.cABase := by
  simp only [entrySrc, entrySources, copyLayout, DescriptionCopy.Append.Layout.indexOutput,
    DescriptionCopy.Append.Layout.exponentOutput, DescriptionCopy.Append.Layout.descriptionWords,
    cABase, mBase, adviceLen, dest, NativeColumnGuess.words]
  exact ⟨by omega, by omega, by omega⟩

/-! ### Order of the regions -/

/-- The static words end before the end of the advice. -/
theorem topPtr_add_pad_le_adviceLen (L : DiagonalLayout) : L.topPtr + L.pad ≤ L.adviceLen :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

/-- The advice ends below column A. -/
theorem adviceLen_le_cABase (L : DiagonalLayout) : L.adviceLen ≤ L.cABase :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

/-- Column A starts at or below tier 3. -/
theorem cABase_le_tier3Base (L : DiagonalLayout) : L.cABase ≤ L.tier3Base :=
  (Nat.le_add_right _ _).trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))

/-- The arc widths start at or below tier 3. -/
theorem widthBase_le_tier3Base (L : DiagonalLayout) : L.widthBase ≤ L.tier3Base :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- Tier 3 starts before the arena. -/
theorem tier3Base_le_arenaBase (L : DiagonalLayout) : L.tier3Base ≤ L.arenaBase :=
  (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _)

/-- The payload bits end exactly at the arc widths: the guard bits are the admission bits, the
directory and the payload, in this order. -/
theorem payBase_add_Rc (L : DiagonalLayout) : L.payBase + L.Rc = L.widthBase := by
  simp only [widthBase, guardBits, guardBitCount, payBase, dirBase, E, Nat.add_assoc]

end DiagonalLayout

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
