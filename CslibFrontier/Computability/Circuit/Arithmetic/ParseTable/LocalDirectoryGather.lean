/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.CopyDelimitedBits
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Gathering the records of local jobs: the `pre` segment

The issuer `SegmentIssuer` emits a job from a twelve-cell record that names its six segments;
for a local job these are `localJobSegments`. A gather program writes these records for every job
`(b, s)` of a layout, where `b` is a base and `s` a lane. This file holds its first phases on 48
registers: the initialization, and the phases that write the segment `pre` of a job into an arena
and store the record cells that do not depend on `adm` and `recv`. `pre` is a base blob followed
by the delimited lane data. The phases read their addresses and sizes from a header in memory
whose address is in `hdrBase`, and from the entry of the base whose address is in `basePtr`, so
the same code serves every layout:

* header words `0`, `22`: the claim base and the distance from a job's first claim word to the
  end of its claims;
* header words `6` to `10`: the advice base, the `WindowConfig` header, the range frame, the
  window buffer and the lane buffer of `WriteLocalJobLane.code`;
* header words `11`, `12`: the addresses of the bits of `mid` and `post`;
* header words `13` to `19`: the first record, the arena start, the layout table, the number of
  bases, the number of lanes, the number of bits of the lane index and the number of zeros before
  them;
* entry words `0` to `3`: the address and length of the base blob, and the address and number of
  rows of the seed table.

## Main definitions

* `LocalDirectoryGather.stepInit`: load the loop registers from the header.
* `LocalDirectoryGather.stepEmitLane`: write the lane data with `WriteLocalJobLane.code`.
* `LocalDirectoryGather.stepCopyPre`: copy the base blob with `ArrayCopy.exactProgram` and append
  the lane data delimited by `CopyDelimitedBits.code`.
* `LocalDirectoryGather.stepEmitPreRec`: store the `pre`, claim, `mid` and `post` cells.

## Main results

* `LocalDirectoryGather.stepInit_exec`, `LocalDirectoryGather.stepEmitLane_exec`,
  `LocalDirectoryGather.stepCopyPre_exec` and `LocalDirectoryGather.stepEmitPreRec_exec`: the
  contracts of these phases.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalDirectoryGather

open Cslib.WordRAM Cslib.Encoding

/-! ### Registers

Registers `0` to `9` hold the loop state, `10` to `13` are scratch, and every callee runs in
registers `14` to `47`. -/

/-- Address of the header. -/
abbrev hdrBase : Fin 48 := 0
/-- Address of the entry of the current base; the layout index on entry. -/
abbrev basePtr : Fin 48 := 1
/-- Number of bases still to do. -/
abbrev bRem : Fin 48 := 2
/-- The current lane. -/
abbrev sCur : Fin 48 := 3
/-- Number of lanes of a base. -/
abbrev laneCount : Fin 48 := 4
/-- Address of the current record. -/
abbrev curRec : Fin 48 := 5
/-- Index of the current job. -/
abbrev idxCur : Fin 48 := 6
/-- Next free arena address. -/
abbrev arenaPtr : Fin 48 := 7
/-- Holds zero. -/
abbrev zero : Fin 48 := 8
/-- Holds one. -/
abbrev one : Fin 48 := 9
/-- Scratch register; holds the start of `pre` after `stepCopyPre`. -/
abbrev t0 : Fin 48 := 10
private abbrev t1 : Fin 48 := 11
private abbrev t2 : Fin 48 := 12
private abbrev t3 : Fin 48 := 13
private abbrev c0 : Fin 48 := 14
/-- Callee register `1`; holds the end of `pre` after `stepCopyPre`. -/
abbrev c1 : Fin 48 := 15
private abbrev c2 : Fin 48 := 16
private abbrev c3 : Fin 48 := 17
private abbrev c4 : Fin 48 := 18
private abbrev c5 : Fin 48 := 19
private abbrev c6 : Fin 48 := 20
private abbrev c7 : Fin 48 := 21
private abbrev c8 : Fin 48 := 22
/-- Callee register `9`; holds the end of the lane data after `stepEmitLane`. -/
abbrev c9 : Fin 48 := 23

/-- Callee register `i` is register `14 + i`. -/
private abbrev callee {k : ℕ} (hk : k ≤ 34) (i : Fin k) : Fin 48 := ⟨14 + i.val, by omega⟩

/-! ### Phases -/

/-- The initialization phase: set the constants, start the job index at zero, load the address
of the layout's base entries, and load the number of bases, the number of lanes, the first record
and the arena start. -/
def stepInit : Code .exact 48 :=
  ram_exact[
    zero ← #0; one ← #1; idxCur ← #0;
    t0 ← #15; t0 ← hdrBase + t0; t0 ← *t0;
    t0 ← t0 + basePtr; basePtr ← *t0;
    t0 ← #16; t0 ← hdrBase + t0; bRem ← *t0;
    t0 ← #17; t0 ← hdrBase + t0; laneCount ← *t0;
    t0 ← #13; t0 ← hdrBase + t0; curRec ← *t0;
    t0 ← #14; t0 ← hdrBase + t0; arenaPtr ← *t0
  ]

/-- Load the first five arguments of `WriteLocalJobLane.code`. -/
private def prepLane1 : Code .exact 48 :=
  ram_exact[
    t0 ← #7; t0 ← hdrBase + t0; c0 ← *t0;
    t0 ← #8; t0 ← hdrBase + t0; c1 ← *t0;
    t0 ← #6; t0 ← hdrBase + t0; c2 ← *t0;
    t0 ← #2; t0 ← basePtr + t0; c3 ← *t0;
    t0 ← #3; t0 ← basePtr + t0; c4 ← *t0
  ]

/-- Load the last five arguments of `WriteLocalJobLane.code`. -/
private def prepLane2 : Code .exact 48 :=
  ram_exact[
    c5 ← sCur;
    t0 ← #19; t0 ← hdrBase + t0; c6 ← *t0;
    t0 ← #18; t0 ← hdrBase + t0; c7 ← *t0;
    t0 ← #9; t0 ← hdrBase + t0; c8 ← *t0;
    t0 ← #10; t0 ← hdrBase + t0; c9 ← *t0
  ]

/-- Save the arena cursor and the lane length, and set up the copy of the base blob into the
arena. -/
private def prepCopyBase : Code .exact 48 :=
  ram_exact[
    t0 ← arenaPtr;
    t2 ← #10; t2 ← hdrBase + t2; t2 ← *t2;
    t1 ← c9 - t2;
    c0 ← *basePtr;
    c1 ← arenaPtr;
    t3 ← basePtr + one; c2 ← *t3
  ]

/-- Set up the delimited copy of the lane data after the base blob. -/
private def prepCopyLane : Code .exact 48 :=
  ram_exact[c0 ← t2; c1 ← c1 + c2; c2 ← t1]

/-- Advance the arena cursor past `pre` and store the `pre` and claim cells of the record. -/
private def storePreClaims : Code .exact 48 :=
  ram_exact[
    arenaPtr ← c1;
    *curRec ← t0;
    t2 ← curRec + one; *t2 ← arenaPtr;
    t2 ← t2 + one;
    c0 ← *hdrBase; c0 ← c0 + idxCur; *t2 ← c0;
    t2 ← t2 + one;
    t3 ← #22; t3 ← hdrBase + t3; t3 ← *t3;
    c0 ← c0 + t3; *t2 ← c0
  ]

/-- Store the `mid` cells of the record. -/
private def storeMid : Code .exact 48 :=
  ram_exact[
    t2 ← #4; t2 ← curRec + t2;
    t3 ← #11; t3 ← hdrBase + t3; c0 ← *t3; *t2 ← c0;
    t2 ← t2 + one; c1 ← #2; c0 ← c0 + c1; *t2 ← c0
  ]

/-- Store the `post` cells of the record. -/
private def storePost : Code .exact 48 :=
  ram_exact[
    t2 ← #8; t2 ← curRec + t2;
    t3 ← #12; t3 ← hdrBase + t3; c0 ← *t3; *t2 ← c0;
    t2 ← t2 + one; c1 ← #3; c0 ← c0 + c1; *t2 ← c0
  ]

/-- Write the lane data into the lane buffer. -/
def stepEmitLane : Code .exact 48 :=
  .seq prepLane1 (.seq prepLane2 (WriteLocalJobLane.code.rename (callee le_rfl)))

/-- Write `pre` into the arena: the base blob, then the delimited lane data. -/
def stepCopyPre : Code .exact 48 :=
  .seq prepCopyBase (.seq (ArrayCopy.exactProgram.rename (callee (by decide)))
    (.seq prepCopyLane (CopyDelimitedBits.code.rename (callee (by decide)))))

/-- Store the cells of the record that do not depend on `adm` and `recv`. -/
def stepEmitPreRec : Code .exact 48 :=
  .seq storePreClaims (.seq storeMid storePost)

/-! ### Register frames

Of the loop-state registers `0` to `9`, each phase keeps those it does not write, so that a
caller can carry them across a phase without unfolding it. -/

/-- `stepInit` keeps `hdrBase` and `sCur`; it writes the other loop-state registers. -/
theorem stepInit_preserves {i : Fin 48} (hi : i = hdrBase ∨ i = sCur) : stepInit.Preserves i := by
  rcases hi with rfl | rfl <;> decide

/-- `stepEmitLane` keeps the loop-state registers. -/
theorem stepEmitLane_preserves {i : Fin 48} (hi : i.val < 10) : stepEmitLane.Preserves i := by
  unfold stepEmitLane
  refine ⟨?_, ?_, Code.preserves_rename_of_offset _ _ (fun _ => rfl) i (.inl (by omega))⟩ <;>
    (revert hi; revert i; decide)

/-- `stepCopyPre` keeps the loop-state registers. -/
theorem stepCopyPre_preserves {i : Fin 48} (hi : i.val < 10) : stepCopyPre.Preserves i := by
  unfold stepCopyPre
  refine ⟨?_, Code.preserves_rename_of_offset _ _ (fun _ => rfl) i (.inl (by omega)), ?_,
    Code.preserves_rename_of_offset _ _ (fun _ => rfl) i (.inl (by omega))⟩ <;>
    (revert hi; revert i; decide)

/-- `stepEmitPreRec` keeps the loop-state registers other than `arenaPtr`, which it writes. -/
theorem stepEmitPreRec_preserves {i : Fin 48} (hi : i.val < 10) (hne : i ≠ arenaPtr) :
    stepEmitPreRec.Preserves i := by
  unfold stepEmitPreRec
  revert hne hi; revert i; decide

/-! ### Contracts -/

/-- In twenty steps and without writing memory, `stepInit` sets the constants, starts the job
index at zero, loads the entries address of layout `lamIdx` from the layout table at header word
`15`, and loads the number of bases and of lanes, the first record and the arena start from header
words `16`, `17`, `13` and `14`. -/
theorem stepInit_exec {w hdr0 lamIdx recs arena tbl bases lanes : ℕ} (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hRecs : x.mem (hdr0 + 13) = recs) (hArena : x.mem (hdr0 + 14) = arena)
    (hTbl : x.mem (hdr0 + 15) = tbl) (hBases : x.mem (hdr0 + 16) = bases)
    (hLanes : x.mem (hdr0 + 17) = lanes)
    (hFitHdr : Fits w (hdr0 + 17)) (hFitLam : Fits w (tbl + lamIdx)) :
    ∃ z, ExecWithin w stepInit x z 20 ∧ z.mem = x.mem ∧
      z.regs basePtr = x.mem (tbl + lamIdx) ∧ z.regs bRem = bases ∧ z.regs laneCount = lanes ∧
      z.regs curRec = recs ∧ z.regs idxCur = 0 ∧ z.regs arenaPtr = arena ∧
      z.regs zero = 0 ∧ z.regs one = 1 := by
  wram_exec [stepInit, hHdr, hLam, hRecs, hArena, hTbl, hBases, hLanes]
  wram_simp [hHdr]

/-- `stepEmitLane` writes `eLocalJobLane lane` at the lane buffer `dst0` (header word `10`) in
`WriteLocalJobLane.ticks` plus 28 steps and leaves its end in `c9`. It changes no memory cell
below `out0` (header word `8`) and none past the output. The lane index `v` is in `sCur`, the
other arguments of `WriteLocalJobLane.code` are header words `6` to `9`, `18` and `19` and entry
words `2` and `3`, and the other premises are those of `WriteLocalJobLane.exec`. -/
theorem stepEmitLane_exec {w hdr0 ent cfg0 out0 inp0 tbl0 pref r winBuf0 dst0 v : ℕ}
    {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {seeds : List (ℕ × ℕ)} {lane : LocalJobLane} (z : Data 48)
    (hShift : lane.shift = List.replicate pref false ++ BitString.lowBits r v)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = ent) (hS : z.regs sCur = v)
    (hInp : z.mem (hdr0 + 6) = inp0) (hCfg : z.mem (hdr0 + 7) = cfg0)
    (hOut : z.mem (hdr0 + 8) = out0) (hWBuf : z.mem (hdr0 + 9) = winBuf0)
    (hDst : z.mem (hdr0 + 10) = dst0) (hR : z.mem (hdr0 + 18) = r)
    (hPref : z.mem (hdr0 + 19) = pref) (hTbl : z.mem (ent + 2) = tbl0)
    (hRem : z.mem (ent + 3) = seeds.length)
    (hTable : seeds ≠ [] → WriteLocalJobLane.Source w out0
      (dst0 + (eLocalJobLane lane).length) tbl0 (Block.pairWords seeds) z.mem)
    (hSeeds : List.Forall₂ (fun p ow => WriteLocalJobLane.SeedSpec w cfg0 out0 inp0
      (dst0 + (eLocalJobLane lane).length) (v <<< pref) cfg argTbl gateTbl prefBits z.mem p.1
      p.2 ow) seeds lane.windowParams)
    (hWinBuf : ∀ win, some win ∈ lane.windowParams →
      out0 + 8 ≤ winBuf0 ∧ winBuf0 + 1 + (eFreeWindowParamsBin win).length ≤ dst0)
    (hOutDst : out0 ≤ dst0) (half : 0 < r → Fits w (v / 2))
    (room : Fits w (dst0 + (eLocalJobLane lane).length))
    (hFitHdr : Fits w (hdr0 + 19)) (hFitEnt : Fits w (ent + 3)) :
    ∃ y, ExecWithin w stepEmitLane z y
        (WriteLocalJobLane.ticks pref r cfg.dSub1 prefBits.length lane.windowParams + 28) ∧
      y.regs c9 = dst0 + (eLocalJobLane lane).length ∧
      Block.HoldsList dst0 ((eLocalJobLane lane).map Bool.toNat) y.mem ∧
      ∀ a, a < out0 ∨ dst0 + (eLocalJobLane lane).length ≤ a → y.mem a = z.mem a := by
  wram_exec [stepEmitLane, prepLane1, prepLane2, hH, hB, hS, hInp, hCfg, hOut, hWBuf, hDst, hR,
    hPref, hTbl, hRem]
  wram_call (WriteLocalJobLane.exec (lane := lane) (seeds := seeds) (cfg := cfg)
    (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (v := v)) renamed
    [hShift, hTable, hSeeds, hWinBuf, hOutDst, half, room] with y ⟨⟨hd, bits, frame⟩, _⟩
  exact ⟨le_rfl, hd, bits, frame⟩

/-- `stepCopyPre` writes `tag ++ delimit lane` at the arena cursor `ar` in
`7 * tag.length + 9 * lane.length + 22` steps. It copies the base blob `tag` from the address in
entry word `0`, with its length in entry word `1`, and appends the lane data `lane` from the lane
buffer (header word `10`), delimited; `c9` holds the end of the lane data. It leaves `ar` in `t0`
and the end of `pre` in `c1`, and changes no memory cell outside `pre`. The blob may overlap its
copy only in place, and the lane data lies below the arena or high enough above the copy of the
blob, as `ArrayCopy.exec_exact_with_registers` and `CopyDelimitedBits.exec` ask. -/
theorem stepCopyPre_exec {w hdr0 ent ar tagPtr laneBuf : ℕ} {tag lane : List Bool}
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = ent)
    (hA : z.regs arenaPtr = ar) (hO : z.regs one = 1) (hC9 : z.regs c9 = laneBuf + lane.length)
    (hLaneBuf : z.mem (hdr0 + 10) = laneBuf) (hTagPtr : z.mem ent = tagPtr)
    (hTagLen : z.mem (ent + 1) = tag.length)
    (hTag : Block.HoldsList tagPtr (tag.map Bool.toNat) z.mem)
    (hLane : Block.HoldsList laneBuf (lane.map Bool.toNat) z.mem)
    (hTagSep : tagPtr + tag.length ≤ ar ∨ ar + tag.length ≤ tagPtr ∨ tagPtr = ar)
    (hLaneSep : laneBuf + lane.length ≤ ar ∨ ar + tag.length + lane.length ≤ laneBuf + 1)
    (hFitHdr : Fits w (hdr0 + 10)) (hFitEnt : Fits w (ent + 1))
    (hFitTag : Fits w (tagPtr + tag.length)) (hFitLane : Fits w (laneBuf + lane.length))
    (hFitAr : Fits w (ar + tag.length + (delimit lane).length)) :
    ∃ y, ExecWithin w stepCopyPre z y (7 * tag.length + 9 * lane.length + 22) ∧
      y.regs t0 = ar ∧ y.regs c1 = ar + tag.length + (delimit lane).length ∧
      Block.HoldsList ar ((tag ++ delimit lane).map Bool.toNat) y.mem ∧
      ∀ a, a < ar ∨ ar + tag.length + (delimit lane).length ≤ a → y.mem a = z.mem a := by
  have hFit1 : Fits w 1 := hFitHdr.of_le (by omega)
  have hLen : (delimit lane).length = 2 * lane.length + 1 := length_delimit lane
  have hFitTagAr : Fits w (ar + tag.length) := hFitAr.of_le (by omega)
  wram_exec [stepCopyPre, prepCopyBase, hH, hB, hA, hO, hC9, hLaneBuf, hTagPtr, hTagLen]
  wram_call (ArrayCopy.exec_exact_with_registers (w := w)) renamed
    with y ⟨⟨img, src, dst, len⟩, regs⟩
  wram_simp at img src dst len
  have laneIn := hLane.frame (mem' := y.mem) fun a _ h => by
    rw [List.length_map] at h
    rw [img, ArrayCopy.copyPrefix_outside (by omega)]
  wram_exec * [prepCopyLane]
  wram_call (CopyDelimitedBits.exec (w := w) lane) renamed [laneIn]
    with u ⟨⟨hd', bits, frame⟩, regs'⟩
  wram_simp at frame
  wram_simp *
  refine ⟨by omega, ?_, fun a ha => by
    rw [frame a (by omega), img, ArrayCopy.copyPrefix_outside (by omega)]⟩
  rw [List.map_append]
  refine Block.HoldsList.append (fun i => ?_) (by simpa using bits)
  have hi : i.val < tag.length := by simpa using i.isLt
  change u.mem (ar + i.val) = _
  rw [frame _ (Or.inl (by omega)), img, ArrayCopy.copyPrefix_read hi]
  exact (hTag i).trans (by simp)

/-- `stepEmitPreRec` stores, in 34 steps, the cells of the record at `rec` (in `curRec`) that do
not depend on `adm` and `recv`: cells `0` and `1` get the start `preLo` and the end `preHi` of
`pre` (in `t0` and `c1`), cells `2` and `3` the claim range `cA + idx` to `cA + idx + span` of
the job `idx` (in `idxCur`), and cells `4`, `5` and `8`, `9` the ranges of the two bits of `mid`
and the three bits of `post`. The values `cA`, `mid`, `post` and `span` are header words `0`,
`11`, `12` and `22`; the header lies below the record or starts at least two cells after it, so
that no header word is read after a write to it. It sets `arenaPtr` to `preHi` and changes no
other memory cell. -/
theorem stepEmitPreRec_exec {w hdr0 rec idx preLo preHi cA mid post span : ℕ} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hCR : z.regs curRec = rec) (hI : z.regs idxCur = idx)
    (hO : z.regs one = 1) (ht0 : z.regs t0 = preLo) (hc1 : z.regs c1 = preHi)
    (hCA : z.mem hdr0 = cA) (hMid : z.mem (hdr0 + 11) = mid)
    (hPost : z.mem (hdr0 + 12) = post) (hSpan : z.mem (hdr0 + 22) = span)
    (hSep : hdr0 + 23 ≤ rec ∨ rec + 2 ≤ hdr0)
    (hFitHdr : Fits w (hdr0 + 22)) (hFitRec : Fits w (rec + 9))
    (hFitClaims : Fits w (cA + idx + span)) (hFitMid : Fits w (mid + 2))
    (hFitPost : Fits w (post + 3)) :
    ∃ y, ExecWithin w stepEmitPreRec z y 34 ∧ y.regs arenaPtr = preHi ∧
      y.mem rec = preLo ∧ y.mem (rec + 1) = preHi ∧ y.mem (rec + 2) = cA + idx ∧
      y.mem (rec + 3) = cA + idx + span ∧ y.mem (rec + 4) = mid ∧ y.mem (rec + 5) = mid + 2 ∧
      y.mem (rec + 8) = post ∧ y.mem (rec + 9) = post + 3 ∧
      ∀ a, a < rec ∨ a = rec + 6 ∨ a = rec + 7 ∨ rec + 10 ≤ a → y.mem a = z.mem a := by
  wram_exec [stepEmitPreRec, storePreClaims, storeMid, storePost, hH, hCR, hI, hO, ht0, hc1,
    hCA, hMid, hPost, hSpan]
  wram_simp *
  intro a ha
  wram_simp

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalDirectoryGather
