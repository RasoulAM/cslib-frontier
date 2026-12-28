/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGather
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryLayout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Gathering the records of local jobs: the header and the `pre` phase of a job

`ParseTable/LocalDirectoryGather` holds the phases of the gather program that writes the issuer
records of the jobs `(b, s)` of a layout. They read their addresses and sizes from a 23-word header
and from the seven-word entries `BaseEntry` of the layout's bases. This file gives the header the
structure `GatherCfg`, states in `GatherSpec` what the program reads to write the segment `pre` of
a job and the record cells that do not depend on `adm` and `recv`, and proves that the three
phases that do so, run in sequence, write them.

## Main definitions

* `GatherCfg`, `GatherCfg.toList`: the header and its 23 stored words.
* `LocalDirectoryGather.GatherSpec`: the header, the base entries, the base bits, the seed tables
  and the seeds of a layout in memory, and the placement of the buffers, the records and the arena.
* `LocalDirectoryGather.stepEmitPre`: `stepEmitLane`, then `stepCopyPre`, then `stepEmitPreRec`.

## Main results

* `LocalDirectoryGather.stepEmitPre_exec`: from memory as `GatherSpec` describes it below the range
  frame, `stepEmitPre` writes `pre` of job `(b, s)` at the arena cursor and stores its `pre`,
  claim, `mid` and `post` cells.
* `LocalDirectoryGather.stepEmitPre_preserves`: the loop-state registers it keeps.
* `LocalDirectoryGather.GatherSpec.mem_hdr`, `LocalDirectoryGather.GatherSpec.mem_entry`: the
  header words and the entry words in memory that agrees below the range frame;
  `LocalDirectoryGather.GatherSpec.entry_end_le`, `LocalDirectoryGather.GatherSpec.record_bounds`
  and `LocalDirectoryGather.GatherSpec.outFrame_le_recsBase` place the entries and the records.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Jobs Cslib.Encoding

/-- The 23-word header of the gather program, one word per field. `stepInit` and the `pre` phases
`stepEmitLane`, `stepCopyPre` and `stepEmitPreRec` read words 0, 6–19 and 22; words 1–5, 20 and 21
locate the halo words and the received blocks. -/
structure GatherCfg where
  /-- Base of the claim words: the claims of job `i` start at `cABase + i`. -/
  cABase : ℕ
  /-- Base of the array that the halo words are read from. -/
  cBBase : ℕ
  /-- Base of the directory headers of the received blocks. -/
  dirBase : ℕ
  /-- Base of the payloads of the received blocks. -/
  payBase : ℕ
  /-- Base of the payload widths, one per arc. -/
  widthArr : ℕ
  /-- Base of the payload offsets, one per arc. -/
  startArr : ℕ
  /-- Base of the advice values read by `WriteLocalJobLane.code`. -/
  inputBase : ℕ
  /-- Address of the `WindowConfig` header. -/
  winCfgBase : ℕ
  /-- Address of the eight-word range frame of `WriteLocalJobLane.code`. -/
  outFrame : ℕ
  /-- Address of the window buffer of `WriteLocalJobLane.code`. -/
  winBuf : ℕ
  /-- Address of the buffer that receives the lane data. -/
  laneBuf : ℕ
  /-- Address of the stored bits `[true, false]`. -/
  midPtr : ℕ
  /-- Address of the stored bits `[true, false, false]`. -/
  postPtr : ℕ
  /-- Address of the first record. -/
  recsBase : ℕ
  /-- Address where the arena of the segments starts. -/
  arenaBase : ℕ
  /-- Base of the layout table: entry `lamIdx` is the address of the layout's base entries. -/
  layoutTblPtr : ℕ
  /-- Number of bases. -/
  outB : ℕ
  /-- Number of lanes of a base. -/
  twoPowR : ℕ
  /-- Number of bits of a lane. -/
  rVal : ℕ
  /-- Number of zeros before the lane bits in the shift of a lane. -/
  prefZeros : ℕ
  /-- Width of a directory header. -/
  qDir : ℕ
  /-- Number of received blocks of a job. -/
  recvCount : ℕ
  /-- Distance from the first claim word of a job to the end of its claims. -/
  claimsSpan : ℕ

/-- The header as stored, one word per field, in the order of the fields. -/
@[expose] def GatherCfg.toList (c : GatherCfg) : List ℕ :=
  [c.cABase, c.cBBase, c.dirBase, c.payBase, c.widthArr, c.startArr, c.inputBase,
   c.winCfgBase, c.outFrame, c.winBuf, c.laneBuf, c.midPtr, c.postPtr, c.recsBase,
   c.arenaBase, c.layoutTblPtr, c.outB, c.twoPowR, c.rVal, c.prefZeros, c.qDir,
   c.recvCount, c.claimsSpan]

namespace LocalDirectoryGather

/-- The `pre` phase of a job: write the lane data, copy `pre` into the arena and store the record
cells that do not depend on `adm` and `recv`. -/
def stepEmitPre : Code .exact 48 :=
  .seq stepEmitLane (.seq stepCopyPre stepEmitPreRec)

/-- `stepEmitPre` keeps the loop-state registers other than `arenaPtr`, which it writes. -/
theorem stepEmitPre_preserves {i : Fin 48} (hi : i.val < 10) (hne : i ≠ arenaPtr) :
    stepEmitPre.Preserves i :=
  ⟨stepEmitLane_preserves hi, stepCopyPre_preserves hi, stepEmitPreRec_preserves hi hne⟩

/-- What the gather program reads to write `pre` and the first record cells of the jobs of a
layout, in memory `mem`: the header `gcfg` at `hdr0`, the entries `baseEntries` at `baseTbl0`,
seven words per base, and for every base `b` its bits and its seed table at the addresses of its
entry. The seeds of lane `s` of base `b` are related to its windows `wps b s` by
`WriteLocalJobLane.SeedSpec` with the written region `[outFrame, 2 ^ w)`: as every block that
`WriteLocalJobLane.code` reads ends at an address that fits a word, each lies below `outFrame`.
All of this lies below `outFrame`; the range frame, the lane buffer, the records and the arena
follow in this order, with the window buffer between the range frame and the lane buffer when a
lane has a window. -/
structure GatherSpec (w hdr0 baseTbl0 : ℕ) (gcfg : GatherCfg) (wcfg : WindowConfig)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool)
    (baseEntries : Fin gcfg.outB → BaseEntry) (baseObjs : Fin gcfg.outB → LocalJobBase)
    (seeds : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (mem : ℕ → ℕ) : Prop where
  /-- There are `2 ^ rVal` lanes. -/
  twoPow : gcfg.twoPowR = 2 ^ gcfg.rVal
  /-- The header holds `gcfg`. -/
  gcfgMem : Block.HoldsList hdr0 gcfg.toList mem
  /-- The entry of base `b` is at `baseTbl0 + 7 * b`. -/
  baseMem : ∀ b, Block.HoldsList (baseTbl0 + 7 * b.val) (baseEntries b).toList mem
  /-- The entry of base `b` holds the number of its bits. -/
  baseTagLen : ∀ b, (baseEntries b).baseTagLen =
    (WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).length
  /-- The bits of base `b`, one `0`/`1` word per bit. -/
  baseTagMem : ∀ b, Block.HoldsList (baseEntries b).baseTagPtr
    ((WordEmitter.stream true (delimit (eLocalJobBase (baseObjs b)))).map Bool.toNat) mem
  /-- The entry of base `b` holds the number of its seeds. -/
  seedCount : ∀ b, (baseEntries b).seedCount = (seeds b).length
  /-- The seed table of base `b`, two words per seed. -/
  seedsMem : ∀ b, Block.HoldsList (baseEntries b).seedTblPtr (Block.pairWords (seeds b)) mem
  /-- The seeds of base `b` give the windows of each lane `s`. -/
  seedsSpec : ∀ b s, List.Forall₂ (fun p ow => WriteLocalJobLane.SeedSpec w gcfg.winCfgBase
    gcfg.outFrame gcfg.inputBase (2 ^ w) ((BitString.equivFin gcfg.rVal s).val <<< gcfg.prefZeros)
    wcfg argTbl gateTbl prefBits mem p.1 p.2 ow) (seeds b) (wps b s)
  /-- The header lies below the range frame. -/
  belowHdr : hdr0 + 23 ≤ gcfg.outFrame
  /-- The entries lie below the range frame. -/
  belowBaseTbl : baseTbl0 + 7 * gcfg.outB ≤ gcfg.outFrame
  /-- The bits of every base lie below the range frame. -/
  belowBaseTag : ∀ b, (baseEntries b).baseTagPtr + (baseEntries b).baseTagLen ≤ gcfg.outFrame
  /-- The seed tables lie below the range frame. -/
  belowSeeds : ∀ b, (baseEntries b).seedTblPtr + 2 * (seeds b).length ≤ gcfg.outFrame
  /-- The end of the bits of `mid` fits a word. -/
  fitMid : Fits w (gcfg.midPtr + 2)
  /-- The end of the bits of `post` fits a word. -/
  fitPost : Fits w (gcfg.postPtr + 3)
  /-- The lane buffer follows the range frame. -/
  outLane : gcfg.outFrame ≤ gcfg.laneBuf
  /-- Every window, after its tag, fits in the window buffer between the range frame and the
  lane buffer. -/
  winCap : ∀ b s win, some win ∈ wps b s →
    gcfg.outFrame + 8 ≤ gcfg.winBuf ∧
      gcfg.winBuf + 1 + (eFreeWindowParamsBin win).length ≤ gcfg.laneBuf
  /-- The lane data of every job fits in the lane buffer, before the records. -/
  laneRecs : ∀ b s,
    gcfg.laneBuf +
      (eLocalJobLane ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩).length ≤
      gcfg.recsBase
  /-- The twelve-cell records of the jobs end before the arena. -/
  recsAr : gcfg.recsBase + 12 * (gcfg.outB * gcfg.twoPowR) ≤ gcfg.arenaBase
  /-- The end of the claims of every job fits a word. -/
  fitClaimsEnd : ∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal),
    Fits w (gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      gcfg.claimsSpan)

/-! ### Reading the seeds below the range frame -/

/-- A block outside `[out0, 2 ^ w)` whose end fits a word lies below `out0`, so it keeps its
contents in memory that agrees below `out0`, and lies outside `[out0, top)` for every `top`. -/
private theorem block_reframe {w out0 a n top : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : Block.HoldsList a xs mem) (hn : xs.length = n) (apart : a + n ≤ out0 ∨ 2 ^ w ≤ a)
    (fits : Fits w (a + n)) (agree : ∀ c, c < out0 → mem' c = mem c) :
    Block.HoldsList a xs mem' ∧ (a + n ≤ out0 ∨ top ≤ a) := by
  have hb : a + n ≤ out0 := apart.resolve_right fun h' => by unfold Fits at fits; omega
  exact ⟨h.frame fun c _ hc => agree c (by omega), .inl hb⟩

private theorem source_reframe {w out0 a top : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : WriteLocalJobLane.Source w out0 (2 ^ w) a xs mem)
    (agree : ∀ c, c < out0 → mem' c = mem c) : WriteLocalJobLane.Source w out0 top a xs mem' :=
  have h' := block_reframe (top := top) h.holds rfl h.apart h.fits agree
  ⟨h'.1, h'.2, h.fits⟩

/-- A seed whose blocks lie outside `[out0, 2 ^ w)` reads the same blocks in memory that agrees
below `out0`, for every end `top` of the written region. -/
private theorem seedSpec_reframe {w cfg0 out0 inp0 top shift cursor laneBase : ℕ}
    {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {mem mem' : ℕ → ℕ} {ow : Option FreeWindowParams}
    (h : WriteLocalJobLane.SeedSpec w cfg0 out0 inp0 (2 ^ w) shift cfg argTbl gateTbl prefBits mem
      cursor laneBase ow) (agree : ∀ c, c < out0 → mem' c = mem c) :
    WriteLocalJobLane.SeedSpec w cfg0 out0 inp0 top shift cfg argTbl gateTbl prefBits mem'
      cursor laneBase ow := by
  cases h with
  | mkNone hCur => exact .mkNone hCur
  | mkSome win hCur hShift hLane hWin =>
    have F := hWin.fitRanges
    obtain ⟨hdr, hdrA⟩ := block_reframe (top := top) hWin.header (by simp [WindowConfig.toList])
      hWin.headerApart F.fitCfg agree
    obtain ⟨arg, argA⟩ := block_reframe (top := top) hWin.argTable (Block.pairWords_length _)
      hWin.argApart F.fitArgTab agree
    obtain ⟨gate, gateA⟩ := block_reframe (top := top) hWin.gateTable (Block.pairWords_length _)
      hWin.gateApart F.fitGateTab agree
    exact .mkSome win hCur hShift hLane
      { hWin with
        header := hdr, headerApart := hdrA, argTable := arg, argApart := argA,
        gateTable := gate, gateApart := gateA, prefBlock := source_reframe hWin.prefBlock agree,
        valsL := source_reframe hWin.valsL agree, valsG := source_reframe hWin.valsG agree,
        query := source_reframe hWin.query agree }

/-- The bits of a static part: the base bits, tagged, then the delimited lane data. -/
private theorem delimit_eLocalJobStatic (base : LocalJobBase) (lane : LocalJobLane) :
    delimit (eLocalJobStatic ⟨base, lane⟩) =
      WordEmitter.stream true (delimit (eLocalJobBase base)) ++ delimit (eLocalJobLane lane) := by
  simp only [eLocalJobStatic_apply, encProd_apply, delimit, WordEmitter.stream, ↓reduceIte,
    List.flatMap_append, List.append_assoc]

/-! ### The phases on `GatherSpec` -/

variable {w hdr0 baseTbl0 : ℕ} {gcfg : GatherCfg} {wcfg : WindowConfig}
  {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
  {baseEntries : Fin gcfg.outB → BaseEntry} {baseObjs : Fin gcfg.outB → LocalJobBase}
  {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
  {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)} {mem0 : ℕ → ℕ}

section Spec

variable (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
  seeds wps mem0)

include spec

/-- The lane of job `(b, s)` is below `2 ^ rVal`, and its record ends before the arena. -/
theorem GatherSpec.record_bounds (b : Fin gcfg.outB) (s : BitString gcfg.rVal) :
    (BitString.equivFin gcfg.rVal s).val < gcfg.twoPowR ∧
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) + 12 ≤
        gcfg.arenaBase := by
  have hk : (BitString.equivFin gcfg.rVal s).val < gcfg.twoPowR := by
    rw [spec.twoPow]; exact (BitString.equivFin gcfg.rVal s).isLt
  have := spec.recsAr
  have h := Nat.mul_le_mul_right gcfg.twoPowR b.isLt
  rw [Nat.succ_mul] at h
  exact ⟨hk, by omega⟩

/-- In memory that agrees below the range frame with `mem0`, header word `k` is field `k` of
`gcfg`. -/
theorem GatherSpec.mem_hdr {mem : ℕ → ℕ} (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (k v : ℕ) (hk : k < 23 := by decide) (hv : gcfg.toList[k]! = v := by rfl) :
    mem (hdr0 + k) = v := by
  have hk' : k < gcfg.toList.length := hk
  rw [hBel _ (by have := spec.belowHdr; omega), spec.gcfgMem.get k hk', ← hv,
    getElem!_pos gcfg.toList k hk']

/-- The entry of base `b` lies below the range frame. -/
theorem GatherSpec.entry_end_le (b : Fin gcfg.outB) :
    baseTbl0 + 7 * b.val + 7 ≤ gcfg.outFrame := by
  have := spec.belowBaseTbl
  have := Nat.mul_le_mul_left 7 b.isLt
  omega

/-- In a layout with a base `b`, the range frame lies before the records. -/
theorem GatherSpec.outFrame_le_recsBase (b : Fin gcfg.outB) : gcfg.outFrame ≤ gcfg.recsBase :=
  spec.outLane.trans ((Nat.le_add_right ..).trans (spec.laneRecs b fun _ => false))

/-- In memory that agrees below the range frame with `mem0`, word `k` of the entry of base `b`
is word `k` of `baseEntries b`. -/
theorem GatherSpec.mem_entry {mem : ℕ → ℕ} (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (b : Fin gcfg.outB) (k v : ℕ) (hk : k < 7 := by decide)
    (hv : (baseEntries b).toList[k]! = v := by rfl) :
    mem (baseTbl0 + 7 * b.val + k) = v := by
  have hk' : k < (baseEntries b).toList.length := hk
  have := spec.entry_end_le b
  rw [hBel _ (by omega), (spec.baseMem b).get k hk', ← hv,
    getElem!_pos (baseEntries b).toList k hk']

private theorem emitLane_of_spec (b : Fin gcfg.outB) (s : BitString gcfg.rVal) {lane : LocalJobLane}
    (hl : lane = ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitS : Fits w (BitString.equivFin gcfg.rVal s).val)
    (hFitLane : Fits w (gcfg.laneBuf + (eLocalJobLane lane).length)) :
    ∃ y, ExecWithin w stepEmitLane z y
        (WriteLocalJobLane.ticks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length (wps b s) +
          28) ∧
      y.regs c9 = gcfg.laneBuf + (eLocalJobLane lane).length ∧
      Block.HoldsList gcfg.laneBuf ((eLocalJobLane lane).map Bool.toNat) y.mem ∧
      ∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
        y.mem a = z.mem a := by
  subst hl
  have := spec.outLane
  have hFitOut : Fits w gcfg.outFrame := hFitLane.of_le (by omega)
  have hFitHdr := hFitOut.of_le spec.belowHdr
  have hFitEnt := hFitOut.of_le (spec.entry_end_le b)
  have hSeeds := spec.belowSeeds b
  exact stepEmitLane_exec (seeds := seeds b) z
    (congrArg _ (by simpa [BitString.lsbValue_ofFn] using
      (BitString.lowBits_lsbValue (List.ofFn s)).symm)) hH hB hS
    (spec.mem_hdr hBel 6 gcfg.inputBase) (spec.mem_hdr hBel 7 gcfg.winCfgBase)
    (spec.mem_hdr hBel 8 gcfg.outFrame) (spec.mem_hdr hBel 9 gcfg.winBuf)
    (spec.mem_hdr hBel 10 gcfg.laneBuf) (spec.mem_hdr hBel 18 gcfg.rVal)
    (spec.mem_hdr hBel 19 gcfg.prefZeros) (spec.mem_entry hBel b 2 (baseEntries b).seedTblPtr)
    ((spec.mem_entry hBel b 3 (baseEntries b).seedCount).trans (spec.seedCount b))
    (fun _ => ⟨(spec.seedsMem b).frame fun a _ ha => hBel a (by
        rw [Block.pairWords_length] at ha; omega),
      .inl (by rw [Block.pairWords_length]; omega),
      by rw [Block.pairWords_length]; exact hFitOut.of_le hSeeds⟩)
    ((spec.seedsSpec b s).imp fun _ _ h => seedSpec_reframe h hBel)
    (spec.winCap b s) (by omega)
    (fun _ => hFitS.of_le (Nat.div_le_self _ 2)) hFitLane (hFitHdr.of_le (by omega))
    (hFitEnt.of_le (by omega))

private theorem copyPre_of_spec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    {lane : LocalJobLane}
    (hl : lane = ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩)
    {pre : List Bool} (hp : pre = delimit (eLocalJobStatic ⟨baseObjs b, lane⟩))
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1)
    (hC9 : z.regs c9 = gcfg.laneBuf + (eLocalJobLane lane).length)
    (hLane : Block.HoldsList gcfg.laneBuf ((eLocalJobLane lane).map Bool.toNat) z.mem)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + pre.length)) :
    ∃ y, ExecWithin w stepCopyPre z y
        (7 * (baseEntries b).baseTagLen + 9 * (eLocalJobLane lane).length + 22) ∧
      y.regs t0 = arCur ∧ y.regs c1 = arCur + pre.length ∧
      Block.HoldsList arCur (pre.map Bool.toNat) y.mem ∧
      ∀ a, a < arCur ∨ arCur + pre.length ≤ a → y.mem a = z.mem a := by
  rw [delimit_eLocalJobStatic] at hp
  subst hp
  have hTagLen := spec.baseTagLen b
  have hTagBel := spec.belowBaseTag b
  have hLR : gcfg.laneBuf + (eLocalJobLane lane).length ≤ gcfg.recsBase := hl ▸ spec.laneRecs b s
  have := spec.outLane; have := spec.recsAr
  rw [List.length_append] at hFitAr
  have hFitOut : Fits w gcfg.outFrame := hFitAr.of_le (by omega)
  obtain ⟨y, hy, ht0, hc1, hbits, hfr⟩ := stepCopyPre_exec
    (tagPtr := (baseEntries b).baseTagPtr) z hH hB hA hO hC9 (spec.mem_hdr hBel 10 gcfg.laneBuf)
    (by simpa using spec.mem_entry hBel b 0 (baseEntries b).baseTagPtr)
    ((spec.mem_entry hBel b 1 (baseEntries b).baseTagLen).trans hTagLen)
    ((spec.baseTagMem b).frame fun a _ ha => hBel a (by
      rw [List.length_map, ← hTagLen] at ha; omega)) hLane
    (.inl (by omega)) (.inl (by omega)) ((hFitOut.of_le spec.belowHdr).of_le (by omega))
    ((hFitOut.of_le (spec.entry_end_le b)).of_le (by omega)) (hFitOut.of_le (by omega))
    (hFitAr.of_le (by omega)) (by rwa [← Nat.add_assoc] at hFitAr)
  refine ⟨y, by rw [hTagLen]; exact hy, ht0, by rw [hc1, List.length_append, Nat.add_assoc],
    hbits, fun a ha => hfr a (by rw [List.length_append] at ha; omega)⟩

private theorem preRec_of_spec {arCur arEnd idx : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (hidx : idx = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hCR : z.regs curRec = gcfg.recsBase + 12 * idx)
    (hI : z.regs idxCur = idx) (hO : z.regs one = 1) (ht0 : z.regs t0 = arCur)
    (hc1 : z.regs c1 = arEnd) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w gcfg.arenaBase) :
    ∃ y, ExecWithin w stepEmitPreRec z y 34 ∧ y.regs arenaPtr = arEnd ∧
      y.mem (gcfg.recsBase + 12 * idx) = arCur ∧ y.mem (gcfg.recsBase + 12 * idx + 1) = arEnd ∧
      y.mem (gcfg.recsBase + 12 * idx + 2) = gcfg.cABase + idx ∧
      y.mem (gcfg.recsBase + 12 * idx + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      y.mem (gcfg.recsBase + 12 * idx + 4) = gcfg.midPtr ∧
      y.mem (gcfg.recsBase + 12 * idx + 5) = gcfg.midPtr + 2 ∧
      y.mem (gcfg.recsBase + 12 * idx + 8) = gcfg.postPtr ∧
      y.mem (gcfg.recsBase + 12 * idx + 9) = gcfg.postPtr + 3 ∧
      ∀ a, a < gcfg.recsBase + 12 * idx ∨ a = gcfg.recsBase + 12 * idx + 6 ∨
        a = gcfg.recsBase + 12 * idx + 7 ∨ gcfg.recsBase + 12 * idx + 10 ≤ a →
        y.mem a = z.mem a := by
  subst hidx
  have hRec := (spec.record_bounds b s).2
  have := spec.outLane; have := spec.belowHdr; have := spec.laneRecs b s
  have hFitOut : Fits w gcfg.outFrame := hFitAr.of_le (by omega)
  exact stepEmitPreRec_exec z hH hCR hI hO ht0 hc1
    (by simpa using spec.mem_hdr hBel 0 gcfg.cABase) (spec.mem_hdr hBel 11 gcfg.midPtr)
    (spec.mem_hdr hBel 12 gcfg.postPtr) (spec.mem_hdr hBel 22 gcfg.claimsSpan)
    (.inl (by omega)) (hFitOut.of_le (by omega)) (hFitAr.of_le (by omega))
    (spec.fitClaimsEnd b s) spec.fitMid spec.fitPost

end Spec

/-- From memory that agrees below the range frame with memory `mem0` as `GatherSpec` describes it,
with `hdrBase` at the header, `basePtr` at the entry of base `b`, `sCur` at lane `s`, `curRec` at
the record and `idxCur` at the index `idx` of job `(b, s)`, `one` holding `1`, and an arena cursor
`arCur` in the arena such that the end of `pre` fits a word, `stepEmitPre` writes `pre`, the bits
`delimit (eLocalJobStatic ⟨baseObjs b, lane⟩)`, at `arCur` in
`WriteLocalJobLane.ticks … + 7 * baseTagLen + 9 * (eLocalJobLane lane).length + 84` steps and
leaves its end in `arenaPtr`. It stores the start and end of `pre`, the claim range `cABase + idx`
to `cABase + idx + claimsSpan`, and the ranges of the two bits of `mid` and the three bits of
`post` in cells `0` to `5`, `8` and `9` of the record. It changes no memory cell outside
`[outFrame, laneBuf + (eLocalJobLane lane).length)` (the range frame, the window buffer and the
lane data), these record cells and `pre`. -/
theorem stepEmitPre_exec
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds wps mem0) (b : Fin gcfg.outB) (s : BitString gcfg.rVal) {arCur : ℕ} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1) (hArGe : gcfg.arenaBase ≤ arCur)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFit : Fits w (arCur + (delimit (eLocalJobStatic
      ⟨baseObjs b, ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩⟩)).length)) :
    let idx := b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val
    let cell := gcfg.recsBase + 12 * idx
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let pre := delimit (eLocalJobStatic ⟨baseObjs b, lane⟩)
    ∃ y, ExecWithin w stepEmitPre z y
        (WriteLocalJobLane.ticks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length (wps b s) +
          7 * (baseEntries b).baseTagLen + 9 * (eLocalJobLane lane).length + 84) ∧
      y.regs arenaPtr = arCur + pre.length ∧ Block.HoldsList arCur (pre.map Bool.toNat) y.mem ∧
      y.mem cell = arCur ∧ y.mem (cell + 1) = arCur + pre.length ∧
      y.mem (cell + 2) = gcfg.cABase + idx ∧
      y.mem (cell + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      y.mem (cell + 4) = gcfg.midPtr ∧ y.mem (cell + 5) = gcfg.midPtr + 2 ∧
      y.mem (cell + 8) = gcfg.postPtr ∧ y.mem (cell + 9) = gcfg.postPtr + 3 ∧
      ∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
        a < cell ∨ a = cell + 6 ∨ a = cell + 7 ∨ cell + 10 ≤ a →
        a < arCur ∨ arCur + pre.length ≤ a → y.mem a = z.mem a := by
  intro idx cell lane pre
  change Fits w (arCur + pre.length) at hFit
  obtain ⟨hsLt, hRec⟩ := spec.record_bounds b s
  have hLR : gcfg.laneBuf + (eLocalJobLane lane).length ≤ gcfg.recsBase := spec.laneRecs b s
  have := spec.outLane
  have hFitAr : Fits w gcfg.arenaBase := hFit.of_le (by omega)
  have hFitS : Fits w (BitString.equivFin gcfg.rVal s).val := hFitAr.of_le (by omega)
  have hFitLane : Fits w (gcfg.laneBuf + (eLocalJobLane lane).length) := hFitAr.of_le (by omega)
  have := stepEmitLane_preserves (i := hdrBase) (by decide)
  have := stepEmitLane_preserves (i := basePtr) (by decide)
  have := stepEmitLane_preserves (i := curRec) (by decide)
  have := stepEmitLane_preserves (i := idxCur) (by decide)
  have := stepEmitLane_preserves (i := arenaPtr) (by decide)
  have := stepEmitLane_preserves (i := one) (by decide)
  have := stepCopyPre_preserves (i := hdrBase) (by decide)
  have := stepCopyPre_preserves (i := curRec) (by decide)
  have := stepCopyPre_preserves (i := idxCur) (by decide)
  have := stepCopyPre_preserves (i := one) (by decide)
  apply WP.exists_execWithin
  unfold stepEmitPre
  wram_call (emitLane_of_spec spec b s (lane := lane) rfl ..) framed
    [hH, hB, hS, hBel, hFitS, hFitLane] with v1 m1 ⟨hc9, hLaneBits, hFr1⟩
  have hBel1 (a) (ha : a < gcfg.outFrame) : m1 a = mem0 a := (hFr1 a (.inl ha)).trans (hBel a ha)
  wram_call (copyPre_of_spec (arCur := arCur) spec b s (lane := lane) rfl (pre := pre) rfl ..)
    framed [hH, hB, hA, hc9, hLaneBits, hArGe, fun a ha => hBel1 a ha, hFit]
    with v2 m2 ⟨ht0, hc1, hPre, hFr2⟩
  wram_call (preRec_of_spec (arCur := arCur) (arEnd := arCur + pre.length) spec b s
      (idx := idx) rfl ..) framed [hH, hCR, hI, ht0, hc1, hFitAr]
    with v3 m3 ⟨ha3, h0, h1, h2, h3, h4, h5, h8, h9, hFr3⟩
  · refine ⟨by omega, ha3, hPre.frame fun a h1 h2 => hFr3 a (.inr (.inr (.inr (by
        rw [List.length_map] at h2; omega)))), h0, h1, h2, h3, h4, h5, h8, h9,
      fun a ha hr har => ?_⟩
    rw [hFr3 a hr, hFr2 a har, hFr1 a ha]
  · exact fun a ha => (hFr2 a (.inl (by omega))).trans (hBel1 a ha)

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
