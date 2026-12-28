/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalLayout
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherSpec
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeClaimFieldTally
public import CslibFrontier.Computability.WordRAM.FrameTables
import CslibFrontier.Computability.WordRAM.LayoutPacking

/-!
# The static region of the diagonal verifier

The diagonal verifier keeps its fixed headers and tables in one block of words, the static
region, which starts at `topPtr`, the first word after the program image. The headers store the
addresses of column A, the guard bits, the arc widths and starts, the buffers, the records and the
arena, which the memory map `DiagonalLayout` gives.

`packStaticRegion` lays the region out in this order:

* a header of 95 words: the 12 words of `LocalGuardTail.TailCfg`, the 13 words of
  `LocalGuardTail.AdmCfg`, the 23 words of `GatherCfg`, the 20 words of `WindowConfig`, the 9
  words of `FixedClaimFieldTally.TallyCfg`, the 7 words of `CartierCfg`, the 6 evaluator words,
  and the bit lists `[1, 0]` and `[1, 0, 0]`;
* nine tables, one after the other: the initial registers and the stages of the admission, the
  scalars and the field table of the tally, the two tables of subtree widths and the constant
  prefix of the window, and the descriptors of the bit and guess frames;
* a table with one pointer per layout, followed by the base entries and the tables of each layout
  (`packOneLayout`).

`packStaticRegion` sets the following pointers to the addresses at which it packs what they point
to: the addresses of headers and bit lists in `TailCfg`, `GatherCfg` and `CartierCfg` (fixed offsets
from `topPtr`), the table addresses `AdmCfg.initTab`, `AdmCfg.stageTab`, `WindowConfig.argTblPtr`,
`WindowConfig.gateTblPtr`, `WindowConfig.winConstPtr`, `CartierCfg.bitTbl`, `CartierCfg.guessTbl`
and `GatherCfg.layoutTblPtr`, the layout pointers, and the table addresses in the base entries,
which `packOneLayout` sets. The scalars and the field table of the tally are packed at
`TallyCfg.scalarsPtr` and `TallyCfg.powPtr`, which `scanBase` computes from the lengths of the first
two tables, and they lie in the region (`table_end`). The tally also reads at `TallyCfg.mulPtr` and
`TallyCfg.phiPtr`, `q * q` and `2 * (q * q)` words after `powPtr`. These addresses are computed from
`q`, not packed: the `q` words at `phiPtr` lie in the field table, and so in the region, if the
field table has at least `2 * (q * q) + q` words (`field_end`).

The memory map reserves the `pad` words from `topPtr` for the region, and the seed index starts at
`DiagonalLayout.seedBase`, that is `topPtr + pad`. `packStaticRegion` does not check that the
region fits: it lies in the reserved words only if its length, given by `packStaticRegion_length`,
is at most `pad`. Since the header alone has 95 words, a `pad` below 95 always overlaps the seed
index.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail.TailCfg`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail.AdmCfg`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.CartierCfg`: the headers of the guard tail,
  of the admission and of the Cartier entry, with their words.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput`: the memory map together
  with the data of the static region.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.packStaticRegion`: the headers, the layout
  pointers, the base entries and the words of the static region.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.packStaticRegion_length`: the number of
  words of the static region.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.table_end`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.field_end`: the scalars,
  the field table and the tables that the tally reads lie in the region.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.Block Cslib.WordRAM.RegisterTrace.Jobs Cslib.Encoding
open NativeFixedTallyCartier

namespace LocalGuardTail

/-- The 12-word header of the guard tail. Each field is one stored word, in memory order. -/
structure TailCfg where
  /-- Base of the row-major `K × J` claim array `cA`. -/
  cABase : ℕ
  /-- Number of words `K * J` of `cA`. -/
  kTimesJ : ℕ
  /-- Bit width of each claim word of `cA`. -/
  digits : ℕ
  /-- Base of the guard bits `cB`, one bit per word. -/
  cBBase : ℕ
  /-- Number of guard bits. -/
  guardBits : ℕ
  /-- Address of the 13-word `AdmCfg` header. -/
  admCfgPtr : ℕ
  /-- Address of the 23-word `GatherCfg` header. -/
  gatherHdr : ℕ
  /-- Address of the first of the `J` records of 12 words. -/
  recsBase : ℕ
  /-- End `recsBase + 12 * J` of the records. -/
  recsEnd : ℕ
  /-- Number of jobs `J`, one per column. -/
  J : ℕ
  /-- Address of the 9-word `FixedClaimFieldTally.TallyCfg` header. -/
  tallyCfgPtr : ℕ
  /-- Address of the 13-word header of the Cartier entry: the 7 words of a `CartierCfg`, then the
  6 evaluator words. -/
  cartierCfgPtr : ℕ

/-- The 12 words of `TailCfg` in memory order. -/
@[expose] def TailCfg.words (cfg : TailCfg) : List ℕ :=
  [cfg.cABase, cfg.kTimesJ, cfg.digits, cfg.cBBase, cfg.guardBits, cfg.admCfgPtr,
    cfg.gatherHdr, cfg.recsBase, cfg.recsEnd, cfg.J, cfg.tallyCfgPtr, cfg.cartierCfgPtr]

/-- The 13-word header of the admission. Each field is one stored word, in memory order. -/
structure AdmCfg where
  /-- Base of the guard bits `cB`; the admission bits come first. -/
  cBBase : ℕ
  /-- Address of the literals that the decision root reads. -/
  srcAddr : ℕ
  /-- Number of admission bits. -/
  gLen : ℕ
  /-- Address of the table of initial registers of the decision root. -/
  initTab : ℕ
  /-- Address of the stage table, two words per stage. -/
  stageTab : ℕ
  /-- Number of stages. -/
  stageCnt : ℕ
  /-- Base of the directory bits, after the admission bits. -/
  dirBase : ℕ
  /-- Base of the payload bits, after the directory bits. -/
  payBase : ℕ
  /-- Base of the arc widths, one word per arc. -/
  widthBase : ℕ
  /-- Base of the arc starts, one word per arc. -/
  startBase : ℕ
  /-- Number of arcs. -/
  eCnt : ℕ
  /-- Number of directory bits per arc. -/
  qDir : ℕ
  /-- Number of payload bits. -/
  Rc : ℕ

/-- Word `i` of `AdmCfg`, in memory order. -/
@[expose] def AdmCfg.valAt (cfg : AdmCfg) : Fin 13 → ℕ
  | 0 => cfg.cBBase
  | 1 => cfg.srcAddr
  | 2 => cfg.gLen
  | 3 => cfg.initTab
  | 4 => cfg.stageTab
  | 5 => cfg.stageCnt
  | 6 => cfg.dirBase
  | 7 => cfg.payBase
  | 8 => cfg.widthBase
  | 9 => cfg.startBase
  | 10 => cfg.eCnt
  | 11 => cfg.qDir
  | 12 => cfg.Rc

/-- The 13 words of `AdmCfg` in memory order. -/
@[expose] def AdmCfg.words (cfg : AdmCfg) : List ℕ := List.ofFn cfg.valAt

end LocalGuardTail

/-- The first seven words of the 13-word header that `CartierImage` reads: the bit frame, the
guess frame and the address of the six evaluator words. -/
structure CartierCfg where
  /-- Destination base of the input bits. -/
  bitBase : ℕ
  /-- Address of the descriptor table of the bit frame, two words per pin. -/
  bitTbl : ℕ
  /-- Number of pins of the bit frame. -/
  bitLen : ℕ
  /-- Destination base of the guesses, `bitBase + bitLen`. -/
  guessBase : ℕ
  /-- Address of the descriptor table of the guess frame, two words per pin. -/
  guessTbl : ℕ
  /-- Number of pins of the guess frame. -/
  guessLen : ℕ
  /-- Address of the six evaluator words. -/
  pipeCfg : ℕ

/-- The 7 words of `CartierCfg` in memory order. -/
@[expose] def CartierCfg.words (cfg : CartierCfg) : List ℕ :=
  [cfg.bitBase, cfg.bitTbl, cfg.bitLen, cfg.guessBase, cfg.guessTbl, cfg.guessLen, cfg.pipeCfg]

/-- What the static region of the diagonal verifier stores: the memory map, from which the
headers take the addresses of the other regions of the verifier, and the numbers, tables and
layouts that the region packs. -/
structure StaticRegionInput extends DiagonalLayout where
  /-- Bit width of each claim word of column A. -/
  digits : ℕ
  /-- Address of the literals that the decision root of the admission reads. -/
  srcAddr : ℕ
  /-- Number of zeros before the lane bits in the shift of a lane. -/
  prefZeros : ℕ
  /-- Size of the field of the tally. -/
  q : ℕ
  /-- Code of the unit of the field of the tally. -/
  oneCode : ℕ
  /-- Number of scratch words of the decoder of the entry. -/
  sdN : ℕ
  /-- Number of words reserved for the raw entry frame. -/
  uN : ℕ
  /-- Number of scratch words of the evaluator of the entry. -/
  seU : ℕ
  /-- Number of literals of the window; windows are clipped to `[0, winMLit)`. -/
  winMLit : ℕ
  /-- Lane `ℓ` of the window starts at literal `ℓ * winTwoLow - winPad`. -/
  winPad : ℕ
  /-- Number of literals in a lane of the window. -/
  winTwoLow : ℕ
  /-- Address of the first literal row that the window reads. -/
  winLitBase : ℕ
  /-- Length of a literal row that the window reads. -/
  winNVal : ℕ
  /-- Header length of a literal row that the window reads. -/
  winHeadLen : ℕ
  /-- Number subtracted from vertex indices to get gate indices in the window. -/
  winInputs : ℕ
  /-- Number subtracted from gate indices before the leaf search in the gate table. -/
  winGOff : ℕ
  /-- Number subtracted from octet indices before the leaf search in the link table. -/
  winKOff : ℕ
  /-- Number subtracted from twice a leaf offset to get an advice position. -/
  winZPad : ℕ
  /-- Number of rows of each table of subtree widths of the window. -/
  winDSub1 : ℕ
  /-- First literal of the query slice of the window. -/
  winQBase : ℕ
  /-- Number of literals of the query slice of the window. -/
  winQSpan : ℕ
  /-- Initial registers of the decision root. -/
  initTab : List ℕ
  /-- Stage table of the admission. -/
  stages : List (ℕ × ℕ)
  /-- Scalars of the tally. -/
  scalars : List ℕ
  /-- Field table of the tally. -/
  fieldTbl : List ℕ
  /-- Table of link subtree widths of the window. -/
  argTbl : List (ℕ × ℕ)
  /-- Table of gate subtree widths of the window. -/
  gateTbl : List (ℕ × ℕ)
  /-- Constant prefix of the window encoding. -/
  prefBits : List Bool
  /-- Pins of the bit frame of the entry. -/
  pinsBit : List BitFrame.Source
  /-- Pins of the guess frame of the entry. -/
  pinsGuess : List GuessFrame.Pin
  /-- Number of layouts. -/
  numLayouts : ℕ
  /-- The base of each output base at each layout. -/
  baseObjs : Fin numLayouts → Fin outB → LocalJobBase
  /-- The seeds of each output base at each layout. -/
  seeds : Fin numLayouts → Fin outB → List (ℕ × ℕ)
  /-- The halo entries of each output base at each layout. -/
  halos : Fin numLayouts → Fin outB → List (ℕ × ℕ × ℕ)
  /-- The received blocks of each output base at each layout. -/
  recvs : Fin numLayouts → Fin outB → List (ℕ × ℕ)

/-- The headers, the layout pointers, the base entries and the words of the static region. -/
structure StaticRegionOutput (inp : StaticRegionInput) where
  /-- Header of the guard tail. -/
  tcfg : LocalGuardTail.TailCfg
  /-- Header of the admission. -/
  acfg : LocalGuardTail.AdmCfg
  /-- Header of the gather. -/
  gcfg : GatherCfg
  /-- Header of the window. -/
  wcfg : WindowConfig
  /-- Header of the tally. -/
  tallyCfg : FixedClaimFieldTally.TallyCfg
  /-- First seven words of the header of the Cartier entry. -/
  cartierCfg : CartierCfg
  /-- The six evaluator words of the Cartier entry. -/
  pipeWords : List ℕ
  /-- Address of the base entries of each layout. -/
  layoutPtrs : Fin inp.numLayouts → ℕ
  /-- Base entries of each layout. -/
  baseEntries : Fin inp.numLayouts → Fin inp.outB → BaseEntry
  /-- The words of the static region, from `topPtr`. -/
  rawWords : List ℕ

namespace StaticRegionInput

variable (inp : StaticRegionInput)

/-- The nine tables of the static region, in memory order. -/
@[expose] def leafBlocks : List (List ℕ) :=
  [inp.initTab, pairWords inp.stages, inp.scalars, inp.fieldTbl,
   pairWords inp.argTbl, pairWords inp.gateTbl, inp.prefBits.map Bool.toNat,
   BitFrame.Loop.tableWords inp.pinsBit, GuessFrame.Loop.tableWords inp.pinsGuess]

/-- The addresses and the words of the nine tables, packed from `topPtr + 95`. -/
private def leafPacked : List ℕ × List ℕ :=
  packBlocks (inp.topPtr + 95) inp.leafBlocks

/-- Address of table `i` of the nine tables, in memory order. -/
def tablePtr (i : Fin 9) : ℕ :=
  inp.leafPacked.1[i.val]?.getD 0

/-- Address of the table of layout pointers, after the nine tables. -/
def layoutTblPtr : ℕ :=
  inp.topPtr + 95 + inp.leafPacked.2.length

/-- Address of the first layout, after the `numLayouts` layout pointers. -/
private def allLayoutsPtr : ℕ :=
  inp.layoutTblPtr + inp.numLayouts

/-- The words of each layout, as a function of the address it is packed at. -/
private def layoutFns : List (ℕ → List ℕ) :=
  List.ofFn fun lam : Fin inp.numLayouts =>
    fun p => (packOneLayout p (inp.baseObjs lam) (inp.seeds lam) (inp.halos lam) (inp.recvs lam)).2

/-- The addresses and the words of the layouts, packed from `allLayoutsPtr`. -/
private def layoutsPacked : List ℕ × List ℕ :=
  packLayouts inp.allLayoutsPtr inp.layoutFns

/-- The header of the guard tail. It points to the headers of the admission, the gather, the tally
and the Cartier entry, at `topPtr + 12`, `+ 25`, `+ 68` and `+ 77`. -/
@[expose] def tcfg : LocalGuardTail.TailCfg :=
  { cABase := inp.cABase
    kTimesJ := inp.Kcard * inp.J
    digits := inp.digits
    cBBase := inp.cBBase
    guardBits := inp.guardBits
    admCfgPtr := inp.topPtr + 12
    gatherHdr := inp.topPtr + 25
    recsBase := inp.recsBase
    recsEnd := inp.recsBase + 12 * inp.J
    J := inp.J
    tallyCfgPtr := inp.topPtr + 68
    cartierCfgPtr := inp.topPtr + 77 }

/-- The header of the admission; it points to the first two tables. -/
@[expose] def acfg : LocalGuardTail.AdmCfg :=
  { cBBase := inp.cBBase
    srcAddr := inp.srcAddr
    gLen := inp.G
    initTab := inp.tablePtr 0
    stageTab := inp.tablePtr 1
    stageCnt := inp.stages.length
    dirBase := inp.dirBase
    payBase := inp.payBase
    widthBase := inp.widthBase
    startBase := inp.startBase
    eCnt := inp.E
    qDir := inp.qDir
    Rc := inp.Rc }

/-- The header of the gather. The window header is at `topPtr + 48` and the bit lists at
`topPtr + 90` and `topPtr + 92`; the advice values are read from `dest`, the eight-word range
frame is at `tier3Base`, and a job receives `2 * deg` blocks. -/
@[expose] def gcfg : GatherCfg :=
  { cABase := inp.cABase
    cBBase := inp.cBBase
    dirBase := inp.dirBase
    payBase := inp.payBase
    widthArr := inp.widthBase
    startArr := inp.startBase
    inputBase := inp.dest
    winCfgBase := inp.topPtr + 48
    outFrame := inp.tier3Base
    winBuf := inp.winBuf
    laneBuf := inp.laneBuf
    midPtr := inp.topPtr + 90
    postPtr := inp.topPtr + 92
    recsBase := inp.recsBase
    arenaBase := inp.arenaBase
    layoutTblPtr := inp.layoutTblPtr
    outB := inp.outB
    twoPowR := 2 ^ inp.r
    rVal := inp.r
    prefZeros := inp.prefZeros
    qDir := inp.qDir
    recvCount := 2 * inp.deg
    claimsSpan := inp.Kcard * inp.J }

/-- The header of the window: the addresses of the two tables of subtree widths and of the
constant prefix, the length of the prefix, the advice length `adviceLen` and the address `mBase`
of the query words from the memory map, the power `2 ^ winDSub1`, and the `win` fields. -/
@[expose] def wcfg : WindowConfig :=
  { winConstPtr := inp.tablePtr 6
    winConstLen := inp.prefBits.length
    mLit := inp.winMLit
    pad := inp.winPad
    twoLow := inp.winTwoLow
    adviceLen := inp.adviceLen
    litBase := inp.winLitBase
    nVal := inp.winNVal
    headLen := inp.winHeadLen
    inputs := inp.winInputs
    gOff := inp.winGOff
    kOff := inp.winKOff
    zPad := inp.winZPad
    dSub1 := inp.winDSub1
    twoPowDSub1 := 2 ^ inp.winDSub1
    gateTblPtr := inp.tablePtr 5
    argTblPtr := inp.tablePtr 4
    qBase := inp.winQBase
    qSpan := inp.winQSpan
    mBase := inp.mBase }

end StaticRegionInput

/-- Address of the scalars of the tally: after the header, `initLen` initial registers and the
stage table of `stageCount` pairs. -/
def scalarBlockStart (top initLen stageCount : ℕ) : ℕ :=
  top + 95 + initLen + 2 * stageCount

namespace StaticRegionInput

variable (inp : StaticRegionInput)

/-- Address of the scalars of the tally in the static region. -/
@[expose] def scanBase : ℕ :=
  scalarBlockStart inp.topPtr inp.initTab.length inp.stages.length

/-- The header of the tally. The field table follows the scalars, and the tally reads its power,
multiplication and output tables at offsets `0`, `q * q` and `2 * (q * q)` from its start; the
output table lies in the region if the field table has at least `2 * (q * q) + q` words
(`field_end`). -/
@[expose] def tallyCfg : FixedClaimFieldTally.TallyCfg :=
  let fieldTblPtr := inp.scanBase + inp.scalars.length
  { cABase := inp.cABase
    J := inp.J
    K := inp.Kcard
    scalarsPtr := inp.scanBase
    powPtr := fieldTblPtr
    mulPtr := fieldTblPtr + inp.q * inp.q
    phiPtr := fieldTblPtr + 2 * (inp.q * inp.q)
    oneCode := inp.oneCode
    q := inp.q }

/-- The first seven words of the header of the Cartier entry. The input bits go to `tier3Base`,
and the evaluator words follow the header at `topPtr + 84`. -/
@[expose] def cartierCfg : CartierCfg :=
  { bitBase := inp.tier3Base
    bitTbl := inp.tablePtr 7
    bitLen := inp.pinsBit.length
    guessBase := inp.tier3Base + inp.pinsBit.length
    guessTbl := inp.tablePtr 8
    guessLen := inp.pinsGuess.length
    pipeCfg := inp.topPtr + 84 }

/-- The six evaluator words of the Cartier entry: the start of the guesses, the base and span of
the decoder's scratch, the base of the raw frame, and the base and span of the evaluator's
scratch. -/
@[expose] def pipeWords : List ℕ :=
  let guessBase := inp.tier3Base + inp.pinsBit.length
  let nGuess := inp.pinsGuess.length
  [guessBase,
   entryDecodeBase guessBase nGuess,
   inp.sdN,
   entryRawBase guessBase nGuess inp.sdN,
   entryEvalBase guessBase nGuess inp.sdN inp.uN,
   inp.seU]

/-- The 95 header words. -/
@[expose] def hdrWords : List ℕ :=
  inp.tcfg.words ++ inp.acfg.words ++ inp.gcfg.toList ++ inp.wcfg.toList ++ inp.tallyCfg.words ++
    inp.cartierCfg.words ++ inp.pipeWords ++ [1, 0] ++ [1, 0, 0]

/-- Address of the base entries of layout `lam`. -/
def layoutPtrs (lam : Fin inp.numLayouts) : ℕ :=
  inp.layoutsPacked.1[lam.val]?.getD 0

/-- The base entries of layout `lam`, seven words per output base. -/
@[expose] def baseEntries (lam : Fin inp.numLayouts) : Fin inp.outB → BaseEntry :=
  (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam) (inp.seeds lam) (inp.halos lam)
    (inp.recvs lam)).1

/-- The words of the static region: the header, the nine tables, the layout pointers and the
layouts. -/
def rawWords : List ℕ :=
  inp.hdrWords ++ inp.leafPacked.2 ++ inp.layoutsPacked.1 ++ inp.layoutsPacked.2

end StaticRegionInput

/-- The static region from `inp.topPtr`: the 95 header words, the nine tables, the layout
pointers and the layouts, one after the other. The region lies in the `pad` words that the memory
map reserves for it only if its length (`packStaticRegion_length`) is at most `pad`. -/
@[expose] def packStaticRegion (inp : StaticRegionInput) : StaticRegionOutput inp :=
  ⟨inp.tcfg, inp.acfg, inp.gcfg, inp.wcfg, inp.tallyCfg, inp.cartierCfg, inp.pipeWords,
   inp.layoutPtrs, inp.baseEntries, inp.rawWords⟩

namespace StaticRegionInput

variable (inp : StaticRegionInput)

private theorem hdrWords_length : inp.hdrWords.length = 95 := by
  simp only [hdrWords, List.length_append, LocalGuardTail.TailCfg.words,
    LocalGuardTail.AdmCfg.words, GatherCfg.toList, WindowConfig.toList,
    FixedClaimFieldTally.TallyCfg.words, CartierCfg.words, pipeWords, List.length_cons,
    List.length_nil, List.length_ofFn]

private theorem layoutFns_length : inp.layoutFns.length = inp.numLayouts :=
  List.length_ofFn

private theorem ptrs_length : inp.layoutsPacked.1.length = inp.numLayouts := by
  rw [layoutsPacked, packLayouts_ptrs_length, inp.layoutFns_length]

private theorem end_eq :
    inp.topPtr + inp.rawWords.length = inp.allLayoutsPtr + inp.layoutsPacked.2.length := by
  simp only [rawWords, List.length_append, inp.hdrWords_length, inp.ptrs_length,
    allLayoutsPtr, layoutTblPtr, Nat.add_assoc]

/-- Each of the nine tables ends within the region. -/
theorem leaf_end (i : Fin 9) :
    inp.tablePtr i + (inp.leafBlocks[i.val]'i.isLt).length ≤
      inp.topPtr + inp.rawWords.length :=
  inp.end_eq ▸
    (packBlocks_getD_add_le (inp.topPtr + 95) inp.leafBlocks (i := i.val) i.isLt).trans
      ((Nat.le_add_right inp.layoutTblPtr inp.numLayouts).trans (Nat.le_add_right ..))

/-- The scalars and the field table start where `tallyCfg` reads them. -/
theorem leaf_ptrs :
    inp.tablePtr 2 = inp.scanBase ∧ inp.tablePtr 3 = inp.scanBase + inp.scalars.length := by
  simp [tablePtr, leafPacked, packBlocks_ptrs_length, packBlocks_ptr_eq, leafBlocks, Nat.add_assoc,
    scanBase, scalarBlockStart, pairWords_length]

/-- The table of the guess frame of the Cartier entry follows that of its bit frame. -/
theorem guessTbl_eq :
    (packStaticRegion inp).cartierCfg.guessTbl =
      (packStaticRegion inp).cartierCfg.bitTbl + 2 * inp.pinsBit.length := by
  simp [packStaticRegion, cartierCfg, tablePtr, leafPacked, packBlocks_ptrs_length,
    packBlocks_ptr_eq, leafBlocks, Nat.add_assoc, BitFrame.Loop.tableWords_length]

private theorem layoutFns_getElem (lam : Fin inp.numLayouts) :
    inp.layoutFns[lam.val]'(by rw [inp.layoutFns_length]; exact lam.isLt) =
      fun p => (packOneLayout p (inp.baseObjs lam) (inp.seeds lam) (inp.halos lam)
        (inp.recvs lam)).2 :=
  List.getElem_ofFn ..

private theorem ptr_eq (lam : Fin inp.numLayouts) :
    (packLayouts inp.allLayoutsPtr inp.layoutFns).1[lam.val]'(by
      rw [packLayouts_ptrs_length, inp.layoutFns_length]; exact lam.isLt) =
      inp.layoutPtrs lam := by
  rw [layoutPtrs, List.getElem?_eq_getElem (by rw [inp.ptrs_length]; exact lam.isLt),
    Option.getD_some]
  rfl

/-- Layout `lam` lies at `layoutPtrs lam`, within the region. -/
theorem layout_end (lam : Fin inp.numLayouts) :
    inp.layoutPtrs lam + (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam) (inp.seeds lam)
      (inp.halos lam) (inp.recvs lam)).2.length ≤ inp.topPtr + inp.rawWords.length := by
  have h := packLayouts_ptr_add_le inp.allLayoutsPtr inp.layoutFns
    (by rw [inp.layoutFns_length]; exact lam.isLt)
  dsimp only at h
  rw [inp.ptr_eq lam, inp.layoutFns_getElem lam] at h
  rwa [inp.end_eq]

/-- The table of layout pointers lies within the region. -/
theorem layoutTbl_end : inp.layoutTblPtr + inp.numLayouts ≤ inp.topPtr + inp.rawWords.length :=
  inp.end_eq.symm ▸ Nat.le_add_right inp.allLayoutsPtr _

/-- Memory that holds the region from `topPtr` holds the header there, table `i` at
`tablePtr i`, the pointer to layout `lam` at `layoutTblPtr + lam` and layout `lam` at
`layoutPtrs lam`. -/
theorem rawWords_read {mem : ℕ → ℕ} (h : HoldsList inp.topPtr inp.rawWords mem) :
    HoldsList inp.topPtr inp.hdrWords mem ∧
    (∀ i : Fin 9, HoldsList (inp.tablePtr i) (inp.leafBlocks[i.val]'i.isLt) mem) ∧
    ∀ lam : Fin inp.numLayouts, mem (inp.layoutTblPtr + lam.val) = inp.layoutPtrs lam ∧
      HoldsList (inp.layoutPtrs lam) (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam)
        (inp.seeds lam) (inp.halos lam) (inp.recvs lam)).2 mem := by
  simp only [rawWords, holdsList_append_iff, List.length_append, inp.hdrWords_length,
    inp.ptrs_length, ← Nat.add_assoc] at h
  obtain ⟨⟨⟨header, leaves⟩, pointers⟩, layouts⟩ := h
  refine ⟨header, fun i => packBlocks_read_getD leaves i.isLt, fun lam => ⟨?_, ?_⟩⟩
  · exact (pointers.get lam.val (by rw [inp.ptrs_length]; exact lam.isLt)).trans (inp.ptr_eq lam)
  · have h := packLayouts_read (cur := inp.allLayoutsPtr) layouts (i := lam.val)
      (by rw [inp.layoutFns_length]; exact lam.isLt)
    dsimp only at h
    rwa [inp.ptr_eq lam, inp.layoutFns_getElem lam] at h

/-- Each word of the region is a header word, a word of one of the nine tables, a layout pointer
or a word of a layout. -/
theorem mem_rawWords {x : ℕ} (hx : x ∈ inp.rawWords) :
    x ∈ inp.hdrWords ∨ x ∈ inp.leafBlocks.flatten ∨ ∃ lam : Fin inp.numLayouts,
      x = inp.layoutPtrs lam ∨ x ∈ (packOneLayout (inp.layoutPtrs lam) (inp.baseObjs lam)
        (inp.seeds lam) (inp.halos lam) (inp.recvs lam)).2 := by
  simp only [rawWords, leafPacked, packBlocks_words, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact .inl hx
  · exact .inr (.inl hx)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    let lam : Fin inp.numLayouts := ⟨i, inp.ptrs_length ▸ hi⟩
    exact .inr (.inr ⟨lam, .inl (inp.ptr_eq lam)⟩)
  · obtain ⟨i, hi, h⟩ := packLayouts_mem_words hx
    let lam : Fin inp.numLayouts := ⟨i, by rwa [inp.layoutFns_length] at hi⟩
    dsimp only at h
    rw [inp.ptr_eq lam, inp.layoutFns_getElem lam] at h
    exact .inr (.inr ⟨lam, .inr h⟩)

/-- The scalars and the field table, which follows them, lie in the static region. -/
theorem table_end :
    inp.scanBase + inp.scalars.length + inp.fieldTbl.length ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length :=
  inp.leaf_ptrs.2 ▸ inp.leaf_end 3

/-- If the field table has room for the power table, the multiplication table and the output
table of the tally, then the output table lies in the static region. -/
theorem field_end (h : 2 * (inp.q * inp.q) + inp.q ≤ inp.fieldTbl.length) :
    inp.q + (packStaticRegion inp).tallyCfg.phiPtr ≤
      inp.topPtr + (packStaticRegion inp).rawWords.length := by
  change inp.q + (inp.scanBase + inp.scalars.length + 2 * (inp.q * inp.q)) ≤ _
  exact le_trans (by omega) inp.table_end

end StaticRegionInput

/-- The static region has 95 header words, the words of the nine tables, one pointer per layout,
and for each layout seven words per output base followed by the tagged base, the seeds, the halo
entries and the received blocks of each output base. -/
theorem packStaticRegion_length (inp : StaticRegionInput) :
    (packStaticRegion inp).rawWords.length =
      95 + inp.initTab.length + 2 * inp.stages.length + inp.scalars.length +
        inp.fieldTbl.length + 2 * inp.argTbl.length + 2 * inp.gateTbl.length +
        inp.prefBits.length + 2 * inp.pinsBit.length + 2 * inp.pinsGuess.length +
        inp.numLayouts +
        ∑ lam : Fin inp.numLayouts,
          (7 * inp.outB +
            ∑ b : Fin inp.outB,
              ((WordEmitter.stream true (delimit (eLocalJobBase (inp.baseObjs lam b)))).length +
                2 * (inp.seeds lam b).length + 3 * (inp.halos lam b).length +
                2 * (inp.recvs lam b).length)) := by
  have hLeaf : inp.leafPacked.2.length =
      inp.initTab.length + 2 * inp.stages.length + inp.scalars.length + inp.fieldTbl.length +
        2 * inp.argTbl.length + 2 * inp.gateTbl.length + inp.prefBits.length +
        2 * inp.pinsBit.length + 2 * inp.pinsGuess.length := by
    rw [StaticRegionInput.leafPacked, packBlocks_words_length, StaticRegionInput.leafBlocks]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pairWords_length,
      List.length_map, BitFrame.Loop.tableWords_length, GuessFrame.Loop.tableWords_length]
    omega
  have hLWords := packLayouts_ofFn_words_length inp.allLayoutsPtr _ (fun lam =>
      7 * inp.outB +
        ∑ b : Fin inp.outB,
          ((WordEmitter.stream true (delimit (eLocalJobBase (inp.baseObjs lam b)))).length +
            2 * (inp.seeds lam b).length + 3 * (inp.halos lam b).length +
            2 * (inp.recvs lam b).length)) fun lam c =>
    packOneLayout_length (baseTbl0 := c) (baseObjs := inp.baseObjs lam) (seeds := inp.seeds lam)
      (halos := inp.halos lam) (recvs := inp.recvs lam)
  change inp.rawWords.length = _
  rw [StaticRegionInput.rawWords, List.length_append, List.length_append, List.length_append,
    inp.hdrWords_length, hLeaf, inp.ptrs_length, StaticRegionInput.layoutsPacked,
    StaticRegionInput.layoutFns, hLWords]
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
