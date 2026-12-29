/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionFits
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitLocalJobLane

/-!
# The window header in the static region of the diagonal verifier

The lane writer of the diagonal verifier writes the window record `freeWindowForLane` of a lane
from what it reads in memory (`WriteLocalJobLane.WindowSpec`): the 20-word window header, the two
tables of subtree widths, the constant prefix of the window encoding, the advice values and the
query words. `packStaticRegion` packs the header, the two tables and the prefix into the static
region, taking the header words other than the addresses from the `win` fields of a
`StaticRegionInput`.

`StaticRegionInput.installWindows` sets these fields to the header `freeWindowConfig`, the tables
`windowArgTable` and `windowGateTable` and the prefix `freeWindowConstPrefix` of advice of length
`adviceLen`. The header that the packed region then stores is `freeWindowConfig` with the
addresses at which the region packs the tables and the prefix, and with the query words at `mBase`.

`StaticRegionInput.windowSpec_installWindows`: if memory holds the packed region, the advice values
at `dest` and the query words at `mBase`, then for every lane the lane writer reads what
`WriteLocalJobLane.WindowSpec` states, the premise of `seedSpec_orbitLocalJobLane`. The word-size
bounds of `ComputeWindowRanges.FitsSpec` are derived from the sizes of the circuit and of the
literals.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.installWindows`: the
  static input with the window header, its tables and its prefix of the given advice length.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.StaticRegionInput.windowSpec_installWindows`:
  the lane writer reads what it needs to write the window record of every lane from the packed
  region with the windows installed.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

namespace StaticRegionInput

/-- **Install the window header.** Set the thirteen `win` fields to the words of the same name
in `freeWindowConfig`, `argTbl` and `gateTbl` to `windowArgTable` and `windowGateTable`, and
`prefBits` to `freeWindowConstPrefix`, all at the advice length `inp.adviceLen`. Every other field
is copied from `inp`. `packStaticRegion` computes the other seven words of the window header: the
addresses of the two tables and of the prefix and the length of the prefix from what it packs,
`adviceLen` and `mBase` from the memory map, and `2 ^ winDSub1`. -/
@[expose] def installWindows (inp : StaticRegionInput) (origStartRow : List ℕ)
    (headLen R wc sz hLanes low clock mLit : ℕ) : StaticRegionInput :=
  let cfg := freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen inp.adviceLen R
    sz hLanes low clock mLit 0 0 0 0 0
  { inp with
    winMLit := cfg.mLit
    winPad := cfg.pad
    winTwoLow := cfg.twoLow
    winLitBase := cfg.litBase
    winNVal := cfg.nVal
    winHeadLen := cfg.headLen
    winInputs := cfg.inputs
    winGOff := cfg.gOff
    winKOff := cfg.kOff
    winZPad := cfg.zPad
    winDSub1 := cfg.dSub1
    winQBase := cfg.qBase
    winQSpan := cfg.qSpan
    argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst inp.adviceLen
    gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst inp.adviceLen
    prefBits := freeWindowConstPrefix w n t pc origStartRow inp.adviceLen R sz wc }

/-- A block that ends by `out0`, where `out0 + 8` fits a word, is a block that the lane writer
reads. -/
private theorem source_below {wMem out0 top a : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList a xs mem) (hEnd : a + xs.length ≤ out0) (hOut : Fits wMem (out0 + 8)) :
    WriteLocalJobLane.Source wMem out0 top a xs mem :=
  ⟨h, .inl hEnd, hOut.of_le (hEnd.trans (Nat.le_add_right ..))⟩

/-- **What the lane writer reads from the static region.** Install the windows in `inp` at the
program counter of the registers `s`, and let memory hold the packed region (`rd`), which ends by
tier 3 (`hend`). Let the advice `adviceV` have length `inp.adviceLen`, the addresses `0, 1, …` and
its values at `dest`, and let the query words of the `counterSpan (n * 2) sz n ≤ h` query literals
lie at `mBase`. Let the literal count `mLit` be at most the end
`R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n` of the query literals, let `0 < n`, and
let half of every advice value and query word fit a word. If the end `tier3Base + 8` of the range
frame, the vertex count of the checker graph of `augmentedGraphCircuit … s adviceV …`, the row count
`2 ^ (hLanes + low)`, `mLit + 7` and the end of the query literals fit a word, then for every lane
`ℓ < 2 ^ hLanes` the lane writer reads, as `WriteLocalJobLane.WindowSpec` states, what it needs to
write the window record `freeWindowForLane` of lane `ℓ`, with the header at `topPtr + 48`, the
written region `[tier3Base, top)` and the advice values at `dest`. -/
theorem windowSpec_installWindows (inp : StaticRegionInput) (s : Registers rV)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (hfit : WriterFits rV (w + 1) n t) (headLen R wc sz hLanes low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) {wMem top : ℕ} {mem : ℕ → ℕ}
    (rd : StaticRegionRead (inp.installWindows emit addr sel cmp family alu w n t p s.pc dst
      origStartRow headLen R wc sz hLanes low clock mLit) mem)
    (hend : inp.topPtr + (packStaticRegion (inp.installWindows emit addr sel cmp family alu w n t
      p s.pc dst origStartRow headLen R wc sz hLanes low clock mLit)).rawWords.length ≤
        inp.tier3Base)
    (hLen : adviceV.length = inp.adviceLen)
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length)
    (hVals : Block.HoldsList inp.dest (adviceV.map (·.2.val)) mem)
    (hSpan : counterSpan (n * 2) sz n ≤ inp.h)
    (hQuery : Block.HoldsList inp.mBase
      (List.ofFn fun j => ν ((counterIndex (n * 2) sz n).symm j)) mem)
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) (hn : 0 < n)
    (hHalfVals : ∀ e ∈ adviceV, Fits wMem (e.2.val / 2))
    (hHalfQuery : ∀ j, Fits wMem (ν ((counterIndex (n * 2) sz n).symm j) / 2))
    (hFitOut : Fits wMem (inp.tier3Base + 8))
    (hVert : Fits wMem (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst hfit)))
    (hRows : Fits wMem (2 ^ (hLanes + low))) (hLit : Fits wMem (mLit + 7))
    (hQEnd : Fits wMem (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)) :
    ∀ ℓ < 2 ^ hLanes, WriteLocalJobLane.WindowSpec wMem (inp.topPtr + 48) inp.tier3Base inp.dest
      top ℓ (packStaticRegion (inp.installWindows emit addr sel cmp family alu w n t p s.pc dst
        origStartRow headLen R wc sz hLanes low clock mLit)).wcfg
      (windowArgTable emit addr sel cmp family alu w n t p s.pc dst inp.adviceLen)
      (windowGateTable emit addr sel cmp family alu w n t p s.pc dst inp.adviceLen)
      (freeWindowConstPrefix w n t s.pc origStartRow inp.adviceLen R sz wc)
      (freeWindowForLane emit addr sel cmp family alu w n t p s.pc dst origStartRow adviceV headLen
        R wc sz hLanes low clock mLit ν ℓ) mem := by
  intro ℓ hℓ
  set inp' := inp.installWindows emit addr sel cmp family alu w n t p s.pc dst origStartRow headLen
    R wc sz hLanes low clock mLit
  have bd := packStaticRegion_bounds inp'
  have hEnd : inp.tier3Base < 2 ^ wMem := hFitOut.of_le (Nat.le_add_right ..)
  have hCA : inp.mBase + inp.h ≤ inp.tier3Base := inp.cABase_le_tier3Base
  have hHdr : inp.topPtr + 48 + 20 ≤ inp.tier3Base :=
    (show inp.topPtr + 48 + 20 ≤ inp.topPtr + 95 by omega).trans (bd.hdrEnd.trans hend)
  rw [← hLen]
  have hW : (packStaticRegion inp').wcfg = freeWindowConfig emit addr sel cmp family alu w n t p
      s.pc dst headLen adviceV.length R sz hLanes low clock mLit (inp'.tablePtr 6)
      (freeWindowConstPrefix w n t s.pc origStartRow adviceV.length R sz wc).length
      (inp'.tablePtr 4) (inp'.tablePtr 5) inp.mBase := by
    rw [hLen]
    rfl
  rw [hW]
  have h2 : 2 ≤ adviceV.length + t :=
    hLen ▸ ((Nat.le_add_left 2 _).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨hSort, hArgs, hGates⟩ :=
    windowTables_fit emit addr sel cmp family alu w n t p dst s adviceV hfit hVert
  have hd : 1 ≤ Nat.clog 2 (adviceV.length + t) := Nat.clog_pos (by decide) (by omega)
  have hBase : ℓ * 2 ^ low + 2 ^ low ≤ 2 ^ (hLanes + low) :=
    pow_add 2 hLanes low ▸ (Nat.succ_mul ℓ _).symm.trans_le (Nat.mul_le_mul_right _ hℓ)
  have hN := (counterSpan_fits_dimensions (hQEnd.of_le (Nat.le_add_left _ _))).2.2.2
  have hArgEnd : inp'.tablePtr 4 + 2 * (windowArgTable emit addr sel cmp family alu w n t p s.pc dst
      adviceV.length).length ≤ inp.tier3Base := by
    rw [hLen]
    exact bd.argTblEnd.trans hend
  have hGateEnd : inp'.tablePtr 5 + 2 * (windowGateTable emit addr sel cmp family alu w n t p s.pc
      dst adviceV.length).length ≤ inp.tier3Base := by
    rw [hLen]
    exact bd.gateTblEnd.trans hend
  have hPrefEnd : inp'.tablePtr 6 + ((freeWindowConstPrefix w n t s.pc origStartRow adviceV.length
      R sz wc).map Bool.toNat).length ≤ inp.tier3Base := by
    rw [List.length_map, hLen]
    exact bd.prefEnd.trans hend
  exact windowSpec_freeWindowForLane emit addr sel cmp family alu w n t p s.pc dst origStartRow
    adviceV headLen R wc sz hLanes low clock mLit ν ℓ (cfg0 := inp.topPtr + 48)
    (out0 := inp.tier3Base) (top := top) (winConstPtr := inp'.tablePtr 6)
    (argTblPtr := inp'.tablePtr 4) (gateTblPtr := inp'.tablePtr 5) h2 hmLit hAddrs
    (source_below hVals ((Nat.add_le_add_left ((List.length_map _).trans hLen).le _).trans
      ((Nat.le_add_right ..).trans hCA)) hFitOut)
    (source_below hQuery ((Nat.add_le_add_left (List.length_ofFn.trans_le hSpan) _).trans hCA)
      hFitOut)
    hHalfVals hHalfQuery hn (hN.of_le ((Nat.div_le_self ..).trans (Nat.le_succ _)))
    (hW ▸ rd.wcfgMem) (.inl hHdr) (hLen ▸ rd.argTblMem) (.inl hArgEnd)
    (hLen ▸ rd.gateTblMem) (.inl hGateEnd) (source_below (hLen ▸ rd.prefMem) hPrefEnd hFitOut)
    { fitCfg := hEnd.trans_le' hHdr
      fitOut := hFitOut
      fitBase := hRows.of_le hBase
      fitLit := hLit
      fitArgTab := hEnd.trans_le' hArgEnd
      fitGateTab := hEnd.trans_le' hGateEnd
      fitPow := hSort.of_le ((pow_succ' 2 _).symm.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.sub_add_cancel hd).le))
      fitArgSums := hArgs
      fitGateSums := hGates
      fitQEnd := hQEnd }

end StaticRegionInput

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
