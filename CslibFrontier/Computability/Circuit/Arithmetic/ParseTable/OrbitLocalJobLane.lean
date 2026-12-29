/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.OrbitOwnerSeeds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBitAffine
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedScalarCoverage
import CslibFrontier.Computability.WordRAM.ListSlice
import CslibFrontier.Foundations.Data.BitString.List.Operations
import Mathlib.Data.List.GetD

/-!
# The lane data of the local jobs of an orbit

The local verifier checks one local job per terminal position `x = (b, s)` of the selected
network. The data of the job that depends on the lane `s` is a `LocalJobLane`: the shift of the
lane and one optional window record per seed of the base `b`. `orbitLocalJobLane` is this data for
the seeds that `BlockTables.orbitSeedTable` lists at the value of the layout bits: the shift is
the input lane of `s` as raw bits, a seed with cursor zero gets the window record
`freeWindowForLane` of its lane (the bitwise exclusive or of its lane base with the shift), and a
seed with a positive cursor gets none.

`WriteLocalJobLane.code` writes this data from the seed table, and `WriteLocalJobLane.SeedSpec` is
what it reads for one seed. `windowSpec_freeWindowForLane` gives `WriteLocalJobLane.WindowSpec`,
what it reads to write the window record of a lane, from the memory blocks that hold the header,
the tables, the shared prefix, the advice values and the query words. `seedSpec_orbitLocalJobLane`
then relates every seed of the row to its window by `WriteLocalJobLane.SeedSpec`, in the form of
the premise of `WriteLocalJobLane.exec`.

On a level with `k` cursors and `h` lane bits, every position `(c, ℓ)` of the level is an owner
at exactly one terminal position, and the positions with cursor zero have each lane `ℓ < 2 ^ h`
exactly once. So a cost summed over the windows of all terminal positions is the cost of the
window of every lane plus `(k - 1) * 2 ^ h` times the cost of no window
(`sum_orbitLocalJobLane_windowParams`), when the scalar list covers the grid and the port tables.
Over any scalar list, the row of the seed table at a terminal position is empty or lists the owners
at the base of its orbit, whose translates are its owners, so the sum is at most that
(`sum_orbitLocalJobLane_windowParams_le`).

## Main definitions

* `orbitLocalJobLane`: the lane data of the local job at a terminal position.

## Main results

* `windowSpec_freeWindowForLane`: what the lane writer reads for the window record of a lane.
* `seedSpec_orbitLocalJobLane`: every seed of the row of a base and its window satisfy
  `WriteLocalJobLane.SeedSpec`.
* `sum_orbitLocalJobLane_windowParams`: the sum of a cost over the windows of all terminal
  positions.
* `sum_orbitLocalJobLane_windowParams_le`: a bound on that sum over any scalar list.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-! ### The window record of a lane -/

section Window

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

/-- A block inside a block that the lane writer reads is a block it reads. -/
private theorem source_of_le {wMem out0 top a a' : ℕ} {xs ys : List ℕ} {mem : ℕ → ℕ}
    (h : WriteLocalJobLane.Source wMem out0 top a xs mem) (ha : a ≤ a')
    (hend : a' + ys.length ≤ a + xs.length) (hys : Block.HoldsList a' ys mem) :
    WriteLocalJobLane.Source wMem out0 top a' ys mem :=
  ⟨hys, h.apart.imp hend.trans ha.trans', h.fits.of_le hend⟩

/-- An advice slice of `freeWindowForLane` that ends inside the advice is a block that the lane
writer reads, when the advice values are. -/
private theorem source_slice {wMem out0 top inp0 base len : ℕ} {mem : ℕ → ℕ}
    {adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))}
    (hVals : WriteLocalJobLane.Source wMem out0 top inp0 (adviceV.map (·.2.val)) mem)
    (hB : base + (((adviceV.map (·.1.val)).drop base).take len).length ≤ adviceV.length) :
    WriteLocalJobLane.Source wMem out0 top (inp0 + base)
      (((adviceV.map (·.2.val)).drop base).take len) mem := by
  refine source_of_le hVals (Nat.le_add_right _ _) ?_ (hVals.holds.drop_take _ _)
  simp only [List.length_take, List.length_drop, List.length_map] at hB ⊢
  omega

/-- The addresses of an advice slice of `freeWindowForLane` are consecutive when the advice
addresses are `0, 1, …`. -/
private theorem addrs_eq_range' {base len : ℕ}
    {adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))}
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length) :
    ((adviceV.map (·.1.val)).drop base).take len =
      List.range' base (((adviceV.map (·.1.val)).drop base).take len).length := by
  refine List.ext_getElem (by rw [List.length_range']) fun i _ _ => ?_
  rw [List.getElem_take, List.getElem_drop, List.getElem_range']
  simp only [hAddrs, List.getElem_range, Nat.one_mul]

/-- The query words of `freeWindowForLane` are a block that the lane writer reads, at the query
offset of its ranges, when the query words of all query literals are and the literal count does
not reach past them. -/
private theorem source_querySlice (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    {wMem out0 top mBase : ℕ} {mem : ℕ → ℕ}
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)
    (hQuery : WriteLocalJobLane.Source wMem out0 top mBase
      (List.ofFn fun j => ν ((counterIndex (n * 2) sz n).symm j)) mem) :
    WriteLocalJobLane.Source wMem out0 top
      (mBase + (max (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow
        adviceV headLen R wc sz hLanes low clock mLit ν ℓ).first (R * (2 * n - 1) * 6 + R * n) -
          (R * (2 * n - 1) * 6 + R * n)))
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz hLanes low clock mLit ν ℓ).querySlice mem := by
  have key := freeWindowForLane_querySlice_getD emit addr sel cmp family alu w n t p pc dst
    origStartRow adviceV headLen R wc sz hLanes low clock mLit ν ℓ
  dsimp only at key
  set win := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz hLanes low clock mLit ν ℓ with hwin
  set qBase := R * (2 * n - 1) * 6 + R * n with hqBase
  have hFirst : win.first ≤ mLit := Nat.min_le_left ..
  have hLen : win.querySlice.length =
      min (win.first + win.count) (qBase + counterSpan (n * 2) sz n) - max win.first qBase := by
    simp only [hwin, freeWindowForLane, List.length_map, List.length_range]
    rfl
  refine source_of_le hQuery (Nat.le_add_right _ _) ?_ fun k => ?_
  · rw [hLen, List.length_ofFn]
    omega
  · have hk : k.val < min (win.first + win.count) (qBase + counterSpan (n * 2) sz n) -
        max win.first qBase := k.isLt.trans_eq hLen
    have hget := key (max win.first qBase + k) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (k.isLt : k.val < win.querySlice.length)] at hget
    change mem (mBase + (max win.first qBase - qBase) + k.val) = win.querySlice[k.val]
    rw [hget, Nat.add_assoc, hQuery.holds.get _ (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn]
    congr 3
    omega

/-- **What the lane writer reads for the window record of a lane.** Let the header at `cfg0` hold
`freeWindowConfig`, the tables at `argTblPtr` and `gateTblPtr` hold `windowArgTable` and
`windowGateTable`, and the shared prefix at `winConstPtr` hold `freeWindowConstPrefix`. Let the
advice of length `L` have the addresses `0, 1, …, L - 1` and its values in a block at `inp0`, and
the query words of all query literals in a block at `mBase`, with the literal count `mLit` at most
the end `R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n` of the query literals. Let all
these blocks lie outside the written region `[out0, top)`, and the prefix, the advice values and
the query words end at addresses that fit a word. If `2 ≤ L + t`, `0 < n`, `n / 24` fits a word,
half of every advice value and query word fits a word, and the word-size bounds of
`ComputeWindowRanges.FitsSpec` hold at lane `ℓ`, then the lane writer reads, as
`WriteLocalJobLane.WindowSpec` states, what it needs to write the window record
`freeWindowForLane` of lane `ℓ`. -/
theorem windowSpec_freeWindowForLane (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    {wMem cfg0 out0 inp0 top winConstPtr argTblPtr gateTblPtr mBase : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ adviceV.length + t)
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n)
    (hAddrs : adviceV.map (·.1.val) = List.range adviceV.length)
    (hVals : WriteLocalJobLane.Source wMem out0 top inp0 (adviceV.map (·.2.val)) mem)
    (hQuery : WriteLocalJobLane.Source wMem out0 top mBase
      (List.ofFn fun j => ν ((counterIndex (n * 2) sz n).symm j)) mem)
    (hHalfVals : ∀ e ∈ adviceV, Fits wMem (e.2.val / 2))
    (hHalfQuery : ∀ j, Fits wMem (ν ((counterIndex (n * 2) sz n).symm j) / 2))
    (hn : 0 < n) (hFitN : Fits wMem (n / 24))
    (hHdr : Block.HoldsList cfg0 (freeWindowConfig emit addr sel cmp family alu w n t p pc dst
      headLen adviceV.length R sz hLanes low clock mLit winConstPtr
      (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length argTblPtr
      gateTblPtr mBase).toList mem)
    (hHdrApart : cfg0 + 20 ≤ out0 ∨ top ≤ cfg0)
    (hArg : Block.HoldsList argTblPtr (Block.pairWords
      (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length)) mem)
    (hArgApart : argTblPtr +
      2 * (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length).length ≤
        out0 ∨ top ≤ argTblPtr)
    (hGate : Block.HoldsList gateTblPtr (Block.pairWords
      (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length)) mem)
    (hGateApart : gateTblPtr +
      2 * (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length).length ≤
        out0 ∨ top ≤ gateTblPtr)
    (hPref : WriteLocalJobLane.Source wMem out0 top winConstPtr
      ((freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).map Bool.toNat) mem)
    (hFit : ComputeWindowRanges.FitsSpec wMem cfg0 out0 ℓ
      (freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceV.length R sz
        hLanes low clock mLit winConstPtr
        (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length argTblPtr
        gateTblPtr mBase)
      (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length)
      (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length)) :
    WriteLocalJobLane.WindowSpec wMem cfg0 out0 inp0 top ℓ
      (freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceV.length R sz
        hLanes low clock mLit winConstPtr
        (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length argTblPtr
        gateTblPtr mBase)
      (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length)
      (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length)
      (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc)
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz hLanes low clock mLit ν ℓ) mem := by
  obtain ⟨hW0, hW1, hW2, hW3, hW4, hW5, hW6, hLB, hGB, -, -⟩ :=
    ranges_eq_freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
      headLen R wc sz hLanes low clock mLit ν ℓ winConstPtr
      (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length argTblPtr
      gateTblPtr mBase ht
  set win := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz hLanes low clock mLit ν ℓ with hwin
  have hLens := windowTables_length emit addr sel cmp family alu w n t p pc dst adviceV.length
  have hVL : win.valsL.length = win.addrsL.length ∧ win.valsG.length = win.addrsG.length := by
    simp only [hwin, freeWindowForLane, List.length_take, List.length_drop, List.length_map,
      and_self]
  refine
    { header := hHdr, headerApart := hHdrApart, argTable := hArg, argApart := hArgApart
      gateTable := hGate, gateApart := hGateApart, twoPow := rfl, nPos := hn
      argLen := hLens.1, gateLen := hLens.2, prefEq := rfl, prefLen := rfl
      ranges := ⟨hW0, hW1, hW2, ?_, hVL.1.trans hW3, hW4, ?_, hVL.2.trans hW5, hW6⟩
      prefBlock := hPref
      valsL := by rw [← hW2]; exact source_slice w hVals hLB
      valsG := by rw [← hW4]; exact source_slice w hVals hGB
      query := source_querySlice emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
        headLen R wc sz hLanes low clock mLit ν ℓ hmLit hQuery
      fitRanges := hFit
      fitN := hFitN
      half := fun v hv => ?_ }
  · rw [← hW2, ← hW3]
    exact addrs_eq_range' w hAddrs
  · rw [← hW4, ← hW5]
    exact addrs_eq_range' w hAddrs
  · simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      exact hHalfVals e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      exact hHalfVals e he
    · simp only [hwin, freeWindowForLane, List.mem_map, List.mem_range] at hv
      obtain ⟨k, _, rfl⟩ := hv
      split
      · exact hHalfQuery _
      · exact fits_zero wMem

end Window

/-! ### The lane data of an orbit -/

section Orbit

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} {card : ℕ} (scalar : Fin card → K)
  {r depth k : ℕ} {L : Level k (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
  {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases depth k) (2 ^ T.degrees.headD T.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r depth L (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth k) I}

/-- **The lane data of the local job at a terminal position `x = (b, s)`**, for layout bits
`lam`. The shift is the input lane of `s`, as raw bits. The seeds are the row of the seed table of
the base `b` at the value of `lam`, in the stage orders `laneOrders canonicalOrders`. A seed with
cursor zero gets the window record `freeWindowForLane` of its lane, the value of the bitwise
exclusive or of its lane base with the shift, with header length `headLen`; a seed with a positive
cursor gets none. -/
@[expose] noncomputable def orbitLocalJobLane
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (lam : List (List Bool))
    (x : NumberedPosition (T.outputBases depth k) r) : LocalJobLane :=
  let shift := List.ofFn (T.iterationLaneEmbed r depth x.2)
  let seeds := (orbitSeedTable (laneOrders canonicalOrders) scalar fixed x.1).getD
    (BitString.lsbValue lam.flatten) []
  { shift := shift
    windowParams := seeds.map fun seed =>
      if seed.cursor = 0 then
        some (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
          headLen R wc sz (T.inputLanes r depth) low clock mLit ν
          (BitString.lsbValue (List.zipWith xor seed.laneBase shift)))
      else none }

/-- **What the lane writer reads for each seed of an orbit.** For layout bits `lam`, let the lane
writer read, for the window record of every lane `ℓ < 2 ^ h`, what
`WriteLocalJobLane.WindowSpec` states, where `h = T.inputLanes r depth` and the header `cfg` has
`0 < cfg.twoLow`. Then every seed of the row of `b` at the value of
`lam`, written as its cursor and the value of its lane base, and the window of that seed in
`orbitLocalJobLane` at the terminal position `(b, s)` satisfy `WriteLocalJobLane.SeedSpec`, with
the shift `s <<< (h - r)` of the input lane of `s`. -/
theorem seedSpec_orbitLocalJobLane
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (lam : List (List Bool))
    (b : Fin (T.outputBases depth k)) (s : BitString r)
    {wMem cfg0 out0 inp0 top : ℕ} {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)}
    {prefBits : List Bool} {mem : ℕ → ℕ} (hLow : 0 < cfg.twoLow)
    (hWin : ∀ ℓ < 2 ^ T.inputLanes r depth, WriteLocalJobLane.WindowSpec wMem cfg0 out0 inp0 top
      ℓ cfg argTbl gateTbl prefBits
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen R
        wc sz (T.inputLanes r depth) low clock mLit ν ℓ) mem) :
    List.Forall₂ (fun q ow => WriteLocalJobLane.SeedSpec wMem cfg0 out0 inp0 top
        ((BitString.equivFin r s).val <<< (T.inputLanes r depth - r)) cfg argTbl gateTbl
        prefBits mem q.1 q.2 ow)
      (((orbitSeedTable (laneOrders canonicalOrders) scalar fixed b).getD
        (BitString.lsbValue lam.flatten) []).map fun q =>
          (q.cursor, BitString.lsbValue q.laneBase))
      (orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν lam (b, s)).windowParams := by
  have hFit {ℓ : ℕ} (hℓ : ℓ < 2 ^ T.inputLanes r depth) : Fits wMem ℓ :=
    (hWin ℓ hℓ).fitRanges.fitBase.of_le
      ((Nat.le_mul_of_pos_right ℓ hLow).trans (Nat.le_add_right _ _))
  have hShift : (BitString.equivFin r s).val <<< (T.inputLanes r depth - r) <
      2 ^ T.inputLanes r depth := by
    have hr : r ≤ T.inputLanes r depth := by
      rw [T.inputLanes_eq]
      exact Nat.le_add_left _ _
    exact (Nat.shiftLeft_lt (BitString.equivFin r s).isLt).trans_eq
      (by rw [Nat.add_sub_cancel' hr])
  rw [orbitLocalJobLane, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun q hq => ?_
  by_cases hCur : q.cursor = 0
  · have hEq := (T.isPrefixZeroEmbed_iterationLaneEmbed r depth).lsbValue_zipWith_xor
      (length_laneBase_of_mem_getD_orbitSeedTable _ _ fixed hq) s
    have hlt : BitString.lsbValue (List.zipWith xor q.laneBase
        (List.ofFn (T.iterationLaneEmbed r depth s))) < 2 ^ T.inputLanes r depth := by
      simpa only [List.length_zipWith, length_laneBase_of_mem_getD_orbitSeedTable _ _ fixed hq,
        List.length_ofFn, min_self] using BitString.lsbValue_lt (List.zipWith xor q.laneBase
          (List.ofFn (T.iterationLaneEmbed r depth s)))
    rw [hEq] at hlt
    simp only [hCur, ↓reduceIte, hEq]
    exact .mkSome _ rfl (hFit hShift) (hFit hlt) (hWin _ hlt)
  · simp only [hCur, ↓reduceIte]
    exact .mkNone (Nat.pos_of_ne_zero hCur)

/-- On a level with `k > 0` cursors, a cost of the window of the lane of every position with cursor
zero and of no window at every other position sums to the costs of the windows of all lanes plus
`(k - 1) * 2 ^ h` times the cost of no window. -/
private theorem sum_cursor_windows {k h : ℕ} (hk : 0 < k) (f : Option FreeWindowParams → ℕ)
    (win : ℕ → FreeWindowParams) :
    ∑ u : NumberedPosition k h,
        f (if u.1.val = 0 then some (win (BitString.equivFin h u.2).val) else none) =
      (∑ ℓ : Fin (2 ^ h), f (some (win ℓ.val))) + (k - 1) * 2 ^ h * f none := by
  rw [Fintype.sum_prod_type]
  let c0 : Fin k := ⟨0, hk⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
  congr 1
  · simp only [c0, ↓reduceIte]
    exact Fintype.sum_equiv (BitString.equivFin h) _ _ fun _ => rfl
  · rw [Nat.mul_assoc, ← (by simp : (Finset.univ.erase c0).card = k - 1)]
    refine Finset.sum_const_nat fun c hc => ?_
    simp [show c.val ≠ 0 from fun he => (Finset.mem_erase.mp hc).1 (Fin.ext he)]

/-- **The windows of all terminal positions.** Let every entry of the shrinking grid and of the
port tables occur in `scalar`, let the level have `k > 0` cursors, and let `j` be a summand.
Summing a cost `f` over the windows of `orbitLocalJobLane` at all terminal positions, for the
layout bits of `j`, gives the cost of the window record of every lane `ℓ < 2 ^ h` plus
`(k - 1) * 2 ^ h` times the cost of no window, where `h = T.inputLanes r depth` is the number of
lane bits of the level. -/
theorem sum_orbitLocalJobLane_windowParams
    (hS : ∀ z i, T.grid.scalar z i ∈ Set.range scalar)
    (hR : ∀ z i u x y, (T.table z).entry i u x y ∈ Set.range scalar) (hk : 0 < k)
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (j : I) (f : Option FreeWindowParams → ℕ) :
    let h := T.inputLanes r depth
    let win (ℓ : ℕ) := freeWindowForLane emit addr sel cmp family alu w n t p pc dst
      origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ
    (∑ x : NumberedPosition (T.outputBases depth k) r,
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          f).sum) =
      (∑ ℓ : Fin (2 ^ h), f (some (win ℓ.val))) + (k - 1) * 2 ^ h * f none := by
  intro h win
  have hFiber (x : NumberedPosition (T.outputBases depth k) r) :
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          f).sum =
      ∑ u : {u : NumberedPosition k h // (paths j).place u = x},
        f (if u.val.1.val = 0 then some (win (BitString.equivFin h u.val.2).val) else none) := by
    set seeds := (orbitSeedTable (laneOrders canonicalOrders) scalar fixed x.1).getD
      (BitString.lsbValue (paths j).layouts.flatten) []
    let sb (i : I) := NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed i)
    let bank (y : NumberedPosition (T.outputBases depth k) r) :=
      PreparedContraction.ScalarBank.ofCovers
        ((sb j).scalar_mem_range hS hR (RecordFamily.original _)
          (NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords_allFollowGrid (fixed j)) y)
    have hb : ∃ i, (paths i).layouts = (paths j).layouts ∧ Nonempty
        (((sb i).prepared (RecordFamily.original _)).ScalarBank (x.1, 0) scalar) :=
      ⟨j, rfl, ⟨bank (x.1, 0)⟩⟩
    let bund := (sb j).bundle (laneOrders canonicalOrders) _ (AddrOrder.original _) x (bank x)
    have hown := (laneOrders_laneInvariant canonicalOrders).shrinkOwnersShift
    have hLen : seeds.length = bund.data.recipe.oldOut.length := by
      have hl := congrArg List.length
        (ofFn_owners_eq_orbitOwnerRow _ _ fixed hown j x hb (bank x))
      rw [List.length_ofFn, List.length_map] at hl
      rw [hl, show seeds = _ from getD_orbitSeedTable _ _ fixed j x.1, List.length_map]
    let eOwn : {u : NumberedPosition k h // (paths j).place u = x} ≃ Fin seeds.length :=
      bund.owners.trans (finCongr hLen.symm)
    rw [orbitLocalJobLane, List.map_map, ← Fin.sum_univ_fun_getElem, ← Equiv.sum_comp eOwn]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨hLt, hCur, hXor⟩ := owner_eq_orbitSeedTable _ _ fixed hown j x hb (bank x) u
    rw [List.getD_eq_getElem seeds ⟨0, []⟩ hLt] at hCur hXor
    dsimp only [seeds] at hCur hXor
    simp only [Function.comp_apply, eOwn, bund, sb, Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, hCur, hXor, BitString.lsbValue_ofFn, win, h]
  simp_rw [hFiber]
  rw [Fintype.sum_fiberwise (g := (paths j).place)
    (f := fun u : NumberedPosition k h =>
      f (if u.1.val = 0 then some (win (BitString.equivFin h u.2).val) else none))]
  exact sum_cursor_windows hk f win

omit [CommSemiring K] [DecidableEq D] in
/-- Iterations with the same layout bits place alike. -/
private theorem place_eq_of_layouts {F₁ F₂ : Level (T.outputBases depth k)
    (2 ^ T.degrees.headD T.port) r} (h₁ : VertexIteration T r depth L F₁)
    (h₂ : VertexIteration T r depth L F₂) (h : h₁.layouts = h₂.layouts) : h₁.place = h₂.place := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts h₁ h₂ h
  rfl

/-- **The windows of all terminal positions, for any scalar list.** Summing a cost `f` over the
windows of `orbitLocalJobLane` at all terminal positions, for the layout bits of a summand `j`,
gives at most the cost of the window record of every lane `ℓ < 2 ^ h` plus `(k - 1) * 2 ^ h` times
the cost of no window, where `h = T.inputLanes r depth`. The row of the seed table at a terminal
position `x` is empty, or lists the owners at the base `(x.1, 0)` of a summand with the layout bits
of `j`; their translates by the input lane of `x.2` are the owners of `x` in `j`. -/
theorem sum_orbitLocalJobLane_windowParams_le
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (headLen R wc sz low clock mLit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (j : I) (f : Option FreeWindowParams → ℕ) :
    let h := T.inputLanes r depth
    let win (ℓ : ℕ) := freeWindowForLane emit addr sel cmp family alu w n t p pc dst
      origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ
    (∑ x : NumberedPosition (T.outputBases depth k) r,
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          f).sum) ≤
      (∑ ℓ : Fin (2 ^ h), f (some (win ℓ.val))) + (k - 1) * 2 ^ h * f none := by
  intro h win
  have hFiber (x : NumberedPosition (T.outputBases depth k) r) :
      ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu w n t p pc origStartRow
        adviceV dst headLen R wc sz low clock mLit ν (paths j).layouts x).windowParams.map
          f).sum ≤
      ∑ u : {u : NumberedPosition k h // (paths j).place u = x},
        f (if u.val.1.val = 0 then some (win (BitString.equivFin h u.val.2).val) else none) := by
    rw [orbitLocalJobLane, getD_orbitSeedTable _ _ fixed j x.1]
    by_cases hb : ∃ i, (paths i).layouts = (paths j).layouts ∧ Nonempty
        (((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed i)).prepared
          (RecordFamily.original _)).ScalarBank (x.1, 0) scalar)
    · obtain ⟨i, hlay, ⟨b₀⟩⟩ := hb
      have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
      rw [← hlay, orbitOwnerRow_eq _ _ fixed i x.1 ⟨b₀⟩,
        NativeOwnerSchedule.SelectedBlocks.ownerList_eq_ofFn _ _ _ _ b₀, List.map_map,
        List.map_map, List.map_ofFn, List.sum_ofFn]
      let own := ((NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords (fixed i)).bundle
        (laneOrders canonicalOrders) _ (AddrOrder.original _) (x.1, 0) b₀).owners
      refine (Fintype.sum_equiv (own.symm.trans (((paths i).fiberShift x.2 (x.1, 0)).trans
        (Equiv.subtypeEquivRight fun u => by rw [hx, place_eq_of_layouts _ _ hlay]))) _ _
          fun a => ?_).le
      simp only [Function.comp_apply, ← BitString.ofFn_add, BitString.lsbValue_ofFn]
      rfl
    · simp [orbitOwnerRow_eq_nil _ _ fixed _ _ hb]
  refine (Finset.sum_le_sum fun x _ => hFiber x).trans ?_
  rw [Fintype.sum_fiberwise (g := (paths j).place)
    (f := fun u : NumberedPosition k h =>
      f (if u.1.val = 0 then some (win (BitString.equivFin h u.2).val) else none))]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  exact (sum_cursor_windows hk f win).le

end Orbit

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
