/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScale
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalVerifierClock

/-!
# The run bounds of the diagonal verifier

One run of the diagonal verifier keeps its data at the addresses of a `DiagonalLayout`.
`diagonalLayout` fixes the numbers of that map from the tables `T` and the dimensions of the run:
`counterSpan (n * 2) sz n` exponent words per query, `card` rows of column A, the output bases,
guard bits and directory bits of the iteration at suffix `r`, depth `k + 1` and input width `W`,
and window and lane buffers of `n` words each. The end `topPtr` of the program image, the static
store `pad`, the length `graphAdvLen` of the graph advice and the payload bits `Rc` are passed as
they are.

`DiagonalRunBounds` collects what a run needs of the word width `wc` and the clock: the admission
words (the grid bounds, the writer capacity, the table bound and the stage words) fit the word,
tier 3 starts at an address of at most the clock, the arena ends within the word, and the clock
covers the job column `NativeJobColumnSingleton.columnClock`, with the admission, gather, issue,
tally and entry clocks of the tail. `diagonal_run_bounds` derives all of them from
`DiagonalScale`, a `DiagonalAdmissionAt` at the run with the constants of the scale, an entry
clock within
twice the header budget, and the advice term at a sixteenth of the clock:

* the admission bound fits the word by `fits_diagonalAdmissionBound` once tier 3 starts at an
  address of at most the clock, and the admission words fit with it by
  `DiagonalAdmissionAt.fits_words`;
* tier 3 and the arena come from `diagonal_layout_bounds`, with the buffers of `n` words at most
  the clock;
* the clock bound is `diagonal_verifier_clock`, with the admission steps of
  `diagonal_admission_ticks` at most `wc` registers and `C` guess rows per position.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalLayout`: the memory map of one run
  at the diagonal scales.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalRunBounds`: the word and clock
  bounds of one run.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_run_bounds`: the diagonal scales
  and the admission give the run bounds of `diagonalLayout`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM (Fits)
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe (clockRoot)
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables (unionLengthBound)
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

variable {K D : Type} [Fintype D]

/-- The memory map of a diagonal verifier run on the tables `T`, at input length `n`, border size
`sz`, `card` claim rows, suffix `r`, depth `k + 1` and input width `W`, with the program image
ending at `topPtr`, a static store of `pad` words, `graphAdvLen` words of graph advice and `Rc`
payload bits. -/
@[expose] def diagonalLayout (T : BlockTables K D) (topPtr pad n sz graphAdvLen card r k W Rc : ℕ) :
    DiagonalLayout where
  topPtr := topPtr
  pad := pad
  h := RecordWords.counterSpan (n * 2) sz n
  graphAdvLen := graphAdvLen
  Kcard := card
  outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
  deg := 2 ^ T.degrees.headD T.port
  r := r
  G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W
  qDir := Nat.clog 2 (T.fieldGrowth ^ (k + 1) * (W + 1) + 1)
  Rc := Rc
  winCap := n
  laneCap := n

/-- The word and clock bounds of a run of the diagonal verifier at the layout `L`, for the
decision parameters `i`, `t`, `extra` and `per`, depth `k + 1`, input width `W`, word width `wc`,
base bound `baseMax`, claim digits `digits`, entry clock `entryT`, clock `clock` and input length
`n`. -/
structure DiagonalRunBounds (T : BlockTables K D) (i t : Params) (extra per : ℕ)
    (L : DiagonalLayout) (k W wc baseMax digits entryT clock n : ℕ) : Prop where
  /-- Every bound of the grid fits the word. -/
  grid : ∀ z, Fits wc (T.grid.shape z).bound
  /-- The capacity of the admission's writer fits the word. -/
  writer : Fits wc (writerCapacity T i t
    (DecisionRoot.stateAt T i t (L.tier3Base + 28 * (k + 1)) L.r (k + 1) W))
  /-- The table bound of the admission fits the word. -/
  table :
    let s := DecisionRoot.stateAt T i t (L.tier3Base + 28 * (k + 1)) L.r (k + 1) W
    Fits wc (tableBound T L.r s.shapes (k + 1) (T.inputLanes L.r (k + 1)) s.cursor s.raw)
  /-- Every stage word of the admission fits the word. -/
  stages :
    let s := DecisionRoot.stateAt T i t (L.tier3Base + 28 * (k + 1)) L.r (k + 1) W
    let stages := iterationLayoutStages T L.r (k + 1) (T.inputLanes L.r (k + 1)) s.cursor
    ∀ j : Fin stages.length, Fits wc ((stages[j.val]'j.isLt).2 *
      (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2))
  /-- Tier 3 starts at an address of at most the clock. -/
  tier : L.tier3Base ≤ clock
  /-- The arena, charged by `diagonalArenaBudget`, ends within the word. -/
  arenaEnd :
    let windows := diagonalWindowBudget wc (T.inputLanes L.r (k + 1)) n L.adviceLen L.h
    Fits wc (L.arenaBase + diagonalArenaBudget L.J L.E L.qDir L.Rc
      (diagonalSegmentOverhead baseMax wc L.Kcard digits
        (unionLengthBound T T.fieldGrowth (k + 1) W)) windows)
  /-- The clock covers the job column, with the admission, gather, issue, tally and entry clocks
  of the tail. -/
  time :
    let lanes := T.inputLanes L.r (k + 1)
    let halo := unionLengthBound T T.fieldGrowth (k + 1) W
    let windows := diagonalWindowBudget wc lanes n L.adviceLen L.h
    let arena := diagonalArenaBudget L.J L.E L.qDir L.Rc
      (diagonalSegmentOverhead baseMax wc L.Kcard digits halo) windows
    NativeJobColumnSingleton.columnClock wc L.h L.copyLayout
      (LocalGuardTail.tailClock digits L.Kcard L.J L.guardBits
        (AdmissionAndDirectory.ticks T i t extra per (L.tier3Base + 28 * (k + 1)) L.r k W L.E
          L.qDir L.Rc)
        (diagonalGatherBudget L.outB L.r (lanes - L.r) L.deg L.qDir L.Rc baseMax halo windows)
        (diagonalIssueBudget L.J arena) (LocalGuardTail.tallyClock L.Kcard L.J) entryT) ≤ clock

/-- **Four clocks fit the word at the diagonal scales.** The query block of the verifier's space,
which `DiagonalScale.space` fits, covers four clocks: `clock ≤ n * R` and
`4 * (n * R) ≤ 6 * (R * (2 * n - 1))`. -/
theorem DiagonalScale.fits_four_mul_clock {T : BlockTables K D} {card : ℕ} {i t : Params}
    {per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget : ℕ}
    (hscale : DiagonalScale T card i t per C e rV hdrBound c_loc d_loc n R sz wc clock clockC m r k
      Rc pad budget) :
    Fits wc (4 * clock) := by
  have hq := RecordWords.NativeVerifier.packedLayout_query_le_space sz n (2 * n - 1) R
  have hR : n * R ≤ R * (2 * n - 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left R (by omega)
  have := hscale.clockMax
  dsimp only [RecordWords.NativeVerifier.packedLayout] at hq
  exact hscale.space.of_le (by omega)

/-- The registers of the admission are among the registers of the run, which adds a Cartier bank
of `rCartier` registers. -/
theorem regCount_le_totalRegs {T : BlockTables K D} {i t : Params} {extra rCartier : ℕ} :
    DecisionRoot.regCount T i t extra ≤
      LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier := by
  unfold LocalGuardTail.totalRegs LocalGuardTail.qRegs AdmissionAndDirectory.regs
    DecisionRoot.regCount
  omega

/-- **The run bounds of the diagonal verifier.** Let the tables `T` have a degree divisor of at
least `2` (each block at least halves the positions), and let the scales of a run satisfy
`DiagonalScale` with the register count of the admission and a Cartier bank of `rCartier` registers,
for the decision parameters `i`, `t` and `per`, an admission constant `C`, an exponent `e` and a
header budget `budget`. Let the admission be linear in the volume with the constant `C` and the
exponent `e` at the run itself (`DiagonalAdmissionAt` at the layout's `tier3Base`, `r`, `k` and
`W`), let the entry clock `entryT` be at most `2 * budget`, and let
`100000 * (wc + 1) ^ 4` times the advice term `(6 * n + 144) * adviceLen` of the layout
`diagonalLayout` at the port width `diagonalPortWidth T r k m wc clockC` be at most `clock / 16`.
Then the run at that layout has `DiagonalRunBounds` with the base bound `diagonalBaseLength` of the
scale and `m.log2` claim digits. -/
theorem diagonal_run_bounds {T : BlockTables K D} (factor : 2 ≤ divisor T.degrees) {i t : Params}
    {card extra per C e rCartier hdrBound c_loc d_loc n R sz wc clock clockC m r k Rc pad budget
      entryT : ℕ}
    (hscale : DiagonalScale T card i t per C e
      (LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier) hdrBound c_loc
      d_loc n R sz wc clock clockC m r k Rc pad budget)
    (htime : entryT ≤ 2 * budget) (topPtr graphAdvLen : ℕ) :
    let W := diagonalPortWidth T r k m wc clockC
    let L := diagonalLayout T topPtr pad n sz graphAdvLen card r k W Rc
    DiagonalAdmissionAt T i t C e L.tier3Base r k W →
    100000 * (wc + 1) ^ 4 * ((6 * n + 144) * L.adviceLen) ≤ clock / 16 →
    DiagonalRunBounds T i t extra per L k W wc
      (diagonalBaseLength T (k + 1) W W.size (clockRoot m) m (localPadded T (k + 1) W) L.qDir wc
        hdrBound) m.log2 entryT clock n := by
  intro W L adm hadv
  let lanes := T.inputLanes r (k + 1)
  let step := DecisionRoot.positionTicks T i t (T.degrees.map (2 ^ ·)).sum per W
  let halo := unionLengthBound T T.fieldGrowth (k + 1) W
  have hlanes : lanes ≤ wc + 1 := (Nat.le_add_right ..).trans hscale.profile.clockWidth
  obtain ⟨htier, ha⟩ := diagonal_layout_bounds L wc lanes _ halo m.log2 step C clock n hlanes
    ((Nat.le_add_left ..).trans hscale.layout.time) hadv
  have hcap : L.winCap + L.laneCap ≤ 2 * clock :=
    (Nat.add_le_add hscale.inputTime hscale.inputTime).trans_eq (Nat.two_mul _).symm
  have hf := hscale.fits_four_mul_clock
  have hfit := fits_diagonalAdmissionBound hscale.directory.stage
    ((htier.trans hscale.clockMax).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    hscale.directory.decision
  obtain ⟨hgrid, hwriter, htable, hstages⟩ := adm.fits_words hfit
  refine ⟨hgrid, hwriter, htable, hstages, (Nat.le_add_right ..).trans htier,
    hf.of_le (ha.trans (by omega)), ?_⟩
  -- The admission takes at most `wc` registers and `C` guess rows per position.
  have hreg : DecisionRoot.regCount T i t extra ≤ wc :=
    regCount_le_totalRegs.trans hscale.registers
  have hat := diagonal_admission_ticks T factor i t extra per (L.tier3Base + 28 * (k + 1)) r k W
    L.E L.qDir L.Rc
  exact diagonal_verifier_clock L wc lanes _ halo m.log2 step C _ entryT clock n
    ((Nat.succ_pos k).trans_le ((T.depth_le_inputLanes r (k + 1)).trans (T.le_outputBases _ _)))
    ((Nat.le_add_left ..).trans (T.inputLanes_eq r (k + 1)).ge) hlanes
    (hat.trans (by gcongr <;> first | exact adm.guesses | exact le_rfl))
    ((Nat.add_le_add htime le_rfl).trans hscale.layout.time) hadv

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
