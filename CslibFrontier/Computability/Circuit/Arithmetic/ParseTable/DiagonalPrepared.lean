/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalPrologueReads
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalRunBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalTallySupply
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.InstalledStaticRegion
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowFits
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardCoefficient

/-!
# The prepared run of the diagonal verifier

One run of the diagonal verifier starts from a fixed static region. `diagonalBaseInput` holds the
memory map, the tally payload and the initial registers and stages of the admission;
`diagonalStaticRegion` then installs the orbit tables of a selection of summands, the window
header and the Cartier entry. `DiagonalPrepared` collects what the run's column queries need of a
static region: the start registers and the end of the Cartier entry fit the word, the packed
region fits its padding and the word, the run bounds `DiagonalRunBounds` hold at its layout, the
advice sorter fits, and every window record has its room.

`diagonal_prepared` proves all of them for the region at `diagonalLayout` from the diagonal
scales `DiagonalScale`, the admission at the run (`DiagonalAdmissionAt`), the room of the tally
payload (`TallyData.Room`), the vertex count of the checker graph and bounds on the entry:

* the run bounds are `diagonal_run_bounds`, and they bound the end of the Cartier entry and the
  advice sorter, since four clocks fit the word (`DiagonalScale.fits_four_mul_clock`);
* column A bounds the start registers (`diagonalStartRegs_fits`);
* the windows fit by `diagonal_windows_fit`, the bases of the local jobs by
  `diagonal_base_bounds`, the admission tables by `AdmissionAndDirectory.staticTables_fit`, and
  then the packed region by `diagonalStaticRegion_fits` and `diagonalStaticRegion_reserved_le`.

The selection of summands is any selection whose widths have at most the bits of the port width,
as in `diagonal_job_column`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalBaseInput`: the static input of the
  diagonal verifier before its orbit tables, window header and Cartier entry are installed.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalPrepared`: the facts about a run at
  a static region that its column queries use.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_prepared`: the diagonal scales,
  the admission, the tally payload, the checker graph and the entry bounds prepare the run.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.ForMathlib.FiniteField.Laurent CartierRow Turing.MultiTapeTM.Universal
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open RecordWords

/-- The static input of the diagonal verifier before `StaticRegionInput.installOrbits`,
`StaticRegionInput.installWindows` and `StaticRegionInput.installEntry` fill its orbit tables, its
window header and its Cartier entry: the layout `L`, the tally `payload`, and the initial
registers and stages of the admission at the source address `L.tier3Base + 28 * (k + 1)`. -/
@[expose] noncomputable def diagonalBaseInput {K D : Type} [Fintype D] (T : BlockTables K D)
    {card : ℕ} (payload : TallyData card) (i t : Params) (extra r k Wd digits : ℕ)
    (L : DiagonalLayout) : StaticRegionInput :=
  let src := L.tier3Base + 28 * (k + 1)
  let init := List.ofFn (DecisionRoot.programInitial T i t extra L.tier3Base src r k Wd
    (fun _ => 0)).regs
  let s := DecisionRoot.stateAt T i t src r (k + 1) Wd
  let stages := iterationLayoutStages T r (k + 1) s.n s.cursor
  { toDiagonalLayout := L
    digits := digits
    srcAddr := src
    prefZeros := 0
    q := payload.q
    oneCode := payload.oneCode
    sdN := 0, uN := 0, seU := 0
    winMLit := 0, winPad := 0, winTwoLow := 0, winLitBase := 0, winNVal := 0, winHeadLen := 0
    winInputs := 0, winGOff := 0, winKOff := 0, winZPad := 0, winDSub1 := 0, winQBase := 0
    winQSpan := 0
    initTab := init
    stages := stages
    scalars := payload.scalars L.J L.cABase (scalarBlockStart L.topPtr init.length stages.length)
    fieldTbl := payload.table
    argTbl := []
    gateTbl := []
    prefBits := []
    pinsBit := []
    pinsGuess := []
    numLayouts := 0
    baseObjs := fun l => l.elim0
    seeds := fun l => l.elim0
    halos := fun l => l.elim0
    recvs := fun l => l.elim0 }

variable {K D : Type} [Fintype D]

set_option hygiene false in
/-- The registers of the run: those of the admission and the Cartier bank. -/
local notation "rV" => LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier

set_option hygiene false in
/-- The caller registers of the run at the static region `rg`. -/
local notation "callerRegs" rg:max =>
  (LocalGuardTail.initialCaller (AdmissionAndDirectory.regs T i t extra) rCartier
    (rg).topPtr fun _ => 0).regs

set_option hygiene false in
/-- The advice lists of the run. -/
local notation "AdviceList" => List (Fin (2 ^ (w + 1 + 1)) × Fin (2 ^ (w + 1)))

set_option hygiene false in
/-- The literal tape of the verifier's packed layout. -/
local notation "litTape" => (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves

/-- The facts about a run of the diagonal verifier at the static region `rg` that its column
queries use, for the decision parameters `i`, `t`, `extra` and `per`, a Cartier bank of `rCartier`
registers, the program `p`, word width `w + 1`, input length `n`, clock `clock`, `R` active words,
border size `sz`, large clock `clockC`, local clock `m`, suffix `r`, depth `k + 1`, a field of
dimension `a`, an index bound `H`, an exponent bound `colL`, a Cartier entry with `c` boxed
coordinates and widths `Ie` and `Me` and workspaces `sd`, `se` and `U`, a base bound `baseMax` and
an entry clock `entryT`. -/
structure DiagonalPrepared (T : BlockTables K D) (i t : Params) (extra per rCartier : ℕ)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact rV)) (dst : Fin 23) (checker : Desc) (rg : StaticRegionInput)
    (w n clock R sz clockC m r k a H colL c Ie Me baseMax entryT : ℕ) (sd se U : ℕ → ℕ) :
    Prop where
  /-- The start registers of the run fit the word. -/
  registers : ∀ j, Fits (w + 1)
    (diagonalStartRegs (w + 1) a H colL rg.toDiagonalLayout (callerRegs rg) j)
  /-- The index bound `2 * H` fits the word. -/
  index : 2 * H < 2 ^ (w + 1)
  /-- The field dimension `a` is at most `2 ^ (w + 1)`. -/
  dimension : a ≤ 2 ^ (w + 1)
  /-- The exponent bound `colL` fits the word. -/
  exponent : colL < 2 ^ (w + 1)
  /-- The Cartier entry's bits and scratch end within the word. -/
  cartierEnd : Fits (w + 1) (rg.tier3Base + TorusEntryInput.span c Ie Me (Nat.clog 2 a) +
    entryReservation rg.pinsGuess.length (sd rg.pinsGuess.length) (U rg.pinsGuess.length)
      (se (U rg.pinsGuess.length)))
  /-- The packed region fits its padding. -/
  rawLength : (packStaticRegion rg).rawWords.length ≤ rg.pad
  /-- Every word of the packed region fits the word. -/
  static : ∀ x ∈ (packStaticRegion rg).rawWords, Fits (w + 1) x
  /-- The run bounds `DiagonalRunBounds` hold at the region's layout, with base bound `baseMax`
  and entry clock `entryT`. -/
  run : DiagonalRunBounds T i t extra per rg.toDiagonalLayout k
    (diagonalPortWidth T r k m (w + 1) clockC) (w + 1) baseMax m.log2 entryT clock n
  /-- The address width of the sorter over the advice and the clock is at most `w + 2`. -/
  width : Nat.clog 2 (rg.adviceLen + clock) - 1 ≤ w + 1 + 1
  /-- Every window record, for advice of the layout's length, has its room. -/
  windows : ∀ adv : AdviceList, adv.length = rg.adviceLen →
    ∀ (μ : Param (n * 2) sz n → Fin (colL + 1)) ℓ, DiagonalWindowRoom rV (w + 1) (m.log2 / 20)
      (freeWindowForLane emit addr sel cmp family alu w n clock p 0 dst
        (diagonalOrigStartRow (w + 1) a H colL rg.toDiagonalLayout (callerRegs rg)) adv
        (Cslib.Encoding.delimit (eDesc checker)).length R (w + 1) sz (T.inputLanes r (k + 1))
        (m.log2 / 20) clockC litTape (codedExponent μ) ℓ)

variable [CommSemiring K] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}
  (e : D ≃ Fin (Fintype.card D)) {card : ℕ} (scalar : Fin card → K) {r k : ℕ}
  {lvl : Level (T.inputLanes r (k + 1)) (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
  {N : lvl.Network K} {I : Type}
  {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port) r}
  {M : (idx : I) → (F idx).Network K} {paths : (idx : I) → VertexIteration T r (k + 1) lvl (F idx)}
  {dec : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
  (fixed : ∀ idx, (paths idx).MatchesGridWords T v N (M idx) (dec.write idx)) [Nonempty I]
  (rep : List (List Bool) → I) (checker innerProcessor : Desc)
  {i t : Params} {extra : ℕ} (tally : TallyData card) {rCartier : ℕ}
  {w clockC m : ℕ} (startRow : PublicWiring.Row 115 (RowAdjacency.busWidth 115 (w + 1) 0 clockC))
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  (n clock : ℕ) (p : List (Instruction .exact rV))
  (dst : Fin 23) (R sz topPtr pad graphAdvLen Rc : ℕ) {a H colL : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Field κ] [Finite κ] {p₀ bV c : ℕ}
  [Fact p₀.Prime] [CharP κ p₀] [Algebra (ZMod p₀) κ] (param : ι ≃ Fin (counterSpan (n * 2) sz n))
  (axes : Option ι ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p₀) κ) (u S W Ie Me : ℕ)
  (V : Module.Basis (Fin bV) (ZMod p₀) (EvaluationField κ p₀ ((p₀ ^ u - 1) * S)))
  (seed : Index ι (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ) (sd se U : ℕ → ℕ)

set_option hygiene false in
/-- The port width of the run. -/
local notation "Wd" => diagonalPortWidth T r k m (w + 1) clockC

set_option hygiene false in
/-- The memory map of the run. -/
local notation "layout" => diagonalLayout T topPtr pad n sz graphAdvLen card r k Wd Rc

set_option hygiene false in
/-- The base input of the run. -/
local notation "baseIn" => diagonalBaseInput T tally i t extra r k Wd m.log2 layout

set_option hygiene false in
/-- The start row of the run. -/
local notation "row" => diagonalOrigStartRow (w + 1) a H colL layout (callerRegs layout)

set_option hygiene false in
/-- The static region of the run. -/
local notation "region" => diagonalStaticRegion e scalar fixed baseIn Wd rep checker
  innerProcessor (clockRoot m) m (localPadded T (k + 1) Wd) (RowAdjacency.busWidth 115 (w + 1) 0
  clockC) startRow emit addr sel cmp family alu w n clock p 0 dst row R (w + 1) sz (m.log2 / 20)
  clockC litTape param axes B u S W Ie Me V seed circuit sd se U

/-- The static region of the diagonal verifier already holds the tally that its base input
carries. -/
theorem TallyData.install_diagonalStaticRegion : tally.install region = region := by
  simp only [TallyData.install, StaticRegionInput.scanBase, diagonalBaseInput,
    diagonalStaticRegion, StaticRegionInput.installWindows, StaticRegionInput.installOrbits,
    StaticRegionInput.installEntry]
  rfl

set_option hygiene false in
/-- The diagonal scales of the run, at the registers of the admission and the Cartier bank. -/
local notation "scaled" => DiagonalScale T card i t per C eDir rV hdrBound c_loc d_loc
  n R sz (w + 1) clock clockC m r k Rc pad budget

set_option hygiene false in
/-- The base bound of the run's local jobs. -/
local notation "baseLen" => diagonalBaseLength T (k + 1) Wd (Wd).size (clockRoot m) m
  (localPadded T (k + 1) Wd) (layout).qDir (w + 1) hdrBound

set_option hygiene false in
/-- The guess pins of the run's Cartier entry. -/
local notation "guesses" => (region).pinsGuess.length

/-- The run at the static region is prepared once its run bounds hold, its start registers fit
and `2 * H`, `a` and `colL` are bounded by `2 ^ (w + 1)`: the Cartier entry and the sorter fit the
word, the packed region fits its padding and the word, and every window record has its room. -/
private theorem region_fits {per C eDir hdrBound c_loc d_loc budget entryT : ℕ}
    (room : tally.Room (w + 1) budget) (hscale : scaled)
    (run : DiagonalRunBounds T i t extra per layout k Wd (w + 1) baseLen m.log2 entryT clock n)
    (hW : ∀ a, (N.width a).size ≤ (Wd).size)
    (hcheck : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hproc : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    (hhead : Fits (w + 1) (Cslib.Encoding.delimit (eDesc checker)).length)
    (hk : 0 < T.inputLanes r (k + 1))
    {regs : Fin rV → ℕ} {adv : AdviceList} {hfit : WriterFits rV (w + 1) n clock}
    (hVert : Fits (w + 1) (PairSweep.checkerVertexCount (augmentedGraphCircuit emit addr sel cmp
      family alu w n clock p ⟨0, regs⟩ adv dst hfit)))
    (hlen : adv.length = (layout).adviceLen)
    (hH : 2 * H < 2 ^ (w + 1)) (ha : a ≤ 2 ^ (w + 1)) (hL : colL < 2 ^ (w + 1))
    (hSpan : TorusEntryInput.span c Ie Me (Nat.clog 2 a) ≤ budget)
    (hRes : entryReservation guesses (sd guesses) (U guesses) (se (U guesses)) ≤ budget)
    (hreg : ∀ j, Fits (w + 1) (diagonalStartRegs (w + 1) a H colL layout (callerRegs layout) j)) :
    DiagonalPrepared T i t extra per rCartier emit addr sel cmp family alu p dst checker region
      w n clock R sz clockC m r k a H colL c Ie Me baseLen entryT sd se U := by
  have hf : Fits (w + 1) (4 * clock) := hscale.fits_four_mul_clock
  have hGuess : guesses ≤ budget :=
    (le_add_right (le_add_right (le_add_right (le_add_right (Nat.le_succ _))))).trans hRes
  -- Tier 3 starts by the clock, and twice the header budget is at most a quarter of it.
  have htier := run.tier
  have hticks := hscale.layout.time
  have hend : Fits (w + 1) ((layout).tier3Base + TorusEntryInput.span c Ie Me (Nat.clog 2 a) +
      entryReservation guesses (sd guesses) (U guesses) (se (U guesses))) := hf.of_le (by omega)
  have hal := (layout).adviceLen_le_cABase.trans (layout).cABase_le_tier3Base
  have hd : Nat.clog 2 ((layout).adviceLen + clock) - 1 ≤ w + 1 + 1 := (Nat.sub_le ..).trans
    (Nat.le.step ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hf.of_le (by omega)).le))
  have lit := hscale.diagonalLiterals
  have hrow : ∀ z ∈ row, Fits (w + 1 + 1) z := fun z hz => Nat.size_le.mp
    ((Nat.size_eq_bits_len z).symm.trans_le
      ((diagonalOrigStartRow_bits hreg z hz).trans (Nat.le_succ _)))
  have hmLit := lit.leaves.of_le (Nat.le_add_right ..)
  obtain ⟨hpl, hw, harg, hgate, hwin⟩ := diagonal_windows_fit (h := T.inputLanes r (k + 1))
    (low := m.log2 / 20) (clockC := clockC) (lt_of_lt_of_le (by decide) hscale.large) hmLit
    (pow_add 2 _ (m.log2 / 20) ▸ hscale.base.of_le (Nat.le_add_right ..)) hVert baseIn hlen row
    (diagonalOrigStartRow_length ..).le hrow _ hhead
    (hL.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have hl := (Nat.le_add_right (T.inputLanes r (k + 1)) _).trans hscale.profile.clockWidth
  have hbase := fun lam b => diagonal_base_bounds e scalar fixed rep checker innerProcessor Wd
    (Wd).size (clockRoot m) m (localPadded T (k + 1) Wd) (layout).qDir (m.log2 / 20) clockC
    (RowAdjacency.busWidth 115 (w + 1) 0 clockC) (w + 1) litTape hdrBound startRow hW
    (hl.trans Nat.lt_two_pow_self.le) hl ((Nat.le_add_left ..).trans hscale.profile.clockWidth)
    hscale.profile.busWidth (Nat.le_succ_of_le (Nat.size_le.mpr lit.largeClock))
    (Nat.le_succ_of_le (Nat.size_le.mpr hmLit)) hcheck hproc lam b
  have har := run.arenaEnd.of_le (Nat.le_add_right ..)
  have hcb := har.of_le ((Nat.le_add_right (layout).cBBase (layout).guardBits).trans
    ((layout).widthBase_le_tier3Base.trans (layout).tier3Base_le_arenaBase))
  have htally := room.fits (region) hcb
  rw [TallyData.install_diagonalStaticRegion] at htally
  have hadm := AdmissionAndDirectory.staticTables_fit T (i := i) (t := t) (extra := extra)
    le_rfl run.table
  obtain ⟨hlen', hfits⟩ := diagonalStaticRegion_fits e scalar fixed baseIn Wd rep checker
    innerProcessor (clockRoot m) m (localPadded T (k + 1) Wd)
    (RowAdjacency.busWidth 115 (w + 1) 0 clockC) startRow emit addr sel cmp family alu w n clock
    p 0 dst row R (w + 1) sz (m.log2 / 20) clockC litTape param axes B u S W Ie Me V seed circuit
    sd se U (baseB := baseLen) (fun _ b => hbase _ b)
    (diagonalStaticRegion_reserved_le (hTables := hscale.layout.tables) (hk := hk)
      (hQuarter := hscale.layout.quarter) (hHeader := hscale.layout.header) (hInit := by
        simp only [diagonalBaseInput, List.length_ofFn]
        exact regCount_le_totalRegs)
      (hStages := (length_iterationLayoutStages T r (k + 1) _ _).le)
      (hScalars := room.scalar_length _ _ _) (hField := room.table_length)
      (hSpan := hSpan) (hGuess := hGuess) (hPref := hpl) (hClog := hd) ..)
    hk lit.lanes.le har (by simpa only [diagonalBaseInput, diagonalStaticRegion,
      StaticRegionInput.installWindows, StaticRegionInput.installOrbits,
      StaticRegionInput.installEntry, diagonalLayout] using hend)
    ((Nat.le_add_right _ _).trans room.field_end)
    (((Nat.log2_le_self _).trans (hscale.size.trans (by omega))).trans_lt
      (fits_iff.mp hscale.space))
    ((AdmissionAndDirectory.source_fits T _ _ run.table).of_le (Nat.le_add_right ..))
    (hcb.of_le (room.one_lt.le.trans ((Nat.le_mul_of_pos_right _
      (Nat.mul_pos (hk.trans_le (T.le_outputBases _ _)) (Nat.two_pow_pos _))).trans
        (Nat.le_add_left ..))))
    hw (by simpa only [diagonalBaseInput, diagonalLayout] using hadm.1) hadm.2 htally harg hgate
  exact ⟨hreg, hH, ha, hL, hend, hlen', hfits, run, hd, hwin⟩

/-- **Preparing the diagonal verifier.** Let the scales of a run satisfy `DiagonalScale` with the
register count of the admission and a Cartier bank of `rCartier` registers, let the admission be
linear in the volume at the run (`DiagonalAdmissionAt` at the layout's `tier3Base`), and let
`100000 * (w + 2) ^ 4` times the advice term `(6 * n + 144) * adviceLen` be at most `clock / 16`.
Let the tally payload have the room `TallyData.Room` with allowance `budget`, and let the entry
clock `entryT` be at most `budget`; the run's entry clock is `entryT` plus the tally's time
allowance. Let the widths of the network `N` have at most the bits of the port width, let both
description headers have at most `hdrBound` bits, and let the checker graph of the program, run
with some advice of length `adviceLen`, have a vertex count that fits the word. Let `2 * H` and
`colL` fit the word and `a` be at most `2 ^ (w + 1)`, and let the bit frame and the scratch
reservation of the Cartier entry be at most `budget`. Then the run at the static region
`diagonalStaticRegion` of the base input `diagonalBaseInput` at `diagonalLayout` is
`DiagonalPrepared`, with the base bound `diagonalBaseLength` of the scales. -/
theorem diagonal_prepared {per C eDir hdrBound c_loc d_loc budget entryT : ℕ}
    (room : tally.Room (w + 1) budget) (hscale : scaled)
    (hadm : DiagonalAdmissionAt T i t C eDir (layout).tier3Base r k Wd)
    (hadv : 100000 * (w + 1 + 1) ^ 4 * ((6 * n + 144) * (layout).adviceLen) ≤ clock / 16)
    (htime : entryT ≤ budget) (hW : ∀ a, (N.width a).size ≤ (Wd).size)
    (hcheck : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
    (hproc : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
    {regs : Fin rV → ℕ} {adv : AdviceList} {hfit : WriterFits rV (w + 1) n clock}
    (hVert : Fits (w + 1) (PairSweep.checkerVertexCount (augmentedGraphCircuit emit addr sel cmp
      family alu w n clock p ⟨0, regs⟩ adv dst hfit)))
    (hlen : adv.length = (layout).adviceLen)
    (hH : 2 * H < 2 ^ (w + 1)) (ha : a ≤ 2 ^ (w + 1)) (hL : colL < 2 ^ (w + 1))
    (hSpan : TorusEntryInput.span c Ie Me (Nat.clog 2 a) ≤ budget)
    (hRes : entryReservation guesses (sd guesses) (U guesses) (se (U guesses)) ≤ budget) :
    DiagonalPrepared T i t extra per rCartier emit addr sel cmp family alu p dst checker region
      w n clock R sz clockC m r k a H colL c Ie Me baseLen (entryT + tally.extra) sd se U := by
  have run := diagonal_run_bounds v.positions.le hscale
    (by have := room.time; omega : entryT + tally.extra ≤ 2 * budget) topPtr graphAdvLen hadm hadv
  -- Column A bounds the header address, so the start registers fit.
  have hca := (run.arenaEnd.of_le (Nat.le_add_right ..)).of_le
    ((layout).cABase_le_tier3Base.trans (layout).tier3Base_le_arenaBase)
  have htop : Fits (w + 1) topPtr := hca.of_le ((Nat.le_add_right _ _).trans
    ((layout).topPtr_add_pad_le_adviceLen.trans (layout).adviceLen_le_cABase))
  have hreg := diagonalStartRegs_fits layout
    (LocalGuardTail.initialCaller_bounded (rAdm := AdmissionAndDirectory.regs T i t extra)
      (rCartier := rCartier) htop fun _ => fits_zero _).1 hca hH ha hL
  -- The checker header fits the input, and the tables have at least two input lanes.
  have hhead : Fits (w + 1) (Cslib.Encoding.delimit (eDesc checker)).length :=
    hscale.diagonalLiterals.input.of_le (((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_left _ two_pos)).trans (hscale.checker_fits hcheck))
  have hk : 0 < T.inputLanes r (k + 1) :=
    Nat.zero_lt_two.trans_le (T.inputLanes_two_le v.degrees_ne_nil r (k + 1) k.succ_pos)
  exact region_fits e scalar fixed rep checker innerProcessor tally startRow emit addr sel cmp
    family alu n clock p dst R sz topPtr pad graphAdvLen Rc param axes B u S W Ie Me V seed circuit
    sd se U room hscale run hW hcheck hproc hhead hk hVert hlen hH ha hL hSpan hRes hreg

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
