/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdmissionStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalPrepared
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardCoefficient
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalRead
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdmittedColumn

/-!
# The column queries of the diagonal verifier

The diagonal verifier runs `fixedDiagonalProgram` on the description of a store
(`diagonalStore`): the program, the words of a static region padded to `pad` words, the seed index
and the graph advice, followed by the target index. `diagonal_job_column` writes its completed
public certificate sum as the seed's weight plus, for every source and exponent, the count of
binary polynomial entry choices times a flat sum over the admitted draws of the claims and the
guard bits, for a static region whose bounds it takes as premises.

This file takes those bounds from the prepared run `DiagonalPrepared` at the verifier's own
region: `diagonalStaticRegion` of the base input `diagonalBaseInput` at the memory map
`diagonalLayout`, with the representative `widthRep` of each layout. The tally comes from a payload
that is valid for its branch family (`TallyData.Valid`), on the region that already holds it
(`TallyData.install_diagonalStaticRegion`). The flat sum of a source and an exponent is then the
local guard sum `localGuardFlatSum` of the selected summands at the run's scales, named
`diagonalQueryWeight`, and the count is the number `MatrixEntryChoices` of matrix entry choices
(`binaryPolynomialEntryChoicesEquiv`). The clock of the column is the run's clock
`DiagonalRunBounds.time`, with the tally's own time in place of its budget.

`diagonalQueryWeight` is also the right-hand side of
`freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale` at word width `w + 1`, a coded
exponent, program counter `0`, the same start row and the same numbering of the positions, so both
sides of the diagonal argument can use the same weight.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalQueryWeight`: the local guard sum
  of one source and one exponent at the scales of the diagonal verifier's run.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_column_queries`: the completed
  public certificate sum of the prepared run at a target is the seed's weight plus, over sources
  and exponents, the number of matrix entry choices times `diagonalQueryWeight`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent
open Turing.SignedReplay.PrivateBatch Turing.MultiTapeTM.Universal
open Cslib.WordRAM
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer (Segments)
open NativeBoundary CartierRow RecordWords CompressorClaims LocalGuardTail

variable {K D : Type} [CommSemiring K] [Nontrivial K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} {v : T.Valid} (e : D ≃ Fin (Fintype.card D)) {card : ℕ}
  (scalar : Fin card → K) {r k : ℕ}

set_option hygiene false in
/-- The padded butterfly level of the run's input network. -/
local notation "lvl" => paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
  (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)

variable {N : (lvl).Network K}

set_option hygiene false in
/-- The width-level plan of the input network. -/
local notation "plan" => T.widthIteration v r (k + 1) lvl N.width

variable {M : (idx : (plan).Index) → ((plan).final idx).Network K}
  (fixed : ∀ idx, ((plan).paths idx).MatchesGridWords T v N (M idx) ((plan).decoder.write idx))

/-- **The weight of one query of the diagonal verifier**: the local guard sum `localGuardFlatSum`
of the summands that `fixed` selects, at the scales of the verifier's run with word width `w + 1`.
The input network `N` has the widths of the port width `diagonalPortWidth T r k m (w + 1) clockC`
(`widths`), the program counter starts at `0`, the local jobs have the clocks `clockRoot m` and
`m` and the witness cap `localPadded`, the claims have `m.log2` digits, the positions are numbered
base by base with their lane bits read as a number, and the exponents of the query are the coded
exponent `codedExponent μ`. -/
@[expose] noncomputable def diagonalQueryWeight {w clockC m : ℕ}
    (widths : ∀ a, N.width a = paddedButterflyWidth (diagonalPortWidth T r k m (w + 1) clockC) a)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (n clock : ℕ) (p : List (Instruction .exact rV)) (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ (w + 1 + 1)) × Fin (2 ^ (w + 1)))) (dst : Fin 23)
    (checker innerProcessor : Desc) (R sz Rc : ℕ)
    (startRow : PublicWiring.Row 115 (RowAdjacency.busWidth 115 (w + 1) 0 clockC)) {colL : ℕ}
    (μ : Param (n * 2) sz n → Fin (colL + 1)) (eval : (Fin card → ℕ) → ℕ) (P_loc : Desc) : ℤ :=
  localGuardFlatSum T v e scalar fixed (fun idx => tapeFits_of_matchesWords e _
      (VertexIteration.MatchesAnnotatedWords.matchesWords T (fixed idx))
      fun a => (widths a).trans_le (paddedButterflyWidth_le _ a))
    emit addr sel cmp family alu w n clock p 0 origStartRow adviceV dst checker innerProcessor
    (clockRoot m) m (localPadded T (k + 1) (diagonalPortWidth T r k m (w + 1) clockC))
    (Nat.clog 2 (T.fieldGrowth ^ (k + 1) * (diagonalPortWidth T r k m (w + 1) clockC + 1) + 1))
    R (w + 1) sz (m.log2 / 20) clockC (RowAdjacency.busWidth 115 (w + 1) 0 clockC)
    (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves startRow (codedExponent μ) Rc m.log2
    (((Equiv.refl _).prodCongr (BitString.equivFin _)).trans finProdFinEquiv) eval P_loc

variable {i t : Params} {extra per rCartier : ℕ} (tally : TallyData card)
  {w clockC m : ℕ} (startRow : PublicWiring.Row 115 (RowAdjacency.busWidth 115 (w + 1) 0 clockC))

set_option hygiene false in
/-- The registers of the run: those of the admission and the Cartier bank. -/
local notation "rV" => LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier

variable (checker innerProcessor : Desc)
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  (n clock : ℕ) (p : List (Instruction .exact rV))
  (dst : Fin 23) (R sz pad graphAdvLen Rc : ℕ) {a H colL : ℕ}
  {κ : Type} [Field κ] [Finite κ] {p₀ bV c : ℕ}
  [Fact p₀.Prime] [CharP κ p₀] [Algebra (ZMod p₀) κ]
  (axes : Option (Param (n * 2) sz n) ≃ Fin c) (B : Module.Basis (Fin a) (ZMod p₀) κ)
  (u S W Ie Me : ℕ) (V : Module.Basis (Fin bV) (ZMod p₀) (EvaluationField κ p₀ ((p₀ ^ u - 1) * S)))
  (seed : Index (Param (n * 2) sz n) (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
  (sd se U : ℕ → ℕ)

set_option hygiene false in
/-- The port width of the run. -/
local notation "Wd" => diagonalPortWidth T r k m (w + 1) clockC

set_option hygiene false in
/-- The memory map of the run, with the program image of `p` below the static words. -/
local notation "layout" => diagonalLayout T (diagonalWordsPtr p) pad n sz graphAdvLen card r k Wd Rc

set_option hygiene false in
/-- The base input of the run. -/
local notation "baseIn" => diagonalBaseInput T tally i t extra r k Wd m.log2 layout

set_option hygiene false in
/-- The caller registers of the run. -/
local notation "callerRegs" =>
  (LocalGuardTail.initialCaller (AdmissionAndDirectory.regs T i t extra) rCartier
    (layout).topPtr fun _ => 0).regs

set_option hygiene false in
/-- The start registers of the run. -/
local notation "startRegs" => diagonalStartRegs (w + 1) a H colL layout callerRegs

set_option hygiene false in
/-- The start row of the run. -/
local notation "row" => diagonalOrigStartRow (w + 1) a H colL layout callerRegs

set_option hygiene false in
/-- The literal tape of the verifier's packed layout. -/
local notation "litTape" => (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves

set_option hygiene false in
/-- The static region of the run. -/
local notation "region" =>
  haveI := (T.widthIteration_selects v r (k + 1) lvl N.width).nonempty
  diagonalStaticRegion e scalar fixed baseIn Wd (widthRep T v lvl N.width) checker innerProcessor
    (clockRoot m) m (localPadded T (k + 1) Wd) (RowAdjacency.busWidth 115 (w + 1) 0 clockC)
    startRow emit addr sel cmp family alu w n clock p 0 dst row R (w + 1) sz (m.log2 / 20) clockC
    litTape (counterIndex (n * 2) sz n) axes B u S W Ie Me V seed circuit sd se U

set_option hygiene false in
/-- The diagonal scales of the run. -/
local notation "scaled" => DiagonalScale T card i t per C eDir rV hdrBound c_loc d_loc
  n R sz (w + 1) clock clockC m r k Rc pad budget

set_option hygiene false in
/-- The base bound of the run's local jobs. -/
local notation "baseLen" => diagonalBaseLength T (k + 1) Wd (Wd).size (clockRoot m) m
  (localPadded T (k + 1) Wd) (layout).qDir (w + 1) hdrBound

set_option hygiene false in
/-- The guess pins of the run's Cartier entry. -/
local notation "guesses" => (region).pinsGuess.length

set_option hygiene false in
/-- The static words of the run, padded to `pad` words. -/
local notation "words" => padWords (w + 1) pad (packStaticRegion region).rawWords ready.static

set_option hygiene false in
/-- The store of the run: the program, the padded static words, the seed and the graph advice
`eAdv` over the basis `B'`. -/
local notation "store" =>
  diagonalStore n R sz colL p words (counterIndex (n * 2) sz n) seed B' eAdv

variable {per C eDir hdrBound c_loc d_loc budget : ℕ}
  {prep : Code .exact (23 + ((14 + extra) + 2))} (generate : PrepProgram T i t extra per prep)
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
  (machine : Decides i t shrink T.degrees.tail) (power : 0 < T.grid.power)
  (decision : T.IterationDecision v r (k + 1) lvl N (plan).Index (plan).final M (plan).paths
    (plan).decoder)
  (widths : ∀ a, N.width a = paddedButterflyWidth Wd a)
  {branch : ∀ rA rC, TallyCode (totalRegs rA rC)} (valid : tally.Valid branch (w + 1))
  {code : Code .exact rCartier} {cfgReg cOut : Fin rCartier} {Tentry : ℕ → ℕ}
  (entry : FixedCartierEntry.{0, 0} code cfgReg cOut Tentry sd se U)
  (hscale : scaled)
  (hcheck : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
  (hproc : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
  (ready : DiagonalPrepared T i t extra per rCartier emit addr sel cmp family alu p dst checker
    region w n clock R sz clockC m r k a H colL c Ie Me baseLen
    (cartierEntryClock Tentry (TorusEntryInput.span c Ie Me (Nat.clog 2 a)) guesses +
      tally.extra) sd se U)
  (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) κ)
  (target : Index (Param (n * 2) sz n) (Fin a) H)
  (hCircuit : ∀ src (μ : Param (n * 2) sz n → Fin (colL + 1)) z guess,
    (rawTorusEntryOfIndices axes B u S H W V src target (fun l => l.elim 0 fun j => (μ j).val) z
      circuit guess).accepts = decide (guess < polynomialEntryThreshold B u S H g
        (fun l => ((l.elim 0 fun j => (μ j).val : ℕ) : ℤ)) src target z))
  (hI : 2 * H < 2 ^ Ie) (hM : colL < 2 ^ Me)
  {κ' : Type} [Field κ'] [Algebra (ZMod p₀) κ'] (B' : Module.Basis (Fin a) (ZMod p₀) κ')
  (eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) κ')
  (advice : Index (Param (n * 2) sz n) (Fin a) H →
    List (Fin (2 ^ (w + 1 + 1)) × Fin (2 ^ (w + 1))))
  (hAdvLen : ∀ src, (advice src).length = (layout).adviceLen)
  (hAdvAddrs : ∀ src, (advice src).map (·.1.val) = List.range (advice src).length)
  (hAdvVals : ∀ src, (advice src).map (·.2.val) =
    description store (counterIndex (n * 2) sz n) src)
  {hfit : WriterFits rV (w + 1) n clock}
  (hVert : ∀ src, Fits (w + 1) (PairSweep.checkerVertexCount (augmentedGraphCircuit emit addr sel
    cmp family alu w n clock p ⟨0, startRegs⟩ (advice src) dst hfit)))
  (P_loc : Desc)

set_option hygiene false in
/-- The start memory of the run at the target: the description of the store with the target
index. -/
local notation "mem0" =>
  fun (j : ℕ) => (description store (counterIndex (n * 2) sz n) target)[j]?.getD 0

/-- The column clock of the job column does not decrease when an allowance `x` moves from the
tally clock to the entry clock. -/
private theorem columnClock_tailClock_le {wc h digits K J guardBits adm gather issue : ℕ}
    {t₁ t₂ e x : ℕ} {P : DescriptionCopy.Append.Layout} (ht : t₁ ≤ t₂ + x) :
    NativeJobColumnSingleton.columnClock wc h P
        (tailClock digits K J guardBits adm gather issue t₁ e) ≤
      NativeJobColumnSingleton.columnClock wc h P
        (tailClock digits K J guardBits adm gather issue t₂ (e + x)) := by
  simp only [NativeJobColumnSingleton.columnClock, tailClock]
  omega

set_option hygiene false in
/-- The candidate summand of a guess tape: the decoding by the iteration bits. -/
local notation "cand" c:max => ((iterationBits T e T.fieldGrowth r (k + 1)
  (T.inputLanes r (k + 1)) Wd).symm c).val

set_option hygiene false in
/-- The admission bits of the run's guard draw `cB`. -/
local notation "admBits" cB:max => flatAdmitBits (guessBitCharge T T.fieldGrowth r (k + 1)
  (T.inputLanes r (k + 1)) Wd) (T.outputBases (k + 1) (T.inputLanes r (k + 1)))
    (2 ^ T.degrees.headD T.port) r (layout).qDir Rc cB

include generate machine power decision widths valid entry hscale hcheck hproc hCircuit hI hM
  hAdvLen hAdvAddrs hAdvVals hVert in
/-- **The job column at the prepared run.** `diagonal_job_column` at the static region `region` of
a run that `ready` prepares, for a specification `spec` of the tally branch on the region that runs
within the tally clock and its time allowance (`hTime`) and is ready on its words (`hReady`). -/
private theorem job_column {spec : TallyCode.Spec.{0} (branch (AdmissionAndDirectory.regs T i t
      extra) rCartier) (bankEntry (AdmissionAndDirectory.regs T i t extra) rCartier) (w + 1)
      (packStaticRegion region).tcfg.tallyCfgPtr (packStaticRegion region).tcfg.cABase card
      (packStaticRegion region).tcfg.J}
    (hTime : spec.time ≤ tallyClock card (layout).J + tally.extra)
    (hReady : ∀ mem, Block.HoldsList (packStaticRegion region).tcfg.tallyCfgPtr
      (packStaticRegion region).tallyCfg.words mem →
      Block.HoldsList (packStaticRegion region).tallyCfg.scalarsPtr (baseIn).scalars mem →
      Block.HoldsList (packStaticRegion region).tallyCfg.powPtr (baseIn).fieldTbl mem →
      spec.Ready mem)
    (hMemFit : ∀ j : ℕ, Fits (w + 1) (mem0 j)) :
    (∑ slots : Fin clock → Slot (w + 1),
      (verifyJobs (w + 1) (fixedDiagonalProgram T e (branch _ _) prep shrink code cfgReg cOut)
        clock slots ⟨0, startRegs⟩ mem0).elim 0
          (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n P_loc))) =
      (if target = seed then privateWeight n P_loc [] else 0) +
        ∑ pair : Index (Param (n * 2) sz n) (Fin a) H ×
            {μ : Fin (counterSpan (n * 2) sz n) → Fin (colL + 1) // InDegree μ},
          let μ := fun j => pair.2.val (counterIndex (n * 2) sz n j)
          Nat.card (BinaryPolynomialEntryChoices B u S H V g
              (fun l => ((l.elim 0 fun j => (μ j).val : ℕ) : ℤ)) pair.1 target) •
            ∑ cA : Fin (card * (packStaticRegion region).tcfg.J) →
                BitString (packStaticRegion region).tcfg.digits,
              ∑ cB : Fin (packStaticRegion region).tcfg.guardBits → BitString 1,
                if flatGuard (guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd)
                    (T.outputBases (k + 1) (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port)
                    r (layout).qDir Rc (fun c => ((plan).decoder.read (cand c)).isSome) cB then
                  spec.eval (totals (guessedClaims cA)) • privateWeight n P_loc
                    ((((plan).decoder.read (cand (admBits cB))).elim [] fun idx =>
                      orbitJobSegments e scalar fixed emit addr sel cmp family alu w n clock p 0
                        row (advice pair.1) dst (Cslib.Encoding.delimit (eDesc checker)).length R
                        (w + 1) sz (m.log2 / 20) clockC litTape (codedExponent μ)
                        ((plan).paths idx).layouts
                        (orbitLocalJobBase e scalar fixed (widthRep T v lvl N.width) checker
                          innerProcessor Wd (clockRoot m) m (localPadded T (k + 1) Wd)
                          (layout).qDir (m.log2 / 20) clockC
                          (RowAdjacency.busWidth 115 (w + 1) 0 clockC) (w + 1) litTape startRow
                          ((plan).paths idx).layouts)
                        (admBits cB) ((plan).final idx)
                        (flatDirectoryRec (guessBitCharge T T.fieldGrowth r (k + 1)
                          (T.inputLanes r (k + 1)) Wd) (T.outputBases (k + 1)
                            (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port) r (layout).qDir
                          Rc cB) (guessedClaims cA)).map Segments.bits)
                else 0 := by
  have hStage : Nat.clog 2 (Wd + 1) + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) + 2 ≤ w + 1 :=
    (fun a b c d (h : a + b + c + 2 ≤ d) => show b + c + 2 ≤ d by omega) _ _ _ _
      hscale.directory.stage
  have lit := hscale.diagonalLiterals
  have hlanes : T.inputLanes r (k + 1) ≤ w + 1 + 1 :=
    (Nat.le_add_right ..).trans hscale.profile.clockWidth
  have := (T.widthIteration_selects v r (k + 1) lvl N.width).nonempty
  exact diagonal_job_column T v e baseIn scalar Wd fixed (widthRep T v lvl N.width) checker
    innerProcessor (clockRoot m) m (localPadded T (k + 1) Wd)
    (RowAdjacency.busWidth 115 (w + 1) 0 clockC) startRow emit addr sel cmp family alu w n clock p
    ⟨0, startRegs⟩ dst row R (w + 1) sz (m.log2 / 20) clockC litTape (counterIndex (n * 2) sz n)
    axes B u S W Ie Me V seed circuit sd se U (generate := generate) (machine := machine)
    (power := power) (widths := widths) (decision := decision)
    (width := (Nat.le_add_right _ 2).trans hStage) (hSeedFit := seed_fits hStage)
    (grid := ready.run.grid) (writer := ready.run.writer) (table := ready.run.table)
    (hInit := by dsimp only [diagonalBaseInput]; exact List.prefix_refl _)
    (hStages := by dsimp only [diagonalBaseInput]; rfl)
    (configuration := le_rfl) (hFitStages := ready.run.stages)
    (hFitTot := hscale.directory.arcs) (advice := advice) (hAdvLen := hAdvLen)
    (hAdvAddrs := hAdvAddrs) (hparam := fun _ => rfl) (hfitW := hfit) (hVert := hVert)
    (hmLit := le_rfl) (hn := lt_of_lt_of_le (by decide) hscale.large)
    (hRows := pow_add 2 _ (m.log2 / 20) ▸ hscale.base.of_le (Nat.le_add_right ..))
    (hLit := lit.leaves) (hQEnd := lit.leaves.of_le (Nat.le_add_right _ _))
    (hBase := fun idx b => diagonal_base_bounds e scalar fixed _ checker innerProcessor Wd
      (Wd).size (clockRoot m) m (localPadded T (k + 1) Wd) (layout).qDir (m.log2 / 20) clockC
      (RowAdjacency.busWidth 115 (w + 1) 0 clockC) (w + 1) litTape hdrBound startRow
      (fun a => Nat.size_le_size ((widths a).trans_le (paddedButterflyWidth_le _ a)))
      (hlanes.trans Nat.lt_two_pow_self.le) hlanes
      ((Nat.le_add_left ..).trans hscale.profile.clockWidth) hscale.profile.busWidth
      (Nat.le_succ_of_le (Nat.size_le.mpr lit.largeClock))
      (Nat.le_succ_of_le (Nat.size_le.mpr (lit.leaves.of_le (Nat.le_add_right ..))))
      hcheck hproc ((plan).paths idx).layouts b)
    (hLanes := hlanes) (hwin := fun src μ ℓ _ => ready.windows (advice src) (hAdvLen src) μ ℓ)
    (hJob := hscale.jobs.budget.1) (hArena := ready.run.arenaEnd)
    (hWindows := fun src μ idx => by
      have h := diagonal_orbit_windows_le_budget scalar fixed emit addr sel cmp family alu w n
        clock p 0 row (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R (w + 1)
        sz (m.log2 / 20) clockC litTape (codedExponent μ) idx
        (d := Nat.clog 2 ((advice src).length + clock) - 1)
        (Nat.le_mul_of_pos_left _ (by positivity)) (by have := lit.time; omega) hscale.registers
        (by rw [hAdvLen src]; exact ready.width) le_rfl
        fun ℓ => (ready.windows (advice src) (hAdvLen src) μ ℓ).toDiagonalWindowSizes
      rwa [hAdvLen src] at h)
    (hWinCap := le_rfl) (hLaneCap := le_rfl)
    (hTotals := hscale.directory.totals.of_le (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
    (spec := spec) (hReady := hReady) (entry := entry) (g := g) (target := target)
    (hI := hI) (hM := hM) (hCircuit := hCircuit) (hSpace := ready.cartierEnd)
    (hH := ready.index) (ha := ready.dimension) (hL := ready.exponent)
    (weight := privateWeight n P_loc) (hPointer := valid.1 _ rCartier)
    (B' := B') (eAdv := eAdv) (hTop := rfl) (hRawLen := ready.rawLength)
    (hRawFit := ready.static) (steps := clock) hAdvVals hMemFit
    ((columnClock_tailClock_le hTime).trans ready.run.time)

include generate machine power decision widths valid entry hscale hcheck hproc hCircuit hI hM
  hAdvLen hAdvAddrs hAdvVals hVert in
/-- **The column queries of the diagonal verifier.** Let the scales of a run satisfy
`DiagonalScale`, and let `ready` prepare the run at its static region `region` (`DiagonalPrepared`)
with the base bound `diagonalBaseLength` of the scales and the entry clock `cartierEntryClock`
of the Cartier entry plus the tally's time allowance. Let the tally payload be valid for the
branch family `branch` (`valid`), let the decision tables be prepared and decided (`generate`,
`machine`), let the grid have a positive power, let the Cartier entry be fixed (`entry`), and let
the selection `fixed` of the summands of the plan of an input network `N` with the widths of the
port width (`widths`) be the one its decoder decides (`decision`). Let both description headers
have at most `hdrBound` bits, and let `2 * H` and `colL` fit the entry's index and exponent
widths `Ie` and `Me`. Let the entry circuit
accept a guess exactly below the entry threshold of `g` at the target (`hCircuit`). Let the advice
of every source have the layout's length, list its addresses in order and hold the description of
the store `diagonalStore` of the program `p` with that source (`hAdvLen`, `hAdvAddrs`,
`hAdvVals`), and let the vertex count of its checker graph fit the word (`hVert`).

Then the completed public certificate sum of `fixedDiagonalProgram`, run for `clock` steps from
the start registers `diagonalStartRegs` and the description of the store with the target, with
each accepted job list weighted by `privateWeight n P_loc`, is `privateWeight n P_loc []` when the
target is the seed, plus, over every source and exponent `μ` of degree at most `colL`, the number
of matrix entry choices of the product `∏ l, g l` at the exponent `μ` times `diagonalQueryWeight`
at the source's advice and `μ`. -/
theorem diagonal_column_queries :
    (∑ slots : Fin clock → Slot (w + 1),
      (verifyJobs (w + 1) (fixedDiagonalProgram T e (branch _ _) prep shrink code cfgReg cOut)
        clock slots ⟨0, startRegs⟩ mem0).elim 0
          (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n P_loc))) =
      (if target = seed then privateWeight n P_loc [] else 0) +
        ∑ pair : Index (Param (n * 2) sz n) (Fin a) H ×
            {μ : Fin (counterSpan (n * 2) sz n) → Fin (colL + 1) // InDegree μ},
          let μ := fun j => pair.2.val (counterIndex (n * 2) sz n j)
          (Nat.card (MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l))
            (ambientExponent μ) pair.1 target) : ℤ) *
            diagonalQueryWeight e scalar fixed widths emit addr sel cmp family alu n clock p row
              (advice pair.1) dst checker innerProcessor R sz Rc startRow μ tally.eval P_loc := by
  have := (T.widthIteration_selects v r (k + 1) lvl N.width).nonempty
  have hMemFit (j : ℕ) : Fits (w + 1) (mem0 j) := by
    dsimp only
    rw [← hAdvVals target, List.getElem?_map]
    cases (advice target)[j]? with
    | none => exact Nat.two_pow_pos _
    | some x => exact x.2.isLt
  -- The tally runs on the region, which already holds its payload.
  have hT3 : Fits (w + 1) (layout).tier3Base :=
    (ready.run.arenaEnd.of_le (Nat.le_add_right ..)).of_le (layout).tier3Base_le_arenaBase
  have hValid := valid.2 (AdmissionAndDirectory.regs T i t extra) rCartier (region)
  dsimp only at hValid
  rw [show tally.install (region) = region from TallyData.install_diagonalStaticRegion ..]
    at hValid
  obtain ⟨spec, hEval, hTime, hReady⟩ :=
    hValid ((hT3.of_le (layout).widthBase_le_tier3Base).of_le (Nat.le_add_right _ _))
      ((hT3.of_le (layout).cABase_le_tier3Base).of_le (((Nat.add_le_add_left ready.rawLength
        _).trans (layout).topPtr_add_pad_le_adviceLen).trans (layout).adviceLen_le_cABase))
  refine (job_column e scalar fixed tally startRow checker innerProcessor emit addr sel cmp family
    alu n clock p dst R sz pad graphAdvLen Rc axes B u S W Ie Me V seed circuit sd se U generate
    machine power decision widths valid entry hscale hcheck hproc ready g target hCircuit hI hM B'
    eAdv advice hAdvLen hAdvAddrs hAdvVals hVert P_loc hTime hReady hMemFit).trans ?_
  unfold diagonalQueryWeight localGuardFlatSum flatGuardSum
  rw [← hEval]
  -- The two counts agree, and so do the jobs of every admitted draw.
  simp only [nsmul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun pair _ => ?_)
  refine congrArg₂ (· * ·) (congrArg _ ?_) (Finset.sum_congr rfl fun cA _ =>
    Finset.sum_congr rfl fun cB _ => ite_congr rfl (fun h => ?_) fun _ => rfl)
  · exact (congrArg (fun μ => Nat.card (BinaryPolynomialEntryChoices B u S H V g μ pair.1 target))
      (funext (intCast_indexExponent fun j => pair.2.val (counterIndex (n * 2) sz n j)))).trans
      (Nat.card_congr (binaryPolynomialEntryChoicesEquiv B u S H V g _ _ _)).symm
  -- The same decoder determines admission, the layout number and every job.
  obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp h.1
  have hidx' : (plan).decoder.read (cand (admBits cB)) = some idx := hidx
  simp only [hidx', hidx, Option.elim_some, orbitJobSegments, List.map_ofFn,
    Function.comp_def, localJobSegments_bits]
  rfl

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
