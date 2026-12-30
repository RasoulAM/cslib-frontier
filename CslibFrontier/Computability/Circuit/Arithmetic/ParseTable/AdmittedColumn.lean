/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdmittedBranch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalPrologueReads
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalSegmentBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.InstalledStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardTailBranch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalRead
import CslibFrontier.Probability.PMF.Bool

/-!
# The job column of the diagonal verifier

`LocalGuardTail.completed_local_guard_job_column` turns the local guard tail into a completed job
column, given its premise `hSuffix`: after each valid guess and copy, memory holds the tail and
admission headers, and for every draw of the claims `cA` and the guard bits `cB`, the admission,
the gather and the Cartier entry test behave as `branch_weight` asks. This file proves `hSuffix`
for the static region `region` of the diagonal verifier (`diagonalStaticRegion`): the input `inp`
with the orbit tables of the selected summands, the window header and the Cartier entry
(`StaticRegionInput.installEntry`).

The admission and the gather come from `exec_admittedBranch`, the Cartier entry test from
`StaticRegionInput.exec_installEntry`, and the issue clock and the job lengths of the gathered
segments `orbitJobSegments` from `diagonal_segment_bounds`. The memory before the draws comes from
the guess and copy prologue (`verifier_prep_reads`). The windows and orbits of `region` are those
of the input that `exec_admittedBranch` installs them on, by `dsimp`.

With `hSuffix` in hand, `LocalGuardTail.completed_local_guard_job_column` gives the completed
public certificate sum of the verifier's program `fixedDiagonalProgram`, run from the start
registers `diagonalStartRegs` of the caller `LocalGuardTail.initialCaller`, from the description
of the diagonal store `diagonalStore` that holds the padded static region. Its other premises
come from the memory map `DiagonalLayout`, the bounds of the static region, the arena fit and
the reads of the store, except for the tally's pointer register and the clock.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exec_admittedColumn`: the premise `hSuffix`
  of `LocalGuardTail.completed_local_guard_job_column` for the diagonal verifier, with the entry
  law of mass `card / 2 ^ Rent` for the count `card` of binary polynomial entry choices.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_job_column`: the completed public
  certificate sum of `fixedDiagonalProgram` is the singleton's weight plus, for each valid decoded
  pair, its count `card` times the sum over the admitted draws of the tally's value times the
  weight of the issued jobs.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Probability CartierRow
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords
open Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary (description diagonalStore Prepared)
open CompressorClaims LocalGuardTail

universe u

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (T : BlockTables K D)
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) (inp : StaticRegionInput)
  (scalar : Fin inp.Kcard → K) {r k : ℕ} (Wd : ℕ)
  {N : (paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
    (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)).Network K}
  {I : Type} [Nonempty I]
  {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port) r}
  {M : (idx : I) → (F idx).Network K}
  {paths : (idx : I) → VertexIteration T r (k + 1) (paddedButterflyLevel
    (T.inputLanes_two_le v.degrees_ne_nil r (k + 1) (Nat.zero_lt_succ k))
    (2 ^ T.degrees.headD T.port)) (F idx)}
  {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
  (fixed : ∀ idx, (paths idx).MatchesGridWords T v N (M idx) (decoder.write idx))
  (rep : List (List Bool) → I) (checker innerProcessor : Desc) (root clockBits padded kBus : ℕ)
  (startRow : PublicWiring.Row 115 kBus)
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (wV n tV : ℕ) (p : List (Instruction .exact rV)) (st : Registers rV) (dst : Fin 23)
  (origStartRow : List ℕ) (R wc sz low clock mLit : ℕ)
  {κ : Type u} [Field κ] [Finite κ] {p₀ a bV c H : ℕ} [Fact p₀.Prime] [CharP κ p₀]
  [Algebra (ZMod p₀) κ]
  (param : Param (n * 2) sz n ≃ Fin inp.h) (axes : Option (Param (n * 2) sz n) ≃ Fin c)
  (B : Module.Basis (Fin a) (ZMod p₀) κ) (u S W Ie Me : ℕ)
  (V : Module.Basis (Fin bV) (ZMod p₀) (EvaluationField κ p₀ ((p₀ ^ u - 1) * S)))
  (seed : Index (Param (n * 2) sz n) (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)
  (sd se U : ℕ → ℕ)

set_option hygiene false in
/-- The bases of the local jobs at a layout number: `orbitLocalJobBase` at the layout bits of the
summand `layoutIndex paths lam`. -/
local notation "bases" => fun lam b => orbitLocalJobBase e scalar fixed rep checker innerProcessor
  Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow
  (VertexIteration.layouts (paths (layoutIndex paths lam))) b

set_option hygiene false in
/-- A static input with the orbit tables and the window header. -/
local notation "windowed" x:max =>
  StaticRegionInput.installWindows emit addr sel cmp family alu wV n tV p (Registers.pc st) dst
    (StaticRegionInput.installOrbits e scalar fixed x Wd bases) origStartRow
    (List.length (Cslib.Encoding.delimit (eDesc checker))) R wc sz (T.inputLanes r (k + 1)) low
    clock mLit

set_option hygiene false in
/-- The static region of the column: `windowed inp` with the Cartier entry. -/
local notation "region" =>
  diagonalStaticRegion e scalar fixed inp Wd rep checker innerProcessor root clockBits padded kBus
    startRow emit addr sel cmp family alu wV n tV p (Registers.pc st) dst origStartRow R wc sz low
    clock mLit param axes B u S W Ie Me V seed circuit sd se U

set_option hygiene false in
/-- The padded butterfly level of the iteration. -/
local notation "lvl" => paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
  (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)

variable {iP tP : Params} {extra per : ℕ}
    {prep : Code .exact (23 + ((14 + extra) + 2))} (generate : PrepProgram T iP tP extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size iP tP js)}
    (machine : Decides iP tP shrink T.degrees.tail) (power : 0 < T.grid.power)
    (widths : ∀ a, N.width a = paddedButterflyWidth Wd a)
    (decision : T.IterationDecision v r (k + 1) lvl N I F M paths decoder) {w : ℕ}
    (width : Nat.clog 2 (Wd + 1) + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) ≤ w)
    (hSeedFit : Fits w ((Wd + 2) * (T.fieldGrowth + 1) ^ (k + 1)))
    (grid : ∀ z, Fits w (T.grid.shape z).bound)
    (writer : Fits w (writerCapacity T iP tP (stateAt T iP tP inp.srcAddr r (k + 1) Wd)))
    (table : Fits w (tableBound T r (stateAt T iP tP inp.srcAddr r (k + 1) Wd).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T iP tP inp.srcAddr r (k + 1) Wd).cursor
      (stateAt T iP tP inp.srcAddr r (k + 1) Wd).raw))
    (hInit : List.ofFn (programInitial T iP tP extra (region).tier3Base inp.srcAddr r k Wd
      (fun _ => 0)).regs <+: inp.initTab)
    (hStages : inp.stages = iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
      (stateAt T iP tP inp.srcAddr r (k + 1) Wd).cursor)
    (configuration : (region).tier3Base + 28 * (k + 1) ≤ inp.srcAddr)
    (hFitStages :
      let s := stateAt T iP tP inp.srcAddr r (k + 1) Wd
      let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor
      ∀ m : Fin stages.length, Fits w ((stages[m.val]'m.isLt).2 *
        (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2)))
    (hFitTot : Fits w ((region).E * 2 ^ inp.qDir))
    {rD dw colL : ℕ} (store : NativeBoundary.Stored rD dw)
    (hStore : store.serialize.length = inp.storeLen) {mem0 : ℕ → ℕ}
    (hStatic : Block.HoldsList inp.topPtr (packStaticRegion region).rawWords mem0)
    (hRawEnd : inp.topPtr + (packStaticRegion region).rawWords.length ≤ inp.adviceLen)
    (hMemFit : ∀ q, Fits w (mem0 q))
    (advice : Index (Param (n * 2) sz n) (Fin a) H →
      List (Fin (2 ^ ((wV + 1) + 1)) × Fin (2 ^ (wV + 1))))
    (hAdvLen : ∀ src, (advice src).length = inp.adviceLen)
    (hAdvAddrs : ∀ src, (advice src).map (·.1.val) = List.range (advice src).length)
    (hAdvVals : ∀ src, (advice src).map (·.2.val) =
      description store param src)
    (hparam : ∀ t, (param t : ℕ) = counterIndex (n * 2) sz n t)
    (hfitW : WriterFits rV (wV + 1) n tV)
    (hVert : ∀ src, Fits w (PairSweep.checkerVertexCount
      (augmentedGraphCircuit emit addr sel cmp family alu wV n tV p st (advice src) dst hfitW)))
    (hmLit : mLit ≤ R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n) (hn : 0 < n)
    (hRows : Fits w (2 ^ (T.inputLanes r (k + 1) + low))) (hLit : Fits w (mLit + 7))
    (hQEnd : Fits w (R * (2 * n - 1) * 6 + R * n + counterSpan (n * 2) sz n))
    {baseMax windows d pref : ℕ}
    (hBase : ∀ idx b, (eLocalJobBase (orbitLocalJobBase e scalar fixed rep checker innerProcessor
      Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow (paths idx).layouts
        b)).length ≤ baseMax)
    (hLanes : T.inputLanes r (k + 1) ≤ wc + 1)
    (hwin : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)), ∀ ℓ < 2 ^ T.inputLanes r (k + 1),
      DiagonalWindowRoom rV wc low (freeWindowForLane emit addr sel cmp family alu wV n tV p st.pc
        dst origStartRow (advice src) (Cslib.Encoding.delimit (eDesc checker)).length R wc sz
        (T.inputLanes r (k + 1)) low clock mLit (codedExponent m) ℓ))
    (hJob : diagonalJobLength T (k + 1) Wd baseMax rV wc low inp.Kcard inp.digits inp.qDir ≤
      n.sqrt)
    (hWindows : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) idx,
      ∑ x, ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
        origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low
        clock mLit (codedExponent m) (paths idx).layouts x).windowParams.map
          (diagonalWindowCost d pref)).sum ≤ windows)
    (hArena : Fits w ((region).arenaBase + diagonalArenaBudget
      (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
      (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ T.degrees.headD T.port * 2 ^ r)
      inp.qDir inp.Rc (diagonalSegmentOverhead baseMax wc inp.Kcard inp.digits
        (unionLengthBound T T.fieldGrowth (k + 1) Wd)) windows))
    (hWinCap : n ≤ inp.winCap) (hLaneCap : n ≤ inp.laneCap) {gatherT : ℕ}
    (hGather : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) idx
      (dir : DirectoryTape.Rec (T.outputBases (k + 1) (T.inputLanes r (k + 1)))
        (2 ^ T.degrees.headD T.port) r inp.qDir inp.Rc),
      DirectoryTape.PubOK dir →
      LocalDirectoryGather.totalTicks (packStaticRegion region).gcfg
        (packStaticRegion region).wcfg (region).prefBits.length
        ((packStaticRegion region).baseEntries (paths idx).layoutNumber)
        ((region).halos (paths idx).layoutNumber) ((region).recvs (paths idx).layoutNumber)
        (fun b s => (orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
          origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz
          low clock mLit (codedExponent m) (paths idx).layouts (b, s)).windowParams)
        (fun q => if h : q < (region).E then DirectoryTape.width dir
          ((arcNumber (T.outputBases (k + 1) (T.inputLanes r (k + 1))) _ r).symm ⟨q, h⟩)
          else 0) ≤ gatherT)
    (hTotals : Fits w ((region).J * (2 ^ inp.digits - 1)))
    {rCartier : ℕ} {tally : TallyCode (totalRegs (AdmissionAndDirectory.regs T iP tP extra)
      rCartier)}
    (spec : TallyCode.Spec.{u} tally (bankEntry (AdmissionAndDirectory.regs T iP tP extra) rCartier)
      w (packStaticRegion region).tcfg.tallyCfgPtr (packStaticRegion region).tcfg.cABase inp.Kcard
      (packStaticRegion region).tcfg.J)
    (hReady : ∀ mem, Block.HoldsList (packStaticRegion region).tcfg.tallyCfgPtr
      (packStaticRegion region).tallyCfg.words mem →
      Block.HoldsList (packStaticRegion region).tallyCfg.scalarsPtr inp.scalars mem →
      Block.HoldsList (packStaticRegion region).tallyCfg.powPtr inp.fieldTbl mem → spec.Ready mem)
    {code : Code .exact rCartier} {cfgReg cOut : Fin rCartier} {Tentry : ℕ → ℕ}
    (entry : FixedCartierEntry.{0, u} code cfgReg cOut Tentry sd se U)
    (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) κ)
    (target : Index (Param (n * 2) sz n) (Fin a) H)
    (hI : 2 * H < 2 ^ Ie) (hM : colL < 2 ^ Me)
    (hCircuit : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) z guess,
      (rawTorusEntryOfIndices axes B u S H W V src target (fun l => l.elim 0 fun t => (m t).val) z
        circuit guess).accepts = decide (guess < polynomialEntryThreshold B u S H g
          (fun l => ((l.elim 0 fun t => (m t).val : ℕ) : ℤ)) src target z))
    (hSpace : Fits w ((region).tier3Base + TorusEntryInput.span c Ie Me (Nat.clog 2 a) +
      entryReservation (region).pinsGuess.length (sd (region).pinsGuess.length)
        (U (region).pinsGuess.length) (se (U (region).pinsGuess.length))))
    (hH : 2 * H < 2 ^ w) (ha : a ≤ 2 ^ w) (hL : colL < 2 ^ w)

/-- A memory that agrees below `wB` with `ymem` after installing two blocks of strings, the first
from `a` on and the second from `b` on, agrees with `ymem` below `a`. -/
private theorem agree_of_install_install {ymem mem : ℕ → ℕ} {a b wB m₁ m₂ k₁ k₂ : ℕ}
    {cA : Fin m₁ → BitString k₁} {cB : Fin m₂ → BitString k₂} (hab : a ≤ b) (hbw : b ≤ wB)
    (hAg : ∀ q < wB, mem q = PackedWords.install (PackedWords.install ymem a cA) b cB q) :
    ∀ q < a, mem q = ymem q := fun q hq =>
  (hAg q ((hq.trans_le hab).trans_le hbw)).trans
    ((PackedWords.install_outside _ _ _ (Or.inl (hq.trans_le hab))).trans
      (PackedWords.install_outside _ _ _ (Or.inl hq)))

include hTotals hReady in
/-- **The frame of the column's gather.** Let `mem4` agree below the arc widths with `ymem` after
the draws of the claims `cA` and the guard bits `cB`, and let every memory that agrees with `ymem`
below column A read the static region. Then `mem4` holds the guard tail header from word `7` on,
the tally is ready on it, the totals of the claims fit `w` bits, the columns of `cA` sum as after
the draws, and the Cartier entry on `mem4` has any law `law` with the true mass `X` of its law on
`ymem`. -/
private theorem column_gather_frame {ymem mem4 : ℕ → ℕ}
    (cA : Fin (inp.Kcard * (packStaticRegion region).tcfg.J) →
      BitString (packStaticRegion region).tcfg.digits)
    (cB : Fin (packStaticRegion region).tcfg.guardBits → BitString 1)
    (hRead : ∀ {mem : ℕ → ℕ}, (∀ q < inp.cABase, mem q = ymem q) →
      StaticRegionRead (region) mem)
    (hAg : ∀ q < (region).widthBase, mem4 q = PackedWords.install (PackedWords.install ymem
      (packStaticRegion region).tcfg.cABase cA) (packStaticRegion region).tcfg.cBBase cB q)
    {T' R' : ℕ} {X : ENNReal} (law : PMF Bool) (hLaw : law true = X)
    (hCartier : ∀ x : Data rCartier, (∀ q < inp.cABase, x.mem q = ymem q) →
      x.regs cfgReg = (packStaticRegion region).tcfg.cartierCfgPtr → (∀ q, Fits w (x.mem q)) →
      ∃ law' : PMF Bool, ExecRandLaw w code x (fun _ => True) T' R'
          (fun v => decide (v.regs cOut = 1)) law' ∧
        AtDepth R' (codeComp w code x) ∧ law' true = X) :
    let pk := packStaticRegion region
    let memAB := PackedWords.install (PackedWords.install ymem pk.tcfg.cABase cA) pk.tcfg.cBBase cB
    Block.HoldsList (inp.topPtr + 7) (pk.tcfg.words.drop 7) mem4 ∧ spec.Ready mem4 ∧
      (∀ i : Fin inp.Kcard, Fits w (totals (guessedClaims cA) i)) ∧
      (∀ i : Fin inp.Kcard, ∑ j : Fin pk.tcfg.J, mem4 (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val) =
        ∑ j : Fin pk.tcfg.J, memAB (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val)) ∧
      ∀ x : Data rCartier, x.mem = mem4 → x.regs cfgReg = pk.tcfg.cartierCfgPtr →
        (∀ q, Fits w (x.mem q)) →
        ExecRandLaw w code x (fun _ => True) T' R' (fun v => decide (v.regs cOut = 1)) law ∧
          AtDepth R' (codeComp w code x) ∧ law true = X := by
  intro pk memAB
  have hBelow := agree_of_install_install (Nat.le_add_right _ _) (Nat.le_add_right _ _) hAg
  have hRead4 := hRead hBelow
  refine ⟨fun i => (congrArg mem4 (Nat.add_assoc ..)).trans <| (hRead4.tcfgMem.get _ <| by
      simpa only [List.length_drop, Nat.lt_sub_iff_add_lt'] using i.isLt).trans
        (List.getElem_drop ..).symm,
    hReady _ hRead4.tallyCfgMem hRead4.scalarsMem hRead4.fieldTblMem,
    fun i => hTotals.of_le <|
      (Finset.sum_le_card_nsmul Finset.univ (fun j => (guessedClaims cA j i).val) _
        fun j _ => Nat.le_sub_one_of_lt (guessedClaims cA j i).isLt).trans (by
          rw [smul_eq_mul, Finset.card_univ, Fintype.card_fin]
          exact le_rfl),
    fun i => Finset.sum_congr rfl fun j _ => ?_,
    fun x hxMem hxCfg hxFit => ?_⟩
  · have hij : i.val * (region).J + j.val < inp.Kcard * (region).J := by
      rw [Nat.mul_comm i.val]
      exact Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt
    exact Nat.add_assoc inp.cABase _ _ ▸
      hAg _ ((Nat.add_lt_add_left hij inp.cABase).trans_le (Nat.le_add_right _ _))
  · obtain ⟨law', hLaw', hDepth, hMass⟩ := hCartier x (hxMem.symm ▸ hBelow) hxCfg hxFit
    exact ⟨hLaw'.congr_law (Cslib.Probability.PMF.ext_bool (hMass.trans hLaw.symm)), hDepth,
      hLaw⟩

include generate machine power widths decision width hSeedFit grid writer table hInit hStages
  configuration hFitStages hFitTot hAdvLen hAdvAddrs hVert hmLit hn hRows hLit hQEnd hBase
  hLanes hwin hJob hWindows hArena hWinCap hLaneCap hGather hTotals hReady in
open StaticRegionInput in
/-- **The admitted branch of the column.** Let `ymem` hold the static region `region` of the
column, the description words of the guessed source `src` at `dest` and its exponents `m` at
`mBase`, and let the Cartier entry have the true mass `X` on every memory that agrees with `ymem`
below column A. Then, after the draws of the claims `cA` and the guard bits `cB`, the admission
accepts exactly when the flat guard holds and returns the layout number of the accepted summand,
and the gather of an accepted summand stores its segments `orbitJobSegments` within `gatherT`
steps, with the issue clock and the job lengths that `diagonal_segment_bounds` bounds. The gather
leaves the guard tail header from word `7` on, the tally ready, the column sums of `cA`, and the
Cartier entry with the law `law`. -/
private theorem exec_admittedColumnBranch {ymem : ℕ → ℕ}
    (src : Index (Param (n * 2) sz n) (Fin a) H)
    (m : Param (n * 2) sz n → Fin (colL + 1))
    (hRaw : ∀ {mem : ℕ → ℕ}, (∀ q < inp.cABase, mem q = ymem q) →
      Block.HoldsList inp.topPtr (packStaticRegion region).rawWords mem)
    (hEnd : inp.topPtr + (packStaticRegion region).rawWords.length ≤ inp.cABase)
    (hFit : ∀ q, Fits w (ymem q)) (hDig : inp.digits ≤ w)
    (hQuery : Block.HoldsList inp.mBase
      (List.ofFn fun j => codedExponent m ((counterIndex (n * 2) sz n).symm j)) ymem)
    (hVals : Block.HoldsList inp.dest ((advice src).map (·.2.val)) ymem)
    {T' R' : ℕ} {X : ENNReal} (law : PMF Bool) (hLaw : law true = X)
    (hCartier : ∀ x : Data rCartier, (∀ q < inp.cABase, x.mem q = ymem q) →
      x.regs cfgReg = (packStaticRegion region).tcfg.cartierCfgPtr → (∀ q, Fits w (x.mem q)) →
      ∃ law' : PMF Bool, ExecRandLaw w code x (fun _ => True) T' R'
          (fun v => decide (v.regs cOut = 1)) law' ∧
        AtDepth R' (codeComp w code x) ∧ law' true = X)
    (cA : Fin (inp.Kcard * (packStaticRegion region).tcfg.J) →
      BitString (packStaticRegion region).tcfg.digits)
    (cB : Fin (packStaticRegion region).tcfg.guardBits → BitString 1) :
    let pk := packStaticRegion region
    let G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let deg := 2 ^ T.degrees.headD T.port
    let cand (c : BitString G) := ((iterationBits T e T.fieldGrowth r (k + 1)
      (T.inputLanes r (k + 1)) Wd).symm c).val
    let rAdm := AdmissionAndDirectory.regs T iP tP extra
    let admit := flatGuard G outB deg r inp.qDir inp.Rc fun c => (decoder.read (cand c)).isSome
    let idx? := decoder.read (cand (flatAdmitBits G outB deg r inp.qDir inp.Rc cB))
    let lamIdx : ℕ := idx?.elim 0 fun idx => (paths idx).layoutNumber.val
    let segs : List Segments := idx?.elim [] fun idx =>
      orbitJobSegments e scalar fixed emit addr sel cmp family alu wV n tV p st.pc origStartRow
        (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit
        (codedExponent m) (paths idx).layouts
        (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root clockBits padded
          inp.qDir low clock kBus wc mLit startRow (paths idx).layouts)
        (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (F idx)
        (flatDirectoryRec G outB deg r inp.qDir inp.Rc cB) (guessedClaims cA)
    let arena := diagonalArenaBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
      (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ T.degrees.headD T.port * 2 ^ r)
      inp.qDir inp.Rc (diagonalSegmentOverhead baseMax wc inp.Kcard inp.digits
        (unionLengthBound T T.fieldGrowth (k + 1) Wd)) windows
    let memAB := PackedWords.install (PackedWords.install ymem pk.tcfg.cABase cA) pk.tcfg.cBBase cB
    (∀ z : Data rAdm, z.mem = memAB →
      (∀ j : Fin 13, z.regs (AdmissionAndDirectory.admIn T iP tP extra j) = pk.acfg.valAt j) →
      ∃ y3, ExecWithin w (AdmissionAndDirectory.code T e prep shrink) z y3
          (AdmissionAndDirectory.ticks T iP tP extra per inp.srcAddr r k Wd (region).E
            inp.qDir inp.Rc) ∧
        (y3.regs (AdmissionAndDirectory.hi T iP tP extra AdmissionAndDirectory.pOkOut) ≠ 0 ↔
          admit cB) ∧
        (admit cB → y3.regs (AdmissionAndDirectory.hi T iP tP extra
          AdmissionAndDirectory.pLamOut) = lamIdx) ∧
        (admit cB → y3.mem (inp.topPtr + 6) = pk.tcfg.gatherHdr)) ∧
    (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
      (∃ z : Data rAdm, z.mem = memAB ∧
        (∀ j : Fin 13, z.regs (AdmissionAndDirectory.admIn T iP tP extra j) =
          pk.acfg.valAt j) ∧
        ExecWithin w (AdmissionAndDirectory.code T e prep shrink) z
          (y3.comap (bankAdm rAdm rCartier))
          (AdmissionAndDirectory.ticks T iP tP extra per inp.srcAddr r k Wd (region).E
            inp.qDir inp.Rc)) →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = pk.tcfg.gatherHdr →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx →
      ∃ y4, ExecWithin w LocalDirectoryGather.code
          (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
        segs.length = pk.tcfg.J ∧
        (∀ i : Fin segs.length,
          Stored w y4.mem pk.tcfg.J (pk.tcfg.recsBase + 12 * i.val) (segs[i.val]'i.isLt)) ∧
        (segs.map fun sg => sg.ticks + 1).sum ≤
          diagonalIssueBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
            arena ∧
        (∀ sg ∈ segs, sg.bits.length ≤ n.sqrt) ∧
        Block.HoldsList (inp.topPtr + 7) (pk.tcfg.words.drop 7) y4.mem ∧
        spec.Ready y4.mem ∧
        (∀ i : Fin inp.Kcard, Fits w (totals (guessedClaims cA) i)) ∧
        (∀ i : Fin inp.Kcard, ∑ j : Fin pk.tcfg.J,
          y4.mem (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val) =
            ∑ j : Fin pk.tcfg.J, memAB (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val)) ∧
        (∀ x : Data rCartier, x.mem = y4.mem → x.regs cfgReg = pk.tcfg.cartierCfgPtr →
          (∀ q, Fits w (x.mem q)) →
          ExecRandLaw w code x (fun _ => True) T' R'
            (fun v => decide (v.regs cOut = 1)) law ∧
          AtDepth R' (codeComp w code x) ∧
          law true = X)) := by
  intro pk G outB deg cand rAdm admit idx? lamIdx segs arena memAB
  have hRead {mem : ℕ → ℕ} (hAg : ∀ q < inp.cABase, mem q = ymem q) :
      StaticRegionRead (region) mem := packStaticRegion_read _ _ (hRaw hAg)
  -- The admission and the gather run on `region`, which installs its own orbits and windows.
  have hS : windowed (region) = region := by
    dsimp only [diagonalStaticRegion, installWindows, installOrbits, installEntry]
  have hB := exec_admittedBranch T v e scalar (region) Wd fixed bases emit addr sel cmp family alu
    wV n tV p st dst origStartRow (List.length (Cslib.Encoding.delimit (eDesc checker))) R wc sz
    low clock mLit (i := iP) (t := tP) (extra := extra) (per := per) (prep := prep)
    (shrink := shrink) (w := w)
  have hBr := hB generate machine power widths decision width hSeedFit grid writer table hInit
    hStages configuration hFitStages hFitTot (by rw [hS]; exact hRaw fun _ _ => rfl)
    (by rwa [hS]) hFit hDig (advice src) hfitW (codedExponent m) (hAdvLen _)
    (hAdvAddrs _) hVals (Fin.equiv_iff_eq.mp ⟨(counterIndex _ _ _).symm.trans param⟩).le hQuery
    hmLit hn (hVert _) hRows hLit hQEnd cA cB
  refine ⟨fun z hzMem hzRegs => ?_, fun y3 hAd hW hHdr hLam => ?_⟩
  · obtain ⟨y3, hRun, hOk, hFr, hAd⟩ := hBr z hzMem (by rwa [hS])
    refine ⟨y3, hRun, hOk, fun h => ?_, fun _ => (hRead (agree_of_install_install
      (Nat.le_add_right _ _) (Nat.le_add_right _ _) hFr)).tcfgMem.get 6
        (by simp [LocalGuardTail.TailCfg.words])⟩
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp h.1
    simpa only [lamIdx, idx?, hidx, Option.elim_some] using (hAd idx hidx).1
  obtain ⟨z, hzMem, hzRegs, hAdmRun⟩ := hW
  obtain ⟨y3', hRun3', -, -, hAd3⟩ := hBr z hzMem (by rwa [hS])
  obtain rfl : y3.comap (bankAdm rAdm rCartier) = y3' :=
    (hAdmRun.choose_spec.2.unique hRun3'.choose_spec.2).1
  obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hAd.1
  have hsegs : segs = orbitJobSegments e scalar fixed emit addr sel cmp family alu wV n tV p st.pc
      origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low
      clock mLit (codedExponent m) (paths idx).layouts (orbitLocalJobBase e scalar fixed rep
        checker innerProcessor Wd root clockBits padded inp.qDir low clock kBus wc mLit startRow
        (paths idx).layouts) (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (F idx)
      (flatDirectoryRec G outB deg r inp.qDir inp.Rc cB) (guessedClaims cA) := by
    simp only [segs, idx?, hidx, Option.elim_some]
  obtain ⟨hwin', hlane', harena, hissue, hcap⟩ := diagonal_segment_bounds e scalar fixed rep emit
    addr sel cmp family alu wV n tV p st.pc origStartRow (advice src) dst checker innerProcessor Wd
    root clockBits padded inp.qDir R wc sz low clock kBus mLit startRow (codedExponent m)
    (paths idx).layouts (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (F idx)
    (flatDirectoryRec G outB deg r inp.qDir inp.Rc cB) (guessedClaims cA) (hBase idx) hLanes
    (hwin src m) hJob (hWindows src m idx)
  rw [← hsegs] at hissue hcap
  have hGath := (hAd3 idx hidx).2
  simp only [layouts_layoutIndex paths idx] at hGath
  obtain ⟨y4, hRun4, hStored, hAg4⟩ := hGath hAd.2.1
    (fun b s win hw => (Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left
      ((Nat.add_comm _ _).trans_le ((hwin' b s win hw).trans hWinCap)) _))
    (fun b s => Nat.add_le_add_left ((hlane' b s).trans hLaneCap) _)
    (hArena.of_le (Nat.add_le_add_left harena _)) (y3.comap (bankGather rAdm rCartier)) rfl hHdr
    (hLam.trans (by simp only [lamIdx, idx?, hidx, Option.elim_some]))
  have hlen : segs.length = pk.tcfg.J := (congrArg List.length hsegs).trans List.length_ofFn
  refine ⟨y4, hRun4.mono ?_, hlen, fun i => ?_, (Nat.le_add_right _ _).trans hissue, hcap,
    column_gather_frame (hTotals := hTotals) (hReady := hReady) (hRead := hRead) (hAg := hAg4)
      (law := law) (hLaw := hLaw) (hCartier := hCartier) ..⟩
  · have hG := hGather src m idx _ hAd.2
    dsimp only [diagonalStaticRegion, installWindows, installOrbits, installEntry] at hG ⊢
    exact hG
  · rw [List.getElem_of_eq hsegs i.isLt]
    exact hStored ⟨i.val, i.isLt.trans_eq (hlen.trans List.length_ofFn.symm)⟩

include v in
/-- The column stride `J = outB * 2 ^ r` of the installed region is positive, so a fit of
`J * (2 ^ d - 1)` gives `d ≤ w`. -/
private theorem digits_le_of_totals {d : ℕ}
    (hTotals : Fits w (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r * (2 ^ d - 1))) :
    d ≤ w := by
  have hJ : 0 < T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r :=
    Nat.mul_pos ((Nat.two_pos.trans_le (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
      (Nat.zero_lt_succ k))).trans_le (T.le_outputBases _ _)) (Nat.two_pow_pos r)
  have h := (Nat.le_mul_of_pos_left _ hJ).trans_lt hTotals
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

include generate machine power widths decision width hSeedFit grid writer table hInit hStages
  configuration hFitStages hFitTot hStore hStatic hRawEnd hMemFit hAdvLen hAdvAddrs hAdvVals
  hparam hVert hmLit hn hRows hLit hQEnd hBase hLanes hwin hJob hWindows hArena hWinCap hLaneCap
  hGather hTotals hReady entry hI hM hCircuit hSpace in
/-- **The suffix of the diagonal verifier's job column.** Let the static region `region` lie in
memory `mem0` from `topPtr` on below the advice (`hStatic`, `hRawEnd`), let the description of
`store` have `storeLen` words, and let the Cartier entry `entry` run the entry test `hCircuit` of
the polynomial `g` at `target`. After a valid raw guess, decoded to the source `chosen.1` and the
exponents `m`, and its copy (`Prepared`), memory holds the tail header words `0`–`5` at `topPtr`
and the admission header at `admCfgPtr`. For every draw of the claims `cA` and the guard bits
`cB`, the admission `AdmissionAndDirectory.code` accepts exactly when the flat guard `admit cB`
holds and returns the layout number `lamIdx cB` of the accepted summand; the gather then runs
within `gatherT`, stores the segments `segs` (`orbitJobSegments` of the accepted summand) at
`recsBase`, with issue clock and job lengths within `diagonalIssueBudget` and `n.sqrt`, keeps the
tail header, the tally and the column sums of `cA`, with the totals of the claims fitting `w` bits;
and the Cartier entry runs within `entryT` and
`Rent` random bits with a true mass `card / 2 ^ Rent`, for the count `card` of
`BinaryPolynomialEntryChoices`.

The theorem assumes these callee premises, passed through: the admission and window premises of
`exec_admittedBranch` (`generate` to `hFitTot`, `hAdvLen`, `hAdvAddrs` and `hfitW` to
`hQEnd`), the segment premises of `diagonal_segment_bounds` (`hBase`, `hLanes`, `hwin`, `hJob`,
`hWindows`), the entry premises of `StaticRegionInput.exec_installEntry` (`entry`, `hI`, `hM`,
`hCircuit`, `hSpace`), the gather clock `hGather`, the totals fit `hTotals` and the tally
readiness `hReady`. The bound `digits ≤ w` of `exec_admittedBranch` comes from `hTotals`, since
`J ≥ 2`. The caps `hWinCap` and `hLaneCap` and the arena fit `hArena` bound what
`diagonal_segment_bounds` bounds, and give the gather's buffer and arena premises; the issue clock
and job length conjuncts come from `diagonal_segment_bounds`. The static reads, the query and
description words and the memory fits come from `hStatic`, `hStore`, `hAdvVals`, `hMemFit` and the
copy; `hparam` places the exponents copied through `param` where the admission's query reads them,
through `counterIndex`. `hH`, `ha` and `hL` give the decoding `NativeColumnGuess.choicesEquiv` of
the raw guess. -/
theorem exec_admittedColumn :
    let pk := packStaticRegion region
    let G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let deg := 2 ^ T.degrees.headD T.port
    let cand (c : BitString G) := ((iterationBits T e T.fieldGrowth r (k + 1)
      (T.inputLanes r (k + 1)) Wd).symm c).val
    let rAdm := AdmissionAndDirectory.regs T iP tP extra
    let admit := flatGuard G outB deg r inp.qDir inp.Rc fun c => (decoder.read (cand c)).isSome
    let lamIdx (cB : Fin pk.tcfg.guardBits → BitString 1) : ℕ :=
      (decoder.read (cand (flatAdmitBits G outB deg r inp.qDir inp.Rc cB))).elim 0 fun idx =>
        (paths idx).layoutNumber.val
    let segs (src : Index (Param (n * 2) sz n) (Fin a) H) (m : Param (n * 2) sz n → Fin (colL + 1))
        (cA : Fin (inp.Kcard * pk.tcfg.J) → BitString pk.tcfg.digits)
        (cB : Fin pk.tcfg.guardBits → BitString 1) : List Segments :=
      (decoder.read (cand (flatAdmitBits G outB deg r inp.qDir inp.Rc cB))).elim [] fun idx =>
        orbitJobSegments e scalar fixed emit addr sel cmp family alu wV n tV p st.pc origStartRow
          (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit
          (codedExponent m) (paths idx).layouts
          (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root clockBits padded
            inp.qDir low clock kBus wc mLit startRow (paths idx).layouts)
          (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (F idx)
          (flatDirectoryRec G outB deg r inp.qDir inp.Rc cB) (guessedClaims cA)
    let card (src : Index (Param (n * 2) sz n) (Fin a) H)
        (m : Param (n * 2) sz n → Fin (colL + 1)) : ℕ :=
      Nat.card (BinaryPolynomialEntryChoices B u S H V g
        (fun l => ((l.elim 0 fun t => (m t).val : ℕ) : ℤ)) src target)
    let entryT := cartierEntryClock Tentry (TorusEntryInput.span c Ie Me (Nat.clog 2 a))
      (region).pinsGuess.length
    let Rent := c * (bV * Nat.clog 2 p₀) + Nat.clog 2 p₀
    let arena := diagonalArenaBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
      (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ T.degrees.headD T.port * 2 ^ r)
      inp.qDir inp.Rc (diagonalSegmentOverhead baseMax wc inp.Kcard inp.digits
        (unionLengthBound T T.fieldGrowth (k + 1) Wd)) windows
    ∀ (raw : NativeColumnGuess.Raw w inp.h) (good : NativeColumnGuess.RawValid a H colL raw)
      (y : Data (totalRegs rAdm rCartier)),
      let chosen := NativeColumnGuess.choicesEquiv param hH ha hL ⟨raw, good⟩
      let m := fun j => chosen.2.val (param j)
      Prepared store param target chosen.1 m
        (NativeColumnGuessCopy.layout store inp.h 0 inp.adviceLen inp.dest)
        (PackedWords.install mem0 inp.adviceLen raw) y.mem →
      Block.HoldsList inp.topPtr (pk.tcfg.words.take 6) y.mem ∧
      Block.HoldsList pk.tcfg.admCfgPtr pk.acfg.words y.mem ∧
      ∀ (cA : Fin (inp.Kcard * pk.tcfg.J) → BitString pk.tcfg.digits)
          (cB : Fin pk.tcfg.guardBits → BitString 1), ∃ (P : Data rCartier → Prop) (law : PMF Bool),
          let memAB :=
            PackedWords.install (PackedWords.install y.mem pk.tcfg.cABase cA) pk.tcfg.cBBase cB
          (∀ z : Data rAdm, z.mem = memAB →
            (∀ j : Fin 13, z.regs (AdmissionAndDirectory.admIn T iP tP extra j) = pk.acfg.valAt j) →
            ∃ y3, ExecWithin w (AdmissionAndDirectory.code T e prep shrink) z y3
                (AdmissionAndDirectory.ticks T iP tP extra per inp.srcAddr r k Wd (region).E
                  inp.qDir inp.Rc) ∧
              (y3.regs (AdmissionAndDirectory.hi T iP tP extra AdmissionAndDirectory.pOkOut) ≠ 0 ↔
                admit cB) ∧
              (admit cB → y3.regs (AdmissionAndDirectory.hi T iP tP extra
                AdmissionAndDirectory.pLamOut) = lamIdx cB) ∧
              (admit cB → y3.mem (inp.topPtr + 6) = pk.tcfg.gatherHdr)) ∧
          (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
            (∃ z : Data rAdm, z.mem = memAB ∧
              (∀ j : Fin 13, z.regs (AdmissionAndDirectory.admIn T iP tP extra j) =
                pk.acfg.valAt j) ∧
              ExecWithin w (AdmissionAndDirectory.code T e prep shrink) z
                (y3.comap (bankAdm rAdm rCartier))
                (AdmissionAndDirectory.ticks T iP tP extra per inp.srcAddr r k Wd (region).E
                  inp.qDir inp.Rc)) →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = pk.tcfg.gatherHdr →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx cB →
            ∃ y4, ExecWithin w LocalDirectoryGather.code
                (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
              (segs chosen.1 m cA cB).length = pk.tcfg.J ∧
              (∀ i : Fin (segs chosen.1 m cA cB).length,
                Stored w y4.mem pk.tcfg.J (pk.tcfg.recsBase + 12 * i.val)
                  ((segs chosen.1 m cA cB)[i.val]'i.isLt)) ∧
              ((segs chosen.1 m cA cB).map fun sg => sg.ticks + 1).sum ≤
                diagonalIssueBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
                  arena ∧
              (∀ sg ∈ segs chosen.1 m cA cB, sg.bits.length ≤ n.sqrt) ∧
              Block.HoldsList (inp.topPtr + 7) (pk.tcfg.words.drop 7) y4.mem ∧
              spec.Ready y4.mem ∧
              (∀ i : Fin inp.Kcard, Fits w (totals (guessedClaims cA) i)) ∧
              (∀ i : Fin inp.Kcard, ∑ j : Fin pk.tcfg.J,
                y4.mem (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val) =
                  ∑ j : Fin pk.tcfg.J, memAB (pk.tcfg.cABase + i.val * pk.tcfg.J + j.val)) ∧
              (∀ x : Data rCartier, x.mem = y4.mem → x.regs cfgReg = pk.tcfg.cartierCfgPtr →
                (∀ q, Fits w (x.mem q)) →
                ExecRandLaw w code x P entryT Rent
                  (fun v => decide (v.regs cOut = 1)) law ∧
                AtDepth Rent (codeComp w code x) ∧
                law true = (card chosen.1 m : ENNReal) / 2 ^ Rent)) := by
  intro pk G outB deg cand rAdm admit lamIdx segs card entryT Rent arena raw good y chosen m
    hPrep
  obtain ⟨hYAgree, hBox, hDesc⟩ := verifier_prep_reads store inp.toDiagonalLayout param target
    chosen.1 m mem0 y.mem raw hStore hPrep
  have hYFit := hPrep.image.fits (PackedWords.install_fits le_rfl mem0 _ raw hMemFit)
  have hEndCA := hRawEnd.trans inp.adviceLen_le_cABase
  have hRaw {mem : ℕ → ℕ} (hAg : ∀ q < inp.cABase, mem q = y.mem q) :
      Block.HoldsList inp.topPtr pk.rawWords mem :=
    hStatic.frame fun q _ hq => (hAg q (hq.trans_le hEndCA)).trans (hYAgree q (hq.trans_le hRawEnd))
  -- The Cartier entry reads only words below column A.
  have hCartier (x : Data rCartier) (hAg : ∀ q < inp.cABase, x.mem q = y.mem q)
      (hcfg : x.regs cfgReg = pk.tcfg.cartierCfgPtr) (hfit : ∀ q, Fits w (x.mem q)) :
      ∃ law : PMF Bool, ExecRandLaw w code x (fun _ => True) entryT Rent
          (fun v => decide (v.regs cOut = 1)) law ∧ AtDepth Rent (codeComp w code x) ∧
        law true = (card chosen.1 m : ENNReal) / 2 ^ Rent := by
    have hsrc := inp.entrySrc_below_cABase
    obtain ⟨law, hlaw, hdepth, hmass⟩ := StaticRegionInput.exec_installEntry entry (windowed inp)
      param axes B u S W Ie Me V g seed chosen.1 target (fun t => (m t).val) circuit hcfg
      (packStaticRegion_read _ _ (hRaw hAg)) (hEndCA.trans (windowed inp).cABase_le_tier3Base)
      (hBox.of_agree_below hsrc.1 hsrc.2.1 hsrc.2.2 hAg) hI (fun t => (m t).isLt.trans_le hM)
      (hCircuit chosen.1 m) (fun _ _ _ => hfit _) hSpace
    exact ⟨law, hlaw.mono (fun _ _ => trivial) le_rfl le_rfl, hdepth, hmass⟩
  obtain ⟨law₀, -, -, hLaw₀⟩ := hCartier
    ⟨fun reg => if reg = cfgReg then pk.tcfg.cartierCfgPtr else 0, y.mem⟩ (fun _ _ => rfl)
    (by simp) hYFit
  -- The guessed exponents and description words that the admission reads.
  have hQuery : Block.HoldsList inp.mBase
      (List.ofFn fun j => codedExponent m ((counterIndex (n * 2) sz n).symm j)) y.mem := fun j => by
    change y.mem (inp.mBase + j.val) = (List.ofFn _)[j.val]
    rw [List.getElem_ofFn, codedExponent_apply]
    have hj := hBox.exponent
      ((counterIndex (n * 2) sz n).symm ⟨j.val, j.isLt.trans_eq List.length_ofFn⟩)
    simpa only [hparam, Equiv.apply_symm_apply, DiagonalLayout.entrySrc,
      NativeBoundary.entrySources, DiagonalLayout.copyLayout,
      DescriptionCopy.Append.Layout.exponentOutput, DescriptionCopy.Append.Layout.descriptionWords,
      DiagonalLayout.mBase, DiagonalLayout.adviceLen] using hj
  have hVals : Block.HoldsList inp.dest ((advice chosen.1).map (·.2.val)) y.mem := fun j => by
    have hj : j.val < inp.adviceLen := hAdvLen chosen.1 ▸ by simpa using j.isLt
    change y.mem (inp.dest + j.val) = _
    rw [hDesc j.val hj, ← hAdvVals chosen.1, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rfl
  have hReadY := packStaticRegion_read _ _ (hRaw fun _ _ => rfl)
  have hDig : inp.digits ≤ w := digits_le_of_totals T v hTotals
  exact ⟨hReadY.tcfgMem.take 6, hReadY.acfgMem, fun cA cB => ⟨fun _ => True, law₀,
    exec_admittedColumnBranch (generate := generate) (machine := machine) (power := power)
      (widths := widths) (decision := decision) (width := width) (hSeedFit := hSeedFit)
      (grid := grid) (writer := writer) (table := table) (hInit := hInit) (hStages := hStages)
      (configuration := configuration) (hFitStages := hFitStages) (hFitTot := hFitTot)
      (hDig := hDig) (hAdvLen := hAdvLen) (hAdvAddrs := hAdvAddrs) (hVert := hVert)
      (hmLit := hmLit) (hn := hn) (hRows := hRows) (hLit := hLit) (hQEnd := hQEnd)
      (hBase := hBase) (hLanes := hLanes) (hwin := hwin) (hJob := hJob) (hWindows := hWindows)
      (hArena := hArena) (hWinCap := hWinCap) (hLaneCap := hLaneCap) (hGather := hGather)
      (hTotals := hTotals) (hReady := hReady) (hRaw := hRaw) (hEnd := hEndCA) (hFit := hYFit)
      (hQuery := hQuery) (hVals := hVals) (law := law₀) (hLaw := hLaw₀) (hCartier := hCartier)
      (cA := cA) (cB := cB) ..⟩⟩

include hBase in
open StaticRegionInput in
/-- The gather clock premise of `exec_admittedColumn` at the clock `diagonalGatherBudget` with the
base bound `baseMax`, the halo bound `unionLengthBound` and the window charge `windows`, by
`diagonal_gather_ticks_le_of_extent_le` at the window parameters of `region` (`hW`). -/
private theorem gather_ticks_le
    (hW : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) idx,
      ∑ x, ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
        origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low
        clock mLit (codedExponent m) (paths idx).layouts x).windowParams.map
          (diagonalWindowCost (region).winDSub1 (region).prefBits.length)).sum ≤ windows) :
    ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) idx
      (dir : DirectoryTape.Rec (T.outputBases (k + 1) (T.inputLanes r (k + 1)))
        (2 ^ T.degrees.headD T.port) r inp.qDir inp.Rc),
      DirectoryTape.PubOK dir →
      LocalDirectoryGather.totalTicks (packStaticRegion region).gcfg
        (packStaticRegion region).wcfg (region).prefBits.length
        ((packStaticRegion region).baseEntries (paths idx).layoutNumber)
        ((region).halos (paths idx).layoutNumber) ((region).recvs (paths idx).layoutNumber)
        (fun b s => (orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
          origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz
          low clock mLit (codedExponent m) (paths idx).layouts (b, s)).windowParams)
        (fun q => if h : q < (region).E then DirectoryTape.width dir
          ((arcNumber (T.outputBases (k + 1) (T.inputLanes r (k + 1))) _ r).symm ⟨q, h⟩)
          else 0) ≤
        diagonalGatherBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1))) r
          (T.inputLanes r (k + 1) - r) (2 ^ T.degrees.headD T.port) inp.qDir inp.Rc baseMax
          (unionLengthBound T T.fieldGrowth (k + 1) Wd) windows := by
  intro src m idx dir hpub
  have hRecv (lam) : (region).recvs lam =
      fun b => List.ofFn (levelArcEntry (F (layoutIndex paths lam)) b) := by
    dsimp only [diagonalStaticRegion, installWindows, installOrbits, installEntry]
  have hBase' (lam b) : (eLocalJobBase ((region).baseObjs lam b)).length ≤ baseMax := by
    dsimp only [diagonalStaticRegion, installWindows, installOrbits, installEntry]
    exact hBase _ b
  have hHalo (lam b) :
      ((region).halos lam b).length ≤ unionLengthBound T T.fieldGrowth (k + 1) Wd := by
    dsimp only [diagonalStaticRegion, installWindows, installOrbits, installEntry]
    exact List.length_ofFn.trans_le (unionLength_le e _ _)
  exact (diagonal_gather_ticks_le_of_extent_le (region) (paths idx).layoutNumber
    (F (layoutIndex paths (paths idx).layoutNumber)) (hRecv _)
    (fun b s => (orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
      origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz
      low clock mLit (codedExponent m) (paths idx).layouts (b, s)).windowParams)
    dir hpub.1 (hBase' _) (hHalo _)).trans (Nat.add_le_add_left (hW src m idx) _)

include generate machine power widths decision width hSeedFit grid writer table hInit hStages
  configuration hFitStages hFitTot hAdvLen hAdvAddrs hparam hVert hmLit hn hRows hLit hQEnd hBase
  hLanes hwin hJob hArena hWinCap hLaneCap hTotals hReady entry hI hM hCircuit hSpace hH ha hL in
/-- **The job column of the diagonal verifier.** Assume the hypotheses of `exec_admittedColumn`
other than those on `store`, `mem0` and the gather clock, with the window charges `hWindows` at
the window parameters of `region`. Let `store` be the diagonal store `diagonalStore` of the
program `p`, with the words of the static region `region` padded to `inp.pad` words (`hRawLen`,
`hRawFit`), the seed index and the graph advice `eAdv` over a basis `B'`, with the static words
at `topPtr` (`hTop`). The statement holds for every graph advice `eAdv` over any basis `B'`: the
proof uses it only through the description of `store`, which the advice values equal. Let the
start memory `mem0` hold the description of `store` with the target index from word `0` on, let
the advice values be that description and let its words fit (as in `exec_admittedColumn`), and
let the tally read its configuration pointer from register `FixedClaimFieldTally.cfgReg` of the
tally bank `bankTally` (`hPointer`). Let the gather clock `gatherT` be `diagonalGatherBudget` with
the base bound `baseMax`, the halo bound `unionLengthBound` and the window charge `windows`.
Run the program `fixedDiagonalProgram` from the start registers `diagonalStartRegs` of the caller
`LocalGuardTail.initialCaller` and from `mem0` for `steps` steps, where `steps` covers the guess,
the copy and the seven stages of the tail with the admission, gather, issue and entry clocks of
`exec_admittedColumn` and the tally's time `spec.time`. Then the completed public certificate
sum, with each accepted job list weighted by `weight`, is `weight []` when `target = seed`, plus
for each valid decoded pair its count `card` of `BinaryPolynomialEntryChoices` times the sum over
the admitted draws of `spec.eval (totals (guessedClaims cA)) • weight jobs`, for the jobs `segs`
of the accepted summand.

The other premises of `LocalGuardTail.completed_local_guard_job_column` are derived: `hSuffix` is
`exec_admittedColumn`, the target index is read from the description, `digits ≤ w` comes from
`hTotals`, and the validity of the copy, the order of the tail header and the admission header
below column A and of column A below column B, and the fits of the ends of the two headers and
the two draws come from the memory map `DiagonalLayout`, the bounds of the static region and
`hArena`. The premises of `exec_admittedColumn` on `store` and `mem0` come from the reads of the
diagonal store (`diagonalStore_read_padded`, `diagonalStore_read_seed`) and, for the length of
`store`, from `hAdvLen` and the advice values. Its gather clock premise comes from
`diagonal_gather_ticks_le_of_extent_le`, `hBase`, `hWindows` and `unionLength_le`. -/
theorem diagonal_job_column {M : Type u} [AddCommMonoid M] (weight : List (List Bool) → M)
    {κ' : Type} [Field κ'] [Algebra (ZMod p₀) κ'] (B' : Module.Basis (Fin a) (ZMod p₀) κ')
    (eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) κ') (hTop : inp.topPtr = diagonalWordsPtr p)
    (hRawLen : (packStaticRegion region).rawWords.length ≤ inp.pad)
    (hRawFit : ∀ x ∈ (packStaticRegion region).rawWords, Fits w x)
    (hWindows : ∀ src (m : Param (n * 2) sz n → Fin (colL + 1)) idx,
      ∑ x, ((orbitLocalJobLane scalar fixed emit addr sel cmp family alu wV n tV p st.pc
        origStartRow (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low
        clock mLit (codedExponent m) (paths idx).layouts x).windowParams.map
          (diagonalWindowCost (region).winDSub1 (region).prefBits.length)).sum ≤ windows)
    (hPointer : tally.pointer =
      bankTally (AdmissionAndDirectory.regs T iP tP extra) rCartier
        NativeFixedTallyCartier.FixedClaimFieldTally.cfgReg) (steps : ℕ) :
    let store := diagonalStore n R sz colL p
      (padWords w inp.pad (packStaticRegion region).rawWords hRawFit) param seed B' eAdv
    let mem0 (j : ℕ) := (description store param target)[j]?.getD 0
    let pk := packStaticRegion region
    let G := guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) Wd
    let outB := T.outputBases (k + 1) (T.inputLanes r (k + 1))
    let deg := 2 ^ T.degrees.headD T.port
    let cand (c : BitString G) := ((iterationBits T e T.fieldGrowth r (k + 1)
      (T.inputLanes r (k + 1)) Wd).symm c).val
    let rAdm := AdmissionAndDirectory.regs T iP tP extra
    let admit := flatGuard G outB deg r inp.qDir inp.Rc fun c => (decoder.read (cand c)).isSome
    let segs (src : Index (Param (n * 2) sz n) (Fin a) H) (m : Param (n * 2) sz n → Fin (colL + 1))
        (cA : Fin (inp.Kcard * pk.tcfg.J) → BitString pk.tcfg.digits)
        (cB : Fin pk.tcfg.guardBits → BitString 1) : List Segments :=
      (decoder.read (cand (flatAdmitBits G outB deg r inp.qDir inp.Rc cB))).elim [] fun idx =>
        orbitJobSegments e scalar fixed emit addr sel cmp family alu wV n tV p st.pc origStartRow
          (advice src) dst (Cslib.Encoding.delimit (eDesc checker)).length R wc sz low clock mLit
          (codedExponent m) (paths idx).layouts
          (orbitLocalJobBase e scalar fixed rep checker innerProcessor Wd root clockBits padded
            inp.qDir low clock kBus wc mLit startRow (paths idx).layouts)
          (flatAdmitBits G outB deg r inp.qDir inp.Rc cB) (F idx)
          (flatDirectoryRec G outB deg r inp.qDir inp.Rc cB) (guessedClaims cA)
    let card (src : Index (Param (n * 2) sz n) (Fin a) H)
        (m : Param (n * 2) sz n → Fin (colL + 1)) : ℕ :=
      Nat.card (BinaryPolynomialEntryChoices B u S H V g
        (fun l => ((l.elim 0 fun t => (m t).val : ℕ) : ℤ)) src target)
    let entryT := cartierEntryClock Tentry (TorusEntryInput.span c Ie Me (Nat.clog 2 a))
      (region).pinsGuess.length
    let gatherT := diagonalGatherBudget outB r (T.inputLanes r (k + 1) - r) deg inp.qDir inp.Rc
      baseMax (unionLengthBound T T.fieldGrowth (k + 1) Wd) windows
    let arena := diagonalArenaBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r)
      (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ T.degrees.headD T.port * 2 ^ r)
      inp.qDir inp.Rc (diagonalSegmentOverhead baseMax wc inp.Kcard inp.digits
        (unionLengthBound T T.fieldGrowth (k + 1) Wd)) windows
    (∀ src, (advice src).map (·.2.val) = description store param src) →
    (∀ q, Fits w (mem0 q)) →
    max (10 * (inp.h + 2) + 3)
      (PackedWords.ticks w (NativeColumnGuess.words inp.h) +
        NativeColumnGuessCopy.ticks inp.h inp.copyLayout +
        tailClock pk.tcfg.digits inp.Kcard pk.tcfg.J pk.tcfg.guardBits
          (AdmissionAndDirectory.ticks T iP tP extra per inp.srcAddr r k Wd (region).E inp.qDir
            inp.Rc) gatherT
          (diagonalIssueBudget (T.outputBases (k + 1) (T.inputLanes r (k + 1)) * 2 ^ r) arena)
          spec.time entryT + 2) + 2 ≤ steps →
    (∑ slots : Fin steps → Slot w,
      (verifyJobs w (fixedDiagonalProgram T e tally prep shrink code cfgReg cOut) steps slots
        ⟨0, diagonalStartRegs w a H colL inp.toDiagonalLayout
          (initialCaller rAdm rCartier inp.topPtr mem0).regs⟩ mem0).elim 0
        fun z => (z.accepted n.sqrt).elim 0 weight) =
      (if target = seed then weight [] else 0) +
        ∑ pair : Index (Param (n * 2) sz n) (Fin a) H ×
            {m : Fin inp.h → Fin (colL + 1) // InDegree m},
          let m := fun j => pair.2.val (param j)
          card pair.1 m •
            ∑ cA : Fin (inp.Kcard * pk.tcfg.J) → BitString pk.tcfg.digits,
              ∑ cB : Fin pk.tcfg.guardBits → BitString 1,
                if admit cB then
                  spec.eval (totals (guessedClaims cA)) •
                    weight ((segs pair.1 m cA cB).map Segments.bits)
                else 0 := by
  intro store mem0 pk G outB deg cand rAdm admit segs card entryT gatherT arena hAdvVals hMemFit
    hClock
  -- The start memory: the description of the diagonal store, with the target index.
  have hStore : store.serialize.length = inp.storeLen := by
    have h := congrArg List.length (hAdvVals target)
    simp only [List.length_map, hAdvLen, NativeBoundary.description, List.length_append,
      List.length_ofFn, DiagonalLayout.adviceLen] at h
    omega
  have hStatic : Block.HoldsList inp.topPtr pk.rawWords mem0 := hTop ▸
    diagonalStore_read_padded n R sz colL p _ hRawFit hRawLen param seed target B' eAdv
  have hRawEnd := (Nat.add_le_add_left hRawLen inp.topPtr).trans inp.topPtr_add_pad_le_adviceLen
  have hDesc : ∀ j < (description store param target).length,
      mem0 j = (description store param target)[j]?.getD 0 := fun _ _ => rfl
  have hSeed (j : Fin (inp.h + 2)) :
      mem0 (inp.seedBase + j.val) = indexWords param (Equiv.refl _) seed j := by
    have h := diagonalStore_read_seed n R sz colL p
      (padWords w inp.pad pk.rawWords hRawFit) param seed target B' eAdv j
    rwa [padWords_length, ← hTop] at h
  have hGather := gather_ticks_le (hBase := hBase) (hW := hWindows)
  have hHdr : inp.topPtr + 95 ≤ inp.cABase :=
    (packStaticRegion_bounds (region)).hdrEnd.trans (hRawEnd.trans inp.adviceLen_le_cABase)
  have hFitT3 : Fits w (region).tier3Base :=
    hArena.of_le ((region).tier3Base_le_arenaBase.trans (Nat.le_add_right _ _))
  have hFitCA : Fits w inp.cABase := hFitT3.of_le (region).cABase_le_tier3Base
  have hFitCBEnd : Fits w (pk.tcfg.cBBase + pk.tcfg.guardBits) :=
    hFitT3.of_le (region).widthBase_le_tier3Base
  have hCopy := DiagonalLayout.copyLayout_eq store inp.toDiagonalLayout hStore
  have hDescLen : (description store param target).length = inp.storeLen + (inp.h + 2) := by
    simp only [NativeBoundary.description, List.length_append, List.length_ofFn, hStore]
  have hSuffix := exec_admittedColumn T v e inp scalar Wd fixed rep checker innerProcessor root
    clockBits padded kBus startRow emit addr sel cmp family alu wV n tV p st dst origStartRow R wc
    sz low clock mLit param axes B u S W Ie Me V seed circuit sd se U generate machine power widths
    decision width hSeedFit grid writer table hInit hStages configuration hFitStages hFitTot store
    hStore hStatic hRawEnd hMemFit advice hAdvLen hAdvAddrs hAdvVals hparam hfitW hVert hmLit hn
    hRows hLit hQEnd hBase hLanes hwin hJob hWindows hArena hWinCap hLaneCap hGather hTotals spec
    hReady entry g target hI hM hCircuit hSpace hH ha hL
  have hHdr12 : inp.topPtr + 12 + 13 ≤ inp.cABase := by omega
  let _ : DecidablePred (α := Fin pk.tcfg.guardBits → BitString 1) admit := fun _ =>
    instDecidableAnd
  rw [← diagonalStartRegs_eq store w a H colL inp.toDiagonalLayout hStore
    (initialCaller rAdm rCartier inp.topPtr mem0)]
  exact completed_local_guard_job_column (cap := n.sqrt) (reserved := inp.copyLayout.activeWords)
    (topPtr := inp.topPtr) store param target seed 0 inp.adviceLen inp.dest inp.storeLen
    inp.seedBase (initialCaller rAdm rCartier inp.topPtr mem0)
    (AdmissionAndDirectory.code T e prep shrink) (AdmissionAndDirectory.admIn T iP tP extra)
    (AdmissionAndDirectory.hi T iP tP extra AdmissionAndDirectory.pOkOut)
    (AdmissionAndDirectory.hi T iP tP extra AdmissionAndDirectory.pLamOut)
    (AdmissionAndDirectory.admIn_injective T iP tP extra) code cfgReg cOut weight pk.tcfg pk.acfg
    spec hPointer admit _ segs card hH ha hL (hCopy ▸ inp.copyLayout_valid w hFitCA)
    (initialCaller_bounded (by fits) hMemFit) rfl
    (by rw [hStore, Nat.zero_add]; exact le_rfl) (fun j hj => (Nat.zero_add j).symm ▸ hDesc j hj)
    (hFitCA.of_le inp.adviceLen_le_cABase)
    (hFitCA.of_le (((Nat.le_add_right _ inp.graphAdvLen).trans
      (Nat.le_add_right _ (inp.h + 2))).trans inp.adviceLen_le_cABase))
    (fun j => (hDesc _ (by rw [hDescLen, ← hStore]; omega)).trans
      (hStore ▸ NativeBoundary.description_read_target store param target j))
    hSeed (by rwa [hCopy]) rfl (digits_le_of_totals T v hTotals) rfl
    (show inp.topPtr + 6 ≤ inp.cABase by omega) hHdr12 le_rfl (by fits)
    (hFitCA.of_le hHdr12) (hFitCBEnd.of_le (Nat.le_add_right _ _)) hFitCBEnd hSuffix

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
