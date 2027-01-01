/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdmissionStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalAgreement
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScale
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalTallySupply
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalCartierBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusCartierEntry
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalColumnQueries
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalEntryCode
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardCoefficient
import CslibFrontier.Computability.WordRAM.Trace.ContiguousAdvice
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.FieldTheory.Finite.BasisCard

/-!
# Both verifier identities at a diagonal seed

The diagonal argument compares two counts at one seed of the graph advice: the signed accepting
multiplicity of the diagonal verifier at every target, and the number of checked records of the
verifier's augmented diagram at every exponent. `DiagonalOutput` asks for advice writes and query
weights for which both identities hold. This file produces them at any seed whose sizes fit and
whose advice writes exist, from the data fixed before the seed: the scales `DiagonalScale`, the
admission `DiagonalAdmission`, a tally supply `TallyData.Supplied`, a local processor `P_loc` that
counts the local jobs, the expansion of the networks with the port widths into summands, and the
Cartier budget `CartierBudget`.

* `DiagonalScale.index_lt_two_pow` puts the entry's exponent and index bounds below the word, and
  the prime and the field size bound the field dimension.
* `exists_diagonal_entry_code` compiles the entry test at the seed's Frobenius exponent, and
  `CartierBudget` gives the entry its room at the verifier's entry address.
* A template network with the port widths and zero tensors fixes the width-level plan, and the
  expansion premise selects one family of summands for it.
* `diagonal_prepared` prepares the run at its static region `diagonalStaticRegion`. Its start
  registers are the registers of the output.
* `diagonal_column_queries` gives the verifier's side with the query weight
  `diagonalQueryWeight`, and `freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale` gives
  the same weight as the record count of the diagram.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exists_diagonal_output_at`: at any seed
  whose advice writes exist and whose sizes fit, some start registers that fit the word give the
  diagonal verifier both identities of `DiagonalOutput`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.ForMathlib.FiniteField.Laurent
open Turing.SignedReplay.PrivateBatch Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open NativeBoundary CartierRow RecordWords LocalGuardTail

attribute [local instance] degreeIndexFintype

set_option hygiene false in
/-- The padded butterfly level of the run's input network. -/
local notation "lvl" => paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
  (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)

set_option hygiene false in
/-- The registers of the run: those of the admission and the Cartier bank. -/
local notation "rV" => totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier

set_option hygiene false in
/-- The program of the run. -/
local notation "prog" => fixedDiagonalProgram T e (branch _ _) prep shrink code cfgReg cOut

set_option hygiene false in
/-- The port width of the run. -/
local notation "Wd" => diagonalPortWidth T r k m (w + 1) clockC

variable {p₀ : ℕ} [Fact p₀.Prime] {K D F_e : Type} [CommRing K] [Nontrivial K] [Fintype D]
  [DecidableEq D] [Field F_e] [Finite F_e] [CharP F_e p₀] [Algebra (ZMod p₀) F_e]
  (T : BlockTables K D) (v : T.Valid) (power : 0 < T.grid.power) (e : D ≃ Fin (Fintype.card D))
  {card : ℕ} (scalar : Fin card → K) (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
  (hS : ∀ z i, T.grid.scalar z i ∈ Set.range scalar)
  (hR : ∀ z i u x y, (T.table z).entry i u x y ∈ Set.range scalar)
  {bucketTapes relayTapes : ℕ} {BQ RQ : Type} [Fintype BQ] [Fintype RQ]
  (eBucket : BQ ↪ ℕ) (eRelay : RQ ↪ ℕ) (bucketMachine : Turing.MultiTapeTM bucketTapes Bool BQ)
  (relayMachine : Turing.MultiTapeTM relayTapes Bool RQ) {bucketThreshold relayThreshold : ℕ}
  (hBucket : VerifiesOldBucket bucketThreshold bucketMachine)
  (hRelay : VerifiesOldRelay relayThreshold relayMachine)
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family) (dst : Fin 23)
  {i t : Params} {extra per : ℕ} {prep : Code .exact (23 + ((14 + extra) + 2))}
  (generate : PrepProgram T i t extra per prep)
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
  (machine : Decides i t shrink T.degrees.tail) {branch : ∀ rA rC, TallyCode (totalRegs rA rC)}
  {rCartier : ℕ} {code : Code .exact rCartier} {cfgReg cOut : Fin rCartier}
  {Tentry sd se U : ℕ → ℕ} (entry : FixedCartierEntry.{0, 0} code cfgReg cOut Tentry sd se U)
  (checker innerProcessor P_loc : Desc) {n R sz a u w clock : ℕ}
  (B_e : Module.Basis (Fin a) (ZMod p₀) F_e) (eAdv : GraphEvaluatorAdvice (Param (n * 2) sz n) F_e)
  {r k m clockC Rc C eDir hdrBound c_loc d_loc budget : ℕ} (pad : ℕ → ℕ)
  (htally : TallyData.Supplied scalar branch p₀ (w + 1) budget)
  (hLoc : ∀ j : LocalJob, c_loc * ((eLocalJob j).length + 1) ^ d_loc ≤ n ^ 20 →
    privateWeight n P_loc [eLocalJob j] =
      (Nat.card {g : BitString (localJobLen j) //
        localJobVerdict (numberedCatalog label T) (2 ^ T.degrees.headD T.port)
          (desc eBucket eBit bucketMachine) (desc eRelay eBit relayMachine)
          emit addr sel cmp family alu prog dst (j, List.ofFn g) = true} : ℤ))
  (hadm : DiagonalAdmission T i t C eDir)
  (hscale : DiagonalScale T card i t per C eDir rV hdrBound c_loc d_loc n R sz (w + 1) clock
    clockC m r k Rc (pad (sz + n + (w + 1))) budget)
  (hexp : ∀ N : (lvl).Network K, (∀ a, N.width a = paddedButterflyWidth Wd a) →
    let plan := T.widthIteration v r (k + 1) lvl N.width
    ∃ M : (idx : plan.Index) → (plan.final idx).Network K,
      T.IterationDecision v r (k + 1) lvl N plan.Index plan.final M plan.paths plan.decoder ∧
      (∀ idx, (plan.paths idx).MatchesGridWords T v N (M idx) (plan.decoder.write idx)) ∧
      N.value = ∑ idx, (M idx).value ∧ ∀ idx, (DirectoryTape.layout (M idx).width).extent ≤ Rc)
  (hBReady : bucketThreshold ≤ m) (hRReady : relayThreshold ≤ m)
  (hcheck : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
  (hproc : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
  (hwriter : WriterFits rV (w + 1) n clock)
  (hcost : CartierBudget Tentry sd se U n sz (w + 1) budget)

set_option hygiene false in
/-- The width-level plan of the template network. -/
local notation "plan" => T.widthIteration v r (k + 1) lvl N.width

variable {N : (lvl).Network K} {Msel : (idx : (plan).Index) → ((plan).final idx).Network K}
  (fixed : ∀ idx, ((plan).paths idx).MatchesGridWords T v N (Msel idx) ((plan).decoder.write idx))
  (widths : ∀ a, N.width a = paddedButterflyWidth Wd a) (tally : TallyData card) {S H colL : ℕ}
  (axes : Option (Param (n * 2) sz n) ≃ Fin (counterSpan (n * 2) sz n + 1)) {b_e : ℕ}
  (V_e : Module.Basis (Fin b_e) (ZMod p₀) (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S)))
  (seed : Index (Param (n * 2) sz n) (Fin a) H) (circuit : List (ArithOp ℕ × List ℕ) × List ℕ)

set_option hygiene false in
/-- The memory map of the run. -/
local notation "layout" => diagonalLayout T (diagonalWordsPtr prog) (pad (sz + n + (w + 1))) n sz
  (graphColumnAdviceWords B_e eAdv).length card r k Wd Rc

set_option hygiene false in
/-- The caller registers of the run. -/
local notation "callerRegs" =>
  (initialCaller (AdmissionAndDirectory.regs T i t extra) rCartier (layout).topPtr fun _ => 0).regs

set_option hygiene false in
/-- The start registers of the run. -/
local notation "startRegs" => diagonalStartRegs (w + 1) a H colL layout callerRegs

set_option hygiene false in
/-- The start row of the run. -/
local notation "row" => diagonalOrigStartRow (w + 1) a H colL layout callerRegs

set_option hygiene false in
/-- The bus row of the verifier at the start, which depends on the advice only by its length. -/
local notation "startRow" => PublicBuses.initialRow (RowAdjacency.busWidth 115 (w + 1) 0 clockC)
  (⟨0, (NativeLinked.start (w + 1) sz n (2 * n - 1) R (diagonalLinkCount emit addr sel cmp family
    alu w n clock prog 0 dst (layout).adviceLen) 0 fun _ => 0).regs⟩ : Registers 115)

set_option hygiene false in
/-- The entry width of the field of the Cartier entry. -/
local notation "We" => Nat.clog 2 (Nat.card (EvaluationField F_e p₀ ((p₀ ^ u - 1) * S)))

set_option hygiene false in
/-- The static region of the run. -/
local notation "region" =>
  haveI := (T.widthIteration_selects v r (k + 1) lvl N.width).nonempty
  diagonalStaticRegion e scalar fixed
    (diagonalBaseInput T tally i t extra r k Wd m.log2 layout) Wd (widthRep T v lvl N.width)
    checker innerProcessor (clockRoot m) m (localPadded T (k + 1) Wd)
    (RowAdjacency.busWidth 115 (w + 1) 0 clockC) startRow emit addr sel cmp family alu w n clock
    prog 0 dst row R (w + 1) sz (m.log2 / 20) clockC
    (NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves (counterIndex (n * 2) sz n) axes B_e
    u S We (Nat.clog 2 (2 * H + 1)) (Nat.clog 2 (colL + 1)) V_e seed circuit sd se U

set_option hygiene false in
/-- The prepared run at the static region, with the base bound of the scales and the entry clock
plus the tally's time allowance. -/
local notation "prepared" =>
  DiagonalPrepared T i t extra per rCartier emit addr sel cmp family alu prog dst checker region
    w n clock R sz clockC m r k a H colL (counterSpan (n * 2) sz n + 1) (Nat.clog 2 (2 * H + 1))
    (Nat.clog 2 (colL + 1)) (diagonalBaseLength T (k + 1) Wd (Wd).size (clockRoot m) m
      (localPadded T (k + 1) Wd) (layout).qDir (w + 1) hdrBound)
    (cartierEntryClock Tentry (TorusEntryInput.span (counterSpan (n * 2) sz n + 1)
      (Nat.clog 2 (2 * H + 1)) (Nat.clog 2 (colL + 1)) (Nat.clog 2 a)) (region).pinsGuess.length +
        tally.extra) sd se U

set_option hygiene false in
/-- The advice lists of the run. -/
local notation "AdviceList" => List (Fin (2 ^ (w + 1 + 1)) × Fin (2 ^ (w + 1)))

omit [CommRing K] [Nontrivial K] [DecidableEq D] in
include hscale in
/-- The checker graph of an advice whose processors fit in `R` rows has a vertex count that fits
the word: the literal tape of the verifier has room for `R` times the input length. -/
private theorem vertexCount_fits {regs : Fin rV → ℕ} {adv : AdviceList}
    (hcap : packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
      ⟨0, regs⟩ adv dst hwriter) (w + 1) n clock ≤ R) :
    Fits (w + 1) (PairSweep.checkerVertexCount (augmentedGraphCircuit emit addr sel cmp family alu
      w n clock prog ⟨0, regs⟩ adv dst hwriter)) :=
  hscale.diagonalLiterals.leaves.of_le ((checkerVertexCount_le_of_packedProcessorCount_le
    (le_trans (by decide) hscale.large) hcap).trans
      ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))

include hadm hscale hcheck hproc widths in
/-- **The run at a seed is prepared.** With the entry room of the Cartier entry at the seed
(`hentry`, which also bounds the field dimension `a`), the advice length, the processor bound
and the advice term of the clock at the verifier's budget, `diagonal_prepared` prepares the run at
its static region, and the processors of the verifier fit in `R` rows for every advice of the
layout's length. -/
private theorem seed_prepared (room : tally.Room (w + 1) budget)
    (hentry : DiagonalEntryRoom Tentry sd se U We (Nat.clog 2 (2 * H + 1)) (Nat.clog 2 (colL + 1))
      budget B_e axes V_e seed circuit)
    (hgraph : (graphColumnAdviceWords B_e eAdv).length ≤ columnAdviceBudget (sz + n + (w + 1)))
    (hcap : ∀ (regs : Fin rV → ℕ) (adv : AdviceList),
      (prog).length + adv.length ≤ diagonalVerifierBudget (prog).length pad (sz + n + (w + 1)) →
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
        ⟨0, regs⟩ adv dst hwriter) (w + 1) n clock ≤ R)
    (hadv : ∀ len ≤ diagonalVerifierBudget (prog).length pad (sz + n + (w + 1)),
      100000 * (w + 1 + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16)
    (hspan : counterSpan (n * 2) sz n ≤ columnParameterBudget (sz + n + (w + 1)))
    (hH : 2 * H < 2 ^ (w + 1)) (hL : colL < 2 ^ (w + 1)) :
    (∀ adv : AdviceList, adv.length = (layout).adviceLen →
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
        ⟨0, startRegs⟩ adv dst hwriter) (w + 1) n clock ≤ R) ∧ prepared := by
  have := (T.widthIteration_selects v r (k + 1) lvl N.width).nonempty
  obtain ⟨-, -, ha, hbits, -, hres, htime⟩ := hentry (layout).tier3Base
  -- The dimension is within the budget, and twice the budget is within the clock.
  have hticks := hscale.layout.time
  have hf := fits_iff.mp hscale.fits_four_mul_clock
  have hentryT : cartierEntryClock Tentry (TorusEntryInput.span (counterSpan (n * 2) sz n + 1)
        (Nat.clog 2 (2 * H + 1)) (Nat.clog 2 (colL + 1)) (Nat.clog 2 a))
        (region).pinsGuess.length ≤ budget ∧
      entryReservation (region).pinsGuess.length (sd (region).pinsGuess.length)
        (U (region).pinsGuess.length) (se (U (region).pinsGuess.length)) ≤ budget := by
    dsimp only [diagonalStaticRegion, StaticRegionInput.installWindows,
      StaticRegionInput.installOrbits, diagonalBaseInput, StaticRegionInput.installEntry]
    exact ⟨(Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left _ 3) _) _).trans htime, hres⟩
  -- Each serialized instruction occupies four words in addition to its public copy.
  have hb : (prog).length + (layout).adviceLen ≤
      diagonalVerifierBudget (prog).length pad (sz + n + (w + 1)) := by
    simp only [DiagonalLayout.adviceLen, DiagonalLayout.storeLen, DiagonalLayout.seedBase,
      diagonalLayout, diagonalVerifierBudget, diagonalWordsPtr] at hgraph hspan ⊢
    omega
  have hpack (adv : AdviceList) (hlen : adv.length = (layout).adviceLen) :=
    hcap startRegs adv (hlen.symm ▸ hb)
  refine ⟨hpack, diagonal_prepared e scalar fixed (widthRep T v lvl N.width) checker
    innerProcessor tally startRow emit addr sel cmp family alu n clock prog dst R sz
    (diagonalWordsPtr prog) (pad (sz + n + (w + 1))) (graphColumnAdviceWords B_e eAdv).length Rc
    (counterIndex (n * 2) sz n) axes B_e u S _ _ _ V_e seed circuit sd se U room hscale
    (hadm _ _ _ _) (hadv _ ((Nat.le_add_left ..).trans hb)) hentryT.1
    (fun a => Nat.size_le_size ((widths a).trans_le (paddedButterflyWidth_le Wd a))) hcheck hproc
    (vertexCount_fits T e emit addr sel cmp family alu dst pad hscale hwriter
      (hpack (List.replicate _ (0, 0)) List.length_replicate)) List.length_replicate hH
    (by omega) hL hbits hentryT.2⟩

include hlabel hS hR hBucket hRelay hLoc hscale hexp hBReady hRReady hcheck hproc in
/-- **The coefficient identity at a seed.** At a prepared run, for advice of the layout's length
whose processors fit in `R` rows, the number of checked records of the verifier diagram at a coded
exponent `μ`, modulo `p₀`, is `diagonalQueryWeight` at that advice and exponent: this is
`freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale` at the template network, with the
windows and the exponent bound of the prepared run. -/
private theorem coefficient_eq (red : CompressorMatrix.ReducesTo scalar
      (fun t => (tally.eval t : ZMod p₀)) (2 ^ (w + 1)))
    (ready : prepared) (adv : AdviceList) (hlen : adv.length = (layout).adviceLen)
    (hcap : packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
      ⟨0, startRegs⟩ adv dst hwriter) (w + 1) n clock ≤ R)
    (μ : Param (n * 2) sz n → Fin (colL + 1)) :
    ((wiringRecords sz (LinkerWords.diagramWords (verifierDiagram (src := 0)
      (augmentedExteriorSpec w n clock ⟨0, startRegs⟩) hscale.large (hscale.checker_fits hcheck)
      (hscale.processor_fits hproc) (augmentedReadOutputIndex rV (w + 1) n clock)
      (augmentedReadOutputIndex_injective rV (w + 1) n clock) hcap)) (codedExponent μ)).card :
        ZMod p₀) =
      (diagonalQueryWeight e scalar fixed widths emit addr sel cmp family alu n clock prog row adv
        dst checker innerProcessor R sz Rc startRow μ tally.eval P_loc : ZMod p₀) := by
  have hq := freeDiagramCoefficient_eq_localGuardFlatSum_of_diagonalScale T v e scalar
    label hlabel hS hR eBucket eRelay bucketMachine relayMachine hBucket hRelay
    emit addr sel cmp family alu w n clock prog ⟨0, startRegs⟩ adv dst
    (by linarith) hwriter checker innerProcessor 0 R row (diagonalOrigStartRow_getD _ _ _ _ _ _)
    P_loc hLoc hscale hcap (codedExponent μ)
    (fun a => lt_of_le_of_lt ((codedExponent_apply μ a).trans_le (Nat.le_of_lt_succ (μ a).isLt))
      ready.exponent)
    hBReady hRReady hcheck hproc hexp (fun ℓ _ => ready.windows adv hlen μ ℓ)
    widths fixed (((Equiv.refl _).prodCongr (BitString.equivFin _)).trans finProdFinEquiv)
    tally.eval (red.mono ?_)
  · rw [hlen] at hq
    exact hq
  rw [Fintype.card_congr
    (((Equiv.refl _).prodCongr (BitString.equivFin _)).trans finProdFinEquiv), Fintype.card_fin]
  exact Nat.succ_le_of_lt ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
    hscale.directory.totals)

include power hlabel hS hR hBucket hRelay generate machine entry htally hLoc hadm hscale hexp
  hBReady hRReady hcheck hproc hcost in
/-- **Both verifier identities at a diagonal seed.** Let the decision tables be prepared and
decided (`generate`, `machine`), let the grid have a positive power, let the Cartier entry be fixed
(`entry`), and let every scalar of the grid and of the tables occur in `scalar` with the labels
`label` (`hS`, `hR`, `hlabel`). Let the run of the program `fixedDiagonalProgram` have the scales
`DiagonalScale`, with the admission `DiagonalAdmission` at their constant and exponent, a tally
payload supplied at `p₀` (`htally`), the bucket and relay verifiers ready by the local clock `m`,
description headers of at most `hdrBound` bits, a writer that fits, and the Cartier budget
`budget` (`hcost`). Let `P_loc` count the accepting witnesses of every local job short enough for
its budget (`hLoc`), and let every network with the port widths expand through its width-level
plan into summands whose directory layouts have extent at most `Rc` (`hexp`).

Take the graph advice `eAdv` with equations `g` of total degree `S`, the exponent bound
`colL = R * (2 * n - 1)` and the index bound `H = 4 * (colL + S + 2)`. At a seed where the
Frobenius exponent `u`, the field `F_e` and the prime `p₀` have the stated sizes, `S` is at most
`2 * n` per parse parameter, the advice words
fit their budget, the processors of the verifier fit in `R` rows for every advice within the
verifier's budget `lim`, the clock pays for the advice up to `lim`, and every padded store has
advice that writes its description at every target, there are start registers that fit the word
for which the diagonal verifier has both identities of `DiagonalOutput` at the seed. -/
theorem exists_diagonal_output_at :
    let h := counterSpan (n * 2) sz n
    let g := eAdv.equations
    let S := ∑ i, (g i).totalDegree
    let colL := Fintype.card (Fin R) * (2 * n - 1)
    let H := 4 * (colL + S + 2)
    let D := graphDisplacementFieldBudget (n * 2) sz n
    let M := sz + n + (w + 1)
    let lim := diagonalVerifierBudget (prog).length pad M
    ∀ seed : Index (Param (n * 2) sz n) (Fin a) H,
      p₀ ^ u ≤ Nat.card F_e * max 1 ((2 * n + 1) ^ (h + 1) * ((h + 2) * H + S)) →
      S ≤ h * (2 * n) → Nat.card F_e ≤ p₀ * max D 1 →
      Nat.clog 2 p₀ ≤ columnPrimeBits M →
      (graphColumnAdviceWords B_e eAdv).length ≤ columnAdviceBudget M →
      (∀ (regs : Fin rV → ℕ) (adv : AdviceList), (prog).length + adv.length ≤ lim →
        packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n clock prog
          ⟨0, regs⟩ adv dst hwriter) (w + 1) n clock ≤ R) →
      (∀ words : List (Fin (2 ^ (w + 1))), words.length = pad M →
        let store := diagonalStore n R sz colL prog words (counterIndex (n * 2) sz n) seed B_e eAdv
        ∀ target : Index (Param (n * 2) sz n) (Fin a) H,
          let input := description store (counterIndex (n * 2) sz n) target
          ∃ advice : AdviceList,
            advice.length = input.length ∧ (∀ x ∈ advice, Fits (w + 1) x.1.val) ∧
            advice.map (·.1.val) = List.range advice.length ∧ advice.map (·.2.val) = input) →
      (∀ len ≤ lim, 100000 * (w + 1 + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16) →
      ∃ regs : Fin rV → ℕ, (∀ j, Fits (w + 1) (regs j)) ∧
        DiagonalOutput emit addr sel cmp family alu B_e (counterIndex (n * 2) sz n) g u prog regs
          dst hwriter checker innerProcessor P_loc R S colL H seed := by
  intro h g S colL H D M lim seed hu hS' hgrid hprime hgraph hcap hwrites hadv
  -- The parser's clock bounds the exponents and the index.
  have hspan : counterSpan (n * 2) sz n ≤ columnParameterBudget M :=
    counterSpan_eq_card .. ▸ card_signedColumnParam_le (by omega) (by omega)
  have hS_clock : S ≤ clock :=
    hS'.trans <| ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (by omega : 2 * n ≤ 6 * n + 144)
      (hspan.trans (by simp only [lim, M, diagonalVerifierBudget]; omega)))).trans <|
      (Nat.le_mul_of_pos_left _ (by positivity)).trans <|
        (hadv lim le_rfl).trans (Nat.div_le_self _ _)
  obtain ⟨hL, hH⟩ : colL < 2 ^ (w + 1) ∧ 2 * H < 2 ^ (w + 1) := by
    simpa only [colL, H, Fintype.card_fin] using hscale.index_lt_two_pow hS_clock
  -- The field dimension fits the grid width through the prime and the field size.
  have hdim : a ≤ columnGridWidth M :=
    (Cslib.ForMathlib.Module.Basis.le_clog_two_natCard B_e).trans <| (Nat.clog_mono_right 2
      hgrid).trans <| (Nat.clog_mul_le 2 _ _).trans <| (Nat.add_le_add hprime
        (clog_graphDisplacementFieldBudget_le _ _ _)).trans (signedColumn_gridBits_le (by omega)
          (by omega))
  -- Use the entry code for this exponent and seed, with the budget fixed before either.
  obtain ⟨axes, b_e, V_e, circuit, hpow, -, -, hcode, hcir⟩ :=
    exists_diagonal_entry_code (H := H) (S := S) (u := u) (counterIndex (n * 2) sz n) B_e eAdv
      hgrid hu
  -- A template network with the port widths fixes one selection of summands.
  let N : (lvl).Network K := ⟨paddedButterflyWidth Wd, fun _ _ => 0, fun _ _ _ _ => rfl⟩
  obtain ⟨Msel, decision, fixed, -, -⟩ := hexp N fun _ => rfl
  obtain ⟨tally, valid, room, red⟩ := htally
  obtain ⟨hpack, ready⟩ := seed_prepared T v e scalar emit addr sel cmp family alu dst checker
    innerProcessor B_e eAdv pad hadm hscale hcheck hproc hwriter fixed (fun _ => rfl) tally axes
    V_e seed circuit room (hcost (R := Fintype.card (Fin R)) B_e axes V_e seed circuit hL hS'
      hprime hdim hpow hcode) hgraph hcap hadv hspan hH hL
  refine ⟨_, ready.registers, ?_⟩
  -- Both sides of the diagonal argument, for a single choice of graph advice.
  choose adv halen haddr haddrs hvals using fun src =>
    hwrites (padWords (w + 1) (pad M) (packStaticRegion _).rawWords ready.static)
      (padWords_length ..) src
  have hlen (src) : (adv src).length = (layout).adviceLen := by
    simp only [halen, description, List.length_append, List.length_ofFn, DiagonalLayout.adviceLen,
      diagonalStore_serialize_length, padWords_length]
    rfl
  refine ⟨adv, fun src μ => (diagonalQueryWeight e scalar fixed (fun _ => rfl) emit addr sel cmp
    family alu n clock prog row (adv src) dst checker innerProcessor R sz Rc startRow μ
    tally.eval P_loc : ZMod p₀), fun src =>
    Probe.adviceMemory_zero _ fun x hx => (fits_iff.mp (haddr src x hx)).ne, ?_⟩
  simp only [Probe.adviceMemory_of_range _ (haddrs _), hvals]
  refine ⟨fun target => ?_, fun src => hpack (adv src) (hlen src), fun src _ _ _ μ =>
    coefficient_eq T v e scalar label hlabel hS hR eBucket eRelay bucketMachine relayMachine
      hBucket hRelay emit addr sel cmp family alu dst checker innerProcessor P_loc B_e eAdv pad hLoc
      hscale hexp hBReady hRReady hcheck hproc hwriter fixed (fun _ => rfl) tally axes V_e seed
      circuit red ready (adv src) (hlen src) _ μ⟩
  have hq := congrArg (Int.cast : ℤ → ZMod p₀)
    (diagonal_column_queries e scalar fixed tally startRow checker innerProcessor emit addr sel
      cmp family alu n clock prog dst R sz (pad M) (graphColumnAdviceWords B_e eAdv).length Rc
      axes B_e u S _ _ _ V_e seed circuit sd se U generate machine power decision
      (fun _ => rfl) valid entry hscale hcheck hproc ready g target
      (fun src _ z guess => hcir src target _ z guess)
      (Nat.le_pow_clog Nat.one_lt_two _) (Nat.le_pow_clog Nat.one_lt_two _) B_e eAdv adv hlen
      haddrs hvals (fun src => vertexCount_fits T e emit addr sel cmp family alu dst pad hscale
        hwriter (hpack (adv src) (hlen src))) P_loc)
  push_cast at hq ⊢
  exact hq

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
