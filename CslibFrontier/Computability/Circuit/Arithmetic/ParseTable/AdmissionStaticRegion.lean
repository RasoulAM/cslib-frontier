/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DecisionAdmissionDirectory
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardTailColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead

/-!
# Admitting the guessed iteration from the static region

The local guard tail `LocalGuardTail.tailCodeWith` runs an admission program with the thirteen
words of the admission header `LocalGuardTail.AdmCfg` in its input registers. The diagonal
verifier uses `AdmissionAndDirectory.code` there. `packStaticRegion` stores that header and the
two tables the admission reads: the initial registers of `DecisionRoot.program` and the stage
table of the iteration.

This file wires the admission into the tail and runs it on the packed static region. The header
supplies the addresses: the guessed bit string at `cBBase`, the directory at `dirBase`, the payload
at `payBase` and the width and start tables at `widthBase` and `startBase`. The order of the
regions of the memory map, the bounds of the packed tables (`packStaticRegion_bounds`) and the fit
of the copied bit string (`AdmissionAndDirectory.source_fits`) give the end bounds, the
disjointness facts and the fits of the width and start tables that `AdmissionAndDirectory.exec`
asks for.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.admIn`: the input
  registers of `AdmissionAndDirectory.code`, in the order of the words of `LocalGuardTail.AdmCfg`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.fixedDiagonalProgram`: the program of the
  diagonal verifier, the prologue of `NativeJobColumnSingleton.program` followed by the local
  guard tail with `AdmissionAndDirectory.code` as its admission.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.exec_packStaticRegion`:
  started with the admission header of a packed static region in its input registers, `code`
  returns whether the iteration decoder accepts the guessed bit string and the directory passes
  the public test. On acceptance it also returns the cheaper layouts of the accepted iteration and
  writes the width and start tables of the directory. It changes no memory below `widthBase`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

namespace AdmissionAndDirectory

variable {K D : Type} [Fintype D]

/-- The input registers of `code` in the order of the words of `LocalGuardTail.AdmCfg`: the
parameter registers `pCBBase` to `pRcReg`. -/
def admIn (T : BlockTables K D) (i t : Params) (extra : ℕ) : Fin 13 → Fin (regs T i t extra) :=
  fun j => hi T i t extra (Fin.castLE (by decide) j)

/-- `admIn` is injective: distinct words of the admission header go to distinct registers. -/
theorem admIn_injective (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (admIn T i t extra) :=
  (Fin.natAdd_injective 16 (regCount T i t extra)).comp (Fin.castLE_injective _)

end AdmissionAndDirectory

/-- The program of the diagonal verifier: the prologue of `NativeJobColumnSingleton.program`, then
the local guard tail with the tally `tally`, the admission `AdmissionAndDirectory.code` with its
input registers `AdmissionAndDirectory.admIn` and its outputs `pOkOut` and `pLamOut`, and the
Cartier entry `cartierCode`. -/
@[expose] def fixedDiagonalProgram {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra rCartier : ℕ}
    (tally : LocalGuardTail.TallyCode
      (LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier))
    (prep : Code .exact (23 + ((14 + extra) + 2)))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js))
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier) :
    List (RegisterTrace.Jobs.Instruction .exact
      (LocalGuardTail.totalRegs (AdmissionAndDirectory.regs T i t extra) rCartier)) :=
  NativeJobColumnSingleton.program
    (LocalGuardTail.tailCodeWith tally (AdmissionAndDirectory.code T e prep shrink)
      (AdmissionAndDirectory.admIn T i t extra)
      (AdmissionAndDirectory.hi T i t extra AdmissionAndDirectory.pOkOut)
      (AdmissionAndDirectory.hi T i t extra AdmissionAndDirectory.pLamOut)
      cartierCode cartierCfgReg cartierOut)

namespace AdmissionAndDirectory

variable {K D : Type} [Fintype D]

/-- `code` on the static region `packStaticRegion inp`, for an iteration of `k + 1` visits whose
decision writes its packing configurations at `cfg`. The input registers hold the admission header
of the region. The region's table of initial registers starts with those of `DecisionRoot.program`,
and its stage table is that of the iteration. Memory holds both tables at the addresses that the
header stores, the guessed bit string `tape` at `cBBase`, and the directory `dir` at `dirBase` with
its payload at `payBase`. Then `code` returns in `pOkOut` whether the iteration decoder accepts the
candidate that `tape` encodes and `dir` passes the public test. If the decoder accepts, it returns
in `pLamOut` the cheaper layouts of the accepted iteration and writes the widths and slice starts
of `dir` at `widthBase` and `startBase`. It changes no memory below `widthBase`.

The header stores the decision's guess length as `G`. The region ends at or below `cfg`, tier 3
starts at or below `cfg`, and the copy target `srcAddr` of the header is at or after the packing
configurations. The word size `w` satisfies the premises of `DecisionRoot.program_exec` and the
premises of the two scans that the memory map does not give. -/
theorem exec_packStaticRegion [CommSemiring K] [DecidableEq D] (T : BlockTables K D)
    (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra per : ℕ}
    {prep : Code .exact (23 + ((14 + extra) + 2))} (generate : PrepProgram T i t extra per prep)
    {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    (machine : Decides i t shrink T.degrees.tail) (power : 0 < T.grid.power)
    (inp : StaticRegionInput) {cfg r k W w : ℕ}
    (N : (paddedButterflyLevel (T.inputLanes_two_le v.degrees_ne_nil r (k + 1)
      (Nat.zero_lt_succ k)) (2 ^ T.degrees.headD T.port)).Network K)
    (widths : ∀ a, N.width a = paddedButterflyWidth W a) {I : Type}
    {F : I → Level (T.outputBases (k + 1) (T.inputLanes r (k + 1))) (2 ^ T.degrees.headD T.port) r}
    {M : (idx : I) → (F idx).Network K}
    {paths : (idx : I) → BlockTables.VertexIteration T r (k + 1) _ (F idx)}
    {decoder : SelectionDecoder (T.IterationTape r (k + 1) (T.inputLanes r (k + 1))) I}
    (decision : T.IterationDecision v r (k + 1) _ N I F M paths decoder)
    (width : Nat.clog 2 (W + 1) + (k + 1) * Nat.clog 2 (T.fieldGrowth + 1) ≤ w)
    (seed : Fits w ((W + 2) * (T.fieldGrowth + 1) ^ (k + 1)))
    (grid : ∀ z, Fits w (T.grid.shape z).bound)
    (writer : Fits w (writerCapacity T i t (stateAt T i t inp.srcAddr r (k + 1) W)))
    (table : Fits w (tableBound T r (stateAt T i t inp.srcAddr r (k + 1) W).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t inp.srcAddr r (k + 1) W).cursor
      (stateAt T i t inp.srcAddr r (k + 1) W).raw))
    (tape : BitString (guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W))
    (dir : DirectoryTape.Rec inp.outB inp.deg inp.r inp.qDir inp.Rc)
    (x : Data (regs T i t extra))
    (hRegs : ∀ j : Fin 13, x.regs (admIn T i t extra j) = (packStaticRegion inp).acfg.valAt j)
    (hG : inp.G = guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W)
    (hInit : List.ofFn (programInitial T i t extra cfg inp.srcAddr r k W (fun _ => 0)).regs <+:
      inp.initTab)
    (hStages : inp.stages = iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
      (stateAt T i t inp.srcAddr r (k + 1) W).cursor)
    (hInitMem : Block.HoldsList (packStaticRegion inp).acfg.initTab inp.initTab x.mem)
    (hStageMem :
      Block.HoldsList (packStaticRegion inp).acfg.stageTab (Block.pairWords inp.stages) x.mem)
    (hTape : ∀ q, x.mem (inp.cBBase + q.val) = (tape q).toNat)
    (hDirMem : ∀ (a : Arc inp.outB inp.deg inp.r) (j : Fin inp.qDir),
      x.mem (inp.dirBase + ((arcNumber inp.outB inp.deg inp.r a).val * inp.qDir + j.val)) =
        (dir.1 a j).toNat)
    (hPayMem : ∀ q : Fin inp.Rc, x.mem (inp.payBase + q.val) = (dir.2 q).toNat)
    (hMemFit : ∀ a, Fits w (x.mem a))
    (hend : inp.topPtr + (packStaticRegion inp).rawWords.length ≤ cfg)
    (hcfg : inp.tier3Base ≤ cfg) (configuration : cfg + 28 * (k + 1) ≤ inp.srcAddr)
    (hFitStages :
      let s := stateAt T i t inp.srcAddr r (k + 1) W
      let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor
      ∀ m : Fin stages.length, Fits w (stages[m.val].2 *
        (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2)))
    (hQ : inp.qDir ≤ w) (hFitTot : Fits w (inp.E * 2 ^ inp.qDir)) :
    let candidate := ((iterationBits T e T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W).symm
      tape).val
    ∃ y, ExecWithin w (code T e prep shrink) x y
        (ticks T i t extra per inp.srcAddr r k W inp.E inp.qDir inp.Rc) ∧
      y.regs (hi T i t extra pOkOut) =
        (decide ((decoder.read candidate).isSome ∧ DirectoryTape.PubOK dir)).toNat ∧
      (∀ idx, decoder.read candidate = some idx →
        y.regs (hi T i t extra pLamOut) = BitString.lsbValue (paths idx).layouts.flatten ∧
        (∀ q : Fin inp.E, y.mem (inp.widthBase + q.val) =
          DirectoryTape.width dir ((arcNumber inp.outB inp.deg inp.r).symm q)) ∧
        (∀ q : Fin inp.E, y.mem (inp.startBase + q.val) =
          ((DirectoryTape.layout (DirectoryTape.width dir)).slice
            ((arcNumber inp.outB inp.deg inp.r).symm q)).start)) ∧
      ∀ a < inp.widthBase, y.mem a = x.mem a := by
  intro candidate
  have bd := packStaticRegion_bounds inp
  have hSrcFit := source_fits T i t table
  have hInitLen : regCount T i t extra ≤ inp.initTab.length :=
    (List.length_ofFn (f := (programInitial T i t extra cfg inp.srcAddr r k W
      fun _ => 0).regs)).ge.trans hInit.length_le
  have hStageLen : inp.stages.length = (k + 1) * T.degrees.length :=
    hStages ▸ length_iterationLayoutStages ..
  have hGuard : inp.payBase + inp.Rc = inp.widthBase := inp.payBase_add_Rc
  have hPay : inp.payBase = inp.dirBase + inp.E * inp.qDir := rfl
  have hDirLen : inp.E * inp.qDir = inp.outB * inp.deg * 2 ^ inp.r * inp.qDir := rfl
  have hE : inp.E = inp.outB * inp.deg * 2 ^ inp.r := rfl
  have hStart : inp.startBase = inp.widthBase + inp.E := rfl
  have hT3 : inp.tier3Base = inp.startBase + inp.E := rfl
  have hCB : inp.cBBase + inp.G = inp.dirBase := rfl
  have hInitEnd := bd.initTabEnd
  have hStageEnd := bd.stageTabEnd
  obtain ⟨y, run, ok, admit, frame⟩ := exec T v e generate machine power N widths decision width
    seed grid writer table tape dir (tapeBase := inp.cBBase)
    (initTab := (packStaticRegion inp).acfg.initTab)
    (stageTab := (packStaticRegion inp).acfg.stageTab)
    (dirBase := inp.dirBase) (payBase := inp.payBase) (widthBase := inp.widthBase)
    (startBase := inp.startBase) x (hRegs 0) (hRegs 1) ((hRegs 2).trans hG) (hRegs 3) (hRegs 4)
    ((hRegs 5).trans hStageLen) (hRegs 6) (hRegs 7) (hRegs 8) (hRegs 9) (hRegs 10) (hRegs 11)
    (hRegs 12) hTape
    (fun j => by
      have hj : j.val < (List.ofFn
          (programInitial T i t extra cfg inp.srcAddr r k W (fun _ => 0)).regs).length :=
        (List.length_ofFn (f := _)).symm ▸ j.isLt
      rw [hInitMem.get j.val (hj.trans_le hInit.length_le), ← hInit.getElem hj, List.getElem_ofFn]
      rfl)
    (Block.holdsList_pairs_iff.mp (hStages ▸ hStageMem)) hDirMem hPayMem hMemFit
    (by omega) (by omega) configuration (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hFitStages hQ
    (by fits) (by fits) hFitTot
  exact ⟨y, run, ok, admit, fun a ha => frame a (by omega) (Or.inl ha) (Or.inl (by omega))⟩

end AdmissionAndDirectory

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
