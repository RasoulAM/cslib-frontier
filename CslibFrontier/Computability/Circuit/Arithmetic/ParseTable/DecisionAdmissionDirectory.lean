/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionRun
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalAdmissionScans
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionLayoutStages
public import CslibFrontier.Computability.WordRAM.RegisterLoad
public import CslibFrontier.Computability.WordRAM.CopyExact
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Admitting a guessed iteration and checking its directory

A local job guesses a bit string that encodes a weighted iteration, and a directory tape. This file
puts the native decision of the iteration and the two scans of `NativeLocalAdmissionScans` into one
fixed exact-basis WordRAM program, `AdmissionAndDirectory.code`. Its sizes do not depend on the
input: the addresses of the bit string, the directory, the payload and the tables are runtime
arguments in sixteen parameter registers.

The program copies the bit string to the address right after the packing configurations, loads
the initial registers of `BinaryLane.ButterflyRoot.DecisionRoot.program` from a public table with
`Cslib.WordRAM.RegisterLoad.code`, and runs that program. On acceptance it runs the layout scan
over the stage table of the iteration, which reads the supply widths that the decision retains, and
then the directory scan. On rejection it returns zeros.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.code`: the program.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.regs`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.hi`: its register
  count and its sixteen parameter and output registers.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.ticks`: its step
  budget.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.exec`: the program
  returns whether the iteration decoder accepts the guessed bit string and the directory passes
  the public test. On acceptance it also returns the cheaper layouts of the accepted iteration and
  writes the width and slice-start tables of the directory. It changes no other memory below the
  packing configurations.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory.staticTables_fit`:
  the initial registers of the decision and the stage words of the iteration fit when the table
  bound of the iteration does.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot.DecisionRoot

variable {K D : Type} [Fintype D]

/-- The registers of `code`: the `DecisionRoot.regCount` registers of `DecisionRoot.program`, which
the array copy and the two scans reuse, and sixteen parameter and output registers. -/
@[expose] def regs (T : BlockTables K D) (i t : Params) (extra : ℕ) : ℕ :=
  regCount T i t extra + 16

private def low (T : BlockTables K D) (i t : Params) (extra : ℕ)
    (r : Fin (regCount T i t extra)) : Fin (regs T i t extra) :=
  r.castAdd 16

/-- The `j`-th parameter or output register of `code`, after the low bank. -/
@[expose] def hi (T : BlockTables K D) (i t : Params) (extra : ℕ)
    (j : Fin 16) : Fin (regs T i t extra) :=
  Fin.natAdd (regCount T i t extra) j

/-- Parameter: the address of the guessed bit string. -/
abbrev pCBBase : Fin 16 := 0
/-- Parameter: the address the bit string is copied to, at or after the packing configurations. -/
abbrev pSrcAddr : Fin 16 := 1
/-- Parameter: the length of the bit string. -/
abbrev pGLen : Fin 16 := 2
/-- Parameter: the address of the initial registers of `DecisionRoot.program`. -/
abbrev pInitTab : Fin 16 := 3
/-- Parameter: the address of the stage table. -/
abbrev pStageTab : Fin 16 := 4
/-- Parameter: the number of stages. -/
abbrev pStageCnt : Fin 16 := 5
/-- Parameter: the address of the directory words. -/
abbrev pDirBase : Fin 16 := 6
/-- Parameter: the address of the payload. -/
abbrev pPayBase : Fin 16 := 7
/-- Parameter: the address of the width table. -/
abbrev pWidthBase : Fin 16 := 8
/-- Parameter: the address of the slice-start table. -/
abbrev pStartBase : Fin 16 := 9
/-- Parameter: the number of directory words. -/
abbrev pECnt : Fin 16 := 10
/-- Parameter: the bit length of a directory word. -/
abbrev pQReg : Fin 16 := 11
/-- Parameter: the length of the payload. -/
abbrev pRcReg : Fin 16 := 12
/-- Scratch: the constant `1` of the loader, then `0` for the verdict test. -/
private abbrev pZero : Fin 16 := 13
/-- Output: whether the bit string is admitted and the directory passes the public test. -/
abbrev pOkOut : Fin 16 := 14
/-- Output: the cheaper layouts of the admitted iteration, least significant bit first. -/
abbrev pLamOut : Fin 16 := 15

private def embLow (T : BlockTables K D) (i t : Params) (extra m : ℕ)
    (hm : m ≤ regCount T i t extra := by simp only [regCount]; omega) :
    Fin m → Fin (regs T i t extra) :=
  fun r => low T i t extra (Fin.castLE hm r)

private theorem low_inj (T : BlockTables K D) (i t : Params) (extra : ℕ) :
    Function.Injective (low T i t extra) :=
  Fin.castAdd_injective _ _

private theorem embLow_inj (T : BlockTables K D) (i t : Params) (extra m : ℕ)
    (hm : m ≤ regCount T i t extra) :
    Function.Injective (embLow T i t extra m hm) :=
  (low_inj T i t extra).comp (Fin.castLE_injective hm)

section Programs

variable (T : BlockTables K D) (i t : Params) (extra : ℕ)

private def copySetup : Code .exact (regs T i t extra) :=
  .seq (.op (.copy ((embLow T i t extra 7) ArrayCopy.src) (hi T i t extra pCBBase)))
    (.seq (.op (.copy ((embLow T i t extra 7) ArrayCopy.dst) (hi T i t extra pSrcAddr)))
      (.op (.copy ((embLow T i t extra 7) ArrayCopy.len) (hi T i t extra pGLen))))

/-- Copy the bit string, then load the initial registers of `DecisionRoot.program`. -/
private def prelude : Code .exact (regs T i t extra) :=
  .seq (copySetup T i t extra)
    (.seq (ArrayCopy.exactProgram.rename (embLow T i t extra 7))
      (.seq (.op (.const (hi T i t extra pZero) 1))
        (RegisterLoad.code (hi T i t extra pInitTab) (hi T i t extra pZero) (low T i t extra))))

private def scanSetup : Code .exact (regs T i t extra) :=
  .seq (.op (.copy ((embLow T i t extra 17) LayoutScan.tabPtr) (hi T i t extra pStageTab)))
    (.op (.copy ((embLow T i t extra 17) LayoutScan.count) (hi T i t extra pStageCnt)))

private def dirSetup : Code .exact (regs T i t extra) :=
  .seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.dirPtr) (hi T i t extra pDirBase)))
    (.seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.payPtr) (hi T i t extra pPayBase)))
      (.seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.wPtr) (hi T i t extra pWidthBase)))
        (.seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.sPtr)
            (hi T i t extra pStartBase)))
          (.seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.eCnt) (hi T i t extra pECnt)))
            (.seq (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.qReg)
                (hi T i t extra pQReg)))
              (.op (.copy ((embLow T i t extra 25) DirectoryPrefix.rcReg)
                (hi T i t extra pRcReg))))))))

private def admitBranch : Code .exact (regs T i t extra) :=
  .seq (scanSetup T i t extra)
    (.seq (LayoutScan.code.rename (embLow T i t extra 17))
      (.seq (.op (.copy (hi T i t extra pLamOut) ((embLow T i t extra 17) LayoutScan.lamAcc)))
        (.seq (dirSetup T i t extra)
          (.seq (DirectoryPrefix.code.rename (embLow T i t extra 25))
            (.op (.copy (hi T i t extra pOkOut)
              ((embLow T i t extra 25) DirectoryPrefix.ok)))))))

private def rejectBranch : Code .exact (regs T i t extra) :=
  .seq (.op (.const (hi T i t extra pOkOut) 0)) (.op (.const (hi T i t extra pLamOut) 0))

end Programs

/-- Copy the guessed bit string after the packing configurations, load the initial registers of
`DecisionRoot.program` and run it. If it accepts, run the layout scan and the directory scan;
otherwise return zeros. -/
def code (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra : ℕ}
    (prep : Code .exact (23 + ((14 + extra) + 2)))
    (shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)) :
    Code .exact (regs T i t extra) :=
  .seq (.seq (prelude T i t extra)
      ((DecisionRoot.program T e prep shrink).rename (low T i t extra)))
    (.seq (.op (.const (hi T i t extra pZero) 0))
      (.branch (.lt (hi T i t extra pZero) (low T i t extra (DecisionRoot.flag T i t extra)))
        (admitBranch T i t extra) (rejectBranch T i t extra)))

/-- The step budget of `code` for an iteration of `k + 1` visits with `r` final lanes and initial
width bound `W`, the bit string copied to `src`, `E` directory words of `qDir` bits and a payload
of `Rc` bits: the copy of the bit string, the load, `DecisionRoot.programTime`, the two scans and
22 further steps. -/
@[expose] def ticks (T : BlockTables K D) (i t : Params) (extra per src r k W E qDir Rc : ℕ) : ℕ :=
  7 * guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W +
    2 * regCount T i t extra + programTime T i t per src r k W +
    LayoutScan.ticks ((iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
      (stateAt T i t src r (k + 1) W).cursor).map Prod.snd) +
    DirectoryPrefix.ticks E qDir Rc + 22

private theorem hi_ne_low {T : BlockTables K D} {i t : Params} {extra : ℕ}
    (r : Fin (regCount T i t extra)) (j : Fin 16) : hi T i t extra j ≠ low T i t extra r :=
  Fin.ne_of_val_ne (by
    have := r.isLt
    simp only [hi, low, Fin.val_natAdd, Fin.val_castAdd]
    omega)

private theorem hi_ne_embLow {T : BlockTables K D} {i t : Params} {extra m : ℕ}
    {hm : m ≤ regCount T i t extra} (r : Fin m) (j : Fin 16) :
    hi T i t extra j ≠ embLow T i t extra m hm r :=
  hi_ne_low _ j

private theorem embLow_ne_hi {T : BlockTables K D} {i t : Params} {extra m : ℕ}
    {hm : m ≤ regCount T i t extra} (j : Fin 16) (r : Fin m) :
    embLow T i t extra m hm r ≠ hi T i t extra j :=
  (hi_ne_embLow r j).symm

private theorem hi_ne_of_ne {T : BlockTables K D} {i t : Params} {extra : ℕ}
    {j₁ j₂ : Fin 16} (hne : j₁ ≠ j₂) : hi T i t extra j₁ ≠ hi T i t extra j₂ :=
  (Fin.natAdd_injective 16 (regCount T i t extra)).ne hne

local macro "adm_arg" : tactic =>
  `(tactic| (
    try simp only [Data.comap_regs]
    wram_simp (disch := first
      | exact hi_ne_embLow _ _ | exact embLow_ne_hi _ _ | apply hi_ne_of_ne; decide
      | apply (embLow_inj _ _ _ _ _ _).ne; decide)
    try simp_all
    try (first | rfl | exact Or.inl rfl)))

/-- The prelude copies the bit string from `tapeBase` to `src` and loads `init` from `initTab`
into the low bank. It keeps every parameter register but the load pointer and the scratch. -/
private theorem prelude_exec {T : BlockTables K D} {i t : Params} {extra : ℕ}
    (init : Fin (regCount T i t extra) → ℕ) {tapeBase src G initTab w : ℕ}
    (x : Data (regs T i t extra))
    (hCB : x.regs (hi T i t extra pCBBase) = tapeBase)
    (hSrc : x.regs (hi T i t extra pSrcAddr) = src)
    (hGLen : x.regs (hi T i t extra pGLen) = G)
    (hInitTab : x.regs (hi T i t extra pInitTab) = initTab)
    (hInitMem : ∀ j : Fin (regCount T i t extra), x.mem (initTab + j.val) = init j)
    (hTapeEnd : tapeBase + G ≤ src) (hInitEnd : initTab + regCount T i t extra ≤ src)
    (hFit : Fits w (src + G)) (h1 : Fits w 1) :
    ∃ y, ExecWithin w (prelude T i t extra) x y (7 * G + 2 * regCount T i t extra + 9) ∧
      y.mem = ArrayCopy.copyPrefix x.mem tapeBase src G ∧
      (∀ j, y.regs (low T i t extra j) = init j) ∧
      ∀ j, j ≠ pInitTab → j ≠ pZero → y.regs (hi T i t extra j) = x.regs (hi T i t extra j) := by
  have hFitTape : Fits w (tapeBase + G) := by fits
  wram_exec [prelude, copySetup, hCB, hSrc, hGLen]
  wram_call (ArrayCopy.exec_exact_with_registers _ h1 (by adm_arg) (by adm_arg)
      (by adm_arg))
    renamed (embLow_inj T i t extra 7 _) with z2 ⟨⟨hCopy, -⟩, hFrame2⟩
  have hHi2 (j : Fin 16) : z2.regs (hi T i t extra j) = x.regs (hi T i t extra j) := by
    rw [hFrame2 _ (embLow_ne_hi j)]
    wram_simp (disch := exact hi_ne_embLow _ _)
  replace hCopy : z2.mem = ArrayCopy.copyPrefix x.mem tapeBase src G := by
    rw [hCopy]
    adm_arg
  wram_exec *
  wram_call (RegisterLoad.exec (hi T i t extra pInitTab) (hi T i t extra pZero) (low T i t extra) _
      (low_inj T i t extra) (fun r => (hi_ne_low r _).symm) (fun r => (hi_ne_low r _).symm)
      (hi_ne_of_ne (by decide)) (by adm_arg)
      (by rw [Data.set_regs_of_ne (hi_ne_of_ne (by decide)), hHi2, hInitTab]
          fits))
    with z4 ⟨hm4, -, hLoaded, hFrame4⟩
  simp only [Data.set_mem, hCopy] at hm4 hLoaded
  refine ⟨by simp only [Data.set_regs_self]; omega, hm4, fun j => ?_, fun j hj hz => ?_⟩
  · rw [hLoaded, Data.set_regs_of_ne (hi_ne_of_ne (by decide)), hHi2, hInitTab,
      ArrayCopy.copyPrefix_outside (by have := j.isLt; omega), hInitMem]
  · rw [hFrame4 _ (hi_ne_of_ne hj) (fun r => (hi_ne_low r _).symm),
      Data.set_regs_of_ne (hi_ne_of_ne hz), hHi2]

/-- The admitting branch runs the layout scan over `stages` and the directory scan. -/
private theorem admitBranch_exec {T : BlockTables K D} {i t : Params} {extra : ℕ}
    {outB deg r qDir Rc : ℕ} (stages : List (ℕ × ℕ)) (Wmax : ℕ) (expected : List Bool)
    (dir : DirectoryTape.Rec outB deg r qDir Rc)
    {stageTab dirBase payBase widthBase startBase w : ℕ} (z : Data (regs T i t extra))
    (hStageTab : z.regs (hi T i t extra pStageTab) = stageTab)
    (hStageCnt : z.regs (hi T i t extra pStageCnt) = stages.length)
    (hDirBase : z.regs (hi T i t extra pDirBase) = dirBase)
    (hPayBase : z.regs (hi T i t extra pPayBase) = payBase)
    (hWidthBase : z.regs (hi T i t extra pWidthBase) = widthBase)
    (hStartBase : z.regs (hi T i t extra pStartBase) = startBase)
    (hECnt : z.regs (hi T i t extra pECnt) = outB * deg * 2 ^ r)
    (hQReg : z.regs (hi T i t extra pQReg) = qDir)
    (hRcReg : z.regs (hi T i t extra pRcReg) = Rc)
    (hStageRows : StageRows stages Wmax expected z.mem)
    (hStageMem : ∀ m : Fin stages.length,
      z.mem (stageTab + 2 * m.val) = stages[m.val].1 ∧
      z.mem (stageTab + 2 * m.val + 1) = stages[m.val].2)
    (hDirMem : ∀ (a : Arc outB deg r) (j : Fin qDir),
      z.mem (dirBase + ((arcNumber outB deg r a).val * qDir + j.val)) = (dir.1 a j).toNat)
    (hPayMem : ∀ q : Fin Rc, z.mem (payBase + q.val) = (dir.2 q).toNat)
    (hFitTab : Fits w (stageTab + 2 * stages.length))
    (hFitStages : ∀ m : Fin stages.length,
      Fits w (stages[m.val].1 + 8 * stages[m.val].2) ∧
      Fits w (stages[m.val].2 * (41 * Wmax ^ 2)))
    (hFit20 : Fits w 20) (hFitLamPow : Fits w (2 ^ stages.length)) (hQ : qDir ≤ w)
    (hFitPay : Fits w (payBase + Rc)) (hFitW : Fits w (widthBase + outB * deg * 2 ^ r))
    (hFitS : Fits w (startBase + outB * deg * 2 ^ r))
    (hFitTot : Fits w (outB * deg * 2 ^ r * 2 ^ qDir))
    (hDirW : dirBase + outB * deg * 2 ^ r * qDir ≤ widthBase)
    (hDisjPayW : payBase + Rc ≤ widthBase ∨ widthBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjPayS : payBase + Rc ≤ startBase ∨ startBase + outB * deg * 2 ^ r ≤ payBase)
    (hDisjWS : widthBase + outB * deg * 2 ^ r ≤ startBase ∨
      startBase + outB * deg * 2 ^ r ≤ widthBase) :
    let E := outB * deg * 2 ^ r
    ∃ y, ExecWithin w (admitBranch T i t extra) z y
        (LayoutScan.ticks (stages.map Prod.snd) + DirectoryPrefix.ticks E qDir Rc + 11) ∧
      y.regs (hi T i t extra pOkOut) = (decide (DirectoryTape.PubOK dir)).toNat ∧
      y.regs (hi T i t extra pLamOut) = BitString.lsbValue expected ∧
      (∀ q : Fin E, y.mem (widthBase + q.val) =
        DirectoryTape.width dir ((arcNumber outB deg r).symm q)) ∧
      (∀ q : Fin E, y.mem (startBase + q.val) =
        ((DirectoryTape.layout (DirectoryTape.width dir)).slice
            ((arcNumber outB deg r).symm q)).start) ∧
      (∀ a, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = z.mem a) := by
  intro E
  obtain ⟨wStage, hWMem, hWBnd, hWLay⟩ := hStageRows
  wram_exec [admitBranch, scanSetup, hStageTab, hStageCnt]
  wram_call (LayoutScan.exec stageTab stages wStage Wmax _
      (by adm_arg) (by simp only [Data.comap_regs, Data.set_regs_self])
      hStageMem hWMem hWBnd hFitTab hFitStages hFit20 hFitLamPow)
    renamed (embLow_inj T i t extra 17 _) with z7 ⟨⟨hm7, hLam7⟩, hFrame7⟩
  have hHi7 (j : Fin 16) : z7.regs (hi T i t extra j) = z.regs (hi T i t extra j) := by
    rw [hFrame7 _ (embLow_ne_hi j)]
    wram_simp (disch := exact hi_ne_embLow _ _)
  wram_exec * [dirSetup, hLam7, hWLay]
  wram_call (DirectoryPrefix.exec dir dirBase payBase widthBase startBase _
      (by adm_arg) (by adm_arg) (by adm_arg) (by adm_arg) (by adm_arg) (by adm_arg) (by adm_arg)
      (fun a j => by simpa only [Data.comap_mem, Data.set_mem, hm7] using hDirMem a j)
      (fun q => by simpa only [Data.comap_mem, Data.set_mem, hm7] using hPayMem q)
      (by fits) hQ hFitPay hFitW hFitS hFitTot hDirW hDisjPayW hDisjPayS hDisjWS)
    renamed (embLow_inj T i t extra 25 _) with z9 ⟨⟨hOk9, hW9, hS9, hFr9⟩, hFrame9⟩
  wram_exec * [hOk9]
  refine ⟨by dsimp only [E]; omega, by wram_simp, ?_, hW9, hS9,
    fun a haW haS => (hFr9 a haW haS).trans (congrFun hm7 a)⟩
  rw [Data.set_regs_of_ne (hi_ne_of_ne (by decide)) _, hFrame9 _ (embLow_ne_hi pLamOut)]
  wram_simp (disch := exact hi_ne_embLow _ _)

private theorem length_le_laneBits (port : ℕ) (js : List ℕ) : js.length ≤ laneBits port 0 js := by
  induction js <;> simp only [laneBits, List.length_cons, List.length_nil] <;> omega

/-- Every stage row of an iteration ends at a word that fits when the table bound of the iteration
does: it ends at or before the terminal arena of its frame, below the frame's frontier. -/
private theorem stage_end_fits (T : BlockTables K D) {w r shapes : ℕ} :
    ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ), Fits w (tableBound T r shapes depth n c raw) →
      ∀ p ∈ iterationLayoutStages T r depth n c, Fits w (p.1 + 8 * p.2)
  | 0, _, _, _, _, p, hp => by simp [iterationLayoutStages] at hp
  | k + 1, n, c, raw, fit, p, hp => by
    rw [tableBound] at fit
    rcases List.mem_append.mp hp with hb | hr
    · cases degrees : T.degrees with
      | nil => simpa [length_iterationLayoutStages, degrees] using List.length_pos_of_mem hp
      | cons j js =>
        rw [degrees] at hb
        let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
        have e := blockLayoutStages_end_le T.port (T.inputLanes r k) js j n c.base p hb
        have a := f.arenaEnd_le_frontier T
        simp only [FrameLayout.arena, degrees, List.headD_cons, List.tail_cons] at a
        refine fit.of_le ((e.trans ((Nat.le_add_right _ _).trans a)).trans ?_)
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact stage_end_fits T k _ _ _ (fit.of_le (le_max_right _ _)) p hr

/-- The end of the bit string copied to `src` fits when the table bound of the iteration does: it
ends below the shape grid, which ends below the root's cursor. -/
theorem source_fits (T : BlockTables K D) (i t : Params) {src r k W w : ℕ}
    (table : Fits w (tableBound T r (stateAt T i t src r (k + 1) W).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t src r (k + 1) W).cursor
      (stateAt T i t src r (k + 1) W).raw)) :
    Fits w (src +
      guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W) := by
  let s := stateAt T i t src r (k + 1) W
  have shapes : src +
      guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W ≤ s.shapes := by
    simp only [s, stateAt]
    omega
  exact (base_fits T table).of_le (shapes.trans (shapes_le_cursor ..))

/-- **Word sizes of the admission tables.** Let the packing configurations at `cfg` end at or
below the copy target `src`, and let the table bound of the iteration from `src` fit `w` bits.
Then every initial register of `DecisionRoot.program` over the zero memory and both words of every
stage of the iteration fit `w` bits. The base of the root's cursor bounds the addresses and sizes
among the registers, the arc count of the root's shrinking step is a word of the room of the first
frame, `T.fieldGrowth * (W + 1)` bounds the other registers, and the stage rows end below the
frontier of their frame (`stage_end_fits`). -/
theorem staticTables_fit (T : BlockTables K D) {i t : Params} {extra cfg src r k W w : ℕ}
    (configuration : cfg + 28 * (k + 1) ≤ src)
    (table : Fits w (tableBound T r (stateAt T i t src r (k + 1) W).shapes (k + 1)
      (T.inputLanes r (k + 1)) (stateAt T i t src r (k + 1) W).cursor
      (stateAt T i t src r (k + 1) W).raw)) :
    (∀ x ∈ List.ofFn (programInitial T i t extra cfg src r k W fun _ => 0).regs, Fits w x) ∧
      ∀ q ∈ iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
        (stateAt T i t src r (k + 1) W).cursor, Fits w q.1 ∧ Fits w q.2 := by
  let s := stateAt T i t src r (k + 1) W
  have base : Fits w s.cursor.base := base_fits T table
  have grow : Fits w (T.fieldGrowth * (W + 1)) :=
    table.of_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have pos : 0 < T.fieldGrowth := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have width : Fits w (W + 1) := grow.of_le (Nat.le_mul_of_pos_left _ pos)
  have one : Fits w 1 := by fits
  have rows : Fits w s.cursor.guesses := base.of_le ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (shapes_le_cursor ..)))
  have room := fits_roomBound_iff.mp (table.of_le ((le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))))
  have arcs : Fits w (2 ^ shrinkBits (T.degrees.headD T.port)
      (laneBits T.port (T.inputLanes r k) T.degrees.tail)) := by
    revert room
    cases T.degrees.tail with
    | nil => exact fun room => room.2.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    | cons => exact fun room => room.2.1.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have loop : ∀ j, Fits w ((RegisterLoop.Decision.initial (r := rowSize T i t) s.address
      (k + 1) (fun _ => 0)).regs j) := by
    rw [Fin.forall_fin_add]
    simp only [RegisterLoop.Decision.initial, Fin.append_left, Fin.append_right]
    exact ⟨fun _ => one, Fin.cases (rows.of_le (Nat.le_add_right ..))
      (Fin.cases rows (Fin.cases one fun i => i.elim0))⟩
  refine ⟨List.forall_mem_ofFn_iff.mpr ((Data.banks_fits_iff _ _).mpr
    ⟨(initial_bounded base arcs (width.of_le (Nat.le_succ _)) fun _ => fits_zero _).1,
      (Data.banks_fits_iff _ _).mpr ⟨(prepareState_bounded T configuration width
        (grow.of_le (Nat.le_mul_of_pos_right _ W.succ_pos)) base fun _ => fits_zero _).1,
        (Data.banks_fits_iff _ _).mpr ⟨(RegisterLoop.initial_bounded_iff.mpr
          ⟨(source_fits T i t table).of_le (configuration.trans (Nat.le_add_right ..)), one,
            fun _ => fits_zero _⟩).1, loop⟩⟩⟩), fun q hq => ?_⟩
  have h := stage_end_fits T (k + 1) _ _ _ table q hq
  exact ⟨h.of_le (Nat.le_add_right ..),
    h.of_le ((Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_left ..))⟩

variable [CommSemiring K] [DecidableEq D] (T : BlockTables K D) (v : T.Valid)
  (e : D ≃ Fin (Fintype.card D)) {i t : Params} {extra per : ℕ}
  {prep : Code .exact (23 + ((14 + extra) + 2))} (generate : PrepProgram T i t extra per prep)
  {shrink : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
  (machine : Decides i t shrink T.degrees.tail) (power : 0 < T.grid.power) {cfg src r k W w : ℕ}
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
  (writer : Fits w (writerCapacity T i t (stateAt T i t src r (k + 1) W)))
  (table : Fits w (tableBound T r (stateAt T i t src r (k + 1) W).shapes (k + 1)
    (T.inputLanes r (k + 1)) (stateAt T i t src r (k + 1) W).cursor
    (stateAt T i t src r (k + 1) W).raw))
  (tape : BitString (guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W))

include generate machine power widths decision width seed grid writer table

/-- The prelude and `DecisionRoot.program` return the verdict on the guessed bit string, keep the
memory below the packing configurations and the parameter registers but the load pointer and
the scratch, and on acceptance leave the stage rows of the accepted iteration. -/
private theorem run_exec
    {tapeBase initTab : ℕ} (x : Data (regs T i t extra))
    (hCB : x.regs (hi T i t extra pCBBase) = tapeBase)
    (hSrc : x.regs (hi T i t extra pSrcAddr) = src)
    (hGLen : x.regs (hi T i t extra pGLen) =
      guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W)
    (hInitTab : x.regs (hi T i t extra pInitTab) = initTab)
    (hTape : ∀ q, x.mem (tapeBase + q.val) = (tape q).toNat)
    (hInitMem : ∀ j : Fin (regCount T i t extra), x.mem (initTab + j.val) =
      (programInitial T i t extra cfg src r k W (fun _ => 0)).regs j)
    (hMemFit : ∀ a, Fits w (x.mem a))
    (hTapeEnd : tapeBase + guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W ≤
      src)
    (hInitEnd : initTab + regCount T i t extra ≤ src) (configuration : cfg + 28 * (k + 1) ≤ src) :
    ∃ y, ExecWithin w (.seq (prelude T i t extra)
        ((DecisionRoot.program T e prep shrink).rename (low T i t extra))) x y
        (7 * guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W +
          2 * regCount T i t extra + 9 + programTime T i t per src r k W) ∧
      y.regs (low T i t extra (flag T i t extra)) = (decoder.read
        ((iterationBits T e T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W).symm
          tape).val).isSome.toNat ∧
      (∀ a < cfg, y.mem a = x.mem a) ∧
      (∀ j, j ≠ pInitTab → j ≠ pZero → y.regs (hi T i t extra j) = x.regs (hi T i t extra j)) ∧
      ∀ idx, decoder.read ((iterationBits T e T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1))
          W).symm tape).val = some idx →
        StageRows (iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
            (stateAt T i t src r (k + 1) W).cursor)
          ((T.fieldGrowth + 1) ^ (k + 1) *
            ((stateAt T i t src r (k + 1) W).cursor.widthBound + 1))
          (paths idx).layouts.flatten y.mem := by
  have hFit := source_fits T i t table
  apply WP.exists_execWithin
  wram_call (prelude_exec _ x hCB hSrc hGLen hInitTab hInitMem hTapeEnd hInitEnd hFit
      (by fits)) with z4 ⟨hm4, hLoaded, hHi4⟩
  have hLow (a : ℕ) (ha : a < src) : z4.mem a = x.mem a := by
    rw [hm4]
    exact ArrayCopy.copyPrefix_outside (by omega)
  have hTape4 (q : Fin (guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W)) :
      z4.mem (src + q.val) = (tape q).toNat := by
    rw [hm4, ArrayCopy.copyPrefix_read q.isLt, hTape]
  have hFit4 (a : ℕ) : Fits w (z4.mem a) := by
    by_cases hIn : src ≤ a ∧
        a < src + guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hIn.1
      rw [hm4, ArrayCopy.copyPrefix_read (by omega)]
      exact hMemFit _
    · rw [hm4, ArrayCopy.copyPrefix_outside hIn]
      exact hMemFit a
  have hComap : z4.comap (low T i t extra) =
      programInitial T i t extra cfg src r k W z4.mem :=
    Data.ext (funext hLoaded) rfl
  have hDec := program_exec T v e generate machine power N widths decision configuration width seed
    grid writer table tape z4.mem hFit4 hTape4
  rw [← hComap] at hDec
  wram_call hDec renamed (low_inj T i t extra) with z5 ⟨⟨hFlag5, hKeep5, hRet5⟩, hFrame5⟩
  exact ⟨by omega, hFlag5, fun a ha => (hKeep5 a ha).trans (hLow a (by omega)),
    fun j hj hz => (hFrame5 _ fun r => (hi_ne_low r j).symm).trans (hHi4 j hj hz),
    fun idx hidx => iteration_stageRows T v r z5.mem _ _ _ _ (hRet5 idx hidx)⟩

/-- `code` on an iteration of `k + 1` visits with the packing configurations at `cfg`. The
parameter registers hold the guessed bit string `tape` at `tapeBase`, the table `initTab` of the
initial registers of `DecisionRoot.program` (they do not depend on the memory), the stage table
`stageTab` of the iteration, and the directory `dir` on `dirLanes` lanes at `dirBase` with its
payload at `payBase`. Then `code` returns in `pOkOut` whether the iteration decoder accepts the
candidate that `tape` encodes and `dir` passes the public test. If the decoder accepts, it returns
in `pLamOut` the cheaper layouts of the accepted iteration and writes the widths and slice starts
of `dir` at `widthBase` and `startBase`. It changes no other memory below `cfg`.

The bit string and the table `initTab` end at or below the copy target `src`, which is at or
after the packing configurations at `cfg`, and the stage table, the directory and the payload end
at or below `cfg`.
The word size `w` satisfies the premises of `DecisionRoot.program_exec` and of the two scans. -/
theorem exec {outB deg dirLanes qDir Rc : ℕ}
    (dir : DirectoryTape.Rec outB deg dirLanes qDir Rc)
    {tapeBase initTab stageTab dirBase payBase widthBase startBase : ℕ}
    (x : Data (regs T i t extra))
    (hCB : x.regs (hi T i t extra pCBBase) = tapeBase)
    (hSrc : x.regs (hi T i t extra pSrcAddr) = src)
    (hGLen : x.regs (hi T i t extra pGLen) =
      guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W)
    (hInitTab : x.regs (hi T i t extra pInitTab) = initTab)
    (hStageTab : x.regs (hi T i t extra pStageTab) = stageTab)
    (hStageCnt : x.regs (hi T i t extra pStageCnt) = (k + 1) * T.degrees.length)
    (hDirBase : x.regs (hi T i t extra pDirBase) = dirBase)
    (hPayBase : x.regs (hi T i t extra pPayBase) = payBase)
    (hWidthBase : x.regs (hi T i t extra pWidthBase) = widthBase)
    (hStartBase : x.regs (hi T i t extra pStartBase) = startBase)
    (hECnt : x.regs (hi T i t extra pECnt) = outB * deg * 2 ^ dirLanes)
    (hQReg : x.regs (hi T i t extra pQReg) = qDir)
    (hRcReg : x.regs (hi T i t extra pRcReg) = Rc)
    (hTape : ∀ q, x.mem (tapeBase + q.val) = (tape q).toNat)
    (hInitMem : ∀ j : Fin (regCount T i t extra), x.mem (initTab + j.val) =
      (programInitial T i t extra cfg src r k W (fun _ => 0)).regs j)
    (hStageMem :
      let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
        (stateAt T i t src r (k + 1) W).cursor
      ∀ m : Fin stages.length,
        x.mem (stageTab + 2 * m.val) = stages[m.val].1 ∧
        x.mem (stageTab + 2 * m.val + 1) = stages[m.val].2)
    (hDirMem : ∀ (a : Arc outB deg dirLanes) (j : Fin qDir),
      x.mem (dirBase + ((arcNumber outB deg dirLanes a).val * qDir + j.val)) = (dir.1 a j).toNat)
    (hPayMem : ∀ q : Fin Rc, x.mem (payBase + q.val) = (dir.2 q).toNat)
    (hMemFit : ∀ a, Fits w (x.mem a))
    (hTapeEnd : tapeBase + guessBitCharge T T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W ≤
      src)
    (hInitEnd : initTab + regCount T i t extra ≤ src) (configuration : cfg + 28 * (k + 1) ≤ src)
    (hStageEnd : stageTab + 2 * ((k + 1) * T.degrees.length) ≤ cfg)
    (hDirEnd : dirBase + outB * deg * 2 ^ dirLanes * qDir ≤ cfg) (hPayEnd : payBase + Rc ≤ cfg)
    (hDirW : dirBase + outB * deg * 2 ^ dirLanes * qDir ≤ widthBase)
    (hDisjPayW : payBase + Rc ≤ widthBase ∨ widthBase + outB * deg * 2 ^ dirLanes ≤ payBase)
    (hDisjPayS : payBase + Rc ≤ startBase ∨ startBase + outB * deg * 2 ^ dirLanes ≤ payBase)
    (hDisjWS : widthBase + outB * deg * 2 ^ dirLanes ≤ startBase ∨
      startBase + outB * deg * 2 ^ dirLanes ≤ widthBase)
    (hFitStages :
      let s := stateAt T i t src r (k + 1) W
      let stages := iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1)) s.cursor
      ∀ m : Fin stages.length, Fits w (stages[m.val].2 *
        (41 * ((T.fieldGrowth + 1) ^ (k + 1) * (s.cursor.widthBound + 1)) ^ 2)))
    (hQ : qDir ≤ w) (hFitW : Fits w (widthBase + outB * deg * 2 ^ dirLanes))
    (hFitS : Fits w (startBase + outB * deg * 2 ^ dirLanes))
    (hFitTot : Fits w (outB * deg * 2 ^ dirLanes * 2 ^ qDir)) :
    let E := outB * deg * 2 ^ dirLanes
    let candidate := ((iterationBits T e T.fieldGrowth r (k + 1) (T.inputLanes r (k + 1)) W).symm
      tape).val
    ∃ y, ExecWithin w (code T e prep shrink) x y (ticks T i t extra per src r k W E qDir Rc) ∧
      y.regs (hi T i t extra pOkOut) =
        (decide ((decoder.read candidate).isSome ∧ DirectoryTape.PubOK dir)).toNat ∧
      (∀ idx, decoder.read candidate = some idx →
        y.regs (hi T i t extra pLamOut) = BitString.lsbValue (paths idx).layouts.flatten ∧
        (∀ q : Fin E, y.mem (widthBase + q.val) =
          DirectoryTape.width dir ((arcNumber outB deg dirLanes).symm q)) ∧
        (∀ q : Fin E, y.mem (startBase + q.val) =
          ((DirectoryTape.layout (DirectoryTape.width dir)).slice
            ((arcNumber outB deg dirLanes).symm q)).start)) ∧
      (∀ a < cfg, (a < widthBase ∨ widthBase + E ≤ a) →
        (a < startBase ∨ startBase + E ≤ a) → y.mem a = x.mem a) := by
  intro E candidate
  have hFit := source_fits T i t table
  have h20 : Fits w 20 := by fits
  have hLen := length_iterationLayoutStages T r (k + 1) (T.inputLanes r (k + 1))
    (stateAt T i t src r (k + 1) W).cursor
  have hLam : Fits w (2 ^ ((k + 1) * T.degrees.length)) := by
    have := Nat.le_mul_of_pos_left (2 ^ T.inputLanes r (k + 1)) (Nat.mul_pos
      (k.succ_pos.trans_le (T.depth_le_inputLanes r (k + 1))) (T.degrees.headD T.port).two_pow_pos)
    refine (base_fits T table).of_le ((Nat.pow_le_pow_right two_pos (T.inputLanes_eq r (k + 1) ▸
      (Nat.mul_le_mul_left (k + 1) (length_le_laneBits ..)).trans (Nat.le_add_right ..))).trans ?_)
    simp only [stateAt, cursor, entryCursor, rootBase, NativeChildGraph.rawGraph,
      ForbiddenRows.NativeNextLabels.frontier, ForbiddenRows.NativeNextLabels.scratchBase,
      ForbiddenRows.NativeNextLabels.labelBase]
    omega
  apply WP.exists_execWithin
  unfold code
  wram_call (run_exec T v e generate machine power N widths decision width seed grid writer table
      tape x hCB hSrc hGLen hInitTab hTape hInitMem hMemFit hTapeEnd hInitEnd configuration)
    with z5 ⟨hFlag5, hKeep5, hHi5, hRows5⟩
  wram_exec * [h20.of_le (by decide : 0 ≤ 20), hFlag5]
  · cases hRead : decoder.read candidate with
    | none =>
      simp only [candidate] at hRead
      simp [hRead] at hc
    | some idx =>
      have hHi6 {j : Fin 16} {v : ℕ} (h : x.regs (hi T i t extra j) = v)
          (hj : j ≠ pZero := by decide) (hj' : j ≠ pInitTab := by decide) :
          (z5.set (hi T i t extra pZero) 0).regs (hi T i t extra j) = v := by
        rw [Data.set_regs_of_ne (hi_ne_of_ne hj) _, hHi5 j hj' hj, h]
      have hKeep (a : ℕ) (ha : a < cfg) : (z5.set (hi T i t extra pZero) 0).mem a = x.mem a :=
        hKeep5 a ha
      wram_call (admitBranch_exec _ _ (paths idx).layouts.flatten dir _ (hHi6 hStageTab)
          (hHi6 (hStageCnt.trans hLen.symm)) (hHi6 hDirBase) (hHi6 hPayBase) (hHi6 hWidthBase)
          (hHi6 hStartBase) (hHi6 hECnt) (hHi6 hQReg) (hHi6 hRcReg) (hRows5 idx hRead)
          (fun m => ⟨(hKeep _ (by have := m.isLt; omega)).trans (hStageMem m).1,
            (hKeep _ (by have := m.isLt; omega)).trans (hStageMem m).2⟩)
          (fun a j => (hKeep _ (by
              have := (arcNumber outB deg dirLanes a).isLt
              have := j.isLt
              nlinarith)).trans (hDirMem a j))
          (fun q => (hKeep _ (by have := q.isLt; omega)).trans (hPayMem q))
          (hFit.of_le (by omega))
          (fun m => ⟨stage_end_fits T (k + 1) _ _ _ table _ (List.getElem_mem _), hFitStages m⟩)
          h20 (hLen ▸ hLam) hQ
          (hFit.of_le (by omega)) hFitW hFitS hFitTot hDirW hDisjPayW hDisjPayS hDisjWS)
        with z10 ⟨hOk10, hLam10, hW10, hS10, hFr10⟩
      refine ⟨by simp only [ticks, E]; omega, by simp only [hOk10, Option.isSome_some, true_and],
        fun idx' hidx' => by rcases Option.some.inj hidx' with rfl; exact ⟨hLam10, hW10, hS10⟩,
        fun a ha haW haS => (hFr10 a haW haS).trans (hKeep a ha)⟩
  · cases hRead : decoder.read candidate with
    | some idx =>
      simp only [candidate] at hRead
      simp [hRead] at hc
    | none =>
      wram_exec * [rejectBranch, h20.of_le (by decide : 0 ≤ 20)]
      refine ⟨by simp only [ticks]; omega, ?_, fun _ h => (Option.some_ne_none _ h.symm).elim,
        fun a ha _ _ => hKeep5 a ha⟩
      rw [Data.set_regs_of_ne (hi_ne_of_ne (by decide)) _, Data.set_regs_self]
      rfl

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.AdmissionAndDirectory
