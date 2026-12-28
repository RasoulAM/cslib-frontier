/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegion
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalDirectoryGatherProgram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeTallyEntry
import CslibFrontier.Computability.WordRAM.Trace.JobSegmentHeader
public import CslibFrontier.Computability.WordRAM.Trace.NativeJobAdmission
import CslibFrontier.Computability.WordRAM.IndirectRegisterLoad

/-!
# The admitted branch of the local guard tail

The local guard tail of a job column runs in the caller bank of
`NativeJobColumnSingleton.program`, which has `61 + (q + 9)` registers. A header in memory,
whose address stays in caller register `0`, describes the tail. Stages 1 and 2 are the two
packed draws, `draws`. This file fixes the caller registers of the tail and runs its other
stages:

* Stage 3: `RegisterLoad.indirect` loads the 13 admission inputs from the address in header
  word `5`, then the admission code runs under `BinaryChoice.admission`, which halts rejecting
  when the admission bit is zero.
* Stage 4: the directory gather `LocalDirectoryGather.code`, with its header address read from
  header word `6`.
* Stage 5: `SegmentIssuer.withPointers` issues the gathered records described by header words
  `7`–`9` and loads the tally and entry pointers from words `10` and `11`.
* Stages 6 and 7: `TallyCode.finish` runs the tally, then the entry test, and halts with its
  acceptance bit.

## Main definitions

* `qRegs`, `totalRegs` and `callerReg`: the caller registers inside the job column.
* `rTopHdr`, `rTmp` and the banks `bankGuess`, `bankTally`, `bankGather`, `bankAdm`,
  `bankEntry`: disjoint registers for the header address, a scratch word, the draws, the tally,
  the gather, the admission code and the entry test (the issuer's bank is private).
* `headerFrame`: the header and scratch registers followed by a bank, the frame of the draws
  and of the issuer.
* `admTest` (stage 3) and `tailBody` (stages 4–7).

## Main results

* `branch_weight`: the job mass of stages 3–7 is `spec.eval t • (card • weight jobs)`, for the
  issued bit lists `jobs`, when the admission code admits, and zero when it rejects.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Probability Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

universe u

/-! ### Disjoint register banks inside `61 + (q + 9)` -/

/-- Caller register count `q` (depends only on fixed `rAdm` and `rCartier`). -/
abbrev qRegs (rAdm rCartier : ℕ) : ℕ := 86 + rAdm + rCartier

/-- Total register count `61 + (q + 9)` of `NativeJobColumnSingleton.program`. -/
abbrev totalRegs (rAdm rCartier : ℕ) : ℕ := 61 + (qRegs rAdm rCartier + 9)

/-- Embed a caller register into the preserved high bank of `NativeJobColumnSingleton`. -/
abbrev callerReg (rAdm rCartier : ℕ) (j : Fin (qRegs rAdm rCartier)) :
    Fin (totalRegs rAdm rCartier) :=
  Fin.natAdd 61 (Fin.castAdd 9 j)

/-- Caller register `0`, which holds the address of the tail header. -/
abbrev rTopHdr (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨0, by dsimp only [qRegs]; omega⟩

/-- Scratch register for address calculation. -/
abbrev rTmp (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨1, by dsimp only [qRegs]; omega⟩

/-- Cursor register of the Stage 3 header load (`RegisterLoad.indirect`). -/
private abbrev rPtr (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨3, by dsimp only [qRegs]; omega⟩

/-- 8-register bank for Stages 1 and 2 (the two packed draws). -/
def bankGuess (rAdm rCartier : ℕ) : Fin 8 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨5 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 9-register bank for Stage 5 (`SegmentIssuer.withPointers`). -/
private def bankIssue (rAdm rCartier : ℕ) : Fin 9 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨13 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 16-register bank for Stage 6 (the tally). -/
def bankTally (rAdm rCartier : ℕ) : Fin 16 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨22 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 48-register bank for Stage 4 (`LocalDirectoryGather.code`). -/
def bankGather (rAdm rCartier : ℕ) : Fin 48 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨38 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- `rAdm`-register bank for Stage 3 (the admission code). -/
def bankAdm (rAdm rCartier : ℕ) : Fin rAdm ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨86 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- `rCartier`-register bank for Stage 7 (the entry test). -/
def bankEntry (rAdm rCartier : ℕ) : Fin rCartier ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier
      ⟨86 + rAdm + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

@[local simp] private theorem rTopHdr_val (rAdm rCartier : ℕ) :
    (rTopHdr rAdm rCartier).val = 61 := rfl
@[local simp] private theorem rTmp_val (rAdm rCartier : ℕ) : (rTmp rAdm rCartier).val = 62 := rfl
@[local simp] private theorem rPtr_val (rAdm rCartier : ℕ) : (rPtr rAdm rCartier).val = 64 := rfl
/-- The draws' bank starts at register `66` of the job column. -/
@[simp] theorem bankGuess_val (rAdm rCartier : ℕ) (j : Fin 8) :
    (bankGuess rAdm rCartier j).val = 66 + j.val := by
  simp [bankGuess, callerReg]; omega
@[local simp] private theorem bankIssue_val (rAdm rCartier : ℕ) (j : Fin 9) :
    (bankIssue rAdm rCartier j).val = 74 + j.val := by
  simp [bankIssue, callerReg]; omega
/-- The tally's bank starts at register `83` of the job column. -/
@[simp] theorem bankTally_val (rAdm rCartier : ℕ) (j : Fin 16) :
    (bankTally rAdm rCartier j).val = 83 + j.val := by
  simp [bankTally, callerReg]; omega
/-- The gather's bank starts at register `99` of the job column. -/
@[simp] theorem bankGather_val (rAdm rCartier : ℕ) (j : Fin 48) :
    (bankGather rAdm rCartier j).val = 99 + j.val := by
  simp [bankGather, callerReg]; omega
/-- The admission code's bank starts at register `147` of the job column. -/
@[simp] theorem bankAdm_val (rAdm rCartier : ℕ) (j : Fin rAdm) :
    (bankAdm rAdm rCartier j).val = 147 + j.val := by
  simp [bankAdm, callerReg]; omega
/-- The entry test's bank starts at register `147 + rAdm` of the job column. -/
@[simp] theorem bankEntry_val (rAdm rCartier : ℕ) (j : Fin rCartier) :
    (bankEntry rAdm rCartier j).val = 147 + rAdm + j.val := by
  simp [bankEntry, callerReg]; omega

/-! ### Register frames of the header loaders -/

private theorem append_ne {k m R : ℕ} {low : Fin k → Fin R} {bank : Fin m → Fin R} {i : Fin R}
    (hl : ∀ j, low j ≠ i) (hb : ∀ j, bank j ≠ i) (j : Fin (k + m)) :
    Fin.append low bank j ≠ i := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · rw [Fin.append_left]
    exact hl a
  · rw [Fin.append_right]
    exact hb a

/-- The header and scratch registers, followed by a bank that avoids both. This is the
register frame of the packed draws and the two frames that `SegmentIssuer.withPointers` takes. -/
@[expose] def headerFrame {rAdm rCartier m : ℕ} (bank : Fin m ↪ Fin (totalRegs rAdm rCartier))
    (disj : ∀ i, rTopHdr rAdm rCartier ≠ bank i ∧ rTmp rAdm rCartier ≠ bank i) :
    Fin (2 + m) ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨Fin.append ![rTopHdr rAdm rCartier, rTmp rAdm rCartier] bank,
    Fin.append_injective_iff.mpr ⟨fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff],
      bank.injective, fun i j => by
        fin_cases i
        exacts [(disj j).1, (disj j).2]⟩⟩

/-- A register outside the header, the scratch register and the bank is outside the frame. -/
theorem headerFrame_ne {rAdm rCartier m : ℕ} (bank : Fin m ↪ Fin (totalRegs rAdm rCartier))
    (disj : ∀ i, rTopHdr rAdm rCartier ≠ bank i ∧ rTmp rAdm rCartier ≠ bank i)
    {i : Fin (totalRegs rAdm rCartier)} (h0 : rTopHdr rAdm rCartier ≠ i)
    (h1 : rTmp rAdm rCartier ≠ i) (hb : ∀ j, bank j ≠ i) (j : Fin (2 + m)) :
    headerFrame bank disj j ≠ i :=
  append_ne (fun k => by fin_cases k <;> assumption) hb j

/-- Frame of the record issuer. -/
private def issueFrame (rAdm rCartier : ℕ) : Fin (2 + 9) ↪ Fin (totalRegs rAdm rCartier) :=
  headerFrame (bankIssue rAdm rCartier) fun i => by simp [Fin.ext_iff]; omega

/-- Destinations of the tally and entry pointers. -/
private def pointerBank {rAdm rCartier : ℕ} (cartierCfgReg : Fin rCartier) :
    Fin 2 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨![bankTally rAdm rCartier FixedClaimFieldTally.cfgReg, bankEntry rAdm rCartier cartierCfgReg],
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff] <;> omega⟩

/-- Frame of the two pointer loads after the issuer. -/
private def pointerFrame {rAdm rCartier : ℕ} (cartierCfgReg : Fin rCartier) :
    Fin (2 + 2) ↪ Fin (totalRegs rAdm rCartier) :=
  headerFrame (pointerBank cartierCfgReg) fun i => by
    fin_cases i
    · change rTopHdr rAdm rCartier ≠ bankTally rAdm rCartier FixedClaimFieldTally.cfgReg ∧
        rTmp rAdm rCartier ≠ bankTally rAdm rCartier FixedClaimFieldTally.cfgReg
      simp [Fin.ext_iff]
    · change rTopHdr rAdm rCartier ≠ bankEntry rAdm rCartier cartierCfgReg ∧
        rTmp rAdm rCartier ≠ bankEntry rAdm rCartier cartierCfgReg
      simp [Fin.ext_iff]
      omega

/-- Destinations of `RegisterLoad.indirect`: header pointer, scratch, cursor, then the admission
inputs. -/
private def admLoad {rAdm rCartier : ℕ} (admIn : Fin 13 → Fin rAdm) :
    Fin (3 + 13) → Fin (totalRegs rAdm rCartier) :=
  Fin.append ![rTopHdr rAdm rCartier, rTmp rAdm rCartier, rPtr rAdm rCartier]
    fun i => bankAdm rAdm rCartier (admIn i)

/-! ### Stage 3: the admission test -/

private theorem gather_ne_adm {rAdm rCartier : ℕ} (i : Fin 48) (j : Fin rAdm) :
    bankGather rAdm rCartier i ≠ bankAdm rAdm rCartier j := by
  simp [Fin.ext_iff]; omega

/-- Stage 3: load the 13 admission inputs through word `5` of the header and run the admission
code on its bank. -/
def admTest {rAdm rCartier : ℕ} (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) :
    Code .exact (totalRegs rAdm rCartier) :=
  ((RegisterLoad.indirect 13 5).rename (admLoad admIn)).seq
    (admCode.rename (bankAdm rAdm rCartier))

private theorem admLoad_injective {rAdm rCartier : ℕ} {admIn : Fin 13 → Fin rAdm}
    (hInj : Function.Injective admIn) : (admLoad (rCartier := rCartier) admIn).Injective :=
  Fin.append_injective_iff.mpr ⟨fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff],
    (bankAdm rAdm rCartier).injective.comp hInj, fun i j => by
      fin_cases i <;> simp [Fin.ext_iff] <;> omega⟩

private theorem admLoad_ne {rAdm rCartier : ℕ} {admIn : Fin 13 → Fin rAdm}
    {i : Fin (totalRegs rAdm rCartier)} (h0 : rTopHdr rAdm rCartier ≠ i)
    (h1 : rTmp rAdm rCartier ≠ i) (h2 : rPtr rAdm rCartier ≠ i)
    (hb : ∀ j, bankAdm rAdm rCartier (admIn j) ≠ i) (j : Fin (3 + 13)) :
    admLoad (rCartier := rCartier) admIn j ≠ i :=
  append_ne (fun k => by fin_cases k <;> assumption) hb j

/-- The admission stage runs `RegisterLoad.indirect` and then the admission code on its bank.
Its input bank holds the 13 words at the address in header word `5` and otherwise the caller's
registers. The scratch register ends at zero, and only the scratch, cursor and admission bank
change. -/
private theorem admTest_exec {w rAdm rCartier topPtr admPtr admT : ℕ}
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (hInj : Function.Injective admIn)
    (vals : Fin 13 → ℕ) (x : Data (totalRegs rAdm rCartier)) (Q : Data rAdm → Prop)
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr) (hPtr : x.mem (topPtr + 5) = admPtr)
    (hAdm : ∀ i : Fin 13, x.mem (admPtr + i.val) = vals i) (room : Fits w (topPtr + 5))
    (endFit : Fits w (admPtr + 13))
    (hRun : ∀ z : Data rAdm, z.mem = x.mem → (∀ i, z.regs (admIn i) = vals i) →
      ∃ y, ExecWithin w admCode z y admT ∧ Q y) :
    ∃ y, ExecWithin w (admTest (rCartier := rCartier) admCode admIn) x y (32 + admT) ∧
      (∃ z : Data rAdm, z.mem = x.mem ∧ (∀ i, z.regs (admIn i) = vals i) ∧
        (∀ q, (∀ i, admIn i ≠ q) → z.regs q = x.regs (bankAdm rAdm rCartier q)) ∧
        ExecWithin w admCode z (y.comap (bankAdm rAdm rCartier)) admT) ∧
      Q (y.comap (bankAdm rAdm rCartier)) ∧ y.regs (rTmp rAdm rCartier) = 0 ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      ∀ i, i ≠ rTmp rAdm rCartier → i ≠ rPtr rAdm rCartier →
        (∀ j, bankAdm rAdm rCartier j ≠ i) → y.regs i = x.regs i := by
  have hLoad := admLoad_injective (rCartier := rCartier) hInj
  obtain ⟨a, ha, am, a0, a1, -, args⟩ := RegisterLoad.indirect_exec (n := 13) (off := 5)
    (base := admPtr) (x.comap (admLoad (rCartier := rCartier) admIn))
    hTop hPtr (by fits) room endFit
  let x1 := a.extend (admLoad (rCartier := rCartier) admIn) x
  have hx1 (j : Fin (3 + 13)) : x1.regs (admLoad admIn j) = a.regs j :=
    Data.extend_regs_of_eq hLoad a x j _ rfl
  have hIn (i : Fin 13) : x1.regs (bankAdm rAdm rCartier (admIn i)) = vals i := by
    have h := hx1 (Fin.natAdd 3 i)
    simp only [admLoad, Fin.append_right] at h
    rw [h, args i]
    exact hAdm i
  obtain ⟨y3, hRun3, hQ⟩ := hRun (x1.comap (bankAdm rAdm rCartier)) am hIn
  have hNot {i : Fin (totalRegs rAdm rCartier)} (hb : ∀ j, bankAdm rAdm rCartier j ≠ i) :
      (y3.extend (bankAdm rAdm rCartier) x1).regs i = x1.regs i :=
    Data.extend_regs_of_forall_ne y3 x1 i hb
  have hTop1 : x1.regs (rTopHdr rAdm rCartier) = topPtr := (hx1 (Fin.castAdd 13 0)).trans a0
  refine ⟨_, ha.rename hLoad |>.seq (hRun3.rename (bankAdm rAdm rCartier).injective),
    ⟨_, am, hIn, fun q hq => Data.extend_regs_of_forall_ne a x _
      (admLoad_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) fun j h => hq j ((bankAdm rAdm rCartier).injective h)),
      (Data.comap_extend (bankAdm rAdm rCartier).injective y3 x1).symm ▸ hRun3⟩,
    (Data.comap_extend (bankAdm rAdm rCartier).injective y3 x1).symm ▸ hQ,
    (hNot fun _ => by simp [Fin.ext_iff]; omega).trans ((hx1 (Fin.castAdd 13 1)).trans a1),
    (hNot fun _ => by simp [Fin.ext_iff]; omega).trans hTop1, fun i h1 h2 hb => ?_⟩
  rw [hNot hb]
  rcases eq_or_ne i (rTopHdr rAdm rCartier) with rfl | h0
  · exact hTop1.trans hTop.symm
  exact Data.extend_regs_of_forall_ne a x _ (admLoad_ne h0.symm h1.symm h2.symm fun j => hb _)

/-! ### Stages 4–7: gather, issue, tally and entry test -/

/-- Load header word `6` into the gather's header register and copy the admission output
into its base register. -/
private def prepGather {rAdm rCartier : ℕ} (admLam : Fin rAdm) :
    Code .exact (totalRegs rAdm rCartier) :=
  let tmp := rTmp rAdm rCartier
  .seq (.op (.const tmp 6)) <|
    .seq (.op (.exactBin .add tmp (rTopHdr rAdm rCartier) tmp)) <|
      .seq (.op (.load (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) tmp))
        (.op (.copy (bankGather rAdm rCartier LocalDirectoryGather.basePtr)
          (bankAdm rAdm rCartier admLam)))

private theorem exec_prepGather {w rAdm rCartier topPtr gatherHdr lamIdx : ℕ}
    (admLam : Fin rAdm) (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hLam : x.regs (bankAdm rAdm rCartier admLam) = lamIdx)
    (hHdr : x.mem (topPtr + 6) = gatherHdr) (hFit : Fits w (topPtr + 6)) :
    ∃ y, ExecWithin w (prepGather (rCartier := rCartier) admLam) x y 4 ∧
      y.mem = x.mem ∧
      y.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = gatherHdr ∧
      y.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx ∧
      ∀ q, q ≠ rTmp rAdm rCartier →
        q ≠ bankGather rAdm rCartier LocalDirectoryGather.hdrBase →
        q ≠ bankGather rAdm rCartier LocalDirectoryGather.basePtr → y.regs q = x.regs q := by
  have ht : rTopHdr rAdm rCartier ≠ rTmp rAdm rCartier := by simp [Fin.ext_iff]
  have hb (i : Fin 48) : rTopHdr rAdm rCartier ≠ bankGather rAdm rCartier i := by
    simp [Fin.ext_iff]; omega
  have htmp : bankAdm rAdm rCartier admLam ≠ rTmp rAdm rCartier := by simp [Fin.ext_iff]; omega
  have hsep (i : Fin 48) := (gather_ne_adm (rCartier := rCartier) i admLam).symm
  have inj := (bankGather rAdm rCartier).injective
  have h6 : Fits w 6 := by fits
  wram_exec [prepGather, hTop, hLam, hHdr, hFit, h6]
  refine ⟨rfl, by wram_simp, by wram_simp, fun q _ _ _ => by wram_simp⟩

/-- Stages 4–7 after admission: gather, issue the records with the tally and entry pointers,
then the tally and the entry test. -/
def tailBody {rAdm rCartier : ℕ} (code : TallyCode (totalRegs rAdm rCartier))
    (admLam : Fin rAdm) (cartierCode : Code .exact rCartier)
    (cartierCfgReg cartierOut : Fin rCartier) (pc : ℕ) :
    List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
  let gather := ((prepGather (rCartier := rCartier) admLam).seq
    (LocalDirectoryGather.code.rename (bankGather rAdm rCartier))).assemble pc
  let next := pc + gather.length
  gather.map Jobs.Instruction.native ++
    (SegmentIssuer.withPointers (issueFrame rAdm rCartier) (pointerFrame cartierCfgReg) 7 next ++
      code.finish (bankEntry rAdm rCartier) cartierCode cartierOut (next + 116))

/-- Stages 4–7 for an admitted guard draw: gather, issue, tally and entry test. -/
private theorem body_weight {M : Type u} [AddCommMonoid M]
    {w rAdm rCartier topPtr cap Kcard gatherT issueBound entryT R card fuel pc lamIdx : ℕ}
    (admLam : Fin rAdm) (cartierCode : Code .exact rCartier)
    (cartierCfgReg cartierOut : Fin rCartier)
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (weight : List (List Bool) → M) (tcfg : TailCfg) {code : TallyCode (totalRegs rAdm rCartier)}
    (spec : TallyCode.Spec.{u} code (bankEntry rAdm rCartier) w tcfg.tallyCfgPtr tcfg.cABase Kcard
      tcfg.J)
    (hPointer : code.pointer = bankTally rAdm rCartier FixedClaimFieldTally.cfgReg)
    (t : Fin Kcard → ℕ) (segs : List Segments) (P : Data rCartier → Prop) (law : PMF Bool)
    (y : Data (totalRegs rAdm rCartier))
    (placed : Cslib.Program.Contains program pc
      (tailBody code admLam cartierCode cartierCfgReg cartierOut pc))
    (hTop : y.regs (rTopHdr rAdm rCartier) = topPtr)
    (hLam : y.regs (bankAdm rAdm rCartier admLam) = lamIdx)
    (hHdr : y.mem (topPtr + 6) = tcfg.gatherHdr)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J) (hFitTop : Fits w (topPtr + 11))
    (hAdm : (y.comap (bankAdm rAdm rCartier)).Bounded w)
    (hGathFit : ∀ q, q ≠ LocalDirectoryGather.hdrBase → q ≠ LocalDirectoryGather.basePtr →
      Fits w (y.regs (bankGather rAdm rCartier q)))
    (hGather : ∀ z : Data (totalRegs rAdm rCartier),
      z.comap (bankAdm rAdm rCartier) = y.comap (bankAdm rAdm rCartier) →
      z.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
      z.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx →
      ∃ y4, ExecWithin w LocalDirectoryGather.code
          (z.comap (bankGather rAdm rCartier)) y4 gatherT ∧
        segs.length = tcfg.J ∧
        (∀ i : Fin segs.length,
          Stored w y4.mem tcfg.J (tcfg.recsBase + 12 * i.val) segs[i.val]) ∧
        (segs.map fun sg => sg.ticks + 1).sum ≤ issueBound ∧
        (∀ sg ∈ segs, sg.bits.length ≤ cap) ∧
        Block.HoldsList (topPtr + 7) (tcfg.words.drop 7) y4.mem ∧
        spec.Ready y4.mem ∧ (∀ i, Fits w (t i)) ∧
        (∀ i : Fin Kcard,
          (∑ j : Fin tcfg.J, y4.mem (tcfg.cABase + i.val * tcfg.J + j.val)) = t i) ∧
        (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
          (∀ m, Fits w (u.mem m)) →
          ExecRandLaw w cartierCode u P entryT R (fun v => decide (v.regs cartierOut = 1)) law ∧
          AtDepth R (codeComp w cartierCode u) ∧
          law true = (card : ENNReal) / 2 ^ R))
    (hFuel : 24 + gatherT + issueBound + spec.time + entryT ≤ fuel) :
    jobMass w program (pathWeight cap weight) fuel pc y =
      spec.eval t • (card • weight (segs.map Segments.bits)) := by
  dsimp only [tailBody] at placed
  have rest := placed.append_right
  simp only [List.length_map, Code.length_assemble] at rest
  obtain ⟨y1, hPrep, hm1, hG0, hG1, hFr1⟩ :=
    exec_prepGather (w := w) admLam y hTop hLam hHdr (by fits)
  have hAdm1 : y1.comap (bankAdm rAdm rCartier) = y.comap (bankAdm rAdm rCartier) :=
    Data.ext (funext fun j => hFr1 _ (by simp [Fin.ext_iff]; omega) (gather_ne_adm _ j).symm
      (gather_ne_adm _ j).symm) hm1
  obtain ⟨y4Low, hRun4, hLen, hRecs, hTicks, hCap, hWords4, hReady, hFitT, hSums, hEntry⟩ :=
    hGather y1 hAdm1 hG0 hG1
  have hHdr4 : Block.HoldsList (topPtr + 7) [tcfg.recsBase, tcfg.recsBase + 12 * tcfg.J, tcfg.J,
      tcfg.tallyCfgPtr, tcfg.cartierCfgPtr] y4Low.mem := hRecsEnd ▸ hWords4
  let y4 := y4Low.extend (bankGather rAdm rCartier) y1
  obtain ⟨t4, ht4, hExec4⟩ := hPrep.seq (hRun4.rename (bankGather rAdm rCartier).injective)
  have em4 := Emission.assemble hExec4 placed.append_left
  have hTop4 : y4.regs (rTopHdr rAdm rCartier) = topPtr :=
    (Data.extend_regs_of_forall_ne y4Low y1 _ fun _ => by simp [Fin.ext_iff]; omega).trans
      ((hFr1 _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans hTop)
  have hBound4 : y4Low.Bounded w := hRun4.bounded ⟨fun q => by
      rw [Data.comap_regs]
      by_cases h0 : q = LocalDirectoryGather.hdrBase
      · rw [h0, hG0, ← hHdr]
        exact hAdm.2 _
      by_cases h1 : q = LocalDirectoryGather.basePtr
      · rw [h1, hG1, ← hLam]
        exact hAdm.1 admLam
      rw [hFr1 _ (by simp [Fin.ext_iff]; omega) ((bankGather _ _).injective.ne h0)
        ((bankGather _ _).injective.ne h1)]
      exact hGathFit q h0 h1, fun m => hm1 ▸ hAdm.2 m⟩
  have hEnd := hHdr4.get 1 (by simp) ▸ hBound4.2 (topPtr + 7 + 1)
  obtain ⟨y5, t5, ht5, em5, hm5, hT5, hE5⟩ := SegmentIssuer.emit_withPointers
    (issueFrame rAdm rCartier) (pointerFrame cartierCfgReg) rfl rest.append_left segs
    (fun h => hLen ▸ List.length_pos_iff.mpr h) y4
    hTop4 (by rwa [hLen]) (by fits) (by simpa [hLen] using hEnd) hRecs
  have emit := em4.seq em5
  rw [List.nil_append] at emit
  obtain ⟨hLaw, hDepth, hMass⟩ := hEntry (y5.comap (bankEntry rAdm rCartier)) hm5 hE5
    (fun m => hm5 ▸ hBound4.2 m)
  have fin := rest.append_right
  rw [SegmentIssuer.withPointers_length] at fin
  exact spec.finish_weight y y5 t (segs.map Segments.bits) weight emit
    fin (hPointer ▸ hT5) (hm5 ▸ hReady) hFitT (fun i => hm5 ▸ hSums i)
    (List.forall_mem_map.mpr hCap) hLaw hDepth hMass (by omega)

/-- **Stages 3–7 of the local guard tail.** Start from `x`, with the address `topPtr` of the tail
header `tcfg` in `rTopHdr`, its word `5` (`tcfg.admCfgPtr`) in memory and, at that address, the
words of the admission header `acfg`. Suppose that the admission code makes `admOk` nonzero
exactly when `admit` holds and, if it admits, leaves `lamIdx` in `admLam` and `tcfg.gatherHdr` in
header word `6`; that after the gather, memory holds the records `segs` and header words
`7`–`11`, whose end of records is `tcfg.recsBase + 12 * tcfg.J`; that `spec` applies to the
stored claims, with row sums `t`; and that the entry test accepts with mass `card / 2 ^ R`. Then,
with fuel at least `57 + admT + gatherT + issueBound + spec.time + entryT`, the job mass is
`spec.eval t • (card • weight (segs.map Segments.bits))` if `admit` holds and zero otherwise. -/
theorem branch_weight {M : Type u} [AddCommMonoid M]
    {w rAdm rCartier topPtr cap Kcard admT gatherT issueBound entryT R card fuel pc lamIdx : ℕ}
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (weight : List (List Bool) → M) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode (totalRegs rAdm rCartier)}
    (spec : TallyCode.Spec.{u} code (bankEntry rAdm rCartier) w tcfg.tallyCfgPtr tcfg.cABase Kcard
      tcfg.J)
    (hPointer : code.pointer = bankTally rAdm rCartier FixedClaimFieldTally.cfgReg)
    (t : Fin Kcard → ℕ) (admit : Prop) [Decidable admit] (segs : List Segments)
    (P : Data rCartier → Prop) (law : PMF Bool) (x : Data (totalRegs rAdm rCartier))
    (placed : Cslib.Program.Contains program pc
      (admission (admTest (rCartier := rCartier) admCode admIn) (bankAdm rAdm rCartier admOk)
        (rTmp rAdm rCartier) pc (tailBody code admLam cartierCode cartierCfgReg cartierOut
          (pc + (admTest (rCartier := rCartier) admCode admIn).size + 1))))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr) (hPtr : x.mem (topPtr + 5) = tcfg.admCfgPtr)
    (hAdmStored : Block.HoldsList tcfg.admCfgPtr acfg.words x.mem)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hFitTop : Fits w (topPtr + 11)) (hFitAdm : Fits w (tcfg.admCfgPtr + 13))
    (hAdmFit : ∀ q, (∀ i, admIn i ≠ q) → Fits w (x.regs (bankAdm rAdm rCartier q)))
    (hGathFit : ∀ q, q ≠ LocalDirectoryGather.hdrBase → q ≠ LocalDirectoryGather.basePtr →
      Fits w (x.regs (bankGather rAdm rCartier q)))
    (hMemFit : ∀ m, Fits w (x.mem m))
    (hAdmExec : ∀ z : Data rAdm, z.mem = x.mem →
      (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
      ∃ y3, ExecWithin w admCode z y3 admT ∧
        (y3.regs admOk ≠ 0 ↔ admit) ∧
        (admit → y3.regs admLam = lamIdx) ∧
        (admit → y3.mem (topPtr + 6) = tcfg.gatherHdr))
    (hGatherExec : admit → ∀ y3 : Data (totalRegs rAdm rCartier),
      (∃ z : Data rAdm, z.mem = x.mem ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
        ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx →
      ∃ y4, ExecWithin w LocalDirectoryGather.code
          (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
        segs.length = tcfg.J ∧
        (∀ i : Fin segs.length,
          Stored w y4.mem tcfg.J (tcfg.recsBase + 12 * i.val) segs[i.val]) ∧
        (segs.map fun sg => sg.ticks + 1).sum ≤ issueBound ∧
        (∀ sg ∈ segs, sg.bits.length ≤ cap) ∧
        Block.HoldsList (topPtr + 7) (tcfg.words.drop 7) y4.mem ∧
        spec.Ready y4.mem ∧ (∀ i, Fits w (t i)) ∧
        (∀ i : Fin Kcard,
          (∑ j : Fin tcfg.J, y4.mem (tcfg.cABase + i.val * tcfg.J + j.val)) = t i) ∧
        (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
          (∀ m, Fits w (u.mem m)) →
          ExecRandLaw w cartierCode u P entryT R (fun v => decide (v.regs cartierOut = 1)) law ∧
          AtDepth R (codeComp w cartierCode u) ∧
          law true = (card : ENNReal) / 2 ^ R))
    (hFuel : 57 + admT + gatherT + issueBound + spec.time + entryT ≤ fuel) :
    jobMass w program (pathWeight cap weight) fuel pc x =
      if admit then spec.eval t • (card • weight (segs.map Segments.bits)) else 0 := by
  have hVals (i : Fin 13) : x.mem (tcfg.admCfgPtr + i.val) = acfg.valAt i := by
    simpa only [AdmCfg.words, List.getElem_ofFn] using
      hAdmStored.get i.val (by simp only [AdmCfg.words, List.length_ofFn, Fin.is_lt])
  obtain ⟨y, ⟨t3, ht3, hExec3⟩, ⟨z, hzm, hzIn, hzFr, hzRun⟩, ⟨hOk, hLam, hHdr⟩, hZero, hTop3,
      hFr⟩ :=
    admTest_exec (rCartier := rCartier) admCode admIn hAdmInInj acfg.valAt x
      (fun y3 => (y3.regs admOk ≠ 0 ↔ admit) ∧ (admit → y3.regs admLam = lamIdx) ∧
        (admit → y3.mem (topPtr + 6) = tcfg.gatherHdr))
      hTop hPtr hVals (by fits) hFitAdm hAdmExec
  rw [jobMass.admission _ placed hExec3 hZero (by omega)]
  change (y.regs (bankAdm rAdm rCartier admOk) ≠ 0 ↔ admit) at hOk
  by_cases hAd : admit
  · have hne : y.regs (bankAdm rAdm rCartier admOk) ≠ 0 := hOk.mpr hAd
    simp only [hne, hAd, ↓reduceIte]
    have hZB : z.Bounded w := ⟨fun q => by
        by_cases hq : ∀ i, admIn i ≠ q
        · exact (hzFr q hq).symm ▸ hAdmFit q hq
        · obtain ⟨i, rfl⟩ := not_forall_not.mp hq
          exact (hzIn i).trans (hVals i).symm ▸ hMemFit _, fun m => hzm ▸ hMemFit m⟩
    exact body_weight admLam cartierCode cartierCfgReg cartierOut program weight tcfg spec
      hPointer t segs P law y (admission_contains_body placed) hTop3 (hLam hAd) (hHdr hAd)
      hRecsEnd hFitTop (hzRun.bounded hZB)
      (fun q h0 h1 => (hFr _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
        fun j => (gather_ne_adm q j).symm).symm ▸ hGathFit q h0 h1)
      (fun y3a hA h0 h1 => hGatherExec hAd y3a ⟨z, hzm, hzIn, hA ▸ hzRun⟩ h0 h1) (by omega)
  · have h0 : y.regs (bankAdm rAdm rCartier admOk) = 0 := not_not.mp (mt hOk.mp hAd)
    simp only [h0, hAd, ↓reduceIte]
    exact pathWeight_halt_zero _ _ _

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail
