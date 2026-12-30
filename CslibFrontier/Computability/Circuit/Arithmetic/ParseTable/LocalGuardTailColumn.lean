/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardTailBranch
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnSingleton
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeClaimGuesses

/-!
# The local guard tail as a job column

The local guard tail runs after the prologue of `NativeJobColumnSingleton.program`, in the
caller bank fixed by `LocalGuardTailBranch`. Its first two stages are the packed draws of the
claims `cA` and of the guard bits `cB` (`draws`), whose header is the first five words of the
tail header `TailCfg`. Its stages 3–7 are `admTest` and `tailBody`, whose weight for fixed draws
is `branch_weight`. This file assembles the seven stages into one tail, sums the weight of
stages 3–7 over the draws, and plugs the sum into the completed job column
`NativeJobColumnSingleton.completed_job_column_with_singleton`.

## Main definitions

* `tailCodeWith`: the seven stages of the tail.
* `tailClock`: the fuel of the seven stages.
* `initialCaller`: the caller data that holds the address of the tail header in register `0`.

## Main results

* `completed_local_guard_job_column`: the completed public certificate sum of the job column with
  this tail is the singleton's weight plus, for each valid decoded pair, its count times the sum
  over the admitted draws of the tally's value times the weight of the issued jobs.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail

open Cslib.WordRAM Cslib.WordRAM.GuessFrame Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.BinaryChoice Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer (Segments)
open Cslib.Probability CartierRow
open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary (description Prepared)
open Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
open Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnSingleton
open Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

universe u

/-- Frame of the two packed draws. -/
private def guessFrame (rAdm rCartier : ℕ) : Fin (2 + 8) ↪ Fin (totalRegs rAdm rCartier) :=
  headerFrame (bankGuess rAdm rCartier) fun i => by simp [Fin.ext_iff]; omega

/-- The seven stages of the local guard tail, placed after the prologue of
`NativeJobColumnSingleton.program`: the two packed draws, then the admission test `admTest`
under `BinaryChoice.admission` with `tailBody` as its admitting branch. -/
def tailCodeWith {rAdm rCartier : ℕ} (code : TallyCode (totalRegs rAdm rCartier))
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier) :
    List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
  let pc0 := entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length
  let pc3 := pc0 + (draws (guessFrame rAdm rCartier) pc0).length
  let test := admTest (rCartier := rCartier) admCode admIn
  draws (guessFrame rAdm rCartier) pc0 ++
    admission test (bankAdm rAdm rCartier admOk) (rTmp rAdm rCartier) pc3
      (tailBody code admLam cartierCode cartierCfgReg cartierOut (pc3 + test.size + 1))

/-- Fuel of the seven stages of `tailCodeWith`: the draws of `K * J` claims of `digits` bits and
of `guardBits` guard bits, then the admission code, the gather, the issuer, the tally and the
entry test within `admT`, `gatherT`, `issueBound`, `tallyT` and `entryT` steps. -/
@[expose] def tailClock (digits K J guardBits admT gatherT issueBound tallyT entryT : ℕ) : ℕ :=
  14 + PackedWords.ticks digits (K * J) + (12 + PackedWords.ticks 1 guardBits +
    (57 + admT + gatherT + issueBound + tallyT + entryT))

/-- The caller data with the address `topPtr` of the tail header in register `0`, zero in every
other register, and memory `mem`. -/
@[expose] def initialCaller (rAdm rCartier topPtr : ℕ) (mem : ℕ → ℕ) :
    Data (qRegs rAdm rCartier) :=
  ⟨fun j => if j.val = 0 then topPtr else 0, mem⟩

/-- `initialCaller` fits `w` bits when the header address and the memory do. -/
theorem initialCaller_bounded {w rAdm rCartier topPtr : ℕ} {mem : ℕ → ℕ}
    (hPtr : Fits w topPtr) (hMem : ∀ j, Fits w (mem j)) :
    (initialCaller rAdm rCartier topPtr mem).Bounded w :=
  ⟨fun j => by
    dsimp only [initialCaller]
    split_ifs
    exacts [hPtr, fits_zero w], hMem⟩

/-- All seven stages of `tailCodeWith`, summed over the draws `(cA, cB)`. -/
private theorem localGuard_tail_sum {M : Type u} [AddCommMonoid M]
    {w rAdm rCartier topPtr cap Kcard admT gatherT issueBound entryT R card fuel : ℕ}
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (weight : List (List Bool) → M) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode (totalRegs rAdm rCartier)}
    (spec : TallyCode.Spec.{u} code (bankEntry rAdm rCartier) w tcfg.tallyCfgPtr tcfg.cABase Kcard
      tcfg.J)
    (hPointer : code.pointer = bankTally rAdm rCartier FixedClaimFieldTally.cfgReg)
    (admit : (Fin tcfg.guardBits → BitString 1) → Prop) [DecidablePred admit]
    (lamIdx : (Fin tcfg.guardBits → BitString 1) → ℕ)
    (segs : (Fin (Kcard * tcfg.J) → BitString tcfg.digits) → (Fin tcfg.guardBits → BitString 1) →
      List Segments)
    (y0 : Data (totalRegs rAdm rCartier))
    (hPlaced : Cslib.Program.Contains program
      (entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length)
      (tailCodeWith code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut))
    (hTop : y0.regs (rTopHdr rAdm rCartier) = topPtr)
    (hTailStored : Block.HoldsList topPtr (tcfg.words.take 6) y0.mem)
    (hAdmStored : Block.HoldsList tcfg.admCfgPtr acfg.words y0.mem)
    (hKJ : tcfg.kTimesJ = Kcard * tcfg.J) (hDigW : tcfg.digits ≤ w)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hTopBelowA : topPtr + 6 ≤ tcfg.cABase) (hAdmBelowA : tcfg.admCfgPtr + 13 ≤ tcfg.cABase)
    (hABelowB : tcfg.cABase + Kcard * tcfg.J ≤ tcfg.cBBase)
    (hFitTop : Fits w (topPtr + 11)) (hFitAdmCfg : Fits w (tcfg.admCfgPtr + 13))
    (hFitCAEnd : Fits w (tcfg.cABase + Kcard * tcfg.J))
    (hFitCBEnd : Fits w (tcfg.cBBase + tcfg.guardBits))
    (hAdmFit0 : ∀ q, Fits w (y0.regs (bankAdm rAdm rCartier q)))
    (hGathFit0 : ∀ q, Fits w (y0.regs (bankGather rAdm rCartier q)))
    (hMemFit0 : ∀ t, Fits w (y0.mem t))
    (hBranch : ∀ (cA : Fin (Kcard * tcfg.J) → BitString tcfg.digits)
        (cB : Fin tcfg.guardBits → BitString 1), ∃ (P : Data rCartier → Prop) (law : PMF Bool),
      let memAB := PackedWords.install (PackedWords.install y0.mem tcfg.cABase cA) tcfg.cBBase cB
      (∀ z : Data rAdm, z.mem = memAB →
        (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
        ∃ y3, ExecWithin w admCode z y3 admT ∧
          (y3.regs admOk ≠ 0 ↔ admit cB) ∧
          (admit cB → y3.regs admLam = lamIdx cB) ∧
          (admit cB → y3.mem (topPtr + 6) = tcfg.gatherHdr)) ∧
      (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
        (∃ z : Data rAdm, z.mem = memAB ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
          ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
        y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
        y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx cB →
        ∃ y4, ExecWithin w LocalDirectoryGather.code
            (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
          (segs cA cB).length = tcfg.J ∧
          (∀ i : Fin (segs cA cB).length,
            SegmentIssuer.Stored w y4.mem tcfg.J (tcfg.recsBase + 12 * i.val)
              (segs cA cB)[i.val]) ∧
          ((segs cA cB).map fun sg => sg.ticks + 1).sum ≤ issueBound ∧
          (∀ sg ∈ segs cA cB, sg.bits.length ≤ cap) ∧
          Block.HoldsList (topPtr + 7) (tcfg.words.drop 7) y4.mem ∧
          spec.Ready y4.mem ∧
          (∀ i : Fin Kcard, Fits w (totals (guessedClaims cA) i)) ∧
          (∀ i : Fin Kcard, ∑ j : Fin tcfg.J, y4.mem (tcfg.cABase + i.val * tcfg.J + j.val) =
            ∑ j : Fin tcfg.J, memAB (tcfg.cABase + i.val * tcfg.J + j.val)) ∧
          (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
            (∀ t, Fits w (u.mem t)) →
            ExecRandLaw w cartierCode u P entryT R (fun v => decide (v.regs cartierOut = 1)) law ∧
            AtDepth R (codeComp w cartierCode u) ∧
            law true = (card : ENNReal) / 2 ^ R)))
    (hFuel : tailClock tcfg.digits Kcard tcfg.J tcfg.guardBits admT gatherT issueBound spec.time
      entryT ≤ fuel) :
    jobMass w program (pathWeight cap weight) fuel
      (entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length) y0 =
      ∑ cA : Fin (Kcard * tcfg.J) → BitString tcfg.digits,
        ∑ cB : Fin tcfg.guardBits → BitString 1,
          if admit cB then
            spec.eval (totals (guessedClaims cA)) •
              (card • weight ((segs cA cB).map Segments.bits))
          else 0 := by
  dsimp only [tailCodeWith] at hPlaced
  have hAB : Block.HoldsList topPtr
      [tcfg.cABase, tcfg.kTimesJ, tcfg.digits, tcfg.cBBase, tcfg.guardBits] y0.mem :=
    hTailStored.take 5
  rw [hKJ] at hAB
  have h1W : 1 ≤ w :=
    Nat.pos_of_ne_zero (Nat.one_lt_two_pow_iff.mp (show Fits w 1 by fits))
  refine draws_weight program y0 (guessFrame rAdm rCartier) _ _ hPlaced.append_left hTop hAB
    (fun i _ hi => Or.inl (by omega)) hDigW (hFitTop.of_le (by omega)) hFitCAEnd hFitCBEnd
    hFuel ?_
  intro cA cB z t ht hzm hzTop hzFr
  have low (q : ℕ) (hq : q < tcfg.cABase) : z.mem q = y0.mem q := by
    rw [hzm, PackedWords.install_outside _ _ _ (Or.inl (by omega)),
      PackedWords.install_outside _ _ _ (Or.inl hq)]
  have hCARead (i : Fin Kcard) (j : Fin tcfg.J) :
      z.mem (tcfg.cABase + i.val * tcfg.J + j.val) = (guessedClaims cA j i).val := by
    have hidx : i.val * tcfg.J + j.val < Kcard * tcfg.J := by
      rw [Nat.mul_comm i.val]
      exact Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt
    rw [hzm, PackedWords.install_outside _ _ _ (Or.inl (by omega)),
      Nat.add_assoc tcfg.cABase (i.val * tcfg.J) j.val,
      PackedWords.install_read (i := ⟨i.val * tcfg.J + j.val, hidx⟩)]
    rfl
  have hKeep {i : Fin (totalRegs rAdm rCartier)} (hi : 74 ≤ i.val) : z.regs i = y0.regs i :=
    hzFr i (headerFrame_ne _ _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      fun j => by simp [Fin.ext_iff]; omega)
  obtain ⟨P, law, hAdmBr, hGathBr⟩ := hBranch cA cB
  refine branch_weight (cap := cap) (gatherT := gatherT) (issueBound := issueBound)
    (entryT := entryT) (R := R) (card := card) (lamIdx := lamIdx cB) admCode admIn admOk admLam
    hAdmInInj cartierCode cartierCfgReg cartierOut program weight tcfg acfg spec hPointer
    (totals (guessedClaims cA)) (admit cB) (segs cA cB) P law z hPlaced.append_right hzTop
    ((low _ (by omega)).trans (hTailStored.get 5 (by simp [TailCfg.words])))
    (hAdmStored.frame fun q _ h => low q (by simp [AdmCfg.words] at h; omega))
    hRecsEnd hFitTop hFitAdmCfg
    (fun q _ => (hKeep (i := bankAdm rAdm rCartier q) (by simp; omega)).symm ▸ hAdmFit0 q)
    (fun q _ _ => (hKeep (i := bankGather rAdm rCartier q) (by simp; omega)).symm ▸ hGathFit0 q)
    (hzm ▸ PackedWords.install_fits h1W _ _ cB (PackedWords.install_fits hDigW _ _ cA hMemFit0))
    (fun z' hm hIn => hAdmBr z' (hm.trans hzm) hIn)
    (fun hAd y3 ⟨z', hm, hIn, hRun⟩ h0 h1 => ?_) ht
  obtain ⟨y4, hRun4, hLen, hRecs, hTicks, hCap, hSt4, hReady, hFitT, hKeep4, hEntry⟩ :=
    hGathBr y3 hAd ⟨z', hm.trans hzm, hIn, hRun⟩ h0 h1
  exact ⟨y4, hRun4, hLen, hRecs, hTicks, hCap, hSt4, hReady, hFitT,
    fun i => (hKeep4 i).trans (Finset.sum_congr rfl fun j _ => hzm ▸ hCARead i j), hEntry⟩

/-- **The local guard tail as a completed job column.** Run `NativeJobColumnSingleton.program`
with the tail `tailCodeWith` from caller registers `x` that fit the word size and hold the address
`topPtr` of the tail header `tcfg` in register `0`. Suppose that the hypotheses of
`NativeJobColumnSingleton.completed_job_column_with_singleton` hold for the prologue, that
`hClock` bounds the clock with the fuel `tailClock` of the tail, that the tail header, the
admission header `acfg` and the two draws fit the layout (`hTopBelowA`, `hAdmBelowA`, `hABelowB`
and the fit hypotheses), and that after each valid guess and copy (`hSuffix`) memory holds header
words `0`–`5` at `topPtr` and `acfg.words` at `tcfg.admCfgPtr`, while for every pair of draws
`(cA, cB)` the admission code, the gather (which keeps the row sums of the claims) and the entry
test behave as `branch_weight` asks, with an entry law that may depend on the draws.
Then the completed public certificate sum, with each accepted job list weighted by `weight`, is
`weight []` when `target = seed`, plus for each valid decoded pair its count `card` times the sum
over the admitted draws of `spec.eval (totals (guessedClaims cA)) • weight jobs`. -/
theorem completed_local_guard_job_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Type u} [AddCommMonoid M]
    {w rD dw h b H L rAdm rCartier topPtr cap Kcard admT gatherT issueBound entryT R
      reserved clock : ℕ}
    (D : NativeBoundary.Stored rD dw) (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H)
    (src base dest targetBase seedBase : ℕ) (x : Data (qRegs rAdm rCartier))
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (weight : List (List Bool) → M) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode (totalRegs rAdm rCartier)}
    (spec : TallyCode.Spec.{u} code (bankEntry rAdm rCartier) w tcfg.tallyCfgPtr tcfg.cABase Kcard
      tcfg.J)
    (hPointer : code.pointer = bankTally rAdm rCartier FixedClaimFieldTally.cfgReg)
    (admit : (Fin tcfg.guardBits → BitString 1) → Prop) [DecidablePred admit]
    (lamIdx : (Fin tcfg.guardBits → BitString 1) → ℕ)
    (segs : Index ι (Fin b) H → (ι → Fin (L + 1)) →
      (Fin (Kcard * tcfg.J) → BitString tcfg.digits) → (Fin tcfg.guardBits → BitString 1) →
        List Segments)
    (card : Index ι (Fin b) H → (ι → Fin (L + 1)) → ℕ)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hx : x.Bounded w) (hx0 : x.regs ⟨0, by dsimp only [qRegs]; omega⟩ = topPtr)
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0)
    (hTargetFit : Fits w (targetBase + (h + 2))) (hSeedFit : Fits w (seedBase + (h + 2)))
    (hTarget : ∀ j : Fin (h + 2), x.mem (targetBase + j.val) =
      indexWords param (Equiv.refl _) target j)
    (hSeed : ∀ j : Fin (h + 2), x.mem (seedBase + j.val) =
      indexWords param (Equiv.refl _) seed j)
    (hClock : max (10 * (h + 2) + 3)
      (PackedWords.ticks w (NativeColumnGuess.words h) +
        NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) +
        tailClock tcfg.digits Kcard tcfg.J tcfg.guardBits admT gatherT issueBound spec.time entryT +
          2) + 2 ≤ clock)
    (hKJ : tcfg.kTimesJ = Kcard * tcfg.J) (hDigW : tcfg.digits ≤ w)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hTopBelowA : topPtr + 6 ≤ tcfg.cABase) (hAdmBelowA : tcfg.admCfgPtr + 13 ≤ tcfg.cABase)
    (hABelowB : tcfg.cABase + Kcard * tcfg.J ≤ tcfg.cBBase)
    (hFitTop : Fits w (topPtr + 11)) (hFitAdmCfg : Fits w (tcfg.admCfgPtr + 13))
    (hFitCAEnd : Fits w (tcfg.cABase + Kcard * tcfg.J))
    (hFitCBEnd : Fits w (tcfg.cBBase + tcfg.guardBits))
    (hSuffix : ∀ (raw : NativeColumnGuess.Raw w h) (good : NativeColumnGuess.RawValid b H L raw)
      (y : Data (totalRegs rAdm rCartier)),
      let chosen := NativeColumnGuess.choicesEquiv param hH hb hL ⟨raw, good⟩
      let m := fun j => chosen.2.val (param j)
      Prepared D param target chosen.1 m (NativeColumnGuessCopy.layout D h src base dest)
        (PackedWords.install x.mem base raw) y.mem →
      Block.HoldsList topPtr (tcfg.words.take 6) y.mem ∧
      Block.HoldsList tcfg.admCfgPtr acfg.words y.mem ∧
      ∀ (cA : Fin (Kcard * tcfg.J) → BitString tcfg.digits)
          (cB : Fin tcfg.guardBits → BitString 1), ∃ (P : Data rCartier → Prop) (law : PMF Bool),
          let memAB :=
            PackedWords.install (PackedWords.install y.mem tcfg.cABase cA) tcfg.cBBase cB
          (∀ z : Data rAdm, z.mem = memAB →
            (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
            ∃ y3, ExecWithin w admCode z y3 admT ∧
              (y3.regs admOk ≠ 0 ↔ admit cB) ∧
              (admit cB → y3.regs admLam = lamIdx cB) ∧
              (admit cB → y3.mem (topPtr + 6) = tcfg.gatherHdr)) ∧
          (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
            (∃ z : Data rAdm, z.mem = memAB ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
              ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx cB →
            ∃ y4, ExecWithin w LocalDirectoryGather.code
                (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
              (segs chosen.1 m cA cB).length = tcfg.J ∧
              (∀ i : Fin (segs chosen.1 m cA cB).length,
                SegmentIssuer.Stored w y4.mem tcfg.J (tcfg.recsBase + 12 * i.val)
                  (segs chosen.1 m cA cB)[i.val]) ∧
              ((segs chosen.1 m cA cB).map fun sg => sg.ticks + 1).sum ≤ issueBound ∧
              (∀ sg ∈ segs chosen.1 m cA cB, sg.bits.length ≤ cap) ∧
              Block.HoldsList (topPtr + 7) (tcfg.words.drop 7) y4.mem ∧
              spec.Ready y4.mem ∧
              (∀ i : Fin Kcard, Fits w (totals (guessedClaims cA) i)) ∧
              (∀ i : Fin Kcard, ∑ j : Fin tcfg.J, y4.mem (tcfg.cABase + i.val * tcfg.J + j.val) =
                ∑ j : Fin tcfg.J, memAB (tcfg.cABase + i.val * tcfg.J + j.val)) ∧
              (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
                (∀ t, Fits w (u.mem t)) →
                ExecRandLaw w cartierCode u P entryT R
                  (fun v => decide (v.regs cartierOut = 1)) law ∧
                AtDepth R (codeComp w cartierCode u) ∧
                law true = (card chosen.1 m : ENNReal) / 2 ^ R))) :
    let layout := NativeColumnGuessCopy.layout D h src base dest
    let high := caller h targetBase seedBase x
    let start := NativeJobColumnGuess.initial w h b H L base layout high
    let tail := tailCodeWith code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut
    let observe := fun z : JobPath (totalRegs rAdm rCartier) => (z.accepted cap).elim 0 weight
    (∑ slots : Fin clock → Slot w,
      (verifyJobs w (NativeJobColumnSingleton.program tail) clock slots ⟨0, start.regs⟩
        start.mem).elim 0 observe) =
      (if target = seed then weight [] else 0) +
        ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
          let m := fun j => pair.2.val (param j)
          card pair.1 m •
            ∑ cA : Fin (Kcard * tcfg.J) → BitString tcfg.digits,
              ∑ cB : Fin tcfg.guardBits → BitString 1,
                if admit cB then
                  spec.eval (totals (guessedClaims cA)) •
                    weight ((segs pair.1 m cA cB).map Segments.bits)
                else 0 := by
  intro layout high start tail observe
  refine completed_job_column_with_singleton (w := w) (q := qRegs rAdm rCartier)
    (reserved := reserved) (clock := clock)
    (U := tailClock tcfg.digits Kcard tcfg.J tcfg.guardBits admT gatherT issueBound spec.time
      entryT)
    (cap := cap) D param target seed src base dest targetBase seedBase x tail weight
    (fun i m => card i m •
      ∑ cA : Fin (Kcard * tcfg.J) → BitString tcfg.digits, ∑ cB : Fin tcfg.guardBits → BitString 1,
        if admit cB then
          spec.eval (totals (guessedClaims cA)) • weight ((segs i m cA cB).map Segments.bits)
        else 0)
    hH hb hL valid hx hOld hDesc
    hTargetFit hSeedFit hTarget hSeed hClock ?_
  intro raw good y fuel chosen m hPrep hHigh hFuel
  obtain ⟨hTSt, hASt, hBr⟩ := hSuffix raw good y hPrep
  have hCaller (j : Fin (qRegs rAdm rCartier)) : y.regs (callerReg rAdm rCartier j) = x.regs j := by
    simpa only [callerReg, high, caller, Data.banks, Fin.addCases_left, Fin.append_left]
      using hHigh (Fin.castAdd 9 j)
  refine (localGuard_tail_sum admCode admIn admOk admLam hAdmInInj
    cartierCode cartierCfgReg cartierOut (dispatchAfter (prologue (qRegs rAdm rCartier)) tail)
    weight tcfg acfg spec hPointer admit lamIdx (segs chosen.1 m) y
    (dispatchAfter_contains_tail (prologue _) tail)
    ((hCaller _).trans hx0)
    hTSt hASt hKJ hDigW hRecsEnd hTopBelowA hAdmBelowA hABelowB hFitTop hFitAdmCfg
    hFitCAEnd hFitCBEnd
    (fun q => by
      have h := hx.1 ⟨86 + q.val, by have := q.isLt; dsimp only [qRegs]; omega⟩
      rwa [← hCaller, show callerReg rAdm rCartier _ = bankAdm rAdm rCartier q from
        Fin.ext (by simp [callerReg]; omega)] at h)
    (fun q => by
      have h := hx.1 ⟨38 + q.val, by have := q.isLt; dsimp only [qRegs]; omega⟩
      rwa [← hCaller, show callerReg rAdm rCartier _ = bankGather rAdm rCartier q from
        Fin.ext (by simp [callerReg]; omega)] at h)
    (hPrep.image.fits (PackedWords.install_fits le_rfl x.mem base raw hx.2)) hBr hFuel).trans ?_
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  exact Finset.sum_congr rfl fun cA _ => Finset.sum_congr rfl fun cB _ => by
    split_ifs
    exacts [smul_comm _ _ _, rfl]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail
