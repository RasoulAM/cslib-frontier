/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.Registers
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.Exec.WitnessBase
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Internal Migration Register Banks, Witness Arrays, and Frame Helpers

Internal register banks (`mOldHp`, `mOldCp`, `mNewHp`, `mNewCp`), `RealizesBounded` source/scratch
register arrays (`src*`, `tmp*`), width-independence simp lemmas, register-frame bundling
(`MigFrame`), frontier-preserving witness/subroutine execution helpers (`execWitness_mig`,
`exec_wOldItemWords`, `exec_wNewItemWords`, `exec_wTargetCap`, `exec_wWriteParams`,
`loadOldParams_exec`, `loadNewParams_exec`, `exec_grow`, `exec_shrink`), and shared
representation/ABI framing lemmas used privately across `Migration.Exec` submodules.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (growCode growPost shrinkCode shrinkPost)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability
open scoped BigOperators ENNReal

attribute [local wram_arith] epochHashSpace epochQBits epochHashB qBits offHashParams offCompParams

private theorem mReg_lt_160 (i : Fin 160) : (mReg i).val < 160 := i.isLt

/-- Hardware frontier register `1`. -/
noncomputable abbrev mFr : Fin rResize := mReg 1
/-- Relocated item-base register `14`. -/
noncomputable abbrev mItemBase : Fin rResize := mReg 14
/-- Hash-seed base register `15` (`metaBase + 225`). -/
noncomputable abbrev mHashBase : Fin rResize := mReg 15

/-- New-epoch metadata base address register `146` (`base + offCompItems U w N_old`). -/
noncomputable abbrev mNewMeta : Fin rResize := mReg 146
/-- New-epoch arena base address register `147` (`mNewMeta + mOffNew`). -/
noncomputable abbrev mArena : Fin rResize := mReg 147
/-- Right-shifted old-item destination base register `148`. -/
noncomputable abbrev mOldItemDst : Fin rResize := mReg 148
/-- Target capacity `N_new = targetCap U n` register `149`. -/
noncomputable abbrev mNNew : Fin rResize := mReg 149
/-- New-epoch item-offset `offCompItems U w N_new` register `150`. -/
noncomputable abbrev mOffNew : Fin rResize := mReg 150
/-- New-epoch hash-space output scratch register `151`. -/
noncomputable abbrev mHSpaceNew : Fin rResize := mReg 151
/-- Old-epoch compacted item-word count register `152`. -/
noncomputable abbrev mIwOld : Fin rResize := mReg 152
/-- New-epoch compacted item-word count register `153`. -/
noncomputable abbrev mIwNew : Fin rResize := mReg 153
/-- Migration arena word-count register `154` (`max iwOld iwNew + 6`). -/
noncomputable abbrev mArenaWords : Fin rResize := mReg 154
/-- Migration peak hardware-frontier register `155`. -/
noncomputable abbrev mPeakFront : Fin rResize := mReg 155
/-- Temporary address scratch register `156`. -/
noncomputable abbrev mTmpA : Fin rResize := mReg 156
/-- Secondary temporary address scratch register `157`. -/
noncomputable abbrev mTmpB : Fin rResize := mReg 157
/-- Reconstructed key output register `158` (`deleteLastOneCode`). -/
noncomputable abbrev mU0 : Fin rResize := mReg 158
/-- Reconstructed value output register `159` (`deleteLastOneCode`). -/
noncomputable abbrev mV0 : Fin rResize := mReg 159

/-- Old-epoch `HashParams` register bank (`32..50`). -/
@[expose] noncomputable def mOldHp (i : Fin 19) : Fin rResize := mReg ⟨32 + i.val, by omega⟩
/-- Old-epoch `CompParams` register bank (`52..87`). -/
@[expose] noncomputable def mOldCp (i : Fin 36) : Fin rResize := mReg ⟨52 + i.val, by omega⟩
/-- New-epoch `HashParams` register bank (`90..108`). -/
@[expose] noncomputable def mNewHp (i : Fin 19) : Fin rResize := mReg ⟨90 + i.val, by omega⟩
/-- New-epoch `CompParams` register bank (`110..145`). -/
@[expose] noncomputable def mNewCp (i : Fin 36) : Fin rResize := mReg ⟨110 + i.val, by omega⟩

@[simp] theorem val_mOldHp (i : Fin 19) : (mOldHp i).val = 32 + i.val := rfl
@[simp] theorem val_mOldCp (i : Fin 36) : (mOldCp i).val = 52 + i.val := rfl
@[simp] theorem val_mNewHp (i : Fin 19) : (mNewHp i).val = 90 + i.val := rfl
@[simp] theorem val_mNewCp (i : Fin 36) : (mNewCp i).val = 110 + i.val := rfl

theorem mOldHp_lt_160 (i : Fin 19) : (mOldHp i).val < 160 := by rw [val_mOldHp]; omega
theorem mOldCp_lt_160 (i : Fin 36) : (mOldCp i).val < 160 := by rw [val_mOldCp]; omega
theorem mNewHp_lt_160 (i : Fin 19) : (mNewHp i).val < 160 := by rw [val_mNewHp]; omega
theorem mNewCp_lt_160 (i : Fin 36) : (mNewCp i).val < 160 := by rw [val_mNewCp]; omega

theorem mOldHp_inj : Function.Injective mOldHp := fun i j h =>
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [mOldHp] at hv; omega)
theorem mOldCp_inj : Function.Injective mOldCp := fun i j h =>
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [mOldCp] at hv; omega)
theorem mNewHp_inj : Function.Injective mNewHp := fun i j h =>
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [mNewHp] at hv; omega)
theorem mNewCp_inj : Function.Injective mNewCp := fun i j h =>
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [mNewCp] at hv; omega)

theorem mOldHp_ne_mReg (i : Fin 19) {c : Fin 160} (hc : c.val < 32 ∨ 51 ≤ c.val) :
    mOldHp i ≠ mReg c := fun h => by
  have hv := congrArg Fin.val h; rw [val_mOldHp, val_mReg] at hv; omega

theorem mOldCp_ne_mReg (i : Fin 36) {c : Fin 160} (hc : c.val < 52 ∨ 88 ≤ c.val) :
    mOldCp i ≠ mReg c := fun h => by
  have hv := congrArg Fin.val h; rw [val_mOldCp, val_mReg] at hv; omega

theorem mNewHp_ne_mReg (i : Fin 19) {c : Fin 160} (hc : c.val < 90 ∨ 109 ≤ c.val) :
    mNewHp i ≠ mReg c := fun h => by
  have hv := congrArg Fin.val h; rw [val_mNewHp, val_mReg] at hv; omega

theorem mNewCp_ne_mReg (i : Fin 36) {c : Fin 160} (hc : c.val < 110 ∨ 146 ≤ c.val) :
    mNewCp i ≠ mReg c := fun h => by
  have hv := congrArg Fin.val h; rw [val_mNewCp, val_mReg] at hv; omega

private theorem mShrink_nodup : ([mK, mIdx, mOne] : List (Fin rResize)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
    mK, mIdx, mOne, mReg_inj]
  decide

theorem mResample_nodup :
    ([mHashBase, mNewHp ⟨3, by decide⟩, mNewHp ⟨2, by decide⟩, mNewHp ⟨10, by decide⟩,
      mCur, mIdx, mK, mOne, mRes] : List (Fin rResize)).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
    mHashBase, mNewHp, mCur, mIdx, mK, mOne, mRes, mReg_inj]
  decide


private theorem factor_mItemWords_le : wItemWords.factor ≤ migFactor :=
  factor_wItemWords_le.trans inEpochFactor_le_migFactor

/-- Source register map for old-epoch `compItemWordsGenProg`. -/
@[expose] noncomputable def srcOldIw := pairSrc mOldCp (reg1 mCnt)
/-- Output/scratch register map for old-epoch `compItemWordsGenProg`. -/
@[expose] noncomputable def tmpOldIw :=
  mkTmp (baseOff := 160) ![mIwOld] (migTmpHb scratch_wItemWords_le)

/-- Source register map for new-epoch `compItemWordsGenProg`. -/
@[expose] noncomputable def srcNewIw := pairSrc mNewCp (reg1 mCnt)
/-- Output/scratch register map for new-epoch `compItemWordsGenProg`. -/
@[expose] noncomputable def tmpNewIw :=
  mkTmp (baseOff := 160) ![mIwNew] (migTmpHb scratch_wItemWords_le)

/-- Source register map for `computeTargetCapProg`. -/
@[expose] noncomputable def srcTargetCap := pairSrc (reg1 mBase) (reg1 mCnt)
/-- Output/scratch register map for `computeTargetCapProg`. -/
@[expose] noncomputable def tmpTargetCap :=
  mkTmp (baseOff := 160) ![mNNew] (migTmpHb scratch_wTargetCap_le)

/-- Source register map for `writeEpochParamsGenProg`. -/
@[expose] noncomputable def srcWriteParams :=
  pairSrc (pairSrc (reg1 mBase) (reg1 mTmpA))
    (pairSrc (reg1 mNNew) (pairSrc (reg1 mCnt) (reg1 mCnt)))
/-- Output/scratch register map for `writeEpochParamsGenProg`. -/
@[expose] noncomputable def tmpWriteParams :=
  mkTmp (baseOff := 160) ![mOffNew, mHSpaceNew] (migTmpHb scratch_wWriteParams_le)

/-- Source register map for `copyRightwardProg`. -/
@[expose] noncomputable def srcCopyRight :=
  pairSrc (pairSrc (reg1 mNewMeta) (reg1 mOldItemDst)) (reg1 mIwOld)
/-- Scratch register map for `copyRightwardProg`. -/
@[expose] noncomputable def tmpCopyRight :=
  mkTmp (baseOff := 160) ![] (migTmpHb scratch_wCopyRight_le)

/-- Source register map for `copyLeftwardProg`. -/
@[expose] noncomputable def srcCopyLeft :=
  pairSrc (pairSrc (reg1 mTmpA) (reg1 mTmpB)) (reg1 mCur)
/-- Scratch register map for `copyLeftwardProg`. -/
@[expose] noncomputable def tmpCopyLeft :=
  mkTmp (baseOff := 160) ![] (migTmpHb scratch_wCopyLeft_le)

/-- Source register map for `initNewEpochMetaProg`. -/
@[expose] noncomputable def srcInitNewMeta :=
  pairSrc (pairSrc mNewHp mNewCp) (reg1 mTmpA)
/-- Scratch register map for `initNewEpochMetaProg`. -/
@[expose] noncomputable def tmpInitNewMeta :=
  mkTmp (baseOff := 160) ![] (migTmpHb scratch_wInitNewMeta_le)

/-- Source register map for `readOldItemKeyValGenProg`. -/
@[expose] noncomputable def srcReadOldKV :=
  pairSrc (pairSrc (pairSrc mOldHp mOldCp) (pairSrc (reg1 mBase) (reg1 mItemBase)))
    (reg1 mZero)
/-- Output/scratch register map for `readOldItemKeyValGenProg`. -/
@[expose] noncomputable def tmpReadOldKV :=
  mkTmp (baseOff := 160) ![mU0, mV0] (migTmpHb scratch_wReadOldKV_le)

/-- Source register map for `streamInsertFreshGenProg`. -/
@[expose] noncomputable def srcStreamIns :=
  pairSrc (pairSrc (pairSrc mNewHp mNewCp) (pairSrc (reg1 mBase) (reg1 mItemBase)))
    (pairSrc (reg1 mArgU) (reg1 mArgV))
/-- Scratch register map for `streamInsertFreshGenProg`. -/
@[expose] noncomputable def tmpStreamIns :=
  mkTmp (baseOff := 160) ![] (migTmpHb scratch_wStreamIns_le)

/-- Source register map for `streamAllItemsProg`. -/
@[expose] noncomputable def srcStreamAll :=
  pairSrc
    (pairSrc
      (pairSrc
        (pairSrc (pairSrc mOldHp mOldCp) (pairSrc (reg1 mBase) (reg1 mOldItemDst)))
        (pairSrc (pairSrc mNewHp mNewCp) (pairSrc (reg1 mNewMeta) (reg1 mArena))))
      (reg1 mZero))
    (reg1 mCnt)
/-- Scratch register map for `streamAllItemsProg`. -/
@[expose] noncomputable def tmpStreamAll :=
  mkTmp (baseOff := 160) ![mCur] (migTmpHb scratch_wStreamAll_le)

private theorem tmpOldIw_inj : Function.Injective tmpOldIw :=
  mkTmp_injective _ (outs1_inj mIwOld) (fun i => by fin_cases i; exact mReg_lt_160 _)
private theorem srcOldIw_ne_tmp : ∀ i j, srcOldIw i ≠ tmpOldIw j :=
  src_ne_mkTmp _ (pairSrc_lt mOldCp_lt_160 (fun _ => mReg_lt_160 _)) <|
    pairSrc_ne_outs (fun i a => by fin_cases a; exact mOldCp_ne_mReg i (Or.inr (by decide)))
      (fun _ a => by fin_cases a; exact mReg_ne (by decide))
private theorem tmpOldIw_ne_mFr : ∀ j, tmpOldIw j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a; exact mReg_ne (by decide))
private theorem srcOldIw_ne_mFr : ∀ i, srcOldIw i ≠ mFr :=
  pairSrc_ne_reg (fun i => mOldCp_ne_mReg i (Or.inl (by decide))) (fun _ => mReg_ne (by decide))

private theorem tmpNewIw_inj : Function.Injective tmpNewIw :=
  mkTmp_injective _ (outs1_inj mIwNew) (fun i => by fin_cases i; exact mReg_lt_160 _)
private theorem srcNewIw_ne_tmp : ∀ i j, srcNewIw i ≠ tmpNewIw j :=
  src_ne_mkTmp _ (pairSrc_lt mNewCp_lt_160 (fun _ => mReg_lt_160 _)) <|
    pairSrc_ne_outs (fun i a => by fin_cases a; exact mNewCp_ne_mReg i (Or.inr (by decide)))
      (fun _ a => by fin_cases a; exact mReg_ne (by decide))
private theorem tmpNewIw_ne_mFr : ∀ j, tmpNewIw j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a; exact mReg_ne (by decide))
private theorem srcNewIw_ne_mFr : ∀ i, srcNewIw i ≠ mFr :=
  pairSrc_ne_reg (fun i => mNewCp_ne_mReg i (Or.inl (by decide))) (fun _ => mReg_ne (by decide))

private theorem tmpTargetCap_inj : Function.Injective tmpTargetCap :=
  mkTmp_injective _ (outs1_inj mNNew) (fun i => by fin_cases i; exact mReg_lt_160 _)
private theorem srcTargetCap_ne_tmp : ∀ i j, srcTargetCap i ≠ tmpTargetCap j :=
  src_ne_mkTmp _ (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)) <|
    pairSrc_ne_outs (fun _ a => by fin_cases a; exact mReg_ne (by decide))
      (fun _ a => by fin_cases a; exact mReg_ne (by decide))
private theorem tmpTargetCap_ne_mFr : ∀ j, tmpTargetCap j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a; exact mReg_ne (by decide))
private theorem srcTargetCap_ne_mFr : ∀ i, srcTargetCap i ≠ mFr :=
  pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide))

private theorem tmpWriteParams_inj : Function.Injective tmpWriteParams :=
  mkTmp_injective _ (outs2_inj (mReg_ne (by decide)))
    (fun i => by fin_cases i <;> exact mReg_lt_160 _)
private theorem srcWriteParams_ne_tmp : ∀ i j, srcWriteParams i ≠ tmpWriteParams j :=
  src_ne_mkTmp _
    (pairSrc_lt (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _))
      (pairSrc_lt (fun _ => mReg_lt_160 _)
        (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)))) <|
    pairSrc_ne_outs
      (pairSrc_ne_outs (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))
        (fun _ a => by fin_cases a <;> exact mReg_ne (by decide)))
      (pairSrc_ne_outs (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))
        (pairSrc_ne_outs (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))
          (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))))
private theorem tmpWriteParams_ne_mFr : ∀ j, tmpWriteParams j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a <;> exact mReg_ne (by decide))
private theorem srcWriteParams_ne_mFr : ∀ i, srcWriteParams i ≠ mFr :=
  pairSrc_ne_reg
    (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide)))
    (pairSrc_ne_reg (fun _ => mReg_ne (by decide))
      (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide))))

theorem tmpCopyRight_inj : Function.Injective tmpCopyRight :=
  mkTmp_injective _ (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
theorem srcCopyRight_ne_tmp : ∀ i j, srcCopyRight i ≠ tmpCopyRight j :=
  src_ne_mkTmp _
    (pairSrc_lt (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _))
      (fun _ => mReg_lt_160 _))
    (fun _ a => Fin.elim0 a)
theorem tmpCopyRight_ne_mFr : ∀ j, tmpCopyRight j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => Fin.elim0 a)
theorem srcCopyRight_ne_mFr : ∀ i, srcCopyRight i ≠ mFr :=
  pairSrc_ne_reg (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide)))
    (fun _ => mReg_ne (by decide))

theorem tmpCopyLeft_inj : Function.Injective tmpCopyLeft :=
  mkTmp_injective _ (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
theorem srcCopyLeft_ne_tmp : ∀ i j, srcCopyLeft i ≠ tmpCopyLeft j :=
  src_ne_mkTmp _
    (pairSrc_lt (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _))
      (fun _ => mReg_lt_160 _))
    (fun _ a => Fin.elim0 a)
theorem tmpCopyLeft_ne_mFr : ∀ j, tmpCopyLeft j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => Fin.elim0 a)
theorem srcCopyLeft_ne_mFr : ∀ i, srcCopyLeft i ≠ mFr :=
  pairSrc_ne_reg (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide)))
    (fun _ => mReg_ne (by decide))

theorem tmpInitNewMeta_inj : Function.Injective tmpInitNewMeta :=
  mkTmp_injective _ (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
theorem srcInitNewMeta_ne_tmp : ∀ i j, srcInitNewMeta i ≠ tmpInitNewMeta j :=
  src_ne_mkTmp _
    (pairSrc_lt (pairSrc_lt mNewHp_lt_160 mNewCp_lt_160) (fun _ => mReg_lt_160 _))
    (fun _ a => Fin.elim0 a)
theorem tmpInitNewMeta_ne_mFr : ∀ j, tmpInitNewMeta j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => Fin.elim0 a)
theorem srcInitNewMeta_ne_mFr : ∀ i, srcInitNewMeta i ≠ mFr :=
  pairSrc_ne_reg
    (pairSrc_ne_reg (fun i => mNewHp_ne_mReg i (Or.inl (by decide)))
      (fun i => mNewCp_ne_mReg i (Or.inl (by decide))))
    (fun _ => mReg_ne (by decide))

theorem tmpReadOldKV_inj : Function.Injective tmpReadOldKV :=
  mkTmp_injective _ (outs2_inj (mReg_ne (by decide)))
    (fun i => by fin_cases i <;> exact mReg_lt_160 _)
theorem srcReadOldKV_ne_tmp : ∀ i j, srcReadOldKV i ≠ tmpReadOldKV j :=
  src_ne_mkTmp _
    (pairSrc_lt
      (pairSrc_lt (pairSrc_lt mOldHp_lt_160 mOldCp_lt_160)
        (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)))
      (fun _ => mReg_lt_160 _)) <|
    pairSrc_ne_outs
      (pairSrc_ne_outs
        (pairSrc_ne_outs
          (fun i a => by fin_cases a <;> exact mOldHp_ne_mReg i (Or.inr (by decide)))
          (fun i a => by fin_cases a <;> exact mOldCp_ne_mReg i (Or.inr (by decide))))
        (pairSrc_ne_outs (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))
          (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))))
      (fun _ a => by fin_cases a <;> exact mReg_ne (by decide))
theorem tmpReadOldKV_ne_mFr : ∀ j, tmpReadOldKV j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a <;> exact mReg_ne (by decide))
theorem srcReadOldKV_ne_mFr : ∀ i, srcReadOldKV i ≠ mFr :=
  pairSrc_ne_reg
    (pairSrc_ne_reg
      (pairSrc_ne_reg (fun i => mOldHp_ne_mReg i (Or.inl (by decide)))
        (fun i => mOldCp_ne_mReg i (Or.inl (by decide))))
      (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide))))
    (fun _ => mReg_ne (by decide))

theorem tmpStreamIns_inj : Function.Injective tmpStreamIns :=
  mkTmp_injective _ (fun a => Fin.elim0 a) (fun a => Fin.elim0 a)
theorem srcStreamIns_ne_tmp : ∀ i j, srcStreamIns i ≠ tmpStreamIns j :=
  src_ne_mkTmp _
    (pairSrc_lt
      (pairSrc_lt (pairSrc_lt mNewHp_lt_160 mNewCp_lt_160)
        (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)))
      (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)))
    (fun _ a => Fin.elim0 a)
theorem tmpStreamIns_ne_mFr : ∀ j, tmpStreamIns j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => Fin.elim0 a)
theorem srcStreamIns_ne_mFr : ∀ i, srcStreamIns i ≠ mFr :=
  pairSrc_ne_reg
    (pairSrc_ne_reg
      (pairSrc_ne_reg (fun i => mNewHp_ne_mReg i (Or.inl (by decide)))
        (fun i => mNewCp_ne_mReg i (Or.inl (by decide))))
      (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide))))
    (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide)))

theorem tmpStreamAll_inj : Function.Injective tmpStreamAll :=
  mkTmp_injective _ (outs1_inj mCur) (fun i => by fin_cases i; exact mReg_lt_160 _)
theorem srcStreamAll_ne_tmp : ∀ i j, srcStreamAll i ≠ tmpStreamAll j :=
  src_ne_mkTmp _
    (pairSrc_lt
      (pairSrc_lt
        (pairSrc_lt
          (pairSrc_lt (pairSrc_lt mOldHp_lt_160 mOldCp_lt_160)
            (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _)))
          (pairSrc_lt (pairSrc_lt mNewHp_lt_160 mNewCp_lt_160)
            (pairSrc_lt (fun _ => mReg_lt_160 _) (fun _ => mReg_lt_160 _))))
        (fun _ => mReg_lt_160 _))
      (fun _ => mReg_lt_160 _)) <|
    pairSrc_ne_outs
      (pairSrc_ne_outs
        (pairSrc_ne_outs
          (pairSrc_ne_outs
            (pairSrc_ne_outs
              (fun i a => by fin_cases a; exact mOldHp_ne_mReg i (Or.inl (by decide)))
              (fun i a => by fin_cases a; exact mOldCp_ne_mReg i (Or.inl (by decide))))
            (pairSrc_ne_outs (fun _ a => by fin_cases a; exact mReg_ne (by decide))
              (fun _ a => by fin_cases a; exact mReg_ne (by decide))))
          (pairSrc_ne_outs
            (pairSrc_ne_outs
              (fun i a => by fin_cases a; exact mNewHp_ne_mReg i (Or.inl (by decide)))
              (fun i a => by fin_cases a; exact mNewCp_ne_mReg i (Or.inl (by decide))))
            (pairSrc_ne_outs (fun _ a => by fin_cases a; exact mReg_ne (by decide))
              (fun _ a => by fin_cases a; exact mReg_ne (by decide)))))
        (fun _ a => by fin_cases a; exact mReg_ne (by decide)))
      (fun _ a => by fin_cases a; exact mReg_ne (by decide))
theorem tmpStreamAll_ne_mFr : ∀ j, tmpStreamAll j ≠ mFr :=
  mkTmp_ne_reg _ (mReg_lt_160 _) (fun a => by fin_cases a; exact mReg_ne (by decide))
theorem srcStreamAll_ne_mFr : ∀ i, srcStreamAll i ≠ mFr :=
  pairSrc_ne_reg
    (pairSrc_ne_reg
      (pairSrc_ne_reg
        (pairSrc_ne_reg
          (pairSrc_ne_reg (fun i => mOldHp_ne_mReg i (Or.inl (by decide)))
            (fun i => mOldCp_ne_mReg i (Or.inl (by decide))))
          (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide))))
        (pairSrc_ne_reg
          (pairSrc_ne_reg (fun i => mNewHp_ne_mReg i (Or.inl (by decide)))
            (fun i => mNewCp_ne_mReg i (Or.inl (by decide))))
          (pairSrc_ne_reg (fun _ => mReg_ne (by decide)) (fun _ => mReg_ne (by decide)))))
      (fun _ => mReg_ne (by decide)))
    (fun _ => mReg_ne (by decide))

@[simp] theorem not_readsWidth_code_oldIw :
    ¬(wItemWords.code mFr srcOldIw tmpOldIw).ReadsWidth :=
  (wItemWords.code_spec mFr srcOldIw tmpOldIw
    tmpOldIw_inj srcOldIw_ne_tmp tmpOldIw_ne_mFr srcOldIw_ne_mFr).1

@[simp] theorem not_readsWidth_code_newIw :
    ¬(wItemWords.code mFr srcNewIw tmpNewIw).ReadsWidth :=
  (wItemWords.code_spec mFr srcNewIw tmpNewIw
    tmpNewIw_inj srcNewIw_ne_tmp tmpNewIw_ne_mFr srcNewIw_ne_mFr).1

@[simp] theorem not_readsWidth_code_targetCap :
    ¬(wTargetCap.code mFr srcTargetCap tmpTargetCap).ReadsWidth :=
  (wTargetCap.code_spec mFr srcTargetCap tmpTargetCap
    tmpTargetCap_inj srcTargetCap_ne_tmp tmpTargetCap_ne_mFr srcTargetCap_ne_mFr).1

@[simp] theorem not_readsWidth_code_writeParams :
    ¬(wWriteParams.code mFr srcWriteParams tmpWriteParams).ReadsWidth :=
  (wWriteParams.code_spec mFr srcWriteParams tmpWriteParams
    tmpWriteParams_inj srcWriteParams_ne_tmp tmpWriteParams_ne_mFr srcWriteParams_ne_mFr).1

@[simp] theorem not_readsWidth_code_copyRight :
    ¬(wCopyRight.code mFr srcCopyRight tmpCopyRight).ReadsWidth :=
  (wCopyRight.code_spec mFr srcCopyRight tmpCopyRight
    tmpCopyRight_inj srcCopyRight_ne_tmp tmpCopyRight_ne_mFr srcCopyRight_ne_mFr).1

@[simp] theorem not_readsWidth_code_copyLeft :
    ¬(wCopyLeft.code mFr srcCopyLeft tmpCopyLeft).ReadsWidth :=
  (wCopyLeft.code_spec mFr srcCopyLeft tmpCopyLeft
    tmpCopyLeft_inj srcCopyLeft_ne_tmp tmpCopyLeft_ne_mFr srcCopyLeft_ne_mFr).1

@[simp] theorem not_readsWidth_code_initNewMeta :
    ¬(wInitNewMeta.code mFr srcInitNewMeta tmpInitNewMeta).ReadsWidth :=
  (wInitNewMeta.code_spec mFr srcInitNewMeta tmpInitNewMeta
    tmpInitNewMeta_inj srcInitNewMeta_ne_tmp tmpInitNewMeta_ne_mFr srcInitNewMeta_ne_mFr).1

@[simp] theorem not_readsWidth_code_readOldKV :
    ¬(wReadOldKV.code mFr srcReadOldKV tmpReadOldKV).ReadsWidth :=
  (wReadOldKV.code_spec mFr srcReadOldKV tmpReadOldKV
    tmpReadOldKV_inj srcReadOldKV_ne_tmp tmpReadOldKV_ne_mFr srcReadOldKV_ne_mFr).1

@[simp] theorem not_readsWidth_code_streamIns :
    ¬(wStreamIns.code mFr srcStreamIns tmpStreamIns).ReadsWidth :=
  (wStreamIns.code_spec mFr srcStreamIns tmpStreamIns
    tmpStreamIns_inj srcStreamIns_ne_tmp tmpStreamIns_ne_mFr srcStreamIns_ne_mFr).1

@[simp] theorem not_readsWidth_code_streamAll :
    ¬(wStreamAll.code mFr srcStreamAll tmpStreamAll).ReadsWidth :=
  (wStreamAll.code_spec mFr srcStreamAll tmpStreamAll
    tmpStreamAll_inj srcStreamAll_ne_tmp tmpStreamAll_ne_mFr srcStreamAll_ne_mFr).1

private theorem growPost_regs_of_not_mem {s : SData rResize} {reg : Fin rResize}
    (hreg : reg ∉ ([mRes, mCur, mIdx, mOne] : List (Fin rResize))) :
    (growPost () mK mRes mCur mIdx mOne s).regs reg = s.regs reg := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
  update_simp [growPost, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2]

theorem fixedCoupled_of_shift {metaBase srcItemBase dstItemBase U V w N n : ℕ}
    {s_fix s₀ s₁ : Memory.State} (hw : 0 < w)
    (hcpl : FixedCoupled metaBase srcItemBase U V w N s_fix s₀)
    (htot : totalSlots N (compGmAt metaBase U w N s₀.mem) = n)
    (hmeta : ∀ a, metaBase + offCompLM U w N ≤ a ∧ a < metaBase + offCompItems U w N →
      s₁.mem a = s₀.mem a)
    (hitem : ∀ j < compactedItemWords U V w N n,
      s₁.mem (dstItemBase + j) = s₀.mem (srcItemBase + j)) :
    FixedCoupled metaBase dstItemBase U V w N s_fix s₁ ∧
    compGmAt metaBase U w N s₁.mem = compGmAt metaBase U w N s₀.mem := by
  obtain ⟨hlm_eq, hgm_eq, htd_eq, hdt_eq⟩ := compMeta_congr (metaBase := metaBase)
    (U := U) (N := N) hw (fun a hlo hhi => hmeta a ⟨hlo, hhi⟩)
  obtain ⟨hq_eq, hv_eq⟩ := compItemViews_eq_of_copy hw hitem
  exact ⟨hcpl.of_views_eq htot hlm_eq hgm_eq htd_eq hdt_eq hq_eq hv_eq, hgm_eq⟩

/-- Agreement on the caller-supplied ABI input registers `(mBase, mTag, mArgU, mArgV)`. -/
@[expose] def abiPreserved (x y : SData rResize) : Prop :=
  y.regs mBase = x.regs mBase ∧
  y.regs mTag = x.regs mTag ∧
  y.regs mArgU = x.regs mArgU ∧
  y.regs mArgV = x.regs mArgV

theorem abiPreserved_trans {x y z : SData rResize}
    (h₁ : abiPreserved x y) (h₂ : abiPreserved y z) : abiPreserved x z :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩


theorem rootHeaderValid_congr {U V w N n n_init metaBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hhdr : RootHeaderValid U V w N n n_init metaBase mem₂)
    (heq : ∀ a, metaBase ≤ a ∧ a < metaBase + 8 → mem₁ a = mem₂ a) :
    RootHeaderValid U V w N n n_init metaBase mem₁ :=
  ⟨hhdr.fits_U, hhdr.pos_U, hhdr.pos_V,
    (heq _ ⟨le_rfl, by omega⟩).trans hhdr.hdr_U,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_V,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_w,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_keyBits,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_valBits,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_N,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_n,
    (heq _ ⟨by omega, by omega⟩).trans hhdr.hdr_n_init⟩

theorem epochParamsStored_congr {U V w N metaBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hpar : EpochParamsStored U V w N metaBase mem₂)
    (heq : ∀ a, metaBase ≤ a ∧ a < metaBase + 63 → mem₁ a = mem₂ a) :
    EpochParamsStored U V w N metaBase mem₁ :=
  ⟨fun i => (heq _ ⟨by wram_omega, by wram_omega⟩).trans (hpar.hp_eq i),
   fun i => (heq _ ⟨by wram_omega, by wram_omega⟩).trans (hpar.cp_eq i)⟩

theorem hashSpace_bounds_of_fits_offCompItems {U w N metaBase : ℕ}
    (hU : U < 2 ^ w) (hNU : N ≤ U) (hfit_nm : Fits w (metaBase + offCompItems U w N)) :
    225 + ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ≤
      offCompItems U w N ∧
    ReducedKWise.seedWords (qBits U N) (hashB N) (totalMicroBits N) 3 ≤
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ∧
    Fits w ((metaBase + epochHdrWords) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3) ∧
    2 * reducedChunkBits
      (reducedTrinomialStep (qBits U N) (hashB N) (totalMicroBits N)) < w := by
  have h225 : 225 < 2 ^ w := fits_const_of_offCompItems hfit_nm le_rfl
  have hw2 : 2 ≤ w := by rcases w with _ | _ | _ <;> omega
  have hsp_le : 225 + ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3 ≤
      offCompItems U w N := by wram_omega
  have hfit_h : Fits w ((metaBase + epochHdrWords) +
      ReducedKWise.space w (qBits U N) (hashB N) (totalMicroBits N) 3) :=
    hfit_nm.of_le (by wram_omega)
  exact ⟨hsp_le, Nat.le_add_right _ _, hfit_h,
    ReducedKWise.two_mul_reducedChunkBits_lt_of_fits_space
      (two_mul_reducedChunkBits_hash_le hw2 hNU hU.le) hfit_h⟩


/-! ## Shared Register-Frame Bundling and Subprogram Execution Helpers -/

/-- `x` and `y` agree on every fixed migration register `mReg c` (`c : Fin 160`) whose index
is not marked clobbered by `cl`. -/
@[expose] def MigFrame (cl : Fin 160 → Bool) (x y : SData rResize) : Prop :=
  ∀ c : Fin 160, cl c = false → y.regs (mReg c) = x.regs (mReg c)

theorem MigFrame.trans {cl₁ cl₂ : Fin 160 → Bool} {x y z : SData rResize}
    (h₁ : MigFrame cl₁ x y) (h₂ : MigFrame cl₂ y z) :
    MigFrame (fun c => cl₁ c || cl₂ c) x z := fun c hc => by
  have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hc
  exact (h₂ c h2).trans (h₁ c h1)

theorem MigFrame.of_set {c : Fin 160} {v : ℕ} {x : SData rResize} :
    MigFrame (fun k => k == c) x (x.set (mReg c) v) := fun _ hk =>
  Function.update_of_ne (mReg_ne (beq_eq_false_iff_ne.mp hk)) _ _

theorem MigFrame.set_right {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y) {c : Fin 160} {v : ℕ} :
    MigFrame (fun k => cl k || (k == c)) x (y.set (mReg c) v) :=
  h.trans MigFrame.of_set

theorem MigFrame.abi {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y) (hab : (cl 0 || cl 2 || cl 3 || cl 4) = false) :
    abiPreserved x y := by
  simp only [Bool.or_eq_false_iff] at hab
  exact ⟨h 0 hab.1.1.1, h 2 hab.1.1.2, h 3 hab.1.2, h 4 hab.2⟩

private theorem MigFrame.bank {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y) {lo len : ℕ} (hlen : lo + len ≤ 160)
    (hcl : (List.finRange len).all (fun i => !cl ⟨lo + i.val, by omega⟩) = true)
    (i : Fin len) :
    y.regs (mReg ⟨lo + i.val, by omega⟩) = x.regs (mReg ⟨lo + i.val, by omega⟩) :=
  h ⟨lo + i.val, by omega⟩ (by simpa using List.all_eq_true.mp hcl i (List.mem_finRange i))

theorem MigFrame.oldHp {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y)
    (hcl : (List.finRange 19).all (fun i => !cl ⟨32 + i.val, by omega⟩) = true)
    (i : Fin 19) : y.regs (mOldHp i) = x.regs (mOldHp i) :=
  h.bank (by decide) hcl i

theorem MigFrame.oldCp {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y)
    (hcl : (List.finRange 36).all (fun i => !cl ⟨52 + i.val, by omega⟩) = true)
    (i : Fin 36) : y.regs (mOldCp i) = x.regs (mOldCp i) :=
  h.bank (by decide) hcl i

theorem MigFrame.newHp {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y)
    (hcl : (List.finRange 19).all (fun i => !cl ⟨90 + i.val, by omega⟩) = true)
    (i : Fin 19) : y.regs (mNewHp i) = x.regs (mNewHp i) :=
  h.bank (by decide) hcl i

theorem MigFrame.newCp {cl : Fin 160 → Bool} {x y : SData rResize}
    (h : MigFrame cl x y)
    (hcl : (List.finRange 36).all (fun i => !cl ⟨110 + i.val, by omega⟩) = true)
    (i : Fin 36) : y.regs (mNewCp i) = x.regs (mNewCp i) :=
  h.bank (by decide) hcl i

/-- Execute a frontier-preserving `RealizesBounded` witness on `rResize` with scratch above `160`,
rewriting `memoryState mFr (x.toWordRAMData ())` to `⟨x.mem, fr⟩`, projecting output registers via
`mkTmp_castAdd`, and producing a `MigFrame` over all fixed registers `< 160` outside `mFr` and
`outIdx`. -/
theorem execWitness_mig {k l w L_peak fr : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    (W : RealizesBounded.Witness .exact p input output safe (fun _ _ => 0))
    (hfac : W.factor ≤ migFactor)
    (src : Fin k → Fin rResize)
    {outs : Fin l → Fin rResize}
    {hb : 160 + (l + W.scratchSize + 1) ≤ rResize}
    (outIdx : Fin l → Fin 160)
    (houts : ∀ i, outs i = mReg (outIdx i))
    (hi : Function.Injective (mkTmp (baseOff := 160) outs hb))
    (hd : ∀ i j, src i ≠ mkTmp (baseOff := 160) outs hb j)
    (hf : ∀ j, mkTmp (baseOff := 160) outs hb j ≠ mFr)
    (hs : ∀ i, src i ≠ mFr)
    (d : δ) {x : SData rResize} (hx : SingleBounded w x) (hL : fr ≤ L_peak)
    (hxf : x.frontier = fr) (hfr : x.regs mFr = fr)
    (hin : x.regs ∘ src = input d)
    (hsafe : safe w d ⟨x.mem, fr⟩)
    (hv : (Memory.spec w).ValidHistory ⟨x.mem, fr⟩
      ((Memory.spec w).clientHistory ⟨x.mem, fr⟩ (p d)))
    (hfr_eq : ((Memory.spec 0).clientState ⟨x.mem, fr⟩ (p d)).frontier = fr) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite (W.code mFr src (mkTmp (baseOff := 160) outs hb))) x
        (migFactor * (memoryCost (p d) ⟨x.mem, fr⟩ + 1)) (· = y) ∧
      SingleBounded w y ∧
      y.frontier = fr ∧
      y.regs mFr = fr ∧
      y.mem = ((Memory.spec 0).clientState ⟨x.mem, fr⟩ (p d)).mem ∧
      (⟨y.mem, y.frontier⟩ : Memory.State) = (Memory.spec 0).clientState ⟨x.mem, fr⟩ (p d) ∧
      (∀ i : Fin l, y.regs (outs i) =
        output ((Memory.spec 0).clientResult ⟨x.mem, fr⟩ (p d)) i) ∧
      MigFrame (fun c => c == 1 || (List.finRange l).any (fun i => c == outIdx i)) x y := by
  have hms : memoryState mFr (x.toWordRAMData ()) = ⟨x.mem, fr⟩ := Memory.State.ext rfl hfr
  obtain ⟨y, hex, hyb, hyf, hm, hout, hframe⟩ :=
    execWitness W hfac mFr src (mkTmp (baseOff := 160) outs hb) hi hd hf hs d hx (hxf.le.trans hL)
      hin (hms ▸ hsafe) (hms ▸ hv) (by rw [hms, hfr_eq]; exact hxf.symm.le)
  rw [hms] at hex hm hout
  have hyf_eq : y.frontier = fr := hyf.trans hxf
  have hym : y.mem = ((Memory.spec 0).clientState ⟨x.mem, fr⟩ (p d)).mem :=
    congrArg Memory.State.mem hm
  refine ⟨y, hex, hyb, hyf_eq, (congrArg Memory.State.frontier hm).trans hfr_eq, hym,
    Memory.State.ext hym (hyf_eq.trans hfr_eq.symm),
    fun i => by simpa only [mkTmp_castAdd] using hout i, fun c hc => ?_⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, List.mem_finRange,
    true_implies, Bool.not_eq_true] at hc
  refine hframe (mReg c) (mReg_ne hc.1) (mkTmp_ne_reg _ (mReg_lt_160 c) fun a => ?_)
  rw [houts a]; exact mReg_ne (hc.2 a).symm

private theorem exec_wItemWords_aux {U V w N n L_peak : ℕ}
    (cpDst : Fin 36 → Fin rResize) (outIdx : Fin 160)
    (hi : Function.Injective
      (mkTmp (baseOff := 160) ![mReg outIdx] (migTmpHb scratch_wItemWords_le)))
    (hd : ∀ i j, pairSrc cpDst (reg1 mCnt) i ≠
      mkTmp (baseOff := 160) ![mReg outIdx] (migTmpHb scratch_wItemWords_le) j)
    (hf : ∀ j, mkTmp (baseOff := 160) ![mReg outIdx] (migTmpHb scratch_wItemWords_le) j ≠ mFr)
    (hs : ∀ i, pairSrc cpDst (reg1 mCnt) i ≠ mFr)
    {x : SData rResize} (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (hfr_le : x.regs mFr ≤ x.frontier)
    (hw : 0 < w) (hNU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit_iw4 : Fits w (4 + compactedItemWords U V w N n))
    (hcp : ∀ i : Fin 36, x.regs (cpDst i) = mkCompParams U V w N i)
    (hcnt : x.regs mCnt = n) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite (wItemWords.code mFr (pairSrc cpDst (reg1 mCnt))
        (mkTmp (baseOff := 160) ![mReg outIdx] (migTmpHb scratch_wItemWords_le)))) x migFactor
        (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧ y.regs mFr = x.regs mFr ∧
      y.regs (mReg outIdx) = compactedItemWords U V w N n ∧
      MigFrame (fun c => c == 1 || c == outIdx) x y := by
  have hin : x.regs ∘ pairSrc cpDst (reg1 mCnt) =
      WordEncoding.encode (mkCompParams U V w N, n) :=
    (regs_pairSrc (regs_cp_eq hcp) (regs_reg1_eq mCnt hcnt)).eq
  have hsafe :
      CompItemWordsPre w (mkCompParams U V w N, n) (memoryState mFr (x.toWordRAMData ())) :=
    ⟨U, V, N, hw, hNU, hU, hV, rfl, fits_wOffQ_add_three_of_itemWords hw hfit_iw4⟩
  have hv := validProg_compItemWordsGen (mkCompParams U V w N, n)
    (memoryState mFr (x.toWordRAMData ()))
    ⟨wellFormed_memoryState (hx.bdd.toWordRAMData hx.width_eq.le), Nat.zero_le _⟩
  obtain ⟨y, hex, hyb, hyf, hm, hout, hframe⟩ :=
    execWitness wItemWords factor_mItemWords_le mFr (pairSrc cpDst (reg1 mCnt))
      (mkTmp (baseOff := 160) ![mReg outIdx] (migTmpHb scratch_wItemWords_le))
      hi hd hf hs (mkCompParams U V w N, n) hx hL hin hsafe hv
      (by rw [clientState_compItemWordsGenProg]; exact hfr_le)
  rw [memoryCost_compItemWordsGenProg, zero_add, mul_one] at hex
  rw [clientState_compItemWordsGenProg] at hm
  refine ⟨y, hex, hyb, congrArg Memory.State.mem hm, hyf, congrArg Memory.State.frontier hm, ?_,
    fun c hc => ?_⟩
  · have h0 := hout 0
    rwa [mkTmp_castAdd, clientResult_compItemWordsGenProg hw] at h0
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    exact hframe (mReg c) (mReg_ne hc.1)
      (mkTmp_ne_reg _ (mReg_lt_160 c) fun a => by fin_cases a; exact mReg_ne hc.2.symm)

/-- Execute `wItemWords` on the old-epoch parameter bank `(mOldCp, mCnt) → mIwOld`. -/
theorem exec_wOldItemWords {U V w N n L_peak : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak) (hfr_le : x.regs mFr ≤ x.frontier)
    (hw : 0 < w) (hNU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit_iw4 : Fits w (4 + compactedItemWords U V w N n))
    (hcp : ∀ i : Fin 36, x.regs (mOldCp i) = mkCompParams U V w N i)
    (hcnt : x.regs mCnt = n) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite (wItemWords.code mFr srcOldIw tmpOldIw)) x migFactor
        (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧ y.regs mFr = x.regs mFr ∧
      y.regs mIwOld = compactedItemWords U V w N n ∧
      MigFrame (fun c => c == 1 || c == 152) x y :=
  exec_wItemWords_aux mOldCp 152 tmpOldIw_inj srcOldIw_ne_tmp tmpOldIw_ne_mFr srcOldIw_ne_mFr
    hx hL hfr_le hw hNU hU hV hfit_iw4 hcp hcnt

/-- Execute `wItemWords` on the new-epoch parameter bank `(mNewCp, mCnt) → mIwNew`. -/
theorem exec_wNewItemWords {U V w N n L_peak : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak) (hfr_le : x.regs mFr ≤ x.frontier)
    (hw : 0 < w) (hNU : N ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit_iw4 : Fits w (4 + compactedItemWords U V w N n))
    (hcp : ∀ i : Fin 36, x.regs (mNewCp i) = mkCompParams U V w N i)
    (hcnt : x.regs mCnt = n) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite (wItemWords.code mFr srcNewIw tmpNewIw)) x migFactor
        (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧ y.regs mFr = x.regs mFr ∧
      y.regs mIwNew = compactedItemWords U V w N n ∧
      MigFrame (fun c => c == 1 || c == 153) x y :=
  exec_wItemWords_aux mNewCp 153 tmpNewIw_inj srcNewIw_ne_tmp tmpNewIw_ne_mFr srcNewIw_ne_mFr
    hx hL hfr_le hw hNU hU hV hfit_iw4 hcp hcnt

/-- Execute `wTargetCap` on `(mBase, mCnt) → mNNew` within `2 * migFactor` steps. -/
theorem exec_wTargetCap {U V w N_old n_hdr n_init_hdr base n L_peak fr : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : fr ≤ L_peak) (hxf : x.frontier = fr) (hfr : x.regs mFr = fr)
    (hhdr : RootHeaderValid U V w N_old n_hdr n_init_hdr base x.mem)
    (hbase_lt : base < fr) (hnU : n ≤ U)
    (hbase : x.regs mBase = base) (hcnt : x.regs mCnt = n) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite (wTargetCap.code mFr srcTargetCap tmpTargetCap)) x
        (2 * migFactor) (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = fr ∧ y.regs mFr = fr ∧
      y.regs mNNew = targetCap U n ∧
      MigFrame (fun c => c == 1 || c == 149) x y := by
  have hfit1 : Fits w 1 := (hxf ▸ hx.frontier_fits).of_le (by omega)
  obtain ⟨hpre, hv, hst, hres, hc⟩ :=
    computeTargetCapProg_spec (s := ⟨x.mem, fr⟩) hhdr hbase_lt hnU hfit1
  have hin : x.regs ∘ srcTargetCap = WordEncoding.encode (base, n) :=
    (regs_pairSrc (regs_reg1_eq mBase hbase) (regs_reg1_eq mCnt hcnt)).eq
  obtain ⟨y, hex, hyb, hyf, hy_fr, hym, -, hout, hframe⟩ :=
    execWitness_mig wTargetCap factor_wTargetCap_le srcTargetCap ![149]
      (fun i => by fin_cases i; rfl) tmpTargetCap_inj srcTargetCap_ne_tmp tmpTargetCap_ne_mFr
      srcTargetCap_ne_mFr (base, n) hx hL hxf hfr hin hpre hv (by rw [hst])
  have hcost : migFactor * (memoryCost (computeTargetCapProg (base, n)) ⟨x.mem, fr⟩ + 1) ≤
      2 * migFactor :=
    (Nat.mul_le_mul_left migFactor (Nat.add_le_add_right hc 1)).trans_eq (Nat.mul_comm _ _)
  exact ⟨y, hex.mono hcost fun _ h => h, hyb, hym.trans (congrArg Memory.State.mem hst), hyf, hy_fr,
    (hout 0).trans (by rw [hres]; rfl), fun c hc => hframe c (by simpa using hc)⟩

/-- Execute `wWriteParams` on `(mBase, mTmpA, mNNew, mCnt, mCnt) → (mOffNew, mHSpaceNew)`
within `migFactor * (11 * N + 101)` steps. -/
theorem exec_wWriteParams {U V w N_old n_old n_init_old base N n_cur L_peak fr : ℕ}
    (dstMetaBase : ℕ) {x : SData rResize}
    (hx : SingleBounded w x) (hL : fr ≤ L_peak) (hxf : x.frontier = fr) (hfr : x.regs mFr = fr)
    (hw : 0 < w) (hN : 1 ≤ N) (hNU : N ≤ U) (hV : V ≤ 2 ^ w) (hfit_n : Fits w n_cur)
    (hhdr : RootHeaderValid U V w N_old n_old n_init_old base x.mem)
    (hsrc_fr : base + 5 ≤ fr) (hdst_fr : dstMetaBase + 63 ≤ fr)
    (hfit_dst : Fits w (dstMetaBase + offCompItems U w N))
    (hbase : x.regs mBase = base) (hdst : x.regs mTmpA = dstMetaBase)
    (hnn : x.regs mNNew = N) (hcnt : x.regs mCnt = n_cur) :
    ∃ y : SData rResize,
      SingleExec w L_peak
        (AddressSpace.Code.ofCode () sCanWrite
          (wWriteParams.code mFr srcWriteParams tmpWriteParams)) x
        (migFactor * (11 * N + 101)) (· = y) ∧
      SingleBounded w y ∧ y.frontier = fr ∧ y.regs mFr = fr ∧
      y.regs mOffNew = offCompItems U w N ∧
      RootHeaderValid U V w N n_cur n_cur dstMetaBase y.mem ∧
      EpochParamsStored U V w N dstMetaBase y.mem ∧
      (∀ a, ¬(dstMetaBase ≤ a ∧ a < dstMetaBase + offScratch) → y.mem a = x.mem a) ∧
      MigFrame (fun c => c == 1 || (c == 150 || c == 151)) x y := by
  obtain ⟨hpre, hv, hres, hfr_wp, hhdr_wp, hpar_wp, hframe_wp, hc⟩ :=
    writeEpochParamsGenProg_spec (s := ⟨x.mem, fr⟩) (dstMetaBase := dstMetaBase)
      (N := N) (n_cur := n_cur) (n_init_new := n_cur)
      hw hN hNU hV hfit_n hfit_n hhdr hsrc_fr hdst_fr hfit_dst
  have hin : x.regs ∘ srcWriteParams =
      WordEncoding.encode ((base, dstMetaBase), (N, (n_cur, n_cur))) :=
    (regs_pairSrc (regs_pairSrc (regs_reg1_eq mBase hbase) (regs_reg1_eq mTmpA hdst))
      (regs_pairSrc (regs_reg1_eq mNNew hnn)
        (regs_pairSrc (regs_reg1_eq mCnt hcnt) (regs_reg1_eq mCnt hcnt)))).eq
  obtain ⟨y, hex, hyb, hyf, hy_fr, hym, -, hout, hframe⟩ :=
    execWitness_mig wWriteParams factor_wWriteParams_le srcWriteParams ![150, 151]
      (fun i => by fin_cases i <;> rfl) tmpWriteParams_inj srcWriteParams_ne_tmp
      tmpWriteParams_ne_mFr srcWriteParams_ne_mFr
      ((base, dstMetaBase), (N, (n_cur, n_cur))) hx hL hxf hfr hin hpre hv hfr_wp
  refine ⟨y, hex.mono (Nat.mul_le_mul_left migFactor (Nat.add_le_add_right hc 1)) fun _ h => h,
    hyb, hyf, hy_fr, (hout 0).trans (by rw [hres]; rfl),
    hym.symm ▸ hhdr_wp, hym.symm ▸ hpar_wp, fun a ha => hym ▸ hframe_wp a ha,
    fun c hc => hframe c (by simpa [List.finRange] using hc)⟩

private theorem loadParamsPair_exec {U V w N base metaBase startHp startCp L_peak : ℕ}
    (hpDst : Fin 19 → Fin rResize) (cpDst : Fin 36 → Fin rResize)
    (hpLo cpLo : ℕ)
    (hhp_val : ∀ i : Fin 19, (hpDst i).val = hpLo + i.val)
    (hcp_val : ∀ i : Fin 36, (cpDst i).val = cpLo + i.val)
    (hhp_inj : Function.Injective hpDst) (hcp_inj : Function.Injective cpDst)
    (hhp_ne_base : ∀ i, hpDst i ≠ mBase) (hhp_ne_cur : ∀ i, hpDst i ≠ mCur)
    (hcp_ne_base : ∀ i, cpDst i ≠ mBase) (hcp_ne_cur : ∀ i, cpDst i ≠ mCur)
    (hdisj : hpLo + 19 ≤ cpLo)
    {x : SData rResize} (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (hbase : x.regs mBase = base)
    (hpar : EpochParamsStored U V w N metaBase x.mem)
    (hstartHp : base + startHp = metaBase + offHashParams)
    (hstartCp : base + startCp = metaBase + offCompParams)
    (hboundHp : base + startHp + 19 ≤ x.frontier)
    (hboundCp : base + startCp + 36 ≤ x.frontier) :
    ∃ y : SData rResize,
      (∀ {rest : SCode rResize} {T : ℕ} {z : SData rResize},
        SingleExec w L_peak rest y T (· = z) →
        SingleExec w L_peak
          (.seq (loadBlockUpTo mBase mCur hpDst startHp 18 (by decide)) <|
           .seq (loadBlockUpTo mBase mCur cpDst startCp 35 (by decide)) rest) x
          (165 + T) (· = z)) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      (∀ i : Fin 19, y.regs (hpDst i) =
        mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3 i) ∧
      (∀ i : Fin 36, y.regs (cpDst i) = mkCompParams U V w N i) ∧
      MigFrame (fun c => c == 9 || (hpLo ≤ c.val && c.val < cpLo + 36)) x y := by
  obtain ⟨x₁, hex₁, hx₁b, hx₁m, hx₁f, hx₁_hp, hx₁_r⟩ :=
    loadBlockUpTo_exec mBase mCur (mReg_ne (by decide)) hpDst hhp_inj hhp_ne_base hhp_ne_cur
      startHp 18 (by decide) hx hL hbase hboundHp
  have hx₁_base : x₁.regs mBase = base :=
    (hx₁_r mBase (mReg_ne (by decide)) hhp_ne_base).trans hbase
  obtain ⟨y, hex₂, hyb, hym, hyf, hy_cp, hy_r⟩ :=
    loadBlockUpTo_exec mBase mCur (mReg_ne (by decide)) cpDst hcp_inj hcp_ne_base hcp_ne_cur
      startCp 35 (by decide) hx₁b (hx₁f.le.trans hL) hx₁_base (hx₁f.symm ▸ hboundCp)
  refine ⟨y, fun hrest => (hex₁.seq_eq (hex₂.seq_eq hrest)).mono (by omega) fun _ h => h,
    hyb, hym.trans hx₁m, hyf.trans hx₁f, fun i => ?_, fun i => ?_, fun c hc => ?_⟩
  · rw [hy_r (hpDst i) (hhp_ne_cur i) (fun j h => by
        have hv := congrArg Fin.val h; rw [hhp_val i, hcp_val j] at hv; omega),
      hx₁_hp i (by omega), hstartHp]
    exact hpar.hp_eq i
  · rw [hy_cp i (by omega), hx₁m, hstartCp]
    exact hpar.cp_eq i
  · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      decide_eq_false_iff_not] at hc
    rw [hy_r (mReg c) (mReg_ne hc.1) (fun j h => by
        have hv := congrArg Fin.val h; rw [hcp_val j, val_mReg] at hv; omega),
      hx₁_r (mReg c) (mReg_ne hc.1) (fun j h => by
        have hv := congrArg Fin.val h; rw [hhp_val j, val_mReg] at hv; omega)]

/-- Load old-epoch `(HashParams, CompParams)` from `base` into `(mOldHp, mOldCp)` in `165` steps. -/
theorem loadOldParams_exec {U V w N base L_peak : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (hbase : x.regs mBase = base) (hpar : EpochParamsStored U V w N base x.mem)
    (hbound : base + 63 ≤ x.frontier) :
    ∃ y : SData rResize,
      (∀ {rest : SCode rResize} {T : ℕ} {z : SData rResize},
        SingleExec w L_peak rest y T (· = z) →
        SingleExec w L_peak
          (.seq (loadBlockUpTo mBase mCur mOldHp offHashParams 18 (by decide)) <|
           .seq (loadBlockUpTo mBase mCur mOldCp offCompParams 35 (by decide)) rest) x
          (165 + T) (· = z)) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      (∀ i : Fin 19, y.regs (mOldHp i) =
        mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3 i) ∧
      (∀ i : Fin 36, y.regs (mOldCp i) = mkCompParams U V w N i) ∧
      MigFrame (fun c => c == 9 || (32 ≤ c.val && c.val < 88)) x y :=
  loadParamsPair_exec mOldHp mOldCp 32 52 val_mOldHp val_mOldCp mOldHp_inj mOldCp_inj
    (fun i => mOldHp_ne_mReg i (Or.inl (by decide)))
    (fun i => mOldHp_ne_mReg i (Or.inl (by decide)))
    (fun i => mOldCp_ne_mReg i (Or.inl (by decide)))
    (fun i => mOldCp_ne_mReg i (Or.inl (by decide))) (by decide)
    hx hL hbase hpar rfl rfl (by wram_omega) (by wram_omega)

/-- Load new-epoch `(HashParams, CompParams)` from `metaBase` into `(mNewHp, mNewCp)` in `165`
steps. -/
theorem loadNewParams_exec {U V w N base metaBase startHp startCp L_peak : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (hbase : x.regs mBase = base) (hpar : EpochParamsStored U V w N metaBase x.mem)
    (hstartHp : base + startHp = metaBase + offHashParams)
    (hstartCp : base + startCp = metaBase + offCompParams)
    (hbound : metaBase + 63 ≤ x.frontier) :
    ∃ y : SData rResize,
      (∀ {rest : SCode rResize} {T : ℕ} {z : SData rResize},
        SingleExec w L_peak rest y T (· = z) →
        SingleExec w L_peak
          (.seq (loadBlockUpTo mBase mCur mNewHp startHp 18 (by decide)) <|
           .seq (loadBlockUpTo mBase mCur mNewCp startCp 35 (by decide)) rest) x
          (165 + T) (· = z)) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      (∀ i : Fin 19, y.regs (mNewHp i) =
        mkHashParams w (epochQBits U N) (epochHashB N) (totalMicroBits N) 3 i) ∧
      (∀ i : Fin 36, y.regs (mNewCp i) = mkCompParams U V w N i) ∧
      MigFrame (fun c => c == 9 || (90 ≤ c.val && c.val < 146)) x y :=
  loadParamsPair_exec mNewHp mNewCp 90 110 val_mNewHp val_mNewCp mNewHp_inj mNewCp_inj
    (fun i => mNewHp_ne_mReg i (Or.inl (by decide)))
    (fun i => mNewHp_ne_mReg i (Or.inl (by decide)))
    (fun i => mNewCp_ne_mReg i (Or.inl (by decide)))
    (fun i => mNewCp_ne_mReg i (Or.inl (by decide))) (by decide)
    hx hL hbase hpar hstartHp hstartCp
    (by rw [hstartHp]; wram_omega)
    (by rw [hstartCp]; wram_omega)

/-- Execute `growCode` on migration scratch registers `(mK, mRes, mCur, mIdx, mOne)`,
returning boundedness, updated frontier, unchanged memory, and `MigFrame`. -/
theorem exec_grow {w L_peak fr' : ℕ} (Δ : ℕ) {x : SData rResize}
    (hx : SingleBounded w x) (hfit1 : Fits w 1)
    (hk : x.regs mK = Δ) (hsum : x.frontier + Δ = fr')
    (hL : fr' ≤ L_peak) (hfit_fr' : Fits w fr') :
    let y : SData _ := growPost () mK mRes mCur mIdx mOne x
    SingleExec w L_peak (growCode () sCanGrow mK mRes mCur mIdx mOne) x
        (4 * Δ + 5) (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = fr' ∧
      MigFrame (fun c => 8 ≤ c.val && c.val ≤ 12) x y := by
  have hsum' : x.frontier + x.regs mK = fr' := by rw [hk, hsum]
  refine ⟨hk ▸ SingleExec.grow hx mGrow_nodup hfit1 (hsum'.le.trans hL) (hsum' ▸ hfit_fr'),
    hx.growPost hfit1 (hsum' ▸ hfit_fr'), rfl, hsum', fun c hc => ?_⟩
  refine growPost_regs_of_not_mem ?_
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, mRes, mCur, mIdx, mOne,
    mReg_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> omega

/-- Execute `shrinkCode` on migration scratch registers `(mK, mIdx, mOne)`,
returning boundedness, shrunk frontier, preserved memory below `fr'`, and `MigFrame`. -/
theorem exec_shrink {w L_peak fr fr' : ℕ} {x : SData rResize}
    (hx : SingleBounded w x) (hfit1 : Fits w 1) (hxf : x.frontier = fr) (hL : fr ≤ L_peak)
    (hle : fr' ≤ fr) (hk : x.regs mK = fr - fr') :
    let y : SData _ := shrinkPost () mK mIdx mOne x
    SingleExec w L_peak (shrinkCode () sCanShrink mK mIdx mOne) x (4 * (fr - fr') + 4) (· = y) ∧
      SingleBounded w y ∧ y.frontier = fr' ∧
      (∀ a < fr', y.mem a = x.mem a) ∧
      MigFrame (fun c => 10 ≤ c.val && c.val ≤ 12) x y := by
  have hk_le : x.regs mK ≤ x.frontier := by rw [hk, hxf]; exact Nat.sub_le _ _
  have hsub : x.frontier - x.regs mK = fr' := by rw [hxf, hk]; exact Nat.sub_sub_self hle
  refine ⟨hk ▸ SingleExec.shrink hx mShrink_nodup hfit1 (hxf.le.trans hL) hk_le,
    hx.shrinkPost hfit1, hsub, fun a ha => ?_, fun c hc => ?_⟩
  · change clear x.mem (x.frontier - x.regs mK) (x.regs mK) a = x.mem a
    rw [hsub]
    exact clear_of_not_owns fun h => ha.not_ge h.1
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
    have h10 : mReg c ≠ mIdx := mReg_ne fun h => by subst h; omega
    have h12 : mReg c ≠ mOne := mReg_ne fun h => by subst h; omega
    update_simp [shrinkPost]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
