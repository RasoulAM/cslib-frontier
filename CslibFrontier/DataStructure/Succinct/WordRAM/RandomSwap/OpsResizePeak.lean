/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsResize
import CslibFrontier.DataStructure.Succinct.RandomSwap.Resize

/-!
# Peak-Frontier Bounds for Generic `resizeClient` Implementation

Internal implementation module for `CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.Ops`
(#5349), proving per-port peak-frontier bounds for `resizeFromInfoProg` and its split-tape resize
stages, corresponding to [LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). All definitions and results are original formalization infrastructure.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeFromInfoProg_peak_le`: per-port
  peak-frontier bound for `resizeFromInfoProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store
  (peak_bind peak_bind_pure post_of_storeTriple satSubProg_eq)
open Cslib.DataStructure.Succinct (SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed isShort isFastResize unswap resizeTapes reswap slowResize resizeClient origSlotFrom
    ite_rmwWord_lens unswap_lens reswap_lens repeat_releaseWord_lens repeat_releaseBit_lens
    repeat_allocBit_lens step_rmwWord_wordLen step_allocWord_lens step_releaseWord_lens
    step_allocBit_lens step_releaseBit_lens step_allocWord_totalBits step_allocBit_totalBits)

universe u

section StagePeak

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
  {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}

private theorem rmwBitsProg_peak_bounded {w wCell maxTotal maxWords maxBits bound : ℕ}
    {a : RmwBitsArgs} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {q : ι}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep)
    (hpb : ops.PeakBound wCell ctx maxTotal maxWords maxBits Rep q bound)
    (hwl : e.wordLen ≤ maxWords) (hbl : e.bitLen ≤ maxBits) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits a.off a.len a.mask a.val))) :
    Store.peak (rmwBitsProg ops.rmwBit (a, ctx)) s q ≤ bound :=
  rmwBitsProg_peak_le
    (fun e' s' hr hw' hb' => hpb.frontier_le e' s' hr (hw' ▸ hwl) (hb' ▸ hbl))
    (fun e' s' p m v hr hw' hb' hv' =>
      ⟨hpb.rmwBit_le e' s' p m v hr (hw' ▸ hwl) (hb' ▸ hbl) hv',
        (post_of_storeTriple (hc.rmwBit_ok e' s' p m v hr hv').2).2⟩)
    hrep hv

private theorem unswapProg_peak_le {w K maxTotal maxWords maxBits bound : ℕ} {a : SwapStageArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hinfo : a.info = SwapInfo.ofSeed a.wCell sd a.bitLen)
    (hc : ops.RmwContract safe w a.wCell ctx F opCost Rep)
    (hpb : ops.PeakBound a.wCell ctx maxTotal maxWords maxBits Rep q bound)
    (hwl : e.wordLen ≤ maxWords) (hbl : e.bitLen ≤ maxBits) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (unswap a.wCell sd a.bitLen))) :
    Store.peak (unswapProg ops (a, ctx)) s q ≤ bound := by
  dsimp only [unswapProg]
  simp only [Store.lowMaskProg, pure_bind]
  by_cases hsh : isShort a.wCell sd a.bitLen = true
  · dsimp only [unswap] at hv
    simp only [(swapInfo_short_iff hinfo).mpr hsh, congrArg SwapInfo.slot1 hinfo,
      congrArg SwapInfo.slot2 hinfo, ↓reduceIte, hsh, client_simps] at hv ⊢
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    have hs1 := post_of_storeTriple
      (rmwBitsProg_storeTriple (a := ⟨0, a.wCell, 0, 0⟩)
        (fun e' s' p m v hr hv' => (hc.rmwBit_ok e' s' p m v hr hv').2) hrep hv1)
    have hl1 := SplitTape.rmwBits_lens e 0 a.wCell 0 0
    have hs2 := post_of_storeTriple
      (rmwBitsProg_storeTriple (a := ⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩)
        (fun e' s' p m v hr hv' => (hc.rmwBit_ok e' s' p m v hr hv').2) hs1.2 hv2)
    have hl2 := SplitTape.rmwBits_lens
      ((SplitTape.spec a.wCell).clientState e (SplitTape.rmwBits 0 a.wCell 0 0))
      a.wCell (a.bitLen % a.wCell) 0 0
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_lift,
      StateTransitionSpec.stepFn] at hv4
    have hv31 := hv3.1
    rw [← hs1.1] at hv31
    have hs3 := post_of_storeTriple (hc.rmwWord_ok _ _ _ _ _ hs2.2 hv31).2
    have hv41 := hv4.1
    dsimp only [StateTransitionSpec.clientState] at hs2
    rw [← hs1.1, ← hs2.1] at hv41
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, peak_bind, peak_bind,
      PFunctor.FreeM.bind_eq_bind, peak_bind_pure]
    exact max_le (rmwBitsProg_peak_bounded hc hpb hwl hbl hrep hv1)
      (max_le (rmwBitsProg_peak_bounded hc hpb (hl1.1.symm ▸ hwl) (hl1.2.symm ▸ hbl) hs1.2 hv2)
        (max_le (hpb.rmwWord_le _ _ _ _ _ hs2.2 (hl2.1.symm ▸ hl1.1.symm ▸ hwl)
            (hl2.2.symm ▸ hl1.2.symm ▸ hbl) hv31)
          (hpb.rmwWord_le _ _ _ _ _ hs3.2
            (le_of_eq_of_le ((step_rmwWord_wordLen _ _ _ _).trans (hl2.1.trans hl1.1)) hwl)
            (le_of_eq_of_le (hl2.2.trans hl1.2) hbl) hv41)))
  · have hnsf : a.info.shortFlag ≠ 1 := fun h => hsh ((swapInfo_short_iff hinfo).mp h)
    dsimp only [unswap] at hv
    simp only [hnsf, congrArg SwapInfo.slot1 hinfo, ↓reduceIte, hsh, Bool.false_eq_true,
      client_simps] at hv ⊢
    obtain ⟨hv1, hv2, -⟩ := hv
    have hs1 := post_of_storeTriple
      (rmwBitsProg_storeTriple (a := ⟨0, a.bitLen % a.wCell, 0, 0⟩)
        (fun e' s' p m v hr hv' => (hc.rmwBit_ok e' s' p m v hr hv').2) hrep hv1)
    have hl1 := SplitTape.rmwBits_lens e 0 (a.bitLen % a.wCell) 0 0
    have hv21 := hv2.1
    rw [← hs1.1] at hv21
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, PFunctor.FreeM.bind_eq_bind, peak_bind_pure]
    exact max_le (rmwBitsProg_peak_bounded hc hpb hwl hbl hrep hv1)
      (hpb.rmwWord_le _ _ _ _ _ hs1.2 (hl1.1.symm ▸ hwl) (hl1.2.symm ▸ hbl) hv21)

private theorem resizeTapesProg_peak_shrink {w wCell maxTotal maxWords maxBits bound : ℕ}
    {a : TapeLensArgs} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {q : ι}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep)
    (hpb : ops.PeakBound wCell ctx maxTotal maxWords maxBits Rep q bound)
    (hwl : e.wordLen ≤ maxWords) (hbl : e.bitLen ≤ maxBits) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)))
    (hpk : SplitTape.peakBits wCell (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1) e ≤ maxTotal) :
    let s1 := (Store.spec σ 0).clientState s (repeatOpProg ops.releaseWord (ctx, a.lw0 - a.lw1))
    Store.peak (repeatOpProg ops.releaseWord (ctx, a.lw0 - a.lw1)) s q ≤ bound ∧
      Store.peak (repeatOpProg ops.releaseBit (ctx, a.lb0 - a.lb1)) s1 q ≤ bound := by
  obtain ⟨⟨_, ht1⟩, _⟩ := resizeTapes_stages hc hrep hv hpk
  have hs1 := post_of_storeTriple ht1
  dsimp only [resizeTapes] at hv hpk
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpk
  obtain ⟨_, hl1w, hl1b⟩ := repeat_releaseWord_lens hv.1
  refine ⟨repeatOpProg_peak_le (Inv := fun _ e' s' =>
        Rep e' s' ∧ e'.wordLen ≤ maxWords ∧ e'.bitLen ≤ maxBits)
      (fun _ _ _ _ ⟨hr, hw', hb'⟩ => hpb.frontier_le _ _ hr hw' hb')
      (fun _ _ e' s' ⟨hr, hw', hb'⟩ hv' _ => by
        have hv'' : (SplitTape.spec wCell).ValidHistory e' [.releaseWord] := hv'
        simp only [client_simps] at hv''
        have hp' := post_of_storeTriple (hc.releaseWord_ok e' s' hr hv''.1).2
        have hwl' : (SplitTape.step wCell e' .releaseWord).1.wordLen ≤ maxWords :=
          (step_releaseWord_lens e').1.symm ▸ (Nat.sub_le _ 1).trans hw'
        exact ⟨hpb.releaseWord_le e' s' hr hw' hb' hv''.1, hp', hwl', hb'⟩)
      ⟨hrep, hwl, hbl⟩ hv.1 ((Nat.le_max_left _ _).trans hpk),
    repeatOpProg_peak_le (Inv := fun _ e' s' =>
        Rep e' s' ∧ e'.wordLen ≤ maxWords ∧ e'.bitLen ≤ maxBits)
      (fun _ _ _ _ ⟨hr, hw', hb'⟩ => hpb.frontier_le _ _ hr hw' hb')
      (fun _ _ e' s' ⟨hr, hw', hb'⟩ hv' _ => by
        have hv'' : (SplitTape.spec wCell).ValidHistory e' [.releaseBit] := hv'
        simp only [client_simps] at hv''
        have hp' := post_of_storeTriple (hc.releaseBit_ok e' s' hr hv''.1).2
        have hbl' : (SplitTape.step wCell e' .releaseBit).1.bitLen ≤ maxBits :=
          (step_releaseBit_lens e').2.symm ▸ (Nat.sub_le _ 1).trans hb'
        exact ⟨hpb.releaseBit_le e' s' hr hw' hb' hv''.1, hp', hw', hbl'⟩)
      ⟨hs1, hl1w ▸ (Nat.sub_le _ _).trans hwl, hl1b ▸ hbl⟩ hv.2.1
      ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hpk))⟩

private theorem resizeTapesProg_peak_le {w wCell maxTotal maxWords maxBits bound : ℕ}
    {a : TapeLensArgs} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {q : ι}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep)
    (hpb : ops.PeakBound wCell ctx maxTotal maxWords maxBits Rep q bound)
    (hwl : e.wordLen ≤ maxWords) (hbl : e.bitLen ≤ maxBits)
    (hwl' : (SplitTape.spec wCell |>.clientState e
        (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)).wordLen ≤ maxWords)
    (hbl' : (SplitTape.spec wCell |>.clientState e
        (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)).bitLen ≤ maxBits)
    (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)))
    (hpk : SplitTape.peakBits wCell (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1) e ≤ maxTotal) :
    Store.peak (resizeTapesProg ops (a, ctx)) s q ≤ bound := by
  obtain ⟨_, ⟨_, ht2⟩, ⟨_, ht3⟩, _⟩ := resizeTapes_stages hc hrep hv hpk
  obtain ⟨hp1, hp2⟩ := resizeTapesProg_peak_shrink hc hpb hwl hbl hrep hv hpk
  have hs2 := post_of_storeTriple ht2
  have hs3 := post_of_storeTriple ht3
  dsimp only [resizeTapesProg]
  rw [satSubProg_eq, satSubProg_eq, satSubProg_eq, satSubProg_eq]
  simp only [pure_bind]
  dsimp only [resizeTapes] at hwl' hbl' hv hpk
  simp only [client_simps, SplitTape.peakBits_bind] at hwl' hbl' hv hpk
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
  obtain ⟨_, hl1w, hl1b⟩ := repeat_releaseWord_lens hv1
  obtain ⟨_, hl2w, hl2b⟩ := repeat_releaseBit_lens hv2
  let e20 := (SplitTape.spec wCell).clientState
    ((SplitTape.spec wCell).clientState e
      (SplitTape.repeatProg (SplitTape.call .releaseWord) (a.lw0 - a.lw1)))
    (SplitTape.repeatProg (SplitTape.call .releaseBit) (a.lb0 - a.lb1))
  have h3 := SplitTape.repeatProg_allocWord e20 (a.lw1 - a.lw0)
  have hl3w := h3.2.1
  have hl3b : ((SplitTape.spec wCell).clientState e20
      (SplitTape.repeatProg (SplitTape.call .allocWord) (a.lw1 - a.lw0))).bitLen = e20.bitLen :=
    congrArg Cslib.WordRAM.AddressSpace.frontier h3.2.2.2.1
  obtain ⟨hl4w, hl4b⟩ := repeat_allocBit_lens hv4
  rw [hl4w, hl3w, hl2w, hl1w] at hwl'
  rw [hl4b, hl3b, hl2b, hl1b] at hbl'
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, peak_bind, peak_bind]
  refine max_le hp1 (max_le hp2 (max_le
    (repeatOpProg_peak_le (Inv := fun k e' s' =>
        Rep e' s' ∧ e'.wordLen = e.wordLen - (a.lw0 - a.lw1) + k ∧ e'.bitLen ≤ maxBits)
      (fun _ _ _ _ ⟨hr, hw', hb'⟩ => hpb.frontier_le _ _ hr (hw'.symm ▸ by omega) hb')
      (fun _ _ e' s' ⟨hr, hw', hb'⟩ _ hpk' => by
        rw [SplitTape.peakBits_call, step_allocWord_totalBits] at hpk'
        have htot := (Nat.le_max_right _ _).trans hpk'
        have hp' := post_of_storeTriple (hc.allocWord_ok e' s' hr htot).2
        exact ⟨hpb.allocWord_le e' s' hr htot (by omega) hb', hp',
          (step_allocWord_lens e').1.symm ▸ by omega, hb'⟩)
      ⟨hs2, hl2w ▸ hl1w ▸ (Nat.add_zero _).symm, hl2b ▸ hl1b ▸ (Nat.sub_le _ _).trans hbl⟩
      hv3 ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans
        ((Nat.le_max_right _ _).trans hpk))))
    (repeatOpProg_peak_le (Inv := fun k e' s' =>
        Rep e' s' ∧ e'.wordLen ≤ maxWords ∧ e'.bitLen = e.bitLen - (a.lb0 - a.lb1) + k)
      (fun _ _ _ _ ⟨hr, hw', hb'⟩ => hpb.frontier_le _ _ hr hw' (hb'.symm ▸ by omega))
      (fun _ _ e' s' ⟨hr, hw', hb'⟩ hv' hpk' => by
        have hv'' : (SplitTape.spec wCell).ValidHistory e' [.allocBit] := hv'
        simp only [client_simps] at hv''
        rw [SplitTape.peakBits_call, step_allocBit_totalBits e' hv''.1] at hpk'
        have htot := (Nat.le_max_right _ _).trans hpk'
        have hp' := post_of_storeTriple (hc.allocBit_ok e' s' hr hv''.1 htot).2
        exact ⟨hpb.allocBit_le e' s' hr hv''.1 htot hw' (by omega), hp',
          (step_allocBit_lens e' hv''.1).1.symm ▸ hw',
          (step_allocBit_lens e' hv''.1).2.symm ▸ by omega⟩)
      ⟨hs3, hl3w ▸ hl2w ▸ hl1w ▸ hwl', hl3b ▸ hl2b ▸ hl1b ▸ (Nat.add_zero _).symm⟩
      hv4 ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans
        ((Nat.le_max_right _ _).trans hpk))))))

private theorem reswapProg_peak_le {w K maxTotal maxWords maxBits bound : ℕ} {a : SwapStageArgs}
    {buf : ℕ × ℕ} {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hinfo : a.info = SwapInfo.ofSeed a.wCell sd a.bitLen)
    (hc : ops.RmwContract safe w a.wCell ctx F opCost Rep)
    (hpb : ops.PeakBound a.wCell ctx maxTotal maxWords maxBits Rep q bound)
    (hwl : e.wordLen ≤ maxWords) (hbl : e.bitLen ≤ maxBits) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (reswap a.wCell sd a.bitLen ⟨buf.1, buf.2⟩))) :
    Store.peak (reswapProg ops ((a, buf), ctx)) s q ≤ bound := by
  dsimp only [reswapProg]
  simp only [Store.lowMaskProg, pure_bind]
  by_cases hsh : isShort a.wCell sd a.bitLen = true
  · dsimp only [reswap] at hv
    simp only [(swapInfo_short_iff hinfo).mpr hsh, congrArg SwapInfo.slot1 hinfo,
      congrArg SwapInfo.slot2 hinfo, ↓reduceIte, hsh, client_simps] at hv ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    have hs1 := post_of_storeTriple (hc.rmwWord_ok e s _ _ _ hrep hv1.1).2
    have hr1_eq : (Store.spec σ 0).clientResult s _ =
        (SplitTape.step a.wCell e (.rmwWord _ _ _)).2 := hs1.1
    have hs2 := post_of_storeTriple (hc.rmwWord_ok _ _ _ _ _ hs1.2 hv2.1).2
    have hr2_eq : (Store.spec σ 0).clientResult _ _ =
        (SplitTape.step a.wCell _ (.rmwWord _ _ _)).2 := hs2.1
    have hv3' := hv3
    rw [← hr1_eq] at hv3'
    have hs3 := post_of_storeTriple
      (rmwBitsProg_storeTriple (a := ⟨0, a.wCell, _, _⟩)
        (fun e' s' p m v hr hv' => (hc.rmwBit_ok e' s' p m v hr hv').2) hs2.2 hv3')
    have hv4' := hv4
    rw [← hr1_eq, ← hr2_eq] at hv4'
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, peak_bind, peak_bind,
      PFunctor.FreeM.bind_eq_bind, peak_bind_pure]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep hwl hbl hv1.1)
      (max_le (hpb.rmwWord_le _ _ _ _ _ hs1.2
          (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) hwl) hbl hv2.1)
        (max_le (rmwBitsProg_peak_bounded hc hpb
            (le_of_eq_of_le ((step_rmwWord_wordLen _ _ _ _).trans
              (step_rmwWord_wordLen _ _ _ _)) hwl) hbl hs2.2 hv3')
          (rmwBitsProg_peak_bounded hc hpb
            (le_of_eq_of_le ((SplitTape.rmwBits_lens _ _ _ _ _).1.trans
              ((step_rmwWord_wordLen _ _ _ _).trans (step_rmwWord_wordLen _ _ _ _))) hwl)
            (le_of_eq_of_le (SplitTape.rmwBits_lens _ _ _ _ _).2 hbl) hs3.2 hv4')))
  · have hnsf : a.info.shortFlag ≠ 1 := fun h => hsh ((swapInfo_short_iff hinfo).mp h)
    dsimp only [reswap] at hv
    simp only [hnsf, congrArg SwapInfo.slot1 hinfo, ↓reduceIte, hsh, Bool.false_eq_true,
      client_simps] at hv ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    obtain ⟨hv1, hv2, -⟩ := hv
    have hs1 := post_of_storeTriple (hc.rmwWord_ok e s _ _ _ hrep hv1.1).2
    have hr1_eq : (Store.spec σ 0).clientResult s _ =
        (SplitTape.step a.wCell e (.rmwWord _ _ _)).2 := hs1.1
    have hv2' := hv2
    rw [← hr1_eq] at hv2'
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, PFunctor.FreeM.bind_eq_bind, peak_bind_pure]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep hwl hbl hv1.1)
      (rmwBitsProg_peak_bounded hc hpb
        (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) hwl) hbl hs1.2 hv2')

private theorem slowResize_lens_aux {wCell K : ℕ} (sd : Seed wCell K) (M M' : ℕ)
    (e : SplitTape.State wCell) :
    let lw₀ := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M
    let lb₀ := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M
    let lw₁ := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M'
    let lb₁ := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M'
    let e1 := (SplitTape.spec wCell).clientState e (unswap wCell sd M)
    let buf := (SplitTape.spec wCell).clientResult e (unswap wCell sd M)
    let p2 := if lw₁ < lw₀ then SplitTape.call (.rmwWord (lw₀ - 1) 0 0) else pure 0
    let e20 := (SplitTape.spec wCell).clientState e1 p2
    let wPrev := (SplitTape.spec wCell).clientResult e1 p2
    let e2 := (SplitTape.spec wCell).clientState e20 (resizeTapes lw₀ lb₀ lw₁ lb₁)
    let p4 := if lw₀ < lw₁ then SplitTape.call (.rmwWord lw₀ (2 ^ wCell - 1) buf.lo) else pure 0
    let e3 := (SplitTape.spec wCell).clientState e2 p4
    let e' := (SplitTape.spec wCell).clientState e (slowResize wCell sd M M')
    e1.wordLen = e.wordLen ∧ e1.bitLen = e.bitLen ∧
      e20.wordLen = e.wordLen ∧ e20.bitLen = e.bitLen ∧
      e2.wordLen = e'.wordLen ∧ e2.bitLen = e'.bitLen ∧
      e3.wordLen = e'.wordLen ∧ e3.bitLen = e'.bitLen ∧
      e' = (SplitTape.spec wCell).clientState e3 (reswap wCell sd M'
        ⟨origSlotFrom lw₀ wPrev buf lw₁ &&& (2 ^ slotWidth wCell M' lw₁ - 1),
         origSlotFrom lw₀ wPrev buf (lw₁ + 1) &&& (2 ^ slotWidth wCell M' (lw₁ + 1) - 1)⟩) := by
  dsimp only
  let lw₀ := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M
  let lb₀ := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M
  let lw₁ := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M'
  let lb₁ := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M'
  let e1 := (SplitTape.spec wCell).clientState e (unswap wCell sd M)
  let buf := (SplitTape.spec wCell).clientResult e (unswap wCell sd M)
  let p2 := if lw₁ < lw₀ then SplitTape.call (.rmwWord (lw₀ - 1) 0 0) else pure 0
  let e20 := (SplitTape.spec wCell).clientState e1 p2
  let wPrev := (SplitTape.spec wCell).clientResult e1 p2
  let e2 := (SplitTape.spec wCell).clientState e20 (resizeTapes lw₀ lb₀ lw₁ lb₁)
  let p4 := if lw₀ < lw₁ then SplitTape.call (.rmwWord lw₀ (2 ^ wCell - 1) buf.lo) else pure 0
  let e3 := (SplitTape.spec wCell).clientState e2 p4
  have hu := unswap_lens sd e (M := M)
  have hi2 := ite_rmwWord_lens (lw₁ < lw₀) (lw₀ - 1) 0 0 e1
  have hi4 := ite_rmwWord_lens (lw₀ < lw₁) lw₀ (2 ^ wCell - 1) buf.lo e2
  have he' : (SplitTape.spec wCell).clientState e (slowResize wCell sd M M') =
      (SplitTape.spec wCell).clientState e3 (reswap wCell sd M'
        ⟨origSlotFrom lw₀ wPrev buf lw₁ &&& (2 ^ slotWidth wCell M' lw₁ - 1),
         origSlotFrom lw₀ wPrev buf (lw₁ + 1) &&& (2 ^ slotWidth wCell M' (lw₁ + 1) - 1)⟩) := by
    rw [slowResize_eq_bind]
    simp only [client_simps]
    rfl
  have hr := reswap_lens sd (M' := M')
    ⟨origSlotFrom lw₀ wPrev buf lw₁ &&& (2 ^ slotWidth wCell M' lw₁ - 1),
     origSlotFrom lw₀ wPrev buf (lw₁ + 1) &&& (2 ^ slotWidth wCell M' (lw₁ + 1) - 1)⟩ e3
  refine ⟨hu.1, hu.2, hi2.1.trans hu.1, hi2.2.trans hu.2, ?_, ?_, ?_, ?_, he'⟩
  · rw [he', hr.1]
    exact hi4.1.symm
  · rw [he', hr.2]
    exact hi4.2.symm
  · rw [he', hr.1]
  · rw [he', hr.2]

private theorem slowResize_tapes_tail_peak {w K maxTotal maxWords maxBits bound : ℕ}
    {a : ResizeInfoArgs} {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e20 : SplitTape.State a.wCell} {s20 : AddressSpaceStore ι} {q : ι}
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb : ops.PeakBound a.wCell ctx maxTotal maxWords maxBits Rep q bound)
    (h20w : e20.wordLen ≤ maxWords) (h20b : e20.bitLen ≤ maxBits) (hs20 : Rep e20 s20)
    (buf : Cslib.DataStructure.Succinct.RandomSwap.TailBuf) (m0 m1 r0 r1 : ℕ)
    {e2 e3 : SplitTape.State a.wCell}
    (he2 : e2 = (SplitTape.spec a.wCell).clientState e20
      (resizeTapes (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen)))
    (he3 : e3 = (SplitTape.spec a.wCell).clientState e2
      (if Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen <
          Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen then
        SplitTape.call (.rmwWord (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd
          a.oldLen) (2 ^ a.wCell - 1) buf.lo)
      else pure 0))
    (h2w : e2.wordLen ≤ maxWords) (h2b : e2.bitLen ≤ maxBits)
    (hv3 : (SplitTape.spec a.wCell).ValidHistory e20 ((SplitTape.spec a.wCell).clientHistory e20
      (resizeTapes (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen))))
    (hpk3 : SplitTape.peakBits a.wCell
      (resizeTapes (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen)
        (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen)
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen)) e20 ≤ maxTotal)
    (hv4 : (SplitTape.spec a.wCell).ValidHistory e2 ((SplitTape.spec a.wCell).clientHistory e2
      (if Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen <
          Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen then
        SplitTape.call (.rmwWord (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd
          a.oldLen) (2 ^ a.wCell - 1) buf.lo)
      else pure 0)))
    (hv5 : (SplitTape.spec a.wCell).ValidHistory e3 ((SplitTape.spec a.wCell).clientHistory e3
      (reswap a.wCell sd a.newLen ⟨r0 &&& m0, r1 &&& m1⟩))) :
    Store.peak (do
      resizeTapesProg ops
        (⟨Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen,
          Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen,
          Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen,
          Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen⟩, ctx)
      if Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen <
          Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen then do
        let _ ← ops.rmwWord (ctx, ⟨Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd
          a.oldLen, 2 ^ a.wCell - 1, buf.lo⟩)
        reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩, (r0 &&& m0, r1 &&& m1)), ctx)
      else
        reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩, (r0 &&& m0, r1 &&& m1)), ctx))
      s20 q ≤ bound := by
  subst he2
  subst he3
  have hs2 := post_of_storeTriple (resizeTapesProg_storeTriple
    (a := ⟨Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen,
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen,
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen,
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen⟩) hc hs20 hv3 hpk3)
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind]
  refine max_le (resizeTapesProg_peak_le hc hpb h20w h20b h2w h2b hs20 hv3 hpk3) ?_
  by_cases hlt2 : Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen <
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen
  · simp only [hlt2, ↓reduceIte, client_simps] at hv4 hv5 ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_lift,
      StateTransitionSpec.stepFn] at hv5
    have hs4 := post_of_storeTriple (hc.rmwWord_ok _ _ _ _ _ hs2 hv4.1).2
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hs2 h2w h2b hv4.1)
      (reswapProg_peak_le hi1 hc.toRmwContract hpb
        (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) h2w) h2b hs4.2 hv5)
  · simp only [hlt2, ↓reduceIte, client_simps] at hv5 ⊢
    exact reswapProg_peak_le hi1 hc.toRmwContract hpb h2w h2b hs2 hv5

private theorem slowResize_branch_peak {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e e' : SplitTape.State a.wCell} {s1 : AddressSpaceStore ι} {q : ι}
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb : ops.PeakBound a.wCell ctx maxTotal
      (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    {lw0 lb0 lw1 lb1 : ℕ}
    (hlw0 : lw0 = Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen)
    (hlb0 : lb0 = Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen)
    (hlw1 : lw1 = Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen)
    (hlb1 : lb1 = Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen)
    (buf : Cslib.DataStructure.Succinct.RandomSwap.TailBuf)
    (hs1 : Rep ((SplitTape.spec a.wCell).clientState e (unswap a.wCell sd a.oldLen)) s1)
    (hbuf : buf = (SplitTape.spec a.wCell).clientResult e (unswap a.wCell sd a.oldLen))
    (m0 m1 : ℕ) :
    let e1 := (SplitTape.spec a.wCell).clientState e (unswap a.wCell sd a.oldLen)
    let p2 := if lw1 < lw0 then SplitTape.call (.rmwWord (lw0 - 1) 0 0) else pure 0
    let wPrev := (SplitTape.spec a.wCell).clientResult e1 p2
    let e20 := (SplitTape.spec a.wCell).clientState e1 p2
    let e2 := (SplitTape.spec a.wCell).clientState e20 (resizeTapes lw0 lb0 lw1 lb1)
    let e3 := (SplitTape.spec a.wCell).clientState e2
      (if lw0 < lw1 then SplitTape.call (.rmwWord lw0 (2 ^ a.wCell - 1) buf.lo) else pure 0)
    e1.wordLen = e.wordLen → e1.bitLen = e.bitLen →
      e20.wordLen = e.wordLen → e20.bitLen = e.bitLen →
      e2.wordLen = e'.wordLen → e2.bitLen = e'.bitLen →
      SplitTape.peakBits a.wCell (resizeTapes lw0 lb0 lw1 lb1) e20 ≤ maxTotal →
      (SplitTape.spec a.wCell).ValidHistory e1
        ((SplitTape.spec a.wCell).clientHistory e1 p2) →
      (SplitTape.spec a.wCell).ValidHistory e20
        ((SplitTape.spec a.wCell).clientHistory e20 (resizeTapes lw0 lb0 lw1 lb1)) →
      (SplitTape.spec a.wCell).ValidHistory e2
        ((SplitTape.spec a.wCell).clientHistory e2
          (if lw0 < lw1 then SplitTape.call (.rmwWord lw0 (2 ^ a.wCell - 1) buf.lo) else pure 0)) →
      (SplitTape.spec a.wCell).ValidHistory e3
        ((SplitTape.spec a.wCell).clientHistory e3
          (reswap a.wCell sd a.newLen
            ⟨origSlotFrom lw0 wPrev buf lw1 &&& m0,
             origSlotFrom lw0 wPrev buf (lw1 + 1) &&& m1⟩)) →
      Store.peak (do
        let wPrev' ← if lw1 < lw0 then ops.rmwWord (ctx, ⟨lw0 - 1, 0, 0⟩) else pure 0
        resizeTapesProg ops (⟨lw0, lb0, lw1, lb1⟩, ctx)
        if lw0 < lw1 then do
          let _ ← ops.rmwWord (ctx, ⟨lw0, 2 ^ a.wCell - 1, buf.lo⟩)
          reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩,
            (origSlotFrom lw0 wPrev' buf lw1 &&& m0,
             origSlotFrom lw0 wPrev' buf (lw1 + 1) &&& m1)), ctx)
        else
          reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩,
            (origSlotFrom lw0 wPrev' buf lw1 &&& m0,
             origSlotFrom lw0 wPrev' buf (lw1 + 1) &&& m1)), ctx)) s1 q ≤ bound := by
  intro e1 p2 wPrev e20 e2 e3 h1w h1b h20w h20b h2w h2b hpk3 hv2 hv3 hv4 hv5
  subst hlw0 hlb0 hlw1 hlb1 hbuf
  dsimp only [e1, p2, wPrev, e20, e2, e3] at h1w h1b h20w h20b h2w h2b hpk3 hv2 hv3 hv4 hv5
  by_cases hlt1 : Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen <
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen
  · simp only [hlt1, ↓reduceIte, client_simps] at h1w h1b h20w h20b h2w h2b hpk3 hv2 hv3 hv4 hv5 ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.runClient_lift,
      StateTransitionSpec.stepFn] at h20w h20b h2w h2b hpk3 hv3 hv4 hv5
    have hs2 := post_of_storeTriple (hc.rmwWord_ok _ _ _ 0 0 hs1 hv2.1).2
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, hs2.1]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hs1 (le_of_eq_of_le h1w (Nat.le_max_left _ _))
        (le_of_eq_of_le h1b (Nat.le_max_left _ _)) hv2.1)
      (slowResize_tapes_tail_peak hi1 hc hpb (le_of_eq_of_le h20w (Nat.le_max_left _ _))
        (le_of_eq_of_le h20b (Nat.le_max_left _ _)) hs2.2 _ m0 m1 _ _ rfl rfl
        (le_of_eq_of_le h2w (Nat.le_max_right _ _)) (le_of_eq_of_le h2b (Nat.le_max_right _ _))
        hv3 hpk3 hv4 hv5)
  · simp only [hlt1, ↓reduceIte, client_simps] at h1w h1b h20w h20b h2w h2b hpk3 hv3 hv4 hv5 ⊢
    exact slowResize_tapes_tail_peak hi1 hc hpb (le_of_eq_of_le h20w (Nat.le_max_left _ _))
      (le_of_eq_of_le h20b (Nat.le_max_left _ _)) hs1 _ m0 m1 _ _ rfl rfl
      (le_of_eq_of_le h2w (Nat.le_max_right _ _)) (le_of_eq_of_le h2b (Nat.le_max_right _ _))
      hv3 hpk3 hv4 hv5

private theorem slowResizeProg_peak_le {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hw1 : 1 ≤ a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (slowResize a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (slowResize a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (slowResize a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    Store.peak (slowResizeProg ops (a, ctx)) s q ≤ bound := by
  dsimp only [slowResizeProg]
  simp only [Store.lowMaskProg, pure_bind, origSlotProg_eq]
  rw [congrArg SwapInfo.wordLen hi0, congrArg SwapInfo.bitLen hi0,
    congrArg SwapInfo.wordLen hi1, congrArg SwapInfo.bitLen hi1]
  dsimp only [SwapInfo.ofSeed]
  rw [slowResize_eq_bind] at hv hpk
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpk
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  have hs1 := post_of_storeTriple
    (unswapProg_storeTriple (a := ⟨a.wCell, a.oldLen, a.oldInfo⟩) hi0 hc.toRmwContract hrep hv1)
  dsimp only at hs1
  have hpk3 := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans hpk))
  obtain ⟨h1w, h1b, h20w, h20b, h2w, h2b, _, _, _⟩ :=
    slowResize_lens_aux sd a.oldLen a.newLen e
  obtain ⟨hm0, hm1⟩ := slowResize_ite_masks_eq hw1 sd hi1
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, hs1.1]
  refine max_le (unswapProg_peak_le hi0 hc.toRmwContract hpb (Nat.le_max_left _ _)
      (Nat.le_max_left _ _) hrep hv1) ?_
  by_cases hsf : a.newInfo.shortFlag = 1 <;>
    · simp only [hsf, ↓reduceIte] at hm0 hm1 ⊢
      rw [← hm0, ← hm1] at hv5
      exact slowResize_branch_peak hi1 hc hpb rfl rfl rfl rfl _ hs1.2 rfl _ _
        h1w h1b h20w h20b h2w h2b hpk3 hv2 hv3 hv4 hv5

private theorem fastWordGrow_short_peak {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hgrow : a.newLen = a.oldLen + a.wCell)
    (hsh : isShort a.wCell sd a.oldLen = true)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (resizeClient a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    Store.peak (do
      let old2 ← ops.rmwWord (ctx, ⟨sd.slot2 (a.oldLen / a.wCell),
        2 ^ (a.oldLen % a.wCell) - 1, 0⟩)
      let old1 ← ops.rmwWord (ctx, ⟨sd.slot1 (a.oldLen / a.wCell), 2 ^ a.wCell - 1,
        old2 &&& (2 ^ (a.oldLen % a.wCell) - 1)⟩)
      let _ ← ops.allocWord ctx
      let _ ← ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 1, 2 ^ a.wCell - 1, old1⟩)
      pure ()) s q ≤ bound := by
  dsimp only [resizeClient] at hv hpk hpb
  rw [hfast] at hv hpk hpb
  simp only [ite_eq_right hne1, ite_eq_right hne2, ↓reduceIte] at hv hpk hpb
  simp only [hgrow, ↓reduceIte, hsh, client_simps] at hv hpb
  simp only [hgrow, ite_eq_left hsh, ↓reduceIte, SplitTape.peakBits_bind] at hpk
  dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpb hpk
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
  have h1 := post_of_storeTriple (hc.rmwWord_ok e s _ _ 0 hrep hv1.1).2
  set e1 := (SplitTape.step a.wCell e (.rmwWord _ _ 0)).1
  set s1 := (Store.spec σ 0).clientState s (ops.rmwWord _)
  have h2 := post_of_storeTriple (hc.rmwWord_ok e1 s1 _ _ _ h1.2 hv2.1).2
  set e2 := (SplitTape.step a.wCell e1 (.rmwWord _ _ _)).1
  set s2 := (Store.spec σ 0).clientState s1 (ops.rmwWord _)
  have htot : e2.totalBits + a.wCell ≤ maxTotal :=
    peakBits_allocWord_le (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
      ((Nat.le_max_right _ _).trans hpk))
  have h3 := post_of_storeTriple (hc.allocWord_ok e2 s2 h2.2 htot).2
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind,
    peak_bind, PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1, h2.1]
  exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
    (max_le (hpb.rmwWord_le _ _ _ _ _ h1.2
        (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) (Nat.le_max_left _ _))
        (Nat.le_max_left _ _) hv2.1)
      (max_le (hpb.allocWord_le _ _ h2.2 htot
          (by
            dsimp only [e2, e1]
            rw [step_rmwWord_wordLen, step_rmwWord_wordLen, step_rmwWord_wordLen,
              (step_allocWord_lens _).1, step_rmwWord_wordLen, step_rmwWord_wordLen]
            exact Nat.le_max_right _ _)
          (Nat.le_max_left _ _))
        (hpb.rmwWord_le _ _ _ _ _ h3
          (by
            rw [step_rmwWord_wordLen]
            exact Nat.le_max_right _ _)
          (Nat.le_max_left _ _) hv4.1)))

private theorem fastWordGrow_peak_le {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hw1 : 1 ≤ a.wCell)
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hgrow : a.newLen = a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (resizeClient a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    Store.peak (fastWordResizeProg ops (a, ctx)) s q ≤ bound := by
  dsimp only [fastWordResizeProg]
  simp only [Store.lowMaskProg, pure_bind, ite_eq_left (by omega : a.oldLen < a.newLen),
    ite_eq_left (by omega : a.newLen - a.oldLen = a.wCell), ↓reduceIte,
    congrArg SwapInfo.slot1 hi0, congrArg SwapInfo.slot2 hi0, SwapInfo.ofSeed]
  by_cases hsh : isShort a.wCell sd a.oldLen = true
  · have hwlm : a.oldInfo.wordLen = a.oldLen / a.wCell - 1 := by
      rw [congrArg SwapInfo.wordLen hi0]
      exact Cslib.DataStructure.Succinct.RandomSwap.wordLen_short sd hsh
    simp only [(swapInfo_short_iff hi0).mpr hsh, hwlm, ↓reduceIte]
    exact fastWordGrow_short_peak hfast hne1 hne2 hgrow hsh hc hpb hrep hv hpk
  · have hnsf : a.oldInfo.shortFlag ≠ 1 := fun h => hsh ((swapInfo_short_iff hi0).mp h)
    simp only [hnsf, ↓reduceIte]
    dsimp only [resizeClient] at hv hpk hpb
    rw [hfast] at hv hpk hpb
    simp only [ite_eq_right hne1, ite_eq_right hne2, ↓reduceIte] at hv hpk hpb
    simp only [hgrow, ↓reduceIte, hsh, Bool.false_eq_true, client_simps,
      SplitTape.peakBits_bind] at hv hpk hpb
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpk hpb
    obtain ⟨hv1, hv2, hv3, -⟩ := hv
    have h1 := post_of_storeTriple (hc.rmwWord_ok e s _ _ 0 hrep hv1.1).2
    have htot : (SplitTape.step a.wCell _ (.rmwWord _ _ _)).1.totalBits + a.wCell ≤ maxTotal :=
      peakBits_allocWord_le ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hpk))
    have h2 := post_of_storeTriple (hc.allocWord_ok _ _ h1.2 htot).2
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind, peak_bind,
      PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
      (max_le (hpb.allocWord_le _ _ h1.2 htot
          (by
            rw [step_rmwWord_wordLen, step_rmwWord_wordLen, (step_allocWord_lens _).1,
              step_rmwWord_wordLen]
            exact Nat.le_max_right _ _)
          (Nat.le_max_left _ _))
        (by
          refine hpb.rmwWord_le _ _ _ _ _ h2 ?_ (Nat.le_max_left _ _) hv3.1
          rw [step_rmwWord_wordLen]
          exact Nat.le_max_right _ _))

private theorem fastWordShrink_peak_le {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hngrow : a.newLen ≠ a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (resizeClient a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen))) :
    Store.peak (fastWordResizeProg ops (a, ctx)) s q ≤ bound := by
  rw [fastWordResizeProg_shrink_eq ops a ctx hngrow]
  dsimp only [resizeClient] at hv hpb
  rw [hfast] at hv hpb
  simp only [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hngrow, ↓reduceIte,
    congrArg SwapInfo.slot1 hi0, congrArg SwapInfo.slot2 hi0, SwapInfo.ofSeed] at hv hpb ⊢
  by_cases hsh : isShort a.wCell sd a.oldLen = true
  · simp only [(swapInfo_short_iff hi0).mpr hsh, ↓reduceIte, hsh, client_simps] at hv hpb ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpb
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    have h1 := post_of_storeTriple (hc.rmwWord_ok e s _ 0 0 hrep hv1.1).2
    have h2 := post_of_storeTriple (hc.releaseWord_ok _ _ h1.2 hv2.1).2
    have h3 := post_of_storeTriple (hc.rmwWord_ok _ _ _ _ _ h2 hv3.1).2
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind, peak_bind,
      peak_bind, PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1, h3.1]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
      (max_le (hpb.releaseWord_le _ _ h1.2
          (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) (Nat.le_max_left _ _))
          (Nat.le_max_left _ _) hv2.1)
        (max_le (by
            refine hpb.rmwWord_le _ _ _ _ _ h2 ?_ (Nat.le_max_left _ _) hv3.1
            rw [step_rmwWord_wordLen, step_rmwWord_wordLen]
            exact Nat.le_max_right _ _)
          (by
            refine hpb.rmwWord_le _ _ _ _ _ h3.2 ?_ (Nat.le_max_left _ _) hv4.1
            rw [step_rmwWord_wordLen, step_rmwWord_wordLen, step_rmwWord_wordLen]
            exact Nat.le_max_right _ _)))
  · have hnsf : a.oldInfo.shortFlag ≠ 1 := fun h => hsh ((swapInfo_short_iff hi0).mp h)
    simp only [hnsf, ↓reduceIte, hsh, Bool.false_eq_true, client_simps] at hv hpb ⊢
    dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpb
    obtain ⟨hv1, hv2, hv3, -⟩ := hv
    have h1 := post_of_storeTriple (hc.rmwWord_ok e s _ 0 0 hrep hv1.1).2
    have h2 := post_of_storeTriple (hc.releaseWord_ok _ _ h1.2 hv2.1).2
    rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind, peak_bind,
      PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1]
    exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
      (max_le (hpb.releaseWord_le _ _ h1.2
          (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) (Nat.le_max_left _ _))
          (Nat.le_max_left _ _) hv2.1)
        (by
          refine hpb.rmwWord_le _ _ _ _ _ h2 ?_ (Nat.le_max_left _ _) hv3.1
          rw [step_rmwWord_wordLen]
          exact Nat.le_max_right _ _))

private theorem fastAdd1_core_peak {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι} (slot : ℕ)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (do
        let old ← SplitTape.call (.rmwWord slot (1 <<< (a.oldLen % a.wCell)) 0)
        SplitTape.call .allocBit
        let _ ← SplitTape.call (.rmwBit
          (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen) 1
          ((old >>> (a.oldLen % a.wCell)) &&& 1))
        pure ())
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e ((SplitTape.spec a.wCell).clientHistory e (do
      let old ← SplitTape.call (.rmwWord slot (1 <<< (a.oldLen % a.wCell)) 0)
      SplitTape.call .allocBit
      let _ ← SplitTape.call (.rmwBit
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen) 1
        ((old >>> (a.oldLen % a.wCell)) &&& 1))
      pure ())))
    (hpk : SplitTape.peakBits a.wCell (do
      let old ← SplitTape.call (.rmwWord slot (1 <<< (a.oldLen % a.wCell)) 0)
      SplitTape.call .allocBit
      let _ ← SplitTape.call (.rmwBit
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen) 1
        ((old >>> (a.oldLen % a.wCell)) &&& 1))
      pure ()) e ≤ maxTotal) :
    Store.peak (do
      let old ← ops.rmwWord (ctx, ⟨slot, 1 <<< (a.oldLen % a.wCell), 0⟩)
      let _ ← ops.allocBit ctx
      let _ ← ops.rmwBit (ctx, ⟨Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd
        a.oldLen, 1, (old >>> (a.oldLen % a.wCell)) &&& 1⟩)
      pure ()) s q ≤ bound := by
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpb hpk
  dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpb hpk
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  have h1 := post_of_storeTriple (hc.rmwWord_ok e s _ _ 0 hrep hv1.1).2
  have htot := peakBits_allocBit_le hv2.1
    ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hpk))
  have h2 := post_of_storeTriple (hc.allocBit_ok _ _ h1.2 hv2.1 htot).2
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind, peak_bind,
    PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1]
  exact max_le (hpb.rmwWord_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
    (max_le (hpb.allocBit_le _ _ h1.2 hv2.1 htot
        (le_of_eq_of_le (step_rmwWord_wordLen _ _ _ _) (Nat.le_max_left _ _))
        (by
          rw [SplitTape.step_rmwBit_bitLen, (step_allocBit_lens _ hv2.1).2]
          exact Nat.le_max_right _ _))
      (by
        refine hpb.rmwBit_le _ _ _ _ _ h2 ?_ ?_ hv3.1
        · rw [(step_allocBit_lens _ hv2.1).1, step_rmwWord_wordLen]
          exact Nat.le_max_left _ _
        · rw [SplitTape.step_rmwBit_bitLen]
          exact Nat.le_max_right _ _))

private theorem fastSub1_core_peak {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι} (slot : ℕ)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (do
        let b ← SplitTape.call (.rmwBit
          (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen) 0 0)
        SplitTape.call .releaseBit
        let _ ← SplitTape.call (.rmwWord slot (1 <<< (a.newLen % a.wCell))
          (b <<< (a.newLen % a.wCell)))
        pure ())
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e ((SplitTape.spec a.wCell).clientHistory e (do
      let b ← SplitTape.call (.rmwBit
        (Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen) 0 0)
      SplitTape.call .releaseBit
      let _ ← SplitTape.call (.rmwWord slot (1 <<< (a.newLen % a.wCell))
        (b <<< (a.newLen % a.wCell)))
      pure ()))) :
    Store.peak (do
      let b ← ops.rmwBit (ctx, ⟨Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd
        a.newLen, 0, 0⟩)
      let _ ← ops.releaseBit ctx
      let _ ← ops.rmwWord (ctx, ⟨slot, 1 <<< (a.newLen % a.wCell), b <<< (a.newLen % a.wCell)⟩)
      pure ()) s q ≤ bound := by
  simp only [client_simps] at hv hpb
  dsimp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv hpb
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  have h1 := post_of_storeTriple (hc.rmwBit_ok e s _ 0 0 hrep hv1.1).2
  rw [← PFunctor.FreeM.bind_eq_bind, peak_bind, ← PFunctor.FreeM.bind_eq_bind, peak_bind,
    PFunctor.FreeM.bind_eq_bind, peak_bind_pure, h1.1]
  exact max_le (hpb.rmwBit_le _ _ _ _ _ hrep (Nat.le_max_left _ _) (Nat.le_max_left _ _) hv1.1)
    (max_le (hpb.releaseBit_le _ _ h1.2 (Nat.le_max_left _ _)
        (le_of_eq_of_le (SplitTape.step_rmwBit_bitLen _ _ _ _) (Nat.le_max_left _ _)) hv2.1)
      (by
        refine hpb.rmwWord_le _ _ _ _ _
          (post_of_storeTriple (hc.releaseBit_ok _ _ h1.2 hv2.1).2) ?_ (Nat.le_max_right _ _)
          hv3.1
        rw [step_rmwWord_wordLen]
        exact Nat.le_max_right _ _))

private theorem fastResizeProg_peak_le {w K maxTotal bound : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hw1 : 1 ≤ a.wCell)
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e (resizeClient a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    Store.peak (fastResizeProg ops (a, ctx)) s q ≤ bound := by
  by_cases ha1 : a.newLen = a.oldLen + 1
  · dsimp only [fastResizeProg]
    dsimp only [resizeClient] at hv hpk hpb
    rw [hfast] at hv hpk hpb
    simp only [ite_eq_left ha1, ↓reduceIte] at hv hpk hpb
    simp only [ite_eq_left (by omega : a.oldLen < a.newLen),
      ite_eq_left (by omega : a.newLen - a.oldLen = 1),
      ite_eq_right (by omega : ¬ a.newLen < a.oldLen), pure_bind, ↓reduceIte,
      congrArg SwapInfo.bitLen hi0]
    dsimp only [SwapInfo.ofSeed]
    by_cases hsh : isShort a.wCell sd a.oldLen = true
    · simp only [(swapInfo_short_iff hi0).mpr hsh, congrArg SwapInfo.slot2 hi0, ↓reduceIte]
      dsimp only [SwapInfo.ofSeed]
      rw [ite_eq_left hsh] at hv hpk hpb
      exact fastAdd1_core_peak _ hc hpb hrep hv hpk
    · simp only [show a.oldInfo.shortFlag ≠ 1 from fun h => hsh ((swapInfo_short_iff hi0).mp h),
        congrArg SwapInfo.slot1 hi0, ↓reduceIte]
      dsimp only [SwapInfo.ofSeed]
      rw [ite_eq_right hsh] at hv hpk hpb
      exact fastAdd1_core_peak _ hc hpb hrep hv hpk
  · by_cases hs1_c : a.oldLen = a.newLen + 1
    · dsimp only [fastResizeProg]
      dsimp only [resizeClient] at hv hpb
      rw [hfast] at hv hpb
      simp only [ite_eq_right ha1, ite_eq_left hs1_c, ↓reduceIte] at hv hpb
      simp only [ite_eq_right (by omega : ¬ a.oldLen < a.newLen),
        ite_eq_left (by omega : a.newLen < a.oldLen),
        ite_eq_left (by omega : a.oldLen - a.newLen = 1), Nat.zero_ne_one, pure_bind, ↓reduceIte,
        congrArg SwapInfo.bitLen hi1]
      dsimp only [SwapInfo.ofSeed]
      by_cases hsh : isShort a.wCell sd a.newLen = true
      · simp only [(swapInfo_short_iff hi1).mpr hsh, congrArg SwapInfo.slot2 hi1, ↓reduceIte]
        dsimp only [SwapInfo.ofSeed]
        rw [ite_eq_left hsh] at hv hpb
        exact fastSub1_core_peak _ hc hpb hrep hv
      · simp only [show a.newInfo.shortFlag ≠ 1 from fun h => hsh ((swapInfo_short_iff hi1).mp h),
          congrArg SwapInfo.slot1 hi1, ↓reduceIte]
        dsimp only [SwapInfo.ofSeed]
        rw [ite_eq_right hsh] at hv hpb
        exact fastSub1_core_peak _ hc hpb hrep hv
    · rw [fastResizeProg_word_eq ops a ctx ha1 hs1_c]
      by_cases hgrow : a.newLen = a.oldLen + a.wCell
      · exact fastWordGrow_peak_le hw1 hfast ha1 hs1_c hgrow hi0 hc hpb hrep hv hpk
      · exact fastWordShrink_peak_le hfast ha1 hs1_c hgrow hi0 hc hpb hrep hv

end StagePeak

/-- Per-port peak-frontier bound for `resizeFromInfoProg`. -/
theorem resizeFromInfoProg_peak_le {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    {w K maxTotal bound : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι} {q : ι}
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep)
    (hpb :
      let e' := (SplitTape.spec a.wCell).clientState e
        (resizeClient a.wCell sd a.oldLen a.newLen)
      ops.PeakBound a.wCell ctx maxTotal
        (max e.wordLen e'.wordLen) (max e.bitLen e'.bitLen) Rep q bound)
    (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    Store.peak (resizeFromInfoProg ops (a, ctx)) s q ≤ bound := by
  have hw1 : 1 ≤ a.wCell := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.bitLen_lt (by rw [h0, Nat.mul_zero]))
  dsimp only [resizeFromInfoProg]
  rw [congrArg SwapInfo.scale hi0, congrArg SwapInfo.scale hi1,
    congrArg SwapInfo.shortFlag hi0, congrArg SwapInfo.shortFlag hi1]
  change Store.peak (fastFlagProg (σ := σ) ⟨a.wCell, a.oldLen, a.newLen,
    (sd.scaleIdx (a.oldLen / a.wCell)).val, (sd.scaleIdx (a.newLen / a.wCell)).val,
    (isShort a.wCell sd a.oldLen).toNat, (isShort a.wCell sd a.newLen).toNat⟩ >>= fun fast => _)
    s q ≤ bound
  rw [fastFlagProg_eq sd a.oldLen a.newLen, pure_bind]
  by_cases hf : isFastResize a.wCell sd a.oldLen a.newLen = true
  · simp only [hf, Bool.toNat_true, ↓reduceIte]
    exact fastResizeProg_peak_le hw1 hf hi0 hi1 hc hpb hrep hv hpk
  · simp only [hf, Bool.toNat_false, zero_ne_one, ↓reduceIte]
    exact slowResizeProg_peak_le hw1 hi0 hi1 hc
      (by simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hpb) hrep
      (by simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hv)
      (by simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hpk)

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
