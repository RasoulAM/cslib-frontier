/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsStageRealize
import CslibFrontier.DataStructure.Succinct.RandomSwap.Resize
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.FinCases

/-!
# Exact-Basis Realization for Generic `resizeClient` Implementation

Internal implementation module proving zero-work `Store.Realizes` on `Basis.exact` for
`resizeFromInfoProg` (#5349), using the split-tape stage realizations from
`CslibFrontier/DataStructure/Succinct/WordRAM/RandomSwap/OpsStageRealize.lean`, corresponding to
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). All definitions and results are original formalization infrastructure.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_resizeFromInfo`: zero-work
  exact-basis realization of `resizeFromInfoProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Fits fits_zero)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store
  (lowMaskProg post_of_storeTriple satSubProg satSubProg_eq storeBind₀ storeBranchEqConst
    storeBranchLt storeCallWith storePureConst storePureUnit storeWire)
open Cslib.DataStructure.Succinct (SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed isShort isFastResize unswap resizeTapes reswap slowResize resizeClient origSlotFrom
    wordLen_short step_allocBit_totalBits step_rmwBit_totalBits step_rmwWord_totalBits)

universe u

private def SlowResizePre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : ResizeInfoArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (K : ℕ) (sd : Seed x.1.wCell K),
    2 ≤ x.1.wCell ∧ x.1.wCell ≤ w ∧
      x.1.oldInfo = SwapInfo.ofSeed x.1.wCell sd x.1.oldLen ∧
      x.1.newInfo = SwapInfo.ofSeed x.1.wCell sd x.1.newLen ∧
      HasFullSim ops safe w x.1.wCell x.2 (slowResize x.1.wCell sd x.1.oldLen x.1.newLen) s

private def FastResizePre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : ResizeInfoArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (K : ℕ) (sd : Seed x.1.wCell K),
    2 ≤ x.1.wCell ∧ x.1.wCell ≤ w ∧
      isFastResize x.1.wCell sd x.1.oldLen x.1.newLen = true ∧
      x.1.oldInfo = SwapInfo.ofSeed x.1.wCell sd x.1.oldLen ∧
      x.1.newInfo = SwapInfo.ofSeed x.1.wCell sd x.1.newLen ∧
      HasFullSim ops safe w x.1.wCell x.2 (resizeClient x.1.wCell sd x.1.oldLen x.1.newLen) s

section StageRealize

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type} [WordEncoding Ctx]
  {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}

private theorem realizes_opMidOp {X A₁ A₂ Arg₁ Arg₂ R₁ R₂ : Type} [WordEncoding X]
    [WordEncoding A₁] [WordEncoding A₂] [WordEncoding Arg₁] [WordEncoding Arg₂] [WordEncoding R₁]
    [WordEncoding R₂] {a1Fn : X → A₁} {ctxFn : X → Ctx} {a2Fn : (X × R₁) × Unit → A₂}
    {arg1 : A₁ → Store.Prog σ Arg₁} {preArg1 : ℕ → A₁ → AddressSpaceStore ι → Prop}
    {op1 : Ctx × Arg₁ → Store.Prog σ R₁} {preOp1 : ℕ → Ctx × Arg₁ → AddressSpaceStore ι → Prop}
    {opMid : Ctx → Store.Prog σ Unit} {preMid : ℕ → Ctx → AddressSpaceStore ι → Prop}
    {arg2 : A₂ → Store.Prog σ Arg₂} {preArg2 : ℕ → A₂ → AddressSpaceStore ι → Prop}
    {op2 : Ctx × Arg₂ → Store.Prog σ R₂} {preOp2 : ℕ → Ctx × Arg₂ → AddressSpaceStore ι → Prop}
    (wA₁ : Wire a1Fn) (wCtx : Wire ctxFn) (wA₂ : Wire a2Fn)
    (hArg1 : Store.Realizes σ .exact arg1 WordEncoding.encode WordEncoding.encode preArg1
      (fun _ _ => 0))
    (hOp1 : Store.Realizes σ .exact op1 WordEncoding.encode WordEncoding.encode preOp1
      (fun _ _ => 0))
    (hMid : Store.Realizes σ .exact opMid WordEncoding.encode WordEncoding.encode preMid
      (fun _ _ => 0))
    (hArg2 : Store.Realizes σ .exact arg2 WordEncoding.encode WordEncoding.encode preArg2
      (fun _ _ => 0))
    (hOp2 : Store.Realizes σ .exact op2 WordEncoding.encode WordEncoding.encode preOp2
      (fun _ _ => 0)) :
    Store.Realizes σ .exact
      (fun x => do
        let c₁ ← arg1 (a1Fn x)
        let r₁ ← op1 (ctxFn x, c₁)
        let _ ← opMid (ctxFn x)
        let c₂ ← arg2 (a2Fn ((x, r₁), ()))
        let _ ← op2 (ctxFn x, c₂)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w x s =>
        let wt1 := do
          let c₁ ← arg1 (a1Fn x)
          op1 (ctxFn x, c₁)
        let s1 := (Store.spec σ 0).clientState s wt1
        let r1 := (Store.spec σ 0).clientResult s wt1
        let s2 := (Store.spec σ 0).clientState s1 (opMid (ctxFn x))
        (preArg1 w (a1Fn x) s ∧
          preOp1 w (ctxFn x, (Store.spec σ 0).clientResult s (arg1 (a1Fn x)))
            ((Store.spec σ 0).clientState s (arg1 (a1Fn x)))) ∧
        preMid w (ctxFn x) s1 ∧
        (preArg2 w (a2Fn ((x, r1), ())) s2 ∧
          preOp2 w (ctxFn x, (Store.spec σ 0).clientResult s2 (arg2 (a2Fn ((x, r1), ()))))
            ((Store.spec σ 0).clientState s2 (arg2 (a2Fn ((x, r1), ()))))) ∧
        True)
      (fun _ _ => 0) :=
  ((storeBind₀ (storeCallWith wA₁ hArg1 wCtx hOp1)
    (storeBind₀ (storeWire (wCtx.comp Wire.fst) hMid)
      (storeBind₀ (storeCallWith wA₂ hArg2 (wCtx.comp (Wire.fst.comp Wire.fst)) hOp2)
        storePureUnit))).congr fun _ => by
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc]).consequence_valid fun _ _ _ _ _ _ h =>
    h

private def wInfoOldShort : Wire (fun a : ResizeInfoArgs => a.oldInfo.shortFlag) :=
  { ix := fun _ => ⟨6, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

private def wInfoOldWl : Wire (fun a : ResizeInfoArgs => a.oldInfo.wordLen) :=
  { ix := fun _ => ⟨7, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

private def wInfoNewWl : Wire (fun a : ResizeInfoArgs => a.newInfo.wordLen) :=
  { ix := fun _ => ⟨13, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

omit [WordEncoding Ctx] in
private theorem slowResize_tail_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw2 : 2 ≤ a.wCell) (hwc : a.wCell ≤ w)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (slowResize a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (slowResize a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let s1 := (Store.spec σ 0).clientState s (unswapProg ops (⟨a.wCell, a.oldLen, a.oldInfo⟩, ctx))
    let r1 := (Store.spec σ 0).clientResult s (unswapProg ops (⟨a.wCell, a.oldLen, a.oldInfo⟩, ctx))
    let pw := if a.newInfo.wordLen < a.oldInfo.wordLen then
        ops.rmwWord (ctx, ⟨a.oldInfo.wordLen - 1, 0, 0⟩) else pure 0
    let s2 := (Store.spec σ 0).clientState s1 pw
    let r2 := (Store.spec σ 0).clientResult s1 pw
    let s3 := (Store.spec σ 0).clientState s2 (resizeTapesProg ops
      (⟨a.oldInfo.wordLen, a.oldInfo.bitLen, a.newInfo.wordLen, a.newInfo.bitLen⟩, ctx))
    let pw2 := if a.oldInfo.wordLen < a.newInfo.wordLen then
        ops.rmwWord (ctx, ⟨a.oldInfo.wordLen, 2 ^ a.wCell - 1, r1.1⟩) else pure 0
    let s4 := (Store.spec σ 0).clientState s3 pw2
    (a.newInfo.wordLen < a.oldInfo.wordLen →
        safe.rmwWord w (ctx, ⟨a.oldInfo.wordLen - 1, 0, 0⟩) s1) ∧
      ResizeTapesPre ops safe w
        (⟨a.oldInfo.wordLen, a.oldInfo.bitLen, a.newInfo.wordLen, a.newInfo.bitLen⟩, ctx) s2 ∧
      (a.oldInfo.wordLen < a.newInfo.wordLen →
        safe.rmwWord w (ctx, ⟨a.oldInfo.wordLen, 2 ^ a.wCell - 1, r1.1⟩) s3) ∧
      ReswapPre ops safe w
        ((⟨a.wCell, a.newLen, a.newInfo⟩,
          ((if a.newInfo.wordLen < a.oldInfo.wordLen then r2 else 0) |> fun wPrev =>
            origSlotFrom a.oldInfo.wordLen wPrev ⟨r1.1, r1.2⟩ a.newInfo.wordLen &&&
              (if a.newInfo.shortFlag = 1 then 2 ^ a.wCell - 1 else 2 ^ (a.newLen % a.wCell) - 1),
           (if a.newInfo.wordLen < a.oldInfo.wordLen then r2 else 0) |> fun wPrev =>
            origSlotFrom a.oldInfo.wordLen wPrev ⟨r1.1, r1.2⟩ (a.newInfo.wordLen + 1) &&&
              (if a.newInfo.shortFlag = 1 then 2 ^ (a.newLen % a.wCell) - 1 else 0))), ctx) s4 := by
  rw [slowResize_eq_bind] at hv hpk
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpk
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  have hs1 := post_of_storeTriple
    (unswapProg_storeTriple (a := ⟨a.wCell, a.oldLen, a.oldInfo⟩) hi0 hc.toRmwContract hrep hv1)
  dsimp only at hs1
  have hwl0 : a.oldInfo.wordLen = Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd
      a.oldLen := congrArg SwapInfo.wordLen hi0
  have hbl0 : a.oldInfo.bitLen = Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd
      a.oldLen := congrArg SwapInfo.bitLen hi0
  have hwl1 : a.newInfo.wordLen = Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd
      a.newLen := congrArg SwapInfo.wordLen hi1
  have hbl1 : a.newInfo.bitLen = Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd
      a.newLen := congrArg SwapInfo.bitLen hi1
  have ht2 := ite_rmwWord_storeTriple
    (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen <
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen)
    hc.toRmwContract hs1.2 hv2
  have hs2 := post_of_storeTriple ht2
  have hpk3 := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans hpk))
  have hs3 := post_of_storeTriple (resizeTapesProg_storeTriple
    (a := ⟨Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen,
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen,
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen,
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen⟩) hc hs2.2 hv3 hpk3)
  have ht4 := ite_rmwWord_storeTriple
    (Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen <
      Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen)
    hc.toRmwContract hs3 hv4
  have hs4 := post_of_storeTriple ht4
  obtain ⟨hm0, hm1⟩ := slowResize_ite_masks_eq (le_trans (by decide) hw2) sd hi1
  rw [hwl0, hbl0, hwl1, hbl1]
  refine ⟨?_, ⟨a.wCell, maxTotal, F, opCost, Rep, _, hc, hs2.2, hv3, hpk3⟩, ?_, ?_⟩
  · intro hlt1
    have hv2' := hv2
    simp only [ite_eq_left hlt1, client_simps] at hv2'
    exact (hc.rmwWord_ok _ _ _ 0 0 hs1.2 hv2'.1).1
  · intro hlt2
    have hv4' := hv4
    simp only [ite_eq_left hlt2, client_simps] at hv4'
    rw [hs1.1]
    exact (hc.rmwWord_ok _ _ _ _ _ hs3 hv4'.1).1
  · rw [hs1.1]
    refine ⟨K, sd, le_trans (by decide) hw2, hwc, hi1, F, opCost, Rep, _, hc.toRmwContract,
      hs4.2, ?_⟩
    rw [hm0, hm1]
    convert hv5 using 2
    simp only [hs2.1]
    split_ifs <;> rfl

private def slowMasksProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ (ℕ × ℕ)
  | a => do
    let T ← pure (a.newLen % a.wCell)
    let full ← lowMaskProg a.wCell
    let lo1 ← lowMaskProg T
    pure (full, lo1)

private theorem realizes_slowMasks :
    Store.Realizes σ .exact slowMasksProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => a.wCell ≠ 0 ∧ a.wCell ≤ w ∧ a.newLen % a.wCell ≤ w) (fun _ _ => 0) := by
  have hlm := Store.Realizes.lowMask (σ := σ)
  realize

private def slowUnswapInProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ SwapStageArgs
  | a => pure ⟨a.wCell, a.oldLen, a.oldInfo⟩

private theorem realizes_slowUnswapIn :
    Store.Realizes σ .exact slowUnswapInProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def slowShrinkWordArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ RmwOpArgs
  | a => pure ⟨a.oldInfo.wordLen - 1, 0, 0⟩

private theorem realizes_slowShrinkWordArg :
    Store.Realizes σ .exact slowShrinkWordArgProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => 1 ≤ w ∧ 1 ≤ a.oldInfo.wordLen) (fun _ _ => 0) := by
  realize

private def slowTapesInProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ TapeLensArgs
  | a => pure ⟨a.oldInfo.wordLen, a.oldInfo.bitLen, a.newInfo.wordLen, a.newInfo.bitLen⟩

private theorem realizes_slowTapesIn :
    Store.Realizes σ .exact slowTapesInProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def growWordLenArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (ResizeInfoArgs × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((a, full), v) => pure ⟨a.oldInfo.wordLen, full, v⟩

private theorem realizes_growWordLenArg :
    Store.Realizes σ .exact growWordLenArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def slowReswapR0Arg {ι : Type u} {σ : AddressSpaceSig ι} :
    ((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Store.Prog σ OrigSlotArgs
  | (((a, _), wPrev), (b1, b2)) => pure ⟨a.oldInfo.wordLen, wPrev, b1, b2, a.newInfo.wordLen⟩

private theorem realizes_slowReswapR0Arg :
    Store.Realizes σ .exact slowReswapR0Arg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def slowReswapR1Arg {ι : Type u} {σ : AddressSpaceSig ι} :
    ((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Store.Prog σ OrigSlotArgs
  | (((a, _), wPrev), (b1, b2)) => pure ⟨a.oldInfo.wordLen, wPrev, b1, b2, a.newInfo.wordLen + 1⟩

private theorem realizes_slowReswapR1Arg :
    Store.Realizes σ .exact slowReswapR1Arg WordEncoding.encode WordEncoding.encode
      (fun w (((a, _), _), _) _ => 1 ≤ w ∧ a.newInfo.wordLen + 1 < 2 ^ w) (fun _ _ => 0) := by
  realize
  exact h.2

private def slowReswapTailProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ((((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ →
      Store.Prog σ (SwapStageArgs × (ℕ × ℕ))
  | (((((a, (full, lo1)), _), _), r0), r1) => do
    let m0 ← if a.newInfo.shortFlag = 1 then pure full else pure lo1
    let m1 ← if a.newInfo.shortFlag = 1 then pure lo1 else pure 0
    pure (⟨a.wCell, a.newLen, a.newInfo⟩, (r0 &&& m0, r1 &&& m1))

private theorem realizes_slowReswapTail :
    Store.Realizes σ .exact slowReswapTailProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 ≤ w) (fun _ _ => 0) := by
  realize <;> exact Nat.one_lt_two_pow (Nat.ne_of_gt h)

private def slowReswapInProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Store.Prog σ (SwapStageArgs × (ℕ × ℕ))
  | (((a, (full, lo1)), wPrev), (b1, b2)) => do
    let r0 ← origSlotProg ⟨a.oldInfo.wordLen, wPrev, b1, b2, a.newInfo.wordLen⟩
    let r1 ← origSlotProg ⟨a.oldInfo.wordLen, wPrev, b1, b2, a.newInfo.wordLen + 1⟩
    let m0 ← if a.newInfo.shortFlag = 1 then pure full else pure lo1
    let m1 ← if a.newInfo.shortFlag = 1 then pure lo1 else pure 0
    pure (⟨a.wCell, a.newLen, a.newInfo⟩, (r0 &&& m0, r1 &&& m1))

private theorem realizes_slowReswapIn :
    Store.Realizes σ .exact slowReswapInProg WordEncoding.encode WordEncoding.encode
      (fun w (((a, _), _), _) _ => 1 ≤ w ∧ a.newInfo.wordLen + 1 < 2 ^ w) (fun _ _ => 0) := by
  let wSnd0 : Wire (fun x : (((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × OrigSlotArgs => x.2) :=
    Wire.snd
  let wFst1 : Wire (fun x : ((((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) => x.1) :=
    Wire.fst
  let wSnd1 : Wire (fun x : (((((ResizeInfoArgs × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) × ℕ) ×
      OrigSlotArgs) => x.2) := Wire.snd
  let q0 := storeBind₀ (realizes_slowReswapR0Arg (σ := σ))
    (storeWire wSnd0 (realizes_origSlot (σ := σ)))
  let q1 := storeBind₀ (storeWire wFst1 (realizes_slowReswapR1Arg (σ := σ)))
    (storeWire wSnd1 (realizes_origSlot (σ := σ)))
  refine ((storeBind₀ q0 (storeBind₀ q1 (realizes_slowReswapTail (σ := σ)))).congr
    fun (((a, (full, lo1)), wPrev), (b1, b2)) => by
      dsimp only [slowReswapInProg, slowReswapR0Arg, slowReswapR1Arg, slowReswapTailProg]
      rfl).consequence_valid ?_
  rintro w ⟨⟨⟨a, ⟨full, lo1⟩⟩, wPrev⟩, ⟨b1, b2⟩⟩ s _ _ _ ⟨hw1, hfits1⟩
  exact ⟨⟨trivial, trivial⟩, ⟨⟨hw1, hfits1⟩, trivial⟩, hw1⟩

private theorem slowResize_newWl_fits {w K : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    (hw1 : 1 ≤ w) (hw2 : 2 ≤ a.wCell) (hm : a.newLen < 2 ^ w)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen) :
    a.newInfo.wordLen + 1 < 2 ^ w := by
  have hwl1 : a.newInfo.wordLen ≤ a.newLen / a.wCell := by
    rw [congrArg SwapInfo.wordLen hi1]
    dsimp only [SwapInfo.ofSeed, Cslib.DataStructure.Succinct.RandomSwap.wordLen]
    split_ifs
    · exact Nat.sub_le _ 1
    · exact le_rfl
  by_cases h0 : a.newLen = 0
  · have hzero : a.newInfo.wordLen = 0 := Nat.eq_zero_of_le_zero (by
      rw [h0, Nat.zero_div] at hwl1
      exact hwl1)
    rw [hzero, Nat.zero_add]
    exact Nat.one_lt_two_pow (Nat.ne_of_gt hw1)
  · exact (Nat.succ_le_of_lt
      (hwl1.trans_lt (Nat.div_lt_self (Nat.pos_of_ne_zero h0) hw2))).trans_lt hm

private def wSlowGrwA :
    Wire (fun x : ((((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × Unit =>
      ((x.1.1.1.1.1, x.1.1.1.2.1), x.1.1.2.1)) :=
  ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
    (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
    (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp Wire.fst)))

private def wSlowRwIn :
    Wire (fun x : (((((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × Unit) × ℕ =>
      (((x.1.1.1.1.1.1, x.1.1.1.1.2), x.1.1.2), x.1.1.1.2)) :=
  (((Wire.fst.comp
    (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
    (Wire.snd.comp (Wire.fst.comp Wire.fst))).prod
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))

private def wSlowRwC :
    Wire (fun x : ((((((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × Unit) × ℕ) ×
        (SwapStageArgs × (ℕ × ℕ)) =>
      (x.2, x.1.1.1.1.1.1.2)) :=
  Wire.snd.prod
    (Wire.snd.comp (Wire.fst.comp
      (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))))

private theorem enc_resize_newLen_fits {w : ℕ} {Ctx : Type} [WordEncoding Ctx]
    {a : ResizeInfoArgs} {ctx : Ctx}
    (hfits : ∀ i, Fits w (WordEncoding.encode (a, ctx) i)) : a.newLen < 2 ^ w := by
  have hf := hfits (Fin.castAdd (WordEncoding.width Ctx) ⟨2, by decide⟩)
  simp only [WordEncoding.encode, Function.Embedding.trans_apply,
    Function.Embedding.prodMap, Equiv.coe_toEmbedding, Fin.appendEquiv,
    Equiv.coe_fn_mk, Fin.append_left] at hf
  exact hf

private def wSlowUnswapA : Wire (fun x : (ResizeInfoArgs × Ctx) × (ℕ × ℕ) => x.1.1) :=
  Wire.fst.comp Wire.fst

private def wSlowShrkA :
    Wire (fun x : ((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1.1) :=
  Wire.fst.comp (Wire.fst.comp Wire.fst)

private def wSlowTapesA :
    Wire (fun x : (((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => x.1.1.1.1) :=
  Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))

private def wSlowTapesC :
    Wire (fun x : ((((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × TapeLensArgs =>
      (x.2, x.1.1.1.1.2)) :=
  Wire.snd.prod (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))

private theorem slowResize_hv_un {wCell K : ℕ} {sd : Seed wCell K} {oldLen newLen : ℕ}
    {e : SplitTape.State wCell}
    (hv : (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e
      (slowResize wCell sd oldLen newLen))) :
    (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (unswap wCell sd oldLen)) := by
  rw [slowResize_eq_bind] at hv
  simp only [client_simps] at hv
  exact hv.1

private theorem realizes_slowResize (hr : ops.Realized safe) :
    Store.Realizes σ .exact (slowResizeProg ops) WordEncoding.encode WordEncoding.encode
      (SlowResizePre ops safe) (fun _ _ => 0) := by
  let wUnC : Wire fun x : ((ResizeInfoArgs × Ctx) × (ℕ × ℕ)) × SwapStageArgs => (x.2, x.1.1.2) :=
    Wire.snd.prod (Wire.snd.comp (Wire.fst.comp Wire.fst))
  let q0 := storeBind₀ (storeWire wSlowUnswapA (realizes_slowUnswapIn (σ := σ)))
    (storeWire wUnC (realizes_unswap hr))
  let hShrk := storeCallWith wSlowShrkA (realizes_slowShrinkWordArg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp Wire.fst)) hr.rmwWord
  let q1 := storeBranchLt
    (wInfoNewWl.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))
    (wInfoOldWl.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))) hShrk (storePureConst 0)
  let q2 := storeBind₀ (storeWire wSlowTapesA (realizes_slowTapesIn (σ := σ)))
    (storeWire wSlowTapesC (realizes_resizeTapes hr))
  let hGrw := storeCallWith wSlowGrwA (realizes_growWordLenArg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))
    hr.rmwWord
  let q3 := storeBranchLt
    (wInfoOldWl.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))))
    (wInfoNewWl.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))))
    hGrw (storePureConst 0)
  let q4 := storeBind₀ (storeWire wSlowRwIn (realizes_slowReswapIn (σ := σ)))
    (storeWire wSlowRwC (realizes_reswap hr))
  refine ((storeBind₀ (storeWire Wire.fst (realizes_slowMasks (σ := σ)))
    (storeBind₀ q0 (storeBind₀ q1 (storeBind₀ q2 (storeBind₀ q3 q4))))).congr
    fun (a, ctx) => by
      dsimp only [slowResizeProg, slowMasksProg, slowUnswapInProg, slowShrinkWordArgProg,
        slowTapesInProg, growWordLenArgProg, slowReswapInProg]
      by_cases h1 : a.newInfo.wordLen < a.oldInfo.wordLen <;>
        by_cases h2 : a.oldInfo.wordLen < a.newInfo.wordLen <;>
        by_cases h3 : a.newInfo.shortFlag = 1 <;>
        simp only [h1, h2, h3, ↓reduceIte, PFunctor.FreeM.bind_eq_bind, origSlotProg_eq,
          pure_bind] <;> rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s hfits _ _ ⟨K, sd, hw2, hwc, hi0, hi1, maxTotal, F, opCost, Rep, e, hc, hrep,
    hv, hpk⟩
  have hwc0 : a.wCell ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hw2)
  have hw1 : 1 ≤ w := le_trans (by decide) (hw2.trans hwc)
  have hv_un := slowResize_hv_un hv
  obtain ⟨ht1, ht2, ht3, ht4⟩ := slowResize_tail_safe hw2 hwc hi0 hi1 hc hrep hv hpk
  simp only [slowMasksProg, lowMaskProg, slowUnswapInProg, slowShrinkWordArgProg, slowTapesInProg,
    growWordLenArgProg, slowReswapInProg, origSlotProg_eq, PFunctor.FreeM.bind_eq_bind, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  refine ⟨⟨hwc0, hwc, (Nat.mod_lt _ (Nat.pos_of_ne_zero hwc0)).le.trans hwc⟩,
    ⟨trivial, K, sd, le_trans (by decide) hw2, hwc, hi0, F, opCost, Rep, e,
      hc.toRmwContract, hrep, hv_un⟩,
    (by
      split_ifs with hlt
      · exact ⟨⟨hw1, by omega⟩, ht1 hlt⟩
      · exact fits_zero w),
    ⟨trivial, ht2⟩,
    (by
      by_cases h1 : a.oldInfo.wordLen < a.newInfo.wordLen
      · have ht3' := ht3 h1
        simp only [h1, Nat.not_lt.mpr h1.le, ↓reduceIte] at ht3' ⊢
        exact ⟨trivial, ht3'⟩
      · simp only [h1, ↓reduceIte]
        exact fits_zero w),
    ⟨hw1, slowResize_newWl_fits hw1 hw2 (enc_resize_newLen_fits hfits) hi1⟩, ?_⟩
  by_cases hlt : a.newInfo.wordLen < a.oldInfo.wordLen <;>
    by_cases hsf : a.newInfo.shortFlag = 1 <;>
    simp only [hlt, hsf, ↓reduceIte, StateTransitionSpec.clientResult_pure] at ht4 ⊢ <;>
    exact ht4

omit [WordEncoding Ctx] in
private theorem fastWordGrow_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hgrow : a.newLen = a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    (a.oldInfo.shortFlag = 1 →
        let r1 := (Store.spec σ 0).clientResult s
          (ops.rmwWord (ctx, ⟨a.oldInfo.slot2, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩))
        let s1 := (Store.spec σ 0).clientState s
          (ops.rmwWord (ctx, ⟨a.oldInfo.slot2, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩))
        let s2 := (Store.spec σ 0).clientState s1
          (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
            r1 &&& (2 ^ (a.oldLen % a.wCell) - 1)⟩))
        let s3 := (Store.spec σ 0).clientState s2 (ops.allocWord ctx)
        safe.rmwWord w (ctx, ⟨a.oldInfo.slot2, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩) s ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
            r1 &&& (2 ^ (a.oldLen % a.wCell) - 1)⟩) s1 ∧
          safe.allocWord w ctx s2 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.wordLen, 2 ^ a.wCell - 1,
            (Store.spec σ 0).clientResult s1 (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
              r1 &&& (2 ^ (a.oldLen % a.wCell) - 1)⟩))⟩) s3) ∧
      (a.oldInfo.shortFlag ≠ 1 →
        let s1 := (Store.spec σ 0).clientState s
          (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩))
        let s2 := (Store.spec σ 0).clientState s1 (ops.allocWord ctx)
        safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩) s ∧
          safe.allocWord w ctx s1 ∧
          safe.rmwWord w (ctx, ⟨a.oldLen / a.wCell, 2 ^ a.wCell - 1,
            (Store.spec σ 0).clientResult s
              (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ (a.oldLen % a.wCell) - 1, 0⟩)) &&&
              (2 ^ (a.oldLen % a.wCell) - 1)⟩) s2) := by
  dsimp only [resizeClient] at hv hpk
  rw [hfast, ite_eq_left rfl, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left hgrow] at hv hpk
  refine ⟨fun hsf => ?_, fun hnsf => ?_⟩
  · have hsh : isShort a.wCell sd a.oldLen = true := (swapInfo_short_iff hi0).mp hsf
    have hwlm : a.oldInfo.wordLen = a.oldLen / a.wCell - 1 :=
      (congrArg SwapInfo.wordLen hi0).trans (wordLen_short sd hsh)
    rw [ite_eq_left hsh] at hv
    simp only [client_simps] at hv
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    rw [ite_eq_left hsh, SplitTape.peakBits_bind, SplitTape.peakBits_bind,
      SplitTape.peakBits_bind] at hpk
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hpk
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    have hr1 := hc.rmwWord_ok e s _ _ 0 hrep hv1.1
    have hs1 := post_of_storeTriple hr1.2
    have hr2 := hc.rmwWord_ok _ _ _ _ _ hs1.2 (hs1.1 ▸ hv2.1)
    have hs2 := post_of_storeTriple hr2.2
    have hpk3 : (SplitTape.step a.wCell (SplitTape.step a.wCell e (.rmwWord _ _ 0)).1
        (.rmwWord _ _ _)).1.totalBits + a.wCell ≤ maxTotal :=
      peakBits_allocWord_le (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
        ((Nat.le_max_right _ _).trans hpk))
    rw [← hs1.1] at hpk3
    have ha3 := hc.allocWord_ok _ _ hs2.2 hpk3
    have hs3 := post_of_storeTriple ha3.2
    have hv41 := hv4.1
    rw [← hs1.1, ← hs2.1] at hv41
    have hr4 := hc.rmwWord_ok _ _ _ _ _ hs3 hv41
    have hs1_eq : a.oldInfo.slot1 = sd.slot1 (a.oldLen / a.wCell) := congrArg SwapInfo.slot1 hi0
    have hs2_eq : a.oldInfo.slot2 = sd.slot2 (a.oldLen / a.wCell) := congrArg SwapInfo.slot2 hi0
    rw [← hs2_eq] at hr1 hs1 hr2 hs2 ha3 hs3 hr4
    rw [← hs1_eq] at hr2 hs2 ha3 hs3 hr4
    exact ⟨hr1.1, hr2.1, ha3.1, hwlm ▸ hr4.1⟩
  · rw [ite_eq_right fun h => hnsf ((swapInfo_short_iff hi0).mpr h)] at hv
    simp only [client_simps] at hv
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    rw [ite_eq_right fun h => hnsf ((swapInfo_short_iff hi0).mpr h),
      SplitTape.peakBits_bind] at hpk
    obtain ⟨hv1, hv2, hv3, -⟩ := hv
    have hr1 := hc.rmwWord_ok e s _ _ 0 hrep hv1.1
    have hs1 := post_of_storeTriple hr1.2
    have ha2 := hc.allocWord_ok _ _ hs1.2 (peakBits_allocWord_le ((Nat.le_max_right _ _).trans hpk))
    have hs2 := post_of_storeTriple ha2.2
    have hr3 := hc.rmwWord_ok _ _ _ _ _ hs2 (hs1.1 ▸ hv3.1)
    have hs1_eq : a.oldInfo.slot1 = sd.slot1 (a.oldLen / a.wCell) :=
      (congrArg SwapInfo.slot1 hi0).trans rfl
    rw [← hs1_eq] at hr1 hs1 ha2 hs2 hr3
    exact ⟨hr1.1, ha2.1, hr3.1⟩

omit [WordEncoding Ctx] in
private theorem fastWordShrink_head_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    {k m : ℕ} (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv1 : (SplitTape.spec a.wCell).valid e (.rmwWord (a.oldLen / a.wCell - k) 0 0))
    (hv2 : (SplitTape.spec a.wCell).valid
      (SplitTape.step a.wCell e (.rmwWord (a.oldLen / a.wCell - k) 0 0)).1 .releaseWord)
    (hv3 : (SplitTape.spec a.wCell).valid
      (SplitTape.step a.wCell
        (SplitTape.step a.wCell e (.rmwWord (a.oldLen / a.wCell - k) 0 0)).1 .releaseWord).1
      (.rmwWord (sd.slot1 (a.oldLen / a.wCell)) m
        (SplitTape.step a.wCell e (.rmwWord (a.oldLen / a.wCell - k) 0 0)).2)) :
    let s1 := (Store.spec σ 0).clientState s (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - k, 0, 0⟩))
    let r1 := (Store.spec σ 0).clientResult s (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - k, 0, 0⟩))
    let s2 := (Store.spec σ 0).clientState s1 (ops.releaseWord ctx)
    let e2 := (SplitTape.step a.wCell
      (SplitTape.step a.wCell e (.rmwWord (a.oldLen / a.wCell - k) 0 0)).1 .releaseWord).1
    safe.rmwWord w (ctx, ⟨a.oldLen / a.wCell - k, 0, 0⟩) s ∧ safe.releaseWord w ctx s1 ∧
      safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, m, r1⟩) s2 ∧
      r1 = (SplitTape.step a.wCell e (.rmwWord (a.oldLen / a.wCell - k) 0 0)).2 ∧
      Store.StoreTriple w s2 (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, m, r1⟩))
        (opCost e2 (.rmwWord (sd.slot1 (a.oldLen / a.wCell)) m r1)) F
        fun r s' =>
          r = (SplitTape.step a.wCell e2 (.rmwWord (sd.slot1 (a.oldLen / a.wCell)) m r1)).2 ∧
            Rep
              (SplitTape.step a.wCell e2 (.rmwWord (sd.slot1 (a.oldLen / a.wCell)) m r1)).1 s' := by
  have hr1 := hc.rmwWord_ok e s (a.oldLen / a.wCell - k) 0 0 hrep hv1
  have hs1 := post_of_storeTriple hr1.2
  have hr2 := hc.releaseWord_ok _ _ hs1.2 hv2
  have hs2 := post_of_storeTriple hr2.2
  have hr3 := hc.rmwWord_ok _ _ _ m _ hs2 (hs1.1 ▸ hv3)
  have hs1_eq : a.oldInfo.slot1 = sd.slot1 (a.oldLen / a.wCell) :=
    (congrArg SwapInfo.slot1 hi0).trans rfl
  rw [← hs1_eq] at hr3 ⊢
  exact ⟨hr1.1, hr2.1, hr3.1, hs1.1, hr3.2⟩

omit [WordEncoding Ctx] in
private theorem fastWordShrink_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hngrow : a.newLen ≠ a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen))) :
    (a.oldInfo.shortFlag = 1 →
        let s1 := (Store.spec σ 0).clientState s
          (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩))
        let s2 := (Store.spec σ 0).clientState s1 (ops.releaseWord ctx)
        let s3 := (Store.spec σ 0).clientState s2
          (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
            (Store.spec σ 0).clientResult s (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩))⟩))
        safe.rmwWord w (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩) s ∧
          safe.releaseWord w ctx s1 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
            (Store.spec σ 0).clientResult s
              (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩))⟩) s2 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot2, 2 ^ (a.oldLen % a.wCell) - 1,
            (Store.spec σ 0).clientResult s2 (ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1,
              (Store.spec σ 0).clientResult s
                (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩))⟩))⟩) s3) ∧
      (a.oldInfo.shortFlag ≠ 1 →
        let s1 := (Store.spec σ 0).clientState s
          (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 1, 0, 0⟩))
        let s2 := (Store.spec σ 0).clientState s1 (ops.releaseWord ctx)
        safe.rmwWord w (ctx, ⟨a.oldLen / a.wCell - 1, 0, 0⟩) s ∧
          safe.releaseWord w ctx s1 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, 2 ^ (a.oldLen % a.wCell) - 1,
            (Store.spec σ 0).clientResult s
              (ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 1, 0, 0⟩))⟩) s2) := by
  dsimp only [resizeClient] at hv
  rw [hfast] at hv
  simp only [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hngrow, ↓reduceIte] at hv
  refine ⟨fun hsf => ?_, fun hnsf => ?_⟩
  · have hsh : isShort a.wCell sd a.oldLen = true := (swapInfo_short_iff hi0).mp hsf
    rw [ite_eq_left hsh] at hv
    simp only [client_simps] at hv
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    obtain ⟨hr1, hr2, hr3, hs1_eq, ht3⟩ :=
      fastWordShrink_head_safe (k := 2) (m := 2 ^ a.wCell - 1) hi0 hc hrep hv1.1 hv2.1 hv3.1
    have hs3 := post_of_storeTriple ht3
    have hv41 := hv4.1
    rw [← hs1_eq, ← hs3.1] at hv41
    have hr4 := hc.rmwWord_ok _ _ _ _ _ hs3.2 hv41
    have hs2_eq : a.oldInfo.slot2 = sd.slot2 (a.oldLen / a.wCell) :=
      (congrArg SwapInfo.slot2 hi0).trans rfl
    rw [← hs2_eq] at hr4
    exact ⟨hr1, hr2, hr3, hr4.1⟩
  · rw [ite_eq_right fun h => hnsf ((swapInfo_short_iff hi0).mpr h)] at hv
    simp only [client_simps] at hv
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
    obtain ⟨hv1, hv2, hv3, -⟩ := hv
    obtain ⟨hr1, hr2, hr3, -⟩ := fastWordShrink_head_safe (k := 1)
      (m := 2 ^ (a.oldLen % a.wCell) - 1) hi0 hc hrep hv1.1 hv2.1 hv3.1
    exact ⟨hr1, hr2, hr3⟩

private def fastWordHeadProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ ((ℕ × ℕ) × (ℕ × ℕ))
  | a => do
    let isGrow ←
      if a.oldLen < a.newLen then
        if a.newLen - a.oldLen = a.wCell then pure 1 else pure 0
      else
        pure 0
    let L0 ← pure (a.oldLen / a.wCell)
    let T ← pure (a.oldLen % a.wCell)
    let full ← lowMaskProg a.wCell
    let lo ← lowMaskProg T
    pure ((isGrow, L0), (full, lo))

private theorem realizes_fastWordHead :
    Store.Realizes σ .exact fastWordHeadProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => 1 ≤ w ∧ 1 ≤ a.wCell ∧ a.wCell ≤ w ∧ a.oldLen % a.wCell ≤ w)
      (fun _ _ => 0) := by
  have hlm := Store.Realizes.lowMask (σ := σ)
  realize
  all_goals
    rcases h with ⟨hw1, hwc1, hwc, hmod⟩
    first
      | exact Nat.one_lt_two_pow (Nat.ne_of_gt hw1)
      | omega

private def fwGrowT1ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs × ℕ → Store.Prog σ RmwOpArgs
  | (a, lo) => pure ⟨a.oldInfo.slot2, lo, 0⟩

private theorem realizes_fwGrowT1Arg :
    Store.Realizes σ .exact fwGrowT1ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fwGrowT2ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ((ResizeInfoArgs × ℕ) × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | (((a, full), lo), old2) => pure ⟨a.oldInfo.slot1, full, old2 &&& lo⟩

private theorem realizes_fwGrowT2Arg :
    Store.Realizes σ .exact fwGrowT2ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fwGrowF1ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs × ℕ → Store.Prog σ RmwOpArgs
  | (a, lo) => pure ⟨a.oldInfo.slot1, lo, 0⟩

private theorem realizes_fwGrowF1Arg :
    Store.Realizes σ .exact fwGrowF1ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fwGrowF2MaskArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (((ResizeInfoArgs × ℕ) × ℕ) × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((((_, L0), full), lo), old1) => pure ⟨L0, full, old1 &&& lo⟩

private theorem realizes_fwGrowF2MaskArg :
    Store.Realizes σ .exact fwGrowF2MaskArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fwShrink1ArgProg {ι : Type u} {σ : AddressSpaceSig ι} (k : ℕ) :
    ℕ → Store.Prog σ RmwOpArgs
  | L0 => do
    let idx ← satSubProg (L0, k)
    pure ⟨idx, 0, 0⟩

private theorem realizes_fwShrink1Arg (k : ℕ) :
    Store.Realizes σ .exact (fwShrink1ArgProg k) WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w k) (fun _ _ => 0) := by
  have hss := Store.Realizes.satSub (σ := σ)
  realize
  exact hc.le

private def fwShrink2ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (ResizeInfoArgs × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((a, full), prev) => pure ⟨a.oldInfo.slot1, full, prev⟩

private theorem realizes_fwShrink2Arg :
    Store.Realizes σ .exact fwShrink2ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fwShrink3ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (ResizeInfoArgs × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((a, lo), oldLast) => pure ⟨a.oldInfo.slot2, lo, oldLast⟩

private theorem realizes_fwShrink3Arg :
    Store.Realizes σ .exact fwShrink3ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private theorem realizes_fastWordGrow_true (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) => do
        let a := x.1.1
        let ctx := x.1.2
        let full := x.2.2.1
        let lo := x.2.2.2
        let old2 ← do
          let c ← fwGrowT1ArgProg (a, lo)
          ops.rmwWord (ctx, c)
        let oldLast ← do
          let c ← fwGrowT2ArgProg (((a, full), lo), old2)
          ops.rmwWord (ctx, c)
        let _ ← ops.allocWord ctx
        let _ ← do
          let c ← growWordLenArgProg ((a, full), oldLast)
          ops.rmwWord (ctx, c)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx), ((_, _), (full, lo))) s =>
        let wt1 := do
          let c ← fwGrowT1ArgProg (a, lo)
          ops.rmwWord (ctx, c)
        let s1 := (Store.spec σ 0).clientState s wt1
        let r1 := (Store.spec σ 0).clientResult s wt1
        let wt2 := do
          let c ← fwGrowT2ArgProg (((a, full), lo), r1)
          ops.rmwWord (ctx, c)
        let s2 := (Store.spec σ 0).clientState s1 wt2
        let r2 := (Store.spec σ 0).clientResult s1 wt2
        let s3 := (Store.spec σ 0).clientState s2 (ops.allocWord ctx)
        safe.rmwWord w (ctx, ⟨a.oldInfo.slot2, lo, 0⟩) s ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, full, r1 &&& lo⟩) s1 ∧
          safe.allocWord w ctx s2 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.wordLen, full, r2⟩) s3)
      (fun _ _ => 0) := by
  let wT1A : Wire (fun x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => (x.1.1, x.2.2.2)) :=
    (Wire.fst.comp Wire.fst).prod (Wire.snd.comp (Wire.snd.comp Wire.snd))
  let wt1 := storeCallWith wT1A (realizes_fwGrowT1Arg (σ := σ)) (Wire.snd.comp Wire.fst) hr.rmwWord
  let wT2A : Wire (fun x : ((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ =>
      (((x.1.1.1, x.1.2.2.1), x.1.2.2.2), x.2)) :=
    (((Wire.fst.comp (Wire.fst.comp Wire.fst)).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.snd.comp Wire.fst)))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.snd.comp Wire.fst)))).prod Wire.snd
  let wT3A : Wire (fun x : ((((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × ℕ) × Unit =>
      ((x.1.1.1.1.1, x.1.1.1.2.2.1), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))))).prod
      (Wire.snd.comp Wire.fst)
  let wTail := realizes_opMidOp wT2A (Wire.snd.comp (Wire.fst.comp Wire.fst)) wT3A
    (realizes_fwGrowT2Arg (σ := σ)) hr.rmwWord hr.allocWord (realizes_growWordLenArg (σ := σ))
    hr.rmwWord
  refine ((storeBind₀ wt1 wTail).congr fun _ => by
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc]).consequence_valid ?_
  rintro w ⟨⟨a, ctx⟩, ⟨⟨_, _⟩, ⟨full, lo⟩⟩⟩ s _ _ _ ⟨h1, h2, h3, h4⟩
  exact ⟨⟨trivial, h1⟩, ⟨trivial, h2⟩, h3, ⟨trivial, h4⟩, trivial⟩

private theorem realizes_fastWordGrow (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (((a, ctx), ((_, L0), (full, lo))) :
          (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) =>
        if a.oldInfo.shortFlag = 1 then do
          let old2 ← ops.rmwWord (ctx, ⟨a.oldInfo.slot2, lo, 0⟩)
          let oldLast ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, full, old2 &&& lo⟩)
          let _ ← ops.allocWord ctx
          let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.wordLen, full, oldLast⟩)
          pure ()
        else do
          let old1 ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, lo, 0⟩)
          let _ ← ops.allocWord ctx
          let _ ← ops.rmwWord (ctx, ⟨L0, full, old1 &&& lo⟩)
          pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx), ((_, L0), (full, lo))) s =>
        L0 = a.oldLen / a.wCell ∧ full = 2 ^ a.wCell - 1 ∧ lo = 2 ^ (a.oldLen % a.wCell) - 1 ∧
          FastResizePre ops safe w (a, ctx) s ∧ a.newLen ≠ a.oldLen + 1 ∧
          a.oldLen ≠ a.newLen + 1 ∧ a.newLen = a.oldLen + a.wCell)
      (fun _ _ => 0) := by
  let wF1A : Wire (fun x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => (x.1.1, x.2.2.2)) :=
    (Wire.fst.comp Wire.fst).prod (Wire.snd.comp (Wire.snd.comp Wire.snd))
  let wF2A : Wire (fun x : (((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × Unit =>
      ((((x.1.1.1.1, x.1.1.2.1.2), x.1.1.2.2.1), x.1.1.2.2.2), x.1.2)) :=
    ((((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.snd.comp (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)
  let hF := realizes_opMidOp wF1A (Wire.snd.comp Wire.fst) wF2A
    (realizes_fwGrowF1Arg (σ := σ)) hr.rmwWord hr.allocWord
    (realizes_fwGrowF2MaskArg (σ := σ)) hr.rmwWord
  refine ((storeBranchEqConst (wInfoOldShort.comp (Wire.fst.comp Wire.fst)) 1
    (realizes_fastWordGrow_true hr) hF).congr ?_).consequence_valid ?_
  · rintro ⟨⟨a, ctx⟩, ⟨⟨_, L0⟩, ⟨full, lo⟩⟩⟩
    dsimp only [fwGrowT1ArgProg, fwGrowT2ArgProg, growWordLenArgProg,
      fwGrowF1ArgProg, fwGrowF2MaskArgProg]
    by_cases hsf : a.oldInfo.shortFlag = 1 <;>
      simp only [hsf, ↓reduceIte, pure_bind]
  rintro w ⟨⟨a, ctx⟩, ⟨⟨_, L0⟩, ⟨full, lo⟩⟩⟩ s _ _ _ ⟨hL0, hfu, hlo, hpre, hne1, hne2, hgrow⟩
  obtain ⟨K, sd, hw2, hwc, hf, hi0, _, maxTotal, F, opCost, Rep, e, hc, hrep, hv, hpk⟩ := hpre
  obtain ⟨hgs, hgn⟩ := fastWordGrow_safe hf hne1 hne2 hgrow hi0 hc hrep hv hpk
  subst hL0
  subst hfu
  subst hlo
  refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
  by_cases hsf : a.oldInfo.shortFlag = 1
  · rw [ite_eq_left hsf]
    simp only [fwGrowT1ArgProg, fwGrowT2ArgProg, pure_bind]
    exact hgs hsf
  · rw [ite_eq_right hsf]
    simp only [fwGrowF1ArgProg, fwGrowF2MaskArgProg, pure_bind,
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    obtain ⟨r1, a2, r3⟩ := hgn hsf
    exact ⟨⟨trivial, r1⟩, a2, ⟨trivial, r3⟩, trivial⟩

private theorem realizes_fastWordShrink_true (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) => do
        let a := x.1.1
        let ctx := x.1.2
        let L0 := x.2.1.2
        let full := x.2.2.1
        let lo := x.2.2.2
        let prev ← do
          let c ← fwShrink1ArgProg 2 L0
          ops.rmwWord (ctx, c)
        let _ ← ops.releaseWord ctx
        let oldLast ← do
          let c ← fwShrink2ArgProg ((a, full), prev)
          ops.rmwWord (ctx, c)
        let _ ← do
          let c ← fwShrink3ArgProg ((a, lo), oldLast)
          ops.rmwWord (ctx, c)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx), ((_, L0), (full, lo))) s =>
        let wt1 := do
          let c ← fwShrink1ArgProg 2 L0
          ops.rmwWord (ctx, c)
        let s1 := (Store.spec σ 0).clientState s wt1
        let r1 := (Store.spec σ 0).clientResult s wt1
        let s2 := (Store.spec σ 0).clientState s1 (ops.releaseWord ctx)
        let wt2 := do
          let c ← fwShrink2ArgProg ((a, full), r1)
          ops.rmwWord (ctx, c)
        let s3 := (Store.spec σ 0).clientState s2 wt2
        let r3 := (Store.spec σ 0).clientResult s2 wt2
        (2 < 2 ^ w ∧ safe.rmwWord w (ctx, ⟨L0 - 2, 0, 0⟩) s) ∧
          safe.releaseWord w ctx s1 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot1, full, r1⟩) s2 ∧
          safe.rmwWord w (ctx, ⟨a.oldInfo.slot2, lo, r3⟩) s3)
      (fun _ _ => 0) := by
  let wL0 : Wire (fun x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1.2) :=
    Wire.snd.comp (Wire.fst.comp Wire.snd)
  let wt1 := storeCallWith wL0 (realizes_fwShrink1Arg (σ := σ) 2) (Wire.snd.comp Wire.fst)
    hr.rmwWord
  let wRelT : Wire (fun x : ((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ => x.1.1.2) :=
    Wire.snd.comp (Wire.fst.comp Wire.fst)
  let wT2A : Wire (fun x : (((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × Unit =>
      ((x.1.1.1.1, x.1.1.2.2.1), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)
  let wt3 := storeCallWith wT2A (realizes_fwShrink2Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))) hr.rmwWord
  let wT3A : Wire (fun x : ((((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × Unit) × ℕ =>
      ((x.1.1.1.1.1, x.1.1.1.2.2.2), x.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))))).prod
      Wire.snd
  let wt4 := storeCallWith wT3A (realizes_fwShrink3Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))) hr.rmwWord
  refine ((storeBind₀ wt1 (storeBind₀ (storeWire wRelT hr.releaseWord)
    (storeBind₀ wt3 (storeBind₀ wt4 storePureUnit)))).congr fun _ => by
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc]).consequence_valid ?_
  rintro w ⟨⟨a, ctx⟩, ⟨⟨_, L0⟩, ⟨full, lo⟩⟩⟩ s _ _ _ ⟨h1, h2, h3, h4⟩
  simp only [fwShrink1ArgProg, fwShrink2ArgProg, fwShrink3ArgProg, satSubProg_eq,
    pure_bind, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure] at h1 h2 h3 h4 ⊢
  exact ⟨h1, h2, ⟨trivial, h3⟩, ⟨trivial, h4⟩, trivial⟩

private theorem realizes_fastWordShrink (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (((a, ctx), ((_, L0), (full, lo))) :
          (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) =>
        if a.oldInfo.shortFlag = 1 then do
          let pIdx ← satSubProg (L0, 2)
          let prev ← ops.rmwWord (ctx, ⟨pIdx, 0, 0⟩)
          let _ ← ops.releaseWord ctx
          let oldLast ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, full, prev⟩)
          let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot2, lo, oldLast⟩)
          pure ()
        else do
          let lIdx ← satSubProg (L0, 1)
          let last ← ops.rmwWord (ctx, ⟨lIdx, 0, 0⟩)
          let _ ← ops.releaseWord ctx
          let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, lo, last⟩)
          pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, ctx), ((_, L0), (full, lo))) s =>
        L0 = a.oldLen / a.wCell ∧ full = 2 ^ a.wCell - 1 ∧ lo = 2 ^ (a.oldLen % a.wCell) - 1 ∧
          FastResizePre ops safe w (a, ctx) s ∧ a.newLen ≠ a.oldLen + 1 ∧
          a.oldLen ≠ a.newLen + 1 ∧ a.newLen ≠ a.oldLen + a.wCell)
      (fun _ _ => 0) := by
  let wF2A : Wire (fun x : (((ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) × Unit =>
      ((x.1.1.1.1, x.1.1.2.2.2), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)
  let wL0 : Wire (fun x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1.2) :=
    Wire.snd.comp (Wire.fst.comp Wire.snd)
  let hF := realizes_opMidOp wL0 (Wire.snd.comp Wire.fst) wF2A (realizes_fwShrink1Arg (σ := σ) 1)
    hr.rmwWord hr.releaseWord (realizes_fwShrink2Arg (σ := σ)) hr.rmwWord
  refine ((storeBranchEqConst (wInfoOldShort.comp (Wire.fst.comp Wire.fst)) 1
    (realizes_fastWordShrink_true hr) hF).congr ?_).consequence_valid ?_
  · rintro ⟨⟨a, ctx⟩, ⟨⟨_, L0⟩, ⟨full, lo⟩⟩⟩
    dsimp only [fwShrink1ArgProg, fwShrink2ArgProg, fwShrink3ArgProg,
      satSubProg]
    by_cases hsf : a.oldInfo.shortFlag = 1
    · by_cases hlt : 2 < L0 <;> simp only [hsf, hlt, ↓reduceIte, pure_bind]
    · by_cases hlt : 1 < L0 <;>
        simp only [hsf, hlt, ↓reduceIte, pure_bind]
  rintro w ⟨⟨a, ctx⟩, ⟨⟨_, L0⟩, ⟨full, lo⟩⟩⟩ s _ _ _ ⟨hL0, hfu, hlo, hpre, hne1, hne2, hngrow⟩
  obtain ⟨K, sd, hw2, hwc, hf, hi0, _, maxTotal, F, opCost, Rep, e, hc, hrep, hv, _⟩ := hpre
  obtain ⟨hss, hsn⟩ := fastWordShrink_safe hf hne1 hne2 hngrow hi0 hc hrep hv
  subst hL0
  subst hfu
  subst hlo
  refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
  by_cases hsf : a.oldInfo.shortFlag = 1
  · rw [ite_eq_left hsf]
    simp only [fwShrink1ArgProg, fwShrink2ArgProg, satSubProg_eq, pure_bind]
    exact ⟨⟨Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) (hw2.trans hwc)), (hss hsf).1⟩, (hss hsf).2⟩
  · rw [ite_eq_right hsf]
    simp only [fwShrink1ArgProg, fwShrink2ArgProg, satSubProg_eq,
      pure_bind, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    obtain ⟨r1, r2, r3⟩ := hsn hsf
    exact ⟨⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), r1⟩,
      r2, ⟨trivial, r3⟩, trivial⟩

private theorem fastWordHeadProg_eq {ι : Type u} {σ : AddressSpaceSig ι}
    (a : ResizeInfoArgs) (hw1 : 1 ≤ a.wCell) :
    fastWordHeadProg (σ := σ) a =
      pure ((if a.newLen = a.oldLen + a.wCell then 1 else 0, a.oldLen / a.wCell),
        2 ^ a.wCell - 1, 2 ^ (a.oldLen % a.wCell) - 1) := by
  dsimp only [fastWordHeadProg]
  simp only [lowMaskProg, pure_bind]
  split_ifs <;> first | rfl | omega

private theorem realizes_fastWordResize (hr : ops.Realized safe) :
    Store.Realizes σ .exact (fastWordResizeProg ops) WordEncoding.encode WordEncoding.encode
      (fun w x s =>
        FastResizePre ops safe w x s ∧ x.1.newLen ≠ x.1.oldLen + 1 ∧ x.1.oldLen ≠ x.1.newLen + 1)
      (fun _ _ => 0) := by
  let wG : Wire (fun x : (ResizeInfoArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => x.2.1.1) :=
    Wire.fst.comp (Wire.fst.comp Wire.snd)
  refine ((storeBind₀ (storeWire Wire.fst (realizes_fastWordHead (σ := σ)))
    (storeBranchEqConst wG 1 (realizes_fastWordGrow hr) (realizes_fastWordShrink hr))).congr
    fun (a, ctx) => by
      dsimp only [fastWordResizeProg, fastWordHeadProg]
      simp only [lowMaskProg, PFunctor.FreeM.bind_eq_bind, pure_bind]
      by_cases h1 : a.oldLen < a.newLen <;> by_cases h2 : a.newLen - a.oldLen = a.wCell <;>
        simp only [h1, h2, ↓reduceIte] <;> rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _
    ⟨⟨K, sd, hw2, hwc, hf, hi0, hi1, maxTotal, F, opCost, Rep, e, hc, hrep, hv, hpk⟩,
      hne1, hne2⟩
  have hmod : a.oldLen % a.wCell ≤ w :=
    (Nat.mod_lt _ (lt_of_lt_of_le (by decide) hw2)).le.trans hwc
  rw [fastWordHeadProg_eq a (le_trans (by decide) hw2), StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
  refine ⟨⟨le_trans (by decide) (hw2.trans hwc), le_trans (by decide) hw2, hwc, hmod⟩,
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
  by_cases hgrow : a.newLen = a.oldLen + a.wCell
  · simp only [hgrow, ↓reduceIte] at hne1 hne2 ⊢
    exact ⟨trivial, trivial, trivial, ⟨K, sd, hw2, hwc, hf, hi0, hi1, maxTotal, F, opCost, Rep, e,
      hc, hrep, hv, hpk⟩, hne1, hne2, trivial⟩
  · simp only [hgrow, ↓reduceIte, Nat.zero_ne_one]
    exact ⟨trivial, trivial, trivial, ⟨K, sd, hw2, hwc, hf, hi0, hi1, maxTotal, F, opCost, Rep, e,
      hc, hrep, hv, hpk⟩, hne1, hne2, hgrow⟩

omit [WordEncoding Ctx] in
private theorem fastAdd1_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (ha1 : a.newLen = a.oldLen + 1)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let slot := if a.oldInfo.shortFlag = 1 then a.oldInfo.slot2 else a.oldInfo.slot1
    let s1 := (Store.spec σ 0).clientState s
      (ops.rmwWord (ctx, ⟨slot, 1 <<< (a.oldLen % a.wCell), 0⟩))
    let s2 := (Store.spec σ 0).clientState s1 (ops.allocBit ctx)
    safe.rmwWord w (ctx, ⟨slot, 1 <<< (a.oldLen % a.wCell), 0⟩) s ∧
      safe.allocBit w ctx s1 ∧
      safe.rmwBit w (ctx, ⟨a.oldInfo.bitLen, 1, ((Store.spec σ 0).clientResult s
        (ops.rmwWord (ctx, ⟨slot, 1 <<< (a.oldLen % a.wCell), 0⟩)) >>>
          (a.oldLen % a.wCell)) &&& 1⟩) s2 := by
  dsimp only [resizeClient] at hv hpk
  rw [hfast] at hv hpk
  rw [ite_eq_left ha1] at hv hpk
  simp only [↓reduceIte, client_simps] at hv
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
  simp only [↓reduceIte, SplitTape.peakBits_bind] at hpk
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hpk
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  have hr1 := hc.rmwWord_ok e s _ (1 <<< (a.oldLen % a.wCell)) 0 hrep hv1.1
  have hs1 := post_of_storeTriple hr1.2
  have ha2 := hc.allocBit_ok _ _ hs1.2 hv2.1 (peakBits_allocBit_le hv2.1
    (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hpk))
  have hs2 := post_of_storeTriple ha2.2
  have hbl : a.oldInfo.bitLen =
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen :=
    (congrArg SwapInfo.bitLen hi0).trans rfl
  have hr3 := hc.rmwBit_ok _ _ _ 1 _ hs2 (hs1.1 ▸ hv3.1)
  rw [← hbl] at hr3
  rw [← swapInfo_ite_slot_eq hi0] at hr1 ha2 hr3
  exact ⟨hr1.1, ha2.1, hr3.1⟩

omit [WordEncoding Ctx] in
private theorem fastSub1_safe {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw2 : 2 ≤ a.wCell) (hwc : a.wCell ≤ w)
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (ha1 : a.newLen ≠ a.oldLen + 1) (hs1_c : a.oldLen = a.newLen + 1)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen))) :
    let slot := if a.newInfo.shortFlag = 1 then a.newInfo.slot2 else a.newInfo.slot1
    let s1 := (Store.spec σ 0).clientState s (ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩))
    let s2 := (Store.spec σ 0).clientState s1 (ops.releaseBit ctx)
    safe.rmwBit w (ctx, ⟨a.newInfo.bitLen, 0, 0⟩) s ∧
      safe.releaseBit w ctx s1 ∧
      Cslib.WordRAM.Fits w ((Store.spec σ 0).clientResult s
        (ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)) <<< (a.newLen % a.wCell)) ∧
      safe.rmwWord w (ctx, ⟨slot, 1 <<< (a.newLen % a.wCell),
        (Store.spec σ 0).clientResult s (ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)) <<<
          (a.newLen % a.wCell)⟩) s2 := by
  dsimp only [resizeClient] at hv
  rw [hfast] at hv
  simp only [ite_eq_right ha1, ite_eq_left hs1_c, ↓reduceIte, client_simps] at hv
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  have hbl : a.newInfo.bitLen =
      Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen :=
    (congrArg SwapInfo.bitLen hi1).trans rfl
  have hr1 := hc.rmwBit_ok e s _ 0 0 hrep hv1.1
  have hs1 := post_of_storeTriple hr1.2
  have hb_lt : (Store.spec σ 0).clientResult s
      (ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)) < 2 := by
    rw [hbl, hs1.1]
    exact e.bits_mem_lt_two _
  have hr2 := hc.releaseBit_ok _ _ hs1.2 hv2.1
  have hs2 := post_of_storeTriple hr2.2
  have hlt1 : a.newLen % a.wCell < w :=
    (Nat.mod_lt _ (lt_of_lt_of_le (by decide) hw2)).trans_le hwc
  have hfb : Fits w ((Store.spec σ 0).clientResult s
      (ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)) <<< (a.newLen % a.wCell)) := by
    rw [Nat.shiftLeft_eq]
    have hlt := Nat.mul_lt_mul_of_pos_right hb_lt (Nat.two_pow_pos (a.newLen % a.wCell))
    rw [← Nat.pow_succ'] at hlt
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hlt1)
  have hr3 := hc.rmwWord_ok _ _ _ (1 <<< (a.newLen % a.wCell)) _ hs2 (hs1.1 ▸ hv3.1)
  rw [← swapInfo_ite_slot_eq hi1] at hr3
  rw [← hbl] at hr1 hr2 hr3
  exact ⟨hr1.1, hr2.1, hfb, hr3.1⟩

private def fastResizeFlagsProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ (ℕ × ℕ)
  | a => do
    let isAdd1 ←
      if a.oldLen < a.newLen then
        if a.newLen - a.oldLen = 1 then pure 1 else pure 0
      else
        pure 0
    let isSub1 ←
      if a.newLen < a.oldLen then
        if a.oldLen - a.newLen = 1 then pure 1 else pure 0
      else
        pure 0
    pure (isAdd1, isSub1)

private theorem realizes_fastResizeFlags :
    Store.Realizes σ .exact fastResizeFlagsProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 1 ≤ w) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt h)
    | omega

private def fastAdd1WordArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ RmwOpArgs
  | a => do
    let t0 ← pure (a.oldLen % a.wCell)
    let slot ← if a.oldInfo.shortFlag = 1 then pure a.oldInfo.slot2 else pure a.oldInfo.slot1
    pure ⟨slot, 1 <<< t0, 0⟩

private theorem realizes_fastAdd1WordArg :
    Store.Realizes σ .exact fastAdd1WordArgProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => 1 ≤ a.wCell ∧ a.oldLen % a.wCell < w) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h.2))
    | exact Nat.one_shiftLeft _ ▸ Nat.pow_lt_pow_right Nat.one_lt_two h.2
    | omega

private def fastAdd1BitArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs × ℕ → Store.Prog σ RmwOpArgs
  | (a, old) => pure ⟨a.oldInfo.bitLen, 1, (old >>> (a.oldLen % a.wCell)) &&& 1⟩

private theorem realizes_fastAdd1BitArg :
    Store.Realizes σ .exact fastAdd1BitArgProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) _ => 1 ≤ w ∧ 1 ≤ a.wCell ∧ a.oldLen % a.wCell < w) (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt h.1)
    | omega

private def fastSub1BitArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ RmwOpArgs
  | a => pure ⟨a.newInfo.bitLen, 0, 0⟩

private theorem realizes_fastSub1BitArg :
    Store.Realizes σ .exact fastSub1BitArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def fastSub1WordArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs × ℕ → Store.Prog σ RmwOpArgs
  | (a, b) => do
    let t1 ← pure (a.newLen % a.wCell)
    let slot ← if a.newInfo.shortFlag = 1 then pure a.newInfo.slot2 else pure a.newInfo.slot1
    pure ⟨slot, 1 <<< t1, b <<< t1⟩

private theorem realizes_fastSub1WordArg :
    Store.Realizes σ .exact fastSub1WordArgProg WordEncoding.encode WordEncoding.encode
      (fun w (a, b) _ => 1 ≤ a.wCell ∧ a.newLen % a.wCell < w ∧ Fits w (b <<< (a.newLen % a.wCell)))
      (fun _ _ => 0) := by
  realize
  all_goals first
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) h.2.1))
    | exact Nat.one_shiftLeft _ ▸ Nat.pow_lt_pow_right Nat.one_lt_two h.2.1
    | omega

private theorem realizes_fastAdd1 (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (a, ctx) => do
        let t0 ← pure (a.oldLen % a.wCell)
        let slot ← if a.oldInfo.shortFlag = 1 then pure a.oldInfo.slot2 else pure a.oldInfo.slot1
        let old ← ops.rmwWord (ctx, ⟨slot, 1 <<< t0, 0⟩)
        let _ ← ops.allocBit ctx
        let _ ← ops.rmwBit (ctx, ⟨a.oldInfo.bitLen, 1, (old >>> t0) &&& 1⟩)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w (a, ctx) s => FastResizePre ops safe w (a, ctx) s ∧ a.newLen = a.oldLen + 1)
      (fun _ _ => 0) := by
  let wB : Wire (fun x : ((ResizeInfoArgs × Ctx) × ℕ) × Unit => (x.1.1.1, x.1.2)) :=
    (Wire.fst.comp (Wire.fst.comp Wire.fst)).prod (Wire.snd.comp Wire.fst)
  refine ((realizes_opMidOp Wire.fst Wire.snd wB (realizes_fastAdd1WordArg (σ := σ)) hr.rmwWord
    hr.allocBit (realizes_fastAdd1BitArg (σ := σ)) hr.rmwBit).congr fun (a, ctx) => by
      dsimp only [fastAdd1WordArgProg, fastAdd1BitArgProg]
      by_cases hsf : a.oldInfo.shortFlag = 1 <;> simp only [hsf, ↓reduceIte,
        pure_bind]).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _
    ⟨⟨K, sd, hw2, hwc, hf, hi0, _, maxTotal, F, opCost, Rep, e, hc, hrep, hv, hpk⟩, ha1⟩
  have hlt0 : a.oldLen % a.wCell < w :=
    (Nat.mod_lt _ (lt_of_lt_of_le (by decide) hw2)).trans_le hwc
  obtain ⟨r1, a2, r2⟩ := fastAdd1_safe hf ha1 hi0 hc hrep hv hpk
  simp only [fastAdd1WordArgProg, fastAdd1BitArgProg, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  by_cases hsf : a.oldInfo.shortFlag = 1 <;>
    simp only [hsf, ↓reduceIte, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure] at r1 a2 r2 ⊢ <;>
    exact ⟨⟨⟨le_trans (by decide) hw2, hlt0⟩, r1⟩, a2,
      ⟨⟨le_trans (by decide) (hw2.trans hwc), le_trans (by decide) hw2, hlt0⟩, r2⟩, trivial⟩

private theorem realizes_fastSub1 (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (a, ctx) => do
        let t1 ← pure (a.newLen % a.wCell)
        let slot ← if a.newInfo.shortFlag = 1 then pure a.newInfo.slot2 else pure a.newInfo.slot1
        let b ← ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)
        let _ ← ops.releaseBit ctx
        let _ ← ops.rmwWord (ctx, ⟨slot, 1 <<< t1, b <<< t1⟩)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w (a, ctx) s => FastResizePre ops safe w (a, ctx) s ∧
        a.newLen ≠ a.oldLen + 1 ∧ a.oldLen = a.newLen + 1)
      (fun _ _ => 0) := by
  let wW : Wire (fun x : ((ResizeInfoArgs × Ctx) × ℕ) × Unit => (x.1.1.1, x.1.2)) :=
    (Wire.fst.comp (Wire.fst.comp Wire.fst)).prod (Wire.snd.comp Wire.fst)
  refine ((realizes_opMidOp Wire.fst Wire.snd wW (realizes_fastSub1BitArg (σ := σ)) hr.rmwBit
    hr.releaseBit (realizes_fastSub1WordArg (σ := σ)) hr.rmwWord).congr fun (a, ctx) => by
      dsimp only [fastSub1BitArgProg, fastSub1WordArgProg]
      by_cases hsf : a.newInfo.shortFlag = 1 <;> simp only [hsf, ↓reduceIte,
        pure_bind]).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _
    ⟨⟨K, sd, hw2, hwc, hf, _, hi1, maxTotal, F, opCost, Rep, e, hc, hrep, hv, _⟩, ha1, hs1⟩
  have hlt1 : a.newLen % a.wCell < w :=
    (Nat.mod_lt _ (lt_of_lt_of_le (by decide) hw2)).trans_le hwc
  obtain ⟨r1, r2, hfb, r3⟩ := fastSub1_safe hw2 hwc hf ha1 hs1 hi1 hc hrep hv
  simp only [fastSub1BitArgProg, fastSub1WordArgProg, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  by_cases hsf : a.newInfo.shortFlag = 1 <;>
    simp only [hsf, ↓reduceIte, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure] at r3 ⊢ <;>
    exact ⟨⟨trivial, r1⟩, r2, ⟨⟨le_trans (by decide) hw2, hlt1, hfb⟩, r3⟩, trivial⟩

private theorem fastResizeFlagsProg_eq {ι : Type u} {σ : AddressSpaceSig ι} (a : ResizeInfoArgs) :
    fastResizeFlagsProg (σ := σ) a =
      pure (if a.newLen = a.oldLen + 1 then 1 else 0,
        if a.oldLen = a.newLen + 1 then 1 else 0) := by
  dsimp only [fastResizeFlagsProg]
  simp only [pure_bind]
  split_ifs <;> first | rfl | omega

private theorem realizes_fastResize (hr : ops.Realized safe) :
    Store.Realizes σ .exact (fastResizeProg ops) WordEncoding.encode WordEncoding.encode
      (FastResizePre ops safe) (fun _ _ => 0) := by
  let wAdd : Wire (fun x : (ResizeInfoArgs × Ctx) × (ℕ × ℕ) => x.2.1) :=
    Wire.fst.comp Wire.snd
  let wSub : Wire (fun x : (ResizeInfoArgs × Ctx) × (ℕ × ℕ) => x.2.2) :=
    Wire.snd.comp Wire.snd
  let hTail := storeBranchEqConst wSub 1
    (storeWire Wire.fst (realizes_fastSub1 hr))
    (storeWire Wire.fst (realizes_fastWordResize hr))
  refine ((storeBind₀ (storeWire Wire.fst (realizes_fastResizeFlags (σ := σ)))
    (storeBranchEqConst wAdd 1 (storeWire Wire.fst (realizes_fastAdd1 hr)) hTail)).congr
    fun (a, ctx) => by
      dsimp only [fastResizeProg, fastResizeFlagsProg]
      by_cases h1 : a.oldLen < a.newLen <;> by_cases h2 : a.newLen - a.oldLen = 1 <;>
        by_cases h3 : a.newLen < a.oldLen <;> by_cases h4 : a.oldLen - a.newLen = 1 <;>
        simp only [h1, h2, h3, h4, ↓reduceIte] <;> rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ hpre
  have ⟨K, sd, hw2, hwc, _⟩ := hpre
  rw [fastResizeFlagsProg_eq, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
  refine ⟨le_trans (by decide) (hw2.trans hwc),
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
  by_cases ha1 : a.newLen = a.oldLen + 1
  · simp only [ha1, ↓reduceIte]
    exact ⟨hpre, trivial⟩
  · simp only [ha1, ↓reduceIte, Nat.zero_ne_one]
    refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
    by_cases hs1 : a.oldLen = a.newLen + 1
    · simp only [hs1, ↓reduceIte]
      exact ⟨hpre, by omega, trivial⟩
    · simp only [hs1, ↓reduceIte, Nat.zero_ne_one]
      exact ⟨hpre, ha1, hs1⟩

private def fastFlagInProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ResizeInfoArgs → Store.Prog σ ℕ
  | a => fastFlagProg ⟨a.wCell, a.oldLen, a.newLen, a.oldInfo.scale, a.newInfo.scale,
      a.oldInfo.shortFlag, a.newInfo.shortFlag⟩

private theorem realizes_fastFlagIn :
    Store.Realizes σ .exact fastFlagInProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => 1 ≤ w ∧ 1 ≤ a.wCell) (fun _ _ => 0) := by
  have hff := realizes_fastFlag (σ := σ)
  realize

end StageRealize

/-- Zero-work exact-basis realization of `resizeFromInfoProg`. -/
theorem realizes_resizeFromInfo {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    (hr : ops.Realized safe) :
    Store.Realizes σ .exact (resizeFromInfoProg ops) WordEncoding.encode WordEncoding.encode
      (ResizeFromInfoPre ops safe) (fun _ _ => 0) := by
  refine ((storeBind₀ (storeWire Wire.fst (realizes_fastFlagIn (σ := σ)))
    (storeBranchEqConst Wire.snd 1 (storeWire Wire.fst (realizes_fastResize hr))
      (storeWire Wire.fst (realizes_slowResize hr)))).congr fun (a, ctx) => by
      dsimp only [resizeFromInfoProg, fastFlagInProg]
      rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ ⟨K, maxTotal, sd, F, opCost, Rep, e, hw2, hwc, hi0, hi1, hc, hrep, hv,
    hpk⟩
  refine ⟨⟨le_trans (by decide) (hw2.trans hwc), le_trans (by decide) hw2⟩,
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hw2.trans hwc))), ?_⟩
  have hff : fastFlagInProg (σ := σ) a =
      pure (isFastResize a.wCell sd a.oldLen a.newLen).toNat := by
    dsimp only [fastFlagInProg]
    rw [congrArg SwapInfo.scale hi0, congrArg SwapInfo.scale hi1,
      congrArg SwapInfo.shortFlag hi0, congrArg SwapInfo.shortFlag hi1]
    dsimp only [SwapInfo.ofSeed]
    exact fastFlagProg_eq sd a.oldLen a.newLen
  rw [hff, StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
  by_cases hf : isFastResize a.wCell sd a.oldLen a.newLen = true
  · simp only [hf, Bool.toNat_true, ↓reduceIte]
    exact ⟨K, sd, hw2, hwc, hf, hi0, hi1, maxTotal, F, opCost, Rep, e, hc, hrep, hv, hpk⟩
  · have hbf := Bool.eq_false_iff.mpr hf
    simp only [hbf, Bool.toNat_false, Nat.zero_ne_one, ↓reduceIte]
    exact ⟨K, sd, hw2, hwc, hi0, hi1, maxTotal, F, opCost, Rep, e, hc, hrep,
      by simpa only [resizeClient, hbf, Bool.false_eq_true, ↓reduceIte] using hv,
      by simpa only [resizeClient, hbf, Bool.false_eq_true, ↓reduceIte] using hpk⟩

private inductive TwoPort where
  | words
  | bits
  deriving DecidableEq

private def twoSig : AddressSpaceSig TwoPort := fun _ => .readWrite .full

private def twoRmw (q : TwoPort) : ℕ × RmwOpArgs → Store.Prog twoSig ℕ
  | x => do
    let old ← Store.read q x.2.idx
    let _ ← Store.write q rfl x.2.idx (old ^^^ ((old ^^^ x.2.val) &&& x.2.mask))
    pure old

private def twoOps : SplitOps twoSig ℕ where
  rmwWord := twoRmw .words
  rmwBit := twoRmw .bits
  allocWord _ := do
    let _ ← Store.grow .words rfl
    pure ()
  releaseWord _ := Store.shrink .words rfl
  allocBit _ := do
    let _ ← Store.grow .bits rfl
    pure ()
  releaseBit _ := Store.shrink .bits rfl

private def twoSafe : SplitOps.Safe TwoPort ℕ where
  rmwWord w x s :=
    x.1 = (s .words).width ∧ (s .words).width ≤ w ∧ x.2.mask < 2 ^ w ∧ x.2.val < 2 ^ w
  rmwBit w x s :=
    x.1 = (s .words).width ∧ (s .bits).width ≤ w ∧ x.2.mask < 2 ^ w ∧ x.2.val < 2 ^ w
  allocWord _ c s := c = (s .words).width
  releaseWord _ c s := c = (s .words).width
  allocBit _ c s := c = (s .words).width
  releaseBit _ c s := c = (s .words).width

private def TwoRep {wCell : ℕ} (e : SplitTape.State wCell) (s : AddressSpaceStore TwoPort) : Prop :=
  s .words = e.store .words ∧ s .bits = e.store .bits

private def twoFp : StoreFootprint TwoPort where
  bits _ := Set.univ
  resize := {.words, .bits}

private def twoOpCost {wCell : ℕ} (_ : SplitTape.State wCell) : SplitOp → ℕ
  | .rmwWord _ _ _ | .rmwBit _ _ _ => 2
  | .allocWord | .releaseWord | .allocBit | .releaseBit => 1
  | .lenWord | .lenBit => 0

private theorem two_modifies {s : AddressSpaceStore TwoPort} {q : TwoPort} {t' : AddressSpace}
    (hs : s.Bounded) (hw : t'.width = (s q).width) (hb : t'.Bounded) :
    ModifiesStore twoFp s (Function.update s q t') where
  width_eq t := by
    by_cases ht : t = q
    · subst ht
      rw [Function.update_self, hw]
    · rw [Function.update_of_ne ht]
  frontier_eq _ ht := by
    cases ‹TwoPort› <;> exact absurd (by simp only [twoFp, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true]) ht
  bounded _ t := by
    by_cases ht : t = q
    · subst ht
      rw [Function.update_self]
      exact hb
    · rw [Function.update_of_ne ht]
      exact hs t
  bit_eq _ _ h := absurd trivial h

private theorem two_rep_update {wCell : ℕ} {e e' : SplitTape.State wCell}
    {s : AddressSpaceStore TwoPort} (q : TwoPort) {t' : AddressSpace}
    (hrep : TwoRep e s)
    (hw : q = .words → t' = e'.store .words ∧ e'.store .bits = e.store .bits)
    (hb : q = .bits → e'.store .words = e.store .words ∧ t' = e'.store .bits) :
    TwoRep e' (Function.update s q t') := by
  cases q with
  | words =>
    obtain ⟨h1, h2⟩ := hw rfl
    exact ⟨by rw [Function.update_self, h1], by rw [Function.update_of_ne (by decide), hrep.2, h2]⟩
  | bits =>
    obtain ⟨h1, h2⟩ := hb rfl
    exact ⟨by rw [Function.update_of_ne (by decide), hrep.1, h1], by rw [Function.update_self, h2]⟩

private theorem two_bounded {wCell : ℕ} {e : SplitTape.State wCell}
    {s : AddressSpaceStore TwoPort} (hrep : TwoRep e s) : s.Bounded :=
  fun | .words => hrep.1 ▸ e.bounded .words | .bits => hrep.2 ▸ e.bounded .bits

private theorem two_rmw_ok {w wCell k : ℕ} (q : TwoPort) (hk : k ≤ w)
    {e : SplitTape.State wCell} {s : AddressSpaceStore TwoPort} {i m v : ℕ}
    (hrep : TwoRep e s) (hwq : (s q).width = k) (hi : i < (s q).frontier)
    (hm : m < 2 ^ k) (hv : v < 2 ^ k) :
    (k ≤ w ∧ m < 2 ^ w ∧ v < 2 ^ w) ∧
      Store.StoreTriple (σ := twoSig) w s (twoRmw q (wCell, ⟨i, m, v⟩)) 2 twoFp fun r s' =>
        r = (s q).mem i ∧
          s' = Function.update s q
            { (s q) with mem := Function.update (s q).mem i (maskUpdate ((s q).mem i) m v) } := by
  have hs := two_bounded hrep
  have hmem : (s q).mem i < 2 ^ k := hwq ▸ (hs q).mem_fits i
  have hnv : Fits (s q).width (maskUpdate ((s q).mem i) m v) :=
    hwq ▸ maskUpdate_lt_two_pow v hmem hm
  let t := s q
  have hw_eq : t.write? i (maskUpdate (t.mem i) m v) =
      some { t with mem := Function.update t.mem i (maskUpdate (t.mem i) m v) } :=
    Cslib.WordRAM.AddressSpace.write?_eq_some.mpr ⟨hi, hnv, rfl⟩
  have hgd : ((s q).write? i (maskUpdate (t.mem i) m v)).getD (s q) =
      { t with mem := Function.update t.mem i (maskUpdate (t.mem i) m v) } := by
    rw [hw_eq, Option.getD_some]
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  refine ⟨⟨hk, hm.trans_le hpow, hv.trans_le hpow⟩, Store.storeTriple_iff.mpr
    ⟨⟨⟨hi, hmem.trans_le hpow⟩, ⟨hi, hnv⟩, trivial⟩, le_rfl, ?_, rfl, ?_⟩⟩
  · change ModifiesStore twoFp s
      (Function.update s q (((s q).write? i (maskUpdate (t.mem i) m v)).getD (s q)))
    rw [hgd]
    exact two_modifies hs rfl ((hs q).write? hw_eq)
  · change Function.update s q (((s q).write? i (maskUpdate (t.mem i) m v)).getD (s q)) = _
    rw [hgd]

private theorem two_grow_ok {w wCell : ℕ} (q : TwoPort) {e e' : SplitTape.State wCell}
    {s : AddressSpaceStore TwoPort} {t' : AddressSpace} (hrep : TwoRep e s)
    (hfr : (s q).frontier + 1 < 2 ^ w) (hb : ((s q).push? 0).getD (s q) = t')
    (hrep' : TwoRep e' (Function.update s q t')) (hbt : t'.Bounded) :
    wCell = (s .words).width ∧
      Store.StoreTriple (σ := twoSig) w s
        (do
          let _ ← Store.grow q rfl
          pure ()) 1 twoFp
        fun _ s' => TwoRep e' s' := by
  refine ⟨(congrArg Cslib.WordRAM.AddressSpace.width hrep.1).trans e.words_width |>.symm,
    Store.storeTriple_iff.mpr ⟨⟨hfr, trivial⟩, le_rfl, ?_, ?_⟩⟩
  · change ModifiesStore twoFp s (Function.update s q (((s q).push? 0).getD (s q)))
    rw [hb]
    exact two_modifies (two_bounded hrep)
      ((congrArg Cslib.WordRAM.AddressSpace.width hb.symm).trans
        (by rw [Cslib.WordRAM.AddressSpace.push_zero_getD])) hbt
  · change TwoRep e' (Function.update s q (((s q).push? 0).getD (s q)))
    rw [hb]
    exact hrep'

private theorem two_shrink_ok {w wCell : ℕ} (q : TwoPort) {e e' : SplitTape.State wCell}
    {s : AddressSpaceStore TwoPort} {t' : AddressSpace} (hrep : TwoRep e s)
    (hfr : 1 ≤ (s q).frontier) (hb : (s q).pop?.getD (s q) = t')
    (hw : t'.width = (s q).width) (hrep' : TwoRep e' (Function.update s q t')) (hbt : t'.Bounded) :
    wCell = (s .words).width ∧
      Store.StoreTriple (σ := twoSig) w s (Store.shrink q rfl) 1 twoFp
        fun _ s' => TwoRep e' s' := by
  refine ⟨(congrArg Cslib.WordRAM.AddressSpace.width hrep.1).trans e.words_width |>.symm,
    Store.storeTriple_iff.mpr ⟨⟨hfr, trivial⟩, le_rfl, ?_, ?_⟩⟩
  · change ModifiesStore twoFp s (Function.update s q ((s q).pop?.getD (s q)))
    rw [hb]
    exact two_modifies (two_bounded hrep) hw hbt
  · change TwoRep e' (Function.update s q ((s q).pop?.getD (s q)))
    rw [hb]
    exact hrep'

private theorem two_rmwWord_ok {w wCell : ℕ} (hwc : wCell ≤ w) {e : SplitTape.State wCell}
    {s : AddressSpaceStore TwoPort} {i m v : ℕ} (hrep : TwoRep e s)
    (h : SplitTape.valid wCell e (.rmwWord i m v)) :
    twoSafe.rmwWord w (wCell, ⟨i, m, v⟩) s ∧
      Store.StoreTriple (σ := twoSig) w s (twoRmw .words (wCell, ⟨i, m, v⟩)) 2 twoFp
        fun r s' =>
          r = (SplitTape.step wCell e (.rmwWord i m v)).2 ∧
            TwoRep (SplitTape.step wCell e (.rmwWord i m v)).1 s' := by
  have hww : (s .words).width = wCell :=
    (congrArg Cslib.WordRAM.AddressSpace.width hrep.1).trans e.words_width
  obtain ⟨hsf, ht⟩ := two_rmw_ok .words hwc hrep hww
    ((congrArg (fun t => i < t.frontier) hrep.1).mpr h.1) h.2.1 h.2.2
  have hm_eq : m &&& (2 ^ wCell - 1) = m := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h.2.1]
  refine ⟨⟨hww.symm, hww ▸ hsf.1, hsf.2⟩,
    ht.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans (congrArg (fun t => t.mem i) hrep.1), ?_⟩⟩
  refine hs'.symm ▸ two_rep_update .words hrep (fun _ => ⟨?_, rfl⟩) (fun h => absurd h (by decide))
  rw [hrep.1, SplitTape.step_rmwWord_words e m v h.1]
  exact Cslib.WordRAM.AddressSpace.ext e.words_width rfl (by rw [hm_eq])

private theorem two_rmwBit_ok {w wCell : ℕ} (hw1 : 1 ≤ wCell) (hwc : wCell ≤ w)
    {e : SplitTape.State wCell} {s : AddressSpaceStore TwoPort} {p m v : ℕ} (hrep : TwoRep e s)
    (h : SplitTape.valid wCell e (.rmwBit p m v)) :
    twoSafe.rmwBit w (wCell, ⟨p, m, v⟩) s ∧
      Store.StoreTriple (σ := twoSig) w s (twoRmw .bits (wCell, ⟨p, m, v⟩)) 2 twoFp fun r s' =>
        r = (SplitTape.step wCell e (.rmwBit p m v)).2 ∧
          TwoRep (SplitTape.step wCell e (.rmwBit p m v)).1 s' := by
  have hww : (s .words).width = wCell :=
    (congrArg Cslib.WordRAM.AddressSpace.width hrep.1).trans e.words_width
  have hwb : (s .bits).width = 1 :=
    (congrArg Cslib.WordRAM.AddressSpace.width hrep.2).trans e.bits_width
  obtain ⟨hsf, ht⟩ := two_rmw_ok .bits (hw1.trans hwc) hrep hwb
    ((congrArg (fun t => p < t.frontier) hrep.2).mpr h.1) h.2.1 h.2.2
  have hm_eq : m &&& 1 = m := by
    rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h.2.1]
  refine ⟨⟨hww.symm, hwb ▸ hsf.1, hsf.2⟩,
    ht.mono le_rfl (fun _ => Set.Subset.rfl) Set.Subset.rfl
    fun r s' _ ⟨hr, hs'⟩ => ⟨hr.trans (congrArg (fun t => t.mem p) hrep.2), ?_⟩⟩
  refine hs'.symm ▸ two_rep_update .bits hrep (fun h => absurd h (by decide)) (fun _ => ⟨rfl, ?_⟩)
  rw [hrep.2, SplitTape.step_rmwBit_bits e m v h.1]
  exact Cslib.WordRAM.AddressSpace.ext e.bits_width rfl (by rw [hm_eq])

private theorem twoOps_contract {w wCell maxTotal : ℕ}
    (hw1 : 1 ≤ wCell) (hwc : wCell ≤ w) (hmax : maxTotal < 2 ^ w) :
    twoOps.Contract twoSafe w wCell wCell maxTotal twoFp twoOpCost TwoRep where
  rmwWord_ok _ _ _ _ _ hrep h := two_rmwWord_ok hwc hrep h
  rmwBit_ok _ _ _ _ _ hrep h := two_rmwBit_ok hw1 hwc hrep h
  allocWord_ok e s hrep htot := by
    have hle : e.wordLen ≤ wCell * e.wordLen := Nat.le_mul_of_pos_left _ hw1
    dsimp only [SplitTape.State.totalBits, SplitTape.State.wordLen] at htot hle
    have hst : ((s .words).push? 0).getD (s .words) =
        (SplitTape.step wCell e .allocWord).1.store .words := by
      rw [hrep.1, Cslib.WordRAM.AddressSpace.push_zero_getD, e.words_width,
        Function.update_eq_self_iff.mpr ((e.bounded .words).zero_above le_rfl).symm,
        SplitTape.step_allocWord_words]
    exact two_grow_ok .words hrep (by
        rw [hrep.1]
        omega) hst
      (two_rep_update .words hrep (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)))
      (hst ▸ (SplitTape.step wCell e .allocWord).1.bounded .words)
  releaseWord_ok e s hrep hv := by
    have hst : (s .words).pop?.getD (s .words) =
        (SplitTape.step wCell e .releaseWord).1.store .words := by
      rw [hrep.1, Cslib.WordRAM.AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
        SplitTape.step_releaseWord_words e hv]
      exact Cslib.WordRAM.AddressSpace.ext e.words_width rfl rfl
    exact two_shrink_ok .words hrep (hrep.1 ▸ (hv : 1 ≤ (e.store .words).frontier)) hst
      (by rw [SplitTape.step_releaseWord_words e hv, hrep.1, e.words_width])
      (two_rep_update .words hrep (fun _ => ⟨rfl, rfl⟩) (fun h => absurd h (by decide)))
      (hst ▸ (SplitTape.step wCell e .releaseWord).1.bounded .words)
  allocBit_ok e s hrep hv htot := by
    dsimp only [SplitTape.State.totalBits, SplitTape.State.bitLen] at htot
    have hst : ((s .bits).push? 0).getD (s .bits) =
        (SplitTape.step wCell e .allocBit).1.store .bits := by
      rw [hrep.2, Cslib.WordRAM.AddressSpace.push_zero_getD, e.bits_width,
        Function.update_eq_self_iff.mpr ((e.bounded .bits).zero_above le_rfl).symm,
        (SplitTape.step_allocBit_tapes e hv).2]
    exact two_grow_ok .bits hrep (by
        rw [hrep.2]
        omega) hst
      (two_rep_update .bits hrep (fun h => absurd h (by decide))
        (fun _ => ⟨(SplitTape.step_allocBit_tapes e hv).1, rfl⟩))
      (hst ▸ (SplitTape.step wCell e .allocBit).1.bounded .bits)
  releaseBit_ok e s hrep hv := by
    have hst : (s .bits).pop?.getD (s .bits) =
        (SplitTape.step wCell e .releaseBit).1.store .bits := by
      rw [hrep.2, Cslib.WordRAM.AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
        SplitTape.step_releaseBit_bits e hv]
      exact Cslib.WordRAM.AddressSpace.ext e.bits_width rfl rfl
    exact two_shrink_ok .bits hrep (hrep.2 ▸ (hv : 1 ≤ (e.store .bits).frontier)) hst
      (by rw [SplitTape.step_releaseBit_bits e hv, hrep.2, e.bits_width])
      (two_rep_update .bits hrep (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩))
      (hst ▸ (SplitTape.step wCell e .releaseBit).1.bounded .bits)

private theorem twoRmw_realized (q : TwoPort) :
    Store.Realizes twoSig .exact (twoRmw q) WordEncoding.encode WordEncoding.encode
      (fun w x s => (s q).width ≤ w ∧ x.2.mask < 2 ^ w ∧ x.2.val < 2 ^ w) (fun _ _ => 0) := by
  change Store.Realizes twoSig .exact (fun x : ℕ × RmwOpArgs => do
      let old ← Store.read q x.2.idx
      let _ ← Store.write q rfl x.2.idx (old ^^^ ((old ^^^ x.2.val) &&& x.2.mask))
      pure old)
    WordEncoding.encode WordEncoding.encode _ _
  realize
  all_goals
    rcases d with ⟨c, a⟩
    have hold : (s q).mem a.idx < 2 ^ w :=
      ((hmem q).mem_fits a.idx).trans_le (Nat.pow_le_pow_right (by decide) h.1)
    first
      | exact Nat.xor_lt_two_pow hold (Nat.and_lt_two_pow _ h.2.1)
      | exact Nat.xor_lt_two_pow hold h.2.2

private theorem twoOps_realized : twoOps.Realized twoSafe :=
  ⟨(twoRmw_realized .words).consequence_valid fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2⟩,
    (twoRmw_realized .bits).consequence_valid fun _ _ _ _ _ _ h => ⟨h.2.1, h.2.2⟩,
    by
      dsimp only [twoOps]
      realize,
    by
      dsimp only [twoOps]
      realize,
    by
      dsimp only [twoOps]
      realize,
    by
      dsimp only [twoOps]
      realize,
    fun _ _ _ _ => Nat.le_succ _,
    fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl⟩

/-- Non-vacuity witness instantiating `SplitOps.Contract`, `SplitOps.Realized`,
`ResizeFromInfoPre`, `resizeFromInfoProg_storeTriple`, and `realizes_resizeFromInfo` at
`w = 4, wCell = 4, M = 5 -> 6`. -/
private example :
    let sd : Seed 4 0 := default
    let e := SplitTape.State.ofFlatBits 4 1 1 (by decide) (fun _ => false)
    let s0 : AddressSpaceStore TwoPort := fun
      | .words => e.store .words
      | .bits => e.store .bits
    let a : ResizeInfoArgs := ⟨4, 5, 6, SwapInfo.ofSeed 4 sd 5, SwapInfo.ofSeed 4 sd 6⟩
    twoOps.Contract twoSafe 4 4 4 6 twoFp twoOpCost TwoRep ∧
      twoOps.Realized twoSafe ∧
      ResizeFromInfoPre twoOps twoSafe 4 (a, 4) s0 ∧
      (Store.StoreTriple (σ := twoSig) 4 s0 (resizeFromInfoProg twoOps (a, 4))
        ((SplitTape.spec 4).totalCost twoOpCost e
          ((SplitTape.spec 4).clientHistory e (resizeClient 4 sd 5 6)))
        twoFp fun _ s' =>
          TwoRep ((SplitTape.spec 4).clientState e (resizeClient 4 sd 5 6)) s') ∧
      ∃ n C emit,
        Store.Realizes.Spec twoSig .exact (resizeFromInfoProg twoOps)
          WordEncoding.encode WordEncoding.encode (ResizeFromInfoPre twoOps twoSafe)
          (fun _ _ => 0) n C emit := by
  intro sd e s0 a
  let e1 := (SplitTape.step 4 e (.rmwWord 0 (1 <<< (5 % 4)) 0)).1
  have h1 : SplitTape.valid 4 e1 .allocBit := show 1 + 1 < 2 * 4 by decide
  let e2 := (SplitTape.step 4 e1 .allocBit).1
  have h1b : e2.bitLen = 2 :=
    congrArg Cslib.WordRAM.AddressSpace.frontier (SplitTape.step_allocBit_tapes e1 h1).2
  let p : SplitTape.Prog Unit := do
    let old ← SplitTape.call (.rmwWord 0 (1 <<< (5 % 4)) 0)
    SplitTape.call .allocBit
    let _ ← SplitTape.call (.rmwBit 1 1 ((old >>> (5 % 4)) &&& 1))
    pure ()
  have hrc : resizeClient 4 sd 5 6 = p := rfl
  have hv : (SplitTape.spec 4).ValidHistory e
      ((SplitTape.spec 4).clientHistory e (resizeClient 4 sd 5 6)) := by
    rw [hrc]
    simp only [p, client_simps]
    exact ⟨⟨⟨Nat.zero_lt_one, by decide, by decide⟩, trivial⟩, ⟨h1, trivial⟩,
      ⟨⟨h1b ▸ (by decide : 1 < 2), by decide,
        Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 1 < 2 ^ 1)⟩, trivial⟩,
      trivial⟩
  have hpk : SplitTape.peakBits 4 (resizeClient 4 sd 5 6) e ≤ 6 := by
    rw [hrc]
    dsimp only [p]
    rw [SplitTape.peakBits_bind, SplitTape.peakBits_call, SplitTape.peakBits_bind,
      SplitTape.peakBits_call, SplitTape.peakBits_bind, SplitTape.peakBits_call]
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn]
    have hpure : ∀ s', SplitTape.peakBits 4 (pure ()) s' = s'.totalBits := fun _ => rfl
    rw [hpure, step_rmwBit_totalBits, step_allocBit_totalBits _ h1, step_rmwWord_totalBits,
      show e.totalBits = 5 by decide]
    decide
  have hc := twoOps_contract (by decide : 1 ≤ 4) le_rfl (by decide : 6 < 2 ^ 4)
  have htr := resizeFromInfoProg_storeTriple (ctx := 4) (a := a) (by decide) le_rfl rfl rfl
    hc (⟨rfl, rfl⟩ : TwoRep e s0) hv hpk
  obtain ⟨n, C, emit, hspec⟩ := realizes_resizeFromInfo twoOps_realized
  exact ⟨hc, twoOps_realized, htr.1, htr.2, n, C, emit, hspec⟩

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
