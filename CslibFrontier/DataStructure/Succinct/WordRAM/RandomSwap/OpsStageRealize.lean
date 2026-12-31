/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsResize
import CslibFrontier.Tactic.RealizeStore
import Mathlib.Tactic.FinCases

/-!
# Stage Realizations for `unswapProg`, `resizeTapesProg`, and `reswapProg`

Internal implementation module proving zero-work exact-basis `Store.Realizes` certificates for
`unswapProg`, `resizeTapesProg`, and `reswapProg` (#5349), corresponding to
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). All definitions and results are original formalization infrastructure.

## Main definitions and results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SplitOps.Realized`: zero-work realization
  and positive store-cost witnesses for a `SplitOps` implementation.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.HasRmwSim`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.HasFullSim`: existentially quantified
  simulation witnesses for split-tape stages.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.UnswapPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ResizeTapesPre`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ReswapPre`: preconditions for the stage
  realizations.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_unswap`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_resizeTapes`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizes_reswap`: zero-work exact-basis
  realizations of `unswapProg`, `resizeTapesProg`, and `reswapProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpaceSig AddressSpaceStore)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store
  (lowMaskProg post_of_storeTriple satSubProg satSubProg_eq storeBind₀ storeBranchEqConst
    storeCallWith storePureUnit storeWire)
open Cslib.DataStructure.Succinct (SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap (Seed isShort unswap resizeTapes reswap)

universe u

namespace SplitOps

/-- Zero-work realization and positive store-cost witnesses for a `SplitOps` implementation. -/
structure Realized {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} [WordEncoding Ctx] (ops : SplitOps σ Ctx) (safe : Safe ι Ctx) : Prop where
  /-- Zero-work realization of `rmwWord`. -/
  rmwWord : Store.Realizes σ .exact ops.rmwWord WordEncoding.encode WordEncoding.encode
    safe.rmwWord (fun _ _ => 0)
  /-- Zero-work realization of `rmwBit`. -/
  rmwBit : Store.Realizes σ .exact ops.rmwBit WordEncoding.encode WordEncoding.encode
    safe.rmwBit (fun _ _ => 0)
  /-- Zero-work realization of `allocWord`. -/
  allocWord : Store.Realizes σ .exact ops.allocWord WordEncoding.encode WordEncoding.encode
    safe.allocWord (fun _ _ => 0)
  /-- Zero-work realization of `releaseWord`. -/
  releaseWord : Store.Realizes σ .exact ops.releaseWord WordEncoding.encode WordEncoding.encode
    safe.releaseWord (fun _ _ => 0)
  /-- Zero-work realization of `allocBit`. -/
  allocBit : Store.Realizes σ .exact ops.allocBit WordEncoding.encode WordEncoding.encode
    safe.allocBit (fun _ _ => 0)
  /-- Zero-work realization of `releaseBit`. -/
  releaseBit : Store.Realizes σ .exact ops.releaseBit WordEncoding.encode WordEncoding.encode
    safe.releaseBit (fun _ _ => 0)
  /-- Positive store cost on safe `rmwBit` calls. -/
  rmwBit_cost : ∀ w x s, safe.rmwBit w x s → 1 ≤ Store.cost (ops.rmwBit x) s
  /-- Positive store cost on safe `allocWord` calls. -/
  allocWord_cost : ∀ w x s, safe.allocWord w x s → 1 ≤ Store.cost (ops.allocWord x) s
  /-- Positive store cost on safe `releaseWord` calls. -/
  releaseWord_cost : ∀ w x s, safe.releaseWord w x s → 1 ≤ Store.cost (ops.releaseWord x) s
  /-- Positive store cost on safe `allocBit` calls. -/
  allocBit_cost : ∀ w x s, safe.allocBit w x s → 1 ≤ Store.cost (ops.allocBit x) s
  /-- Positive store cost on safe `releaseBit` calls. -/
  releaseBit_cost : ∀ w x s, safe.releaseBit w x s → 1 ≤ Store.cost (ops.releaseBit x) s

end SplitOps

/-- Witness of non-resizing `SplitTape` simulation. -/
@[expose] def HasRmwSim {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx α : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w wCell : ℕ) (ctx : Ctx) (p : SplitTape.Prog α) (s : AddressSpaceStore ι) : Prop :=
  ∃ (F : StoreFootprint ι) (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) (e : SplitTape.State wCell),
    ops.RmwContract safe w wCell ctx F opCost Rep ∧ Rep e s ∧
      (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p)

/-- Witness of full resizing `SplitTape` simulation. -/
@[expose] def HasFullSim {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx α : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w wCell : ℕ) (ctx : Ctx) (p : SplitTape.Prog α) (s : AddressSpaceStore ι) : Prop :=
  ∃ (maxTotal : ℕ) (F : StoreFootprint ι) (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) (e : SplitTape.State wCell),
    ops.Contract safe w wCell ctx maxTotal F opCost Rep ∧ Rep e s ∧
      (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e p) ∧
      SplitTape.peakBits wCell p e ≤ maxTotal

/-- Precondition for `realizes_unswap`. -/
@[expose] def UnswapPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : SwapStageArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (K : ℕ) (sd : Seed x.1.wCell K),
    1 ≤ x.1.wCell ∧ x.1.wCell ≤ w ∧ x.1.info = SwapInfo.ofSeed x.1.wCell sd x.1.bitLen ∧
      HasRmwSim ops safe w x.1.wCell x.2 (unswap x.1.wCell sd x.1.bitLen) s

/-- Precondition for `realizes_resizeTapes`. -/
@[expose] def ResizeTapesPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : TapeLensArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ wCell : ℕ, HasFullSim ops safe w wCell x.2 (resizeTapes x.1.lw0 x.1.lb0 x.1.lw1 x.1.lb1) s

/-- Precondition for `realizes_reswap`. -/
@[expose] def ReswapPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx) :
    ℕ → (SwapStageArgs × (ℕ × ℕ)) × Ctx → AddressSpaceStore ι → Prop
  | w, ((a, buf), ctx), s =>
    ∃ (K : ℕ) (sd : Seed a.wCell K),
      1 ≤ a.wCell ∧ a.wCell ≤ w ∧
        a.info = SwapInfo.ofSeed a.wCell sd a.bitLen ∧
        HasRmwSim ops safe w a.wCell ctx (reswap a.wCell sd a.bitLen ⟨buf.1, buf.2⟩) s

section StageRealize

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type} [WordEncoding Ctx]
  {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}

private theorem stageShortInfo {w : ℕ} {a : SwapStageArgs} {K : ℕ} {sd : Seed a.wCell K}
    (hw1 : 1 ≤ a.wCell) (hwc : a.wCell ≤ w) (hinfo : a.info = SwapInfo.ofSeed a.wCell sd a.bitLen) :
    (a.wCell ≠ 0 ∧ a.bitLen % a.wCell ≤ w ∧ 0 + a.bitLen % a.wCell ≤ 2 ^ w ∧
      0 + a.wCell ≤ 2 ^ w ∧ a.wCell + a.bitLen % a.wCell ≤ 2 ^ w) ∧
      ((a.info.shortFlag = 1 → isShort a.wCell sd a.bitLen = true) ∧
        (a.info.shortFlag ≠ 1 → isShort a.wCell sd a.bitLen = false)) := by
  have hwc0 : a.wCell ≠ 0 := by omega
  have hmod : a.bitLen % a.wCell ≤ w := (Nat.mod_lt _ (by omega)).le.trans hwc
  exact ⟨⟨hwc0, hmod, (Nat.zero_add _).le.trans (hmod.trans Nat.lt_two_pow_self.le),
      (Nat.zero_add _).le.trans (hwc.trans Nat.lt_two_pow_self.le),
      (Nat.add_le_add hwc hmod).trans (Nat.two_mul w ▸ Nat.mul_le_pow (a := 2) (by decide) w)⟩,
    fun h => (swapInfo_short_iff hinfo).mp h,
    fun h => Bool.eq_false_iff.mpr fun ht => h ((swapInfo_short_iff hinfo).mpr ht)⟩

private def wSwapShort : Wire (fun a : SwapStageArgs => a.info.shortFlag) :=
  { ix := fun _ => ⟨5, by decide⟩, encode_eq := fun _ i => by
      fin_cases i
      rfl }

private def unswapLoProg {ι : Type u} {σ : AddressSpaceSig ι} : SwapStageArgs → Store.Prog σ ℕ
  | a => do
    let T ← pure (a.bitLen % a.wCell)
    lowMaskProg T

private theorem realizes_unswapLo :
    Store.Realizes σ .exact unswapLoProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => a.wCell ≠ 0 ∧ a.bitLen % a.wCell ≤ w) (fun _ _ => 0) := by
  have hlm := Store.Realizes.lowMask (σ := σ)
  realize

private def unswapT0ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    SwapStageArgs → Store.Prog σ RmwBitsArgs
  | a => pure ⟨0, a.wCell, 0, 0⟩

private theorem realizes_unswapT0Arg :
    Store.Realizes σ .exact unswapT0ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def unswapT1ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    SwapStageArgs → Store.Prog σ RmwBitsArgs
  | a => pure ⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩

private theorem realizes_unswapT1Arg :
    Store.Realizes σ .exact unswapT1ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ a _ => a.wCell ≠ 0) (fun _ _ => 0) := by
  realize

private def unswapFArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    SwapStageArgs → Store.Prog σ RmwBitsArgs
  | a => pure ⟨0, a.bitLen % a.wCell, 0, 0⟩

private theorem realizes_unswapFArg :
    Store.Realizes σ .exact unswapFArgProg WordEncoding.encode WordEncoding.encode
      (fun _ a _ => a.wCell ≠ 0) (fun _ _ => 0) := by
  realize

private def stageFullLoMaskProg {ι : Type u} {σ : AddressSpaceSig ι} :
    SwapStageArgs → Store.Prog σ (ℕ × ℕ)
  | a => do
    let T ← pure (a.bitLen % a.wCell)
    let loMask ← lowMaskProg T
    let full ← lowMaskProg a.wCell
    pure (loMask, full)

private theorem realizes_stageFullLoMask :
    Store.Realizes σ .exact stageFullLoMaskProg WordEncoding.encode WordEncoding.encode
      (fun w a _ => a.wCell ≠ 0 ∧ a.bitLen % a.wCell ≤ w ∧ a.wCell ≤ w) (fun _ _ => 0) := by
  have hlm := Store.Realizes.lowMask (σ := σ)
  realize

private def slot1ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (SwapStageArgs × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((a, m), v) => pure ⟨a.info.slot1, m, v⟩

private theorem realizes_slot1Arg :
    Store.Realizes σ .exact slot1ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def slot2ArgProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (SwapStageArgs × ℕ) × ℕ → Store.Prog σ RmwOpArgs
  | ((a, m), v) => pure ⟨a.info.slot2, m, v⟩

private theorem realizes_slot2Arg :
    Store.Realizes σ .exact slot2ArgProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def unswapOutTProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (ℕ × ℕ) × ℕ → Store.Prog σ (ℕ × ℕ)
  | ((loMask, w0), old2) => pure (w0, old2 &&& loMask)

private theorem realizes_unswapOutT :
    Store.Realizes σ .exact unswapOutTProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def unswapOutFProg {ι : Type u} {σ : AddressSpaceSig ι} :
    ℕ × ℕ → Store.Prog σ (ℕ × ℕ)
  | (loMask, old1) => pure (old1 &&& loMask, 0)

private theorem realizes_unswapOutF :
    Store.Realizes σ .exact unswapOutFProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

omit [WordEncoding Ctx] in
private theorem unswapTrue_pre {w : ℕ} {a : SwapStageArgs} {ctx : Ctx} {s : AddressSpaceStore ι}
    (hv0 : UnswapPre ops safe w (a, ctx) s ∧ a.info.shortFlag = 1) :
    let b0 := (Store.spec σ 0).clientResult s (rmwBitsProg ops.rmwBit (⟨0, a.wCell, 0, 0⟩, ctx))
    let s1 := (Store.spec σ 0).clientState s (rmwBitsProg ops.rmwBit (⟨0, a.wCell, 0, 0⟩, ctx))
    let b1 := (Store.spec σ 0).clientResult s1
      (rmwBitsProg ops.rmwBit (⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩, ctx))
    let s2 := (Store.spec σ 0).clientState s1
      (rmwBitsProg ops.rmwBit (⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩, ctx))
    (a.wCell ≠ 0 ∧ a.bitLen % a.wCell ≤ w ∧ a.wCell ≤ w) ∧
      RmwBitsPre ops.rmwBit safe.rmwBit w (⟨0, a.wCell, 0, 0⟩, ctx) s ∧
      RmwBitsPre ops.rmwBit safe.rmwBit w (⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩, ctx) s1 ∧
      safe.rmwWord w (ctx, ⟨a.info.slot1, 2 ^ a.wCell - 1, b0⟩) s2 ∧
      safe.rmwWord w (ctx, ⟨a.info.slot2, 2 ^ (a.bitLen % a.wCell) - 1, b1⟩)
        ((Store.spec σ 0).clientState s2
          (ops.rmwWord (ctx, ⟨a.info.slot1, 2 ^ a.wCell - 1, b0⟩))) := by
  rcases hv0 with ⟨⟨K, sd, hw1, hwc, hinfo, F, opCost, Rep, e, hc, hrep, hv⟩, hsf⟩
  obtain ⟨⟨hwc0, hmod, -, hbd1, hbd2⟩, hshort⟩ := stageShortInfo hw1 hwc hinfo
  dsimp only [unswap] at hv
  rw [ite_eq_left (hshort.1 hsf)] at hv
  simp only [client_simps] at hv
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
  have hst1 := post_of_storeTriple
    (rmwBitsProg_storeTriple (a := ⟨0, a.wCell, 0, 0⟩)
      (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hrep hv1)
  have hst2 := post_of_storeTriple
    (rmwBitsProg_storeTriple (a := ⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩)
      (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hst1.2 hv2)
  have hr1 := hc.rmwWord_ok _ _ _ _ _ hst2.2 (hst1.1 ▸ hv3.1)
  have hst3 := post_of_storeTriple hr1.2
  have hv41 := hv4.1
  rw [← hst1.1, ← hst2.1] at hv41
  have hr2 := hc.rmwWord_ok _ _ _ _ _ hst3.2 hv41
  have hs1 : a.info.slot1 = sd.slot1 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot1 hinfo).trans rfl
  have hs2 : a.info.slot2 = sd.slot2 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot2 hinfo).trans rfl
  rw [← hs1] at hr1 hr2
  rw [← hs2] at hr2
  exact ⟨⟨hwc0, hmod, hwc⟩,
    ⟨a.wCell, F, opCost, Rep, e, hw1.trans hwc, hwc, hbd1, hc.rmwBit_ok, hrep, hv1⟩,
    ⟨a.wCell, F, opCost, Rep, _, hw1.trans hwc, hmod, hbd2, hc.rmwBit_ok, hst1.2, hv2⟩,
    hr1.1, hr2.1⟩

private theorem realizes_unswapTrue (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (a, ctx) => do
        let T ← pure (a.bitLen % a.wCell)
        let loMask ← lowMaskProg T
        let full ← lowMaskProg a.wCell
        let b0 ← rmwBitsProg ops.rmwBit (⟨0, a.wCell, 0, 0⟩, ctx)
        let b1 ← rmwBitsProg ops.rmwBit (⟨a.wCell, T, 0, 0⟩, ctx)
        let w0 ← ops.rmwWord (ctx, ⟨a.info.slot1, full, b0⟩)
        let old2 ← ops.rmwWord (ctx, ⟨a.info.slot2, loMask, b1⟩)
        pure (w0, old2 &&& loMask))
      WordEncoding.encode WordEncoding.encode
      (fun w (a, ctx) s => UnswapPre ops safe w (a, ctx) s ∧ a.info.shortFlag = 1)
      (fun _ _ => 0) := by
  have hbits := storeWire (Wire.snd.prod Wire.fst) (realizes_rmwBits hr.rmwBit hr.rmwBit_cost)
  let w0In : Wire (fun x : (SwapStageArgs × Ctx) × (ℕ × ℕ) => x.1.1) := Wire.fst.comp Wire.fst
  let q0 := storeCallWith w0In (realizes_unswapT0Arg (σ := σ)) (Wire.snd.comp Wire.fst) hbits
  let w1In : Wire (fun x : ((SwapStageArgs × Ctx) × (ℕ × ℕ)) × ℕ => x.1.1.1) :=
    Wire.fst.comp (Wire.fst.comp Wire.fst)
  let q1 := storeCallWith w1In (realizes_unswapT1Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp Wire.fst)) hbits
  let wW1A : Wire (fun x : (((SwapStageArgs × Ctx) × (ℕ × ℕ)) × ℕ) × ℕ =>
      ((x.1.1.1.1, x.1.1.2.2), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst)))).prod (Wire.snd.comp Wire.fst)
  let q2 := storeCallWith wW1A (realizes_slot1Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))) hr.rmwWord
  let wW2A : Wire (fun x : (((((SwapStageArgs × Ctx) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) =>
      ((x.1.1.1.1.1, x.1.1.1.2.1), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)
  let q3 := storeCallWith wW2A (realizes_slot2Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))) hr.rmwWord
  let wOut : Wire (fun x : ((((((SwapStageArgs × Ctx) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) =>
      ((x.1.1.1.1.2.1, x.1.2), x.2)) :=
    ((Wire.fst.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)).prod Wire.snd
  refine ((storeBind₀ (storeWire Wire.fst (realizes_stageFullLoMask (σ := σ)))
    (storeBind₀ q0 (storeBind₀ q1 (storeBind₀ q2
      (storeBind₀ q3 (storeWire wOut (realizes_unswapOutT (σ := σ)))))))).congr
    fun (a, ctx) => by
      dsimp only [stageFullLoMaskProg, unswapT0ArgProg, unswapT1ArgProg, slot1ArgProg, slot2ArgProg,
        unswapOutTProg]
      simp only [lowMaskProg, PFunctor.FreeM.bind_eq_bind, pure_bind]).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ hv0
  obtain ⟨hb, h0, h1, hw1, hw2⟩ := unswapTrue_pre hv0
  simp only [stageFullLoMaskProg, lowMaskProg, unswapT0ArgProg, unswapT1ArgProg, slot1ArgProg,
    slot2ArgProg, pure_bind, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
  exact ⟨hb, ⟨trivial, h0⟩, ⟨hb.1, h1⟩, ⟨trivial, hw1⟩, ⟨trivial, hw2⟩, trivial⟩

private theorem realizes_unswapFalse (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun (a, ctx) => do
        let T ← pure (a.bitLen % a.wCell)
        let loMask ← lowMaskProg T
        let b0 ← rmwBitsProg ops.rmwBit (⟨0, T, 0, 0⟩, ctx)
        let old1 ← ops.rmwWord (ctx, ⟨a.info.slot1, loMask, b0⟩)
        pure (old1 &&& loMask, 0))
      WordEncoding.encode WordEncoding.encode
      (fun w (a, ctx) s => UnswapPre ops safe w (a, ctx) s ∧ a.info.shortFlag ≠ 1)
      (fun _ _ => 0) := by
  have hbits := storeWire (Wire.snd.prod Wire.fst) (realizes_rmwBits hr.rmwBit hr.rmwBit_cost)
  let w0In : Wire (fun x : (SwapStageArgs × Ctx) × ℕ => x.1.1) := Wire.fst.comp Wire.fst
  let q0 := storeCallWith w0In (realizes_unswapFArg (σ := σ)) (Wire.snd.comp Wire.fst) hbits
  let wW1A : Wire (fun x : ((SwapStageArgs × Ctx) × ℕ) × ℕ => ((x.1.1.1, x.1.2), x.2)) :=
    ((Wire.fst.comp (Wire.fst.comp Wire.fst)).prod (Wire.snd.comp Wire.fst)).prod Wire.snd
  let q1 := storeCallWith wW1A (realizes_slot1Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp Wire.fst)) hr.rmwWord
  let wOut : Wire (fun x : ((((SwapStageArgs × Ctx) × ℕ) × ℕ) × ℕ) => (x.1.1.2, x.2)) :=
    (Wire.snd.comp (Wire.fst.comp Wire.fst)).prod Wire.snd
  refine ((storeBind₀ (storeWire Wire.fst (realizes_unswapLo (σ := σ)))
    (storeBind₀ q0 (storeBind₀ q1 (storeWire wOut (realizes_unswapOutF (σ := σ)))))).congr
    fun (a, ctx) => by
      dsimp only [unswapLoProg, unswapFArgProg, slot1ArgProg, unswapOutFProg]
      rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ ⟨⟨K, sd, hw1, hwc, hinfo, F, opCost, Rep, e, hc, hrep, hv⟩, hnsf⟩
  obtain ⟨⟨hwc0, hmod, hbd, -⟩, hshort⟩ := stageShortInfo hw1 hwc hinfo
  dsimp only [unswap] at hv
  rw [ite_eq_right (Bool.eq_false_iff.mp (hshort.2 hnsf))] at hv
  simp only [client_simps] at hv
  have hst1 := post_of_storeTriple
    (rmwBitsProg_storeTriple (a := ⟨0, a.bitLen % a.wCell, 0, 0⟩)
      (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hrep hv.1)
  have hr1_eq : (Store.spec σ 0).clientResult s _ =
      (SplitTape.spec a.wCell).clientResult e (SplitTape.rmwBits 0 (a.bitLen % a.wCell) 0 0) :=
    hst1.1
  have hr1 := hc.rmwWord_ok _ _ _ _ _ hst1.2 (hr1_eq ▸ hv.2.1.1)
  have hs1 : a.info.slot1 = sd.slot1 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot1 hinfo).trans rfl
  rw [← hs1] at hr1
  simp only [unswapLoProg, lowMaskProg, unswapFArgProg, slot1ArgProg, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  exact ⟨⟨hwc0, hmod⟩, ⟨hwc0, ⟨a.wCell, F, opCost, Rep, e, hw1.trans hwc,
    hmod, hbd, hc.rmwBit_ok, hrep, hv.1⟩⟩, ⟨trivial, hr1.1⟩, trivial⟩

/-- Zero-work exact-basis realization of `unswapProg`. -/
theorem realizes_unswap (hr : ops.Realized safe) :
    Store.Realizes σ .exact (unswapProg ops) WordEncoding.encode WordEncoding.encode
      (UnswapPre ops safe) (fun _ _ => 0) := by
  refine ((storeBranchEqConst (wSwapShort.comp Wire.fst) 1
    (realizes_unswapTrue hr) (realizes_unswapFalse hr)).congr fun (a, ctx) => by
      dsimp only [unswapProg]
      by_cases hsf : a.info.shortFlag = 1 <;> simp only [hsf, ↓reduceIte]).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ hpre
  have ⟨K, sd, hw1, hwc, hinfo, _⟩ := hpre
  refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hw1.trans hwc))), ?_⟩
  split_ifs with hsf <;> exact ⟨hpre, hsf⟩

private def tapeDiffsProg {ι : Type u} {σ : AddressSpaceSig ι} :
    TapeLensArgs → Store.Prog σ ((ℕ × ℕ) × (ℕ × ℕ))
  | a => do
    let dwS ← satSubProg (a.lw0, a.lw1)
    let dbS ← satSubProg (a.lb0, a.lb1)
    let dwG ← satSubProg (a.lw1, a.lw0)
    let dbG ← satSubProg (a.lb1, a.lb0)
    pure ((dwS, dbS), (dwG, dbG))

private theorem realizes_tapeDiffs :
    Store.Realizes σ .exact tapeDiffsProg WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  have hss := Store.Realizes.satSub (σ := σ)
  realize

/-- Zero-work exact-basis realization of `resizeTapesProg`. -/
theorem realizes_resizeTapes (hr : ops.Realized safe) :
    Store.Realizes σ .exact (resizeTapesProg ops) WordEncoding.encode WordEncoding.encode
      (ResizeTapesPre ops safe) (fun _ _ => 0) := by
  have hrw := realizes_repeatOp hr.releaseWord hr.releaseWord_cost
  have hrb := realizes_repeatOp hr.releaseBit hr.releaseBit_cost
  have haw := realizes_repeatOp hr.allocWord hr.allocWord_cost
  have hab := realizes_repeatOp hr.allocBit hr.allocBit_cost
  let wRw : Wire (fun x : (TapeLensArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ)) => (x.1.2, x.2.1.1)) :=
    (Wire.snd.comp Wire.fst).prod (Wire.fst.comp (Wire.fst.comp Wire.snd))
  let wRb : Wire (fun x : ((TapeLensArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × Unit =>
      (x.1.1.2, x.1.2.1.2)) :=
    (Wire.snd.comp (Wire.fst.comp Wire.fst)).prod
      (Wire.snd.comp (Wire.fst.comp (Wire.snd.comp Wire.fst)))
  let wAw : Wire (fun x : (((TapeLensArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × Unit) × Unit =>
      (x.1.1.1.2, x.1.1.2.2.1)) :=
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst))))
  let wAb : Wire (fun x : ((((TapeLensArgs × Ctx) × ((ℕ × ℕ) × (ℕ × ℕ))) × Unit) × Unit) × Unit =>
      (x.1.1.1.1.2, x.1.1.1.2.2.2)) :=
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))))
  refine ((storeBind₀ (storeWire Wire.fst (realizes_tapeDiffs (σ := σ)))
    (storeBind₀ (storeWire wRw hrw) (storeBind₀ (storeWire wRb hrb)
      (storeBind₀ (storeWire wAw haw) (storeWire wAb hab))))).congr fun (a, ctx) => by
    dsimp only [resizeTapesProg, tapeDiffsProg]
    simp only [satSubProg_eq]
    rfl).consequence_valid ?_
  rintro w ⟨a, ctx⟩ s _ _ _ ⟨wCell, maxTotal, F, opCost, Rep, e, hc, hrep, hv, hpk⟩
  obtain ⟨⟨hs1, _⟩, ⟨hs2, _⟩, ⟨hs3, _⟩, ⟨hs4, _⟩⟩ := resizeTapes_stages hc hrep hv hpk
  simp only [tapeDiffsProg, satSubProg_eq, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  exact ⟨trivial, hs1, hs2, hs3, hs4⟩

private def reswapBits0Prog {ι : Type u} {σ : AddressSpaceSig ι} :
    (SwapStageArgs × ℕ) × ℕ → Store.Prog σ RmwBitsArgs
  | ((a, full), b0) => pure ⟨0, a.wCell, full, b0⟩

private theorem realizes_reswapBits0 :
    Store.Realizes σ .exact reswapBits0Prog WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

private def reswapBits1Prog {ι : Type u} {σ : AddressSpaceSig ι} :
    (SwapStageArgs × ℕ) × ℕ → Store.Prog σ RmwBitsArgs
  | ((a, loMask), b1) => pure ⟨a.wCell, a.bitLen % a.wCell, loMask, b1⟩

private theorem realizes_reswapBits1 :
    Store.Realizes σ .exact reswapBits1Prog WordEncoding.encode WordEncoding.encode
      (fun _ x _ => x.1.1.wCell ≠ 0) (fun _ _ => 0) := by
  realize

private def reswapBitsFProg {ι : Type u} {σ : AddressSpaceSig ι} :
    (SwapStageArgs × ℕ) × ℕ → Store.Prog σ RmwBitsArgs
  | ((a, loMask), b0) => pure ⟨0, a.bitLen % a.wCell, loMask, b0⟩

private theorem realizes_reswapBitsF :
    Store.Realizes σ .exact reswapBitsFProg WordEncoding.encode WordEncoding.encode
      (fun _ x _ => x.1.1.wCell ≠ 0) (fun _ _ => 0) := by
  realize

omit [WordEncoding Ctx] in
private theorem reswapTrue_pre {w : ℕ} {a : SwapStageArgs} {buf : ℕ × ℕ} {ctx : Ctx}
    {s : AddressSpaceStore ι}
    (hv0 : ReswapPre ops safe w ((a, buf), ctx) s ∧ a.info.shortFlag = 1) :
    let full := 2 ^ a.wCell - 1
    let loMask := 2 ^ (a.bitLen % a.wCell) - 1
    let s1 := (Store.spec σ 0).clientState s (ops.rmwWord (ctx, ⟨a.info.slot1, full, buf.1⟩))
    let s2 := (Store.spec σ 0).clientState s1 (ops.rmwWord (ctx, ⟨a.info.slot2, loMask, buf.2⟩))
    let s3 := (Store.spec σ 0).clientState s2
      (rmwBitsProg ops.rmwBit
        (⟨0, a.wCell, full, (Store.spec σ 0).clientResult s
          (ops.rmwWord (ctx, ⟨a.info.slot1, full, buf.1⟩))⟩, ctx))
    (a.wCell ≠ 0 ∧ a.bitLen % a.wCell ≤ w ∧ a.wCell ≤ w) ∧
      safe.rmwWord w (ctx, ⟨a.info.slot1, full, buf.1⟩) s ∧
      safe.rmwWord w (ctx, ⟨a.info.slot2, loMask, buf.2⟩) s1 ∧
      RmwBitsPre ops.rmwBit safe.rmwBit w
        (⟨0, a.wCell, full, (Store.spec σ 0).clientResult s
          (ops.rmwWord (ctx, ⟨a.info.slot1, full, buf.1⟩))⟩, ctx) s2 ∧
      RmwBitsPre ops.rmwBit safe.rmwBit w
        (⟨a.wCell, a.bitLen % a.wCell, loMask,
          (Store.spec σ 0).clientResult s1
            (ops.rmwWord (ctx, ⟨a.info.slot2, loMask, buf.2⟩))⟩, ctx) s3 := by
  rcases hv0 with ⟨⟨K, sd, hw1, hwc, hinfo, F, opCost, Rep, e, hc, hrep, hv⟩, hsf⟩
  obtain ⟨⟨hwc0, hmod, -, hbd1, hbd2⟩, hshort⟩ := stageShortInfo hw1 hwc hinfo
  dsimp only [reswap] at hv
  rw [ite_eq_left (hshort.1 hsf)] at hv
  simp only [client_simps] at hv
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
  obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
  have hr1 := hc.rmwWord_ok e s _ _ buf.1 hrep hv1.1
  have hs1 := post_of_storeTriple hr1.2
  have hr1_eq : (Store.spec σ 0).clientResult s _ =
      (SplitTape.step a.wCell e (.rmwWord _ _ _)).2 := hs1.1
  have hr2 := hc.rmwWord_ok _ _ _ _ buf.2 hs1.2 hv2.1
  have hs2 := post_of_storeTriple hr2.2
  have hr2_eq : (Store.spec σ 0).clientResult _ _ =
      (SplitTape.step a.wCell _ (.rmwWord _ _ _)).2 := hs2.1
  have hv3' := hv3
  rw [← hr1_eq] at hv3'
  have hs3 := post_of_storeTriple
    (rmwBitsProg_storeTriple (a := ⟨0, a.wCell, _, _⟩)
      (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hs2.2 hv3')
  have hv4' := hv4
  rw [← hr1_eq, ← hr2_eq] at hv4'
  have hs1_eq : a.info.slot1 = sd.slot1 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot1 hinfo).trans rfl
  have hs2_eq : a.info.slot2 = sd.slot2 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot2 hinfo).trans rfl
  rw [hs1_eq, hs2_eq]
  exact ⟨⟨hwc0, hmod, hwc⟩, hr1.1, hr2.1,
    ⟨a.wCell, F, opCost, Rep, _, hw1.trans hwc, hwc, hbd1, hc.rmwBit_ok, hs2.2, hv3'⟩,
    ⟨a.wCell, F, opCost, Rep, _, hw1.trans hwc, hmod, hbd2, hc.rmwBit_ok, hs3.2, hv4'⟩⟩

private theorem realizes_reswapTrue (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun ((a, buf), ctx) => do
        let T ← pure (a.bitLen % a.wCell)
        let loMask ← lowMaskProg T
        let full ← lowMaskProg a.wCell
        let b0 ← ops.rmwWord (ctx, ⟨a.info.slot1, full, buf.1⟩)
        let b1 ← ops.rmwWord (ctx, ⟨a.info.slot2, loMask, buf.2⟩)
        let _ ← rmwBitsProg ops.rmwBit (⟨0, a.wCell, full, b0⟩, ctx)
        let _ ← rmwBitsProg ops.rmwBit (⟨a.wCell, T, loMask, b1⟩, ctx)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, buf), ctx) s => ReswapPre ops safe w ((a, buf), ctx) s ∧ a.info.shortFlag = 1)
      (fun _ _ => 0) := by
  have hbits := storeWire (Wire.snd.prod Wire.fst) (realizes_rmwBits hr.rmwBit hr.rmwBit_cost)
  let wM : Wire (fun x : (SwapStageArgs × (ℕ × ℕ)) × Ctx => x.1.1) := Wire.fst.comp Wire.fst
  let wW1A : Wire (fun x : ((SwapStageArgs × (ℕ × ℕ)) × Ctx) × (ℕ × ℕ) =>
      ((x.1.1.1, x.2.2), x.1.1.2.1)) :=
    ((Wire.fst.comp (Wire.fst.comp Wire.fst)).prod (Wire.snd.comp Wire.snd)).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp Wire.fst)))
  let q0 := storeCallWith wW1A (realizes_slot1Arg (σ := σ)) (Wire.snd.comp Wire.fst) hr.rmwWord
  let wW2A : Wire (fun x : (((SwapStageArgs × (ℕ × ℕ)) × Ctx) × (ℕ × ℕ)) × ℕ =>
      ((x.1.1.1.1, x.1.2.1), x.1.1.1.2.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.fst.comp (Wire.snd.comp Wire.fst))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))
  let q1 := storeCallWith wW2A (realizes_slot2Arg (σ := σ))
    (Wire.snd.comp (Wire.fst.comp Wire.fst)) hr.rmwWord
  let wB0A : Wire (fun x : ((((SwapStageArgs × (ℕ × ℕ)) × Ctx) × (ℕ × ℕ)) × ℕ) × ℕ =>
      ((x.1.1.1.1.1, x.1.1.2.2), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))).prod
      (Wire.snd.comp (Wire.snd.comp (Wire.fst.comp Wire.fst)))).prod (Wire.snd.comp Wire.fst)
  let q2 := storeCallWith wB0A (realizes_reswapBits0 (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))) hbits
  let wB1A : Wire (fun x : (((((SwapStageArgs × (ℕ × ℕ)) × Ctx) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
      ((x.1.1.1.1.1.1, x.1.1.1.2.1), x.1.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))))).prod
      (Wire.snd.comp Wire.fst)
  let q3 := storeCallWith wB1A (realizes_reswapBits1 (σ := σ))
    (Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst)))) hbits
  refine ((storeBind₀ (storeWire wM (realizes_stageFullLoMask (σ := σ)))
    (storeBind₀ q0 (storeBind₀ q1 (storeBind₀ q2 (storeBind₀ q3 storePureUnit))))).congr
    fun ((a, buf), ctx) => by
      dsimp only [stageFullLoMaskProg, slot1ArgProg, slot2ArgProg, reswapBits0Prog, reswapBits1Prog]
      simp only [lowMaskProg, PFunctor.FreeM.bind_eq_bind, pure_bind]).consequence_valid ?_
  rintro w ⟨⟨a, buf⟩, ctx⟩ s _ _ _ hv0
  obtain ⟨hmw, hr1, hr2, hb0, hb1⟩ := reswapTrue_pre hv0
  simp only [stageFullLoMaskProg, lowMaskProg, slot1ArgProg, slot2ArgProg, reswapBits0Prog,
    reswapBits1Prog, pure_bind, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure]
  exact ⟨hmw, ⟨trivial, hr1⟩, ⟨trivial, hr2⟩, ⟨trivial, hb0⟩, ⟨hmw.1, hb1⟩, trivial⟩

private theorem realizes_reswapFalse (hr : ops.Realized safe) :
    Store.Realizes σ .exact
      (fun ((a, buf), ctx) => do
        let T ← pure (a.bitLen % a.wCell)
        let loMask ← lowMaskProg T
        let b0 ← ops.rmwWord (ctx, ⟨a.info.slot1, loMask, buf.1⟩)
        let _ ← rmwBitsProg ops.rmwBit (⟨0, T, loMask, b0⟩, ctx)
        pure ())
      WordEncoding.encode WordEncoding.encode
      (fun w ((a, buf), ctx) s => ReswapPre ops safe w ((a, buf), ctx) s ∧ a.info.shortFlag ≠ 1)
      (fun _ _ => 0) := by
  have hbits := storeWire (Wire.snd.prod Wire.fst) (realizes_rmwBits hr.rmwBit hr.rmwBit_cost)
  let wM : Wire (fun x : (SwapStageArgs × (ℕ × ℕ)) × Ctx => x.1.1) := Wire.fst.comp Wire.fst
  let wW1A : Wire (fun x : ((SwapStageArgs × (ℕ × ℕ)) × Ctx) × ℕ =>
      ((x.1.1.1, x.2), x.1.1.2.1)) :=
    ((Wire.fst.comp (Wire.fst.comp Wire.fst)).prod Wire.snd).prod
      (Wire.fst.comp (Wire.snd.comp (Wire.fst.comp Wire.fst)))
  let q0 := storeCallWith wW1A (realizes_slot1Arg (σ := σ)) (Wire.snd.comp Wire.fst) hr.rmwWord
  let wB0A : Wire (fun x : (((SwapStageArgs × (ℕ × ℕ)) × Ctx) × ℕ) × ℕ =>
      ((x.1.1.1.1, x.1.2), x.2)) :=
    ((Wire.fst.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))).prod
      (Wire.snd.comp Wire.fst)).prod Wire.snd
  let q1 := storeCallWith wB0A (realizes_reswapBitsF (σ := σ))
    (Wire.snd.comp (Wire.fst.comp Wire.fst)) hbits
  refine ((storeBind₀ (storeWire wM (realizes_unswapLo (σ := σ)))
    (storeBind₀ q0 (storeBind₀ q1 storePureUnit))).congr fun ((a, buf), ctx) => by
    dsimp only [unswapLoProg, slot1ArgProg, reswapBitsFProg]
    rfl).consequence_valid ?_
  rintro w ⟨⟨a, buf⟩, ctx⟩ s _ _ _ ⟨⟨K, sd, hw1, hwc, hinfo, F, opCost, Rep, e, hc, hrep, hv⟩, hnsf⟩
  obtain ⟨⟨hwc0, hmod, hbd, -⟩, hshort⟩ := stageShortInfo hw1 hwc hinfo
  dsimp only [reswap] at hv
  rw [ite_eq_right (Bool.eq_false_iff.mp (hshort.2 hnsf))] at hv
  simp only [client_simps] at hv
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
    StateTransitionSpec.runClient_lift, StateTransitionSpec.stepFn] at hv
  obtain ⟨hv1, hv2, -⟩ := hv
  have hr1 := hc.rmwWord_ok e s _ _ buf.1 hrep hv1.1
  have hs1 := post_of_storeTriple hr1.2
  have hr1_eq : (Store.spec σ 0).clientResult s _ =
      (SplitTape.step a.wCell e (.rmwWord _ _ _)).2 := hs1.1
  have hv2' := hv2
  rw [← hr1_eq] at hv2'
  have hs1_eq : a.info.slot1 = sd.slot1 (a.bitLen / a.wCell) :=
    (congrArg SwapInfo.slot1 hinfo).trans rfl
  rw [← hs1_eq] at hr1 hs1 hv2'
  simp only [unswapLoProg, lowMaskProg, slot1ArgProg, reswapBitsFProg, pure_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
  exact ⟨⟨hwc0, hmod⟩, ⟨trivial, hr1.1⟩, ⟨hwc0, ⟨a.wCell, F, opCost, Rep, _,
    hw1.trans hwc, hmod, hbd, hc.rmwBit_ok, hs1.2, hv2'⟩⟩, trivial⟩

/-- Zero-work exact-basis realization of `reswapProg`. -/
theorem realizes_reswap (hr : ops.Realized safe) :
    Store.Realizes σ .exact (reswapProg ops) WordEncoding.encode WordEncoding.encode
      (ReswapPre ops safe) (fun _ _ => 0) := by
  refine ((storeBranchEqConst (wSwapShort.comp (Wire.fst.comp Wire.fst)) 1
    (realizes_reswapTrue hr) (realizes_reswapFalse hr)).congr fun ((a, buf), ctx) => by
      dsimp only [reswapProg]
      by_cases hsf : a.info.shortFlag = 1 <;> simp only [hsf, ↓reduceIte]).consequence_valid ?_
  rintro w ⟨⟨a, buf⟩, ctx⟩ s _ _ _ hpre
  have ⟨K, sd, hw1, hwc, hinfo, _⟩ := hpre
  refine ⟨Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hw1.trans hwc))), ?_⟩
  split_ifs with hsf <;> exact ⟨hpre, hsf⟩

end StageRealize

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
