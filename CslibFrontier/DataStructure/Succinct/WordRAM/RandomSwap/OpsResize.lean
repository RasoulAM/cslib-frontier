/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap.OpsHelpers
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.RealizeLoop
import CslibFrontier.DataStructure.Succinct.RandomSwap.Resize

/-!
# Generic `resizeClient` Implementation for Word-RAM Random-Swap

Internal implementation module implementing `RandomSwap.resizeClient` (`unswap`, `resizeTapes`,
`reswap`, `slowResize`, and the fast-path branches) over a six-operation split-tape backend using
`RmwOpArgs` (#5349), corresponding to
[LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5]
([arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). This module establishes `StoreTriple` simulation over `SplitOps`;
`Store.Realizes` realization and `Store.peak` per-port bounds for `resizeFromInfoProg` are
separate (#5349), and inherited paper deviations (read-before-release ordering, `L_r` range, and
`0`-based indexing) match `CslibFrontier/DataStructure/Succinct/RandomSwap.lean`. All definitions
and results are original formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SplitOps`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SplitOps.Safe`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SplitOps.RmwContract`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SplitOps.Contract`: six-operation backend
  bundle over `RmwOpArgs` and its simulation contracts.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ResizeInfoArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.encResizeInfoArgs`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.unswapProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeTapesProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.reswapProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.slowResizeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastWordResizeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastResizeProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeFromInfoProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ResizeFromInfoPre`: fifteen-word resize
  argument bundle, internal `resizeClient` stage and runner programs, and `Basis.exact`
  precondition.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeFromInfoProg_storeTriple`:
  `StoreTriple` simulation for `resizeFromInfoProg`.

## Implementation notes

Stage simulation lemmas and equational helpers used for peak-frontier and realization layers:
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.unswapProg_storeTriple`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeTapes_stages`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.resizeTapesProg_storeTriple`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.ite_rmwWord_storeTriple`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.slowResize_eq_bind`,
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastWordResizeProg_shrink_eq`, and
`Cslib.DataStructure.Succinct.WordRAM.RandomSwap.fastResizeProg_word_eq`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (AddressSpace AddressSpaceSig AddressSpaceStore Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.WordRAM.AddressSpace.Store (StoreTriple)
open Cslib.DataStructure.Succinct (SplitOp)
open Cslib.DataStructure.Succinct.RandomSwap
  (Seed TailBuf isShort isFastResize unswap resizeTapes reswap slowResize resizeClient
    step_allocWord_totalBits step_allocBit_totalBits step_rmwBit_totalBits)

universe u

/-- Internal six-operation backend interface over `RmwOpArgs`. -/
structure SplitOps {ι : Type u} (σ : AddressSpaceSig ι) (Ctx : Type) where
  /-- Masked read-modify-write on the `wCell`-bit word tape. -/
  rmwWord : Ctx × RmwOpArgs → Store.Prog σ ℕ
  /-- Masked read-modify-write on the `1`-bit extra-bit tape. -/
  rmwBit : Ctx × RmwOpArgs → Store.Prog σ ℕ
  /-- Append one zero-initialized cell to the word tape. -/
  allocWord : Ctx → Store.Prog σ Unit
  /-- Pop the last cell from the word tape. -/
  releaseWord : Ctx → Store.Prog σ Unit
  /-- Append one zero-initialized bit to the extra-bit tape. -/
  allocBit : Ctx → Store.Prog σ Unit
  /-- Pop the last bit from the extra-bit tape. -/
  releaseBit : Ctx → Store.Prog σ Unit

namespace SplitOps

/-- Per-operation safety predicates for `SplitOps`. -/
structure Safe (ι : Type u) (Ctx : Type) where
  /-- Safety predicate for `rmwWord`. -/
  rmwWord : ℕ → Ctx × RmwOpArgs → AddressSpaceStore ι → Prop
  /-- Safety predicate for `rmwBit`. -/
  rmwBit : ℕ → Ctx × RmwOpArgs → AddressSpaceStore ι → Prop
  /-- Safety predicate for `allocWord`. -/
  allocWord : ℕ → Ctx → AddressSpaceStore ι → Prop
  /-- Safety predicate for `releaseWord`. -/
  releaseWord : ℕ → Ctx → AddressSpaceStore ι → Prop
  /-- Safety predicate for `allocBit`. -/
  allocBit : ℕ → Ctx → AddressSpaceStore ι → Prop
  /-- Safety predicate for `releaseBit`. -/
  releaseBit : ℕ → Ctx → AddressSpaceStore ι → Prop

/-- Non-resizing simulation contract for `SplitOps`. -/
structure RmwContract {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : Safe ι Ctx) (w wCell : ℕ) (ctx : Ctx)
    (F : StoreFootprint ι) (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) : Prop where
  /-- `rmwWord` safety and `StoreTriple` simulation. -/
  rmwWord_ok : ∀ e s i m v, Rep e s → SplitTape.valid wCell e (.rmwWord i m v) →
    safe.rmwWord w (ctx, ⟨i, m, v⟩) s ∧
      StoreTriple (σ := σ) w s (ops.rmwWord (ctx, ⟨i, m, v⟩))
        (opCost e (.rmwWord i m v)) F fun r s' =>
        r = (SplitTape.step wCell e (.rmwWord i m v)).2 ∧
          Rep (SplitTape.step wCell e (.rmwWord i m v)).1 s'
  /-- `rmwBit` safety and `StoreTriple` simulation. -/
  rmwBit_ok : ∀ e s p m v, Rep e s → SplitTape.valid wCell e (.rmwBit p m v) →
    safe.rmwBit w (ctx, ⟨p, m, v⟩) s ∧
      StoreTriple (σ := σ) w s (ops.rmwBit (ctx, ⟨p, m, v⟩))
        (opCost e (.rmwBit p m v)) F fun r s' =>
        r = (SplitTape.step wCell e (.rmwBit p m v)).2 ∧
          Rep (SplitTape.step wCell e (.rmwBit p m v)).1 s'

/-- Full simulation contract for `SplitOps`, capping post-allocation total bits at `maxTotal`. -/
structure Contract {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : Safe ι Ctx) (w wCell : ℕ) (ctx : Ctx) (maxTotal : ℕ)
    (F : StoreFootprint ι) (opCost : SplitTape.State wCell → SplitOp → ℕ)
    (Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop) : Prop
    extends RmwContract ops safe w wCell ctx F opCost Rep where
  /-- `allocWord` safety and simulation when `e.totalBits + wCell ≤ maxTotal`. -/
  allocWord_ok : ∀ e s, Rep e s → e.totalBits + wCell ≤ maxTotal →
    safe.allocWord w ctx s ∧
      StoreTriple (σ := σ) w s (ops.allocWord ctx) (opCost e .allocWord) F fun _ s' =>
        Rep (SplitTape.step wCell e .allocWord).1 s'
  /-- `releaseWord` safety and simulation on valid `.releaseWord` calls. -/
  releaseWord_ok : ∀ e s, Rep e s → SplitTape.valid wCell e .releaseWord →
    safe.releaseWord w ctx s ∧
      StoreTriple (σ := σ) w s (ops.releaseWord ctx) (opCost e .releaseWord) F fun _ s' =>
        Rep (SplitTape.step wCell e .releaseWord).1 s'
  /-- `allocBit` safety and simulation on valid `.allocBit` calls within `maxTotal`. -/
  allocBit_ok : ∀ e s, Rep e s → SplitTape.valid wCell e .allocBit →
    e.totalBits + 1 ≤ maxTotal →
    safe.allocBit w ctx s ∧
      StoreTriple (σ := σ) w s (ops.allocBit ctx) (opCost e .allocBit) F fun _ s' =>
        Rep (SplitTape.step wCell e .allocBit).1 s'
  /-- `releaseBit` safety and simulation on valid `.releaseBit` calls. -/
  releaseBit_ok : ∀ e s, Rep e s → SplitTape.valid wCell e .releaseBit →
    safe.releaseBit w ctx s ∧
      StoreTriple (σ := σ) w s (ops.releaseBit ctx) (opCost e .releaseBit) F fun _ s' =>
        Rep (SplitTape.step wCell e .releaseBit).1 s'

end SplitOps

/-- Fifteen-word argument bundle matching the split-tape resize interface for the internal resize
runner (#5349). -/
structure ResizeInfoArgs where
  /-- Cell bit width `wCell`. -/
  wCell : ℕ
  /-- Pre-resize logical bit length `M`. -/
  oldLen : ℕ
  /-- Post-resize logical bit length `M'`. -/
  newLen : ℕ
  /-- Precomputed `SwapInfo.ofSeed wCell sd oldLen`. -/
  oldInfo : SwapInfo
  /-- Precomputed `SwapInfo.ofSeed wCell sd newLen`. -/
  newInfo : SwapInfo
  deriving DecidableEq

/-- Faithful fifteen-word encoding of `ResizeInfoArgs`. -/
word_enc_structure encResizeInfoArgs : ResizeInfoArgs where
  wCell : wordWords, oldLen : wordWords, newLen : wordWords,
  oldInfo : encSwapInfo, newInfo : encSwapInfo

instance : WordEncoding ResizeInfoArgs := ⟨15, encResizeInfoArgs⟩

/-- Execute `unswap` over `ops`, returning the pair `(buf.lo, buf.hi)`. -/
@[expose] def unswapProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : SwapStageArgs × Ctx → Store.Prog σ (ℕ × ℕ)
  | (a, ctx) => do
    let T ← pure (a.bitLen % a.wCell)
    let loMask ← Store.lowMaskProg T
    if a.info.shortFlag = 1 then do
      let full ← Store.lowMaskProg a.wCell
      let b0 ← rmwBitsProg ops.rmwBit (⟨0, a.wCell, 0, 0⟩, ctx)
      let b1 ← rmwBitsProg ops.rmwBit (⟨a.wCell, T, 0, 0⟩, ctx)
      let w0 ← ops.rmwWord (ctx, ⟨a.info.slot1, full, b0⟩)
      let old2 ← ops.rmwWord (ctx, ⟨a.info.slot2, loMask, b1⟩)
      pure (w0, old2 &&& loMask)
    else do
      let b0 ← rmwBitsProg ops.rmwBit (⟨0, T, 0, 0⟩, ctx)
      let old1 ← ops.rmwWord (ctx, ⟨a.info.slot1, loMask, b0⟩)
      pure (old1 &&& loMask, 0)

/-- Execute `resizeTapes` over `ops`: shrink words, shrink bits, grow words, grow bits. -/
@[expose] def resizeTapesProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : TapeLensArgs × Ctx → Store.Prog σ Unit
  | (a, ctx) => do
    let dwS ← Store.satSubProg (a.lw0, a.lw1)
    let dbS ← Store.satSubProg (a.lb0, a.lb1)
    let dwG ← Store.satSubProg (a.lw1, a.lw0)
    let dbG ← Store.satSubProg (a.lb1, a.lb0)
    let _ ← repeatOpProg ops.releaseWord (ctx, dwS)
    let _ ← repeatOpProg ops.releaseBit (ctx, dbS)
    let _ ← repeatOpProg ops.allocWord (ctx, dwG)
    repeatOpProg ops.allocBit (ctx, dbG)

/-- Execute `reswap` over `ops`, writing `(buf.1, buf.2)` back into the swapped tail slots. -/
@[expose] def reswapProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : (SwapStageArgs × (ℕ × ℕ)) × Ctx → Store.Prog σ Unit
  | ((a, buf), ctx) => do
    let T ← pure (a.bitLen % a.wCell)
    let loMask ← Store.lowMaskProg T
    if a.info.shortFlag = 1 then do
      let full ← Store.lowMaskProg a.wCell
      let b0 ← ops.rmwWord (ctx, ⟨a.info.slot1, full, buf.1⟩)
      let b1 ← ops.rmwWord (ctx, ⟨a.info.slot2, loMask, buf.2⟩)
      let _ ← rmwBitsProg ops.rmwBit (⟨0, a.wCell, full, b0⟩, ctx)
      let _ ← rmwBitsProg ops.rmwBit (⟨a.wCell, T, loMask, b1⟩, ctx)
      pure ()
    else do
      let b0 ← ops.rmwWord (ctx, ⟨a.info.slot1, loMask, buf.1⟩)
      let _ ← rmwBitsProg ops.rmwBit (⟨0, T, loMask, b0⟩, ctx)
      pure ()

/-- Execute the general slow-path `slowResize` over `ops`. -/
@[expose] def slowResizeProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : ResizeInfoArgs × Ctx → Store.Prog σ Unit
  | (a, ctx) => do
    let full ← Store.lowMaskProg a.wCell
    let lo1 ← Store.lowMaskProg (a.newLen % a.wCell)
    let buf ← unswapProg ops (⟨a.wCell, a.oldLen, a.oldInfo⟩, ctx)
    let wPrev ←
      if a.newInfo.wordLen < a.oldInfo.wordLen then
        ops.rmwWord (ctx, ⟨a.oldInfo.wordLen - 1, 0, 0⟩)
      else
        pure 0
    let _ ← resizeTapesProg ops
      (⟨a.oldInfo.wordLen, a.oldInfo.bitLen, a.newInfo.wordLen, a.newInfo.bitLen⟩, ctx)
    let _ ←
      if a.oldInfo.wordLen < a.newInfo.wordLen then
        ops.rmwWord (ctx, ⟨a.oldInfo.wordLen, full, buf.1⟩)
      else
        pure 0
    let r0 ← origSlotProg ⟨a.oldInfo.wordLen, wPrev, buf.1, buf.2, a.newInfo.wordLen⟩
    let r1 ← origSlotProg ⟨a.oldInfo.wordLen, wPrev, buf.1, buf.2, a.newInfo.wordLen + 1⟩
    let m0 ← if a.newInfo.shortFlag = 1 then pure full else pure lo1
    let m1 ← if a.newInfo.shortFlag = 1 then pure lo1 else pure 0
    reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩, (r0 &&& m0, r1 &&& m1)), ctx)

/-- Execute the fast word-resize (`±wCell`) branches over `ops`. -/
@[expose] def fastWordResizeProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : ResizeInfoArgs × Ctx → Store.Prog σ Unit
  | (a, ctx) => do
    let isGrow ←
      if a.oldLen < a.newLen then
        if a.newLen - a.oldLen = a.wCell then pure 1 else pure 0
      else
        pure 0
    let L0 ← pure (a.oldLen / a.wCell)
    let full ← Store.lowMaskProg a.wCell
    let lo ← Store.lowMaskProg (a.oldLen % a.wCell)
    if isGrow = 1 then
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
        pure ()
    else
      if a.oldInfo.shortFlag = 1 then do
        let pIdx ← Store.satSubProg (L0, 2)
        let prev ← ops.rmwWord (ctx, ⟨pIdx, 0, 0⟩)
        let _ ← ops.releaseWord ctx
        let oldLast ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, full, prev⟩)
        let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot2, lo, oldLast⟩)
        pure ()
      else do
        let lIdx ← Store.satSubProg (L0, 1)
        let last ← ops.rmwWord (ctx, ⟨lIdx, 0, 0⟩)
        let _ ← ops.releaseWord ctx
        let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, lo, last⟩)
        pure ()

/-- Execute the fast single-step (`±1` or `±wCell`) resize branches over `ops`. -/
@[expose] def fastResizeProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : ResizeInfoArgs × Ctx → Store.Prog σ Unit
  | (a, ctx) => do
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
    if isAdd1 = 1 then do
      let t0 ← pure (a.oldLen % a.wCell)
      let slot ← if a.oldInfo.shortFlag = 1 then pure a.oldInfo.slot2 else pure a.oldInfo.slot1
      let old ← ops.rmwWord (ctx, ⟨slot, 1 <<< t0, 0⟩)
      let _ ← ops.allocBit ctx
      let _ ← ops.rmwBit (ctx, ⟨a.oldInfo.bitLen, 1, (old >>> t0) &&& 1⟩)
      pure ()
    else if isSub1 = 1 then do
      let t1 ← pure (a.newLen % a.wCell)
      let slot ← if a.newInfo.shortFlag = 1 then pure a.newInfo.slot2 else pure a.newInfo.slot1
      let b ← ops.rmwBit (ctx, ⟨a.newInfo.bitLen, 0, 0⟩)
      let _ ← ops.releaseBit ctx
      let _ ← ops.rmwWord (ctx, ⟨slot, 1 <<< t1, b <<< t1⟩)
      pure ()
    else
      fastWordResizeProg ops (a, ctx)

/-- Internal runner implementing single-step `resizeClient` simulation (#5349). -/
@[expose] def resizeFromInfoProg {ι : Type u} {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) : ResizeInfoArgs × Ctx → Store.Prog σ Unit
  | (a, ctx) => do
    let fast ← fastFlagProg
      ⟨a.wCell, a.oldLen, a.newLen, a.oldInfo.scale, a.newInfo.scale,
        a.oldInfo.shortFlag, a.newInfo.shortFlag⟩
    if fast = 1 then
      fastResizeProg ops (a, ctx)
    else
      slowResizeProg ops (a, ctx)

/-- Exact-basis precondition for `resizeFromInfoProg`. -/
@[expose] def ResizeFromInfoPre {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
    (ops : SplitOps σ Ctx) (safe : SplitOps.Safe ι Ctx)
    (w : ℕ) (x : ResizeInfoArgs × Ctx) (s : AddressSpaceStore ι) : Prop :=
  ∃ (K maxTotal : ℕ) (sd : Seed x.1.wCell K) (F : StoreFootprint ι)
    (opCost : SplitTape.State x.1.wCell → SplitOp → ℕ)
    (Rep : SplitTape.State x.1.wCell → AddressSpaceStore ι → Prop)
    (e : SplitTape.State x.1.wCell),
    let p := resizeClient x.1.wCell sd x.1.oldLen x.1.newLen
    2 ≤ x.1.wCell ∧ x.1.wCell ≤ w ∧
      x.1.oldInfo = SwapInfo.ofSeed x.1.wCell sd x.1.oldLen ∧
      x.1.newInfo = SwapInfo.ofSeed x.1.wCell sd x.1.newLen ∧
      ops.Contract safe w x.1.wCell x.2 maxTotal F opCost Rep ∧ Rep e s ∧
      (SplitTape.spec x.1.wCell).ValidHistory e ((SplitTape.spec x.1.wCell).clientHistory e p) ∧
      SplitTape.peakBits x.1.wCell p e ≤ maxTotal

section StageSim

variable {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι} {Ctx : Type}
  {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}

private theorem unswap_pair_eq {wCell K : ℕ} (sd : Seed wCell K) (bitLen : ℕ) :
    (unswap wCell sd bitLen >>= fun b => pure (b.lo, b.hi)) =
      (if isShort wCell sd bitLen = true then do
        let b0 ← SplitTape.rmwBits 0 wCell 0 0
        let b1 ← SplitTape.rmwBits wCell (bitLen % wCell) 0 0
        let w0 ← SplitTape.call (.rmwWord (sd.slot1 (bitLen / wCell)) (2 ^ wCell - 1) b0)
        let old2 ←
          SplitTape.call (.rmwWord (sd.slot2 (bitLen / wCell)) (2 ^ (bitLen % wCell) - 1) b1)
        pure (w0, old2 &&& (2 ^ (bitLen % wCell) - 1))
      else do
        let b0 ← SplitTape.rmwBits 0 (bitLen % wCell) 0 0
        let old1 ←
          SplitTape.call (.rmwWord (sd.slot1 (bitLen / wCell)) (2 ^ (bitLen % wCell) - 1) b0)
        pure (old1 &&& (2 ^ (bitLen % wCell) - 1), 0)) := by
  dsimp only [unswap]
  by_cases hsh : isShort wCell sd bitLen = true
  · simp only [ite_eq_left hsh, bind_assoc, pure_bind]
  · simp only [ite_eq_right hsh, bind_assoc, pure_bind]

private theorem splitCall_bind_res {α : Type} {w wCell : ℕ} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι} {o : SplitOp}
    {p : Store.Prog σ o.Result} {q : o.Result → Store.Prog σ α}
    {qs : o.Result → SplitTape.Prog α}
    (hp : StoreTriple (σ := σ) w s p (opCost e o) F fun r s' =>
      r = (SplitTape.step wCell e o).2 ∧ Rep (SplitTape.step wCell e o).1 s')
    (hq : ∀ s', Rep (SplitTape.step wCell e o).1 s' →
      StoreTriple (σ := σ) w s' (q (SplitTape.step wCell e o).2)
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e o).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e o).1
            (qs (SplitTape.step wCell e o).2)))
        F fun r s'' =>
          r = (SplitTape.spec wCell).clientResult (SplitTape.step wCell e o).1
              (qs (SplitTape.step wCell e o).2) ∧
            Rep ((SplitTape.spec wCell).clientState (SplitTape.step wCell e o).1
              (qs (SplitTape.step wCell e o).2)) s'') :
    StoreTriple (σ := σ) w s (p >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call o >>= qs)))
      F fun r s'' =>
        r = (SplitTape.spec wCell).clientResult e (SplitTape.call o >>= qs) ∧
          Rep ((SplitTape.spec wCell).clientState e (SplitTape.call o >>= qs)) s'' := by
  rw [← splitCall_totalCost opCost] at hp
  exact splitProg_bind_storeTriple hp hq

private theorem splitProg_bind_unit {α : Type} {w wCell : ℕ} {s : AddressSpaceStore ι}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {p : Store.Prog σ α} {q : α → Store.Prog σ Unit}
    {ps : SplitTape.Prog α} {qs : α → SplitTape.Prog Unit}
    (hp : StoreTriple w s p
      ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e ps)) F
      fun r s' => r = (SplitTape.spec wCell).clientResult e ps ∧
        Rep ((SplitTape.spec wCell).clientState e ps) s')
    (hq : ∀ s', Rep ((SplitTape.spec wCell).clientState e ps) s' →
      StoreTriple w s' (q ((SplitTape.spec wCell).clientResult e ps))
        ((SplitTape.spec wCell).totalCost opCost ((SplitTape.spec wCell).clientState e ps)
          ((SplitTape.spec wCell).clientHistory ((SplitTape.spec wCell).clientState e ps)
            (qs ((SplitTape.spec wCell).clientResult e ps)))) F
        fun _ s'' =>
          Rep ((SplitTape.spec wCell).clientState ((SplitTape.spec wCell).clientState e ps)
            (qs ((SplitTape.spec wCell).clientResult e ps))) s'') :
    StoreTriple w s (p >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (ps >>= qs))) F
      fun _ s'' => Rep ((SplitTape.spec wCell).clientState e (ps >>= qs)) s'' := by
  refine Store.storeTriple_bind_same hp (fun r s' hr => ?_) (splitBind_cost_le opCost _ _ _)
  rw [hr.1]
  simpa only [StateTransitionSpec.clientState_bind] using hq s' hr.2

private theorem rmwWord_bind_res {α : Type} {w wCell i m v : ℕ} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : ℕ → Store.Prog σ α} {qs : ℕ → SplitTape.Prog α}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : SplitTape.valid wCell e (.rmwWord i m v))
    (hq : ∀ s', Rep (SplitTape.step wCell e (.rmwWord i m v)).1 s' →
      StoreTriple (σ := σ) w s' (q (SplitTape.step wCell e (.rmwWord i m v)).2)
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e (.rmwWord i m v)).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e (.rmwWord i m v)).1
            (qs (SplitTape.step wCell e (.rmwWord i m v)).2)))
        F fun r s'' =>
          r = (SplitTape.spec wCell).clientResult (SplitTape.step wCell e (.rmwWord i m v)).1
              (qs (SplitTape.step wCell e (.rmwWord i m v)).2) ∧
            Rep ((SplitTape.spec wCell).clientState (SplitTape.step wCell e (.rmwWord i m v)).1
              (qs (SplitTape.step wCell e (.rmwWord i m v)).2)) s'') :
    StoreTriple (σ := σ) w s (ops.rmwWord (ctx, ⟨i, m, v⟩) >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call (.rmwWord i m v) >>= qs)))
      F fun r s'' =>
        r = (SplitTape.spec wCell).clientResult e (SplitTape.call (.rmwWord i m v) >>= qs) ∧
          Rep ((SplitTape.spec wCell).clientState e (SplitTape.call (.rmwWord i m v) >>= qs)) s'' :=
  splitCall_bind_res (hc.rmwWord_ok e s i m v hrep hv).2 hq

private theorem rmwWord_bind {w wCell i m v : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : ℕ → Store.Prog σ Unit} {qs : ℕ → SplitTape.Prog Unit}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : SplitTape.valid wCell e (.rmwWord i m v))
    (hq : ∀ s', Rep (SplitTape.step wCell e (.rmwWord i m v)).1 s' →
      StoreTriple (σ := σ) w s' (q (SplitTape.step wCell e (.rmwWord i m v)).2)
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e (.rmwWord i m v)).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e (.rmwWord i m v)).1
            (qs (SplitTape.step wCell e (.rmwWord i m v)).2)))
        F fun _ s'' => Rep ((SplitTape.spec wCell).clientState
          (SplitTape.step wCell e (.rmwWord i m v)).1
          (qs (SplitTape.step wCell e (.rmwWord i m v)).2)) s'') :
    StoreTriple (σ := σ) w s (ops.rmwWord (ctx, ⟨i, m, v⟩) >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call (.rmwWord i m v) >>= qs)))
      F fun _ s'' =>
        Rep ((SplitTape.spec wCell).clientState e (SplitTape.call (.rmwWord i m v) >>= qs)) s'' :=
  splitCall_bind (hc.rmwWord_ok e s i m v hrep hv).2 hq

private theorem rmwWord_pure {w wCell i m v : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : SplitTape.valid wCell e (.rmwWord i m v)) :
    StoreTriple (σ := σ) w s (ops.rmwWord (ctx, ⟨i, m, v⟩) >>= fun _ => pure ())
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e
          (SplitTape.call (.rmwWord i m v) >>= fun _ => pure ())))
      F fun _ s' => Rep ((SplitTape.spec wCell).clientState e
        (SplitTape.call (.rmwWord i m v) >>= fun _ => pure ())) s' :=
  rmwWord_bind hc hrep hv fun _ hs => StoreTriple.pure hs

private theorem rmwBit_bind {w wCell p m v : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : ℕ → Store.Prog σ Unit} {qs : ℕ → SplitTape.Prog Unit}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : SplitTape.valid wCell e (.rmwBit p m v))
    (hq : ∀ s', Rep (SplitTape.step wCell e (.rmwBit p m v)).1 s' →
      StoreTriple (σ := σ) w s' (q (SplitTape.step wCell e (.rmwBit p m v)).2)
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e (.rmwBit p m v)).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e (.rmwBit p m v)).1
            (qs (SplitTape.step wCell e (.rmwBit p m v)).2)))
        F fun _ s'' => Rep ((SplitTape.spec wCell).clientState
          (SplitTape.step wCell e (.rmwBit p m v)).1
          (qs (SplitTape.step wCell e (.rmwBit p m v)).2)) s'') :
    StoreTriple (σ := σ) w s (ops.rmwBit (ctx, ⟨p, m, v⟩) >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call (.rmwBit p m v) >>= qs)))
      F fun _ s'' =>
        Rep ((SplitTape.spec wCell).clientState e (SplitTape.call (.rmwBit p m v) >>= qs)) s'' :=
  splitCall_bind (hc.rmwBit_ok e s p m v hrep hv).2 hq

private theorem allocWord_bind {w wCell maxTotal : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : Store.Prog σ Unit} {qs : SplitTape.Prog Unit}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hpk : e.totalBits + wCell ≤ maxTotal)
    (hq : ∀ s', Rep (SplitTape.step wCell e .allocWord).1 s' →
      StoreTriple (σ := σ) w s' q
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e .allocWord).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e .allocWord).1 qs))
        F fun _ s'' => Rep ((SplitTape.spec wCell).clientState
          (SplitTape.step wCell e .allocWord).1 qs) s'') :
    StoreTriple (σ := σ) w s (ops.allocWord ctx >>= fun _ => q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call .allocWord >>= fun _ => qs)))
      F fun _ s'' => Rep ((SplitTape.spec wCell).clientState e
        (SplitTape.call .allocWord >>= fun _ => qs)) s'' :=
  splitCall_bind_unit (hc.allocWord_ok e s hrep hpk).2 hq

private theorem releaseWord_bind {w wCell maxTotal : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : Store.Prog σ Unit} {qs : SplitTape.Prog Unit}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : SplitTape.valid wCell e .releaseWord)
    (hq : ∀ s', Rep (SplitTape.step wCell e .releaseWord).1 s' →
      StoreTriple (σ := σ) w s' q
        ((SplitTape.spec wCell).totalCost opCost (SplitTape.step wCell e .releaseWord).1
          ((SplitTape.spec wCell).clientHistory (SplitTape.step wCell e .releaseWord).1 qs))
        F fun _ s'' => Rep ((SplitTape.spec wCell).clientState
          (SplitTape.step wCell e .releaseWord).1 qs) s'') :
    StoreTriple (σ := σ) w s (ops.releaseWord ctx >>= fun _ => q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e (SplitTape.call .releaseWord >>= fun _ => qs)))
      F fun _ s'' => Rep ((SplitTape.spec wCell).clientState e
        (SplitTape.call .releaseWord >>= fun _ => qs)) s'' :=
  splitCall_bind_unit (hc.releaseWord_ok e s hrep hv).2 hq

private theorem rmwBits_bind_res {α : Type} {w wCell : ℕ} {a : RmwBitsArgs} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : ℕ → Store.Prog σ α} {qs : ℕ → SplitTape.Prog α}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits a.off a.len a.mask a.val)))
    (hq : ∀ s', Rep ((SplitTape.spec wCell).clientState e
        (SplitTape.rmwBits a.off a.len a.mask a.val)) s' →
      StoreTriple (σ := σ) w s'
        (q ((SplitTape.spec wCell).clientResult e
          (SplitTape.rmwBits a.off a.len a.mask a.val)))
        ((SplitTape.spec wCell).totalCost opCost
          ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
          ((SplitTape.spec wCell).clientHistory
            ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
            (qs ((SplitTape.spec wCell).clientResult e
              (SplitTape.rmwBits a.off a.len a.mask a.val)))))
        F fun r s'' =>
          r = (SplitTape.spec wCell).clientResult
              ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
              (qs ((SplitTape.spec wCell).clientResult e
                (SplitTape.rmwBits a.off a.len a.mask a.val))) ∧
            Rep ((SplitTape.spec wCell).clientState
              ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
              (qs ((SplitTape.spec wCell).clientResult e
                (SplitTape.rmwBits a.off a.len a.mask a.val)))) s'') :
    StoreTriple (σ := σ) w s (rmwBitsProg ops.rmwBit (a, ctx) >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e
          (SplitTape.rmwBits a.off a.len a.mask a.val >>= qs)))
      F fun r s'' =>
        r = (SplitTape.spec wCell).clientResult e
            (SplitTape.rmwBits a.off a.len a.mask a.val >>= qs) ∧
          Rep ((SplitTape.spec wCell).clientState e
            (SplitTape.rmwBits a.off a.len a.mask a.val >>= qs)) s'' :=
  splitProg_bind_storeTriple
    (rmwBitsProg_storeTriple (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hrep hv)
    hq

private theorem rmwBits_bind {w wCell : ℕ} {a : RmwBitsArgs} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    {q : ℕ → Store.Prog σ Unit} {qs : ℕ → SplitTape.Prog Unit}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (SplitTape.rmwBits a.off a.len a.mask a.val)))
    (hq : ∀ s', Rep ((SplitTape.spec wCell).clientState e
        (SplitTape.rmwBits a.off a.len a.mask a.val)) s' →
      StoreTriple (σ := σ) w s'
        (q ((SplitTape.spec wCell).clientResult e
          (SplitTape.rmwBits a.off a.len a.mask a.val)))
        ((SplitTape.spec wCell).totalCost opCost
          ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
          ((SplitTape.spec wCell).clientHistory
            ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
            (qs ((SplitTape.spec wCell).clientResult e
              (SplitTape.rmwBits a.off a.len a.mask a.val)))))
        F fun _ s'' => Rep ((SplitTape.spec wCell).clientState
          ((SplitTape.spec wCell).clientState e (SplitTape.rmwBits a.off a.len a.mask a.val))
          (qs ((SplitTape.spec wCell).clientResult e
            (SplitTape.rmwBits a.off a.len a.mask a.val)))) s'') :
    StoreTriple (σ := σ) w s (rmwBitsProg ops.rmwBit (a, ctx) >>= q)
      ((SplitTape.spec wCell).totalCost opCost e
        ((SplitTape.spec wCell).clientHistory e
          (SplitTape.rmwBits a.off a.len a.mask a.val >>= qs)))
      F fun _ s'' =>
        Rep ((SplitTape.spec wCell).clientState e
          (SplitTape.rmwBits a.off a.len a.mask a.val >>= qs)) s'' :=
  splitProg_bind_unit
    (rmwBitsProg_storeTriple (fun _ _ _ _ _ h' hv' => (hc.rmwBit_ok _ _ _ _ _ h' hv').2) hrep hv)
    hq

/-- `StoreTriple` simulation for `unswapProg`. -/
theorem unswapProg_storeTriple {w K : ℕ} {a : SwapStageArgs} {sd : Seed a.wCell K}
    {ctx : Ctx} {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hinfo : a.info = SwapInfo.ofSeed a.wCell sd a.bitLen)
    (hc : ops.RmwContract safe w a.wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (unswap a.wCell sd a.bitLen))) :
    let p := unswap a.wCell sd a.bitLen
    StoreTriple (σ := σ) w s (unswapProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun r s' =>
        let buf : TailBuf := (SplitTape.spec a.wCell).clientResult e p
        r = (buf.lo, buf.hi) ∧ Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  have haux : StoreTriple (σ := σ) w s (unswapProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e
        ((SplitTape.spec a.wCell).clientHistory e
          (unswap a.wCell sd a.bitLen >>= fun b => pure (b.lo, b.hi))))
      F fun r s' =>
        r = (SplitTape.spec a.wCell).clientResult e
            (unswap a.wCell sd a.bitLen >>= fun b => pure (b.lo, b.hi)) ∧
          Rep ((SplitTape.spec a.wCell).clientState e
            (unswap a.wCell sd a.bitLen >>= fun b => pure (b.lo, b.hi))) s' := by
    rw [unswap_pair_eq]
    dsimp only [unswapProg, unswap] at hv ⊢
    simp only [Store.lowMaskProg, pure_bind]
    have hs1 : a.info.slot1 = sd.slot1 (a.bitLen / a.wCell) := congrArg SwapInfo.slot1 hinfo
    have hs2 : a.info.slot2 = sd.slot2 (a.bitLen / a.wCell) := congrArg SwapInfo.slot2 hinfo
    by_cases hsh : isShort a.wCell sd a.bitLen = true
    · simp only [ite_eq_left ((swapInfo_short_iff hinfo).mpr hsh), ite_eq_left hsh, hs1, hs2]
      simp only [hsh, ↓reduceIte, client_simps] at hv
      obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
      refine rmwBits_bind_res (a := ⟨0, a.wCell, 0, 0⟩) hc hrep hv1 fun _ hr1 =>
        rmwBits_bind_res (a := ⟨a.wCell, a.bitLen % a.wCell, 0, 0⟩) hc hr1 hv2 fun _ hr2 =>
          rmwWord_bind_res hc hr2 hv3.1 fun _ hr3 =>
            rmwWord_bind_res hc hr3 hv4.1 fun _ hr4 => StoreTriple.pure ?_
      simp only [client_simps]
      exact ⟨trivial, hr4⟩
    · simp only [ite_eq_right (fun h => hsh ((swapInfo_short_iff hinfo).mp h)),
        ite_eq_right hsh, hs1]
      simp only [hsh, Bool.false_eq_true, ↓reduceIte, client_simps] at hv
      obtain ⟨hv1, hv2, -⟩ := hv
      refine rmwBits_bind_res (a := ⟨0, a.bitLen % a.wCell, 0, 0⟩) hc hrep hv1 fun _ hr1 =>
        rmwWord_bind_res hc hr1 hv2.1 fun _ hr2 => StoreTriple.pure ?_
      simp only [client_simps]
      exact ⟨trivial, hr2⟩
  simpa only [client_simps, List.append_nil] using haux

/-- Paired four-stage `forRangeFoldSafe` and `StoreTriple` simulation for `resizeTapesProg`. -/
theorem resizeTapes_stages {w wCell maxTotal : ℕ} {a : TapeLensArgs} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)))
    (hpk : SplitTape.peakBits wCell (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1) e ≤ maxTotal) :
    let p1 := SplitTape.repeatProg (SplitTape.call .releaseWord) (a.lw0 - a.lw1)
    let p2 := SplitTape.repeatProg (SplitTape.call .releaseBit) (a.lb0 - a.lb1)
    let p3 := SplitTape.repeatProg (SplitTape.call .allocWord) (a.lw1 - a.lw0)
    let p4 := SplitTape.repeatProg (SplitTape.call .allocBit) (a.lb1 - a.lb0)
    let e1 := (SplitTape.spec wCell).clientState e p1
    let e2 := (SplitTape.spec wCell).clientState e1 p2
    let e3 := (SplitTape.spec wCell).clientState e2 p3
    let s1 := (Store.spec σ 0).clientState s (repeatOpProg ops.releaseWord (ctx, a.lw0 - a.lw1))
    let s2 := (Store.spec σ 0).clientState s1 (repeatOpProg ops.releaseBit (ctx, a.lb0 - a.lb1))
    let s3 := (Store.spec σ 0).clientState s2 (repeatOpProg ops.allocWord (ctx, a.lw1 - a.lw0))
    (Store.forRangeFoldSafe (fun ((c, _), _) => ops.releaseWord c)
        (fun w' ((c, _), _) t => safe.releaseWord w' c t) w ctx (a.lw0 - a.lw1) () s ∧
      StoreTriple (σ := σ) w s (repeatOpProg ops.releaseWord (ctx, a.lw0 - a.lw1))
        ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p1))
        F fun _ s' => Rep e1 s') ∧
    (Store.forRangeFoldSafe (fun ((c, _), _) => ops.releaseBit c)
        (fun w' ((c, _), _) t => safe.releaseBit w' c t) w ctx (a.lb0 - a.lb1) () s1 ∧
      StoreTriple (σ := σ) w s1 (repeatOpProg ops.releaseBit (ctx, a.lb0 - a.lb1))
        ((SplitTape.spec wCell).totalCost opCost e1 ((SplitTape.spec wCell).clientHistory e1 p2))
        F fun _ s' => Rep e2 s') ∧
    (Store.forRangeFoldSafe (fun ((c, _), _) => ops.allocWord c)
        (fun w' ((c, _), _) t => safe.allocWord w' c t) w ctx (a.lw1 - a.lw0) () s2 ∧
      StoreTriple (σ := σ) w s2 (repeatOpProg ops.allocWord (ctx, a.lw1 - a.lw0))
        ((SplitTape.spec wCell).totalCost opCost e2 ((SplitTape.spec wCell).clientHistory e2 p3))
        F fun _ s' => Rep e3 s') ∧
    (Store.forRangeFoldSafe (fun ((c, _), _) => ops.allocBit c)
        (fun w' ((c, _), _) t => safe.allocBit w' c t) w ctx (a.lb1 - a.lb0) () s3 ∧
      StoreTriple (σ := σ) w s3 (repeatOpProg ops.allocBit (ctx, a.lb1 - a.lb0))
        ((SplitTape.spec wCell).totalCost opCost e3 ((SplitTape.spec wCell).clientHistory e3 p4))
        F fun _ s' => Rep ((SplitTape.spec wCell).clientState e3 p4) s') := by
  dsimp only [resizeTapes] at hv hpk
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpk
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
  have h1 := repeatOpProg_storeTriple (stepSpec := SplitTape.call .releaseWord)
    (fun e' s' hr' hv' _ =>
      let hok := hc.releaseWord_ok e' s' hr' hv'.1
      ⟨hok.1, by
        rw [splitCall_totalCost]
        exact hok.2⟩)
    hrep hv1 le_rfl
  have hs1 := Store.post_of_storeTriple h1.2
  have h2 := repeatOpProg_storeTriple (stepSpec := SplitTape.call .releaseBit)
    (fun e' s' hr' hv' _ =>
      let hok := hc.releaseBit_ok e' s' hr' hv'.1
      ⟨hok.1, by
        rw [splitCall_totalCost]
        exact hok.2⟩)
    hs1 hv2 le_rfl
  have hs2 := Store.post_of_storeTriple h2.2
  have h3 := repeatOpProg_storeTriple (stepSpec := SplitTape.call .allocWord)
    (fun e' s' hr' _ hpk' => by
      rw [SplitTape.peakBits_call, step_allocWord_totalBits] at hpk'
      have hok := hc.allocWord_ok e' s' hr' ((Nat.le_max_right _ _).trans hpk')
      exact ⟨hok.1, by
        rw [splitCall_totalCost]
        exact hok.2⟩)
    hs2 hv3 ((Nat.le_max_left _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hpk)))
  have hs3 := Store.post_of_storeTriple h3.2
  have h4 := repeatOpProg_storeTriple (stepSpec := SplitTape.call .allocBit)
    (fun e' s' hr' hv' hpk' => by
      rw [SplitTape.peakBits_call, step_allocBit_totalBits e' hv'.1] at hpk'
      have hok := hc.allocBit_ok e' s' hr' hv'.1 ((Nat.le_max_right _ _).trans hpk')
      exact ⟨hok.1, by
        rw [splitCall_totalCost]
        exact hok.2⟩)
    hs3 hv4 ((Nat.le_max_right _ _).trans
      ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hpk)))
  exact ⟨h1, h2, h3, h4⟩

/-- `StoreTriple` simulation for `resizeTapesProg`. -/
theorem resizeTapesProg_storeTriple {w wCell maxTotal : ℕ} {a : TapeLensArgs} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (hc : ops.Contract safe w wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e
      ((SplitTape.spec wCell).clientHistory e (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1)))
    (hpk : SplitTape.peakBits wCell (resizeTapes a.lw0 a.lb0 a.lw1 a.lb1) e ≤ maxTotal) :
    let p := resizeTapes a.lw0 a.lb0 a.lw1 a.lb1
    StoreTriple (σ := σ) w s (resizeTapesProg ops (a, ctx))
      ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec wCell).clientState e p) s' := by
  obtain ⟨h1, h2, h3, h4⟩ := resizeTapes_stages hc hrep hv hpk
  dsimp only [resizeTapesProg, resizeTapes]
  simp only [client_simps, pure_bind, Store.satSubProg_eq]
  exact Store.storeTriple_bind_client h1.2
    (Store.storeTriple_bind_client h2.2 (Store.storeTriple_bind_client h3.2 h4.2))

private theorem splitCall_rmwWord_result {wCell : ℕ} (e : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.spec wCell).clientResult e (SplitTape.call (.rmwWord i m v)) =
      (SplitTape.step wCell e (.rmwWord i m v)).2 := rfl

private theorem splitCall_rmwWord_state {wCell : ℕ} (e : SplitTape.State wCell) (i m v : ℕ) :
    (SplitTape.spec wCell).clientState e (SplitTape.call (.rmwWord i m v)) =
      (SplitTape.step wCell e (.rmwWord i m v)).1 := rfl

private theorem reswapProg_storeTriple {w K : ℕ} {a : SwapStageArgs} {buf : ℕ × ℕ}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hinfo : a.info = SwapInfo.ofSeed a.wCell sd a.bitLen)
    (hc : ops.RmwContract safe w a.wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (reswap a.wCell sd a.bitLen ⟨buf.1, buf.2⟩))) :
    let p := reswap a.wCell sd a.bitLen ⟨buf.1, buf.2⟩
    StoreTriple (σ := σ) w s (reswapProg ops ((a, buf), ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  dsimp only [reswapProg, reswap] at hv ⊢
  simp only [Store.lowMaskProg, pure_bind]
  by_cases hsh : isShort a.wCell sd a.bitLen = true
  · simp only [ite_eq_left ((swapInfo_short_iff hinfo).mpr hsh), ite_eq_left hsh,
      congrArg SwapInfo.slot1 hinfo, congrArg SwapInfo.slot2 hinfo]
    simp only [hsh, ↓reduceIte, client_simps] at hv
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    refine rmwWord_bind hc hrep hv1.1 fun _ h1 => rmwWord_bind hc h1 hv2.1 fun _ h2 => ?_
    rw [splitCall_rmwWord_result, splitCall_rmwWord_state] at hv3 hv4
    rw [splitCall_rmwWord_result, splitCall_rmwWord_state] at hv4
    exact rmwBits_bind hc h2 hv3 fun _ h3 =>
      rmwBits_bind hc h3 hv4 fun _ h4 => StoreTriple.pure h4
  · simp only [ite_eq_right (fun h => hsh ((swapInfo_short_iff hinfo).mp h)),
      ite_eq_right hsh, congrArg SwapInfo.slot1 hinfo]
    simp only [hsh, Bool.false_eq_true, ↓reduceIte, client_simps] at hv
    obtain ⟨hv1, hv2, -⟩ := hv
    refine rmwWord_bind hc hrep hv1.1 fun _ h1 => ?_
    rw [splitCall_rmwWord_result, splitCall_rmwWord_state] at hv2
    exact rmwBits_bind hc h1 hv2 fun _ h2 => StoreTriple.pure h2

/-- Conditional `StoreTriple` simulation for `ops.rmwWord`. -/
theorem ite_rmwWord_storeTriple {w wCell : ℕ} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State wCell → SplitOp → ℕ}
    {Rep : SplitTape.State wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State wCell} {s : AddressSpaceStore ι}
    (c : Prop) [Decidable c] {i m v : ℕ}
    (hc : ops.RmwContract safe w wCell ctx F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec wCell).ValidHistory e ((SplitTape.spec wCell).clientHistory e
      (if c then SplitTape.call (.rmwWord i m v) else pure 0))) :
    let ps := if c then SplitTape.call (.rmwWord i m v) else pure 0
    StoreTriple (σ := σ) w s (if c then ops.rmwWord (ctx, ⟨i, m, v⟩) else pure 0)
      ((SplitTape.spec wCell).totalCost opCost e ((SplitTape.spec wCell).clientHistory e ps)) F
      fun r s' => r = (SplitTape.spec wCell).clientResult e ps ∧
        Rep ((SplitTape.spec wCell).clientState e ps) s' := by
  by_cases h : c
  · simp only [ite_eq_left h] at hv ⊢
    rw [splitCall_totalCost]
    exact (hc.rmwWord_ok e s i m v hrep hv.1).2
  · simp only [ite_eq_right h, StateTransitionSpec.clientHistory_pure,
      StateTransitionSpec.totalCost_nil, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure]
    exact StoreTriple.pure ⟨rfl, hrep⟩

/-- Flatten `slowResize` into a sequential bind chain without branch-splitting its tail. -/
theorem slowResize_eq_bind {wCell K : ℕ} (sd : Seed wCell K) (M M' : ℕ) :
    let lw0 := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M
    let lb0 := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M
    let lw1 := Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M'
    let lb1 := Cslib.DataStructure.Succinct.RandomSwap.bitLen wCell sd M'
    slowResize wCell sd M M' =
      (unswap wCell sd M >>= fun buf =>
        (if lw1 < lw0 then SplitTape.call (.rmwWord (lw0 - 1) 0 0) else pure 0) >>= fun wPrev =>
          resizeTapes lw0 lb0 lw1 lb1 >>= fun _ =>
            (if lw0 < lw1 then SplitTape.call (.rmwWord lw0 (2 ^ wCell - 1) buf.lo) else pure 0) >>=
              fun _ => reswap wCell sd M'
                ⟨Cslib.DataStructure.Succinct.RandomSwap.origSlotFrom lw0 wPrev buf lw1 &&&
                    (2 ^ slotWidth wCell M' lw1 - 1),
                  Cslib.DataStructure.Succinct.RandomSwap.origSlotFrom lw0 wPrev buf (lw1 + 1) &&&
                    (2 ^ slotWidth wCell M' (lw1 + 1) - 1)⟩) := by
  dsimp only [slowResize]
  by_cases h1 : Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M' <
      Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M <;>
    by_cases h2 : Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M <
        Cslib.DataStructure.Succinct.RandomSwap.wordLen wCell sd M' <;>
      simp only [h1, h2, ↓reduceIte]

omit [DecidableEq ι] in
private theorem slowResizeProg_eq_bind (ops : SplitOps σ Ctx) {K : ℕ} (a : ResizeInfoArgs)
    (sd : Seed a.wCell K) (ctx : Ctx)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen) :
    let lw0 := Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.oldLen
    let lb0 := Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.oldLen
    let lw1 := Cslib.DataStructure.Succinct.RandomSwap.wordLen a.wCell sd a.newLen
    let lb1 := Cslib.DataStructure.Succinct.RandomSwap.bitLen a.wCell sd a.newLen
    let full := 2 ^ a.wCell - 1
    let lo1 := 2 ^ (a.newLen % a.wCell) - 1
    let m0 := if a.newInfo.shortFlag = 1 then full else lo1
    let m1 := if a.newInfo.shortFlag = 1 then lo1 else 0
    slowResizeProg ops (a, ctx) =
      (unswapProg ops (⟨a.wCell, a.oldLen, a.oldInfo⟩, ctx) >>= fun buf =>
        (if lw1 < lw0 then ops.rmwWord (ctx, ⟨lw0 - 1, 0, 0⟩) else pure 0) >>= fun wPrev =>
          resizeTapesProg ops (⟨lw0, lb0, lw1, lb1⟩, ctx) >>= fun _ =>
            (if lw0 < lw1 then ops.rmwWord (ctx, ⟨lw0, full, buf.1⟩) else pure 0) >>= fun _ =>
              reswapProg ops ((⟨a.wCell, a.newLen, a.newInfo⟩,
                (Cslib.DataStructure.Succinct.RandomSwap.origSlotFrom lw0 wPrev ⟨buf.1, buf.2⟩
                    lw1 &&& m0,
                  Cslib.DataStructure.Succinct.RandomSwap.origSlotFrom lw0 wPrev ⟨buf.1, buf.2⟩
                    (lw1 + 1) &&& m1)), ctx)) := by
  dsimp only [slowResizeProg]
  simp only [Store.lowMaskProg, pure_bind, origSlotProg_eq]
  rw [congrArg SwapInfo.wordLen hi0, congrArg SwapInfo.bitLen hi0,
    congrArg SwapInfo.wordLen hi1, congrArg SwapInfo.bitLen hi1]
  dsimp only [SwapInfo.ofSeed]
  split_ifs <;> simp only [pure_bind]

private theorem slowResizeProg_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw1 : 1 ≤ a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (slowResize a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (slowResize a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let p := slowResize a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (slowResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  rw [slowResize_eq_bind] at hv hpk ⊢
  rw [slowResizeProg_eq_bind ops a sd ctx hi0 hi1]
  simp only [client_simps, SplitTape.peakBits_bind] at hv hpk ⊢
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  have hpk3 := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans
    ((Nat.le_max_right _ _).trans hpk))
  refine Store.storeTriple_bind_same (unswapProg_storeTriple hi0 hc.toRmwContract hrep hv1)
    (fun buf s1 ⟨hb, hs1⟩ => ?_) le_rfl
  rw [hb]
  refine Store.storeTriple_bind_same (ite_rmwWord_storeTriple _ hc.toRmwContract hs1 hv2)
    (fun wPrev s2 ⟨hw, hs2⟩ => ?_) le_rfl
  rw [hw]
  refine Store.storeTriple_bind_same (resizeTapesProg_storeTriple hc hs2 hv3 hpk3)
    (fun _ s3 hs3 => Store.storeTriple_bind_same
      (ite_rmwWord_storeTriple _ hc.toRmwContract hs3 hv4)
      (fun _ s4 ⟨_, hs4⟩ => ?_) le_rfl) le_rfl
  obtain ⟨hm0, hm1⟩ := slowResize_ite_masks_eq hw1 sd hi1
  rw [hm0, hm1]
  simpa only [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind] using
    reswapProg_storeTriple hi1 hc.toRmwContract hs4 hv5

private theorem fastWordGrow_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw1 : 1 ≤ a.wCell)
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hgrow : a.newLen = a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (fastWordResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  dsimp only [fastWordResizeProg, resizeClient] at hv hpk ⊢
  rw [hfast] at hv hpk ⊢
  simp only [↓reduceIte, ite_eq_right hne1, ite_eq_right hne2] at hv hpk ⊢
  simp only [Store.lowMaskProg, pure_bind, hgrow,
    ite_eq_left (by omega : a.oldLen < a.oldLen + a.wCell),
    ite_eq_left (by omega : a.oldLen + a.wCell - a.oldLen = a.wCell), ↓reduceIte] at hv hpk ⊢
  by_cases hsh : isShort a.wCell sd a.oldLen = true
  · have hwlm : a.oldInfo.wordLen = a.oldLen / a.wCell - 1 := by
      rw [hi0]
      simp only [SwapInfo.ofSeed, Cslib.DataStructure.Succinct.RandomSwap.wordLen, hsh, ↓reduceIte]
    simp only [ite_eq_left ((swapInfo_short_iff hi0).mpr hsh), congrArg SwapInfo.slot1 hi0,
      congrArg SwapInfo.slot2 hi0, hwlm]
    rw [ite_eq_left hsh] at hv hpk ⊢
    simp only [client_simps] at hv
    rw [SplitTape.peakBits_bind, SplitTape.peakBits_bind] at hpk
    obtain ⟨hv1, hv2, _, hv4, -⟩ := hv
    exact rmwWord_bind hc.toRmwContract hrep hv1.1 fun _ hs1' =>
      rmwWord_bind hc.toRmwContract hs1' hv2.1 fun _ hs2' =>
        allocWord_bind hc hs2' (peakBits_allocWord_le ((Nat.le_max_right _ _).trans
          ((Nat.le_max_right _ _).trans hpk))) fun _ hs3' =>
          rmwWord_pure hc.toRmwContract hs3' hv4.1
  · simp only [ite_eq_right (fun h => hsh ((swapInfo_short_iff hi0).mp h)),
      congrArg SwapInfo.slot1 hi0]
    rw [ite_eq_right hsh] at hv hpk ⊢
    simp only [client_simps] at hv
    rw [SplitTape.peakBits_bind] at hpk
    obtain ⟨hv1, _, hv3, -⟩ := hv
    exact rmwWord_bind hc.toRmwContract hrep hv1.1 fun _ hs1' => allocWord_bind hc hs1'
      (peakBits_allocWord_le ((Nat.le_max_right _ _).trans hpk)) fun _ hs2' =>
      rmwWord_pure hc.toRmwContract hs2' hv3.1

omit [DecidableEq ι] in
/-- Reduce `fastWordResizeProg` to the shrink branch when `a.newLen ≠ a.oldLen + a.wCell`. -/
theorem fastWordResizeProg_shrink_eq (ops : SplitOps σ Ctx) (a : ResizeInfoArgs)
    (ctx : Ctx) (hngrow : a.newLen ≠ a.oldLen + a.wCell) :
    fastWordResizeProg ops (a, ctx) =
      (if a.oldInfo.shortFlag = 1 then do
        let prev ← ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 2, 0, 0⟩)
        let _ ← ops.releaseWord ctx
        let oldLast ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ a.wCell - 1, prev⟩)
        let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot2, 2 ^ (a.oldLen % a.wCell) - 1, oldLast⟩)
        pure ()
      else do
        let last ← ops.rmwWord (ctx, ⟨a.oldLen / a.wCell - 1, 0, 0⟩)
        let _ ← ops.releaseWord ctx
        let _ ← ops.rmwWord (ctx, ⟨a.oldInfo.slot1, 2 ^ (a.oldLen % a.wCell) - 1, last⟩)
        pure ()) := by
  dsimp only [fastWordResizeProg]
  by_cases hlt : a.oldLen < a.newLen
  · have hne : a.newLen - a.oldLen ≠ a.wCell := fun he => hngrow (by omega)
    simp only [ite_eq_left hlt, ite_eq_right hne, Store.lowMaskProg, Store.satSubProg_eq,
      pure_bind, Nat.zero_ne_one, ↓reduceIte]
  · simp only [ite_eq_right hlt, Store.lowMaskProg, Store.satSubProg_eq, pure_bind, Nat.zero_ne_one,
      ↓reduceIte]

private theorem fastWordShrink_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1)
    (hngrow : a.newLen ≠ a.oldLen + a.wCell)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen))) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (fastWordResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  rw [fastWordResizeProg_shrink_eq ops a ctx hngrow]
  dsimp only [resizeClient] at hv ⊢
  rw [hfast] at hv ⊢
  simp only [↓reduceIte, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hngrow] at hv ⊢
  by_cases hsh : isShort a.wCell sd a.oldLen = true
  · simp only [ite_eq_left ((swapInfo_short_iff hi0).mpr hsh),
      congrArg SwapInfo.slot1 hi0, congrArg SwapInfo.slot2 hi0, ite_eq_left hsh] at hv ⊢
    simp only [client_simps] at hv
    obtain ⟨hv1, hv2, hv3, hv4, -⟩ := hv
    exact rmwWord_bind hc.toRmwContract hrep hv1.1 fun _ hs1' =>
      releaseWord_bind hc hs1' hv2.1 fun _ hs2' =>
        rmwWord_bind hc.toRmwContract hs2' hv3.1 fun _ hs3' =>
          rmwWord_pure hc.toRmwContract hs3' hv4.1
  · simp only [ite_eq_right (fun h => hsh ((swapInfo_short_iff hi0).mp h)),
      congrArg SwapInfo.slot1 hi0, ite_eq_right hsh] at hv ⊢
    simp only [client_simps] at hv
    obtain ⟨hv1, hv2, hv3, -⟩ := hv
    exact rmwWord_bind hc.toRmwContract hrep hv1.1 fun _ hs1' =>
      releaseWord_bind hc hs1' hv2.1 fun _ hs2' =>
        rmwWord_pure hc.toRmwContract hs2' hv3.1

omit [DecidableEq ι] in
/-- Reduce `fastResizeProg` to `fastWordResizeProg` when neither length changes by `1`. -/
theorem fastResizeProg_word_eq (ops : SplitOps σ Ctx) (a : ResizeInfoArgs) (ctx : Ctx)
    (hne1 : a.newLen ≠ a.oldLen + 1) (hne2 : a.oldLen ≠ a.newLen + 1) :
    fastResizeProg ops (a, ctx) = fastWordResizeProg ops (a, ctx) := by
  dsimp only [fastResizeProg]
  by_cases h1 : a.oldLen < a.newLen
  · have hne : a.newLen - a.oldLen ≠ 1 := by omega
    have hlt2 : ¬ a.newLen < a.oldLen := by omega
    simp only [ite_eq_left h1, ite_eq_right hne, ite_eq_right hlt2, pure_bind,
      Nat.zero_ne_one, ↓reduceIte]
  · by_cases h2 : a.newLen < a.oldLen
    · have hne : a.oldLen - a.newLen ≠ 1 := by omega
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right hne, pure_bind,
        Nat.zero_ne_one, ↓reduceIte]
    · simp only [ite_eq_right h1, ite_eq_right h2, pure_bind, Nat.zero_ne_one, ↓reduceIte]

private theorem fastResizeProg_add1_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true) (ha1 : a.newLen = a.oldLen + 1)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (fastResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  dsimp only [fastResizeProg, resizeClient] at hv hpk ⊢
  rw [hfast, ite_eq_left ha1] at hv hpk ⊢
  simp only [ite_eq_left (by omega : a.oldLen < a.newLen),
    ite_eq_left (by omega : a.newLen - a.oldLen = 1),
    ite_eq_right (by omega : ¬ a.newLen < a.oldLen), pure_bind,
    congrArg SwapInfo.bitLen hi0, ↓reduceIte] at hv hpk ⊢
  let g : ℕ → Store.Prog σ Unit := fun slot =>
    ops.rmwWord (ctx, ⟨slot, 1 <<< (a.oldLen % a.wCell), 0⟩) >>= fun old =>
      ops.allocBit ctx >>= fun _ => ops.rmwBit (ctx,
        ⟨(SwapInfo.ofSeed a.wCell sd a.oldLen).bitLen, 1,
          (old >>> (a.oldLen % a.wCell)) &&& 1⟩) >>= fun _ => pure ()
  change StoreTriple w s (if a.oldInfo.shortFlag = 1 then g a.oldInfo.slot2 else g a.oldInfo.slot1)
    _ F _
  rw [← apply_ite g, swapInfo_ite_slot_eq hi0]
  dsimp only [g]
  simp only [client_simps] at hv
  rw [SplitTape.peakBits_bind] at hpk
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  exact rmwWord_bind hc.toRmwContract hrep hv1.1 fun s1 hs1 => splitCall_bind_unit (hc.allocBit_ok
    _ s1 hs1 hv2.1 (peakBits_allocBit_le hv2.1 ((Nat.le_max_right _ _).trans hpk))).2 fun _ hs2 =>
    rmwBit_bind hc.toRmwContract hs2 hv3.1 fun _ hs3 => StoreTriple.pure hs3

private theorem fastResizeProg_sub1_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (ha1 : a.newLen ≠ a.oldLen + 1) (hs1_c : a.oldLen = a.newLen + 1)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen))) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (fastResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  dsimp only [fastResizeProg, resizeClient] at hv ⊢
  rw [hfast, ite_eq_right ha1, ite_eq_left hs1_c] at hv ⊢
  simp only [ite_eq_right (by omega : ¬ a.oldLen < a.newLen),
    ite_eq_left (by omega : a.newLen < a.oldLen),
    ite_eq_left (by omega : a.oldLen - a.newLen = 1), pure_bind, Nat.zero_ne_one,
    congrArg SwapInfo.bitLen hi1, ↓reduceIte] at hv ⊢
  let g : ℕ → Store.Prog σ Unit := fun slot =>
    ops.rmwBit (ctx, ⟨(SwapInfo.ofSeed a.wCell sd a.newLen).bitLen, 0, 0⟩) >>= fun b =>
      ops.releaseBit ctx >>= fun _ => ops.rmwWord (ctx,
        ⟨slot, 1 <<< (a.newLen % a.wCell), b <<< (a.newLen % a.wCell)⟩) >>= fun _ => pure ()
  change StoreTriple w s (if a.newInfo.shortFlag = 1 then g a.newInfo.slot2 else g a.newInfo.slot1)
    _ F _
  rw [← apply_ite g, swapInfo_ite_slot_eq hi1]
  dsimp only [g]
  simp only [client_simps] at hv
  obtain ⟨hv1, hv2, hv3, -⟩ := hv
  exact rmwBit_bind hc.toRmwContract hrep hv1.1 fun s1 hs1 =>
    splitCall_bind_unit (hc.releaseBit_ok _ s1 hs1 hv2.1).2 fun _ hs2 =>
      rmwWord_pure hc.toRmwContract hs2 hv3.1

private theorem fastResizeProg_storeTriple {w K maxTotal : ℕ} {a : ResizeInfoArgs}
    {sd : Seed a.wCell K} {ctx : Ctx} {F : StoreFootprint ι}
    {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw1 : 1 ≤ a.wCell)
    (hfast : isFastResize a.wCell sd a.oldLen a.newLen = true)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    StoreTriple (σ := σ) w s (fastResizeProg ops (a, ctx))
      ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
      F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  by_cases ha1 : a.newLen = a.oldLen + 1
  · exact fastResizeProg_add1_storeTriple hfast ha1 hi0 hc hrep hv hpk
  · by_cases hs1_c : a.oldLen = a.newLen + 1
    · exact fastResizeProg_sub1_storeTriple hfast ha1 hs1_c hi1 hc hrep hv
    · rw [fastResizeProg_word_eq ops a ctx ha1 hs1_c]
      by_cases hgrow : a.newLen = a.oldLen + a.wCell
      · exact fastWordGrow_storeTriple hw1 hfast ha1 hs1_c hgrow hi0 hc hrep hv hpk
      · exact fastWordShrink_storeTriple hfast ha1 hs1_c hgrow hi0 hc hrep hv

end StageSim

/-- Paired `ResizeFromInfoPre` and `StoreTriple` simulation for `resizeFromInfoProg`, certifying
at most `totalCost` store steps. -/
theorem resizeFromInfoProg_storeTriple {ι : Type u} [DecidableEq ι] {σ : AddressSpaceSig ι}
    {Ctx : Type} {ops : SplitOps σ Ctx} {safe : SplitOps.Safe ι Ctx}
    {w K maxTotal : ℕ} {a : ResizeInfoArgs} {sd : Seed a.wCell K} {ctx : Ctx}
    {F : StoreFootprint ι} {opCost : SplitTape.State a.wCell → SplitOp → ℕ}
    {Rep : SplitTape.State a.wCell → AddressSpaceStore ι → Prop}
    {e : SplitTape.State a.wCell} {s : AddressSpaceStore ι}
    (hw2 : 2 ≤ a.wCell) (hwc : a.wCell ≤ w)
    (hi0 : a.oldInfo = SwapInfo.ofSeed a.wCell sd a.oldLen)
    (hi1 : a.newInfo = SwapInfo.ofSeed a.wCell sd a.newLen)
    (hc : ops.Contract safe w a.wCell ctx maxTotal F opCost Rep) (hrep : Rep e s)
    (hv : (SplitTape.spec a.wCell).ValidHistory e
      ((SplitTape.spec a.wCell).clientHistory e (resizeClient a.wCell sd a.oldLen a.newLen)))
    (hpk : SplitTape.peakBits a.wCell (resizeClient a.wCell sd a.oldLen a.newLen) e ≤ maxTotal) :
    let p := resizeClient a.wCell sd a.oldLen a.newLen
    ResizeFromInfoPre ops safe w (a, ctx) s ∧
      StoreTriple (σ := σ) w s (resizeFromInfoProg ops (a, ctx))
        ((SplitTape.spec a.wCell).totalCost opCost e ((SplitTape.spec a.wCell).clientHistory e p))
        F fun _ s' => Rep ((SplitTape.spec a.wCell).clientState e p) s' := by
  refine ⟨⟨K, maxTotal, sd, F, opCost, Rep, e, hw2, hwc, hi0, hi1, hc, hrep, hv, hpk⟩, ?_⟩
  dsimp only [resizeFromInfoProg]
  rw [congrArg SwapInfo.scale hi0, congrArg SwapInfo.scale hi1,
    congrArg SwapInfo.shortFlag hi0, congrArg SwapInfo.shortFlag hi1]
  change StoreTriple w s (fastFlagProg (σ := σ) ⟨a.wCell, a.oldLen, a.newLen,
    (sd.scaleIdx (a.oldLen / a.wCell)).val, (sd.scaleIdx (a.newLen / a.wCell)).val,
    (isShort a.wCell sd a.oldLen).toNat, (isShort a.wCell sd a.newLen).toNat⟩ >>= fun fast => _)
    _ F _
  rw [fastFlagProg_eq sd a.oldLen a.newLen, pure_bind]
  by_cases hf : isFastResize a.wCell sd a.oldLen a.newLen = true
  · simp only [hf, Bool.toNat_true, ↓reduceIte]
    exact fastResizeProg_storeTriple (by omega) hf hi0 hi1 hc hrep hv hpk
  · simp only [hf, Bool.toNat_false, zero_ne_one, ↓reduceIte]
    have hs := slowResizeProg_storeTriple (by omega) hi0 hi1 hc hrep
      (by simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hv)
      (by simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hpk)
    simpa only [resizeClient, hf, Bool.false_eq_true, ↓reduceIte] using hs

private inductive TwoPort where
  | words
  | bits
  deriving DecidableEq

private def twoSig : AddressSpaceSig TwoPort := fun _ => .readWrite .full

private def twoRmw (q : TwoPort) (x : ℕ × RmwOpArgs) : Store.Prog twoSig ℕ := do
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
      StoreTriple (σ := twoSig) w s (twoRmw q (wCell, ⟨i, m, v⟩)) 2 twoFp fun r s' =>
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
    AddressSpace.write?_eq_some.mpr ⟨hi, hnv, rfl⟩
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
      StoreTriple (σ := twoSig) w s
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
      StoreTriple (σ := twoSig) w s (Store.shrink q rfl) 1 twoFp fun _ s' => TwoRep e' s' := by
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
      StoreTriple (σ := twoSig) w s (twoRmw .words (wCell, ⟨i, m, v⟩)) 2 twoFp fun r s' =>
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
      StoreTriple (σ := twoSig) w s (twoRmw .bits (wCell, ⟨p, m, v⟩)) 2 twoFp fun r s' =>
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
      rw [hrep.1, AddressSpace.push_zero_getD, e.words_width,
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
      rw [hrep.1, AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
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
      rw [hrep.2, AddressSpace.push_zero_getD, e.bits_width,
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
      rw [hrep.2, AddressSpace.pop?_eq_some.mpr ⟨hv, rfl⟩, Option.getD_some,
        SplitTape.step_releaseBit_bits e hv]
      exact Cslib.WordRAM.AddressSpace.ext e.bits_width rfl rfl
    exact two_shrink_ok .bits hrep (hrep.2 ▸ (hv : 1 ≤ (e.store .bits).frontier)) hst
      (by rw [SplitTape.step_releaseBit_bits e hv, hrep.2, e.bits_width])
      (two_rep_update .bits hrep (fun h => absurd h (by decide)) (fun _ => ⟨rfl, rfl⟩))
      (hst ▸ (SplitTape.step wCell e .releaseBit).1.bounded .bits)

/-- Non-vacuity witness instantiating `SplitOps.Contract`, `ResizeFromInfoPre`, and
`resizeFromInfoProg_storeTriple` at `w = 4, wCell = 4, M = 5 -> 6`. -/
private example :
    let sd : Seed 4 0 := default
    let e := SplitTape.State.ofFlatBits 4 1 1 (by decide) (fun _ => false)
    let s0 : AddressSpaceStore TwoPort := fun
      | .words => e.store .words
      | .bits => e.store .bits
    let a : ResizeInfoArgs := ⟨4, 5, 6, SwapInfo.ofSeed 4 sd 5, SwapInfo.ofSeed 4 sd 6⟩
    twoOps.Contract twoSafe 4 4 4 6 twoFp twoOpCost TwoRep ∧
      ResizeFromInfoPre twoOps twoSafe 4 (a, 4) s0 ∧
      StoreTriple (σ := twoSig) 4 s0 (resizeFromInfoProg twoOps (a, 4))
        ((SplitTape.spec 4).totalCost twoOpCost e
          ((SplitTape.spec 4).clientHistory e (resizeClient 4 sd 5 6)))
        twoFp fun _ s' => TwoRep ((SplitTape.spec 4).clientState e (resizeClient 4 sd 5 6)) s' := by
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
    have hcs (s' : SplitTape.State 4) (o : SplitOp) :
        (SplitTape.spec 4).clientState s' (SplitTape.call o) = (SplitTape.step 4 s' o).1 := rfl
    have hpure : ∀ s', SplitTape.peakBits 4 (pure ()) s' = s'.totalBits := fun _ => rfl
    have h1' : SplitTape.valid 4 (SplitTape.step 4 e (.rmwWord 0 (1 <<< (5 % 4)) 0)).1 .allocBit :=
      h1
    rw [hpure, hcs, hcs, hcs, step_rmwBit_totalBits, step_allocBit_totalBits _ h1',
      Cslib.DataStructure.Succinct.RandomSwap.step_rmwWord_totalBits,
      show e.totalBits = 5 by decide]
    decide
  have hc := twoOps_contract (by decide : 1 ≤ 4) le_rfl (by decide : 6 < 2 ^ 4)
  have htr := resizeFromInfoProg_storeTriple (ctx := 4) (a := a) (by decide) le_rfl rfl rfl
    hc (⟨rfl, rfl⟩ : TwoRep e s0) hv hpk
  exact ⟨hc, htr.1, htr.2⟩

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
