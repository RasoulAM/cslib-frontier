/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1LeafScan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-1 Single-Level Inner Scan for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Publicly re-exports `Pass1LeafScan.lean` (pure
`canonUnplacedDown` cardinalities and the leaf-scan loop) and provides the single inner-level
Pass-1 scan loop, shared item-prefix scan helpers, and closed non-vacuity witnesses (without
`TreeMemRep` or any `V ≤ 2 ^ w` bound on `Memory.FramedTriple`):

1. **Single inner-level scan loop (`§1`)**: `pass1InnerScanLoopProg` probes each item's `f1` field,
   skips already-assigned items (`f1 ≠ 0`), places the first `P.tableCap j` unassigned items of each
   level-`j` node (`2 ≤ j < P.depth`) with `packSlotCode`, and routes the rest upward via
   `pass1InnerOverflowProg`, with `RealizesBounded .exact` (`work = 0`) and cost
   `(296 + pass1EdgeCost P j) * len`.
2. **Closed non-vacuity witnesses (`§2`)**: two unconditional `private example`s exercise
   `pass1InnerScan_spec` at `U = V = 2 ^ (2 * L)`, `j = 2`, `len = P.tableCap 2 + 2` for
   `lvl0 = 1` and `lvl0 = 2`.

## Main definitions

* `SubtreeRebuild.Pass1InnerScanEnv`, `SubtreeRebuild.encPass1InnerScanEnv`: `20`-word runtime
  environment for `pass1InnerScanLoopProg` and its faithful register encoding.
* `SubtreeRebuild.pass1InnerScanLoopProg`, `SubtreeRebuild.Pass1InnerScanPre`,
  `SubtreeRebuild.Pass1InnerScanPost`: single inner-level scan loop, non-exposed safety domain, and
  postcondition.

## Main results

* `SubtreeRebuild.pass1_items_step`, `SubtreeRebuild.pass1_items_skip`,
  `SubtreeRebuild.pass1_f1_slot_bounds`: shared active/skip prefix-update lemmas and `f1`-field
  interval containment inside the `len`-record `canonicalItemBuf` prefix.
* `SubtreeRebuild.realizesBounded_pass1InnerScanLoop`, `SubtreeRebuild.pass1InnerScan_spec`: exact
  realization (`work = 0`) and pre-forest `Memory.FramedTriple` for `pass1InnerScanLoopProg`.

## Implementation notes

`pass1InnerScan_spec` requires only `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`) on its `Memory.FramedTriple`. The
two closing unconditional `private example`s exercise one skipped item, `P.tableCap 2` placed items,
and one overflow for both `lvl0 = 1` (`f1 = 0`) and `lvl0 = 2` (external slot code), together with
both `realizesBounded_pass1LeafScanLoop` and `realizesBounded_pass1InnerScanLoop`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Single Inner-Level Scan Loop -/

/-- `20`-word runtime environment for `pass1InnerScanLoopProg`. -/
structure Pass1InnerScanEnv where
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Packed subtree-item buffer environment (`5` words). -/
  buf : ItemBufEnv
  /-- Per-component slot-code shift width (`P.idBits lvl0 / 4`). -/
  qB : ℕ
  /-- Root level `lvl0` of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Current inner level `j` (`2 ≤ j < sw.depth`). -/
  level : ℕ
  /-- First level-`j` node index of the subtree (`subtreeBase P lvl0 subRoot j`). -/
  baseU : ℕ
  /-- Per-node storage-table capacity `P.tableCap j`. -/
  tableCap : ℕ
  deriving DecidableEq

/-- Faithful `20`-word register encoding of `Pass1InnerScanEnv`. -/
word_enc_structure encPass1InnerScanEnv : Pass1InnerScanEnv where
  sw : encStepWaitCtx, buf : encItemBufEnv, qB : wordWords, lvl0 : wordWords,
  level : wordWords, baseU : wordWords, tableCap : wordWords

instance : WordEncoding Pass1InnerScanEnv := ⟨20, encPass1InnerScanEnv⟩

private abbrev Pass1ScanAcc := (ℕ × ℕ) × ℕ

private def pass1InnerScanStepProg :
    (Pass1InnerScanEnv × ℕ) × Pass1ScanAcc → Memory.Prog Pass1ScanAcc
  | ((e, k), ((curU, placedU), extCur)) => do
    let f1 ← readBitsAtGenProg
      ⟨e.buf.streamBase, itemSlotBitOff e.buf k + e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩
    if f1 = 0 then
      let it ← readItemTupleGenProg (e.buf, k)
      let p0 ← resetCursorProg ((it.f3, curU), placedU)
      if p0 < e.tableCap then
        let code ← packSlotCodeGenProg ⟨e.qB, e.level, it.f3 - e.baseU, p0⟩
        writeItemNewCodeGenProg ((e.buf, k), code)
        pure ((it.f3, p0 + 1), extCur)
      else
        let ext' ← pass1InnerOverflowProg ⟨e.sw, e.buf, e.qB, e.lvl0, e.level, extCur, k, it⟩
        pure ((it.f3, p0 + 1), ext')
    else
      pure ((curU, placedU), extCur)

private def Pass1InnerScanStepPre (w : ℕ) :
    (Pass1InnerScanEnv × ℕ) × Pass1ScanAcc → Memory.State → Prop
  | ((e, k), ((curU, placedU), extCur)), s =>
    let f1 := readBitsAt e.buf.streamBase (itemSlotBitOff e.buf k + e.buf.fieldBits)
      e.buf.fieldBits e.buf.w s.mem
    let it := (Memory.spec 0).clientResult s (readItemTupleGenProg (e.buf, k))
    let s₁ := (Memory.spec 0).clientState s (readItemTupleGenProg (e.buf, k))
    let p0 := (Memory.spec 0).clientResult s₁ (resetCursorProg ((it.f3, curU), placedU))
    let s₂ := (Memory.spec 0).clientState s₁ (resetCursorProg ((it.f3, curU), placedU))
    ReadItemTuplePre w (e.buf, k) s ∧
    (f1 = 0 →
      Fits w (p0 + 1) ∧
      (p0 < e.tableCap →
        e.baseU ≤ it.f3 ∧
        Fits w (packSlotCode e.qB e.level (it.f3 - e.baseU) p0) ∧
        ReadItemTuplePre w (e.buf, k) s₂) ∧
      (¬ p0 < e.tableCap →
        Pass1InnerOverflowPre w ⟨e.sw, e.buf, e.qB, e.lvl0, e.level, extCur, k, it⟩ s₂))

private theorem realizesBounded_pass1InnerScanStep :
    RealizesBounded .exact pass1InnerScanStepProg WordEncoding.encode WordEncoding.encode
      Pass1InnerScanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_readItemTupleGen,
    realizesBounded_resetCursor, realizesBounded_packSlotCodeGen,
    realizesBounded_writeItemNewCodeGen, realizesBounded_pass1InnerOverflow]
  all_goals
    rcases d with ⟨⟨e, k⟩, ⟨⟨curU, placedU⟩, extCur⟩⟩
    obtain ⟨hrd, hz⟩ := h
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try rw [packSlotCodeGenProg_eq_pure, StateTransitionSpec.clientState_pure]
    dsimp only at *
    first
    | exact hrd
    | (obtain ⟨hp1, hlt, hge⟩ := hz (by omega)
       first
       | exact hp1
       | (obtain ⟨hble, hpk, hrd₂⟩ := hlt (by omega)
          assumption)
       | exact hge (by omega))
    | (obtain ⟨tb, hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hrd
       dsimp only [itemSlotBitOff] at *
       rw [Nat.succ_mul] at hbd
       first
       | wram_omega
       | dsimp only [BitAccessPre]
         exact ⟨tb, hew, lt_of_lt_of_le hfb_pos hfb_w, hfb_w, by omega, hfr⟩)

/-- Sweep all `len` items at a single inner level `e.level`, skipping items with `f1 ≠ 0`, placing
the first `e.tableCap` unassigned items per node, and pushing/routing the rest upward. -/
def pass1InnerScanLoopProg : Pass1InnerScanEnv × ℕ → Memory.Prog Unit
  | (e, len) => do
    let _ ← forRangeFoldProg pass1InnerScanStepProg e len ((0, 0), 0)
    pure ()

/-- Non-exposed safety domain for `pass1InnerScanLoopProg`, discharged by `pass1InnerScan_spec`. -/
def Pass1InnerScanPre (w : ℕ) : Pass1InnerScanEnv × ℕ → Memory.State → Prop
  | (e, len), s =>
    forRangeFoldSafe pass1InnerScanStepProg Pass1InnerScanStepPre w e len ((0, 0), 0) s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1InnerScanLoopProg`. -/
theorem realizesBounded_pass1InnerScanLoop :
    RealizesBounded .exact pass1InnerScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1InnerScanPre (fun _ _ => 0) := by
  have hloop := realizesBounded_forRangeFoldProg realizesBounded_pass1InnerScanStep
    fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ _ => by
      dsimp only [pass1InnerScanStepProg]
      rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega
  realize [hloop]
  rcases d with ⟨e, len⟩
  exact h

/-- Postcondition of `pass1InnerScan_spec` for a single inner level `2 ≤ j < P.depth` and active
unassigned index set `act : Finset (Fin len)`. -/
structure Pass1InnerScanPost {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot j : ℕ)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (act : Finset (Fin len)) (oldCode highVal : Fin len → ℕ)
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base g s'.mem
  /-- The subtree's level-`j` waiting-list row holds all level-`j` overflows from `act`. -/
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    let ov := act.filter fun k =>
      P.tableCap j ≤ (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
      (subtreeCount P lvl0 j) h2j hj
      (fun r => ov.filter fun i => (g.nodeAt j hj (xk i)).val = b + r) len s'.mem
  /-- Every index outside `act` keeps its exact item tuple from `s₀`. -/
  untouched : ∀ k : Fin len, k ∉ act →
    readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
      readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
  /-- Every placed index in `act` keeps its level-`j` coordinates and tags and receives packed slot
  code `(j, r, sl)` for its relative node `r` and in-fiber `orderedRank` `sl`. -/
  placed :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    let ov := act.filter fun k =>
      P.tableCap j ≤ (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k
    ∀ k ∈ act, k ∉ ov →
      let r := (g.nodeAt j hj (xk k)).val - b
      let sl := (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k
      r < subtreeCount P lvl0 j ∧ sl < P.tableCap j ∧
      readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
        pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj (xk k)
          (packSlotCode (P.idBits lvl0 / 4) j r sl) (oldCode k) (highVal k)
  /-- Every overflowing index holds level-`(j - 1)` coordinates, `f1 = 0` when `lvl0 < j` or its
  packed external slot code when `lvl0 = j`, and original tags. -/
  overflow :
    let P := canonicalSchedule h
    let ov := act.filter fun k =>
      P.tableCap j ≤ (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k
    ∀ k ∈ ov,
      readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
        pass1CoordTuple g (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk k)
          (if lvl0 < j then 0
           else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (ov.orderedRank k))
          (oldCode k) (highVal k)
  /-- Every bitstream slice disjoint from the subtree's level-`j` waiting-list row and the
  `len`-record item-buffer prefix is unchanged from `s₀.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    let c := subtreeCount P lvl0 j
    ∀ off wd,
      (off + wd ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∨
        waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ off) →
      (off + wd ≤ workSubtreeItemsOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem

private noncomputable abbrev pass1InnerOv {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (act : Finset (Fin len)) (j : ℕ) (hj : j ≤ P.depth) :
    Finset (Fin len) :=
  act.filter fun m =>
    P.tableCap j ≤ (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk m)).orderedRank m

private noncomputable def pass1InnerTarget {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (act : Finset (Fin len)) (oldCode highVal : Fin len → ℕ)
    (lvl0 subRoot j : ℕ) (h2j : 2 ≤ j) (hj : j ≤ P.depth) (k : Fin len) : ItemTuple :=
  let qB := P.idBits lvl0 / 4
  let sl := (act.filter fun i => g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k
  let ov := pass1InnerOv g xk act j hj
  if k ∈ ov then
    pass1CoordTuple g (j - 1) (Nat.le_sub_of_add_le h2j) ((Nat.sub_le j 1).trans hj) (xk k)
      (if lvl0 < j then 0 else packSlotCode qB (P.depth + 1) 0 (ov.orderedRank k))
      (oldCode k) (highVal k)
  else
    pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj (xk k)
      (packSlotCode qB j ((g.nodeAt j hj (xk k)).val - subtreeBase P lvl0 subRoot j) sl)
      (oldCode k) (highVal k)

private structure Pass1InnerInvBody {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot j : ℕ)
    (h2j : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (act : Finset (Fin len)) (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State)
    (k curU placedU extCur : ℕ) (s : Memory.State) : Prop where
  frontier_eq : s.frontier = s₀.frontier
  wf : Memory.WellFormed w s
  cursor : FiberCursorInv act (fun i => (g.nodeAt j hj (xk i)).val) k curU placedU
  ext_eq : extCur = pass1ExtCount lvl0 j (pass1InnerOv g xk act j hj) k
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
      (subtreeCount P lvl0 j) h2j hj
      (fun r => (pass1InnerOv g xk act j hj).filter fun i =>
        (g.nodeAt j hj (xk i)).val = b + r) k s.mem
  items : ∀ i : Fin len,
    readItemTuple (canonicalItemBuf h w base) s.mem i.val =
      if i ∈ act ∧ i.val < k then
        pass1InnerTarget g xk act oldCode highVal lvl0 subRoot j h2j hj i
      else readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
  outside_eq :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot j
    let c := subtreeCount P lvl0 j
    ∀ off wd,
      (off + wd ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∨
        waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ off) →
      (off + wd ≤ workSubtreeItemsOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem

/-- Advance an active-prefix `readItemTuple` invariant past an updated index `k ∈ act` when record
`k` now equals `tgt ⟨k, hk⟩` and all other records are unchanged. -/
theorem pass1_items_step {len k : ℕ} {buf : ItemBufEnv} {act : Finset (Fin len)}
    {tgt : Fin len → ItemTuple} {mem₀ mem mem' : ℕ → ℕ} (hk : k < len)
    (hk_act : (⟨k, hk⟩ : Fin len) ∈ act)
    (hprev : ∀ i : Fin len, readItemTuple buf mem i.val =
      if i ∈ act ∧ i.val < k then tgt i else readItemTuple buf mem₀ i.val)
    (hself : readItemTuple buf mem' k = tgt ⟨k, hk⟩)
    (hoth : ∀ i, i ≠ k → readItemTuple buf mem' i = readItemTuple buf mem i) :
    ∀ i : Fin len, readItemTuple buf mem' i.val =
      if i ∈ act ∧ i.val < k + 1 then tgt i else readItemTuple buf mem₀ i.val := fun i => by
  rcases eq_or_ne i.val k with he | hne
  · obtain rfl : i = ⟨k, hk⟩ := Fin.ext he
    exact hself.trans (Eq.symm (ite_eq_left (And.intro hk_act (Nat.lt_succ_self k))))
  · rw [hoth i.val hne, hprev i]
    exact if_congr (and_congr_right fun _ => by omega) rfl rfl

/-- Advance an active-prefix `readItemTuple` invariant past a skipped index `k ∉ act` without
modifying memory. -/
theorem pass1_items_skip {len k : ℕ} {buf : ItemBufEnv} {act : Finset (Fin len)}
    {tgt : Fin len → ItemTuple} {mem₀ mem : ℕ → ℕ} (hk : k < len)
    (hk_act : (⟨k, hk⟩ : Fin len) ∉ act)
    (hprev : ∀ i : Fin len, readItemTuple buf mem i.val =
      if i ∈ act ∧ i.val < k then tgt i else readItemTuple buf mem₀ i.val) :
    ∀ i : Fin len, readItemTuple buf mem i.val =
      if i ∈ act ∧ i.val < k + 1 then tgt i else readItemTuple buf mem₀ i.val := fun i =>
  (hprev i).trans (if_congr (and_congr_right fun hi =>
    ⟨Nat.lt_succ_of_lt, fun hlt => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun he => hk_act ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)⟩) rfl rfl)

/-- The `f1` field slice of record `k < len` in `canonicalItemBuf` lies inside the `len`-record
prefix starting at `workSubtreeItemsOffOf P`. -/
theorem pass1_f1_slot_bounds {U V n R p_min q_min p_max q_max w base k len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hk : k < len) :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    workSubtreeItemsOffOf P ≤ itemSlotBitOff buf k + buf.fieldBits ∧
    itemSlotBitOff buf k + 2 * buf.fieldBits ≤
      workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) := by
  refine ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), ?_⟩
  dsimp only [itemSlotBitOff, canonicalItemBuf]
  stride_omega

private theorem inner_step_active_of {w totalBits k curU placedU extCur f3v c c' : ℕ}
    {env : Pass1InnerScanEnv} {s : Memory.State} {S : Set ℕ}
    {Q : Pass1ScanAcc → Memory.State → Prop}
    (hval : ItemBufValid w totalBits (k + 1) env.buf s)
    (hf1 : readBitsAt env.buf.streamBase (itemSlotBitOff env.buf k + env.buf.fieldBits)
      env.buf.fieldBits w s.mem = 0)
    (hf3 : (readItemTuple env.buf s.mem k).f3 = f3v)
    (hp1 : Fits w ((if f3v = curU then placedU else 0) + 1))
    (hpre_lt : (if f3v = curU then placedU else 0) < env.tableCap →
      env.baseU ≤ f3v ∧
      Fits w (packSlotCode env.qB env.level (f3v - env.baseU)
        (if f3v = curU then placedU else 0)))
    (hpre_ge : ¬ (if f3v = curU then placedU else 0) < env.tableCap →
      Pass1InnerOverflowPre w
        ⟨env.sw, env.buf, env.qB, env.lvl0, env.level, extCur, k,
          readItemTuple env.buf s.mem k⟩ s)
    (hbody :
      let it := readItemTuple env.buf s.mem k
      let p0 := if f3v = curU then placedU else 0
      Memory.FramedTriple w s
        (if p0 < env.tableCap then do
          let code ← packSlotCodeGenProg ⟨env.qB, env.level, f3v - env.baseU, p0⟩
          writeItemNewCodeGenProg ((env.buf, k), code)
          pure ((f3v, p0 + 1), extCur)
         else do
          let ext' ← pass1InnerOverflowProg
            ⟨env.sw, env.buf, env.qB, env.lvl0, env.level, extCur, k, it⟩
          pure ((f3v, p0 + 1), ext')) c S Q)
    (hc : 14 + c ≤ c') :
    Pass1InnerScanStepPre w ((env, k), ((curU, placedU), extCur)) s ∧
    Memory.FramedTriple w s (pass1InnerScanStepProg ((env, k), ((curU, placedU), extCur)))
      c' S Q := by
  obtain ⟨hrd_pre, hpos, hrd_res, hrd_st, hrd_ft⟩ := pass1_readItem_step hval
  obtain ⟨hew, hfb_pos, hfb_w, -, -, -, hfr⟩ := hval
  dsimp only [Pass1InnerScanStepPre]
  refine ⟨⟨hrd_pre, fun _ => ?_⟩, ?_⟩
  · rw [hrd_res, hrd_st, resetCursorProg_eq_pure, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure, hf3]
    exact ⟨hp1, fun hlt => ⟨(hpre_lt hlt).1, (hpre_lt hlt).2, hrd_pre⟩, hpre_ge⟩
  · dsimp only [pass1InnerScanStepProg]
    rw [hew]
    refine Memory.FramedTriple.mono ?_ (show 2 + (12 + (0 + c)) ≤ c' by omega) (fun _ _ => id)
    refine readBitsAtGenProg_framedTriple_bind (lt_of_lt_of_le hfb_pos hfb_w) _ _ _ hpos hfr ?_
    refine Memory.FramedTriple.ite (fun _ => ?_) (fun hn => absurd hf1 hn)
    refine hrd_ft.call_eq (Set.empty_subset _) ?_
    refine (resetCursor_framedTriple _ _ _ s).call_eq (Set.empty_subset _) ?_
    rw [hf3]
    exact hbody

private structure InnerScanCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lvl0 subRoot j len : ℕ) (s₀ : Memory.State) : Prop where
  hU : U ≤ 2 ^ w
  hctx : CanonicalPreForestCtx h w
  hfr : base + totalSpaceWords h w ≤ s₀.frontier
  hlvl0_1 : 1 ≤ lvl0
  hlvl0_j : lvl0 ≤ j
  hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0
  hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)
  hlen_fit : len < 2 ^ w

section InnerScan

variable {U V n R p_min q_min p_max q_max w base lvl0 subRoot j len k curU placedU extCur : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {g : (canonicalSchedule h).SeedAssignment}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
  {act : Finset (Fin len)} {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State}

private theorem inner_place_branch {p0 : ℕ}
    (cx : InnerScanCtx h w base lvl0 subRoot j len s₀)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (h2j : 2 ≤ j) (hj_lt : j < (canonicalSchedule h).depth)
    (hk : k < len) (hk_act : (⟨k, hk⟩ : Fin len) ∈ act)
    (hrK : (g.nodeAt j hj_lt.le (xk ⟨k, hk⟩)).val -
      subtreeBase (canonicalSchedule h) lvl0 subRoot j <
      subtreeCount (canonicalSchedule h) lvl0 j)
    (hp0_n : p0 = (act.filter fun i =>
      g.nodeAt j hj_lt.le (xk i) = g.nodeAt j hj_lt.le (xk ⟨k, hk⟩)).orderedRank ⟨k, hk⟩)
    (hp0_lt : p0 < (canonicalSchedule h).tableCap j)
    (hcur' : FiberCursorInv act (fun i => (g.nodeAt j hj_lt.le (xk i)).val) (k + 1)
      (g.nodeAt j hj_lt.le (xk ⟨k, hk⟩)).val (p0 + 1))
    (ht₀ : readItemTuple (canonicalItemBuf h w base) s.mem k =
      pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj_lt.le (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩))
    (hinv : Pass1InnerInvBody h w base lvl0 subRoot j h2j hj_lt.le g xk act oldCode highVal s₀
      k curU placedU extCur s) :
    let P := canonicalSchedule h
    let f3v := (g.nodeAt j hj_lt.le (xk ⟨k, hk⟩)).val
    let b := subtreeBase P lvl0 subRoot j
    Fits w (packSlotCode (P.idBits lvl0 / 4) j (f3v - b) p0) ∧
    Memory.FramedTriple w s
      (do
        let code ← packSlotCodeGenProg ⟨P.idBits lvl0 / 4, j, f3v - b, p0⟩
        writeItemNewCodeGenProg ((canonicalItemBuf h w base, k), code)
        pure ((f3v, p0 + 1), extCur))
      (0 + 4) (Ops.queryModSet h w base)
      (fun ((c', p'), e') s' =>
        Pass1InnerInvBody h w base lvl0 subRoot j h2j hj_lt.le g xk act oldCode highVal s₀
          (k + 1) c' p' e' s') := by
  intro P _ _
  have hparts := canonical_slotCode_parts_lt_shiftBits h cx.hlvl0_1 (cx.hlvl0_j.trans hj_lt.le)
  have hcode_lt := canonical_packSlotCode_lt h cx.hlvl0_1 (cx.hlvl0_j.trans hj_lt.le)
    ((Nat.lt_succ_of_lt hj_lt).trans hparts.depth_succ_lt)
    (hrK.trans (hparts.subtreeCount_lt j cx.hlvl0_j hj_lt.le))
    (hp0_lt.trans (hparts.tableCap_lt j cx.hlvl0_j hj_lt))
  obtain ⟨-, hwr_ft⟩ := writeItemNewCode_framedTriple (e := canonicalItemBuf h w base)
    (cx.hctx.itemBuf_valid hfr_f cx.hlen) hk hinv.wf hcode_lt
  have hk_not_ov : (⟨k, hk⟩ : Fin len) ∉ pass1InnerOv g xk act j hj_lt.le :=
    fun hm => Nat.not_le_of_lt (lt_of_eq_of_lt hp0_n.symm hp0_lt) (Finset.mem_filter.mp hm).2
  have ro := canonical_region_order h
  have hw_it := (pass1_waitRow_in_region P h2j hj_lt.le
    (subtreeBase_add_count_le P cx.hlvl0_j ⟨subRoot, cx.hu₀⟩)).2.trans
    (ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans
      (ro.lsh_lt_wth.le.trans (cx.hctx.wth_le_arr.trans cx.hctx.arr_le_items)))))
  obtain ⟨hslot_lo, hslot_hi⟩ := pass1_f1_slot_bounds (w := w) (base := base) h hk
  refine ⟨hcode_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos cx.hctx.fb_le_w), ?_⟩
  refine (packSlotCode_framedTriple _ s).call_eq (Set.empty_subset _) ?_
  refine hwr_ft.call (c₂ := 0) Set.subset_union_right fun _ _ hp _ =>
    Memory.FramedTriple.pure ?_
  exact ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf, hcur',
    hinv.ext_eq.trans (pass1ExtCount_skip lvl0 j hk hk_not_ov).symm,
    subtreeWaitRow_skip hinv.wait_row hk
      (fun _ _ hm => hk_not_ov (Finset.mem_filter.mp hm).1)
      (fun _ _ _ hhi => hp.outside_eq _ _ (Or.inl (hhi.trans (hw_it.trans hslot_lo)))),
    pass1_items_step hk hk_act hinv.items (by
      dsimp only [pass1InnerTarget]
      rw [ite_eq_right hk_not_ov, hp.self_eq, ht₀, hp0_n]
      rfl) hp.other_eq,
    fun o d hw hi => (hp.outside_eq o d (hi.imp (·.trans hslot_lo) hslot_hi.trans)).trans
      (hinv.outside_eq o d hw hi)⟩

private theorem inner_step_active
    (cx : InnerScanCtx h w base lvl0 subRoot j len s₀)
    (hsd : SeedsAndDescReady h w base g s.mem)
    (h2j : 2 ≤ j) (hj_lt : j < (canonicalSchedule h).depth)
    (hmono : MonotoneOn (fun i => (g.nodeAt j hj_lt.le (xk i)).val) act)
    (hrng : ∀ i ∈ act,
      subtreeBase (canonicalSchedule h) lvl0 subRoot j ≤ (g.nodeAt j hj_lt.le (xk i)).val ∧
      (g.nodeAt j hj_lt.le (xk i)).val <
        subtreeBase (canonicalSchedule h) lvl0 subRoot j +
          subtreeCount (canonicalSchedule h) lvl0 j)
    (hinj : ∀ r < subtreeCount (canonicalSchedule h) lvl0 j,
      Set.InjOn (fun i : Fin len => g.idAt j (Nat.one_le_of_lt h2j) hj_lt.le (xk i))
        ((pass1InnerOv g xk act j hj_lt.le).filter fun i =>
          (g.nodeAt j hj_lt.le (xk i)).val =
            subtreeBase (canonicalSchedule h) lvl0 subRoot j + r))
    (hcap : ∀ r < subtreeCount (canonicalSchedule h) lvl0 j,
      ((pass1InnerOv g xk act j hj_lt.le).filter fun i =>
        (g.nodeAt j hj_lt.le (xk i)).val =
          subtreeBase (canonicalSchedule h) lvl0 subRoot j + r).card ≤
        (canonicalSchedule h).waitCap j)
    (hk : k < len) (hk_act : (⟨k, hk⟩ : Fin len) ∈ act)
    (hbuf_k : readItemTuple (canonicalItemBuf h w base) s₀.mem k =
      pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj_lt.le (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩))
    (hinv : Pass1InnerInvBody h w base lvl0 subRoot j h2j hj_lt.le g xk act oldCode highVal s₀
      k curU placedU extCur s) :
    let P := canonicalSchedule h
    let env : Pass1InnerScanEnv :=
      ⟨stepWaitCtxOf (canonicalTreeLayout h w base), canonicalItemBuf h w base,
        P.idBits lvl0 / 4, lvl0, j, subtreeBase P lvl0 subRoot j, P.tableCap j⟩
    Pass1InnerScanStepPre w ((env, k), ((curU, placedU), extCur)) s ∧
    Memory.FramedTriple w s (pass1InnerScanStepProg ((env, k), ((curU, placedU), extCur)))
      (296 + pass1EdgeCost P j) (Ops.queryModSet h w base)
      (fun ((c', p'), e') s' =>
        Pass1InnerInvBody h w base lvl0 subRoot j h2j hj_lt.le g xk act oldCode highVal s₀
          (k + 1) c' p' e' s') := by
  intro P env
  let b := subtreeBase P lvl0 subRoot j
  let buf := canonicalItemBuf h w base
  let fJ : Fin len → ℕ := fun i => (g.nodeAt j hj_lt.le (xk i)).val
  have hfr_s := cx.hfr.trans_eq hinv.frontier_eq.symm
  have hfr_f := canonical_forest_frontier hfr_s
  have hval := cx.hctx.itemBuf_valid hfr_f ((Nat.succ_le_of_lt hk).trans cx.hlen)
  have ht₀ : readItemTuple buf s.mem k =
      pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj_lt.le (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩) :=
    ((hinv.items ⟨k, hk⟩).trans (ite_eq_right fun hm => Nat.lt_irrefl k hm.2)).trans hbuf_k
  have hf1 : readBitsAt buf.streamBase (itemSlotBitOff buf k + buf.fieldBits)
      buf.fieldBits w s.mem = 0 := congrArg ItemTuple.f1 ht₀
  have hf3 : (readItemTuple buf s.mem k).f3 = fJ ⟨k, hk⟩ := congrArg ItemTuple.f3 ht₀
  obtain ⟨hp0_eq, hp0_le, hcur'⟩ := fiberCursorInv_step hmono hk hk_act hinv.cursor
  let p0 := if fJ ⟨k, hk⟩ = curU then placedU else 0
  have hp0_n : p0 = (act.filter fun i =>
      g.nodeAt j hj_lt.le (xk i) = g.nodeAt j hj_lt.le (xk ⟨k, hk⟩)).orderedRank ⟨k, hk⟩ :=
    hp0_eq.trans (congrArg (fun t : Finset (Fin len) => t.orderedRank ⟨k, hk⟩)
      (Finset.filter_congr fun _ _ => Fin.ext_iff.symm))
  obtain ⟨hk_lo, hk_hi⟩ := hrng ⟨k, hk⟩ hk_act
  have hrK : fJ ⟨k, hk⟩ - b < subtreeCount P lvl0 j := Nat.sub_lt_left_of_lt_add hk_lo hk_hi
  have hp1_fit : Fits w (p0 + 1) := (Nat.succ_le_of_lt (hp0_le.trans_lt hk)).trans_lt cx.hlen_fit
  by_cases hp0_lt : p0 < P.tableCap j
  · obtain ⟨hcode_fit, hpl_ft⟩ := inner_place_branch cx hfr_f h2j hj_lt hk hk_act hrK hp0_n
      hp0_lt hcur' ht₀ hinv
    exact inner_step_active_of (env := env) hval hf1 hf3 hp1_fit
      (fun _ => ⟨hk_lo, hcode_fit⟩) (fun hn => absurd hp0_lt hn)
      (Memory.FramedTriple.ite (fun _ => hpl_ft) (fun hn => absurd hp0_lt hn)) (by omega)
  · have hk_ov : (⟨k, hk⟩ : Fin len) ∈ pass1InnerOv g xk act j hj_lt.le :=
      Finset.mem_filter.mpr ⟨hk_act, (Nat.le_of_not_lt hp0_lt).trans_eq hp0_n⟩
    obtain ⟨ho_pre, ho_ft⟩ := pass1InnerOverflow_row_spec (subRoot := subRoot) cx.hU hfr_s hinv.wf
      hsd h2j hj_lt.le cx.hlvl0_j cx.hlen hk (fun i hi => hrng i (Finset.mem_filter.mp hi).1) hk_ov
      (hinj _ hrK) (hcap _ hrK) hinv.wait_row
      ⟨congrArg ItemTuple.f0 ht₀, congrArg ItemTuple.f2 ht₀, hf3⟩
    refine inner_step_active_of (env := env) (c := 282 + pass1EdgeCost P j) hval hf1 hf3 hp1_fit
      (fun hc => absurd hc hp0_lt) (fun _ => ?_)
      (Memory.FramedTriple.ite (fun hc => absurd hc hp0_lt) fun _ => ?_) (by omega)
    · rw [hinv.ext_eq]
      exact ho_pre
    · rw [hinv.ext_eq]
      exact ho_ft.call (c₂ := 0) subset_rfl fun _ _ hp _ => Memory.FramedTriple.pure
        ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf, hcur', hp.result_eq, hp.wait_row,
          pass1_items_step hk hk_act hinv.items (by
            dsimp only [pass1InnerTarget]
            rw [ite_eq_left hk_ov, hp.item_eq, ht₀]
            rfl) hp.other_eq,
          fun o d hw hi => (hp.outside_eq o d hw hi).trans (hinv.outside_eq o d hw hi)⟩

end InnerScan

/-- Pre-forest `Memory.FramedTriple` and `Pass1InnerScanPre` for `pass1InnerScanLoopProg` at a
single inner level `2 ≤ j < P.depth` over any unassigned subset `act : Finset (Fin len)` under
`U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`). -/
theorem pass1InnerScan_spec {U V n R p_min q_min p_max q_max w base lvl0 subRoot j len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {act : Finset (Fin len)} {oldCode highVal : Fin len → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hsd₀ : SeedsAndDescReady h w base g s₀.mem)
    (hlvl0_1 : 1 ≤ lvl0) (h2j : 2 ≤ j) (hj_lt : j < (canonicalSchedule h).depth)
    (hlvl0_j : lvl0 ≤ j) (hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hmono : MonotoneOn (fun i => (g.nodeAt j hj_lt.le (xk i)).val) act)
    (hrng : ∀ i ∈ act,
      subtreeBase (canonicalSchedule h) lvl0 subRoot j ≤ (g.nodeAt j hj_lt.le (xk i)).val ∧
      (g.nodeAt j hj_lt.le (xk i)).val <
        subtreeBase (canonicalSchedule h) lvl0 subRoot j +
          subtreeCount (canonicalSchedule h) lvl0 j)
    (hinj : ∀ r < subtreeCount (canonicalSchedule h) lvl0 j,
      Set.InjOn (fun i : Fin len => g.idAt j (Nat.one_le_of_lt h2j) hj_lt.le (xk i))
        ((act.filter fun m => (canonicalSchedule h).tableCap j ≤
          (act.filter fun i => g.nodeAt j hj_lt.le (xk i) =
            g.nodeAt j hj_lt.le (xk m)).orderedRank m).filter fun i =>
          (g.nodeAt j hj_lt.le (xk i)).val =
            subtreeBase (canonicalSchedule h) lvl0 subRoot j + r))
    (hcap : ∀ r < subtreeCount (canonicalSchedule h) lvl0 j,
      ((act.filter fun m => (canonicalSchedule h).tableCap j ≤
        (act.filter fun i => g.nodeAt j hj_lt.le (xk i) =
          g.nodeAt j hj_lt.le (xk m)).orderedRank m).filter fun i =>
        (g.nodeAt j hj_lt.le (xk i)).val =
          subtreeBase (canonicalSchedule h) lvl0 subRoot j + r).card ≤
        (canonicalSchedule h).waitCap j)
    (hrow₀ :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      let ov := act.filter fun m => P.tableCap j ≤
        (act.filter fun i => g.nodeAt j hj_lt.le (xk i) =
          g.nodeAt j hj_lt.le (xk m)).orderedRank m
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
        (subtreeCount P lvl0 j) h2j hj_lt.le
        (fun r => ov.filter fun i => (g.nodeAt j hj_lt.le (xk i)).val = b + r) 0 s₀.mem)
    (hskip₀ : ∀ k : Fin len, k ∉ act →
      (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 ≠ 0)
    (hbuf₀ : ∀ k ∈ act,
      readItemTuple (canonicalItemBuf h w base) s₀.mem k.val =
        pass1CoordTuple g j (Nat.one_le_of_lt h2j) hj_lt.le (xk k) 0
          (oldCode k) (highVal k)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env : Pass1InnerScanEnv :=
      ⟨stepWaitCtxOf tl, canonicalItemBuf h w base, P.idBits lvl0 / 4, lvl0, j,
        subtreeBase P lvl0 subRoot j, P.tableCap j⟩
    Pass1InnerScanPre w (env, len) s₀ ∧
    Memory.FramedTriple w s₀ (pass1InnerScanLoopProg (env, len))
      ((296 + pass1EdgeCost P j) * len)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ s' => Pass1InnerScanPost h w base lvl0 subRoot j h2j hj_lt.le g xk act
        oldCode highVal s₀ s') := by
  intro P tl env
  have hctx := canonical_preForest_ctx h hU
  have hlen_fit : len < 2 ^ w := (hlen.trans_lt (canonical_workMax_lt_two_pow_ptrBits h)).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (canonical_ptrBits_bounds h hU).2)
  have hsb₀ := (Nat.le_add_right _ _).trans (canonical_forest_frontier hfr)
  obtain ⟨-, -, haw, hwa⟩ := seedRegion_le_waitRegion P
  have halt_w := haw.trans (pass1_waitRow_in_region P h2j hj_lt.le
    (subtreeBase_add_count_le P hlvl0_j ⟨subRoot, hu₀⟩)).1
  have halt_it := haw.trans (hwa.trans hctx.arr_le_items)
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (w := w) (c := 296 + pass1EdgeCost P j)
    (S := Ops.queryModSet h w base) (env := env) (n := len) (init := ((0, 0), 0)) (s := s₀)
    (body := pass1InnerScanStepProg) (bodySafe := Pass1InnerScanStepPre)
    (Q := fun _ s' => Pass1InnerScanPost h w base lvl0 subRoot j h2j hj_lt.le g xk act
      oldCode highVal s₀ s')
    (fun k ((c', p'), e') s =>
      Pass1InnerInvBody h w base lvl0 subRoot j h2j hj_lt.le g xk act oldCode highVal s₀
        k c' p' e' s)
    ⟨rfl, hwf₀, fiberCursorInv_zero _ _, (pass1ExtCount_zero _ _ _).symm, hrow₀,
      fun _ => Eq.symm (ite_eq_right fun hm => Nat.not_lt_zero _ hm.2), fun _ _ _ _ => rfl⟩
    (fun k hk ⟨⟨curU, placedU⟩, extCur⟩ s hinv hmod => by
      by_cases hk_act : (⟨k, hk⟩ : Fin len) ∈ act
      · exact inner_step_active ⟨hU, hctx, hfr, hlvl0_1, hlvl0_j, hu₀, hlen, hlen_fit⟩
          (ready_of_scratch_stream_mod hsd₀ hsb₀ hmod fun _ _ hh =>
            hinv.outside_eq _ _ (Or.inl (hh.trans halt_w)) (Or.inl (hh.trans halt_it)))
          h2j hj_lt hmono hrng hinj hcap hk hk_act (hbuf₀ ⟨k, hk⟩ hk_act) hinv
      · have hfr_f := canonical_forest_frontier (hfr.trans_eq hinv.frontier_eq.symm)
        obtain ⟨hrd_pre, hpos, -, -, -⟩ := pass1_readItem_step (buf := canonicalItemBuf h w base)
          (hctx.itemBuf_valid hfr_f ((Nat.succ_le_of_lt hk).trans hlen))
        have ht₀ := (hinv.items ⟨k, hk⟩).trans (ite_eq_right fun hm => hk_act hm.1)
        have hf1 : (readItemTuple (canonicalItemBuf h w base) s.mem k).f1 ≠ 0 :=
          fun hz => hskip₀ ⟨k, hk⟩ hk_act ((congrArg ItemTuple.f1 ht₀).symm.trans hz)
        refine ⟨⟨hrd_pre, fun hz => absurd hz hf1⟩, ?_⟩
        dsimp only [pass1InnerScanStepProg]
        refine Memory.FramedTriple.mono ?_ (show 2 + 0 ≤ _ by omega) (fun _ _ => id)
        refine readBitsAtGenProg_framedTriple_bind hctx.w_pos _ _ _ hpos hfr_f ?_
        exact Memory.FramedTriple.ite (fun hz => absurd hz hf1) fun _ => Memory.FramedTriple.pure
          ⟨hinv.frontier_eq, hinv.wf, fiberCursorInv_skip hk hk_act hinv.cursor,
            hinv.ext_eq.trans (Eq.symm
              (pass1ExtCount_skip lvl0 j hk fun hm => hk_act (Finset.mem_filter.mp hm).1)),
            subtreeWaitRow_skip hinv.wait_row hk
              (fun _ _ hm => hk_act (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1)
              (fun _ _ _ _ => rfl),
            pass1_items_skip hk hk_act hinv.items,
            hinv.outside_eq⟩)
    (fun ⟨⟨_, _⟩, _⟩ s' hinv hmod =>
      ⟨hinv.frontier_eq, hinv.wf,
        ready_of_scratch_stream_mod hsd₀ hsb₀ hmod fun _ _ hh =>
          hinv.outside_eq _ _ (Or.inl (hh.trans halt_w)) (Or.inl (hh.trans halt_it)),
        hinv.wait_row,
        fun k hk => (hinv.items k).trans (ite_eq_right fun hm => hk hm.1),
        fun k hk hnot => ⟨Nat.sub_lt_left_of_lt_add (hrng k hk).1 (hrng k hk).2,
          Nat.lt_of_not_ge fun hge => hnot (Finset.mem_filter.mpr ⟨hk, hge⟩),
          ((hinv.items k).trans (ite_eq_left (And.intro hk k.isLt))).trans (ite_eq_right hnot)⟩,
        fun k hk => ((hinv.items k).trans
          (ite_eq_left (And.intro (Finset.mem_filter.mp hk).1 k.isLt))).trans (ite_eq_left hk),
        hinv.outside_eq⟩)
  exact ⟨hsafe, Memory.FramedTriple.call (c₂ := 0) (k := fun _ => pure ()) hloop subset_rfl
    fun _ _ hp _ => Memory.FramedTriple.pure (a := ()) hp⟩

/-! ## Section 2: Closed Non-Vacuity Witnesses -/

/-- Populate the first `m ≤ workMaxSubtreeItems P` records of `canonicalItemBuf` with any given
`descFieldBits P`-bounded tuples while modifying only pre-forest stream words and preserving all
bitstream slices below `workSubtreeItemsOffOf P`. -/
private theorem exists_filled_item_prefix {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    (s₀ : Memory.State) (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (tup : ℕ → ItemTuple) (m : ℕ) (hm : m ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlt : ∀ i < m, (tup i).ltPow (descFieldBits (canonicalSchedule h))) :
    ∃ s : Memory.State,
      s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      Memory.Modifies (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).mm.streamBase +
          packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) s₀ s ∧
      (∀ i < m, readItemTuple (canonicalItemBuf h w base) s.mem i = tup i) ∧
      (∀ off wd, off + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem) := by
  have hctx := canonical_preForest_ctx h hU
  induction m with
  | zero =>
    exact ⟨s₀, rfl, hwf₀, Memory.Modifies.refl _ _,
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨s, hfr, hwf, hmod, hrd, hlow⟩ :=
      ih (Nat.le_of_succ_le hm) fun i hi => hlt i (Nat.lt_succ_of_lt hi)
    obtain ⟨-, -, hfb_w, -, hbd, -, hfr_s⟩ :=
      hctx.itemBuf_valid (hfr₀.trans_eq hfr.symm) hm
    obtain ⟨⟨⟩, s', -, -, -, hmod', -, hfr', hwf', hself, hout⟩ :=
      (writeItemTupleGenProg_framedTriple (w := w) (e := canonicalItemBuf h w base) (idx := m)
        (t := tup m) rfl hfb_w rfl hbd hwf hfr_s (hlt m (Nat.lt_succ_self m))).exists_eq
    refine ⟨s', hfr'.trans hfr, hwf', hmod.trans hmod', fun i hi => ?_,
      fun _ _ hh => (hout _ _ (Or.inl (hh.trans (Nat.le_add_right _ _)))).trans (hlow _ _ hh)⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · refine (readItemTuple_congr fun _ _ hlo hhi => hout _ _ ?_).trans (hrd i hilt)
      exact (itemSlot_disjoint_of_ne (e := canonicalItemBuf h w base) rfl hilt.ne).imp
        (fun h1 => hhi.trans (Nat.le_of_succ_le h1)) (fun h2 => (Nat.le_of_succ_le h2).trans hlo)
    · exact hself

private theorem pos_tail_orderedRank {len : ℕ} (k : Fin len) :
    (Finset.univ.filter fun i : Fin len => 1 ≤ i.val).orderedRank k = k.val - 1 := by
  let S := (Finset.univ.filter fun i : Fin len => 1 ≤ i.val).filter (· < k)
  have himg : S.image (fun i => i.val - 1) = Finset.range (k.val - 1) := Finset.ext fun r => by
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨i, ⟨h1, h2⟩, hr⟩ => by omega,
      fun hr => ⟨⟨r + 1, by omega⟩, ⟨Nat.succ_pos r, show r + 1 < k.val by omega⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun i : Fin len => i.val - 1) S := fun a ha b hb he => by
    have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    dsimp only at he
    exact Fin.ext (by omega)
  rw [Finset.orderedRank, ← Finset.card_range (k.val - 1), ← himg,
    Finset.card_image_of_injOn hinj]

private theorem inner_witness_setup (lvl0 : ℕ) (h2 : lvl0 ≤ 2) :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (_ : 2 < (canonicalSchedule h).depth)
      (g : (canonicalSchedule h).SeedAssignment) (s₃ : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let sb := (canonicalTreeLayout h w 0).mm.streamBase
      0 + totalSpaceWords h w ≤ s₃.frontier ∧ Memory.WellFormed w s₃ ∧
      SeedsAndDescReady h w 0 g s₃.mem ∧ 1 ≤ P.waitCap 2 ∧
      P.tableCap 2 + 2 ≤ workMaxSubtreeItems P ∧ P.tableCap 2 + 2 ≤ 2 ^ P.idBits 2 ∧
      (∀ i < P.tableCap 2 + 2, readItemTuple (canonicalItemBuf h w 0) s₃.mem i =
        ⟨i, if i = 0 then 1 else 0, 0, 0, i, 0⟩) ∧
      (∀ r < subtreeCount P lvl0 2,
        let we := nodeWaitEnv P w sb 2 (subtreeBase P lvl0 0 2 + r)
        WaitingListRep we (WaitingList.empty we.idCurBits we.idPrevBits we.cap) s₃.mem) := by
  obtain ⟨L, h, s₀, hd4, -, hfr₀, hwf₀, hdesc₀, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have h2d : 2 < P.depth := lt_of_lt_of_le (by decide) hd4
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hdel := delta_pos_of_le_depth h h2d.le
  have hlen_hi : P.tableCap 2 + 2 ≤ P.nHigh 2 := by
    have := P.tableCap_le_nLow le_rfl h2d.le
    have := P.nHigh_sub_nLow (by decide) h2d.le
    dsimp only [TreeSchedule.waitCap, P] at *
    omega
  have hlen_wm := hlen_hi.trans (nHigh_le_workMax P (by decide) h2d.le)
  have hlen_id := hlen_hi.trans (P.nHigh_le_two_pow_idBits 2 (by decide) h2d.le)
  have hlen_fb := hlen_id.trans
    (Nat.pow_le_pow_right Nat.two_pos (canonical_idBits_le_descFieldBits h (by decide) h2d.le).2)
  have hsb₀ := (Nat.le_add_right _ _).trans (canonical_forest_frontier hfr₀)
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) hwf₀ hsb₀
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  let s₁ := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  let g := extractAllSeeds P 0 tl.mm.streamBase P.cap w s₁.mem
  have hsd₁ : SeedsAndDescReady h w 0 g s₁.mem := ⟨hcl₁, hdesc₀.congr fun _ _ _ =>
    readBitsAt_congr_ge fun a ha =>
      hinit.mem_eq_of_frontier_eq hfr₁ a fun hS => Nat.not_lt_of_ge ha hS.2, rfl⟩
  have hbc := subtreeBase_add_count_le P h2 ⟨0, P.numNodes_pos lvl0⟩
  have hwr := pass1_waitRow_in_region P le_rfl h2d.le hbc
  obtain ⟨-, -, haw, hwa⟩ := seedRegion_le_waitRegion P
  have ro := canonical_region_order h
  have hm_it := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans
    (ro.lsh_lt_wth.le.trans (hctx.wth_le_arr.trans hctx.arr_le_items))))
  obtain ⟨⟨⟩, s₂, -, -, -, hmod₂, hp₂⟩ := (clearWaitRange_raw_spec (w := w)
    (baseU := subtreeBase P lvl0 0 2) (cnt := subtreeCount P lvl0 2) le_rfl
    (canonical_forest_frontier (hfr₀.trans_eq hfr₁.symm)) hwf₁ hsd₁.descRep le_rfl h2d.le
    hbc).2.exists_eq
  obtain ⟨s₃, hfr₃, hwf₃, hmod₃, hrd₃, hlow₃⟩ := exists_filled_item_prefix le_rfl s₂ hp₂.wf
    (canonical_forest_frontier ((hfr₀.trans_eq hfr₁.symm).trans_eq hp₂.frontier_eq.symm))
    (fun i => ⟨i, if i = 0 then 1 else 0, 0, 0, i, 0⟩) (P.tableCap 2 + 2) hlen_wm fun i hi => by
      dsimp only [ItemTuple.ltPow]
      exact ⟨by omega, by split_ifs <;> omega, by omega, by omega, by omega, by omega⟩
  have hsd₃ := ready_of_scratch_stream_mod hsd₁ (hsb₀.trans_eq hfr₁.symm)
    ((hmod₂.trans hmod₃).mono Set.subset_union_right) fun _ _ hh =>
      (hlow₃ _ _ (hh.trans (haw.trans (hwa.trans hctx.arr_le_items)))).trans
        (hp₂.outside_eq _ _ (Or.inl (hh.trans (haw.trans hwr.1))))
  refine ⟨L, h, h2d, g, s₃,
    ((hfr₀.trans_eq hfr₁.symm).trans_eq hp₂.frontier_eq.symm).trans_eq hfr₃.symm, hwf₃, hsd₃,
    hdel.trans (Nat.le_mul_of_pos_left _ Nat.two_pos), hlen_wm, hlen_id, hrd₃, fun r hr => ?_⟩
  change r < subtreeCount P lvl0 2 at hr
  exact (hp₂.cleared r hr).congr fun _ _ _ hhi => hlow₃ _ _ (hhi.trans
    ((show waitBaseOffOf P 2 + (subtreeBase P lvl0 0 2 + r) * nodeWaitSliceBits P 2 +
        nodeWaitSliceBits P 2 ≤ waitBaseOffOf P 2 +
        (subtreeBase P lvl0 0 2 + subtreeCount P lvl0 2) * nodeWaitSliceBits P 2 by
          stride_omega).trans (hwr.2.trans hm_it)))

private theorem run_inner_scan_witness (lvl0 : ℕ) (h1 : 1 ≤ lvl0) (h2 : lvl0 ≤ 2) :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s' : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w 0
      let tc := P.tableCap 2
      let qB := P.idBits lvl0 / 4
      (readItemTuple buf s'.mem 0).f1 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ tc → (readItemTuple buf s'.mem k).f1 = packSlotCode qB 2 0 (k - 1)) ∧
      (readItemTuple buf s'.mem (tc + 1)).f1 =
        if lvl0 < 2 then 0 else packSlotCode qB (P.depth + 1) 0 0 := by
  obtain ⟨L, h, h2d, g, s₃, hfr₃, hwf₃, hsd₃, hwc, hlen_wm, hlen_id, hrd₃, hclr⟩ :=
    inner_witness_setup lvl0 h2
  let P := canonicalSchedule h
  let xk : Fin (P.tableCap 2 + 2) → Fin P.paddedUniv := fun k =>
    (g.levelCoordEquiv 2 (by decide) h2d.le).symm
      ⟨⟨0, P.numNodes_pos 2⟩, ⟨k.val, k.isLt.trans_le hlen_id⟩, ⟨0, P.quotUniv_pos 2⟩⟩
  have hcx (k : Fin (P.tableCap 2 + 2)) : g.levelCoordEquiv 2 (by decide) h2d.le (xk k) =
      ⟨⟨0, P.numNodes_pos 2⟩, ⟨k.val, k.isLt.trans_le hlen_id⟩, ⟨0, P.quotUniv_pos 2⟩⟩ :=
    (g.levelCoordEquiv 2 (by decide) h2d.le).apply_symm_apply _
  have hxn (k : Fin (P.tableCap 2 + 2)) : g.nodeAt 2 h2d.le (xk k) = ⟨0, P.numNodes_pos 2⟩ :=
    (g.levelCoordEquiv_node _ h2d.le (xk k)).symm.trans (congrArg (fun q => q.node) (hcx k))
  let act := Finset.univ.filter fun k : Fin (P.tableCap 2 + 2) => 1 ≤ k.val
  have hfib (k : Fin (P.tableCap 2 + 2)) :
      (act.filter fun i => g.nodeAt 2 h2d.le (xk i) = g.nodeAt 2 h2d.le (xk k)) = act :=
    Finset.filter_true_of_mem fun i _ => (hxn i).trans (hxn k).symm
  let last : Fin (P.tableCap 2 + 2) := ⟨P.tableCap 2 + 1, Nat.lt_succ_self _⟩
  have hov_eq : (act.filter fun m => P.tableCap 2 ≤
      (act.filter fun i => g.nodeAt 2 h2d.le (xk i) = g.nodeAt 2 h2d.le (xk m)).orderedRank m) =
      {last} := Finset.ext fun m => by
    rw [Finset.mem_filter, hfib, Finset.mem_singleton, Fin.ext_iff]
    simp only [act, pos_tail_orderedRank, Finset.mem_filter, Finset.mem_univ, true_and, last]
    omega
  have hb0 : subtreeBase P lvl0 0 2 = 0 := Nat.zero_mul _
  obtain ⟨⟨⟩, s', -, -, -, -, hp⟩ := (pass1InnerScan_spec (w := 2 * L) (lvl0 := lvl0) (subRoot := 0)
    (j := 2) (xk := xk) (act := act) (oldCode := Fin.val) (highVal := fun _ => 0) le_rfl
    hfr₃ hwf₃ hsd₃ h1 le_rfl h2d h2 (P.numNodes_pos lvl0) hlen_wm
    (fun a _ b _ _ => ((congrArg Fin.val (hxn a)).trans (congrArg Fin.val (hxn b)).symm).le)
    (fun i _ => ⟨hb0.le.trans (Nat.zero_le _), (congrArg Fin.val (hxn i)).trans_lt
      (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_left _ _))⟩)
    (fun _ _ a _ b _ hid => Fin.ext ((congrArg (fun q => q.id.val) (hcx a)).symm.trans
      ((congrArg Fin.val hid).trans (congrArg (fun q => q.id.val) (hcx b)))))
    (fun _ _ => (Finset.card_filter_le _ _).trans (by rwa [hov_eq, Finset.card_singleton]))
    (fun r hr => ⟨_, hclr r hr, subtreeWaitInv_empty g xk 2 le_rfl h2d.le _⟩)
    (fun k hk => by
      rw [hrd₃ k.val k.isLt, Nat.eq_zero_of_not_pos fun hp =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)]
      decide)
    (fun k hk => by
      rw [hrd₃ k.val k.isLt, ite_eq_right (Nat.ne_of_gt (Finset.mem_filter.mp hk).2)]
      dsimp only [pass1CoordTuple, TreeSchedule.SeedAssignment.idAt,
        TreeSchedule.SeedAssignment.quotAt]
      rw [hcx k, hxn k])).2.exists_eq
  refine ⟨L, h, s', ?_, fun k hk1 hktc => ?_, ?_⟩
  · have h0 := hp.untouched ⟨0, by omega⟩ fun hm => Nat.not_lt_zero 0 (Finset.mem_filter.mp hm).2
    exact congrArg ItemTuple.f1 (h0.trans (hrd₃ 0 (by omega)))
  · change k ≤ P.tableCap 2 at hktc
    obtain ⟨-, -, hpl⟩ := hp.placed ⟨k, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩) fun hm => by
        have : k = P.tableCap 2 + 1 := by rwa [hov_eq, Finset.mem_singleton, Fin.ext_iff] at hm
        omega
    have hf := congrArg ItemTuple.f1 hpl
    dsimp only [pass1CoordTuple] at hf
    rwa [hfib, hxn, hb0, Nat.sub_zero,
      show act.orderedRank ⟨k, by omega⟩ = k - 1 from pos_tail_orderedRank _] at hf
  · have hov := congrArg ItemTuple.f1
      (hp.overflow last ((Finset.ext_iff.mp hov_eq last).mpr (Finset.mem_singleton_self last)))
    dsimp only [pass1CoordTuple] at hov
    rwa [hov_eq, Finset.orderedRank, Finset.filter_eq_empty_iff.mpr
      (fun x hx hlt => ne_of_lt hlt (Finset.mem_singleton.mp hx)), Finset.card_empty] at hov

/-- Unconditional closed witness at `U = V = 2 ^ (2 * L)`, `lvl0 = 1`, `j = 2`, exercising
`pass1InnerScan_spec` (skip, `P.tableCap 2` placements, and `f1 = 0` overflow) together with both
realization certificates. -/
private example :
    RealizesBounded .exact pass1LeafScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1LeafScanPre (fun _ _ => 0) ∧
    RealizesBounded .exact pass1InnerScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1InnerScanPre (fun _ _ => 0) ∧
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s' : Memory.State),
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h (2 * L) 0
      (readItemTuple buf s'.mem 0).f1 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ P.tableCap 2 →
        (readItemTuple buf s'.mem k).f1 = packSlotCode (P.idBits 1 / 4) 2 0 (k - 1)) ∧
      (readItemTuple buf s'.mem (P.tableCap 2 + 1)).f1 = 0 :=
  ⟨realizesBounded_pass1LeafScanLoop, realizesBounded_pass1InnerScanLoop,
    run_inner_scan_witness 1 le_rfl (by decide)⟩

/-- Unconditional closed witness at `U = V = 2 ^ (2 * L)`, `lvl0 = 2`, `j = 2`, exercising the
external-slot overflow branch of `pass1InnerScan_spec` (`f1 = packSlotCode qB (depth + 1) 0 0`). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s' : Memory.State),
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h (2 * L) 0
      (readItemTuple buf s'.mem 0).f1 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ P.tableCap 2 →
        (readItemTuple buf s'.mem k).f1 = packSlotCode (P.idBits 2 / 4) 2 0 (k - 1)) ∧
      (readItemTuple buf s'.mem (P.tableCap 2 + 1)).f1 =
        packSlotCode (P.idBits 2 / 4) (P.depth + 1) 0 0 :=
  run_inner_scan_witness 2 (by decide) le_rfl

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
