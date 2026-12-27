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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Scan
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-1 Bottom-Up Inner-Level and Root Slot-Assignment Loops

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides the two post-leaf scan loops composed by
`Pass1Assign.lean`, together with their shared frame/congruence helpers (without `TreeMemRep` or
any `V ≤ 2 ^ w` bound on `Memory.FramedTriple`):

1. **Bottom-up inner-level loop (`§1`)**: `pass1InnerLevelsLoopProg` iterates
   `t = 0, …, depth - max 2 lvl0 - 1` at `j = depth - 1 - t`, reading the subtree span and
   capacity, clearing level-`j` waiting lists, and running `pass1InnerScanLoopProg`, with
   `RealizesBounded .exact` (`work = 0`) and loop invariant `Pass1LevelsInv`.
2. **Root slot-assignment loop (`§2`)**: for `lvl0 = 1`, `pass1RootScanLoopProg` sweeps `f1` and
   assigns consecutive packed codes `packSlotCode qB 1 0 s1` to the remaining unassigned items,
   returning their count, with `RealizesBounded .exact` (`work = 0`) and cost `6 * len`.
3. **Closed non-vacuity witness (`§3`)**: one unconditional `private example` exercising
   `pass1RootScan_spec` at `U = V = 2 ^ (2 * L)`, `len = 3` (one skipped, two assigned).

## Main definitions

* `SubtreeRebuild.Pass1Outside`, `SubtreeRebuild.Pass1InnerItems`: flat pre-forest bitstream frame
  predicate and per-level placed-item specification shared with `Pass1Assign.lean`.
* `SubtreeRebuild.Pass1InnerLevelsEnv`, `SubtreeRebuild.encPass1InnerLevelsEnv`: `19`-word runtime
  environment for `pass1InnerLevelsLoopProg` and its faithful register encoding.
* `SubtreeRebuild.pass1InnerLevelsLoopProg`, `SubtreeRebuild.Pass1InnerLevelsPre`,
  `SubtreeRebuild.Pass1LevelsInv`: bottom-up inner-level scan loop, non-exposed safety domain, and
  loop invariant.
* `SubtreeRebuild.pass1RootScanLoopProg`, `SubtreeRebuild.Pass1RootScanPre`,
  `SubtreeRebuild.Pass1RootInv`: level-`1` root slot-assignment loop, non-exposed safety domain,
  and loop invariant.

## Main results

* `SubtreeRebuild.pass1CoordTuple_congr`, `SubtreeRebuild.packSlotCode_ne_zero`,
  `SubtreeRebuild.subtreeWaitRow_congr`, `SubtreeRebuild.pass1_waitSlice_disj_row`,
  `SubtreeRebuild.Pass1LevelsInv.preserve_below`: level-index congruence, nonzero packed codes for
  `1 ≤ ℓ`, waiting-row congruence and slice-vs-row disjointness, and frame transport of completed
  leaf and inner-level items.
* `SubtreeRebuild.realizesBounded_pass1InnerLevelsLoop`, `SubtreeRebuild.pass1InnerLevels_spec`:
  exact realization (`work = 0`) and pre-forest `Memory.FramedTriple` for
  `pass1InnerLevelsLoopProg`.
* `SubtreeRebuild.realizesBounded_pass1RootScanLoop`, `SubtreeRebuild.pass1RootScan_spec`: exact
  realization (`work = 0`) and pre-forest `Memory.FramedTriple` for `pass1RootScanLoopProg`.

## Implementation notes

Both `pass1InnerLevels_spec` and `pass1RootScan_spec` require only `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`).
The closing unconditional `private example` exercises `pass1RootScan_spec` at `len = 3` using
`exists_canonical_desc_witness` and `writeItemNewCode_framedTriple`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Bottom-Up Inner-Level Scan Loop -/

/-- Transport `pass1CoordTuple` across an equality of level indices `j₁ = j₂`. -/
theorem pass1CoordTuple_congr {P : TreeSchedule} (g : P.SeedAssignment) {j₁ j₂ : ℕ}
    (heq : j₁ = j₂) (h1₁ : 1 ≤ j₁) (hj₁ : j₁ ≤ P.depth) (h1₂ : 1 ≤ j₂) (hj₂ : j₂ ≤ P.depth)
    (x : Fin P.paddedUniv) (code oldCode highVal : ℕ) :
    pass1CoordTuple g j₁ h1₁ hj₁ x code oldCode highVal =
      pass1CoordTuple g j₂ h1₂ hj₂ x code oldCode highVal := by
  subst heq
  rfl

/-- Any packed slot code with positive level component `1 ≤ ℓ` is nonzero. -/
theorem packSlotCode_ne_zero {qB ℓ r s : ℕ} (hℓ : 1 ≤ ℓ) : packSlotCode qB ℓ r s ≠ 0 := by
  dsimp only [packSlotCode]
  rw [Nat.shiftLeft_eq ℓ]
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.mul_pos hℓ (Nat.two_pow_pos _)) (Nat.le_add_left _ _))

private theorem nodeAt_mono_of_leaf_mono {P : TreeSchedule} {g : P.SeedAssignment} {len j : ℕ}
    {xk : Fin len → Fin P.paddedUniv} (hj : j ≤ P.depth)
    (hmono : Monotone fun k => (g.nodeAt P.depth le_rfl (xk k)).val) :
    Monotone fun k => (g.nodeAt j hj (xk k)).val := by
  intro a b hab
  dsimp only
  rw [← g.ancestorAt_nodeAt hj le_rfl (xk a), ← g.ancestorAt_nodeAt hj le_rfl (xk b),
    P.ancestorAt_val, P.ancestorAt_val]
  exact Nat.div_le_div_right (hmono hab)

private theorem pass1_depth_lt_two_pow {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    (canonicalSchedule h).depth < 2 ^ w := by
  have hctx := canonical_preForest_ctx h hU
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  have hp := (canonical_slotCode_parts_lt_shiftBits h le_rfl h1d).depth_succ_lt
  have hid := (canonical_idBits_le_descFieldBits h le_rfl h1d).2
  exact ((Nat.lt_succ_self _).trans hp).trans_le
    (Nat.pow_le_pow_right Nat.two_pos ((Nat.div_le_self _ 4).trans (hid.trans hctx.fb_le_w)))

/-- `SubtreeWaitRow` is preserved when every node's waiting-list bit slice in the row is
unchanged. -/
theorem subtreeWaitRow_congr {P : TreeSchedule} {g : P.SeedAssignment}
    {len w sb j baseU cnt kBound : ℕ} {xk : Fin len → Fin P.paddedUniv}
    {h2 : 2 ≤ j} {hj : j ≤ P.depth} {ovOf : ℕ → Finset (Fin len)} {mem mem' : ℕ → ℕ}
    (hrow : SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf kBound mem)
    (hframe : ∀ r < cnt, ∀ off wd,
      (nodeWaitEnv P w sb j (baseU + r)).waitBitOff ≤ off →
      off + wd ≤ (nodeWaitEnv P w sb j (baseU + r)).waitBitOff +
        waitSliceBits (nodeWaitEnv P w sb j (baseU + r)) →
      readBitsAt sb off wd w mem' = readBitsAt sb off wd w mem) :
    SubtreeWaitRow g xk w sb j baseU cnt h2 hj ovOf kBound mem' := fun r hr => by
  obtain ⟨wl, hrep, hinv⟩ := hrow r hr
  exact ⟨wl, hrep.congr (hframe r hr), hinv⟩

/-- The waiting-list bit slice of node `(j, v)` is disjoint from the contiguous level-`m` waiting
row `[b, b + c)` whenever `j ≠ m` or `v ∉ [b, b + c)`. -/
theorem pass1_waitSlice_disj_row (P : TreeSchedule) (w sb : ℕ) {j v m b c : ℕ}
    (h2j : 2 ≤ j) (hj : j ≤ P.depth) (hv : v < P.numNodes j)
    (h2m : 2 ≤ m) (hm : m ≤ P.depth) (hbc : b + c ≤ P.numNodes m)
    (hne : j = m → v < b ∨ b + c ≤ v) :
    let we := nodeWaitEnv P w sb j v
    we.waitBitOff + waitSliceBits we ≤ waitBaseOffOf P m + b * nodeWaitSliceBits P m ∨
      waitBaseOffOf P m + (b + c) * nodeWaitSliceBits P m ≤ we.waitBitOff := by
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · exact Or.inl ((waitSlice_end_le P w sb h2j hj hlt ⟨v, hv⟩).trans (Nat.le_add_right _ _))
  · change waitBaseOffOf P j + v * nodeWaitSliceBits P j + nodeWaitSliceBits P j ≤ _ ∨
      _ ≤ waitBaseOffOf P j + v * nodeWaitSliceBits P j
    rcases hne rfl with hlo | hhi
    · exact Or.inl (by stride_omega)
    · exact Or.inr (Nat.add_le_add_left (Nat.mul_le_mul_right _ hhi) _)
  · exact Or.inr (((Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _).trans
      (pass1_waitLevel_end_le P h2m hm hgt)).trans (Nat.le_add_right _ _))

/-- Flat pre-forest bitstream frame of Pass 1: every slice disjoint from all in-subtree waiting
rows, all in-subtree leaf `leafSubBitOff` slices, and `[workRadixArrOffOf P, workBucketCntOffOf P)`
agrees between `mem` and `mem₀`. -/
abbrev Pass1Outside {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  ∀ off wd,
    (∀ j, 2 ≤ j → j ≤ P.depth → lvl0 ≤ j →
      let b := subtreeBase P lvl0 subRoot j
      let c := subtreeCount P lvl0 j
      off + wd ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∨
        waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ off) →
    (∀ r < subtreeCount P lvl0 P.depth,
      let u := subtreeBase P lvl0 subRoot P.depth + r
      off + wd ≤ leafSubBitOff tl.leafStageEnv u ∨
        leafSubBitOff tl.leafStageEnv u + leafSubBitsOf P ≤ off) →
    (off + wd ≤ workRadixArrOffOf P ∨ workBucketCntOffOf P ≤ off) →
    readBitsAt tl.mm.streamBase off wd w mem = readBitsAt tl.mm.streamBase off wd w mem₀

/-- `19`-word runtime environment for `pass1InnerLevelsLoopProg`. -/
structure Pass1InnerLevelsEnv where
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Packed subtree-item buffer environment (`5` words). -/
  buf : ItemBufEnv
  /-- Per-component slot-code shift width (`P.idBits lvl0 / 4`). -/
  qB : ℕ
  /-- Root level `lvl0` of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Root node index `u₀ < P.numNodes lvl0` of the rebuilt subtree. -/
  subRoot : ℕ
  /-- Number of packed item records in the subtree buffer. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `19`-word register encoding of `Pass1InnerLevelsEnv`. -/
word_enc_structure encPass1InnerLevelsEnv : Pass1InnerLevelsEnv where
  sw : encStepWaitCtx, buf : encItemBufEnv, qB : wordWords, lvl0 : wordWords,
  subRoot : wordWords, len : wordWords

instance : WordEncoding Pass1InnerLevelsEnv := ⟨19, encPass1InnerLevelsEnv⟩

private def pass1InnerLevelStepProg : Pass1InnerLevelsEnv × ℕ → Memory.Prog ℕ
  | (e, t) => do
    let j := e.sw.depth - 1 - t
    let rc ← readSubtreeRangeCapProg
      ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
        e.lvl0, e.subRoot, j⟩
    clearWaitRangeLoopProg
      (⟨⟨e.sw.de.sc.streamBase, e.sw.de.sc.w, e.sw.de.descBaseOff, e.sw.de.descFieldBits,
          e.sw.depth⟩, j, rc.baseU⟩, rc.subCnt)
    pass1InnerScanLoopProg (⟨e.sw, e.buf, e.qB, e.lvl0, j, rc.baseU, rc.tableCap⟩, e.len)
    pure (t + 1)

private def Pass1InnerLevelStepPre (w : ℕ) : Pass1InnerLevelsEnv × ℕ → Memory.State → Prop
  | (e, t), s =>
    let j := e.sw.depth - 1 - t
    let ra : SubtreeRangeArgs :=
      ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
        e.lvl0, e.subRoot, j⟩
    let rc := (Memory.spec 0).clientResult s (readSubtreeRangeCapProg ra)
    let s₁ := (Memory.spec 0).clientState s (readSubtreeRangeCapProg ra)
    let cw : ClearWaitRangeEnv :=
      ⟨⟨e.sw.de.sc.streamBase, e.sw.de.sc.w, e.sw.de.descBaseOff, e.sw.de.descFieldBits,
          e.sw.depth⟩, j, rc.baseU⟩
    let s₂ := (Memory.spec 0).clientState s₁ (clearWaitRangeLoopProg (cw, rc.subCnt))
    1 ≤ e.sw.depth ∧ t ≤ e.sw.depth - 1 ∧ Fits w (t + 1) ∧
    ReadSubtreeRangeCapPre w ra s ∧
    ClearWaitRangePre w (cw, rc.subCnt) s₁ ∧
    Pass1InnerScanPre w (⟨e.sw, e.buf, e.qB, e.lvl0, j, rc.baseU, rc.tableCap⟩, e.len) s₂

private theorem inner_level_step_pre {w t bU sC tC : ℕ} {e : Pass1InnerLevelsEnv}
    {s s₁ s₂ : Memory.State}
    (hd1 : 1 ≤ e.sw.depth) (htle : t ≤ e.sw.depth - 1) (ht1 : Fits w (t + 1))
    (hra_pre : ReadSubtreeRangeCapPre w
      ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
        e.lvl0, e.subRoot, e.sw.depth - 1 - t⟩ s)
    (hra_res : (Memory.spec 0).clientResult s (readSubtreeRangeCapProg
      ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
        e.lvl0, e.subRoot, e.sw.depth - 1 - t⟩) = ⟨bU, sC, tC⟩)
    (hra_st : (Memory.spec 0).clientState s (readSubtreeRangeCapProg
      ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
        e.lvl0, e.subRoot, e.sw.depth - 1 - t⟩) = s₁)
    (hcw_pre : ClearWaitRangePre w
      (⟨⟨e.sw.de.sc.streamBase, e.sw.de.sc.w, e.sw.de.descBaseOff, e.sw.de.descFieldBits,
          e.sw.depth⟩, e.sw.depth - 1 - t, bU⟩, sC) s₁)
    (hcw_st : (Memory.spec 0).clientState s₁ (clearWaitRangeLoopProg
      (⟨⟨e.sw.de.sc.streamBase, e.sw.de.sc.w, e.sw.de.descBaseOff, e.sw.de.descFieldBits,
          e.sw.depth⟩, e.sw.depth - 1 - t, bU⟩, sC)) = s₂)
    (hsc_pre : Pass1InnerScanPre w
      (⟨e.sw, e.buf, e.qB, e.lvl0, e.sw.depth - 1 - t, bU, tC⟩, e.len) s₂) :
    Pass1InnerLevelStepPre w (e, t) s := by
  dsimp only [Pass1InnerLevelStepPre]
  rw [hra_res, hra_st]
  dsimp only
  rw [hcw_st]
  exact ⟨hd1, htle, ht1, hra_pre, hcw_pre, hsc_pre⟩

private theorem realizesBounded_pass1InnerLevelStep :
    RealizesBounded .exact pass1InnerLevelStepProg WordEncoding.encode WordEncoding.encode
      Pass1InnerLevelStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readSubtreeRangeCap, realizesBounded_clearWaitRangeLoop,
    realizesBounded_pass1InnerScanLoop]
  all_goals
    rcases d with ⟨e, t⟩
    obtain ⟨hd1, htle, ht1, hra, hcw, hsc⟩ := h
    assumption

private def pass1InnerLevelsRawProg :
    (Pass1InnerLevelsEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((e, t), fuel) => iterate pass1InnerLevelStepProg e fuel t

private theorem realizesBounded_pass1InnerLevelsRaw :
    RealizesBounded .exact pass1InnerLevelsRawProg
      (WordEncoding.encode (α := (Pass1InnerLevelsEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((e, t), fuel) s =>
        iterationSafe pass1InnerLevelStepProg Pass1InnerLevelStepPre w e fuel t s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (WordEncoding.encode (α := Pass1InnerLevelsEnv))
    (WordEncoding.encode (α := ℕ)) realizesBounded_pass1InnerLevelStep
    fun ⟨e, t⟩ s => by
      obtain ⟨_, hcost, _⟩ := readSubtreeRangeCap_state_and_cost
        ⟨e.sw.de.sc.streamBase, e.sw.de.descBaseOff, e.sw.de.descFieldBits, e.sw.de.sc.w,
          e.lvl0, e.subRoot, e.sw.depth - 1 - t⟩ s
      dsimp only [pass1InnerLevelStepProg]
      rw [memoryCost_bind', hcost]
      omega

/-- Iterate the single inner-level scan bottom-up for `fuel` levels starting at
`e.sw.depth - 1`, reading each level's subtree range and capacity and clearing its waiting row
before calling `pass1InnerScanLoopProg`. -/
def pass1InnerLevelsLoopProg : Pass1InnerLevelsEnv × ℕ → Memory.Prog Unit
  | (e, fuel) => do
    let _ ← pass1InnerLevelsRawProg ((e, 0), fuel)
    pure ()

/-- Non-exposed safety domain for `pass1InnerLevelsLoopProg`, discharged by
`pass1InnerLevels_spec`. -/
def Pass1InnerLevelsPre (w : ℕ) : Pass1InnerLevelsEnv × ℕ → Memory.State → Prop
  | (e, fuel), s =>
    iterationSafe pass1InnerLevelStepProg Pass1InnerLevelStepPre w e fuel 0 s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1InnerLevelsLoopProg`. -/
theorem realizesBounded_pass1InnerLevelsLoop :
    RealizesBounded .exact pass1InnerLevelsLoopProg WordEncoding.encode WordEncoding.encode
      Pass1InnerLevelsPre (fun _ _ => 0) := by
  realize [realizesBounded_pass1InnerLevelsRaw]
  rcases d with ⟨e, fuel⟩
  exact h

/-- Placed-item invariant at a single inner level `2 ≤ j < P.depth`: every item dropped from
`canonUnplacedDown` at level `j` holds level-`j` coordinates, packed slot code `(j, r, sl)`, and
its original tags. -/
abbrev Pass1InnerItems {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot j : ℕ)
    (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let Uj := canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)
  let Uj1 := canonUnplacedDown P g xk (P.depth - j + 1)
    (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
      (Nat.zero_lt_two.trans_le h2)))
  ∀ k ∈ Uj, k ∉ Uj1 →
    let r := (g.nodeAt j hlt.le (xk k)).val - subtreeBase P lvl0 subRoot j
    let sl := (Uj.filter fun i => g.nodeAt j hlt.le (xk i) = g.nodeAt j hlt.le (xk k)).orderedRank k
    r < subtreeCount P lvl0 j ∧ sl < P.tableCap j ∧
    readItemTuple (canonicalItemBuf h w base) mem k.val =
      pass1CoordTuple g j (Nat.one_le_of_lt h2) hlt.le (xk k)
        (packSlotCode (P.idBits lvl0 / 4) j r sl) (oldCode k) (highVal k)

/-- Loop invariant of `pass1InnerLevelsLoopProg` after completing the leaf scan and the bottom `t`
inner levels (`P.depth - t` through `P.depth - 1`). -/
structure Pass1LevelsInv {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State) (t : ℕ) (s : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s.frontier = s₀.frontier
  /-- Current state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base g s.mem
  /-- Every subtree leaf remains finalized. -/
  leaf_rep : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
    Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal s.mem
  /-- Every completed inner level `P.depth - t ≤ j < P.depth` satisfies `Pass1InnerItems`. -/
  inner_rep : ∀ j (h2 : 2 ≤ j), (canonicalSchedule h).depth - t ≤ j →
    ∀ (hlt : j < (canonicalSchedule h).depth),
      Pass1InnerItems h w base lvl0 subRoot j h2 hlt g xk oldCode highVal s.mem
  /-- Every completed level's waiting-list row matches `canonUnplacedDown`. -/
  wait_rep : ∀ j (h2 : 2 ≤ j), (canonicalSchedule h).depth - t ≤ j →
    ∀ (hj : j ≤ (canonicalSchedule h).depth),
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 subRoot j
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
        (subtreeCount P lvl0 j) h2 hj
        (fun r => (canonUnplacedDown P g xk (P.depth - j + 1)
          (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
            (Nat.zero_lt_two.trans_le h2)))).filter fun i =>
          (g.nodeAt j hj (xk i)).val = b + r) len s.mem
  /-- Every already-placed item carries a nonzero `f1` slot code. -/
  placed_nz : ∀ (ht : t + 1 ≤ (canonicalSchedule h).depth) (k : Fin len),
    k ∉ canonUnplacedDown (canonicalSchedule h) g xk (t + 1) ht →
    (readItemTuple (canonicalItemBuf h w base) s.mem k.val).f1 ≠ 0
  /-- Every remaining unplaced item holds level-`(P.depth - t - 1)` coordinates and either `f1 = 0`
  (when `lvl0 < P.depth - t`) or its packed external slot code. -/
  unplaced_eq : ∀ (ht : t + 1 ≤ (canonicalSchedule h).depth)
    (h2m : 2 ≤ (canonicalSchedule h).depth - t) (k : Fin len),
    k ∈ canonUnplacedDown (canonicalSchedule h) g xk (t + 1) ht →
    let P := canonicalSchedule h
    let Ut := canonUnplacedDown P g xk (t + 1) ht
    readItemTuple (canonicalItemBuf h w base) s.mem k.val =
      pass1CoordTuple g (P.depth - t - 1) (Nat.le_sub_of_add_le h2m)
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) (xk k)
        (if lvl0 < P.depth - t then 0
         else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (Ut.orderedRank k))
        (oldCode k) (highVal k)
  /-- All bitstream slices outside the Pass-1 write set match `s₀.mem`. -/
  outside_eq : Pass1Outside h w base lvl0 subRoot s₀.mem s.mem

/-- Transport the completed `leaf_rep` and `inner_rep` fields of `Pass1LevelsInv` across any memory
update preserving slices in `[sub3BaseOffOf P, leafSpillHdrBaseOffOf P)` and all item tuples outside
`canonUnplacedDown P g xk (t + 1) ht1`. -/
theorem Pass1LevelsInv.preserve_below {U V n R p_min q_min p_max q_max len w base lvl0 t : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes lvl0)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State} {mem' : ℕ → ℕ}
    (hinv : Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ t s)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (ht1 : t + 1 ≤ (canonicalSchedule h).depth)
    (hsub : ∀ off wd,
      sub3BaseOffOf (canonicalSchedule h) ≤ off →
      off + wd ≤ leafSpillHdrBaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem)
    (hkeep : ∀ k : Fin len, k ∉ canonUnplacedDown (canonicalSchedule h) g xk (t + 1) ht1 →
      readItemTuple (canonicalItemBuf h w base) mem' k.val =
        readItemTuple (canonicalItemBuf h w base) s.mem k.val) :
    (∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal mem') ∧
    (∀ j (h2 : 2 ≤ j), (canonicalSchedule h).depth - t ≤ j →
      ∀ (hlt : j < (canonicalSchedule h).depth),
        Pass1InnerItems h w base lvl0 u₀.val j h2 hlt g xk oldCode highVal mem') := by
  let P := canonicalSchedule h
  have hbc_d := subtreeBase_add_count_le P hlvl0_d u₀
  refine ⟨fun r hr => ?_, fun m h2m hlo hmlt k hk hnot => ?_⟩
  · obtain ⟨hs_lo, hs_hi, -⟩ := leaf_hdr_bounds (w := w) (base := base) h
      ⟨_, (Nat.add_lt_add_left hr _).trans_le hbc_d⟩
    refine (hinv.leaf_rep r hr).congr (hsub _ _ hs_lo hs_hi) fun k hk => hkeep k fun hm => ?_
    obtain ⟨-, -, hnot⟩ := Finset.mem_filter.mp hk
    exact hnot (canonUnplacedDown_antitone P g xk (by omega : 1 ≤ t + 1) ht1 hm)
  · obtain ⟨hr, hsl, heq⟩ := hinv.inner_rep m h2m hlo hmlt k hk hnot
    exact ⟨hr, hsl, (hkeep k fun hm => hnot
      (canonUnplacedDown_antitone P g xk (by omega) ht1 hm)).trans heq⟩

private theorem levels_inv_advance {U V n R p_min q_min p_max q_max len w base lvl0 t : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s s₁ s₂ : Memory.State}
    (hctx : CanonicalPreForestCtx h w) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hinv : Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ t s)
    (h2j : 2 ≤ (canonicalSchedule h).depth - 1 - t)
    (hj_lt : (canonicalSchedule h).depth - 1 - t < (canonicalSchedule h).depth)
    (h0j : lvl0 ≤ (canonicalSchedule h).depth - 1 - t)
    (ht1 : t + 1 ≤ (canonicalSchedule h).depth)
    (hcw : ClearWaitRangePost (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
      ((canonicalSchedule h).depth - 1 - t)
      (subtreeBase (canonicalSchedule h) lvl0 u₀.val ((canonicalSchedule h).depth - 1 - t))
      (subtreeCount (canonicalSchedule h) lvl0 ((canonicalSchedule h).depth - 1 - t)) s s₁)
    (hit₁ : ∀ k : Fin len, readItemTuple (canonicalItemBuf h w base) s₁.mem k.val =
      readItemTuple (canonicalItemBuf h w base) s.mem k.val)
    (hsc : Pass1InnerScanPost h w base lvl0 u₀.val ((canonicalSchedule h).depth - 1 - t)
      h2j hj_lt.le g xk (canonUnplacedDown (canonicalSchedule h) g xk (t + 1) ht1)
      oldCode highVal s₁ s₂) :
    Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ (t + 1) s₂ := by
  let P := canonicalSchedule h
  let j := P.depth - 1 - t
  have : P.depth = (canonicalSchedule h).depth := rfl
  have ht2 : t + 2 ≤ P.depth := by omega
  have hU_j := canonUnplacedDown_congr g xk (by omega : P.depth - j = t + 1) (Nat.sub_le _ _) ht1
  have hU_j1 := canonUnplacedDown_congr g xk (by omega : P.depth - j + 1 = t + 2) (by omega) ht2
  have hov_eq :=
    (canonUnplacedDown_succ_eq g xk ht2 hj_lt.le (by omega : P.depth - (t + 1) = j)).symm
  have ro := canonical_region_order h
  have hbc_j := subtreeBase_add_count_le P h0j u₀
  have hw_m := (pass1_waitRow_in_region P h2j hj_lt.le hbc_j).2
  have hlsh_it := ro.lsh_lt_wth.le.trans (hctx.wth_le_arr.trans hctx.arr_le_items)
  have hm_it := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans hlsh_it))
  have hout := fun o d hw hi => (hsc.outside_eq o d hw hi).trans (hcw.outside_eq o d hw)
  have hkeep := fun k hk => (hsc.untouched k hk).trans (hit₁ k)
  obtain ⟨hleaf', hinner'⟩ := hinv.preserve_below hlvl0_d ht1
    (fun _ _ hlo hhi => hout _ _ (Or.inr (hw_m.trans (ro.m_s3.trans hlo)))
      (Or.inl (hhi.trans hlsh_it))) hkeep
  refine ⟨(hsc.frontier_eq.trans hcw.frontier_eq).trans hinv.frontier_eq, hsc.wf, hsc.ready,
    hleaf', fun m h2m hlo hmlt => ?_, fun m h2m hlo hm => ?_,
    fun _ k hk => ?_, fun _ h2m k hk => ?_, fun o d hw hs hwk =>
      (hout o d (hw j h2j hj_lt.le h0j) (hwk.imp (·.trans hctx.arr_le_items)
        (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen).trans)).trans
        (hinv.outside_eq o d hw hs hwk)⟩
  · rcases eq_or_lt_of_le hlo with heq | hgt
    · obtain rfl : m = j := by omega
      dsimp only [Pass1InnerItems]
      intro k hk hnot
      rw [hU_j] at hk ⊢
      rw [hU_j1, ← hov_eq] at hnot
      exact hsc.placed k hk hnot
    · exact hinner' m h2m (by omega) hmlt
  · rcases eq_or_lt_of_le hlo with heq | hgt
    · obtain rfl : m = j := by omega
      have hwr := hsc.wait_row
      dsimp only at hwr ⊢
      rwa [hov_eq, ← hU_j1] at hwr
    · refine subtreeWaitRow_congr (hinv.wait_rep m h2m (by omega) hm) fun r hr o d h1 h2 => ?_
      have hv : subtreeBase P lvl0 u₀.val m + r < P.numNodes m :=
        (Nat.add_lt_add_left hr _).trans_le (subtreeBase_add_count_le P (by omega : lvl0 ≤ m) u₀)
      have hd := pass1_waitSlice_disj_row P w (canonicalTreeLayout h w base).mm.streamBase
        h2m hm hv h2j hj_lt.le hbc_j (fun he => by omega)
      have hwm := (waitSlice_bounds_canonical P w (canonicalTreeLayout h w base).mm.streamBase
        m h2m hm ⟨_, hv⟩).2
      exact hout o d (hd.imp h2.trans (·.trans h1)) (Or.inl (h2.trans (hwm.trans hm_it)))
  · by_cases hk1 : k ∈ canonUnplacedDown P g xk (t + 1) ht1
    · obtain ⟨-, -, hpl⟩ := hsc.placed k hk1 (by rwa [hov_eq])
      rw [hpl]
      exact packSlotCode_ne_zero (Nat.one_le_of_lt h2j)
    · rw [hkeep k hk1]
      exact hinv.placed_nz ht1 k hk1
  · have hov := hsc.overflow k (by rwa [hov_eq])
    dsimp only at hov ⊢
    rw [hov, hov_eq, pass1CoordTuple_congr g (by omega : j - 1 = P.depth - (t + 1) - 1) _ _
      (Nat.le_sub_of_add_le h2m) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))]
    exact congrArg (fun c => pass1CoordTuple g _ _ _ (xk k) c (oldCode k) (highVal k))
      (if_congr (by omega) rfl rfl)

private theorem inner_level_step {U V n R p_min q_min p_max q_max len w base lvl0 t : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ s : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hd_fit : (canonicalSchedule h).depth < 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (halt_w : altSeedRegionOffOf (canonicalSchedule h) ≤ waitRegionOffOf (canonicalSchedule h))
    (hm_it : metaRegionOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h))
    (ht : t < (canonicalSchedule h).depth - max 2 lvl0)
    (hinv : Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ t s) :
    let P := canonicalSchedule h
    let j := P.depth - 1 - t
    let env : Pass1InnerLevelsEnv :=
      ⟨stepWaitCtxOf (canonicalTreeLayout h w base), canonicalItemBuf h w base,
        P.idBits lvl0 / 4, lvl0, u₀.val, len⟩
    Pass1InnerLevelStepPre w (env, t) s ∧
    Memory.FramedTriple w s (pass1InnerLevelStepProg (env, t))
      (96 + 156 * subtreeCount P lvl0 j + (296 + pass1EdgeCost P j) * len)
      (Ops.queryModSet h w base)
      (fun t' s' => t' = t + 1 ∧
        Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ (t + 1) s') := by
  intro P j _
  have : P.depth = (canonicalSchedule h).depth := rfl
  have h2j : 2 ≤ j := by omega
  have hj_lt : j < P.depth := by omega
  have h0j : lvl0 ≤ j := by omega
  have ht1 : t + 1 ≤ P.depth := by omega
  have hfr_s := hfr.trans_eq hinv.frontier_eq.symm
  have hfr_f := canonical_forest_frontier hfr_s
  have hbc := subtreeBase_add_count_le P h0j u₀
  have hwr := pass1_waitRow_in_region P h2j hj_lt.le hbc
  obtain ⟨hra_pre, hra_ft⟩ := readSubtreeRangeCap_spec
    (a := ⟨(canonicalTreeLayout h w base).mm.streamBase, descBaseOffOf P, descFieldBits P,
      w, lvl0, u₀.val, j⟩) rfl hctx.fb_le_w hinv.ready.descRep hctx.desc_le_fbo hctx.fit_fbo
    hfr_f h0j hj_lt.le u₀.isLt
  obtain ⟨rc, s_r, hra_res, hra_st, hra_eq, -, hrc_eq, rfl⟩ := hra_ft.exists_eq
  dsimp only at hrc_eq
  rw [ite_eq_left (Nat.one_le_of_lt h2j)] at hrc_eq
  subst hrc_eq
  obtain ⟨hcw_pre, hcw_ft⟩ := clearWaitRange_raw_spec (w := w) (ℓ := j)
    (baseU := subtreeBase P lvl0 u₀.val j) (cnt := subtreeCount P lvl0 j)
    hU hfr_f hinv.wf hinv.ready.descRep h2j hj_lt.le hbc
  obtain ⟨⟨⟩, s₁, -, hcw_st, hcw_eq, hmod₁, hcw⟩ := hcw_ft.exists_eq
  have hsd₁ := ready_of_scratch_stream_mod hinv.ready ((Nat.le_add_right _ _).trans hfr_f)
    (hmod₁.mono Set.subset_union_right) fun _ _ hh =>
      hcw.outside_eq _ _ (Or.inl (hh.trans (halt_w.trans hwr.1)))
  have hit₁ (k : Fin len) := readItemTuple_congr (e := canonicalItemBuf h w base)
    (idx := k.val) fun _ _ hlo _ =>
      hcw.outside_eq _ _ (Or.inr ((hwr.2.trans hm_it).trans ((Nat.le_add_right _ _).trans hlo)))
  obtain ⟨hsc_pre, hsc_ft⟩ := pass1InnerScan_spec (w := w) (lvl0 := lvl0) (subRoot := u₀.val)
    (j := j) (xk := xk) (act := canonUnplacedDown P g xk (t + 1) ht1)
    (oldCode := oldCode) (highVal := highVal) hU (hfr_s.trans_eq hcw.frontier_eq.symm)
    hcw.wf hsd₁ hlvl0_1 h2j hj_lt h0j u₀.isLt hlen
    ((nodeAt_mono_of_leaf_mono hj_lt.le hxk_mono).monotoneOn _)
    (fun i _ => by
      obtain ⟨-, -, hin⟩ := xk_nodeAt_inSubtree hxk_img h0j hj_lt.le i
      exact ((inSubtree_iff_range P u₀ _).mp hin).2)
    (fun _ _ a ha b hb hid => hload.fiber_id_inj hxk_inj hxk_img h0j h2j hj_lt.le
      (Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)) hid)
    (fun r hr => by
      let v : Fin (P.numNodes j) := ⟨_, (Nat.add_lt_add_left hr _).trans_le hbc⟩
      obtain ⟨-, -, hcap⟩ := canonUnplacedDown_fiber_card hload hxk_inj hxk_img h2j hj_lt.le v
        ((inSubtree_iff_range P u₀ v).mpr ⟨h0j, Nat.le_add_right _ r, Nat.add_lt_add_left hr _⟩)
      rw [← canonUnplacedDown_succ_eq g xk (by omega : t + 2 ≤ P.depth) hj_lt.le (by omega),
        ← canonUnplacedDown_congr g xk (by omega : P.depth - j + 1 = t + 2) (by omega) _]
      exact le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i _ =>
        (Fin.ext_iff (a := g.nodeAt j hj_lt.le (xk i)) (b := v)).symm)) hcap)
    (fun r hr => ⟨_, hcw.cleared r hr, subtreeWaitInv_empty g xk j h2j hj_lt.le _⟩)
    (fun k hk hz => hinv.placed_nz ht1 k hk ((congrArg ItemTuple.f1 (hit₁ k)).symm.trans hz))
    (fun k hk => by
      rw [hit₁ k, hinv.unplaced_eq ht1 (by omega) k hk,
        ite_eq_left (show lvl0 < P.depth - t by omega)]
      exact pass1CoordTuple_congr g (by omega) _ _ _ _ _ _ _ _)
  refine ⟨inner_level_step_pre (show 1 ≤ P.depth by omega) (show t ≤ P.depth - 1 by omega)
      (lt_of_le_of_lt ht1 hd_fit) hra_pre hra_res hra_st hcw_pre hcw_st hsc_pre, ?_⟩
  dsimp only [pass1InnerLevelStepProg]
  refine Memory.FramedTriple.mono ?_ (Nat.add_assoc _ _ _).symm.le (fun _ _ => id)
  exact hra_eq.call_eq (Set.empty_subset _) (hcw_eq.call_eq Set.subset_union_right
    (hsc_ft.call (c₂ := 0) subset_rfl fun _ _ hsc _ => Memory.FramedTriple.pure
      ⟨rfl, levels_inv_advance hctx hlvl0_d u₀ hlen hinv h2j hj_lt h0j ht1 hcw hit₁ hsc⟩))

/-- Pre-forest `Memory.FramedTriple` and `Pass1InnerLevelsPre` for `pass1InnerLevelsLoopProg`,
sweeping inner levels `P.depth - 1` down to `max 2 lvl0` under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or
`TreeMemRep`). -/
theorem pass1InnerLevels_spec {U V n R p_min q_min p_max q_max len w base lvl0 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ sStart : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hinv₀ : Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ 0 sStart) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let fuel := P.depth - max 2 lvl0
    let env : Pass1InnerLevelsEnv :=
      ⟨stepWaitCtxOf tl, canonicalItemBuf h w base, P.idBits lvl0 / 4, lvl0, u₀.val, len⟩
    Pass1InnerLevelsPre w (env, fuel) sStart ∧
    Memory.FramedTriple w sStart (pass1InnerLevelsLoopProg (env, fuel))
      (∑ t ∈ Finset.range fuel,
        (96 + 156 * subtreeCount P lvl0 (P.depth - 1 - t) +
          (296 + pass1EdgeCost P (P.depth - 1 - t)) * len))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ s' => Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ fuel s') := by
  intro P _ fuel env
  have hctx := canonical_preForest_ctx h hU
  have hd_fit := pass1_depth_lt_two_pow h hU
  have hlen := (hload.len_le_nHigh hxk_inj hxk_img hlvl0_1).trans
    (nHigh_le_workMax P hlvl0_1 hlvl0_d)
  have ro := canonical_region_order h
  have hm_it := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans
    (ro.lsh_lt_wth.le.trans (hctx.wth_le_arr.trans hctx.arr_le_items))))
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate_sum (w := w) (s := sStart) (d := env)
    (n := fuel) (a₀ := 0) (S := Ops.queryModSet h w base)
    (body := pass1InnerLevelStepProg) (safe := Pass1InnerLevelStepPre)
    (Q := fun _ s' => Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ fuel s')
    (fun t => 96 + 156 * subtreeCount P lvl0 (P.depth - 1 - t) +
      (296 + pass1EdgeCost P (P.depth - 1 - t)) * len)
    (fun t t' s => t' = t ∧
      Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ t s)
    ⟨rfl, hinv₀⟩
    (fun t ht _ s ⟨ht_eq, hinv⟩ _ => by
      subst ht_eq
      exact inner_level_step hU hctx hd_fit hfr hlvl0_1 hlvl0_d u₀ hload hxk_inj hxk_img hxk_mono
        hlen ro.alt_w hm_it ht hinv)
    (fun _ _ ⟨_, hinv⟩ _ => hinv)
  exact ⟨hsafe, Memory.FramedTriple.call (c₂ := 0) (k := fun _ => pure ()) hloop subset_rfl
    fun _ _ hp _ => Memory.FramedTriple.pure (a := ()) hp⟩

/-! ## Section 2: Level-1 Root Slot-Assignment Loop -/

private def pass1RootScanStepProg : ((ItemBufEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((buf, qB), k), s1) => do
    let f1 ← readBitsAtGenProg
      ⟨buf.streamBase, itemSlotBitOff buf k + buf.fieldBits, buf.fieldBits, buf.w⟩
    if f1 = 0 then
      let code ← packSlotCodeGenProg ⟨qB, 1, 0, s1⟩
      writeItemNewCodeGenProg ((buf, k), code)
      pure (s1 + 1)
    else
      pure s1

private def Pass1RootScanStepPre (w : ℕ) :
    ((ItemBufEnv × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((buf, qB), k), s1), s =>
    ReadItemTuplePre w (buf, k) s ∧
    (readBitsAt buf.streamBase (itemSlotBitOff buf k + buf.fieldBits)
        buf.fieldBits buf.w s.mem = 0 →
      Fits w (s1 + 1) ∧ Fits w (packSlotCode qB 1 0 s1))

private theorem realizesBounded_pass1RootScanStep :
    RealizesBounded .exact pass1RootScanStepProg WordEncoding.encode WordEncoding.encode
      Pass1RootScanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_packSlotCodeGen,
    realizesBounded_writeItemNewCodeGen]
  all_goals
    rcases d with ⟨⟨⟨buf, qB⟩, k⟩, s1⟩
    obtain ⟨hrd, hz⟩ := h
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try rw [packSlotCodeGenProg_eq_pure, StateTransitionSpec.clientState_pure]
    dsimp only at *
    first
    | exact hrd
    | (obtain ⟨hs1, hpk⟩ := hz (by omega)
       first | exact hs1 | exact hpk | fits)
    | (obtain ⟨tb, hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hrd
       dsimp only [itemSlotBitOff] at *
       rw [Nat.succ_mul] at hbd
       first
       | wram_omega
       | dsimp only [BitAccessPre]
         exact ⟨tb, hew, lt_of_lt_of_le hfb_pos hfb_w, hfb_w, by omega, hfr⟩)

/-- Sweep all `len` items at `lvl0 = 1`, assigning consecutive packed root slot codes
`packSlotCode qB 1 0 s1` to items with `f1 = 0` and returning the total count assigned. -/
def pass1RootScanLoopProg : (ItemBufEnv × ℕ) × ℕ → Memory.Prog ℕ
  | (e, len) => forRangeFoldProg pass1RootScanStepProg e len 0

/-- Non-exposed safety domain for `pass1RootScanLoopProg`, discharged by `pass1RootScan_spec`. -/
def Pass1RootScanPre (w : ℕ) : (ItemBufEnv × ℕ) × ℕ → Memory.State → Prop
  | (e, len), s => forRangeFoldSafe pass1RootScanStepProg Pass1RootScanStepPre w e len 0 s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1RootScanLoopProg`. -/
theorem realizesBounded_pass1RootScanLoop :
    RealizesBounded .exact pass1RootScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1RootScanPre (fun _ _ => 0) := by
  have hloop := realizesBounded_forRangeFoldProg realizesBounded_pass1RootScanStep
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => by
      dsimp only [pass1RootScanStepProg]
      rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega
  realize [hloop]
  rcases d with ⟨e, len⟩
  exact h

/-- Loop invariant and postcondition of `pass1RootScanLoopProg` after scanning the first `k`
records of `canonicalItemBuf`. -/
structure Pass1RootInv {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (act : Finset (Fin len)) (s₀ : Memory.State) (k s1 : ℕ) (s : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s.frontier = s₀.frontier
  /-- Current state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s
  /-- Running counter equals the number of active indices strictly below `k`. -/
  cnt_eq : s1 = pass1ExtCount 1 1 act k
  /-- Active indices below `k` receive packed root slot code `(1, 0, act.orderedRank i)`; all other
  records are unchanged from `s₀`. -/
  items : ∀ i : Fin len,
    readItemTuple (canonicalItemBuf h w base) s.mem i.val =
      if i ∈ act ∧ i.val < k then
        { readItemTuple (canonicalItemBuf h w base) s₀.mem i.val with
          f1 := packSlotCode ((canonicalSchedule h).idBits 1 / 4) 1 0 (act.orderedRank i) }
      else readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
  /-- Every bitstream slice disjoint from the `len`-record item-buffer prefix is unchanged. -/
  outside_eq : ∀ off wd,
    (off + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h) ∨
      workSubtreeItemsOffOf (canonicalSchedule h) +
        len * (6 * descFieldBits (canonicalSchedule h) + 1) ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem

private theorem workMax_le_root_shiftBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    workMaxSubtreeItems (canonicalSchedule h) ≤ 2 ^ ((canonicalSchedule h).idBits 1 / 4) := by
  let P := canonicalSchedule h
  have h6d : 6 * P.delta 1 ≤ P.nFloor 1 :=
    canonicalSchedule_six_mul_delta_le_nFloor h (Nat.one_le_of_lt P.two_le_depth)
  have hnh : P.nHigh 1 = P.nFloor 1 + P.delta 1 := P.nHigh_one
  have hwm : workMaxSubtreeItems P ≤ 2 * P.nFloor 1 := by
    dsimp only [workMaxSubtreeItems]
    omega
  have hqb : (canonicalSchedule h).idBits 1 / 4 = Nat.clog 2 (2 * max (P.nFloor 1) 1) := by
    rw [canonicalSchedule_idBits_eq h 1]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h 1, Nat.mul_div_cancel_left _ (by decide)]
  refine hwm.trans ?_
  rw [hqb]
  exact (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _)).trans (Nat.le_pow_clog Nat.one_lt_two _)

/-- Pre-forest `Memory.FramedTriple` and `Pass1RootScanPre` for `pass1RootScanLoopProg` over any
unassigned root subset `act : Finset (Fin len)` under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`). -/
theorem pass1RootScan_spec {U V n R p_min q_min p_max q_max w base len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {act : Finset (Fin len)} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hskip : ∀ k : Fin len, k ∉ act →
      (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 ≠ 0)
    (hzero : ∀ k ∈ act, (readItemTuple (canonicalItemBuf h w base) s₀.mem k.val).f1 = 0) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let env : ItemBufEnv × ℕ := (canonicalItemBuf h w base, P.idBits 1 / 4)
    Pass1RootScanPre w (env, len) s₀ ∧
    Memory.FramedTriple w s₀ (pass1RootScanLoopProg (env, len)) (6 * len)
      (Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 w))
      (fun res s' => res = act.card ∧ Pass1RootInv h w base act s₀ len res s') := by
  intro P sb env
  let buf := canonicalItemBuf h w base
  have hctx := canonical_preForest_ctx h hU
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hparts := canonical_slotCode_parts_lt_shiftBits h le_rfl h1d
  have hlen_fit : len < 2 ^ w := (hlen.trans_lt (canonical_workMax_lt_two_pow_ptrBits h)).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (canonical_ptrBits_bounds h hU).2)
  refine forRangeFoldProg_framed (Pass1RootInv h w base act s₀)
    ⟨rfl, hwf₀, (pass1ExtCount_zero 1 1 act).symm,
      fun _ => Eq.symm (ite_eq_right fun hm => Nat.not_lt_zero _ hm.2), fun _ _ _ => rfl⟩
    (fun k hk s1 s hinv _ => ?_) (fun res s' hinv _ => ⟨?_, hinv⟩)
  · have hfr_s := hfr.trans_eq hinv.frontier_eq.symm
    obtain ⟨hrd_pre, hpos, -, -, -⟩ := pass1_readItem_step (buf := buf)
      (hctx.itemBuf_valid hfr_s ((Nat.succ_le_of_lt hk).trans hlen))
    have ht₀ := (hinv.items ⟨k, hk⟩).trans (ite_eq_right fun hm => Nat.lt_irrefl k hm.2)
    by_cases hk_act : (⟨k, hk⟩ : Fin len) ∈ act
    · have hf1 : (readItemTuple buf s.mem k).f1 = 0 :=
        (congrArg ItemTuple.f1 ht₀).trans (hzero ⟨k, hk⟩ hk_act)
      have hs1_eq : s1 = act.orderedRank ⟨k, hk⟩ := by
        rw [hinv.cnt_eq, pass1ExtCount, ite_eq_right (Nat.lt_irrefl 1), Finset.orderedRank]
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      have hs1_le : s1 ≤ k := hs1_eq.le.trans
        (le_of_le_of_eq (Finset.card_le_card fun i hi =>
          Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2) (Fin.card_Iio ⟨k, hk⟩))
      have hcode_lt := canonical_packSlotCode_lt h le_rfl h1d
        ((Nat.lt_succ_of_le h1d).trans hparts.depth_succ_lt) (Nat.two_pow_pos _)
        ((lt_of_le_of_lt hs1_le hk).trans_le (hlen.trans (workMax_le_root_shiftBits h)))
      obtain ⟨-, hwr_ft⟩ := writeItemNewCode_framedTriple (e := buf)
        (hctx.itemBuf_valid hfr_s hlen) hk hinv.wf hcode_lt
      obtain ⟨hslo, hshi⟩ := pass1_f1_slot_bounds (w := w) (base := base) h hk
      refine ⟨⟨hrd_pre, fun _ => ⟨lt_of_le_of_lt (by omega) hlen_fit,
          hcode_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hctx.fb_le_w)⟩⟩, ?_⟩
      dsimp only [pass1RootScanStepProg]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hctx.w_pos _ _ _ hpos hfr_s
        (Memory.FramedTriple.ite (fun _ => ?_) (fun hn => absurd hf1 hn))
      refine Memory.FramedTriple.mono ?_ (show 0 + 4 ≤ 4 by omega) (fun _ _ => id)
      refine (packSlotCode_framedTriple _ s).call_eq (Set.empty_subset _)
        (hwr_ft.call (c₂ := 0) subset_rfl fun _ _ hp _ => Memory.FramedTriple.pure ?_)
      refine ⟨hp.frontier_eq.trans hinv.frontier_eq, hp.wf, ?_,
        pass1_items_step hk hk_act hinv.items (by rw [hp.self_eq, ht₀, hs1_eq]) hp.other_eq,
        fun o d hi => (hp.outside_eq o d (hi.imp (·.trans hslo) hshi.trans)).trans
          (hinv.outside_eq o d hi)⟩
      rw [hinv.cnt_eq, pass1ExtCount, pass1ExtCount, ite_eq_right (Nat.lt_irrefl 1),
        ite_eq_right (Nat.lt_irrefl 1), Fin.card_filter_val_lt_succ hk, ite_eq_left hk_act]
    · have hf1 : (readItemTuple buf s.mem k).f1 ≠ 0 :=
        fun hz => hskip ⟨k, hk⟩ hk_act ((congrArg ItemTuple.f1 ht₀).symm.trans hz)
      refine ⟨⟨hrd_pre, fun hz => absurd hz hf1⟩, ?_⟩
      dsimp only [pass1RootScanStepProg]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hctx.w_pos _ _ _ hpos hfr_s
        (Memory.FramedTriple.ite (fun hz => absurd hz hf1) fun _ => Memory.FramedTriple.pure ?_)
      exact ⟨hinv.frontier_eq, hinv.wf,
        hinv.cnt_eq.trans (pass1ExtCount_skip 1 1 hk hk_act).symm,
        pass1_items_skip hk hk_act hinv.items, hinv.outside_eq⟩
  · rw [hinv.cnt_eq, pass1ExtCount, ite_eq_right (Nat.lt_irrefl 1),
      Finset.filter_true_of_mem fun i _ => i.isLt]

/-! ## Section 3: Closed Non-Vacuity Witness -/

/-- Unconditional closed witness exercising the level-`1` root slot-assignment loop at `len = 3`
(index `1` skipped with `f1 = 1`, indices `0` and `2` assigned slots `0` and `1`). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s' : Memory.State),
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h (2 * L) 0
      let qB := P.idBits 1 / 4
      (readItemTuple buf s'.mem 0).f1 = packSlotCode qB 1 0 0 ∧
      (readItemTuple buf s'.mem 1).f1 = 1 ∧
      (readItemTuple buf s'.mem 2).f1 = packSlotCode qB 1 0 1 := by
  obtain ⟨L, h, s₀, hd4, -, hfr₀, hwf₀, -, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := le_trans (by decide) hd4
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have h3_hi : 3 ≤ P.nHigh 1 := by
    have := P.nLow_pos h1d
    have := delta_pos_of_le_depth h h1d
    have := P.nHigh_sub_nLow le_rfl h1d
    dsimp only [TreeSchedule.waitCap, P] at *
    omega
  have h3_wm := h3_hi.trans (nHigh_le_workMax P le_rfl h1d)
  have h1_fb : 1 < 2 ^ descFieldBits P :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hctx.fb_pos)
  have hfr_f := canonical_forest_frontier hfr₀
  let buf := canonicalItemBuf h w 0
  obtain ⟨_, s₁, -, -, -, -, hw0⟩ := (writeItemNewCode_framedTriple (e := buf)
    (hctx.itemBuf_valid hfr_f h3_wm) (by decide : 0 < 3) hwf₀
    (Nat.zero_lt_of_lt h1_fb)).2.exists_eq
  obtain ⟨_, s₂, -, -, -, -, hw1⟩ := (writeItemNewCode_framedTriple (e := buf)
    (hctx.itemBuf_valid (hfr_f.trans_eq hw0.frontier_eq.symm) h3_wm)
    (by decide : 1 < 3) hw0.wf h1_fb).2.exists_eq
  obtain ⟨_, s, -, -, -, -, hw2⟩ := (writeItemNewCode_framedTriple (e := buf)
    (hctx.itemBuf_valid (hfr_f.trans_eq (hw1.frontier_eq.trans hw0.frontier_eq).symm) h3_wm)
    (by decide : 2 < 3) hw1.wf (Nat.zero_lt_of_lt h1_fb)).2.exists_eq
  have hfr_s := (hw2.frontier_eq.trans hw1.frontier_eq).trans hw0.frontier_eq
  have hf0 : (readItemTuple buf s.mem 0).f1 = 0 := congrArg ItemTuple.f1
    (((hw2.other_eq 0 (by decide)).trans (hw1.other_eq 0 (by decide))).trans hw0.self_eq)
  have hf1 : (readItemTuple buf s.mem 1).f1 = 1 :=
    congrArg ItemTuple.f1 ((hw2.other_eq 1 (by decide)).trans hw1.self_eq)
  have hf2 : (readItemTuple buf s.mem 2).f1 = 0 := congrArg ItemTuple.f1 hw2.self_eq
  let act : Finset (Fin 3) := {0, 2}
  obtain ⟨_, s', -, -, -, -, -, hrt⟩ := (pass1RootScan_spec (base := 0) (act := act) le_rfl
    (hfr_f.trans_eq hfr_s.symm) hw2.wf h3_wm
    (fun k hk => by
      rcases k with ⟨_ | _ | _ | _, hk'⟩
      · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hk
      · exact fun hz => absurd (hf1.symm.trans hz) (by decide)
      · exact absurd (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))) hk
      · omega)
    (fun k hk => by
      rcases k with ⟨_ | _ | _ | _, hk'⟩
      · exact hf0
      · exact absurd hk (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)))
      · exact hf2
      · omega)).2.exists_eq
  refine ⟨L, h, s', ?_, ?_, ?_⟩
  · have h0 := congrArg ItemTuple.f1 ((hrt.items 0).trans (ite_eq_left (by decide)))
    exact h0.trans (congrArg (packSlotCode _ 1 0) (by decide))
  · exact (congrArg ItemTuple.f1 ((hrt.items 1).trans (ite_eq_right (by decide)))).trans hf1
  · have h2 := congrArg ItemTuple.f1 ((hrt.items 2).trans (ite_eq_left (by decide)))
    exact h2.trans (congrArg (packSlotCode _ 1 0) (by decide))

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
