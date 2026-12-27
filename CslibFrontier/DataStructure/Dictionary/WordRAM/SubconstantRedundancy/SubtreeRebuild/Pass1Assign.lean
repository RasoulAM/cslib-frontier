/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1LeafScan
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.RadixRun
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtablesBuild
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Levels
import CslibFrontier.Tactic.StrideOmega

/-!
# End-to-End Pass-1 Subtree-Rebuild Slot Assignment

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Composes the per-leaf ID sort
(`LeafSort.sortLeavesByIdGenProg`), leaf-wait initialization (`pass1InitLeafWaitProg`), the leaf
scan (`pass1LeafScanLoopProg`), the bottom-up inner-level scan loop (`depth - 1` down to
`max 2 lvl0`), and (when `lvl0 = 1`) the level-`1` root slot-assignment scan into a single
pre-forest `Memory.Prog ℕ` (`sortAndPass1AssignProg`) returning the new level-`1` root item count
(`0` when `2 ≤ lvl0`), without `TreeMemRep`, `RootPoolRep`, or operation-mode branching:

1. **Footprint, `Pass1Post`, and cost (`§1`)**: defines `pass1Footprint` (touching only `scratch`,
   the four radix/item workspace regions, and in-subtree `wait` and leaf `sub3`/`leafSub2` spans),
   lifts the flat pre-forest frame to `ModifiesStore` for every `fr ≤ s₀.frontier`, proves
   `CanonicalActiveCode`, slot-code injectivity, and tag preservation, and bounds total memory cost
   by `2912 * S_sum + len * ∑ j ∈ Finset.Icc (max 2 lvl0) P.depth, pass1EdgeCost P j`.
2. **Driver and canonical specification (`§2`)**: composes the sort, leaf initialization, leaf scan,
   and the bottom-up inner-level and root scan loops from `Pass1Levels.lean`; exports
   `Pass1AssignInput` (`41` words), `SortPass1Post`, `sortAndPass1AssignProg`,
   `SortAndPass1AssignPre`, `realizesBounded_sortAndPass1Assign` (`work = 0`), and
   `sortAndPass1Assign_spec` (including `canonLeafSortedList` and `canonSubtreeWaitEntries`
   agreement).
3. **Closed non-vacuity witnesses (`§3`)**: exercises `sortAndPass1Assign_spec` unconditionally at
   `lvl0 = P.depth` and `Fits w` on all `41` encoded words of `Pass1AssignInput` at
   `U = V = 2 ^ (2 * L)`.

## Main definitions

* `SubtreeRebuild.pass1Footprint`: non-resizing `StoreFootprint CoreRegion` of Pass 1 (five full
  scratch/workspace regions, in-subtree `wait` and leaf `nodeMeta` spans, and empty on all other
  `19` regions including `seeds`, `altSeeds`, `path`, `rootPref`, `bridgeSeed`,
  `rootOverflowSlots`, `rootPoolDir`, and `valStore`).
* `SubtreeRebuild.Pass1Post`: postcondition of Pass-1 assignment on a sorted item listing,
  including `CanonicalActiveCode` (monotone in `count1` and `extLen`), `code_inj`, `tags_eq`,
  `leaf_rep`, `inner_rep`, `wait_rep`, `root_items`, `ext_items`, `outside_eq`, and `ModifiesStore`
  `frame` for every `fr ≤ s₀.frontier`.
* `SubtreeRebuild.Pass1AssignInput`, `SubtreeRebuild.encPass1AssignInput`,
  `SubtreeRebuild.Pass1AssignInput.ofLayout`: `41`-word runtime input record, its faithful register
  encoding, and projection from `TreeLayout`.
* `SubtreeRebuild.SortPass1Post`: postcondition of `sortAndPass1Assign_spec`, pairing the sorting
  permutation `τ` (`canonLeafSortedList` and `Pass1Post`) with `canonSubtreeWaitEntries` agreement.
* `SubtreeRebuild.sortAndPass1AssignProg`, `SubtreeRebuild.SortAndPass1AssignPre`: end-to-end
  Pass-1 program and its non-exposed safety domain.

## Main results

* `SubtreeRebuild.realizesBounded_sortAndPass1Assign`: uniform parameter-free
  `RealizesBounded .exact` certificate (`work = 0`) for `sortAndPass1AssignProg`.
* `SubtreeRebuild.sortAndPass1Assign_spec`: end-to-end pre-forest `Memory.FramedTriple` and
  `SortAndPass1AssignPre` under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`).

## Implementation notes

`sortAndPass1Assign_spec` drops `V ≤ 2 ^ w` on its `Memory.FramedTriple` (requiring only
`U ≤ 2 ^ w`); instantiating `realizesBounded_sortAndPass1Assign` on a word-bounded
`Pass1AssignInput` still needs the weak bound `V ≤ 2 ^ w` solely because `ls.leafSlotsBaseOff` sits
inside `LeafStageEnv`. Root-pool initialization (for initial construction at `lvl0 = 1`) is left
to the downstream materialization pass so Pass 1 stays strictly pre-forest and independent of
insert/delete/init/no-op mode. Two closing unconditional `private example`s exercise (1)
`sortAndPass1Assign_spec` at `U = V = 2 ^ (2 * L)`, `lvl0 = P.depth`, `len = leafN P + 1` in
reverse ID order, and (2) `Fits w` on all `41` encoded words of `Pass1AssignInput` at
`U = V = 2 ^ (2 * L)` with `realizesBounded_sortAndPass1Assign` (the unconditional `len = 3`
root-scan witness lives in `Pass1Levels.lean`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

private theorem sub_rem_le {P : TreeSchedule} {j : ℕ} (h2 : 2 ≤ j) :
    P.depth - j + 1 ≤ P.depth :=
  Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
    (Nat.zero_lt_two.trans_le h2))

/-! ## Section 1: `CoreRegion` Footprint, `Pass1Post`, Injectivity, and Cost -/

/-- Non-resizing `CoreRegion` footprint of Pass 1 on subtree `(lvl0, u₀)`: all of `scratch`,
`workRadixArr`, `workRadixTmp`, `workRadixCnt`, and `items`, the in-subtree `wait` spans at levels
`2 ≤ j ≤ depth`, the in-subtree leaf `nodeMeta` spans in `sub3` (when `3 ≤ depth`) or `leafSub2`
(when `depth < 3`), and `∅` on all remaining `19` regions. -/
@[expose] def pass1Footprint {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (lvl0 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0)) : StoreFootprint CoreRegion where
  bits
  | .scratch | .workRadixArr | .workRadixTmp | .workRadixCnt | .items => Set.univ
  | .wait => Set.ofPred fun b =>
      ∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
        (canonicalSchedule h).InSubtree lvl0 u₀ j v ∧
          b ∈ (nodeSpanWith h .seeds j v.val .wait).bits
  | .sub3 => Set.ofPred fun b =>
      3 ≤ (canonicalSchedule h).depth ∧
        ∃ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
          (canonicalSchedule h).InSubtree lvl0 u₀ (canonicalSchedule h).depth v ∧
            b ∈ (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val .nodeMeta).bits
  | .leafSub2 => Set.ofPred fun b =>
      (canonicalSchedule h).depth < 3 ∧
        ∃ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
          (canonicalSchedule h).InSubtree lvl0 u₀ (canonicalSchedule h).depth v ∧
            b ∈ (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val .nodeMeta).bits
  | _ => ∅
  resize := ∅

private theorem pass1_modifiesStore {U V n R p_min q_min p_max q_max w base lvl0 fr : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ s' : Memory.State}
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hmod : Memory.Modifies (Ops.queryModSet h w base) s₀ s')
    (hout : Pass1Outside h w base lvl0 u₀.val s₀.mem s'.mem)
    (hfr : fr ≤ s₀.frontier) :
    ModifiesStore (pass1Footprint h lvl0 u₀)
      ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let P := canonicalSchedule h
  refine SubtreePrePass.coreModifies_of_scratch_stream_bits h (pass1Footprint h lvl0 u₀)
    (fun _ => trivial) hmod hfr fun o _ hcb => hout o 1 (fun j h2 hj h0j => ?_) (fun r hr => ?_) ?_
  · let b := subtreeBase P lvl0 u₀.val j
    let c := subtreeCount P lvl0 j
    let st := nodeWaitSliceBits P j
    have hbc := subtreeBase_add_count_le P h0j u₀
    have hwr := pass1_waitRow_in_region P h2 hj hbc
    refine hcb .wait hwr.1 hwr.2 fun q hq1 hq2 => ?_
    let s := ∑ i ∈ Finset.range j, levelWaitSliceBits P i
    change waitRegionOffOf P + s + b * st ≤ waitRegionOffOf P + q at hq1
    change waitRegionOffOf P + q < waitRegionOffOf P + s + (b + c) * st at hq2
    have hst : 0 < st := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.mul_zero] at hq1 hq2
      omega
    let rem := q - (s + b * st)
    have hrem_lt : rem < c * st := by
      rw [Nat.add_mul] at hq2
      omega
    have hr : rem / st < c := Nat.div_lt_of_lt_mul (hrem_lt.trans_eq (Nat.mul_comm c st))
    let v : Fin (P.numNodes j) := ⟨b + rem / st, (Nat.add_lt_add_left hr b).trans_le hbc⟩
    refine Set.mem_ofPred_eq.mpr ⟨j, h2, hj, v,
      (inSubtree_iff_range P u₀ v).mpr ⟨h0j, Nat.le_add_right b _, Nat.add_lt_add_left hr b⟩,
      Set.mem_Ico.mpr ?_⟩
    have hdm := Nat.div_add_mod rem st
    have hml := Nat.mod_lt rem hst
    rw [Nat.mul_comm st (rem / st)] at hdm
    change s + (b + rem / st) * st ≤ q ∧ q < s + (b + rem / st) * st + st
    rw [Nat.add_mul]
    omega
  · have hbc := subtreeBase_add_count_le P hlvl0_d u₀
    let v : Fin (P.numNodes P.depth) := ⟨_, (Nat.add_lt_add_left hr _).trans_le hbc⟩
    have hv := (inSubtree_iff_range P u₀ v).mpr
      ⟨hlvl0_d, Nat.le_add_right _ r, Nat.add_lt_add_left hr _⟩
    let sp := nodeSpanWith h .seeds P.depth v.val .nodeMeta
    obtain ⟨ho, hl⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base v
    have hfit := nodeSpanWith_fit h (Or.inl rfl) P.two_le_depth le_rfl v.isLt .nodeMeta
    dsimp only [v] at ho ⊢
    rw [← ho, ← hl]
    refine hcb sp.port (Nat.le_add_right _ _) hfit fun q hq1 hq2 => ?_
    have hmem : q ∈ sp.bits := Set.mem_Ico.mpr ⟨Nat.le_of_add_le_add_left hq1,
      Nat.lt_of_add_lt_add_left (hq2.trans_eq (Nat.add_assoc _ _ _))⟩
    by_cases h3 : 3 ≤ P.depth
    · dsimp only [sp, nodeSpanWith]
      rw [ite_eq_left h3]
      exact Set.mem_ofPred_eq.mpr ⟨h3, v, hv, hmem⟩
    · dsimp only [sp, nodeSpanWith]
      rw [ite_eq_right h3, ite_eq_right (Nat.lt_irrefl P.depth)]
      exact Set.mem_ofPred_eq.mpr ⟨Nat.lt_of_not_ge h3, v, hv, hmem⟩
  · have h13 : o + 1 ≤ workRadixArrOffOf P ∨ workRadixTmpOffOf P ≤ o :=
      hcb .workRadixArr le_rfl le_rfl fun _ _ _ => Set.mem_univ _
    have h14 : o + 1 ≤ workRadixTmpOffOf P ∨ workRadixCntOffOf P ≤ o :=
      hcb .workRadixTmp le_rfl le_rfl fun _ _ _ => Set.mem_univ _
    have h15 : o + 1 ≤ workRadixCntOffOf P ∨ workSubtreeItemsOffOf P ≤ o :=
      hcb .workRadixCnt le_rfl le_rfl fun _ _ _ => Set.mem_univ _
    have h16 : o + 1 ≤ workSubtreeItemsOffOf P ∨ workBucketCntOffOf P ≤ o :=
      hcb .items le_rfl le_rfl fun _ _ _ => Set.mem_univ _
    change o + 1 ≤ workRadixArrOffOf P ∨ workBucketCntOffOf P ≤ o
    omega

/-- Postcondition of Pass-1 slot assignment on a sorted subtree item listing `xk`. -/
structure Pass1Post {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment) (lvl0 : ℕ)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base g s'.mem
  /-- Returned value is the level-`1` root item count when `lvl0 = 1`, and `0` otherwise. -/
  rootCnt_eq : res = if lvl0 = 1 then
    (canonUnplacedDown (canonicalSchedule h) g xk ((canonicalSchedule h).depth - 1)
      (Nat.sub_le _ _)).card else 0
  /-- Returned root item count never exceeds `P.tableCap 1`. -/
  rootCnt_le_cap : res ≤ (canonicalSchedule h).tableCap 1
  /-- At `lvl0 = 1`, `res + P.branchFactor 1 * P.nLow 2 = len`. -/
  rootCnt_card : lvl0 = 1 →
    res + (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 = len
  /-- Every assigned `f1` is a `CanonicalActiveCode` for any `count1 ≥ res` (at `lvl0 = 1`) and
  `extLen ≥ len - P.nLow lvl0` (at `2 ≤ lvl0`). -/
  active_code : ∀ {count1 extLen : ℕ},
    (lvl0 = 1 → res ≤ count1) → (2 ≤ lvl0 → len - (canonicalSchedule h).nLow lvl0 ≤ extLen) →
    ∀ k : Fin len, CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits lvl0 / 4) lvl0 count1 extLen
      (readItemTuple (canonicalItemBuf h w base) s'.mem k.val).f1
  /-- Assigned destination slot codes in `f1` are pairwise distinct across all `k : Fin len`. -/
  code_inj : Function.Injective fun k : Fin len =>
    (readItemTuple (canonicalItemBuf h w base) s'.mem k.val).f1
  /-- Every item preserves its `(oldCode, highVal)` tags in `(f4, f5)`. -/
  tags_eq : ∀ k : Fin len,
    (readItemTuple (canonicalItemBuf h w base) s'.mem k.val).f4 = oldCode k ∧
    (readItemTuple (canonicalItemBuf h w base) s'.mem k.val).f5 = highVal k
  /-- Every subtree leaf is finalized with its `subsetEquiv` rank and matching slot codes. -/
  leaf_rep : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
    Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal s'.mem
  /-- Every inner subtree level `max 2 lvl0 ≤ j < depth` has full `P.tableCap j` placed fibers and
  assigns each placed item its exact relative node `r` and in-fiber `orderedRank` slot `sl`. -/
  inner_rep :
    let P := canonicalSchedule h
    ∀ j (h2 : 2 ≤ j), lvl0 ≤ j → ∀ (hlt : j < P.depth),
      let Uj := canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)
      let Uj1 := canonUnplacedDown P g xk (P.depth - j + 1)
        (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
          (Nat.zero_lt_two.trans_le h2)))
      (∀ v : Fin (P.numNodes j), P.InSubtree lvl0 u₀ j v →
        (Uj.filter fun i => g.nodeAt j hlt.le (xk i) = v ∧ i ∉ Uj1).card = P.tableCap j) ∧
      ∀ k ∈ Uj, k ∉ Uj1 →
        let r := (g.nodeAt j hlt.le (xk k)).val - subtreeBase P lvl0 u₀.val j
        let sl :=
          (Uj.filter fun i => g.nodeAt j hlt.le (xk i) = g.nodeAt j hlt.le (xk k)).orderedRank k
        r < subtreeCount P lvl0 j ∧ sl < P.tableCap j ∧
        readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
          pass1CoordTuple g j (Nat.one_le_of_lt h2) hlt.le (xk k)
            (packSlotCode (P.idBits lvl0 / 4) j r sl) (oldCode k) (highVal k)
  /-- Every subtree waiting-list row at `max 2 lvl0 ≤ j ≤ depth` matches `canonUnplacedDown`. -/
  wait_rep :
    let P := canonicalSchedule h
    ∀ j (h2 : 2 ≤ j), lvl0 ≤ j → ∀ (hj : j ≤ P.depth),
      let b := subtreeBase P lvl0 u₀.val j
      let Uj1 := canonUnplacedDown P g xk (P.depth - j + 1)
        (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
          (Nat.zero_lt_two.trans_le h2)))
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
        (subtreeCount P lvl0 j) h2 hj
        (fun r => Uj1.filter fun i => (g.nodeAt j hj (xk i)).val = b + r) len s'.mem
  /-- At `lvl0 = 1`, every remaining item in `canonUnplacedDown ... (depth - 1)` holds level-`1`
  coordinates at `u₀` and packed root slot code `(1, 0, orderedRank k)`. -/
  root_items : lvl0 = 1 →
    let P := canonicalSchedule h
    let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
    ∀ k ∈ U₁,
      U₁.orderedRank k < res ∧
      (g.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) (xk k)).val = u₀.val ∧
      readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
        pass1CoordTuple g 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)
          (packSlotCode (P.idBits 1 / 4) 1 0 (U₁.orderedRank k)) (oldCode k) (highVal k)
  /-- For `2 ≤ lvl0`, the external overflow set has size `len - P.nLow lvl0 ≤ P.waitCap lvl0`, and
  each external item holds level-`(lvl0 - 1)` coordinates and packed code
  `(depth + 1, 0, orderedRank k)`. -/
  ext_items : ∀ (h2 : 2 ≤ lvl0),
    let P := canonicalSchedule h
    let Uext := canonUnplacedDown P g xk (P.depth - lvl0 + 1)
      (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
        (Nat.zero_lt_two.trans_le h2)))
    Uext.card + P.nLow lvl0 = len ∧ Uext.card ≤ P.waitCap lvl0 ∧
    ∀ k ∈ Uext,
      readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
        pass1CoordTuple g (lvl0 - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hlvl0_d)
          (xk k) (packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (Uext.orderedRank k))
          (oldCode k) (highVal k)
  /-- Every bitstream slice disjoint from all subtree waiting-list rows, all subtree leaf
  `leafSubBitOff` slices, and `[workRadixArrOffOf P, workBucketCntOffOf P)` is unchanged. -/
  outside_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    ∀ off wd,
      (∀ j, 2 ≤ j → j ≤ P.depth → lvl0 ≤ j →
        let b := subtreeBase P lvl0 u₀.val j
        let c := subtreeCount P lvl0 j
        off + wd ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∨
          waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ off) →
      (∀ r < subtreeCount P lvl0 P.depth,
        let u := subtreeBase P lvl0 u₀.val P.depth + r
        off + wd ≤ leafSubBitOff tl.leafStageEnv u ∨
          leafSubBitOff tl.leafStageEnv u + leafSubBitsOf P ≤ off) →
      (off + wd ≤ workRadixArrOffOf P ∨ workBucketCntOffOf P ≤ off) →
      readBitsAt tl.mm.streamBase off wd w s'.mem = readBitsAt tl.mm.streamBase off wd w s₀.mem
  /-- `CoreRegion`-level `ModifiesStore` frame under `pass1Footprint` for every frontier
  `fr ≤ s₀.frontier` (covering both `base + totalSpaceWords h w` and `s₀.frontier`). -/
  frame : ∀ fr, fr ≤ s₀.frontier →
    ModifiesStore (pass1Footprint h lvl0 u₀)
      ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem))

private theorem unplaced_split_first {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (k : Fin len) (t : ℕ) (ht : t + 1 ≤ P.depth) :
    k ∉ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth) ∨
    (∃ (j : ℕ) (_ : P.depth - t ≤ j) (_ : j < P.depth) (h1 : 1 ≤ j),
      k ∈ canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _) ∧
      k ∉ canonUnplacedDown P g xk (P.depth - j + 1)
        (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth) h1))) ∨
    k ∈ canonUnplacedDown P g xk (t + 1) ht := by
  induction t with
  | zero => exact (Classical.em _).elim (fun h => Or.inr (Or.inr h)) Or.inl
  | succ t ih =>
    rcases ih (Nat.le_of_succ_le ht) with h0 | ⟨j, hlo, hlt, h1, ha, hb⟩ | hin
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨j, by omega, hlt, h1, ha, hb⟩)
    · by_cases hin' : k ∈ canonUnplacedDown P g xk (t + 2) ht
      · exact Or.inr (Or.inr hin')
      · refine Or.inr (Or.inl ⟨P.depth - (t + 1), le_rfl, by omega, by omega, ?_, ?_⟩)
        · rwa [canonUnplacedDown_congr g xk (by omega : P.depth - (P.depth - (t + 1)) = t + 1) _
            (Nat.le_of_succ_le ht)]
        · rwa [canonUnplacedDown_congr g xk (by omega : P.depth - (P.depth - (t + 1)) + 1 = t + 2)
            _ ht]

private def Pass1SlotTag {P : TreeSchedule} (scheme : DynamicMatching.Scheme (leafU P) (leafN P))
    (g : P.SeedAssignment) {len : ℕ} (xk : Fin len → Fin P.paddedUniv)
    (lvl0 subRoot : ℕ) (k : Fin len) (ℓ r sl : ℕ) : Prop :=
  (ℓ = 1 ∧ k ∈ canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _) ∧
    sl = (canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)).orderedRank k) ∨
  (∃ (_ : 2 ≤ ℓ) (hlt : ℓ < P.depth),
    k ∈ canonUnplacedDown P g xk (P.depth - ℓ) (Nat.sub_le _ _) ∧
    (g.nodeAt ℓ hlt.le (xk k)).val = subtreeBase P lvl0 subRoot ℓ + r ∧
    sl = ((canonUnplacedDown P g xk (P.depth - ℓ) (Nat.sub_le _ _)).filter fun i =>
      g.nodeAt ℓ hlt.le (xk i) = g.nodeAt ℓ hlt.le (xk k)).orderedRank k) ∨
  (ℓ = P.depth ∧
    let LP := pass1LeafPlaced g xk (subtreeBase P lvl0 subRoot P.depth + r)
    let idOf : Fin len → Fin (leafU P) :=
      fun i => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)
    ∃ (hk : k ∈ LP) (hc : (LP.image idOf).card = leafN P),
      sl = (DynamicMatching.matching scheme (LP.image idOf) hc.le
        ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩).val) ∨
  (ℓ = P.depth + 1 ∧ ∃ (h2 : 2 ≤ lvl0),
    k ∈ canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2) ∧
    sl = (canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2)).orderedRank k)

private theorem pass1_classify_item {U V n R p_min q_min p_max q_max len w base lvl0 res : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {mem : ℕ → ℕ}
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hres_cap : res ≤ (canonicalSchedule h).tableCap 1)
    (hleaf : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal mem)
    (hinner : ∀ j (h2 : 2 ≤ j), lvl0 ≤ j → ∀ (hlt : j < (canonicalSchedule h).depth),
      Pass1InnerItems h w base lvl0 u₀.val j h2 hlt g xk oldCode highVal mem)
    (hroot : lvl0 = 1 →
      let P := canonicalSchedule h
      let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
      ∀ k ∈ U₁, U₁.orderedRank k < res ∧
        readItemTuple (canonicalItemBuf h w base) mem k.val =
          pass1CoordTuple g 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)
            (packSlotCode (P.idBits 1 / 4) 1 0 (U₁.orderedRank k)) (oldCode k) (highVal k))
    (hext : ∀ (h2 : 2 ≤ lvl0),
      let P := canonicalSchedule h
      let Uext := canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2)
      Uext.card + P.nLow lvl0 = len ∧ Uext.card ≤ P.waitCap lvl0 ∧
      ∀ k ∈ Uext, readItemTuple (canonicalItemBuf h w base) mem k.val =
        pass1CoordTuple g (lvl0 - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hlvl0_d)
          (xk k) (packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (Uext.orderedRank k))
          (oldCode k) (highVal k))
    (k : Fin len) :
    let P := canonicalSchedule h
    let qB := P.idBits lvl0 / 4
    let tup := readItemTuple (canonicalItemBuf h w base) mem k.val
    ∃ ℓ r sl, r < 2 ^ qB ∧ sl < 2 ^ qB ∧ tup.f1 = packSlotCode qB ℓ r sl ∧
      tup.f4 = oldCode k ∧ tup.f5 = highVal k ∧
      (∀ count1 extLen, (lvl0 = 1 → res ≤ count1) → (2 ≤ lvl0 → len - P.nLow lvl0 ≤ extLen) →
        CanonicalActiveCode P qB lvl0 count1 extLen tup.f1) ∧
      Pass1SlotTag scheme g xk lvl0 u₀.val k ℓ r sl := by
  intro P qB tup
  have : P.depth = (canonicalSchedule h).depth := rfl
  have h2d := P.two_le_depth
  have hparts := canonical_slotCode_parts_lt_shiftBits h hlvl0_1 hlvl0_d
  rcases unplaced_split_first g xk k (P.depth - max 2 lvl0) (by omega) with
      hnl | ⟨j, hlo, hlt, _, ha, hb⟩ | htop
  · obtain ⟨-, -, hin⟩ := xk_nodeAt_inSubtree hxk_img hlvl0_d le_rfl k
    obtain ⟨-, hk_lo, hk_hi⟩ := (inSubtree_iff_range P u₀ _).mp hin
    let r := (g.nodeAt P.depth le_rfl (xk k)).val - subtreeBase P lvl0 u₀.val P.depth
    have hr := Nat.sub_lt_left_of_lt_add hk_lo hk_hi
    have hk_lp : k ∈ pass1LeafPlaced g xk (subtreeBase P lvl0 u₀.val P.depth + r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Nat.add_sub_of_le hk_lo).symm, hnl⟩
    have hd := hleaf r hr
    have hit := hd.item_eq k hk_lp
    refine ⟨P.depth, r, _, hr.trans (hparts.subtreeCount_lt _ hlvl0_d le_rfl),
      (Fin.isLt _).trans hparts.leafN_lt, congrArg ItemTuple.f1 hit, congrArg ItemTuple.f4 hit,
      congrArg ItemTuple.f5 hit, fun _ _ _ _ => Or.inr (Or.inr (Or.inl
        ⟨r, _, hr, Fin.isLt _, congrArg ItemTuple.f1 hit⟩)),
      Or.inr (Or.inr (Or.inl ⟨rfl, hk_lp, hd.card_eq, rfl⟩))⟩
  · have h2j : 2 ≤ j := by omega
    have h0j : lvl0 ≤ j := by omega
    obtain ⟨-, -, hin⟩ := xk_nodeAt_inSubtree hxk_img h0j hlt.le k
    obtain ⟨-, hk_lo, -⟩ := (inSubtree_iff_range P u₀ _).mp hin
    obtain ⟨hr, hsl, hit⟩ := hinner j h2j h0j hlt k ha hb
    exact ⟨j, _, _, hr.trans (hparts.subtreeCount_lt j h0j hlt.le),
      hsl.trans (hparts.tableCap_lt j h0j hlt), congrArg ItemTuple.f1 hit,
      congrArg ItemTuple.f4 hit, congrArg ItemTuple.f5 hit,
      fun _ _ _ _ => Or.inr (Or.inl ⟨j, _, _, h2j, h0j, hlt, hr, hsl, congrArg ItemTuple.f1 hit⟩),
      Or.inr (Or.inl ⟨h2j, hlt, ha, (Nat.add_sub_of_le hk_lo).symm, rfl⟩)⟩
  · rcases Nat.eq_or_lt_of_le hlvl0_1 with rfl | h2
    · rw [canonUnplacedDown_congr g xk (by omega : P.depth - max 2 1 + 1 = P.depth - 1) _
        (Nat.sub_le _ _)] at htop
      obtain ⟨hrk, hit⟩ := hroot rfl k htop
      exact ⟨1, 0, _, Nat.two_pow_pos _,
        (hrk.trans_le hres_cap).trans (hparts.tableCap_lt 1 le_rfl h2d),
        congrArg ItemTuple.f1 hit, congrArg ItemTuple.f4 hit, congrArg ItemTuple.f5 hit,
        fun _ _ hc1 _ => Or.inl ⟨rfl, _, hrk.trans_le (hc1 rfl), congrArg ItemTuple.f1 hit⟩,
        Or.inl ⟨rfl, htop, rfl⟩⟩
    · rw [canonUnplacedDown_congr g xk (by omega : P.depth - max 2 lvl0 + 1 = P.depth - lvl0 + 1)
        _ (sub_rem_le h2)] at htop
      obtain ⟨hcard, hcap, hitems⟩ := hext h2
      let Uext := canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2)
      have hrk := Finset.mem_range.mp (Finset.image_orderedRank Uext ▸
        Finset.mem_image_of_mem Uext.orderedRank (show k ∈ Uext from htop))
      have hit := hitems k htop
      have hsl_lt : _ < 2 ^ qB :=
        ((hrk.trans_le hcap).trans_le (Nat.le_add_right _ 2)).trans hparts.extBound_lt
      exact ⟨P.depth + 1, 0, _, Nat.two_pow_pos _, hsl_lt,
        congrArg ItemTuple.f1 hit, congrArg ItemTuple.f4 hit, congrArg ItemTuple.f5 hit,
        fun _ _ _ heL => Or.inr (Or.inr (Or.inr ⟨h2, _,
          hrk.trans_le ((Nat.le_sub_of_add_le hcard.le).trans (heL h2)),
          congrArg ItemTuple.f1 hit⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, h2, htop, rfl⟩))⟩

private theorem pass1_slotTag_inj {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (leafU P) (leafN P)} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len ℓ r sl : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    {k₁ k₂ : Fin len}
    (ht₁ : Pass1SlotTag scheme g xk lvl0 u₀.val k₁ ℓ r sl)
    (ht₂ : Pass1SlotTag scheme g xk lvl0 u₀.val k₂ ℓ r sl) : k₁ = k₂ := by
  have h2d := P.two_le_depth
  rcases ht₁ with ⟨hℓ₁, hm₁, hs₁⟩ | ⟨h2₁, hlt₁, hm₁, hn₁, hs₁⟩ |
      ⟨hℓ₁, hk₁, hc₁, hs₁⟩ | ⟨hℓ₁, h2₁, hm₁, hs₁⟩ <;>
    rcases ht₂ with ⟨hℓ₂, hm₂, hs₂⟩ | ⟨h2₂, hlt₂, hm₂, hn₂, hs₂⟩ |
      ⟨hℓ₂, hk₂, hc₂, hs₂⟩ | ⟨hℓ₂, h2₂, hm₂, hs₂⟩
  any_goals omega
  · exact (Finset.orderedRank_strictMonoOn _).injOn hm₁ hm₂ (hs₁.symm.trans hs₂)
  · have hn : g.nodeAt ℓ hlt₁.le (xk k₁) = g.nodeAt ℓ hlt₁.le (xk k₂) :=
      Fin.ext (hn₁.trans hn₂.symm)
    rw [← hn] at hs₂
    refine (Finset.orderedRank_strictMonoOn _).injOn ?_ ?_ (hs₁.symm.trans hs₂)
    · exact Finset.mem_filter.mpr ⟨hm₁, rfl⟩
    · exact Finset.mem_filter.mpr ⟨hm₂, hn.symm⟩
  · obtain ⟨-, hn₁, -⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨-, hn₂, -⟩ := Finset.mem_filter.mp hk₂
    have hid := congrArg Subtype.val ((DynamicMatching.matching scheme _ hc₁.le).injective
      (Fin.ext (hs₁.symm.trans hs₂)))
    exact hload.fiber_id_inj hxk_inj hxk_img hlvl0_d h2d le_rfl
      (Fin.ext (hn₁.trans hn₂.symm)) hid
  · exact (Finset.orderedRank_strictMonoOn _).injOn hm₁ hm₂ (hs₁.symm.trans hs₂)

private theorem sum_range_rev_add_top {m d : ℕ} (hmd : m ≤ d) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range (d - m), f (d - 1 - t)) + f d = ∑ j ∈ Finset.Icc m d, f j := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hmd,
    Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect (fun k => f (m + k)) (d - m)]
  refine congrArg (· + f d) (Finset.sum_congr rfl fun t ht => congrArg f ?_)
  have := Finset.mem_range.mp ht
  omega

private theorem pass1_cost_le {U V n R p_min q_min p_max q_max lvl0 len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hlen_2nf : len ≤ 2 * (canonicalSchedule h).nFloor lvl0) :
    let P := canonicalSchedule h
    let m := max 2 lvl0
    let S_sum := ∑ j ∈ Finset.Icc lvl0 P.depth, subtreeCount P lvl0 j * P.nFloor j
    48 + (1130 * S_sum +
      ((4 * len + 156 * subtreeCount P lvl0 P.depth + 48) +
        (48 + (((294 + pass1EdgeCost P P.depth) * len +
            278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth)) +
          ((∑ t ∈ Finset.range (P.depth - m),
              (96 + 156 * subtreeCount P lvl0 (P.depth - 1 - t) +
                (296 + pass1EdgeCost P (P.depth - 1 - t)) * len)) + 6 * len))))) ≤
      2912 * S_sum + len * ∑ j ∈ Finset.Icc m P.depth, pass1EdgeCost P j := by
  intro P m S_sum
  change len ≤ 2 * P.nFloor lvl0 at hlen_2nf
  have hmd : m ≤ P.depth := max_le P.two_le_depth hlvl0_d
  let M := P.depth - m + 1
  have hM_cnt : M ≤ ∑ j ∈ Finset.Icc m P.depth, subtreeCount P lvl0 j := by
    calc M = ∑ _j ∈ Finset.Icc m P.depth, 1 := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.mul_one]
          omega
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
  have hcnt_S : ∑ j ∈ Finset.Icc m P.depth, subtreeCount P lvl0 j ≤ S_sum :=
    le_trans (Finset.sum_le_sum fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact Nat.le_mul_of_pos_right _
        ((P.nLow_pos hj2).trans (P.nLow_le (by omega) hj2).1))
      (Finset.sum_le_sum_of_subset fun j hj =>
        Finset.mem_Icc.mpr ⟨(le_max_right 2 lvl0).trans (Finset.mem_Icc.mp hj).1,
          (Finset.mem_Icc.mp hj).2⟩)
  have hleaf_S : subtreeCount P lvl0 P.depth * P.nFloor P.depth ≤ S_sum :=
    Finset.single_le_sum (f := fun j => subtreeCount P lvl0 j * P.nFloor j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hlvl0_d, le_rfl⟩)
  have hnf0_S : P.nFloor lvl0 ≤ S_sum :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
      (Finset.single_le_sum (f := fun j => subtreeCount P lvl0 j * P.nFloor j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlvl0_d⟩))
  have hM_len : M * len ≤ 4 * S_sum := by
    calc M * len ≤ (P.depth - lvl0 + 1) * (2 * P.nFloor lvl0) :=
          Nat.mul_le_mul (by omega) hlen_2nf
      _ = 2 * ((P.depth - lvl0 + 1) * P.nFloor lvl0) := Nat.mul_left_comm _ 2 _
      _ ≤ 2 * (2 * S_sum) :=
          Nat.mul_le_mul_left 2 (canonical_levels_mul_nFloor_le_two_sum h hlvl0_d)
      _ = 4 * S_sum := by omega
  have hcnt_eq := sum_range_rev_add_top hmd (subtreeCount P lvl0)
  have he_mul : (∑ t ∈ Finset.range (P.depth - m), pass1EdgeCost P (P.depth - 1 - t)) * len +
      pass1EdgeCost P P.depth * len = len * ∑ j ∈ Finset.Icc m P.depth, pass1EdgeCost P j := by
    rw [← Nat.add_mul, sum_range_rev_add_top hmd (pass1EdgeCost P), Nat.mul_comm]
  have h296 : (P.depth - m) * (296 * len) + 296 * len = 296 * (M * len) := by
    rw [Nat.mul_left_comm, ← Nat.mul_add, ← Nat.succ_mul]
  simp only [Nat.add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  omega

/-! ## Section 2: `Pass1AssignInput`, Driver, and Canonical Specification -/

/-- Compact `41`-word runtime input for `sortAndPass1AssignProg`. -/
structure Pass1AssignInput where
  /-- Split-leaf staging environment (`22` words). -/
  ls : LeafStageEnv
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Bit offset of the persistent `chooseTab` table (`chooseTabOffOf P`). -/
  chooseOff : ℕ
  /-- Primary radix-sort pair-array bit offset. -/
  arrBitOff : ℕ
  /-- Ping-pong radix-sort pair-array bit offset. -/
  tmpBitOff : ℕ
  /-- Radix-sort bucket-counter bit offset. -/
  cntBitOff : ℕ
  /-- Packed subtree-item buffer bit offset. -/
  itemsBitOff : ℕ
  /-- Pointer and radix-counter bit width (`ptrBitsOf P`). -/
  ptrBits : ℕ
  /-- Root level `lvl0` (`1 ≤ lvl0 ≤ depth`) of the rebuilt subtree. -/
  lvl0 : ℕ
  /-- Root node index `u₀ < P.numNodes lvl0` of the rebuilt subtree. -/
  subRoot : ℕ
  /-- Number of packed item records in the subtree buffer. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `41`-word register encoding of `Pass1AssignInput`. -/
word_enc_structure encPass1AssignInput : Pass1AssignInput where
  ls : encLeafStageEnv, sw : encStepWaitCtx, chooseOff : wordWords, arrBitOff : wordWords,
  tmpBitOff : wordWords, cntBitOff : wordWords, itemsBitOff : wordWords, ptrBits : wordWords,
  lvl0 : wordWords, subRoot : wordWords, len : wordWords

instance : WordEncoding Pass1AssignInput := ⟨41, encPass1AssignInput⟩

/-- Project a `Pass1AssignInput` from `tl : TreeLayout`, `chooseOff`, and subtree parameters
`(lvl0, subRoot, len)`. -/
@[expose] def Pass1AssignInput.ofLayout (tl : TreeLayout) (chooseOff lvl0 subRoot len : ℕ) :
    Pass1AssignInput :=
  ⟨tl.leafStageEnv, stepWaitCtxOf tl, chooseOff, tl.wl.workRadixArrOff, tl.wl.workRadixTmpOff,
    tl.wl.workRadixCntOff, tl.wl.workSubtreeItemsOff, tl.fe.ptrBits, lvl0, subRoot, len⟩

private def pass1AssignSortedProg : Pass1AssignInput × ℕ → Memory.Prog ℕ
  | (inp, idBits) => do
    let fb := inp.sw.de.descFieldBits
    let wp : WaitEnvParams :=
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.sc.w, inp.sw.de.descBaseOff, fb, inp.sw.depth⟩
    pass1InitLeafWaitProg
      ⟨wp, inp.itemsBitOff, inp.ls.cumBranchBitsDepth, inp.lvl0, inp.subRoot, inp.len⟩
    let r0 ← readDescCbbCapProg
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, fb, inp.sw.de.sc.w, inp.lvl0⟩
    let qB := r0.idBits / 4
    let baseLeaf := inp.subRoot <<< (inp.ls.cumBranchBitsDepth - r0.cumBranchBits)
    let buf : ItemBufEnv :=
      ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, fb, 6 * fb + 1⟩
    let lg : LeafGroupEnv :=
      ⟨inp.ls, inp.chooseOff, inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.itemsBitOff,
        fb, inp.ptrBits, idBits, qB, baseLeaf⟩
    pass1LeafScanLoopProg (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len)
    let ilEnv : Pass1InnerLevelsEnv := ⟨inp.sw, buf, qB, inp.lvl0, inp.subRoot, inp.len⟩
    if inp.lvl0 = 1 then
      pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - 2)
      pass1RootScanLoopProg ((buf, qB), inp.len)
    else
      pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - inp.lvl0)
      pure 0

private def Pass1AssignSortedPre (w : ℕ) : Pass1AssignInput × ℕ → Memory.State → Prop
  | (inp, idBits), s =>
    let fb := inp.sw.de.descFieldBits
    let wp : WaitEnvParams :=
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.sc.w, inp.sw.de.descBaseOff, fb, inp.sw.depth⟩
    let initArg : Pass1InitLeafWaitArgs :=
      ⟨wp, inp.itemsBitOff, inp.ls.cumBranchBitsDepth, inp.lvl0, inp.subRoot, inp.len⟩
    let s₁ := (Memory.spec 0).clientState s (pass1InitLeafWaitProg initArg)
    let loc0 : LevelDescLoc :=
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, fb, inp.sw.de.sc.w, inp.lvl0⟩
    let r0 := (Memory.spec 0).clientResult s₁ (readDescCbbCapProg loc0)
    let s₂ := (Memory.spec 0).clientState s₁ (readDescCbbCapProg loc0)
    let qB := r0.idBits / 4
    let baseLeaf := inp.subRoot <<< (inp.ls.cumBranchBitsDepth - r0.cumBranchBits)
    let buf : ItemBufEnv :=
      ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, fb, 6 * fb + 1⟩
    let lg : LeafGroupEnv :=
      ⟨inp.ls, inp.chooseOff, inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.itemsBitOff,
        fb, inp.ptrBits, idBits, qB, baseLeaf⟩
    let s₃ := (Memory.spec 0).clientState s₂
      (pass1LeafScanLoopProg (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len))
    let ilEnv : Pass1InnerLevelsEnv := ⟨inp.sw, buf, qB, inp.lvl0, inp.subRoot, inp.len⟩
    let s₄ := (Memory.spec 0).clientState s₃ (pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - 2))
    Fits w 6 ∧ Fits w (6 * fb + 1) ∧
    Pass1InitLeafWaitPre w initArg s ∧
    LevelDescAccessPre w loc0 s₁ ∧
    r0.cumBranchBits ≤ inp.ls.cumBranchBitsDepth ∧
    Fits w baseLeaf ∧
    Pass1LeafScanPre w (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len) s₂ ∧
    (inp.lvl0 = 1 →
      2 ≤ inp.sw.depth ∧ Pass1InnerLevelsPre w (ilEnv, inp.sw.depth - 2) s₃ ∧
      Pass1RootScanPre w ((buf, qB), inp.len) s₄) ∧
    (inp.lvl0 ≠ 1 →
      inp.lvl0 ≤ inp.sw.depth ∧ Pass1InnerLevelsPre w (ilEnv, inp.sw.depth - inp.lvl0) s₃)

private theorem realizesBounded_pass1AssignSorted :
    RealizesBounded .exact pass1AssignSortedProg WordEncoding.encode WordEncoding.encode
      Pass1AssignSortedPre (fun _ _ => 0) := by
  realize [realizesBounded_pass1InitLeafWait, realizesBounded_readDescCbbCap,
    realizesBounded_pass1LeafScanLoop, realizesBounded_pass1InnerLevelsLoop,
    realizesBounded_pass1RootScanLoop]
  all_goals
    rcases d with ⟨inp, idBits⟩
    obtain ⟨h6, hst, hinit, hr0, hcb, hbl, hls, heq1, hne1⟩ := h
    try dsimp only at *
    first
    | assumption
    | decide
    | (obtain ⟨hd2, hil, hrt⟩ := heq1 (by omega)
       assumption)
    | (obtain ⟨hld, hil⟩ := hne1 (by omega)
       assumption)
    | fits

/-- End-to-end Pass-1 subtree-rebuild program: reads `P.idBits P.depth`, sorts every leaf run in
place by compressed leaf ID via `sortLeavesByIdGenProg`, initializes `f1` and leaf waiting lists,
runs the leaf scan and bottom-up inner-level scans, and (when `inp.lvl0 = 1`) assigns level-`1`
root slot codes, returning the new root item count (`0` when `2 ≤ inp.lvl0`). -/
def sortAndPass1AssignProg (inp : Pass1AssignInput) : Memory.Prog ℕ := do
  let rd ← readDescCbbCapProg
    ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, inp.sw.de.descFieldBits,
      inp.sw.de.sc.w, inp.sw.depth⟩
  sortLeavesByIdGenProg
    ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, inp.sw.de.descFieldBits,
      inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.ptrBits, rd.idBits, inp.len⟩
  pass1AssignSortedProg (inp, rd.idBits)

/-- Non-exposed safety domain for `sortAndPass1AssignProg`, discharged by
`sortAndPass1Assign_spec`. -/
def SortAndPass1AssignPre (w : ℕ) (inp : Pass1AssignInput) (s : Memory.State) : Prop :=
  let locD : LevelDescLoc :=
    ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, inp.sw.de.descFieldBits,
      inp.sw.de.sc.w, inp.sw.depth⟩
  let rd := (Memory.spec 0).clientResult s (readDescCbbCapProg locD)
  let s₁ := (Memory.spec 0).clientState s (readDescCbbCapProg locD)
  let sInp : SortLeavesByIdInput :=
    ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, inp.sw.de.descFieldBits,
      inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.ptrBits, rd.idBits, inp.len⟩
  let s₂ := (Memory.spec 0).clientState s₁ (sortLeavesByIdGenProg sInp)
  LevelDescAccessPre w locD s ∧
  SortLeavesByIdPre w sInp s₁ ∧
  Pass1AssignSortedPre w (inp, rd.idBits) s₂

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`sortAndPass1AssignProg`. -/
theorem realizesBounded_sortAndPass1Assign :
    RealizesBounded .exact sortAndPass1AssignProg WordEncoding.encode WordEncoding.encode
      SortAndPass1AssignPre (fun _ _ => 0) := by
  realize [realizesBounded_readDescCbbCap, realizesBounded_sortLeavesByIdGen,
    realizesBounded_pass1AssignSorted]
  all_goals
    obtain ⟨hrd, hsort, hp1⟩ := h
    assumption

/-- Postcondition of `sortAndPass1Assign_spec`, pairing the sorting permutation `τ` (matching
`canonLeafSortedList` and `Pass1Post`) with `canonSubtreeWaitEntries` agreement on every in-range
waiting list. -/
structure SortPass1Post {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv)) (lvl0 : ℕ)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Existence of a permutation `τ` realizing `canonLeafSortedList` and `Pass1Post` from `s₀`. -/
  sorted_post : ∃ τ : Equiv.Perm (Fin len),
    List.ofFn (xk ∘ τ) = canonLeafSortedList (canonicalSchedule h) g S lvl0 hlvl0_d u₀ ∧
    Pass1Post h w base scheme g lvl0 hlvl0_d u₀ (xk ∘ τ) (oldCode ∘ τ) (highVal ∘ τ) s₀ res s'
  /-- Every in-subtree waiting list matches `canonSubtreeWaitEntries`, and every off-subtree waiting
  list is unchanged from `s₀`. -/
  wait_entries : ∀ j, 2 ≤ j → j ≤ (canonicalSchedule h).depth →
    ∀ v : Fin ((canonicalSchedule h).numNodes j),
      extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
          s'.mem j v.val =
        if (canonicalSchedule h).InSubtree lvl0 u₀ j v then
          canonSubtreeWaitEntries (canonicalSchedule h) g S lvl0 hlvl0_d u₀ j v.val
        else
          extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
            s₀.mem j v.val

section

variable {U V n R p_min q_min p_max q_max len w base : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment}
  {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
  {oldCode highVal : Fin len → ℕ}

private theorem mk_pass1Post {lvl0 res : ℕ} {s₀ s' : Memory.State}
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hfr_eq : s'.frontier = s₀.frontier) (hwf : Memory.WellFormed w s')
    (hready : SeedsAndDescReady h w base g s'.mem)
    (hres_eq : res = if lvl0 = 1 then
      (canonUnplacedDown (canonicalSchedule h) g xk ((canonicalSchedule h).depth - 1)
        (Nat.sub_le _ _)).card else 0)
    (hres_cap : res ≤ (canonicalSchedule h).tableCap 1)
    (hres_card : lvl0 = 1 →
      res + (canonicalSchedule h).branchFactor 1 * (canonicalSchedule h).nLow 2 = len)
    (hleaf : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
      Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal s'.mem)
    (hinner : ∀ j (h2 : 2 ≤ j), lvl0 ≤ j → ∀ (hlt : j < (canonicalSchedule h).depth),
      Pass1InnerItems h w base lvl0 u₀.val j h2 hlt g xk oldCode highVal s'.mem)
    (hwait : ∀ j (h2 : 2 ≤ j), lvl0 ≤ j → ∀ (hj : j ≤ (canonicalSchedule h).depth),
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val j
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase j b
        (subtreeCount P lvl0 j) h2 hj
        (fun r => (canonUnplacedDown P g xk (P.depth - j + 1) (sub_rem_le h2)).filter fun i =>
          (g.nodeAt j hj (xk i)).val = b + r) len s'.mem)
    (hroot : lvl0 = 1 →
      let P := canonicalSchedule h
      let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
      ∀ k ∈ U₁, U₁.orderedRank k < res ∧
        readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
          pass1CoordTuple g 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)
            (packSlotCode (P.idBits 1 / 4) 1 0 (U₁.orderedRank k)) (oldCode k) (highVal k))
    (hext : ∀ (h2 : 2 ≤ lvl0),
      let P := canonicalSchedule h
      let Uext := canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2)
      Uext.card + P.nLow lvl0 = len ∧ Uext.card ≤ P.waitCap lvl0 ∧
      ∀ k ∈ Uext, readItemTuple (canonicalItemBuf h w base) s'.mem k.val =
        pass1CoordTuple g (lvl0 - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hlvl0_d)
          (xk k) (packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (Uext.orderedRank k))
          (oldCode k) (highVal k))
    (hout : Pass1Outside h w base lvl0 u₀.val s₀.mem s'.mem)
    (hmod : Memory.Modifies (Ops.queryModSet h w base) s₀ s') :
    Pass1Post h w base scheme g lvl0 hlvl0_d u₀ xk oldCode highVal s₀ res s' := by
  have hcls := pass1_classify_item hlvl0_1 hlvl0_d u₀ hxk_img hres_cap hleaf hinner hroot hext
  refine ⟨hfr_eq, hwf, hready, hres_eq, hres_cap, hres_card,
    fun {c1 eL} hc1 heL k => ?_, fun k₁ k₂ heq => ?_, fun k => ?_, hleaf,
    fun j h2 h0j hlt => ⟨fun v hv =>
      (canonUnplacedDown_fiber_card hload hxk_inj hxk_img h2 hlt.le v hv).1, hinner j h2 h0j hlt⟩,
    hwait, fun h1 k hk => ?_, hext, hout,
    fun _ hfr => pass1_modifiesStore hlvl0_d u₀ hmod hout hfr⟩
  · obtain ⟨_, _, _, -, -, -, -, -, hact, -⟩ := hcls k
    exact hact c1 eL hc1 heL
  · obtain ⟨_, _, _, hr₁, hs₁, hf₁, -, -, -, ht₁⟩ := hcls k₁
    obtain ⟨_, _, _, hr₂, hs₂, hf₂, -, -, -, ht₂⟩ := hcls k₂
    obtain ⟨rfl, rfl, rfl⟩ := packSlotCode_inj hr₁ hs₁ hr₂ hs₂ (hf₁.symm.trans (heq.trans hf₂))
    exact pass1_slotTag_inj hload hxk_inj hxk_img ht₁ ht₂
  · obtain ⟨_, _, _, -, -, -, hf4, hf5, -, -⟩ := hcls k
    exact ⟨hf4, hf5⟩
  · subst h1
    obtain ⟨hrk, hit⟩ := hroot rfl k hk
    obtain ⟨-, hn, -⟩ := xk_nodeAt_inSubtree hxk_img le_rfl hlvl0_d k
    exact ⟨hrk, congrArg Fin.val hn, hit⟩

private theorem pass1_finish_root {s₀ s₄ : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (h1d : 1 ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes 1))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S 1 h1d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S 1 h1d u₀)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hil : Pass1LevelsInv h w base 1 u₀.val scheme g xk oldCode highVal s₀
      ((canonicalSchedule h).depth - 2) s₄)
    (hmod₄ : Memory.Modifies (Ops.queryModSet h w base) s₀ s₄) :
    let env : ItemBufEnv × ℕ := (canonicalItemBuf h w base, (canonicalSchedule h).idBits 1 / 4)
    Pass1RootScanPre w (env, len) s₄ ∧
    Memory.FramedTriple w s₄ (pass1RootScanLoopProg (env, len)) (6 * len) (Ops.queryModSet h w base)
      (Pass1Post h w base scheme g 1 h1d u₀ xk oldCode highVal s₀) := by
  let P := canonicalSchedule h
  have : P.depth = (canonicalSchedule h).depth := rfl
  have h2d := P.two_le_depth
  have hU1 := canonUnplacedDown_congr g xk (by omega : P.depth - 2 + 1 = P.depth - 1)
    (by omega) (Nat.sub_le _ _)
  obtain ⟨hrc_card, hrc_cap⟩ := canonUnplacedDown_root_card hload hxk_inj hxk_img
  have hfr₄ := canonical_forest_frontier (hfr.trans_eq hil.frontier_eq.symm)
  let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
  obtain ⟨hrt_pre, hrt_ft⟩ := pass1RootScan_spec (base := base)
    (act := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)) hU hfr₄ hil.wf hlen
    (fun k hk => hil.placed_nz (by omega) k (fun hm => hk (by rwa [← hU1])))
    (fun k hk => by
      have hu := hil.unplaced_eq (by omega) (by omega) k (by rwa [hU1])
      dsimp only at hu
      rw [hu, ite_eq_left (show 1 < P.depth - (P.depth - 2) by omega)]
      rfl)
  have ro := canonical_region_order h
  have hlsh_it := ro.lsh_lt_wth.le.trans (hctx.wth_le_arr.trans hctx.arr_le_items)
  have hm_it := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans hlsh_it))
  have halt_it := ro.alt_w.trans (ro.w_m.trans hm_it)
  refine ⟨hrt_pre, hrt_ft.weaken Set.subset_union_right fun res s' ⟨hres, hrt⟩ hmod₅ => ?_⟩
  obtain ⟨hleaf', hinner'⟩ := hil.preserve_below h1d (by omega)
    (fun _ _ _ hhi => hrt.outside_eq _ _ (Or.inl (hhi.trans hlsh_it)))
    (fun k hk => (hrt.items k).trans (ite_eq_right fun ⟨hm, _⟩ => hk (by rwa [hU1])))
  refine mk_pass1Post le_rfl h1d u₀ hload hxk_inj hxk_img
    (hrt.frontier_eq.trans hil.frontier_eq) hrt.wf
    (ready_of_scratch_stream_mod hil.ready ((Nat.le_add_right _ _).trans hfr₄)
      (hmod₅.mono Set.subset_union_right) fun _ _ hh =>
        hrt.outside_eq _ _ (Or.inl (hh.trans halt_it)))
    hres (hres.le.trans hrc_cap) (fun _ => by rwa [hres])
    hleaf' (fun j h2j _ hlt => hinner' j h2j (by omega) hlt)
    (fun j h2j h0j hj => subtreeWaitRow_congr (hil.wait_rep j h2j (by omega) hj)
      fun r hr _ _ _ hhi => hrt.outside_eq _ _ (Or.inl (hhi.trans
        ((waitSlice_bounds_canonical P w (canonicalTreeLayout h w base).mm.streamBase j h2j hj
          ⟨_, (Nat.add_lt_add_left hr _).trans_le
            (subtreeBase_add_count_le P h0j u₀)⟩).2.trans hm_it))))
    (fun _ k hk => ⟨(Finset.mem_range.mp (Finset.image_orderedRank U₁ ▸
        Finset.mem_image_of_mem U₁.orderedRank (show k ∈ U₁ from hk))).trans_eq hres.symm, by
      have hu := hil.unplaced_eq (by omega) (by omega) k (by rwa [hU1])
      dsimp only at hu
      rw [hrt.items k, ite_eq_left (And.intro hk k.isLt), hu,
        pass1CoordTuple_congr g (by omega : P.depth - (P.depth - 2) - 1 = 1) _ _ le_rfl
          (Nat.one_le_of_lt h2d)]
      rfl⟩)
    (fun h2 => absurd h2 (by decide))
    (fun o d hw hs hwk => (hrt.outside_eq o d (hwk.imp (·.trans hctx.arr_le_items)
      (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen).trans)).trans
      (hil.outside_eq o d hw hs hwk))
    (hmod₄.trans (hmod₅.mono Set.subset_union_right))

private theorem canonUnplacedDown_ext_card {lvl0 : ℕ} {hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes lvl0)}
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀) (h2 : 2 ≤ lvl0) :
    let P := canonicalSchedule h
    let Uext := canonUnplacedDown P g xk (P.depth - lvl0 + 1) (sub_rem_le h2)
    Uext.card + P.nLow lvl0 = len ∧ Uext.card ≤ P.waitCap lvl0 := by
  intro P Uext
  obtain ⟨-, hov, hcap⟩ :=
    canonUnplacedDown_fiber_card hload hxk_inj hxk_img h2 hlvl0_d u₀ (P.inSubtree_refl u₀)
  have hfilt : (Uext.filter fun i => g.nodeAt lvl0 hlvl0_d (xk i) = u₀) = Uext :=
    Finset.filter_true_of_mem fun i _ => by
      obtain ⟨-, hn, -⟩ := xk_nodeAt_inSubtree hxk_img le_rfl hlvl0_d i
      exact hn
  have hlen : (g.activeAt S lvl0 hlvl0_d u₀).card = len := by
    rw [← hxk_img, Finset.card_image_of_injective _ hxk_inj, Finset.card_fin]
  dsimp only [Uext, P] at hfilt
  rw [hfilt] at hov hcap
  exact ⟨hov.trans hlen, hcap⟩

private theorem pass1_finish_branch {lvl0 : ℕ} {s₀ s₃ : Memory.State}
    (hU : U ≤ 2 ^ w) (hctx : CanonicalPreForestCtx h w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hinv₀ : Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ 0 s₃)
    (hmod₃ : Memory.Modifies (Ops.queryModSet h w base) s₀ s₃) :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let qB := P.idBits lvl0 / 4
    let ilEnv : Pass1InnerLevelsEnv :=
      ⟨stepWaitCtxOf (canonicalTreeLayout h w base), buf, qB, lvl0, u₀.val, len⟩
    let s₄ := (Memory.spec 0).clientState s₃ (pass1InnerLevelsLoopProg (ilEnv, P.depth - 2))
    (lvl0 = 1 → 2 ≤ P.depth ∧ Pass1InnerLevelsPre w (ilEnv, P.depth - 2) s₃ ∧
      Pass1RootScanPre w ((buf, qB), len) s₄) ∧
    (lvl0 ≠ 1 → lvl0 ≤ P.depth ∧ Pass1InnerLevelsPre w (ilEnv, P.depth - lvl0) s₃) ∧
    Memory.FramedTriple w s₃
      (if lvl0 = 1 then do
        pass1InnerLevelsLoopProg (ilEnv, P.depth - 2)
        pass1RootScanLoopProg ((buf, qB), len)
       else do
        pass1InnerLevelsLoopProg (ilEnv, P.depth - lvl0)
        pure 0)
      ((∑ t ∈ Finset.range (P.depth - max 2 lvl0),
          (96 + 156 * subtreeCount P lvl0 (P.depth - 1 - t) +
            (296 + pass1EdgeCost P (P.depth - 1 - t)) * len)) + 6 * len)
      (Ops.queryModSet h w base)
      (Pass1Post h w base scheme g lvl0 hlvl0_d u₀ xk oldCode highVal s₀) := by
  intro P buf qB ilEnv _
  have : P.depth = (canonicalSchedule h).depth := rfl
  have h2d := P.two_le_depth
  obtain ⟨hil_pre, hil_ft⟩ := pass1InnerLevels_spec hU hfr hlvl0_1 hlvl0_d u₀ hload hxk_inj
    hxk_img hxk_mono hinv₀
  obtain ⟨⟨⟩, s₄, -, hil_st, hil_eq, hmod₄, hil⟩ := hil_ft.exists_eq
  rcases Nat.eq_or_lt_of_le hlvl0_1 with rfl | h2
  · have hmax : max 2 1 = 2 := rfl
    rw [hmax] at hil_pre hil_st hil_eq hil
    obtain ⟨hrt_pre, hrt_ft⟩ := pass1_finish_root hU hctx hfr hlvl0_d u₀ hload hxk_inj hxk_img
      hlen hil (hmod₃.trans hmod₄)
    refine ⟨fun _ => ⟨h2d, hil_pre,
        Eq.subst (motive := Pass1RootScanPre w ((buf, qB), len)) hil_st.symm hrt_pre⟩,
      fun hn => absurd rfl hn, ?_⟩
    rw [ite_eq_left rfl, hmax]
    exact hil_eq.call_eq subset_rfl hrt_ft
  · have hmax : max 2 lvl0 = lvl0 := max_eq_right h2
    have hne : lvl0 ≠ 1 := by omega
    rw [hmax] at hil_pre hil_eq hil
    obtain ⟨he_card, he_cap⟩ := canonUnplacedDown_ext_card hload hxk_inj hxk_img h2
    refine ⟨fun h1 => absurd h1 hne, fun _ => ⟨hlvl0_d, hil_pre⟩, ?_⟩
    rw [ite_eq_right hne, hmax]
    refine hil_eq.call_eq subset_rfl (Memory.FramedTriple.pure ?_)
    refine mk_pass1Post hlvl0_1 hlvl0_d u₀ hload hxk_inj hxk_img hil.frontier_eq hil.wf hil.ready
      (ite_eq_right hne).symm (Nat.zero_le _) (fun h1 => absurd h1 hne) hil.leaf_rep
      (fun j h2j h0j hlt => hil.inner_rep j h2j (by omega) hlt)
      (fun j h2j h0j hj => hil.wait_rep j h2j (by omega) hj)
      (fun h1 => absurd h1 hne)
      (fun _ => ⟨he_card, he_cap, fun k hk => by
        have hu := hil.unplaced_eq (sub_rem_le h2) (by omega) k hk
        dsimp only at hu
        rw [hu, ite_eq_right (show ¬ lvl0 < P.depth - (P.depth - lvl0) by omega)]
        exact pass1CoordTuple_congr g (by omega) _ _ _ _ _ _ _ _⟩)
      hil.outside_eq (hmod₃.trans hmod₄)

private theorem pass1_levels_inv_of_leaf {lvl0 : ℕ} {s₀ sStart s₁ s₃ : Memory.State}
    (hctx : CanonicalPreForestCtx h w) (hfr₀ : sStart.frontier = s₀.frontier)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hout₀ : Pass1Outside h w base lvl0 u₀.val s₀.mem sStart.mem)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hi : Pass1InitLeafWaitPost (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase lvl0 u₀.val len sStart s₁)
    (hls : Pass1LeafScanPost h w base lvl0 u₀ scheme g xk oldCode highVal s₁ s₃) :
    Pass1LevelsInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ 0 s₃ := by
  let P := canonicalSchedule h
  have hit_bc := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen
  exact ⟨(hls.frontier_eq.trans hi.frontier_eq).trans hfr₀, hls.wf, hls.ready, hls.leaf_rep,
    fun _ _ hlo hlt => absurd hlt (by omega), fun j h2 hlo hj => by
      obtain rfl : j = P.depth := le_antisymm hj hlo
      have hwr := hls.wait_row
      dsimp only at hwr ⊢
      rwa [← canonUnplacedDown_congr g xk (by omega : P.depth - P.depth + 1 = 1)
        (sub_rem_le h2) _] at hwr,
    fun _ k hk => by
      obtain ⟨-, -, hin⟩ := xk_nodeAt_inSubtree hxk_img hlvl0_d le_rfl k
      obtain ⟨-, hk_lo, hk_hi⟩ := (inSubtree_iff_range P u₀ _).mp hin
      have hit := (hls.leaf_rep _ (Nat.sub_lt_left_of_lt_add hk_lo hk_hi)).item_eq k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Nat.add_sub_of_le hk_lo).symm, hk⟩)
      rw [hit]
      exact packSlotCode_ne_zero (Nat.one_le_of_lt P.two_le_depth),
    fun _ _ k hk => hls.ov_items k hk, fun o d hw hs hwk =>
      ((hls.outside_eq o d (hw P.depth P.two_le_depth le_rfl hlvl0_d) hs
        (hwk.imp id hit_bc.trans)).trans
        (hi.outside_eq o d (hw P.depth P.two_le_depth le_rfl hlvl0_d)
          (hwk.imp (·.trans hctx.arr_le_items) hit_bc.trans))).trans (hout₀ o d hw hs hwk)⟩

private theorem pass1AssignSorted_of {w idBits cbb tc ib bl c₁ c₂ c₃ c₄ : ℕ}
    {inp : Pass1AssignInput} {s s₁ s₂ s₃ : Memory.State} {S₁ S₂ : Set ℕ}
    {Q : ℕ → Memory.State → Prop} :
    let fb := inp.sw.de.descFieldBits
    let initArg : Pass1InitLeafWaitArgs :=
      ⟨⟨inp.sw.de.sc.streamBase, inp.sw.de.sc.w, inp.sw.de.descBaseOff, fb, inp.sw.depth⟩,
        inp.itemsBitOff, inp.ls.cumBranchBitsDepth, inp.lvl0, inp.subRoot, inp.len⟩
    let loc0 : LevelDescLoc :=
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, fb, inp.sw.de.sc.w, inp.lvl0⟩
    let buf : ItemBufEnv :=
      ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, fb, 6 * fb + 1⟩
    let lg : LeafGroupEnv :=
      ⟨inp.ls, inp.chooseOff, inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.itemsBitOff,
        fb, inp.ptrBits, idBits, ib / 4, bl⟩
    let ilEnv : Pass1InnerLevelsEnv := ⟨inp.sw, buf, ib / 4, inp.lvl0, inp.subRoot, inp.len⟩
    let s₄ := (Memory.spec 0).clientState s₃ (pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - 2))
    Fits w 6 → Fits w (6 * fb + 1) → Pass1InitLeafWaitPre w initArg s →
    (Memory.spec 0).clientState s (pass1InitLeafWaitProg initArg) = s₁ →
    Memory.FramedTriple w s (pass1InitLeafWaitProg initArg) c₁ S₂ (fun r t => r = () ∧ t = s₁) →
    LevelDescAccessPre w loc0 s₁ →
    (Memory.spec 0).clientResult s₁ (readDescCbbCapProg loc0) = ⟨cbb, tc, ib⟩ →
    (Memory.spec 0).clientState s₁ (readDescCbbCapProg loc0) = s₂ →
    Memory.FramedTriple w s₁ (readDescCbbCapProg loc0) c₂ ∅
      (fun r t => r = ⟨cbb, tc, ib⟩ ∧ t = s₂) →
    cbb ≤ inp.ls.cumBranchBitsDepth →
    inp.subRoot <<< (inp.ls.cumBranchBitsDepth - cbb) = bl → Fits w bl →
    Pass1LeafScanPre w (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len) s₂ →
    (Memory.spec 0).clientState s₂
      (pass1LeafScanLoopProg (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len)) = s₃ →
    Memory.FramedTriple w s₂ (pass1LeafScanLoopProg (⟨lg, inp.sw, buf, inp.lvl0⟩, inp.len))
      c₃ (S₁ ∪ S₂) (fun r t => r = () ∧ t = s₃) →
    (inp.lvl0 = 1 → 2 ≤ inp.sw.depth ∧ Pass1InnerLevelsPre w (ilEnv, inp.sw.depth - 2) s₃ ∧
      Pass1RootScanPre w ((buf, ib / 4), inp.len) s₄) →
    (inp.lvl0 ≠ 1 → inp.lvl0 ≤ inp.sw.depth ∧
      Pass1InnerLevelsPre w (ilEnv, inp.sw.depth - inp.lvl0) s₃) →
    Memory.FramedTriple w s₃
      (if inp.lvl0 = 1 then do
        pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - 2)
        pass1RootScanLoopProg ((buf, ib / 4), inp.len)
       else do
        pass1InnerLevelsLoopProg (ilEnv, inp.sw.depth - inp.lvl0)
        pure 0) c₄ (S₁ ∪ S₂) Q →
    Pass1AssignSortedPre w (inp, idBits) s ∧
    Memory.FramedTriple w s (pass1AssignSortedProg (inp, idBits))
      (c₁ + (c₂ + (c₃ + c₄))) (S₁ ∪ S₂) Q := by
  dsimp only
  intro h6 hst hi_pre hi_st hi_eq hr0_pre hr0_res hr0_st hr0_eq hcb hbl_eq hbl_fit
    hls_pre hls_st hls_eq hbr1 hbr2 hbr_ft
  refine ⟨?_, ?_⟩
  · dsimp only [Pass1AssignSortedPre]
    rw [hi_st, hr0_res, hr0_st]
    dsimp only
    rw [hbl_eq, hls_st]
    exact ⟨h6, hst, hi_pre, hr0_pre, hcb, hbl_fit, hls_pre, hbr1, hbr2⟩
  · dsimp only [pass1AssignSortedProg]
    refine hi_eq.call_eq Set.subset_union_right (hr0_eq.call_eq (Set.empty_subset _) ?_)
    dsimp only
    rw [hbl_eq]
    exact hls_eq.call_eq subset_rfl hbr_ft

private theorem pass1AssignSorted_spec {lvl0 : ℕ} {s₀ sStart : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hfr₀ : sStart.frontier = s₀.frontier) (hwf₀ : Memory.WellFormed w sStart)
    (hsd₀ : SeedsAndDescReady h w base g sStart.mem)
    (htab₀ : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme sStart.mem)
    (hch₀ : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) sStart.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hout₀ : Pass1Outside h w base lvl0 u₀.val s₀.mem sStart.mem)
    (hmod₀ : Memory.Modifies (Ops.queryModSet h w base) s₀ sStart)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hbuf₀ : ∀ k : Fin len,
      let t := readItemTuple (canonicalItemBuf h w base) sStart.mem k.val
      t.f0 = (g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k)).val ∧
      t.f2 = (g.quotAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k)).val ∧
      t.f3 = (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val ∧
      t.f4 = oldCode k ∧ t.f5 = highVal k) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := Pass1AssignInput.ofLayout tl (chooseTabOffOf P) lvl0 u₀.val len
    Pass1AssignSortedPre w (inp, P.idBits P.depth) sStart ∧
    Memory.FramedTriple w sStart (pass1AssignSortedProg (inp, P.idBits P.depth))
      ((4 * len + 156 * subtreeCount P lvl0 P.depth + 48) +
        (48 + (((294 + pass1EdgeCost P P.depth) * len +
            278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth)) +
          ((∑ t ∈ Finset.range (P.depth - max 2 lvl0),
              (96 + 156 * subtreeCount P lvl0 (P.depth - 1 - t) +
                (296 + pass1EdgeCost P (P.depth - 1 - t)) * len)) + 6 * len))))
      (Ops.queryModSet h w base)
      (Pass1Post h w base scheme g lvl0 hlvl0_d u₀ xk oldCode highVal s₀) := by
  intro P tl inp
  have hctx := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier (hfr.trans_eq hfr₀.symm)
  obtain ⟨hds, hsa, haw, hwa⟩ := seedRegion_le_waitRegion P
  have hdesc_alt : descBaseOffOf P ≤ altSeedRegionOffOf P :=
    ((Nat.le_add_right _ _).trans hds).trans hsa
  obtain ⟨hi_pre, hi_ft⟩ := pass1InitLeafWait_raw_spec (w := w) hU hfr_f hwf₀ hsd₀.descRep
    hlvl0_d u₀.isLt hlen
  obtain ⟨⟨⟩, s₁, -, hi_st, hi_eq, hmod₁, hi⟩ := hi_ft.exists_eq
  have hlow₁ (o d : ℕ) (hh : o + d ≤ altSeedRegionOffOf P) := hi.outside_eq o d
    (Or.inl (hh.trans (haw.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
    (Or.inl (hh.trans (haw.trans (hwa.trans hctx.arr_le_items))))
  have hsd₁ := ready_of_scratch_stream_mod hsd₀ ((Nat.le_add_right _ _).trans hfr_f)
    (hmod₁.mono Set.subset_union_right) hlow₁
  obtain ⟨htab₁, hch₁⟩ := pass1_tables_congr htab₀ hch₀ fun _ _ hh =>
    hlow₁ _ _ (hh.trans hdesc_alt)
  have hfr₁ := hfr.trans_eq (hi.frontier_eq.trans hfr₀).symm
  obtain ⟨hr0_pre, hr0_ft⟩ := readDescCbbCap_spec
    (loc := ⟨tl.mm.streamBase, descBaseOffOf P, descFieldBits P, w, lvl0⟩)
    rfl hctx.fb_le_w hsd₁.descRep hctx.desc_le_fbo hctx.fit_fbo
    (canonical_forest_frontier hfr₁) hlvl0_d
  obtain ⟨r0, s_r, hr0_res, hr0_st, hr0_eq, -, hr0_val, rfl⟩ := hr0_ft.exists_eq
  dsimp only at hr0_val
  rw [ite_eq_left hlvl0_1, ite_eq_left hlvl0_1] at hr0_val
  subst hr0_val
  have hbl_eq : u₀.val <<< (P.cumBranchBits P.depth - P.cumBranchBits lvl0) =
      subtreeBase P lvl0 u₀.val P.depth := Nat.shiftLeft_eq _ _
  have hbl_fit : Fits w (subtreeBase P lvl0 u₀.val P.depth) :=
    ((Nat.le_add_right _ _).trans (subtreeBase_add_count_le P hlvl0_d u₀)).trans_lt
      (hctx.numNodes_fit P.depth le_rfl)
  obtain ⟨hls_pre, hls_ft⟩ := pass1LeafScan_spec (oldCode := oldCode) (highVal := highVal)
    hU hfr₁ hi.wf hsd₁ htab₁ hch₁ hlvl0_1 hlvl0_d u₀ hload hxk_inj hxk_img hxk_mono
    (fun r hr =>
      ⟨_, hi.waits_empty r hr, subtreeWaitInv_empty g xk P.depth P.two_le_depth le_rfl _⟩)
    (fun k => by
      obtain ⟨h0, h2, h3, h4, h5⟩ := hbuf₀ k
      dsimp only [canonicalItemBuf, pass1CoordTuple] at h0 h2 h3 h4 h5 ⊢
      rw [hi.items_zeroed k.val k.isLt]
      dsimp only
      rw [h0, h2, h3, h4, h5])
  obtain ⟨⟨⟩, s₃, -, hls_st, hls_eq, hmod₃, hls⟩ := hls_ft.exists_eq
  have hinv₀ := pass1_levels_inv_of_leaf hctx hfr₀ hlvl0_d u₀ hout₀ hxk_img hlen hi hls
  obtain ⟨hbr1, hbr2, hbr_ft⟩ := pass1_finish_branch hU hctx hfr hlvl0_1 hlvl0_d u₀ hload hxk_inj
    hxk_img hxk_mono hlen hinv₀ ((hmod₀.trans (hmod₁.mono Set.subset_union_right)).trans hmod₃)
  have h6 : Fits w 6 := by
    have := hctx.fb_pos
    have := hctx.fits_stride
    wram_omega
  exact pass1AssignSorted_of (inp := inp) h6 hctx.fits_stride hi_pre hi_st hi_eq hr0_pre hr0_res
    hr0_st hr0_eq (P.cumBranchBits_mono hlvl0_d) hbl_eq hbl_fit hls_pre hls_st hls_eq hbr1 hbr2
    hbr_ft

private theorem pass1_wait_entries {lvl0 res : ℕ} {s₀ s' : Memory.State}
    (hctx : CanonicalPreForestCtx h w) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hkey_inj : Set.InjOn (canonLeafKey (canonicalSchedule h) g)
      (g.activeAt S lvl0 hlvl0_d u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_kmono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      canonLeafKey (canonicalSchedule h) g (xk k₁) ≤ canonLeafKey (canonicalSchedule h) g (xk k₂))
    (hp : Pass1Post h w base scheme g lvl0 hlvl0_d u₀ xk oldCode highVal s₀ res s')
    (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        s'.mem j v.val =
      if (canonicalSchedule h).InSubtree lvl0 u₀ j v then
        canonSubtreeWaitEntries (canonicalSchedule h) g S lvl0 hlvl0_d u₀ j v.val
      else
        extractWaitEntries (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
          s₀.mem j v.val := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  dsimp only [extractWaitEntries]
  have hok := And.intro h2 (And.intro hj v.isLt)
  rw [ite_eq_left hok, ite_eq_left hok]
  by_cases hin : P.InSubtree lvl0 u₀ j v
  · rw [ite_eq_left hin,
      canonSubtreeWaitEntries_eq_rawWaitFromSorted hkey_inj hxk_inj hxk_img hxk_kmono h2 hj v]
    obtain ⟨h0j, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp hin
    obtain ⟨wl, hrep, hinv⟩ := hp.wait_rep j h2 h0j hj (v.val - subtreeBase P lvl0 u₀.val j)
        (Nat.sub_lt_left_of_lt_add hlo hhi)
    have hv_eq : subtreeBase P lvl0 u₀.val j + (v.val - subtreeBase P lvl0 u₀.val j) = v.val :=
      Nat.add_sub_of_le hlo
    rw [← hv_eq, extractWaitList_of_rep hrep, hinv.entries_eq]
    refine Eq.trans (List.map_map
      (g := fun p : Fin (2 ^ P.idBits j) × Fin (2 ^ P.idBits (j - 1)) => (p.1.val, p.2.val))) ?_
    dsimp only [rawWaitFromSorted, Function.comp_def]
    refine congrArg (fun l : List (Fin len) => l.reverse.map _) (List.filter_congr fun i _ => ?_)
    refine decide_eq_decide.mpr ?_
    rw [Finset.mem_filter, Finset.mem_filter, hv_eq, Fin.ext_iff]
    exact and_iff_left i.isLt
  · rw [ite_eq_right hin]
    have ro := canonical_region_order h
    have hwm := (waitSlice_bounds_canonical P w sb j h2 hj v).2
    have hm_arr := ro.m_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans
      (ro.lsh_lt_wth.le.trans hctx.wth_le_arr)))
    refine extractWaitList_congr fun o d hlo hhi => hp.outside_eq o d
      (fun m h2m hm h0m => (pass1_waitSlice_disj_row P w sb h2 hj v.isLt h2m hm
        (subtreeBase_add_count_le P h0m u₀) fun he => by
          subst he
          have hn := mt (inSubtree_iff_range P u₀ v).mpr hin
          omega).imp hhi.trans (·.trans hlo))
      (fun r hr => Or.inl (hhi.trans (hwm.trans (ro.m_s3.trans
        (leaf_hdr_bounds h ⟨_, (Nat.add_lt_add_left hr _).trans_le
          (subtreeBase_add_count_le P hlvl0_d u₀)⟩).1))))
      (Or.inl (hhi.trans (hwm.trans hm_arr)))

end

private theorem sortAndPass1AssignPre_of {w cbb tc ib : ℕ} {inp : Pass1AssignInput}
    {s s₁ s₂ : Memory.State} :
    let locD : LevelDescLoc :=
      ⟨inp.sw.de.sc.streamBase, inp.sw.de.descBaseOff, inp.sw.de.descFieldBits,
        inp.sw.de.sc.w, inp.sw.depth⟩
    let sInp : SortLeavesByIdInput :=
      ⟨inp.sw.de.sc.w, inp.sw.de.sc.streamBase, inp.itemsBitOff, inp.sw.de.descFieldBits,
        inp.arrBitOff, inp.tmpBitOff, inp.cntBitOff, inp.ptrBits, ib, inp.len⟩
    LevelDescAccessPre w locD s →
    (Memory.spec 0).clientResult s (readDescCbbCapProg locD) = ⟨cbb, tc, ib⟩ →
    (Memory.spec 0).clientState s (readDescCbbCapProg locD) = s₁ →
    SortLeavesByIdPre w sInp s₁ →
    (Memory.spec 0).clientState s₁ (sortLeavesByIdGenProg sInp) = s₂ →
    Pass1AssignSortedPre w (inp, ib) s₂ →
    SortAndPass1AssignPre w inp s := by
  dsimp only
  intro hrd_pre hrd_res hrd_st hs_pre hs_st hp_pre
  dsimp only [SortAndPass1AssignPre]
  rw [hrd_res, hrd_st]
  dsimp only
  rw [hs_st]
  exact ⟨hrd_pre, hs_pre, hp_pre⟩

/-- End-to-end pre-forest `Memory.FramedTriple` and `SortAndPass1AssignPre` for
`sortAndPass1AssignProg` under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`). Instantiating
`realizesBounded_sortAndPass1Assign` on a word-bounded `Pass1AssignInput` additionally needs the
weak bound `V ≤ 2 ^ w` solely for `ls.leafSlotsBaseOff`. -/
theorem sortAndPass1Assign_spec {U V n R p_min q_min p_max q_max w base lvl0 len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hsd₀ : SeedsAndDescReady h w base g s₀.mem)
    (htab₀ : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s₀.mem)
    (hch₀ : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) s₀.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hxk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val)
    (hbuf₀ : ∀ k : Fin len,
      let t := readItemTuple (canonicalItemBuf h w base) s₀.mem k.val
      t.f0 = (g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k)).val ∧
      t.f2 = (g.quotAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k)).val ∧
      t.f3 = (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val ∧
      t.f4 = oldCode k ∧ t.f5 = highVal k) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let inp := Pass1AssignInput.ofLayout tl (chooseTabOffOf P) lvl0 u₀.val len
    let S_sum := ∑ j ∈ Finset.Icc lvl0 P.depth, subtreeCount P lvl0 j * P.nFloor j
    SortAndPass1AssignPre w inp s₀ ∧
    Memory.FramedTriple w s₀ (sortAndPass1AssignProg inp)
      (2912 * S_sum + len * ∑ j ∈ Finset.Icc (max 2 lvl0) P.depth, pass1EdgeCost P j)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (SortPass1Post h w base scheme g S lvl0 hlvl0_d u₀ xk oldCode highVal s₀) := by
  intro P tl inp _
  have hctx := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr
  have hlen_hi := hload.len_le_nHigh hxk_inj hxk_img hlvl0_1
  have hlen_wm := hlen_hi.trans (nHigh_le_workMax P hlvl0_1 hlvl0_d)
  have hlen_2nf := hlen_hi.trans (P.nHigh_le_two_mul_nFloor hlvl0_d)
  obtain ⟨hrd_pre, hrd_ft⟩ := readDescCbbCap_spec
    (loc := ⟨tl.mm.streamBase, descBaseOffOf P, descFieldBits P, w, P.depth⟩)
    rfl hctx.fb_le_w hsd₀.descRep hctx.desc_le_fbo hctx.fit_fbo hfr_f le_rfl
  obtain ⟨rd, s_r, hrd_res, hrd_st, hrd_eq, -, hrd_val, rfl⟩ := hrd_ft.exists_eq
  dsimp only at hrd_val
  rw [ite_eq_left (Nat.one_le_of_lt P.two_le_depth),
    ite_eq_left (Nat.one_le_of_lt P.two_le_depth)] at hrd_val
  subst hrd_val
  obtain ⟨hs_pre, hs_ft⟩ := sortLeavesById_spec (g := g) (xk := xk) hU hfr_f hwf₀ hlvl0_d u₀.isLt
    hlen_wm hlen_2nf
    (fun k => by
      obtain ⟨-, hn, -⟩ := xk_nodeAt_inSubtree hxk_img le_rfl hlvl0_d k
      exact hn)
    (fun a b hab => hxk_mono (Fin.le_def.mpr hab))
    (fun k => by
      obtain ⟨h0, -, h3, -, -⟩ := hbuf₀ k
      exact ⟨h0, h3⟩)
  obtain ⟨⟨⟩, s₁, -, hs_st, hs_eq, hmod₁, hs⟩ := hs_ft.exists_eq
  obtain ⟨τ, hτ_mem, hτ_sort⟩ := hs.perm_sorted
  obtain ⟨hds, hsa, haw, hwa⟩ := seedRegion_le_waitRegion P
  have hsd₁ := ready_of_scratch_stream_mod hsd₀ ((Nat.le_add_right _ _).trans hfr_f)
    (hmod₁.mono Set.subset_union_right) fun _ _ hh =>
      hs.outside_eq _ _ (Or.inl (hh.trans (haw.trans hwa)))
  obtain ⟨htab₁, hch₁⟩ := pass1_tables_congr htab₀ hch₀ fun _ _ hh =>
    hs.outside_eq _ _ (Or.inl (hh.trans
      (((Nat.le_add_right _ _).trans hds).trans (hsa.trans (haw.trans hwa)))))
  have hxk'_inj : Function.Injective (xk ∘ τ) := hxk_inj.comp τ.injective
  have hxk'_img : Finset.univ.image (xk ∘ τ) = g.activeAt S lvl0 hlvl0_d u₀ :=
    Finset.ext fun x => by
      simp only [← hxk_img, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨i, hi⟩ => ⟨τ.symm i, by rwa [τ.apply_symm_apply]⟩⟩
  have hxk'_kmono : ∀ a b : Fin len, a.val ≤ b.val →
      canonLeafKey P g ((xk ∘ τ) a) ≤ canonLeafKey P g ((xk ∘ τ) b) :=
    fun a b hab => (canonLeafKey_le_iff P g _ _).mpr (hτ_sort a b hab)
  have hxk'_mono : Monotone fun k => (g.nodeAt P.depth le_rfl ((xk ∘ τ) k)).val := fun a b hab =>
    (hτ_sort a b hab).elim Nat.le_of_lt fun h => h.1.le
  obtain ⟨hp_pre, hp_ft⟩ := pass1AssignSorted_spec (oldCode := oldCode ∘ τ)
    (highVal := highVal ∘ τ) hU hfr hs.frontier_eq hs.wf hsd₁ htab₁ hch₁
    hlvl0_1 hlvl0_d u₀ (fun o d _ _ hwk => hs.outside_eq o d hwk)
    (hmod₁.mono Set.subset_union_right) hload hxk'_inj hxk'_img hxk'_mono hlen_wm
    (fun k => by
      dsimp only [canonicalItemBuf]
      rw [hτ_mem k]
      exact hbuf₀ (τ k))
  have hkey_inj := canonLeafKey_injOn (hlvl0 := hlvl0_d) (hload.id_inj _ P.two_le_depth le_rfl)
  refine ⟨sortAndPass1AssignPre_of (inp := inp) hrd_pre hrd_res hrd_st hs_pre hs_st hp_pre, ?_⟩
  dsimp only [sortAndPass1AssignProg, inp, Pass1AssignInput.ofLayout]
  refine Memory.FramedTriple.mono (hrd_eq.call_eq (Set.empty_subset _)
    (hs_eq.call_eq Set.subset_union_right hp_ft)) (pass1_cost_le h hlvl0_d hlen_2nf)
    fun _ _ hp => ⟨⟨τ, list_ofFn_eq_canonLeafSortedList hkey_inj hxk'_inj hxk'_img hxk'_kmono,
      hp⟩, pass1_wait_entries hctx hlvl0_d u₀ hkey_inj hxk'_inj hxk'_img hxk'_kmono hp⟩

/-! ## Section 3: Closed Non-Vacuity Witnesses -/

private def packModMem (sb off₀ wd w m : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | t + 1 => writeBitsAt sb (off₀ + t * wd) wd w (packModMem sb off₀ wd w m mem t) (t % m)

private theorem packModMem_spec {sb off₀ wd w m : ℕ} (hw : 0 < w) (hwd : wd ≤ w)
    (hm0 : 0 < m) (hm_le : m ≤ 2 ^ wd) (s : Memory.State) (hwf : Memory.WellFormed w s) (t : ℕ) :
    Memory.WellFormed w { s with mem := packModMem sb off₀ wd w m s.mem t } ∧
      ∀ idx < t, readBitsAt sb (off₀ + idx * wd) wd w
        (packModMem sb off₀ wd w m s.mem t) = idx % m := by
  induction t with
  | zero => exact ⟨hwf, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
    obtain ⟨hwft, hrd⟩ := ih
    refine ⟨hwft.writeBitsAt hwd (t % m), fun idx hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · exact readBitsAt_writeBitsAt_self _ _ _ _ _ ((Nat.mod_lt idx hm0).trans_le hm_le)
    · exact (readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega)) _ _).trans
        (hrd idx hlt)

private theorem write_desc_rows {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hctx : CanonicalPreForestCtx h w)
    (s₀ : Memory.State) (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (m : ℕ) (hm : m ≤ (canonicalSchedule h).depth + 1) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    ∃ s : Memory.State, s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      (∀ ℓ < m, readLevelDescPure ⟨sb, descBaseOffOf P, descFieldBits P, w, ℓ⟩ s.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ) ∧
      (∀ off wd, off + wd ≤ descBaseOffOf P →
        readBitsAt sb off wd w s.mem = readBitsAt sb off wd w s₀.mem) := by
  induction m with
  | zero => exact ⟨s₀, rfl, hwf₀, fun _ hℓ => absurd hℓ (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨s, hfr, hwf, hprev, hlow⟩ := ih (Nat.le_of_succ_le hm)
    have hbd := (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _).trans hctx.desc_le_fbo
    obtain ⟨hfr', hwf', hrd, hkeep⟩ := (writeLevelDesc_framedTriple
      (loc := ⟨(canonicalTreeLayout h w base).mm.streamBase, descBaseOffOf (canonicalSchedule h),
        descFieldBits (canonicalSchedule h), w, m⟩)
      rfl hctx.fb_pos hctx.fb_le_w (canonical_levelDescFieldsLt h (Nat.lt_succ_iff.mp hm))
      hbd hwf (hfr₀.trans_eq hfr.symm)).post
    refine ⟨_, hfr'.trans hfr, hwf', fun ℓ hℓ => ?_,
      fun _ _ hh => (hkeep _ _ (Or.inl (hh.trans (Nat.le_add_right _ _)))).trans (hlow _ _ hh)⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hℓ) with rfl | hlt
    · exact hrd
    · refine readLevelDescPure_eq_of_enc fun k => ?_
      have := k.isLt
      rw [← hprev ℓ hlt, encLevelDesc_readLevelDescPure]
      dsimp only at hkeep ⊢
      exact hkeep _ _ (Or.inl (by stride_omega))

private theorem exists_pass1_ready_witness :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s : Memory.State) (g : (canonicalSchedule h).SeedAssignment),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      4 ≤ P.depth ∧ 0 + totalSpaceWords h w ≤ s.frontier ∧ Memory.WellFormed w s ∧
      SeedsAndDescReady h w 0 g s.mem ∧
      MinimapTablesRep tl.mm (leafX P) (fun _ => Equiv.refl _) s.mem ∧
      ChooseTabRep tl.mm tl.mmRep (chooseTabOffOf P) s.mem := by
  obtain ⟨L, h, s₀, hd4, -, hfr₀, hwf₀, -, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let sb := tl.mm.streamBase
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have h1d : 1 ≤ P.depth := le_trans (by decide) hd4
  have h2u : 2 * 2 ^ P.idBits P.depth < 2 ^ w := (canonical_idBits_le_descFieldBits h h1d le_rfl).1
  have hid1 : P.idBits P.depth + 1 ≤ w :=
    ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (lt_of_eq_of_lt (Nat.pow_succ' ..) h2u)).le
  have hnu : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  let m := leafU P + leafN P
  have hm_le : m ≤ 2 ^ (P.idBits P.depth + 1) := by
    rw [Nat.pow_succ']
    dsimp only [m, leafU] at hnu ⊢
    omega
  obtain ⟨hwf₁, hsch⟩ := packModMem_spec (sb := sb) (off₀ := schemeBitOffOf P) (m := m)
    hctx.w_pos hid1 (Nat.add_pos_left (Nat.two_pow_pos _) _) hm_le s₀ hwf₀ (leafU P * m)
  have hfr_f := canonical_forest_frontier hfr₀
  have hfr_d := (Nat.add_le_add_left (packedWords_mono
    ((Nat.le_add_right _ _).trans hctx.desc_le_fbo) le_rfl) _).trans hfr_f
  let mem₁ := packModMem sb (schemeBitOffOf P) (P.idBits P.depth + 1) w m s₀.mem (leafU P * m)
  obtain ⟨_, s₂, -, -, -, -, hwf₂, hfr₂, htab₂, hch₂, -, -⟩ := (initBaseSubtablesGenProg_ft
    (scheme := fun _ => Equiv.refl _) (s := { mem := mem₁, frontier := s₀.frontier })
    (canonicalMinimapBaseSubEnv_valid h le_rfl hfr_d) hwf₁ fun i k => by
      have hi : i.val < leafU P := i.isLt
      have hk : k.val < m := k.isLt
      have hr := hsch (i.val * m + k.val) (by stride_omega)
      rwa [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hk] at hr).exists_eq
  obtain ⟨s₃, hfr₃, hwf₃, hdesc₃, hlow₃⟩ :=
    write_desc_rows hctx s₂ hwf₂ (hfr_f.trans_eq hfr₂.symm) (P.depth + 1) le_rfl
  obtain ⟨htab₃, hch₃⟩ := pass1_tables_congr (base := 0) htab₂ hch₂ hlow₃
  have hfr₃_t := hfr₀.trans_eq (hfr₃.trans hfr₂).symm
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) hwf₃
    ((Nat.le_add_right _ _).trans (canonical_forest_frontier hfr₃_t))
  obtain ⟨hfr₄, hwf₄, hcl₄⟩ := hinit.post
  have hst (o d : ℕ) := readBitsAt_congr_ge (sb := sb) (off := o) (width := d) (w := w)
    fun a ha => hinit.mem_eq_of_frontier_eq hfr₄ a fun hS => Nat.not_lt_of_ge ha hS.2
  obtain ⟨htab₄, hch₄⟩ := pass1_tables_congr (base := 0) htab₃ hch₃ fun o d _ => hst o d
  have hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) sb tl.dfs.descBaseOff
      tl.dfs.descFieldBits w P.cap s₃.mem := fun ℓ hℓ => hdesc₃ ℓ (Nat.lt_succ_of_le hℓ)
  let s₄ := (Memory.spec w).clientState s₃ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  exact ⟨L, h, s₄, extractAllSeeds P 0 sb P.cap w s₄.mem, hd4, hfr₃_t.trans_eq hfr₄.symm, hwf₄,
    ⟨hcl₄, hdesc_rep.congr fun _ _ _ => hst _ _, rfl⟩, htab₄, hch₄⟩

private theorem stamp_item_prefix {U V n R p_min q_min p_max q_max w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hctx : CanonicalPreForestCtx h w)
    (s₀ : Memory.State) (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : (canonicalTreeLayout h w 0).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (tup : ℕ → ItemTuple) (m : ℕ) (hm : m ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlt : ∀ i < m, (tup i).ltPow (descFieldBits (canonicalSchedule h))) :
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    ∃ s : Memory.State, s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      Memory.Modifies (Set.Ico sb (sb + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w))
        s₀ s ∧
      (∀ i < m, readItemTuple (canonicalItemBuf h w 0) s.mem i = tup i) ∧
      (∀ off wd, off + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h) →
        readBitsAt sb off wd w s.mem = readBitsAt sb off wd w s₀.mem) := by
  induction m with
  | zero =>
    exact ⟨s₀, rfl, hwf₀, Memory.Modifies.refl _ _,
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨s, hfr, hwf, hmod, hrd, hlow⟩ :=
      ih (Nat.le_of_succ_le hm) fun i hi => hlt i (Nat.lt_succ_of_lt hi)
    obtain ⟨-, -, hfb_w, -, hbd, -, hfr_s⟩ := hctx.itemBuf_valid (hfr₀.trans_eq hfr.symm) hm
    obtain ⟨⟨⟩, s', -, -, -, hmod', -, hfr', hwf', hself, hout⟩ :=
      (writeItemTupleGenProg_framedTriple (w := w) (e := canonicalItemBuf h w 0) (idx := m)
        (t := tup m) rfl hfb_w rfl hbd hwf hfr_s (hlt m (Nat.lt_succ_self m))).exists_eq
    refine ⟨s', hfr'.trans hfr, hwf', hmod.trans hmod', fun i hi => ?_,
      fun _ _ hh => (hout _ _ (Or.inl (hh.trans (Nat.le_add_right _ _)))).trans (hlow _ _ hh)⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · refine (readItemTuple_congr fun _ _ hlo hhi => hout _ _ ?_).trans (hrd i hilt)
      exact (itemSlot_disjoint_of_ne (e := canonicalItemBuf h w 0) rfl hilt.ne).imp
        (fun h1 => hhi.trans (Nat.le_of_succ_le h1)) (fun h2 => (Nat.le_of_succ_le h2).trans hlo)
    · exact hself

private theorem leaf_witness_keys {P : TreeSchedule} (g : P.SeedAssignment)
    (h1d : 1 ≤ P.depth) (hlen_hi : leafN P + 1 ≤ P.nHigh P.depth)
    (hlen_id : leafN P + 1 ≤ 2 ^ P.idBits P.depth) :
    let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
    ∃ xk : Fin (leafN P + 1) → Fin P.paddedUniv,
      (∀ k, g.levelCoordEquiv P.depth h1d le_rfl (xk k) =
        ⟨u₀, ⟨leafN P - k.val, by omega⟩, ⟨0, P.quotUniv_pos P.depth⟩⟩) ∧
      (∀ k, g.nodeAt P.depth le_rfl (xk k) = u₀) ∧
      Function.Injective xk ∧
      Finset.univ.image xk = g.activeAt (Finset.univ.image xk) P.depth le_rfl u₀ ∧
      SubtreeLoadReady P g (Finset.univ.image xk) P.depth le_rfl u₀ := by
  intro u₀
  let nL := leafN P
  let xk : Fin (nL + 1) → Fin P.paddedUniv := fun k => (g.levelCoordEquiv P.depth h1d le_rfl).symm
      ⟨u₀, ⟨nL - k.val, by omega⟩, ⟨0, P.quotUniv_pos P.depth⟩⟩
  have hcx (k : Fin (nL + 1)) : g.levelCoordEquiv P.depth h1d le_rfl (xk k) =
      ⟨u₀, ⟨nL - k.val, by omega⟩, ⟨0, P.quotUniv_pos P.depth⟩⟩ :=
    (g.levelCoordEquiv P.depth h1d le_rfl).apply_symm_apply _
  have hxn (k : Fin (nL + 1)) : g.nodeAt P.depth le_rfl (xk k) = u₀ :=
    (g.levelCoordEquiv_node h1d le_rfl (xk k)).symm.trans (congrArg (fun q => q.node) (hcx k))
  have hid_eq {a b : Fin (nL + 1)}
      (he : g.idAt P.depth h1d le_rfl (xk a) = g.idAt P.depth h1d le_rfl (xk b)) : a = b := by
    have hv : nL - a.val = nL - b.val := (congrArg (fun q => q.id.val) (hcx a)).symm.trans
      ((congrArg Fin.val he).trans (congrArg (fun q => q.id.val) (hcx b)))
    exact Fin.ext (by omega)
  have hxk_inj : Function.Injective xk := fun _ _ he => hid_eq (congrArg _ he)
  let S := Finset.univ.image xk
  have hxk_img : S = g.activeAt S P.depth le_rfl u₀ :=
    Eq.symm (Finset.filter_true_of_mem fun x hx => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact hxn k)
  refine ⟨xk, hcx, hxn, hxk_inj, hxk_img, ⟨fun h1 => absurd h1 (Nat.ne_of_gt P.two_le_depth),
    fun j _ hj v ⟨hdj, hanc⟩ => ?_, fun j _ hj _ ⟨hdj, _⟩ x hx y hy he => ?_⟩⟩
  · obtain rfl : j = P.depth := le_antisymm hj hdj
    rw [P.ancestorAt_refl] at hanc
    subst hanc
    rw [← hxk_img, Finset.card_image_of_injective _ hxk_inj, Finset.card_fin]
    exact ⟨Nat.le_succ _, hlen_hi⟩
  · obtain rfl : j = P.depth := le_antisymm hj hdj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    exact congrArg xk (hid_eq he)

/-- Unconditional closed witness at `U = V = 2 ^ (2 * L)`, `lvl0 = P.depth`, `u₀ = 0`,
`len = leafN P + 1` in reverse ID order, exercising `sortAndPass1Assign_spec` (sort, collect,
finish, overflow, `ext_items`, `code_inj`, `wait_entries`, and `frame` at both
`0 + totalSpaceWords h w` and `s.frontier`). -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s' : Memory.State) (g : (canonicalSchedule h).SeedAssignment)
      (xk : Fin (leafN (canonicalSchedule h) + 1) → Fin (canonicalSchedule h).paddedUniv),
      let w := 2 * L
      let P := canonicalSchedule h
      let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
      SortPass1Post h w 0 (fun _ => Equiv.refl _) g (Finset.univ.image xk) P.depth le_rfl u₀
        xk Fin.val (fun _ => 0) s 0 s' ∧
      ModifiesStore (pass1Footprint h P.depth u₀)
        ((coreLayout h w 0).get (ofMemStore w (0 + totalSpaceWords h w) s.mem))
        ((coreLayout h w 0).get (ofMemStore w (0 + totalSpaceWords h w) s'.mem)) ∧
      ModifiesStore (pass1Footprint h P.depth u₀)
        ((coreLayout h w 0).get (ofMemStore w s.frontier s.mem))
        ((coreLayout h w 0).get (ofMemStore w s.frontier s'.mem)) := by
  obtain ⟨L, h, s₀, g, hd4, hfr₀, hwf₀, hsd₀, htab₀, hch₀⟩ := exists_pass1_ready_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let nL := leafN P
  have h1d : 1 ≤ P.depth := le_trans (by decide) hd4
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hlen_hi : nL + 1 ≤ P.nHigh P.depth := by
    have := delta_pos_of_le_depth h (le_rfl : P.depth ≤ P.depth)
    have := P.nHigh_sub_nLow h1d le_rfl
    dsimp only [TreeSchedule.waitCap, nL, leafN, P] at *
    omega
  have hlen_wm := hlen_hi.trans (nHigh_le_workMax P h1d le_rfl)
  have hlen_id := (hlen_hi.trans_eq (ite_eq_right (Nat.ne_of_gt h1d))).trans
    (P.nHigh_le_two_pow_idBits P.depth h1d le_rfl)
  have hlen_fb := hlen_id.trans
    (Nat.pow_le_pow_right Nat.two_pos (canonical_idBits_le_descFieldBits h h1d le_rfl).2)
  have hfr_f := canonical_forest_frontier hfr₀
  obtain ⟨s, hfr_s, hwf, hmod, hrd, hlow⟩ := stamp_item_prefix hctx s₀ hwf₀ hfr_f
    (fun i => ⟨nL - i, 0, 0, 0, i, 0⟩) (nL + 1) hlen_wm fun i hi => by
      dsimp only [ItemTuple.ltPow]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hds, hsa, haw, hwa⟩ := seedRegion_le_waitRegion P
  have halt_it := haw.trans (hwa.trans hctx.arr_le_items)
  have hsd := ready_of_scratch_stream_mod hsd₀ ((Nat.le_add_right _ _).trans hfr_f)
    (hmod.mono Set.subset_union_right) fun _ _ hh => hlow _ _ (hh.trans halt_it)
  obtain ⟨htab, hch⟩ := pass1_tables_congr (base := 0) htab₀ hch₀ fun _ _ hh =>
    hlow _ _ (hh.trans (((Nat.le_add_right _ _).trans hds).trans (hsa.trans halt_it)))
  let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
  obtain ⟨xk, hcx, hxn, hxk_inj, hxk_img, hload⟩ := leaf_witness_keys g h1d hlen_hi hlen_id
  have hfr_t := hfr₀.trans_eq hfr_s.symm
  obtain ⟨res, s', -, -, -, -, hsp⟩ := (sortAndPass1Assign_spec (oldCode := Fin.val)
    (highVal := fun _ => 0) le_rfl hfr_t hwf hsd htab hch h1d le_rfl u₀ hload hxk_inj hxk_img
    (fun a b _ => ((congrArg Fin.val (hxn a)).trans (congrArg Fin.val (hxn b)).symm).le)
    (fun k => by
      dsimp only [TreeSchedule.SeedAssignment.idAt, TreeSchedule.SeedAssignment.quotAt]
      rw [hrd k.val k.isLt, hcx k, hxn k]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩)).2.exists_eq
  obtain ⟨_, -, hp⟩ := hsp.sorted_post
  obtain rfl : res = 0 := hp.rootCnt_eq.trans (ite_eq_right (Nat.ne_of_gt P.two_le_depth))
  exact ⟨L, h, s, s', g, xk, hsp, hp.frame _ hfr_t, hp.frame _ le_rfl⟩

private theorem witness_leafStageEnv_fits {L : ℕ}
    (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
    (hctx : CanonicalPreForestCtx h (2 * L)) (h3 : 3 ≤ (canonicalSchedule h).depth)
    (hd_fit : Fits (2 * L) (canonicalSchedule h).depth)
    (hsb_fit : Fits (2 * L) (canonicalTreeLayout h (2 * L) 0).mm.streamBase) :
    ∀ i, Fits (2 * L) (encLeafStageEnv (canonicalTreeLayout h (2 * L) 0).leafStageEnv i) := by
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have h1d : 1 ≤ P.depth := le_trans (by decide) h3
  have ro := canonical_region_order h
  obtain ⟨-, hfit_tb, -⟩ := fits_layoutTotalBits_and_space (w := w) h le_rfl le_rfl
  have hfw {v : ℕ} (hv : v ≤ w) : Fits w v := lt_of_le_of_lt hv Nat.lt_two_pow_self
  have hff {v : ℕ} (hv : v ≤ forestBitOffOf P) : Fits w v := lt_of_le_of_lt hv hctx.fit_fbo
  have hmmv := canonicalMinimapEnv_valid (w := w) h le_rfl tl.mm.streamBase
  have h2u : 2 * leafU P < 2 ^ w := (canonical_idBits_le_descFieldBits h h1d le_rfl).1
  have hnu : leafN P ≤ leafU P := hmmv.nLeaf_le_uLeaf
  have hsp_le : leafSpillRadix P ≤ 2 * leafN P := Spillover.spillUniv_le_two_mul hmmv.nLeaf_pos
  have hlkp_fbo := ro.lkp_alt.trans (hctx.alt_le_l2.trans hctx.l2_lt_fbo.le)
  have hsub_lkp : mmSubTabOff (canonicalMinimapEnv P 0 0) ≤
      mmLookupEndOff (canonicalMinimapEnv P 0 0) := Nat.le_add_right _ _
  have hs3_w := (canonical_sub3_width_bounds (w := w) h le_rfl h3).1
  have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 le_rfl
    (Nat.two_pow_pos _ : 0 < 2 ^ cumBranchFrom P 3 P.depth)
  obtain ⟨-, hsn, -⟩ := leafSub_eq_ge3 (w := w) (base := 0) h h3 ⟨0, P.numNodes_pos _⟩
  have hns : P.nodeHashSeedBits P.depth =
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (show P.depth ≠ 0 by omega), ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
  have hcbb_d : P.cumBranchBits P.depth < w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (hctx.numNodes_fit P.depth le_rfl)
  exact encLeafStageEnv_fits
    (encMinimapEnv_fits (hfw le_rfl) hsb_fit
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ Nat.two_pos) h2u)
      (lt_of_le_of_lt (hnu.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)) h2u)
      (lt_of_le_of_lt (hsp_le.trans (Nat.mul_le_mul_left 2 hnu)) h2u)
      (hfw hmmv.hdrBits_le_w) (hfw hmmv.subEntryBits_le_w)
      (hff ((Nat.le_add_right _ _).trans (hsub_lkp.trans hlkp_fbo)))
      (hff (hsub_lkp.trans hlkp_fbo)))
    hd_fit (hfw (canonicalMinimapReplaceLayout_valid (w := w) h le_rfl 0).subBits_le_w)
    (hff hctx.l2_lt_fbo.le) (hff (ro.s3_l2.trans hctx.l2_lt_fbo.le)) (hfw hs3_w)
    (hfw (le_of_eq_of_le (ite_eq_left h3)
      (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (hrel.trans hs3_w))))
    (hfw ((P.cumBranchBits_mono h3).trans hcbb_d.le)) (hfw hcbb_d.le)
    (hfw (hns.symm.le.trans ((Nat.le_add_right _ _).trans
      (hsn.symm.le.trans ((Nat.le_add_left _ _).trans (hrel.trans hs3_w))))))
    (hff (ro.lsh_lt_wth.le.trans hctx.wth_lt_fbo.le))
    (hfw (canonical_leafSpillHdrBits_le_w h le_rfl)) (hff hctx.wth_lt_fbo.le)
    (ro.sl_lt_tb.trans hfit_tb)

/-- Unconditional closed witness at the weak boundary `U = V = 2 ^ (2 * L)` verifying
`realizesBounded_sortAndPass1Assign` and `Fits w` on all `41` encoded words of
`Pass1AssignInput.ofLayout`. -/
private example :
    RealizesBounded .exact sortAndPass1AssignProg WordEncoding.encode WordEncoding.encode
      SortAndPass1AssignPre (fun _ _ => 0) ∧
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L
      let P := canonicalSchedule h
      let inp := Pass1AssignInput.ofLayout (canonicalTreeLayout h w 0)
        (chooseTabOffOf P) P.depth 0 (leafN P + 1)
      ∀ i, Fits w (encPass1AssignInput inp i) := by
  refine ⟨realizesBounded_sortAndPass1Assign, ?_⟩
  obtain ⟨L, h, _, hd4, -, hfr, hwf, -, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have h1d : 1 ≤ P.depth := le_trans (by decide) hd4
  have hL4 : 4 ≤ L := h.four_le_log.trans_eq (Nat.log_pow Nat.one_lt_two L)
  have h50 : 50 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 50 < 2 ^ 6) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have hfw {v : ℕ} (hv : v ≤ w) : Fits w v := lt_of_le_of_lt hv Nat.lt_two_pow_self
  have hff {v : ℕ} (hv : v ≤ forestBitOffOf P) : Fits w v := lt_of_le_of_lt hv hctx.fit_fbo
  have hd_fit : Fits w P.depth := hff ((Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0 < 24) hctx.fb_pos)).trans
      ((Nat.le_add_left _ _).trans hctx.desc_le_fbo)))
  have hsb_fit : Fits w tl.mm.streamBase :=
    lt_of_le_of_lt ((Nat.le_add_right _ _).trans (canonical_forest_frontier hfr)) hwf.frontier_fits
  have h2u : 2 * leafU P < 2 ^ w := (canonical_idBits_le_descFieldBits h h1d le_rfl).1
  have hnu : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  have hcl : clmulChunkBits P.cap ≤ w := by
    refine (clmulChunkBits_le P.cap).trans ?_
    dsimp only [P]
    rw [canonicalSchedule_cap h, max_eq_left (show 2 ≤ 2 ^ L from
      Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ L)), Nat.log_pow Nat.one_lt_two L]
    omega
  have hdt : Fits w tl.dfs.sc.dtChars ∧ Fits w tl.dfs.sc.dtRep := by
    dsimp only [tl, canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv, mkCanonicalScalars]
    rw [FeistelPerm.childRouterRep_eq, FeistelPerm.childRouterChars_eq,
      canonicalSchedule_epsInv h, canonicalSchedule_alphaInv h, routerEpsInv_eq, routerAlphaInv_eq]
    split_ifs <;> exact ⟨lt_of_le_of_lt (by decide) h50, lt_of_le_of_lt (by decide) h50⟩
  obtain ⟨-, htc, -⟩ := workRadixArr_le_forest P
  have hci : workRadixCntOffOf P ≤ workSubtreeItemsOffOf P := Nat.le_add_right _ _
  have hit_fbo := (Nat.le_add_right (workSubtreeItemsOffOf P) _).trans hctx.bc_le_fbo
  have harr_fbo := hctx.arr_le_items.trans hit_fbo
  have hln1 : leafN P + 1 ≤ 2 * leafU P := by
    have : 1 ≤ leafU P := Nat.one_le_two_pow
    omega
  refine ⟨L, h, encPass1AssignInput_fits
    (witness_leafStageEnv_fits h hctx (by omega) hd_fit hsb_fit)
    (encStepWaitCtx_fits
      (encDescLookupEnv_fits
        (encSharedEvalScalars_fits (hfw le_rfl) hsb_fit
          (lt_of_le_of_lt (Nat.le_add_right (0 + scratchWords P w) (clmulWords P w)) hsb_fit)
          (Nat.two_pow_pos w) (hfw hcl) hdt.1 hdt.2)
        (hff ((Nat.le_add_right _ _).trans hctx.desc_le_fbo)) (hfw hctx.fb_le_w))
      hd_fit)
    (hff ((Nat.le_add_right (chooseTabOffOf P) _).trans (hctx.elem_le_arr.trans harr_fbo)))
    (hff harr_fbo) (hff (htc.trans (hci.trans hit_fbo))) (hff (hci.trans hit_fbo))
    (hff hit_fbo) (hfw (canonical_ptrBits_bounds h le_rfl).2) hd_fit (Nat.two_pow_pos w)
    (lt_of_le_of_lt hln1 h2u)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
