/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1LeafScan
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.Finset.OrderedFilter

/-!
# Pass-3 Strict-Ancestor Writeback: Context, Waiting Lists, and Upward Walk

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Defines the bundled post-Pass-2
precondition `Pass3AncCtx` (under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`), the waiting-list prefix invariant
`Pass3AncWaitAt` and final postcondition `Pass3AncWaitPost`, and the parameter-free (`¬ReadsWidth`)
upward strict-ancestor walk `pass3AncWalkProg` (consumed by the external-item scan loop in
`Pass3AncSteps.lean` and top-level `pass3AncGenProg` in `Pass3Anc.lean`).

Given an external item's level-`(ℓ₀ - 1)` coordinates and target strict-ancestor level `jExt`,
`pass3AncWalkProg` iterates `stepAndPushWaitProg` for `(ℓ₀ - 1) - jExt` steps, pushing the item
onto each strict-ancestor waiting list `jExt < m < ℓ₀` in increasing-index LIFO order while keeping
all writes inside `.scratch` and strict-ancestor `.wait` slots at `2 ≤ j ≤ depth` with `j < ℓ₀`.

## Main definitions

* `SubtreeRebuild.pass3AncWalkCost`, `SubtreeRebuild.pass3AncWalkFp`: per-external-item upward-walk
  memory-operation cost bound and non-resizing `CoreRegion` write footprint.
* `SubtreeRebuild.Pass3AncWalkState`, `SubtreeRebuild.encPass3AncWalkState`: `4`-word upward-walk
  loop state with faithful register encoding.
* `SubtreeRebuild.pass3AncWalkProg`, `SubtreeRebuild.Pass3AncWalkPre`: non-exposed upward-walk
  program and safety domain.
* `SubtreeRebuild.Pass3AncCtx`: bundled post-Pass-2 precondition for `2 ≤ ℓ₀ ≤ depth`.
* `SubtreeRebuild.Pass3AncWaitPost`, `SubtreeRebuild.Pass3AncWaitAt`: final waiting-list
  postcondition and non-exposed prefix-`kb` waiting-list invariant.

## Main results

* `SubtreeRebuild.realizesBounded_pass3AncWalk`: uniform `RealizesBounded .exact` (`work = 0`)
  certificate for `pass3AncWalkProg`.
* `SubtreeRebuild.pass3Anc_wait_of_mod`, `SubtreeRebuild.pass3Anc_waitAt_zero`,
  `SubtreeRebuild.pass3Anc_waitAt_of_mod`, `SubtreeRebuild.pass3Anc_waitAt_skip`,
  `SubtreeRebuild.pass3Anc_waitAt_to_post`: waiting-list framing, initialization, skip, and
  completion lemmas.
* `SubtreeRebuild.pass3AncWalk_spec`: paired `Pass3AncWalkPre` and `Memory.FramedTriple`
  (`cost ≤ pass3AncWalkCost P ℓ₀`) for one external item's upward walk.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream InnerStorageTable InnerStorageWait Layout Ops PrimStepCoordProg
open RootBTree RootPool RootStorage SubtreeHarvest SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.ForMathlib.Finset (card_filter_orderedRank filter_finRange_lt_succ_of_mem
  orderedRank_lt_card)

/-! ## Section 1: Upward-Walk Program, Footprint, and Realization -/

/-- Per-external-item upper bound on the upward strict-ancestor walk cost below `ℓ₀`. -/
@[expose] def pass3AncWalkCost (P : TreeSchedule) (ℓ₀ : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 2 ℓ₀, (258 + pass1EdgeCost P j)

/-- Non-resizing `CoreRegion` write footprint of `pass3AncWalkProg`: `.scratch` and strict-ancestor
`.wait` slots at `2 ≤ j ≤ depth` with `j < ℓ₀`. -/
@[expose] def pass3AncWalkFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    rg = .scratch ∨ ∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (hlt : j < ℓ₀),
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val .wait).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val .wait).bits, ∅⟩

/-- `4`-word loop state for the upward strict-ancestor walk. -/
structure Pass3AncWalkState where
  /-- Current tree level reached by the upward walk. -/
  level : ℕ
  /-- Current `(node, id, quot)` coordinate triple at `level` (`3` words). -/
  coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `4`-word register encoding of `Pass3AncWalkState`. -/
word_enc_structure encPass3AncWalkState : Pass3AncWalkState where
  level : wordWords, coord : encLevelCoordWord

instance : WordEncoding Pass3AncWalkState := ⟨4, encPass3AncWalkState⟩

private def p3aWalkStepProg : StepWaitCtx × Pass3AncWalkState → Memory.Prog Pass3AncWalkState
  | (sw, st) => do
    let r ← stepAndPushWaitProg ⟨sw, st.level, st.coord⟩
    pure ⟨st.level - 1, r⟩

private def P3AncWalkStepPre (w : ℕ) : StepWaitCtx × Pass3AncWalkState → Memory.State → Prop
  | (sw, st), s => Fits w 1 ∧ 1 ≤ st.level ∧ StepAndPushWaitPre w ⟨sw, st.level, st.coord⟩ s

private theorem realizesBounded_p3aWalkStep :
    RealizesBounded .exact p3aWalkStepProg encode encode P3AncWalkStepPre (fun _ _ => 0) := by
  realize [realizesBounded_stepAndPushWait]
  all_goals
    rcases d with ⟨sw, st⟩
    obtain ⟨_, _, _⟩ := h
    assumption

/-- Non-exposed parameter-free (`¬ReadsWidth`) upward strict-ancestor walk iterating
`stepAndPushWaitProg` for `fuel` steps from `st`. -/
def pass3AncWalkProg : (StepWaitCtx × Pass3AncWalkState) × ℕ → Memory.Prog Pass3AncWalkState :=
  fun ((sw, st), fuel) => iterate p3aWalkStepProg sw fuel st

/-- Non-exposed safety domain for `pass3AncWalkProg`, discharged by `pass3AncWalk_spec`. -/
def Pass3AncWalkPre (w : ℕ) :
    (StepWaitCtx × Pass3AncWalkState) × ℕ → Memory.State → Prop :=
  fun ((sw, st), fuel) s => iterationSafe p3aWalkStepProg P3AncWalkStepPre w sw fuel st s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass3AncWalkProg`. -/
theorem realizesBounded_pass3AncWalk :
    RealizesBounded .exact pass3AncWalkProg encode encode Pass3AncWalkPre (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (encode (α := StepWaitCtx)) (encode (α := Pass3AncWalkState))
    realizesBounded_p3aWalkStep fun ⟨_, _⟩ _ => by
      dsimp only [p3aWalkStepProg]
      rw [memoryCost_bind']
      exact (one_le_memoryCost_stepAndPushWait _ _).trans (Nat.le_add_right _ _)

/-! ## Section 2: Bundled Precondition and Waiting-List Postcondition -/

/-- Bundled post-Pass-2 precondition for Pass-3 strict-ancestor writeback at `2 ≤ ℓ₀ ≤ depth`.
Because Pass 2 overwrites the low `valLowBitsOf h` bits of each external target slot (leaving raw
values possibly `≥ V`), strict-ancestor inner nodes assume `InnerTableMetaRep`, `(quot, val)`
readback only on non-external occupied slots, and low-bit readback on each external target slot,
without requiring `tbl₀` to be full. -/
structure Pass3AncCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ u₁ len extLen opMode : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (Uext : Finset (Fin len)) (valOf : Fin len → Fin V) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ)
    (tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
        ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound)
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ : Memory.State) : Prop where
  /-- Weak universe bound `U ≤ 2 ^ w`. -/
  univ_le : U ≤ 2 ^ w
  /-- Weak value-alphabet bound `V ≤ 2 ^ w`. -/
  val_le : V ≤ 2 ^ w
  /-- Canonical memory block fits inside `s₀.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Entry memory is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Primary-bank seeds, `LevelDesc` table, and `clmul` table are ready. -/
  ready : SeedsAndDescReady h w base seeds s₀.mem
  /-- Target level-1 root index is active. -/
  root_lt : u₁ < (canonicalTreeLayout h w base).fe.numRoots
  /-- Item-buffer length fits inside `workMaxSubtreeItems`. -/
  len_le : len ≤ workMaxSubtreeItems (canonicalSchedule h)
  /-- External-item set has cardinality `extLen` (deriving `extLen ≤ len`). -/
  uext_card : Uext.card = extLen
  /-- An item carries the external sentinel level `depth + 1` iff its index lies in `Uext`. -/
  item_ext_iff : ∀ i : Fin len,
    slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4)
      (readItemTuple (canonicalItemBuf h w base) s₀.mem i.val).f1 =
        (canonicalSchedule h).depth + 1 ↔ i ∈ Uext
  /-- Every external item routes to `u₀` and stores rank, level-`(ℓ₀ - 1)` coords, and high bits. -/
  item_ext : ∀ i ∈ Uext,
    let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
    seeds.nodeAt ℓ₀ hℓ₀ (xk i) = u₀ ∧
    slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1 = Uext.orderedRank i ∧
    it.f0 = (seeds.idAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀)
      ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
    it.f2 = (seeds.quotAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀)
      ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
    it.f3 = (seeds.nodeAt (ℓ₀ - 1) ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
    it.f5 = (valOf i).val >>> valLowBitsOf h
  /-- Every external-table entry targets a strict ancestor level `1 ≤ jExt < ℓ₀`. -/
  ext_range : ∀ r < extLen,
    let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r
    1 ≤ e.jExt ∧ e.jExt < ℓ₀
  /-- External-table entries have pairwise distinct `(jExt, sExt)` targets. -/
  ext_inj :
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ r₁ < extLen, ∀ r₂ < extLen,
      (readExtEntry dec s₀.mem r₁).jExt = (readExtEntry dec s₀.mem r₂).jExt →
      (readExtEntry dec s₀.mem r₁).sExt = (readExtEntry dec s₀.mem r₂).sExt → r₁ = r₂
  /-- Each level-1 external entry is a drained old slot (`hasOld = 1`) or, at `opMode = 1`, the
  freshly pushed slot `cntOld` with `hasOld ≠ 1`. -/
  ext_root :
    let fe := (canonicalTreeLayout h w base).fe
    let cntOld := readRootCount fe s₀.mem u₁
    ∀ r < extLen,
      let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r
      e.jExt = 1 →
        (e.sExt < cntOld ∧ e.hasOld = 1 ∧ e.oldId1 = readRootKey fe s₀.mem u₁ e.sExt) ∨
        (opMode = 1 ∧ e.sExt = cntOld ∧ e.hasOld ≠ 1)
  /-- When `opMode = 1`, some level-1 external entry covers the freshly pushed slot `cntOld`. -/
  ext_root_fresh : opMode = 1 → ∃ r < extLen,
    let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r
    e.jExt = 1 ∧ e.sExt = readRootCount (canonicalTreeLayout h w base).fe s₀.mem u₁
  /-- Raw post-Pass-2 shared root-pool invariant over `cnts` on `[0, 2 * fe.numRoots)`. -/
  pool_rep : RootPoolRep (2 ^ (canonicalTreeLayout h w base).fe.valBits)
    (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts rawVals s₀.mem
  /-- Bucket `u₁`'s pool count equals `cntOld + (if opMode = 1 then 1 else 0)`. -/
  cnt_u : cnts u₁ = readRootCount (canonicalTreeLayout h w base).fe s₀.mem u₁ +
    if opMode = 1 then 1 else 0
  /-- Every other bucket (including overflow `[numRoots, 2 * numRoots)`) holds values `< V`. -/
  vals_oth : ∀ u < 2 * (canonicalTreeLayout h w base).fe.numRoots, u ≠ u₁ →
    ∀ i < cnts u, rawVals u i < V
  /-- Root `u₁`'s entry lazy insertion counter is at most `2 * tableCap1`. -/
  root_ins_le : readRootInsCount (canonicalTreeLayout h w base).fe s₀.mem u₁ ≤
    2 * (canonicalTreeLayout h w base).fe.tableCap1
  /-- Root `u₁`'s entry dense keys on `[0, cntOld)` are pairwise distinct. -/
  root_key_inj :
    let fe := (canonicalTreeLayout h w base).fe
    ∀ s₁ < readRootCount fe s₀.mem u₁, ∀ s₂ < readRootCount fe s₀.mem u₁,
      readRootKey fe s₀.mem u₁ s₁ = readRootKey fe s₀.mem u₁ s₂ → s₁ = s₂
  /-- Root `u₁`'s entry B+-tree slice refines `rootMapOf fe s₀.mem u₁`. -/
  root_slice :
    let fe := (canonicalTreeLayout h w base).fe
    ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s₀.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s₀.mem) (rootMapOf fe s₀.mem u₁)
  /-- Non-external old root slots have valid quotients and `V`-bounded pool values. -/
  root_keep :
    let fe := (canonicalTreeLayout h w base).fe
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ s < readRootCount fe s₀.mem u₁,
      (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 →
        (readExtEntry dec s₀.mem r).sExt ≠ s) →
      readRootQuot fe s₀.mem u₁ s < (canonicalSchedule h).quotUniv 1 ∧ rawVals u₁ s < V
  /-- Relocated low `valLowBitsOf h` bits of each level-1 external item sit in its pool slot. -/
  root_low : ∀ i ∈ Uext,
    let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem (Uext.orderedRank i)
    e.jExt = 1 → rawVals u₁ e.sExt % 2 ^ valLowBitsOf h = (valOf i).val % 2 ^ valLowBitsOf h
  /-- External items written to level `j` (or both pushed through waiting list `j`) have distinct
  level-`j` IDs. -/
  id_inj :
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ (j : ℕ) (h1 : 1 ≤ j) (hlt : j < ℓ₀) (i₁ : Fin len), i₁ ∈ Uext →
      ∀ (i₂ : Fin len), i₂ ∈ Uext →
        let j₁ := (readExtEntry dec s₀.mem (Uext.orderedRank i₁)).jExt
        let j₂ := (readExtEntry dec s₀.mem (Uext.orderedRank i₂)).jExt
        ((j₁ = j ∧ j₂ = j) ∨ (j₁ < j ∧ j₂ < j)) →
        seeds.idAt j h1 (hlt.le.trans hℓ₀) (xk i₁) =
          seeds.idAt j h1 (hlt.le.trans hℓ₀) (xk i₂) → i₁ = i₂
  /-- New level-1 external IDs are disjoint from kept old root-slot keys. -/
  root_fresh :
    let fe := (canonicalTreeLayout h w base).fe
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ i ∈ Uext, (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = 1 →
      ∀ s < readRootCount fe s₀.mem u₁,
        (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 →
          (readExtEntry dec s₀.mem r).sExt ≠ s) →
        (seeds.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) (xk i)).val ≠
          readRootKey fe s₀.mem u₁ s
  /-- Every inner external-table entry's slot index fits below `P.tableCap jExt`. -/
  ext_inner : ∀ r < extLen,
    let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r
    2 ≤ e.jExt → e.sExt < (canonicalSchedule h).tableCap e.jExt
  /-- Each strict-ancestor inner node satisfies `InnerTableMetaRep` for `tbl₀`. -/
  inner_meta : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    InnerTableMetaRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val) (tbl₀ j h2 hlt).tableMeta s₀.mem
  /-- Non-external occupied slots of each strict-ancestor inner node match `tbl₀`'s payload. -/
  inner_keep :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) (sl : Fin (P.tableCap j)),
      (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = j →
        (readExtEntry dec s₀.mem r).sExt ≠ sl.val) →
      ((tbl₀ j h2 hlt).tableMeta.slots sl).isSome →
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie)
          ie.quotBits w s₀.mem = ((tbl₀ j h2 hlt).payload sl).1.val ∧
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
          ie.valBits w s₀.mem = ((tbl₀ j h2 hlt).payload sl).2.val
  /-- Relocated low `valLowBitsOf h` bits of each inner external item sit in its target slot. -/
  inner_low : ∀ i ∈ Uext,
    let e := readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem (Uext.orderedRank i)
    2 ≤ e.jExt → ∀ (hlt : e.jExt < ℓ₀),
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase e.jExt
        ((canonicalSchedule h).ancestorAt hlt.le u₀).val
      readBitsAt ie.streamBase
        (ie.payloadBitOff + e.sExt * (ie.quotBits + ie.valBits) + ie.quotBits)
        (valLowBitsOf h) w s₀.mem = (valOf i).val % 2 ^ valLowBitsOf h
  /-- New inner external IDs are disjoint from kept slots of `tbl₀`. -/
  inner_fresh :
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) (i : Fin len), i ∈ Uext →
      (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt = j →
      ∀ sl : Fin ((canonicalSchedule h).tableCap j),
        (∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = j →
          (readExtEntry dec s₀.mem r).sExt ≠ sl.val) →
        (tbl₀ j h2 hlt).tableMeta.slots sl ≠
          some (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i))
  /-- Each strict-ancestor waiting list represents `wl₀` with capacity and freshness for all
  external items stored strictly above level `j`. -/
  wait_init :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
    ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) (wl₀ j h2 hlt) s₀.mem ∧
      (wl₀ j h2 hlt).entries.length +
        ((Finset.range extLen).filter fun r => (readExtEntry dec s₀.mem r).jExt < j).card ≤
          P.waitCap j ∧
      ∀ i ∈ Uext, (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt < j →
        seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i) ∉ (wl₀ j h2 hlt).dom

/-- Final waiting-list postcondition at strict-ancestor level `j`: external items with `jExt < j`
are prepended onto `wl₀ j` in reverse-index (LIFO push) order. -/
@[expose] def Pass3AncWaitPost {U V n R p_min q_min p_max q_max ℓ₀ len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (Uext : Finset (Fin len))
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ : Memory.State) (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let dec := mkCanonicalSlotDecodeCfg h w base 0 u₁ 0
  ∃ wl' : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j),
    WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase j
      (P.ancestorAt hlt.le u₀).val) wl' mem ∧
    wl'.dom = (wl₀ j h2 hlt).dom ∪
      (Uext.filter fun i => (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt < j).image
        (fun i => seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) ∧
    (∀ i ∈ Uext, (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt < j →
      wl'.lookup (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) =
        some (seeds.idAt (j - 1) (Nat.le_sub_of_add_le h2)
          ((Nat.sub_le j 1).trans (hlt.le.trans hℓ₀)) (xk i))) ∧
    (∀ k ∈ (wl₀ j h2 hlt).dom, wl'.lookup k = (wl₀ j h2 hlt).lookup k) ∧
    wl'.entries =
      ((List.finRange len).filter fun i =>
        decide (i ∈ Uext ∧ (readExtEntry dec s₀.mem (Uext.orderedRank i)).jExt < j)).reverse.map
        (fun i => (seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i),
          seeds.idAt (j - 1) (Nat.le_sub_of_add_le h2)
            ((Nat.sub_le j 1).trans (hlt.le.trans hℓ₀)) (xk i))) ++
      (wl₀ j h2 hlt).entries

/-! ## Section 3: Walk Cost and Waiting-List Prefix Invariant -/

private theorem p3a_walk_cost_le (P : TreeSchedule) {ℓ₀ jExt : ℕ} (hj1 : 1 ≤ jExt) :
    ∑ t ∈ Finset.range ((ℓ₀ - 1) - jExt), (258 + pass1EdgeCost P (ℓ₀ - 1 - t)) ≤
      pass3AncWalkCost P ℓ₀ := by
  have heq : ∑ j ∈ (Finset.range ((ℓ₀ - 1) - jExt)).image (fun t => ℓ₀ - 1 - t),
      (258 + pass1EdgeCost P j) =
      ∑ t ∈ Finset.range ((ℓ₀ - 1) - jExt), (258 + pass1EdgeCost P (ℓ₀ - 1 - t)) :=
    Finset.sum_image fun a ha b hb hab => by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      omega
  rw [← heq]
  refine Finset.sum_le_sum_of_subset fun j hj => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
  have ht' := Finset.mem_range.mp ht
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- Preserve `WaitingListRep` at node `(j, u)` across a `coreView` modification disjoint from its
`.wait` bit span. -/
theorem pass3Anc_wait_of_mod {U V n R p_min q_min p_max q_max w base j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes j))
    {wl : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hres : .wait ∉ F.resize)
    (hout : ∀ i ∈ (nodeSpanWith h .seeds j u.val .wait).bits, i ∉ F.bits .wait)
    (hwl : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase j u.val)
      wl m) :
    WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase j u.val)
      wl m' := by
  have h1 := waitRep_core_iff h h2 hjd u (le_refl (base + totalSpaceWords h w)) wl m
  have h2' := waitRep_core_iff h h2 hjd u (le_refl (base + totalSpaceWords h w)) wl m'
  have hg := BitSpan.get_eq_of_disjoint (nodeSpanWith h .seeds j u.val .wait) hmod hres
    (Set.disjoint_left.mpr hout)
  dsimp only [coreView] at h1 h2' hg
  refine h2'.mpr ?_
  rw [hg]
  exact h1.mp hwl

private structure P3AncWaitInv {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (ov : Finset (Fin len)) (wl₀ : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j))
    (kBound : ℕ) (wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)) : Prop where
  len_eq : wl.entries.length = wl₀.entries.length + (ov.filter fun i => i.val < kBound).card
  dom_eq : wl.dom = wl₀.dom ∪
    (ov.filter fun i => i.val < kBound).image (fun i => g.idAt j (Nat.one_le_of_lt h2) hj (xk i))
  lookup_new : ∀ i ∈ ov, i.val < kBound →
    wl.lookup (g.idAt j (Nat.one_le_of_lt h2) hj (xk i)) =
      some (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk i))
  lookup_old : ∀ k ∈ wl₀.dom, wl.lookup k = wl₀.lookup k
  entries_eq : wl.entries =
    ((List.finRange len).filter fun i => decide (i ∈ ov ∧ i.val < kBound)).reverse.map
      (fun i => (g.idAt j (Nat.one_le_of_lt h2) hj (xk i),
        g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk i))) ++
    wl₀.entries

private theorem p3a_waitInv_skip {P : TreeSchedule} {g : P.SeedAssignment} {len j : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {h2 : 2 ≤ j} {hj : j ≤ P.depth}
    {ov : Finset (Fin len)} {k : Fin len} (hnot : k ∉ ov)
    {wl₀ wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)}
    (hinv : P3AncWaitInv g xk j h2 hj ov wl₀ k.val wl) :
    P3AncWaitInv g xk j h2 hj ov wl₀ (k.val + 1) wl := by
  have hiff (i : Fin len) (hi : i ∈ ov) : i.val < k.val + 1 ↔ i.val < k.val :=
    ⟨fun hlt => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
      fun he => hnot ((Fin.ext he : i = k) ▸ hi), Nat.lt_succ_of_lt⟩
  have hfeq := Finset.filter_congr hiff
  refine ⟨by rw [hfeq, hinv.len_eq], by rw [hfeq, hinv.dom_eq],
    fun i hi hlt => hinv.lookup_new i hi ((hiff i hi).mp hlt), hinv.lookup_old, ?_⟩
  rw [hinv.entries_eq, List.filter_congr fun i _ =>
    decide_eq_decide.mpr (and_congr_right (fun hi => (hiff i hi).symm))]

private theorem p3a_waitInv_push {P : TreeSchedule} {g : P.SeedAssignment} {len j : ℕ}
    {xk : Fin len → Fin P.paddedUniv} {h2 : 2 ≤ j} {hj : j ≤ P.depth}
    {ov : Finset (Fin len)} {k : Fin len} (hmem : k ∈ ov)
    (hinj : ∀ i ∈ ov, g.idAt j (Nat.one_le_of_lt h2) hj (xk i) =
      g.idAt j (Nat.one_le_of_lt h2) hj (xk k) → i = k)
    {wl₀ wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)}
    (hcap : wl₀.entries.length + ov.card ≤ P.waitCap j)
    (hfr₀ : g.idAt j (Nat.one_le_of_lt h2) hj (xk k) ∉ wl₀.dom)
    (hinv : P3AncWaitInv g xk j h2 hj ov wl₀ k.val wl) :
    ∃ (hlen : wl.entries.length + 1 ≤ P.waitCap j)
      (hfresh : g.idAt j (Nat.one_le_of_lt h2) hj (xk k) ∉ wl.dom),
      P3AncWaitInv g xk j h2 hj ov wl₀ (k.val + 1)
        (wl.push (g.idAt j (Nat.one_le_of_lt h2) hj (xk k))
          (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans hj) (xk k))
          hlen hfresh) := by
  have hcard : (ov.filter fun i => i.val < k.val + 1).card =
      (ov.filter fun i => i.val < k.val).card + 1 := by
    rw [Fin.card_filter_val_lt_succ k.isLt, ite_eq_left hmem]
  have hlen_ok : wl.entries.length + 1 ≤ P.waitCap j := by
    rw [hinv.len_eq, Nat.add_assoc, ← hcard]
    exact (Nat.add_le_add_left (Finset.card_filter_le ov _) _).trans hcap
  have hfresh_ok : g.idAt j (Nat.one_le_of_lt h2) hj (xk k) ∉ wl.dom := by
    rw [hinv.dom_eq, Finset.mem_union, Finset.mem_image]
    rintro (h0 | ⟨i, hif, heq⟩)
    · exact hfr₀ h0
    · obtain ⟨hi_ov, hilt⟩ := Finset.mem_filter.mp hif
      exact Nat.ne_of_lt hilt (congrArg Fin.val (hinj i hi_ov heq))
  have hins : ov.filter (fun i => i.val < k.val + 1) =
      insert k (ov.filter fun i => i.val < k.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    exact ⟨fun ⟨hi, h⟩ => h.elim (fun hlt => .inr ⟨hi, hlt⟩) .inl,
      fun h => h.elim (fun he => ⟨(Fin.ext he : i = k).symm ▸ hmem, .inr he⟩)
        fun ⟨hi, hlt⟩ => ⟨hi, .inl hlt⟩⟩
  refine ⟨hlen_ok, hfresh_ok,
    by rw [WaitingList.entries_push, List.length_cons, hinv.len_eq, hcard, Nat.add_assoc],
    by rw [WaitingList.dom_push, hinv.dom_eq, hins, Finset.image_insert, Finset.union_insert],
    fun i hi hlt => ?_, fun q hq => ?_, ?_⟩
  · by_cases hik : i = k
    · rw [hik, WaitingList.lookup_push, Function.update_self]
    · rw [WaitingList.lookup_push, Function.update_of_ne fun he => hik (hinj i hi he)]
      exact hinv.lookup_new i hi
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun he => hik (Fin.ext he))
  · have hne : q ≠ g.idAt j (Nat.one_le_of_lt h2) hj (xk k) := fun he => hfr₀ (he ▸ hq)
    rw [WaitingList.lookup_push, Function.update_of_ne hne]
    exact hinv.lookup_old q hq
  · rewrite [WaitingList.entries_push, filter_finRange_lt_succ_of_mem k.isLt hmem,
      List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.cons_append, hinv.entries_eq]
    rfl

/-! ## Section 4: `Pass3AncWaitAt` Interface and `pass3AncWalk_spec` -/

section Walk

variable {U V n R p_min q_min p_max q_max w base ℓ₀ u₁ len extLen opMode : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}
variable {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
variable {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
variable {seeds : (canonicalSchedule h).SeedAssignment}
variable {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
variable {Uext : Finset (Fin len)} {valOf : Fin len → Fin V}
variable {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ}
variable {tbl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
  StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
    ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
variable {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
  WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
    ((canonicalSchedule h).waitCap j)}
variable {s₀ : Memory.State}

private abbrev p3aw_ext (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (s₀ : Memory.State) (r : ℕ) : ExtEntry :=
  readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem r

private abbrev p3aw_waitSet (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (Uext : Finset (Fin len)) (s₀ : Memory.State) (j : ℕ) : Finset (Fin len) :=
  Uext.filter fun i => (p3aw_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt < j

/-- Non-exposed prefix-`kb` waiting-list invariant at strict-ancestor level `j`. -/
def Pass3AncWaitAt (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (Uext : Finset (Fin len))
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ : Memory.State) (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) (kb : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ wl, WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase j
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val) wl mem ∧
    P3AncWaitInv seeds xk j h2 (hlt.le.trans hℓ₀)
      (p3aw_waitSet h w base u₁ Uext s₀ j) (wl₀ j h2 hlt) kb wl

/-- Initialize `Pass3AncWaitAt` at prefix `0` from `Pass3AncCtx.wait_init`. -/
theorem pass3Anc_waitAt_zero
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) :
    Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt 0 s₀.mem :=
  ⟨wl₀ j h2 hlt, (ctx.wait_init j h2 hlt).1,
    ⟨by simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, Nat.add_zero],
      by simp only [Nat.not_lt_zero, Finset.filter_false, Finset.image_empty, Finset.union_empty],
      fun _ _ hx => (Nat.not_lt_zero _ hx).elim, fun _ _ => rfl,
      by simp only [Nat.not_lt_zero, and_false, decide_false, List.filter_false, List.reverse_nil,
        List.map_nil, List.nil_append]⟩⟩

/-- Preserve `Pass3AncWaitAt` across a `coreView` modification disjoint from level `j`'s `.wait`
bit span. -/
theorem pass3Anc_waitAt_of_mod {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ} {j kb : ℕ}
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hres : .wait ∉ F.resize)
    (hout : ∀ i ∈ (nodeSpanWith h .seeds j
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val .wait).bits, i ∉ F.bits .wait)
    (hw : Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt kb m) :
    Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt kb m' :=
  let ⟨wl, hwr, hwi⟩ := hw
  ⟨wl, pass3Anc_wait_of_mod h2 (hlt.le.trans hℓ₀) _ hmod hres hout hwr, hwi⟩

/-- Advance `Pass3AncWaitAt` past a non-external item index `k ∉ Uext`. -/
theorem pass3Anc_waitAt_skip {j : ℕ} {h2 : 2 ≤ j} {hlt : j < ℓ₀} {k : Fin len} {mem : ℕ → ℕ}
    (hnot : k ∉ Uext)
    (hw : Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt k.val mem) :
    Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt (k.val + 1) mem :=
  let ⟨wl, hwr, hwi⟩ := hw
  ⟨wl, hwr, p3a_waitInv_skip (fun hm => hnot (Finset.mem_filter.mp hm).1) hwi⟩

/-- Discharge `Pass3AncWaitPost` from `Pass3AncWaitAt` at the completed prefix `len`. -/
theorem pass3Anc_waitAt_to_post {j : ℕ} {h2 : 2 ≤ j} {hlt : j < ℓ₀} {mem : ℕ → ℕ}
    (hw : Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt len mem) :
    Pass3AncWaitPost h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt mem := by
  obtain ⟨wl, hwr, hwi⟩ := hw
  have hflt : (List.finRange len).filter
      (fun i => decide (i ∈ p3aw_waitSet h w base u₁ Uext s₀ j ∧ i.val < len)) =
      (List.finRange len).filter
        (fun i => decide (i ∈ Uext ∧ (p3aw_ext h w base u₁ s₀ (Uext.orderedRank i)).jExt < j)) :=
    List.filter_congr fun i _ => decide_eq_decide.mpr
      ⟨fun ⟨hm, _⟩ => Finset.mem_filter.mp hm, fun hx => ⟨Finset.mem_filter.mpr hx, i.isLt⟩⟩
  exact ⟨wl, hwr, by rw [hwi.dom_eq, Finset.filter_true_of_mem (fun i _ => i.isLt)],
    fun i him hj => hwi.lookup_new i (Finset.mem_filter.mpr ⟨him, hj⟩) i.isLt, hwi.lookup_old,
    by rw [hwi.entries_eq, hflt]⟩

private structure P3AncWalkInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w base u₁ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (seeds : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (Uext : Finset (Fin len))
    (wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ →
      WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
        ((canonicalSchedule h).waitCap j))
    (s₀ sStart : Memory.State) (k : Fin len) (lvl : ℕ)
    (ws : Pass3AncWalkState) (t : Memory.State) : Prop where
  lvl_eq : ws.level = lvl
  coord_eq : ∀ (j : ℕ) (h1 : 1 ≤ j) (hd : j ≤ (canonicalSchedule h).depth), j = ws.level →
    ws.coord = ⟨(seeds.nodeAt j hd (xk k)).val, (seeds.idAt j h1 hd (xk k)).val,
      (seeds.quotAt j h1 hd (xk k)).val⟩
  fr : t.frontier = sStart.frontier
  wf : Memory.WellFormed w t
  ready : SeedsAndDescReady h w base seeds t.mem
  mod : ModifiesStore (pass3AncWalkFp h ℓ₀ u₀)
    (coreView h w base sStart.mem) (coreView h w base t.mem)
  wait : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt
      (if lvl < j then k.val + 1 else k.val) t.mem

private theorem p3a_walk_step_frame {m : ℕ} {t t' : Memory.State}
    (h2m : 2 ≤ m + 1) (hmd : m + 1 ≤ (canonicalSchedule h).depth) (hmlt : m + 1 < ℓ₀)
    (hfr : base + totalSpaceWords h w ≤ t.frontier)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪
      Set.Ico (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).mm.streamBase +
          packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) t t')
    (hout :
      let we := nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        (m + 1) ((canonicalSchedule h).ancestorAt hmlt.le u₀).val
      ∀ o wd, (o + wd ≤ we.waitBitOff ∨ we.waitBitOff + waitSliceBits we ≤ o) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t'.mem =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t.mem) :
    ModifiesStore (pass3AncWalkFp h ℓ₀ u₀) (coreView h w base t.mem) (coreView h w base t'.mem) ∧
    ∀ (j : ℕ) (h2j : 2 ≤ j) (hjlt : j < ℓ₀), j ≠ m + 1 → ∀ kb,
      Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2j hjlt kb t.mem →
      Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2j hjlt kb t'.mem := by
  let P := canonicalSchedule h
  let um := P.ancestorAt hmlt.le u₀
  let F : StoreFootprint CoreRegion := ⟨fun rg => Set.ofPred fun i => rg = .scratch ∨
    ((nodeSpanWith h .seeds (m + 1) um.val .wait).port = rg ∧
      i ∈ (nodeSpanWith h .seeds (m + 1) um.val .wait).bits), ∅⟩
  have hcm : ModifiesStore F (coreView h w base t.mem) (coreView h w base t'.mem) :=
    coreModifies_of_scratch_stream_bits h F (fun _ => .inl rfl) hmod hfr fun o _ hcb => by
      have hs := coreSpan_disj_of_cb h hcb (nodeSpanWith h .seeds (m + 1) um.val .wait)
        (nodeSpanWith_fit h (.inl rfl) h2m hmd um.isLt .wait) fun _ hj => .inr ⟨rfl, hj⟩
      have hwo : coreStreamCut h (nodeSpanWith h .seeds (m + 1) um.val .wait).port.toFin.val +
          (nodeSpanWith h .seeds (m + 1) um.val .wait).off =
          (nodeWaitEnv P w (canonicalTreeLayout h w base).mm.streamBase
            (m + 1) um.val).waitBitOff :=
        (Nat.add_assoc _ _ _).symm
      rw [hwo] at hs
      exact hout o 1 hs
  refine ⟨hcm.mono (fun _ _ hx => hx.imp id fun ⟨hp', hi⟩ =>
      ⟨m + 1, h2m, hmd, hmlt, hp', hi⟩) subset_rfl,
    fun j h2j hjlt hne _ => pass3Anc_waitAt_of_mod h2j hjlt hcm (Set.notMem_empty _)
      fun _ hi hm => hm.elim (fun hs => nomatch hs) fun ⟨hp', hj⟩ =>
        Set.disjoint_left.mp (nodeSpanWith_disjoint h (.inl rfl) h2m hmd h2j (hjlt.le.trans hℓ₀)
          um.isLt (Fin.isLt _) (fun he => hne (Prod.mk.inj he).1.symm) hp') hj hi⟩

private theorem p3a_walk_one
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {sStart t : Memory.State} {k : Fin len} {m : ℕ}
    {ws : Pass3AncWalkState} (hfr₀ : base + totalSpaceWords h w ≤ sStart.frontier)
    (hk_mem : k ∈ Uext) (hm1 : 1 ≤ m) (hmlt : m + 1 < ℓ₀)
    (hj_lt : (p3aw_ext h w base u₁ s₀ (Uext.orderedRank k)).jExt < m + 1)
    (hinv : P3AncWalkInv h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ sStart k (m + 1) ws t) :
    P3AncWalkStepPre w (stepWaitCtxOf (canonicalTreeLayout h w base), ws) t ∧
    Memory.FramedTriple w t (p3aWalkStepProg (stepWaitCtxOf (canonicalTreeLayout h w base), ws))
      (258 + pass1EdgeCost (canonicalSchedule h) (m + 1)) (subtreeStepModSet h w base)
      (P3AncWalkInv h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ sStart k m) := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have h2m : 2 ≤ m + 1 := Nat.succ_le_succ hm1
  have hmd : m < P.depth := hmlt.le.trans hℓ₀
  have hfr : base + totalSpaceWords h w ≤ t.frontier := hfr₀.trans_eq hinv.fr.symm
  let cnext := seeds.levelCoordEquiv (m + 1) (Nat.one_le_of_lt h2m) hmd (xk k)
  let cm := seeds.levelCoordEquiv m hm1 hmd.le (xk k)
  have hcm_eq : (seeds.stepCoordEquiv hm1 hmd).symm cnext = cm := by
    dsimp only [cnext, cm]
    rw [seeds.levelCoordEquiv_succ hm1 hmd, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hanc : cnext.node = P.ancestorAt hmlt.le u₀ :=
    (seeds.levelCoordEquiv_node _ hmd _).trans ((seeds.ancestorAt_nodeAt hmlt.le hℓ₀ _).symm.trans
      (congrArg (P.ancestorAt hmlt.le) (ctx.item_ext k hk_mem).1))
  have hws_c : ws.coord = ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩ := by
    rewrite [hinv.coord_eq (m + 1) (Nat.one_le_of_lt h2m) hmd hinv.lvl_eq.symm,
      ← seeds.levelCoordEquiv_node (Nat.one_le_of_lt h2m) hmd]
    rfl
  obtain ⟨wl, hwl_rep, hwl_inv⟩ := hinv.wait (m + 1) h2m hmlt
  rw [ite_eq_right (Nat.lt_irrefl _)] at hwl_inv
  obtain ⟨_, hcap, hfr_w⟩ := ctx.wait_init (m + 1) h2m hmlt
  rw [← ctx.uext_card] at hcap
  have hcap' := (Nat.add_le_add_left (card_filter_orderedRank Uext
    (fun r => (p3aw_ext h w base u₁ s₀ r).jExt < m + 1)).le _).trans hcap
  obtain ⟨hlen, hfresh, hwl_inv'⟩ := p3a_waitInv_push (Finset.mem_filter.mpr ⟨hk_mem, hj_lt⟩)
    (fun i hi he => let ⟨hiu, hij⟩ := Finset.mem_filter.mp hi
      ctx.id_inj (m + 1) (Nat.one_le_of_lt h2m) hmlt i hiu k hk_mem (.inr ⟨hij, hj_lt⟩) he)
    hcap' (hfr_w k hk_mem hj_lt) hwl_inv
  obtain ⟨hsp_p, hsp_raw⟩ := stepAndPushWait_seeds_spec ctx.univ_le hfr hinv.wf hinv.ready
    hm1 hmd cnext (by rwa [hanc]) hlen hfresh
  rw [hcm_eq] at hsp_raw
  obtain ⟨_, t', _, _, hsp_ft, hmod, hp⟩ := hsp_raw.exists_eq
  have ho := hp.outside_eq
  have hwr' := hp.wait_rep
  dsimp only at ho
  rw [hanc] at ho hwr'
  obtain ⟨hcm, hkw⟩ := p3a_walk_step_frame (u₁ := u₁) (hℓ₀ := hℓ₀) (seeds := seeds) (xk := xk)
    (Uext := Uext) (wl₀ := wl₀) (s₀ := s₀) h2m hmd hmlt hfr hmod ho
  have hsub : _ ⊆ subtreeStepModSet h w base := Set.union_subset_union_right _
    (Set.Ico_subset_Ico_right (Nat.add_le_add_left
      (packedWords_mono (k₁ := 1) (w := w) (forestBitOff_lt_layoutTotalBits h).le le_rfl)
      tl.mm.streamBase))
  refine ⟨⟨Nat.one_lt_two_pow (canonical_preForest_ctx h ctx.univ_le).w_pos.ne',
    (Nat.succ_pos m).trans_eq hinv.lvl_eq.symm, by rwa [hinv.lvl_eq, hws_c]⟩, ?_⟩
  dsimp only [p3aWalkStepProg]
  rw [hinv.lvl_eq, hws_c, Nat.add_sub_cancel]
  refine hsp_ft.call_eq (c₂ := 0) hsub (Memory.FramedTriple.pure
    ⟨rfl, ?_, hp.frontier_eq.trans hinv.fr, hp.wf, hp.ready, hinv.mod.trans hcm,
      fun j h2j hjlt => ?_⟩)
  · dsimp only
    rintro j _ _ rfl
    rw [hp.result_eq]
    dsimp only [cm]
    rewrite [seeds.levelCoordEquiv_node hm1 hmd.le]
    rfl
  · rcases eq_or_ne j (m + 1) with rfl | hne
    · rw [ite_eq_left (Nat.lt_succ_self m)]
      exact ⟨_, hwr', hwl_inv'⟩
    · rw [show (if m < j then k.val + 1 else k.val) =
        if m + 1 < j then k.val + 1 else k.val by split_ifs <;> omega]
      exact hkw j h2j hjlt hne _ (hinv.wait j h2j hjlt)

/-- Paired `Pass3AncWalkPre` and `Memory.FramedTriple` specification for one external item's
upward walk from level `ℓ₀ - 1` to its target strict-ancestor level `jExt`. -/
theorem pass3AncWalk_spec
    (ctx : Pass3AncCtx h w base ℓ₀ u₁ len extLen opMode h2₀ hℓ₀ u₀ seeds xk Uext valOf
      cnts rawVals tbl₀ wl₀ s₀) {sStart : Memory.State} {k : Fin len}
    (hfr₀ : base + totalSpaceWords h w ≤ sStart.frontier) (hwf₀ : Memory.WellFormed w sStart)
    (hsd₀ : SeedsAndDescReady h w base seeds sStart.mem) (hk_mem : k ∈ Uext)
    (hwait₀ : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt k.val sStart.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let sw := stepWaitCtxOf tl
    let jExt :=
      (readExtEntry (mkCanonicalSlotDecodeCfg h w base 0 u₁ 0) s₀.mem (Uext.orderedRank k)).jExt
    let c0 : LevelCoordWord :=
      ⟨(seeds.nodeAt (ℓ₀ - 1) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val,
        (seeds.idAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val,
        (seeds.quotAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2₀) ((Nat.sub_le _ _).trans hℓ₀) (xk k)).val⟩
    Pass3AncWalkPre w ((sw, ⟨ℓ₀ - 1, c0⟩), (ℓ₀ - 1) - jExt) sStart ∧
    Memory.FramedTriple w sStart (pass3AncWalkProg ((sw, ⟨ℓ₀ - 1, c0⟩), (ℓ₀ - 1) - jExt))
      (pass3AncWalkCost P ℓ₀)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun ws t =>
        (∀ (j : ℕ) (h1 : 1 ≤ j) (hd : j ≤ P.depth), j = jExt →
          ws.coord = ⟨(seeds.nodeAt j hd (xk k)).val, (seeds.idAt j h1 hd (xk k)).val,
            (seeds.quotAt j h1 hd (xk k)).val⟩) ∧
        t.frontier = sStart.frontier ∧ Memory.WellFormed w t ∧
        SeedsAndDescReady h w base seeds t.mem ∧
        ModifiesStore (pass3AncWalkFp h ℓ₀ u₀) (coreView h w base sStart.mem)
          (coreView h w base t.mem) ∧
        ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀),
          Pass3AncWaitAt h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ j h2 hlt (k.val + 1) t.mem := by
  intro P tl sw jExt c0
  have ⟨hj1, hjlt⟩ : 1 ≤ jExt ∧ jExt < ℓ₀ :=
    ctx.ext_range _ ((orderedRank_lt_card hk_mem).trans_eq ctx.uext_card)
  have h0 : P3AncWalkInv h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ sStart k (ℓ₀ - 1 - 0)
      ⟨ℓ₀ - 1, c0⟩ sStart :=
    ⟨rfl, fun j _ _ hj => by
        subst j
        rfl,
      rfl, hwf₀, hsd₀, ModifiesStore.refl _ _, fun j h2 hlt => by
        rw [ite_eq_right (by omega)]
        exact hwait₀ j h2 hlt⟩
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate_sum (w := w) (s := sStart) (d := sw)
    (n := (ℓ₀ - 1) - jExt) (a₀ := ⟨ℓ₀ - 1, c0⟩) (S := subtreeStepModSet h w base)
    (body := p3aWalkStepProg) (safe := P3AncWalkStepPre)
    (fun t => 258 + pass1EdgeCost P (ℓ₀ - 1 - t))
    (fun t => P3AncWalkInv h w base u₁ hℓ₀ u₀ seeds xk Uext wl₀ s₀ sStart k (ℓ₀ - 1 - t)) h0
    (fun t ht ws s hi _ => by
      have hm_eq : ℓ₀ - 2 - t + 1 = ℓ₀ - 1 - t := by omega
      have hm_nx : ℓ₀ - 2 - t = ℓ₀ - 1 - (t + 1) := by omega
      rw [← hm_eq] at hi ⊢
      rw [← hm_nx]
      exact p3a_walk_one ctx hfr₀ hk_mem (by omega) (by omega) (show jExt < _ by omega) hi)
    (fun _ _ hi _ => hi)
  refine ⟨hsafe, hft.mono (p3a_walk_cost_le P hj1) fun ws t hi =>
    ⟨fun j h1 hd hje => hi.coord_eq j h1 hd (by
        have hlv := hi.lvl_eq
        omega),
      hi.fr, hi.wf, hi.ready, hi.mod, fun j h2 hlt => ?_⟩⟩
  obtain ⟨wl, hwr, hwi⟩ := hi.wait j h2 hlt
  by_cases hgt : jExt < j
  · rw [ite_eq_left (by omega)] at hwi
    exact ⟨wl, hwr, hwi⟩
  · rw [ite_eq_right (by omega)] at hwi
    exact ⟨wl, hwr, p3a_waitInv_skip (fun hm => hgt (Finset.mem_filter.mp hm).2) hwi⟩

end Walk

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
