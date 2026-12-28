/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Assign
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Sub
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Subtree Rebuild Item Classification and Subtree Node Assembly

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Classifies every post-Pass-1 item index via
`unplaced_split_first`, defines the per-item storage-level map `rebuildItemLvl` (spliced onto a base
map via `Function.extend`), derives relocated
low-bit readbacks from Pass 2 and constructs `Pass3SubCtx`, and assembles `InnerNodeRep`,
`LeafNodeRep`, `NodeStoreSem`, inner-table fullness, waiting-list semantics, and
`canonSubtreeWaitEntries` agreement for every node in `P.InSubtree ℓ₀ u₀`.

## Main definitions

* `SubtreeRebuild.rebuildLeafSet`, `SubtreeRebuild.rebuildItemLvl`, `SubtreeRebuild.rebuildUext`,
  `SubtreeRebuild.RebuildWaitSem`: per-leaf placed ID set, per-item assigned storage level,
  external-overflow index-set abbreviation, and waiting-list domain/lookup predicate.
* `SubtreeRebuild.RebuildItemLow`, `SubtreeRebuild.RebuildSubNodes`: relocated low-bit readback
  predicate at Stage-3 entry and assembled subtree-node summary record.

## Main results

* `SubtreeRebuild.rebuild_lc1_info`, `SubtreeRebuild.rebuild_root_slot_surj`,
  `SubtreeRebuild.rebuild_item_ext_spec`, `SubtreeRebuild.rebuild_itemLvl_bounds`,
  `SubtreeRebuild.rebuild_itemLvl_sub`, `SubtreeRebuild.rebuild_itemLvl_anc`: storage-level,
  level-1 root-item, and external-item characterizations from `Pass1Post`.
* `SubtreeRebuild.rebuild_item_low_of_pass2`, `SubtreeRebuild.rebuild_ext_low_of_pass2`:
  relocated low-bit readbacks after Pass 2.
* `SubtreeRebuild.rebuild_mk_p3sub_ctx`, `SubtreeRebuild.rebuild_low_across_init`: relocated
  low-bit transport across `pass3InitSubFp` and `Pass3SubCtx` assembly.
* `SubtreeRebuild.rebuild_subFp_ge2_empty`, `SubtreeRebuild.rebuild_subFp_disj_hdr`,
  `SubtreeRebuild.rebuild_build_sub_nodes`: Stage-3 footprint framing and in-subtree node assembly.

## Implementation notes

* Also exposes `SubtreeRebuild.rebuild_seed_eq_of_ready` to read a node's primary `.seeds` span
  directly from `SeedsAndDescReady` at `base = 0`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream DfsCoordSpec DfsLevelDesc InnerStorageTable InnerStorageWait Layout LeafMinimap
open LeafSort Ops RootPool RootStorage RouterEvalProg SubtreeHarvest SubtreePrePass SubtreeSample
open SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.ForMathlib.Finset (exists_orderedRank_eq orderedRank_lt_card)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

/-! ## Section 1: Pass-1 Item Classification and Assigned Storage Levels -/

/-- Placed leaf-ID set at leaf `v` derived from `pass1LeafPlaced`. -/
@[expose] noncomputable def rebuildLeafSet {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (v : Fin (P.numNodes P.depth)) : Finset (Fin (leafU P)) :=
  (pass1LeafPlaced g xk v.val).image fun k =>
    (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k) : Fin (leafU P))

/-- Assigned storage level of item `k` read from `buf` in `mem`, mapping in-subtree items to
`slotCodeLevel` and external sentinel items (`lc > depth`) to `extLvl (slotCodeSlot)`. -/
@[expose] def rebuildItemLvl (P : TreeSchedule) (ℓ₀ : ℕ) (buf : ItemBufEnv) (mem : ℕ → ℕ)
    (extLvl : ℕ → ℕ) (k : ℕ) : ℕ :=
  let it := readItemTuple buf mem k
  let qB := P.idBits ℓ₀ / 4
  let lc := slotCodeLevel qB it.f1
  if lc ≤ P.depth then lc else extLvl (slotCodeSlot qB it.f1)

/-- Canonical overflow index set escaping level `ℓ₀` (`2 ≤ ℓ₀`) after Pass 1. -/
noncomputable abbrev rebuildUext {P : TreeSchedule} (g : P.SeedAssignment) {len ℓ₀ : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (h2 : 2 ≤ ℓ₀) : Finset (Fin len) :=
  canonUnplacedDown P g xk (P.depth - ℓ₀ + 1)
    (Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
      (Nat.zero_lt_two.trans_le h2)))

/-- Waiting-list domain and parent-ID lookup semantics at node `(j, v)` (`2 ≤ j ≤ P.depth`). -/
abbrev RebuildWaitSem {P : TreeSchedule} (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (sl : Fin P.paddedUniv → ℕ)
    {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    (wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)) : Prop :=
  wl.dom = ((g.activeAt S j hj v).filter fun x => sl x < j).image
      (g.idAt j (Nat.one_le_of_lt h2) hj) ∧
  ∀ x ∈ g.activeAt S j hj v, sl x < j →
    wl.lookup (g.idAt j (Nat.one_le_of_lt h2) hj x) =
      some (g.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hj) x)

private theorem rbs_find_xk {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {ℓ₀ j len : ℕ} {hℓ₀ : ℓ₀ ≤ P.depth}
    {u₀ : Fin (P.numNodes ℓ₀)} {xk : Fin len → Fin P.paddedUniv}
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (h0j : ℓ₀ ≤ j) (hjd : j ≤ P.depth) {v : Fin (P.numNodes j)}
    (hin : P.InSubtree ℓ₀ u₀ j v) {x : Fin P.paddedUniv} (hx : x ∈ g.activeAt S j hjd v) :
    ∃ k : Fin len, xk k = x := by
  obtain ⟨hxS, hxv⟩ := mem_activeAt_iff.mp hx
  have hxu : x ∈ Finset.univ.image xk := by
    rw [hxk_img]
    exact mem_activeAt_iff.mpr ⟨hxS, harvest_nodeAt_of_inSubtree h0j hjd hin hxv⟩
  obtain ⟨k, _, hkx⟩ := Finset.mem_image.mp hxu
  exact ⟨k, hkx⟩

section Classify

variable {U V n R p_min q_min p_max q_max w ℓ₀ len c1 : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
  {oldCode highVal : Fin len → ℕ} {s₀ s_p1 : Memory.State}

private theorem rbs_leaf_done_at {mem : ℕ → ℕ}
    (hlf : ∀ r < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth,
      Pass1LeafDone h w 0 ℓ₀ u₀.val r scheme g xk oldCode highVal mem)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let r := v.val - subtreeBase P ℓ₀ u₀.val P.depth
    r < subtreeCount P ℓ₀ P.depth ∧ subtreeBase P ℓ₀ u₀.val P.depth + r = v.val ∧
    ∃ hcard : (rebuildLeafSet g xk v).card = leafN P,
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w mem =
        (Cslib.BitString.subsetEquiv (leafU P) (leafN P)
          ⟨rebuildLeafSet g xk v, hcard⟩).val ∧
      ∀ (k : Fin len) (hk : k ∈ pass1LeafPlaced g xk v.val),
        let idOf : Fin len → Fin (leafU P) :=
          fun i => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)
        readItemTuple (canonicalItemBuf h w 0) mem k.val =
          pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
            (packSlotCode (P.idBits ℓ₀ / 4) P.depth r
              (DynamicMatching.matching scheme (rebuildLeafSet g xk v) hcard.le
                ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩).val) (oldCode k) (highVal k) := by
  intro P tl r
  obtain ⟨_, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp hin
  have hr : r < subtreeCount P ℓ₀ P.depth := Nat.sub_lt_left_of_lt_add hlo hhi
  have hbr : subtreeBase P ℓ₀ u₀.val P.depth + r = v.val := Nat.add_sub_of_le hlo
  obtain ⟨hc, hsub, hit⟩ := hlf r hr
  have hcast : ∀ (uVal : ℕ), uVal = v.val →
      ∀ (hc' : ((pass1LeafPlaced g xk uVal).image fun i =>
          (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) :
            Fin (leafU P))).card = leafN P),
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem =
        (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨_, hc'⟩).val →
      (∀ (k : Fin len) (hk : k ∈ pass1LeafPlaced g xk uVal),
        readItemTuple (canonicalItemBuf h w 0) mem k.val =
          pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
            (packSlotCode (P.idBits ℓ₀ / 4) P.depth r
              (DynamicMatching.matching scheme _ hc'.le
                ⟨_, Finset.mem_image_of_mem _ hk⟩).val) (oldCode k) (highVal k)) →
      ∃ hcard : (rebuildLeafSet g xk v).card = leafN P,
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w mem =
          (Cslib.BitString.subsetEquiv (leafU P) (leafN P)
            ⟨rebuildLeafSet g xk v, hcard⟩).val ∧
        ∀ (k : Fin len) (hk : k ∈ pass1LeafPlaced g xk v.val),
          readItemTuple (canonicalItemBuf h w 0) mem k.val =
            pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
              (packSlotCode (P.idBits ℓ₀ / 4) P.depth r
                (DynamicMatching.matching scheme (rebuildLeafSet g xk v) hcard.le
                  ⟨_, Finset.mem_image_of_mem _ hk⟩).val) (oldCode k) (highVal k) := by
    rintro _ rfl hc' hs' hi'
    exact ⟨hc', hs', hi'⟩
  exact ⟨hr, hbr, hcast _ hbr hc hsub hit⟩

private def RbsItemCase (h : ValidRegime U V n R p_min q_min p_max q_max) (w c1 : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (mem : ℕ → ℕ) (k : Fin len) : Prop :=
  let P := canonicalSchedule h
  let qB := P.idBits ℓ₀ / 4
  let it := readItemTuple (canonicalItemBuf h w 0) mem k.val
  let lc := slotCodeLevel qB it.f1
  let sc := slotCodeSlot qB it.f1
  (k ∉ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth) ∧
    let v := g.nodeAt P.depth le_rfl (xk k)
    let r := v.val - subtreeBase P ℓ₀ u₀.val P.depth
    ∃ (hcard : (rebuildLeafSet g xk v).card = leafN P)
      (hmem : (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k) : Fin (leafU P)) ∈
        rebuildLeafSet g xk v),
      let b := DynamicMatching.matching scheme (rebuildLeafSet g xk v) hcard.le ⟨_, hmem⟩
      P.InSubtree ℓ₀ u₀ P.depth v ∧ r < subtreeCount P ℓ₀ P.depth ∧
      subtreeBase P ℓ₀ u₀.val P.depth + r = v.val ∧
      it = pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
        (packSlotCode qB P.depth r b.val) (oldCode k) (highVal k) ∧
      lc = P.depth ∧ sc = b.val) ∨
  (∃ (j : ℕ) (h2 : 2 ≤ j) (_ : ℓ₀ ≤ j) (hlt : j < P.depth) (r sl : ℕ),
    k ∈ canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _) ∧
    k ∉ rebuildUext g xk h2 ∧
    P.InSubtree ℓ₀ u₀ j (g.nodeAt j hlt.le (xk k)) ∧
    r < subtreeCount P ℓ₀ j ∧ subtreeBase P ℓ₀ u₀.val j + r = (g.nodeAt j hlt.le (xk k)).val ∧
    sl < P.tableCap j ∧
    it = pass1CoordTuple g j (Nat.one_le_of_lt h2) hlt.le (xk k)
      (packSlotCode qB j r sl) (oldCode k) (highVal k) ∧
    lc = j ∧ sc = sl) ∨
  (ℓ₀ = 1 ∧
    let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
    k ∈ U₁ ∧ U₁.orderedRank k < c1 ∧
    it = pass1CoordTuple g 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk k)
      (packSlotCode qB 1 0 (U₁.orderedRank k)) (oldCode k) (highVal k) ∧
    lc = 1 ∧ sc = U₁.orderedRank k) ∨
  (∃ h2 : 2 ≤ ℓ₀,
    let Uext := rebuildUext g xk h2
    k ∈ Uext ∧ Uext.orderedRank k < Uext.card ∧
    it = pass1CoordTuple g (ℓ₀ - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hℓ₀)
      (xk k) (packSlotCode qB (P.depth + 1) 0 (Uext.orderedRank k)) (oldCode k) (highVal k) ∧
    lc = P.depth + 1 ∧ sc = Uext.orderedRank k)

private theorem rbs_classify (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (k : Fin len) :
    RbsItemCase h w c1 hℓ₀ u₀ scheme g xk oldCode highVal s_p1.mem k := by
  let P := canonicalSchedule h
  have : P.depth = (canonicalSchedule h).depth := rfl
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hℓ₀' : ℓ₀ ≤ P.depth := hℓ₀
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have ht : P.depth - max 2 ℓ₀ + 1 ≤ P.depth := by omega
  rcases unplaced_split_first g xk k (P.depth - max 2 ℓ₀) ht with
      h0 | ⟨j, hlo, hlt, _, ha, hb⟩ | htop
  · obtain ⟨_, _, hin⟩ := xk_nodeAt_inSubtree hxk_img hℓ₀ le_rfl k
    obtain ⟨hr, hbr, hcard, _, hit⟩ := rbs_leaf_done_at hp1.leaf_rep _ hin
    have hkL : k ∈ pass1LeafPlaced g xk (g.nodeAt P.depth le_rfl (xk k)).val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl, h0⟩
    have heq := hit k hkL
    let hmem := Finset.mem_image_of_mem
      (fun i => (g.idAt P.depth (Nat.one_le_of_lt hd2) le_rfl (xk i) : Fin (leafU P))) hkL
    let b := DynamicMatching.matching scheme _ hcard.le ⟨_, hmem⟩
    obtain ⟨hs, _, hl⟩ := slotCode_packSlotCode (ℓ := P.depth)
      (hr.trans (hp.subtreeCount_lt P.depth hℓ₀ le_rfl)) (b.isLt.trans hp.leafN_lt)
    exact Or.inl ⟨h0, hcard, hmem, hin, hr, hbr, heq,
      (congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) heq).trans hl,
      (congrArg (fun t => slotCodeSlot (P.idBits ℓ₀ / 4) t.f1) heq).trans hs⟩
  · have h2j : 2 ≤ j := by omega
    have h0j : ℓ₀ ≤ j := by omega
    obtain ⟨_, _, hin⟩ := xk_nodeAt_inSubtree hxk_img h0j hlt.le k
    obtain ⟨_, hblo, _⟩ := (inSubtree_iff_range P u₀ _).mp hin
    obtain ⟨hr, hsl, heq⟩ := (hp1.inner_rep j h2j h0j hlt).2 k ha hb
    obtain ⟨hs, _, hl⟩ := slotCode_packSlotCode (ℓ := j)
      (hr.trans (hp.subtreeCount_lt j h0j hlt.le)) (hsl.trans (hp.tableCap_lt j h0j hlt))
    exact Or.inr (Or.inl ⟨j, h2j, h0j, hlt, _, _, ha, hb, hin, hr,
      Nat.add_sub_of_le hblo, hsl, heq,
      (congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) heq).trans hl,
      (congrArg (fun t => slotCodeSlot (P.idBits ℓ₀ / 4) t.f1) heq).trans hs⟩)
  · rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · have hk1 : k ∈ canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _) := by
        rwa [canonUnplacedDown_congr g xk (by omega : P.depth - max 2 1 + 1 = P.depth - 1)
          ht (Nat.sub_le _ _)] at htop
      obtain ⟨hrk, _, heq⟩ := hp1.root_items rfl k hk1
      have hsq := (hrk.trans_le hp1.rootCnt_le_cap).trans (hp.tableCap_lt 1 le_rfl hd2)
      obtain ⟨hs, _, hl⟩ := slotCode_packSlotCode (ℓ := 1) (Nat.two_pow_pos _) hsq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hk1, hrk, heq,
        (congrArg (fun t => slotCodeLevel (P.idBits 1 / 4) t.f1) heq).trans hl,
        (congrArg (fun t => slotCodeSlot (P.idBits 1 / 4) t.f1) heq).trans hs⟩))
    · have hrem : P.depth - ℓ₀ + 1 ≤ P.depth := by omega
      have hke : k ∈ canonUnplacedDown P g xk (P.depth - ℓ₀ + 1) hrem := by
        rwa [canonUnplacedDown_congr g xk (by omega : P.depth - max 2 ℓ₀ + 1 = P.depth - ℓ₀ + 1)
          ht hrem] at htop
      obtain ⟨_, hwc, hext⟩ := hp1.ext_items h2
      have hrk := orderedRank_lt_card hke
      have hsq := (hrk.trans_le (hwc.trans (Nat.le_add_right _ 2))).trans hp.extBound_lt
      have heq := hext k hke
      obtain ⟨hs, _, hl⟩ := slotCode_packSlotCode (ℓ := P.depth + 1) (Nat.two_pow_pos _) hsq
      exact Or.inr (Or.inr (Or.inr ⟨h2, hke, hrk, heq,
        (congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) heq).trans hl,
        (congrArg (fun t => slotCodeSlot (P.idBits ℓ₀ / 4) t.f1) heq).trans hs⟩))

/-- Extract level-1 root-item membership, `orderedRank` slot, and `(id, quot)` fields for any
post-Pass-1 item whose `slotCodeLevel` equals `1`. -/
theorem rebuild_lc1_info (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (i : Fin len)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4)
      (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1 = 1) :
    let P := canonicalSchedule h
    let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
    let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
    ℓ₀ = 1 ∧ i ∈ U₁ ∧ slotCodeSlot (P.idBits ℓ₀ / 4) it.f1 = U₁.orderedRank i ∧
    slotCodeSlot (P.idBits ℓ₀ / 4) it.f1 < c1 ∧
    it.f0 = (g.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
    it.f2 = (g.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val := by
  have hd2 := (canonicalSchedule h).two_le_depth
  rcases rbs_classify h1 hxk_img hp1 i with
      ⟨_, _, _, _, _, _, _, hl, _⟩ | ⟨_, h2', _, _, _, _, _, _, _, _, _, _, _, hl, _⟩ |
      ⟨hℓ1, hki, hrk, heq, _, hs⟩ | ⟨_, _, _, _, hl, _⟩
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt hd2)
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt h2')
  · exact ⟨hℓ1, hki, hs, lt_of_eq_of_lt hs hrk, congrArg ItemTuple.f0 heq,
      congrArg ItemTuple.f2 heq⟩
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt (Nat.lt_succ_of_lt hd2))

private theorem rbs_lc_inner_info {j : ℕ} (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth) (i : Fin len)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4)
      (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1 = j) :
    let P := canonicalSchedule h
    let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
    ∃ r sl : ℕ, ℓ₀ ≤ j ∧
      i ∈ canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _) ∧
      i ∉ rebuildUext g xk h2j ∧
      subtreeBase P ℓ₀ u₀.val j + r = (g.nodeAt j hlt.le (xk i)).val ∧
      it = pass1CoordTuple g j (Nat.one_le_of_lt h2j) hlt.le (xk i)
        (packSlotCode (P.idBits ℓ₀ / 4) j r sl) (oldCode i) (highVal i) ∧
      slotCodeSlot (P.idBits ℓ₀ / 4) it.f1 = sl := by
  rcases rbs_classify h1 hxk_img hp1 i with
      ⟨_, _, _, _, _, _, _, hl, _⟩ |
      ⟨m, _, h0m, _, r, sl, ha, hb, _, _, hbr, _, heq, hl, hs⟩ |
      ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt hlt)
  · have hm : m = j := hl.symm.trans hlc
    subst hm
    exact ⟨r, sl, h0m, ha, hb, hbr, heq, hs⟩
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_lt h2j)
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt (Nat.lt_succ_of_lt hlt))

private theorem rbs_lc_leaf_info (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (i : Fin len)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4)
      (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1 = (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
    it.f0 = (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)).val ∧
    it.f3 = (g.nodeAt P.depth le_rfl (xk i)).val := by
  have hd2 := (canonicalSchedule h).two_le_depth
  rcases rbs_classify h1 hxk_img hp1 i with
      ⟨_, _, _, _, _, _, heq, _, _⟩ | ⟨_, _, _, hlt, _, _, _, _, _, _, _, _, _, hl, _⟩ |
      ⟨_, _, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩
  · exact ⟨congrArg ItemTuple.f0 heq, congrArg ItemTuple.f3 heq⟩
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_lt hlt)
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_lt hd2)
  · exact absurd (hl.symm.trans hlc) (Nat.ne_of_gt (Nat.lt_succ_self _))

/-- At `ℓ₀ = 1`, every dense root slot `s < c1` is assigned to some post-Pass-1 item with
`slotCodeLevel = 1` and `slotCodeSlot = s`. -/
theorem rebuild_root_slot_surj {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {h1d : 1 ≤ (canonicalSchedule h).depth}
    (hp1 : Pass1Post h w 0 scheme g 1 h1d u₁ xk oldCode highVal s₀ c1 s_p1)
    {s : ℕ} (hs : s < c1) :
    let P := canonicalSchedule h
    ∃ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
      slotCodeLevel (P.idBits 1 / 4) it.f1 = 1 ∧ slotCodeSlot (P.idBits 1 / 4) it.f1 = s := by
  intro P
  let U₁ := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
  have hrc : c1 = U₁.card := hp1.rootCnt_eq.trans (ite_eq_left rfl)
  obtain ⟨i, hi, his⟩ := exists_orderedRank_eq (hs.trans_eq hrc)
  obtain ⟨hrk, _, heq⟩ := hp1.root_items rfl i hi
  have hp := canonical_slotCode_parts_lt_shiftBits h le_rfl h1d
  obtain ⟨hsc, _, hl⟩ := slotCode_packSlotCode (ℓ := 1) (Nat.two_pow_pos _)
    ((hrk.trans_le hp1.rootCnt_le_cap).trans (hp.tableCap_lt 1 le_rfl P.two_le_depth))
  exact ⟨i, (congrArg (fun t => slotCodeLevel (P.idBits 1 / 4) t.f1) heq).trans hl,
    ((congrArg (fun t => slotCodeSlot (P.idBits 1 / 4) t.f1) heq).trans hsc).trans his⟩

/-- External-item characterization of `Pass1Post` at `2 ≤ ℓ₀ ≤ depth`, supplying `item_ext_iff` and
`item_ext` for `Pass3AncCtx` on any memory `mem` whose item tuples agree with `s_p1.mem`. -/
theorem rebuild_item_ext_spec {mem : ℕ → ℕ} (h2 : 2 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (hit : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i) :
    let P := canonicalSchedule h
    let Uext := rebuildUext g xk h2
    (∀ i : Fin len, slotCodeLevel (P.idBits ℓ₀ / 4)
      (readItemTuple (canonicalItemBuf h w 0) mem i.val).f1 = P.depth + 1 ↔ i ∈ Uext) ∧
    (∀ i ∈ Uext,
      let t := readItemTuple (canonicalItemBuf h w 0) mem i.val
      g.nodeAt ℓ₀ hℓ₀ (xk i) = u₀ ∧
      slotCodeSlot (P.idBits ℓ₀ / 4) t.f1 = Uext.orderedRank i ∧
      t.f0 = (g.idAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
      t.f2 = (g.quotAt (ℓ₀ - 1) (Nat.le_sub_of_add_le h2)
        ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
      t.f3 = (g.nodeAt (ℓ₀ - 1) ((Nat.sub_le _ _).trans hℓ₀) (xk i)).val ∧
      t.f5 = highVal i) := by
  intro P Uext
  have h1 := Nat.one_le_of_lt h2
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  obtain ⟨_, hwc, hext⟩ := hp1.ext_items h2
  have hdec : ∀ i ∈ Uext,
      slotCodeSlot (P.idBits ℓ₀ / 4)
        (packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 (Uext.orderedRank i)) =
        Uext.orderedRank i ∧
      slotCodeLevel (P.idBits ℓ₀ / 4)
        (packSlotCode (P.idBits ℓ₀ / 4) (P.depth + 1) 0 (Uext.orderedRank i)) = P.depth + 1 :=
    fun i hi =>
      let ⟨hs, _, hl⟩ := slotCode_packSlotCode (ℓ := P.depth + 1) (Nat.two_pow_pos _)
        (((orderedRank_lt_card hi).trans_le
          (hwc.trans (Nat.le_add_right _ 2))).trans hp.extBound_lt)
      ⟨hs, hl⟩
  refine ⟨fun i => ⟨fun hlc => ?_, fun hi => ?_⟩, fun i hi => ?_⟩
  · rw [hit i.val i.isLt] at hlc
    rcases rbs_classify h1 hxk_img hp1 i with
        ⟨_, _, _, _, _, _, _, hl, _⟩ | ⟨_, _, _, hlt, _, _, _, _, _, _, _, _, _, hl, _⟩ |
        ⟨hℓ1, _⟩ | ⟨_, hke, _⟩
    · exact absurd (hl.symm.trans hlc) (Nat.ne_of_lt (Nat.lt_succ_self _))
    · exact absurd (hl.symm.trans hlc) (Nat.ne_of_lt (Nat.lt_succ_of_lt hlt))
    · omega
    · exact hke
  · rw [hit i.val i.isLt, hext i hi]
    exact (hdec i hi).2
  · obtain ⟨_, hnu, _⟩ := xk_nodeAt_inSubtree hxk_img hℓ₀ le_rfl i
    have ht := (hit i.val i.isLt).trans (hext i hi)
    exact ⟨hnu, (congrArg (fun t => slotCodeSlot (P.idBits ℓ₀ / 4) t.f1) ht).trans (hdec i hi).1,
      congrArg ItemTuple.f0 ht, congrArg ItemTuple.f2 ht, congrArg ItemTuple.f3 ht,
      congrArg ItemTuple.f5 ht⟩

/-- Every item's `rebuildItemLvl` lies in `[1, P.depth]` when `extLvl` maps external ranks into
`[1, ℓ₀)`. -/
theorem rebuild_itemLvl_bounds {extLvl : ℕ → ℕ} (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card →
      1 ≤ extLvl r ∧ extLvl r < ℓ₀)
    (k : Fin len) :
    let P := canonicalSchedule h
    let lv := rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val
    1 ≤ lv ∧ lv ≤ P.depth := by
  intro P lv
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  dsimp only [lv, rebuildItemLvl]
  rcases rbs_classify h1 hxk_img hp1 k with
      ⟨_, _, _, _, _, _, _, hl, _⟩ | ⟨_, h2j, _, hlt, _, _, _, _, _, _, _, _, _, hl, _⟩ |
      ⟨_, _, _, _, hl, _⟩ | ⟨h2, _, hrk, _, hl, hs⟩
  · rw [hl, ite_eq_left le_rfl]
    exact ⟨h1d, le_rfl⟩
  · rw [hl, ite_eq_left hlt.le]
    exact ⟨Nat.one_le_of_lt h2j, hlt.le⟩
  · rw [hl, ite_eq_left h1d]
    exact ⟨le_rfl, h1d⟩
  · rw [hl, ite_eq_right (Nat.not_succ_le_self _), hs]
    obtain ⟨ha, hb⟩ := hext h2 _ hrk
    exact ⟨ha, hb.le.trans hℓ₀⟩

/-- In-subtree characterization of `rebuildItemLvl` for `ℓ₀ ≤ j ≤ P.depth`: equality matches
`slotCodeLevel`, and strict inequality matches membership in `canonUnplacedDown`. -/
theorem rebuild_itemLvl_sub {extLvl : ℕ → ℕ} (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card → extLvl r < ℓ₀)
    (k : Fin len) :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w 0
    let lv := rebuildItemLvl P ℓ₀ buf s_p1.mem extLvl k.val
    (∀ j, ℓ₀ ≤ j → j ≤ P.depth →
      (lv = j ↔ slotCodeLevel (P.idBits ℓ₀ / 4) (readItemTuple buf s_p1.mem k.val).f1 = j)) ∧
    (∀ j (h2j : 2 ≤ j), ℓ₀ ≤ j → j ≤ P.depth →
      (lv < j ↔ k ∈ rebuildUext g xk h2j)) := by
  intro P buf lv
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hanti {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ P.depth) :=
    canonUnplacedDown_antitone P g xk hle hr₂
  rcases rbs_classify h1 hxk_img hp1 k with
      ⟨h0, _, _, _, _, _, _, hl, _⟩ |
      ⟨m, _, _, hltm, _, _, ha, hb, _, _, _, _, _, hl, _⟩ |
      ⟨_, hk1, _, _, hl, _⟩ | ⟨h2, hke, hrk, _, hl, hs⟩
  · have hlv : lv = P.depth := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_left le_rfl]
    refine ⟨fun _ _ _ => by rw [hlv, hl], fun j _ _ hjd => ?_⟩
    rw [hlv]
    exact ⟨fun hlt => (Nat.not_lt.mpr hjd hlt).elim,
      fun hk => (h0 (hanti (by omega : 1 ≤ P.depth - j + 1) _ hk)).elim⟩
  · have hlv : lv = m := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_left hltm.le]
    refine ⟨fun _ _ _ => by rw [hlv, hl], fun j _ _ hjd => ?_⟩
    rw [hlv]
    exact ⟨fun hmj => hanti (by omega : P.depth - j + 1 ≤ P.depth - m) _ ha,
      fun hk => by_contra fun hnm =>
        hb (hanti (by omega : P.depth - m + 1 ≤ P.depth - j + 1) _ hk)⟩
  · have hlv : lv = 1 := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_left h1d]
    refine ⟨fun _ _ _ => by rw [hlv, hl], fun j h2j _ hjd => ?_⟩
    rw [hlv]
    exact ⟨fun _ => hanti (by omega : P.depth - j + 1 ≤ P.depth - 1) _ hk1, fun _ => h2j⟩
  · let Uext := rebuildUext g xk h2
    have hlv : lv = extLvl (Uext.orderedRank k) := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_right (Nat.not_succ_le_self _), hs]
    have hlt0 := hext h2 _ hrk
    refine ⟨fun j h0j hjd => ?_, fun j _ h0j _ => ?_⟩
    · rw [hlv, hl]
      exact ⟨fun he => absurd he (Nat.ne_of_lt (hlt0.trans_le h0j)),
        fun he => absurd he (Nat.ne_of_gt (Nat.lt_succ_of_le hjd))⟩
    · rw [hlv]
      exact ⟨fun _ => hanti (by omega : P.depth - j + 1 ≤ P.depth - ℓ₀ + 1) _ hke,
        fun _ => hlt0.trans_le h0j⟩

/-- Strict-ancestor characterization of `rebuildItemLvl` at `2 ≤ ℓ₀ ≤ depth` for `j < ℓ₀`. -/
theorem rebuild_itemLvl_anc {j : ℕ} {extLvl : ℕ → ℕ} (h2 : 2 ≤ ℓ₀) (hj : j < ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (k : Fin len) :
    let P := canonicalSchedule h
    let Uext := rebuildUext g xk h2
    let lv := rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val
    (lv = j ↔ k ∈ Uext ∧ extLvl (Uext.orderedRank k) = j) ∧
    (lv < j ↔ k ∈ Uext ∧ extLvl (Uext.orderedRank k) < j) := by
  intro P Uext lv
  have hℓ₀' : ℓ₀ ≤ P.depth := hℓ₀
  have hanti {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ P.depth) :=
    canonUnplacedDown_antitone P g xk hle hr₂
  rcases rbs_classify (Nat.one_le_of_lt h2) hxk_img hp1 k with
      ⟨h0, _, _, _, _, _, _, hl, _⟩ |
      ⟨m, _, h0m, hltm, _, _, _, hb, _, _, _, _, _, hl, _⟩ |
      ⟨hℓ1, _⟩ | ⟨_, hke, _, _, hl, hs⟩
  · have hlv : lv = P.depth := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_left le_rfl]
    have hne : k ∉ Uext := fun hk => h0 (hanti (by omega : 1 ≤ P.depth - ℓ₀ + 1) _ hk)
    rw [hlv]
    exact ⟨⟨fun h' => by omega, fun h' => (hne h'.1).elim⟩,
      ⟨fun h' => by omega, fun h' => (hne h'.1).elim⟩⟩
  · have hlv : lv = m := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_left hltm.le]
    have hne : k ∉ Uext := fun hk => hb (hanti (by omega : P.depth - m + 1 ≤ P.depth - ℓ₀ + 1) _ hk)
    rw [hlv]
    exact ⟨⟨fun h' => by omega, fun h' => (hne h'.1).elim⟩,
      ⟨fun h' => by omega, fun h' => (hne h'.1).elim⟩⟩
  · omega
  · have hlv : lv = extLvl (Uext.orderedRank k) := by
      dsimp only [lv, rebuildItemLvl]
      rw [hl, ite_eq_right (Nat.not_succ_le_self _), hs]
    rw [hlv]
    exact ⟨⟨fun h' => ⟨hke, h'⟩, And.right⟩, ⟨fun h' => ⟨hke, h'⟩, And.right⟩⟩

/-! ## Section 2: Relocated Low Bits and `Pass3SubCtx` Construction -/

/-- Relocated low-`valLowBitsOf h` readback predicate at Stage-3 entry (vacuous at `opMode = 0`). -/
@[expose] def RebuildItemLow (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ len opMode : ℕ) (rawVals : ℕ → ℕ → ℕ) (valOf : Fin len → Fin V)
    (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let qB := P.idBits ℓ₀ / 4
  let lv := valLowBitsOf h
  ∀ i : Fin len, opMode ≠ 0 →
    let it := readItemTuple (canonicalItemBuf h w 0) mem i.val
    let lc := slotCodeLevel qB it.f1
    let sc := slotCodeSlot qB it.f1
    (lc = 1 → rawVals u₁ sc % 2 ^ lv = (valOf i).val % 2 ^ lv) ∧
    (2 ≤ lc → lc < P.depth →
      let ie := nodeInnerTableEnv h w tl.mm.streamBase lc it.f3
      readBitsAt tl.mm.streamBase
        (ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits) lv w mem =
        (valOf i).val % 2 ^ lv) ∧
    (lc = P.depth →
      readBitsAt tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits it.f3 + sc * tl.sp.memBits) lv w mem =
        (valOf i).val % 2 ^ lv)

/-- Derive `RebuildItemLow` at `m₂` from `Pass1Post` and Pass-2 relocated slot readbacks. -/
theorem rebuild_item_low_of_pass2 {u₁ opMode : ℕ} {valOf : Fin len → Fin V}
    {rawVals : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ} (h1 : 1 ≤ ℓ₀)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (hdesc₁ : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.descBaseOff
      (canonicalTreeLayout h w 0).dfs.descFieldBits w (canonicalSchedule h).cap m₁)
    (hit₂ : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) m₂ i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hraw_low : ∀ s, rawVals u₁ s % 2 ^ valLowBitsOf h =
      readBitsAt (canonicalTreeLayout h w 0).fe.streamBase
        (decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w 0).fe) u₁ s m₁)
        (valLowBitsOf h) w m₂)
    (hrel : ∀ i : Fin len,
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁
          (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1)
        (valLowBitsOf h) w m₂ = (valOf i).val % 2 ^ valLowBitsOf h) :
    RebuildItemLow h w ℓ₀ u₁ len opMode rawVals valOf m₂ := by
  intro i _
  dsimp only
  have hd2 : 2 ≤ (canonicalSchedule h).depth := (canonicalSchedule h).two_le_depth
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hri := hrel i
  rw [hit₂ i.val i.isLt]
  rcases rbs_classify h1 hxk_img hp1 i with
      ⟨_, _, _, _, hr, hbr, heq, hl, hs⟩ |
      ⟨j, h2j, h0j, hlt, _, _, _, _, _, hr, hbr, hsl, heq, hl, hs⟩ |
      ⟨hℓ1, _, hrk, heq, hl, hs⟩ | ⟨_, _, _, _, hl, _⟩
  · refine ⟨fun h' => absurd (hl.symm.trans h') (Nat.ne_of_gt hd2),
      fun _ h' => absurd (lt_of_eq_of_lt hl.symm h') (Nat.lt_irrefl _), fun _ => ?_⟩
    rw [hs, heq]
    rw [heq] at hri
    dsimp only [pass1CoordTuple] at hri ⊢
    rw [decodeSlotOff_leaf_eq m₁ (hr.trans (hp.subtreeCount_lt _ hℓ₀ le_rfl))
      ((Fin.isLt _).trans hp.leafN_lt), hbr, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc] at hri
    exact hri
  · refine ⟨fun h' => absurd (hl.symm.trans h') (Nat.ne_of_gt h2j), fun _ _ => ?_,
      fun h' => absurd (hl.symm.trans h') (Nat.ne_of_lt hlt)⟩
    rw [hl, hs, heq]
    rw [heq] at hri
    dsimp only [pass1CoordTuple] at hri ⊢
    rw [harvest_decodeSlotOff_inner_eq hdesc₁ h2j hlt
      (hr.trans (hp.subtreeCount_lt j h0j hlt.le)) (hsl.trans (hp.tableCap_lt j h0j hlt)),
      hbr] at hri
    exact hri
  · subst hℓ1
    refine ⟨fun _ => ?_, fun h' _ => absurd (h'.trans_eq hl) (by decide),
      fun h' => absurd (hl.symm.trans h') (Nat.ne_of_lt hd2)⟩
    rw [hs, hraw_low]
    rw [heq] at hri
    dsimp only [pass1CoordTuple] at hri
    rwa [harvest_decodeSlotOff_root_eq m₁
      ((hrk.trans_le hp1.rootCnt_le_cap).trans (hp.tableCap_lt 1 le_rfl hd2))] at hri
  · exact ⟨fun h' => absurd (hl.symm.trans h') (Nat.ne_of_gt (Nat.lt_succ_of_lt hd2)),
      fun _ h' => absurd (lt_of_eq_of_lt hl.symm h') (Nat.not_lt.mpr (Nat.le_succ _)),
      fun h' => absurd (hl.symm.trans h') (Nat.ne_of_gt (Nat.lt_succ_self _))⟩

/-- Derive external-item `root_low` and `inner_low` readbacks at `m₂` from `Pass1Post.ext_items`
and Pass-2 relocated slot readbacks (`2 ≤ ℓ₀ ≤ depth`). -/
theorem rebuild_ext_low_of_pass2 {u₁ : ℕ} {valOf : Fin len → Fin V}
    {rawVals : ℕ → ℕ → ℕ} {m₁ m₂ : ℕ → ℕ} (h2 : 2 ≤ ℓ₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1)
    (hdesc₁ : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.descBaseOff
      (canonicalTreeLayout h w 0).dfs.descFieldBits w (canonicalSchedule h).cap m₁)
    (hraw_low : ∀ s, rawVals u₁ s % 2 ^ valLowBitsOf h =
      readBitsAt (canonicalTreeLayout h w 0).fe.streamBase
        (decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w 0).fe) u₁ s m₁)
        (valLowBitsOf h) w m₂)
    (hrel : ∀ i : Fin len,
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁
          (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f1)
        (valLowBitsOf h) w m₂ = (valOf i).val % 2 ^ valLowBitsOf h) :
    let P := canonicalSchedule h
    let Uext := rebuildUext g xk h2
    ∀ i ∈ Uext,
      let e := readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m₁ (Uext.orderedRank i)
      (e.jExt = 1 → rawVals u₁ e.sExt % 2 ^ valLowBitsOf h = (valOf i).val % 2 ^ valLowBitsOf h) ∧
      (2 ≤ e.jExt → ∀ hlt : e.jExt < ℓ₀,
        let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase e.jExt
          (P.ancestorAt hlt.le u₀).val
        readBitsAt ie.streamBase
          (ie.payloadBitOff + e.sExt * (ie.quotBits + ie.valBits) + ie.quotBits)
          (valLowBitsOf h) w m₂ = (valOf i).val % 2 ^ valLowBitsOf h) := by
  intro _ _ i hi
  have hp := canonical_slotCode_parts_lt_shiftBits h (Nat.one_le_of_lt h2) hℓ₀
  obtain ⟨_, hwc, hext⟩ := hp1.ext_items h2
  have hrq := ((orderedRank_lt_card hi).trans_le
    (hwc.trans (Nat.le_add_right _ 2))).trans hp.extBound_lt
  obtain ⟨hd1, hd2⟩ := decodeSlotOff_canonical_ext (w := w) (base := 0)
    (ℓ₀ := ℓ₀) (rootU1 := u₁) (u₀ := u₀.val) (mem := m₁) h hrq
  have hri := hrel i
  rw [hext i hi] at hri
  dsimp only [pass1CoordTuple] at hri
  refine ⟨fun hj1 => ?_, fun hj2 hlt => ?_⟩
  · rw [hraw_low]
    rwa [hd1 hj1.le] at hri
  · have hle' : readExtSlotLvl (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁
        ((rebuildUext g xk h2).orderedRank i) ≤ ℓ₀ := hlt.le
    rwa [hd2 hj2 (hlt.le.trans hℓ₀) hdesc₁, Nat.shiftRight_eq_div_pow,
      ← (canonicalSchedule h).ancestorAt_val hle' u₀] at hri

private theorem rbs_item_inj (h1 : 1 ≤ ℓ₀)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hroot_inj : ℓ₀ = 1 →
      Set.InjOn (g.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
        (g.activeAt S ℓ₀ hℓ₀ u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode highVal s₀ c1 s_p1) :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    let buf := canonicalItemBuf h w 0
    (∀ i j : Fin len,
      slotCodeLevel qB (readItemTuple buf s_p1.mem i.val).f1 = 1 →
      slotCodeLevel qB (readItemTuple buf s_p1.mem j.val).f1 = 1 →
      (slotCodeSlot qB (readItemTuple buf s_p1.mem i.val).f1 =
          slotCodeSlot qB (readItemTuple buf s_p1.mem j.val).f1 ∨
        (readItemTuple buf s_p1.mem i.val).f0 = (readItemTuple buf s_p1.mem j.val).f0) → i = j) ∧
    (∀ i j : Fin len,
      let ii := readItemTuple buf s_p1.mem i.val
      let ij := readItemTuple buf s_p1.mem j.val
      2 ≤ slotCodeLevel qB ii.f1 → slotCodeLevel qB ii.f1 < P.depth →
      slotCodeLevel qB ii.f1 = slotCodeLevel qB ij.f1 → ii.f3 = ij.f3 →
      (slotCodeSlot qB ii.f1 = slotCodeSlot qB ij.f1 ∨ ii.f0 = ij.f0) → i = j) ∧
    (∀ i j : Fin len,
      let ii := readItemTuple buf s_p1.mem i.val
      let ij := readItemTuple buf s_p1.mem j.val
      slotCodeLevel qB ii.f1 = P.depth → slotCodeLevel qB ij.f1 = P.depth →
      ii.f3 = ij.f3 → ii.f0 = ij.f0 → i = j) := by
  intro P _ _
  have hact (k : Fin len) : xk k ∈ g.activeAt S ℓ₀ hℓ₀ u₀ := by
    rw [← hxk_img]
    exact Finset.mem_image_of_mem xk (Finset.mem_univ k)
  refine ⟨fun i j hi hj hor => ?_, fun i j h2 hlt hle hf3 hor => ?_,
    fun i j hi hj hf3 hf0 => ?_⟩
  · obtain ⟨hℓ1, hki, hsi, _, ei0, _⟩ := rebuild_lc1_info h1 hxk_img hp1 i hi
    obtain ⟨_, hkj, hsj, _, ej0, _⟩ := rebuild_lc1_info h1 hxk_img hp1 j hj
    exact hor.elim
      (fun hsc => (Finset.orderedRank_strictMonoOn _).injOn hki hkj
        (hsi.symm.trans (hsc.trans hsj)))
      (fun hf0 => hxk_inj (hroot_inj hℓ1 (hact i) (hact j)
        (Fin.ext (ei0.symm.trans (hf0.trans ej0)))))
  · obtain ⟨r₁, sl₁, h0m, _, _, hbr₁, heqi, hsi⟩ :=
      rbs_lc_inner_info h1 hxk_img hp1 h2 hlt i rfl
    obtain ⟨r₂, sl₂, _, _, _, hbr₂, heqj, hsj⟩ :=
      rbs_lc_inner_info h1 hxk_img hp1 h2 hlt j hle.symm
    have hn : (g.nodeAt _ hlt.le (xk i)).val = (g.nodeAt _ hlt.le (xk j)).val :=
      (congrArg ItemTuple.f3 heqi).symm.trans (hf3.trans (congrArg ItemTuple.f3 heqj))
    rcases hor with hsc | hf0
    · have hr : r₁ = r₂ := Nat.add_left_cancel (hbr₁.trans (hn.trans hbr₂.symm))
      have hsl : sl₁ = sl₂ := hsi.symm.trans (hsc.trans hsj)
      refine hp1.code_inj ((congrArg ItemTuple.f1 heqi).trans
        (Eq.trans ?_ (congrArg ItemTuple.f1 heqj).symm))
      dsimp only [pass1CoordTuple]
      rw [hr, hsl]
    · exact hload.fiber_id_inj hxk_inj hxk_img h0m h2 hlt.le (Fin.ext hn)
        (Fin.ext ((congrArg ItemTuple.f0 heqi).symm.trans (hf0.trans (congrArg ItemTuple.f0 heqj))))
  · obtain ⟨ei0, ei3⟩ := rbs_lc_leaf_info h1 hxk_img hp1 i hi
    obtain ⟨ej0, ej3⟩ := rbs_lc_leaf_info h1 hxk_img hp1 j hj
    exact hload.fiber_id_inj hxk_inj hxk_img hℓ₀ P.two_le_depth le_rfl
      (Fin.ext (ei3.symm.trans (hf3.trans ej3))) (Fin.ext (ei0.symm.trans (hf0.trans ej0)))

private theorem rbs_mk_p3sub_place {opMode : ℕ} {valOf : Fin len → Fin V} {mem : ℕ → ℕ}
    (h1 : 1 ≤ ℓ₀) (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf k).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hit : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hzero : opMode = 0 → ∀ i : Fin len, (valOf i).val % 2 ^ valLowBitsOf h = 0)
    (i : Fin len) :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    let it := readItemTuple (canonicalItemBuf h w 0) mem i.val
    let lc := slotCodeLevel qB it.f1
    let sc := slotCodeSlot qB it.f1
    ((lc = 1 ∧ ℓ₀ = 1 ∧ sc < c1) ∨
      (2 ≤ lc ∧ lc < P.depth ∧ sc < P.tableCap lc ∧
        ∃ hv : it.f3 < P.numNodes lc, P.InSubtree ℓ₀ u₀ lc ⟨it.f3, hv⟩) ∨
      (lc = P.depth ∧
        ∃ (hv : it.f3 < P.numNodes P.depth) (hk : it.f0 < leafU P)
          (hcard : (rebuildLeafSet g xk ⟨it.f3, hv⟩).card = leafN P)
          (hmem : (⟨it.f0, hk⟩ : Fin (leafU P)) ∈ rebuildLeafSet g xk ⟨it.f3, hv⟩),
          P.InSubtree ℓ₀ u₀ P.depth ⟨it.f3, hv⟩ ∧
          sc = (DynamicMatching.matching scheme (rebuildLeafSet g xk ⟨it.f3, hv⟩) hcard.le
            ⟨⟨it.f0, hk⟩, hmem⟩).val) ∨
      lc = P.depth + 1) ∧
    (lc ≤ P.depth → it.f0 < 2 ^ P.idBits lc ∧ it.f2 < P.quotUniv lc ∧
      it.f5 = (valOf i).val >>> valLowBitsOf h ∧
      (opMode = 0 → (valOf i).val % 2 ^ valLowBitsOf h = 0)) := by
  dsimp only
  rw [hit i.val i.isLt]
  rcases rbs_classify h1 hxk_img hp1 i with ⟨_, hcard, hmem, hin, _, _, heq, hl, hs⟩ |
      ⟨_, h2j, _, hlt, _, _, _, _, hin, _, _, hsl, heq, hl, hs⟩ |
      ⟨hℓ1, _, hrk, heq, hl, hs⟩ | ⟨_, _, _, _, hl, _⟩
  · refine ⟨Or.inr (Or.inr (Or.inl ⟨hl, ?_⟩)), fun _ => ?_⟩
    · rw [hs, heq]
      exact ⟨Fin.isLt _, Fin.isLt _, hcard, hmem, hin, rfl⟩
    · rw [hl, heq]
      exact ⟨Fin.isLt _, Fin.isLt _, rfl, fun h0 => hzero h0 i⟩
  · refine ⟨Or.inr (Or.inl ?_), fun _ => ?_⟩
    · rw [hl, hs, heq]
      exact ⟨h2j, hlt, hsl, Fin.isLt _, hin⟩
    · rw [hl, heq]
      exact ⟨Fin.isLt _, Fin.isLt _, rfl, fun h0 => hzero h0 i⟩
  · refine ⟨Or.inl ⟨hl, hℓ1, lt_of_eq_of_lt hs hrk⟩, fun _ => ?_⟩
    rw [hl, heq]
    exact ⟨Fin.isLt _, Fin.isLt _, rfl, fun h0 => hzero h0 i⟩
  · exact ⟨Or.inr (Or.inr (Or.inr hl)),
      fun hle => (Nat.not_succ_le_self _ (hl.symm.le.trans hle)).elim⟩

/-- Assemble `Pass3SubCtx` at the post-`pass3InitSub` state `s_i` from `Pass1Post`,
`Pass3InitSubPost`, and `RebuildItemLow`. -/
theorem rebuild_mk_p3sub_ctx {u₁ opMode : ℕ} {valOf : Fin len → Fin V}
    {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ} {s₂ s_i : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hu₁ : ℓ₀ = 1 → u₁ < (canonicalSchedule h).numNodes 1)
    (hfr : 0 + totalSpaceWords h w ≤ s_i.frontier)
    (hrdy : SeedsAndDescReady h w 0 g s_i.mem)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w 0).mm
      (leafX (canonicalSchedule h)) scheme s_i.mem)
    (hpool : RootPoolRep (2 ^ (canonicalTreeLayout h w 0).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts rawVals s_i.mem)
    (hc1_le : ℓ₀ = 1 → c1 ≤ cnts u₁)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hroot_inj : ℓ₀ = 1 →
      Set.InjOn (g.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))
        (g.activeAt S ℓ₀ hℓ₀ u₀))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf k).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hinit : Pass3InitSubPost h w 0 ℓ₀ u₀ s₂ s_i)
    (hit : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hsub : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w s_i.mem =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w s_p1.mem)
    (hzero : opMode = 0 → ∀ i : Fin len, (valOf i).val % 2 ^ valLowBitsOf h = 0)
    (hlow : RebuildItemLow h w ℓ₀ u₁ len opMode rawVals valOf s_i.mem) :
    Pass3SubCtx h w 0 ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf
      (rebuildLeafSet g xk) s_i := by
  let P := canonicalSchedule h
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  obtain ⟨hri, hii, hli⟩ := rbs_item_inj h1 hload hroot_inj hxk_inj hxk_img hp1
  have hpf := rbs_mk_p3sub_place h1 hxk_img hp1 hit hzero
  refine ⟨hU, hV, hfr, hinit.wf, h1, hℓ₀, hu₁,
    (hload.len_le_nHigh hxk_inj hxk_img h1).trans (nHigh_le_workMax P h1 hℓ₀),
    hrdy.descRep, hmm, hpool, hc1_le, hinit.inner_empty,
    fun v hin => ?_, fun i => (hpf i).1, fun i => (hpf i).2, hlow,
    fun i j a b c => ?_, fun i j a b c d e => ?_, fun i j a b c d => ?_,
    fun v hin x hx => ?_, fun hℓ1 s hs => ?_⟩
  · obtain ⟨_, _, hcard, hse, _⟩ := rbs_leaf_done_at hp1.leaf_rep v hin
    exact ⟨hcard, hinit.leaf_spill_zero v hin, (hsub v).trans hse⟩
  · rw [hit i.val i.isLt] at a c
    rw [hit j.val j.isLt] at b c
    exact hri i j a b c
  · rw [hit i.val i.isLt] at a b c d e
    rw [hit j.val j.isLt] at c d e
    exact hii i j a b c d e
  · rw [hit i.val i.isLt] at a c d
    rw [hit j.val j.isLt] at b c d
    exact hli i j a b c d
  · obtain ⟨hr, _, hcard, _, hlk⟩ := rbs_leaf_done_at hp1.leaf_rep v hin
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hkv, _⟩ := Finset.mem_filter.mp hk
    have htk := (hit k.val k.isLt).trans (hlk k hk)
    let idOf : Fin len → Fin (leafU P) :=
      fun i => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)
    let b := DynamicMatching.matching scheme (rebuildLeafSet g xk v) hcard.le
      ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩
    obtain ⟨_, _, hl⟩ := slotCode_packSlotCode (ℓ := P.depth)
      (hr.trans (hp.subtreeCount_lt P.depth hℓ₀ le_rfl)) (b.isLt.trans hp.leafN_lt)
    exact ⟨k, (congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) htk).trans hl,
      (congrArg ItemTuple.f3 htk).trans hkv,
      (congrArg ItemTuple.f0 htk).trans (congrArg Fin.val hkx)⟩
  · subst hℓ1
    obtain ⟨i, hl, hsc⟩ := rebuild_root_slot_surj hp1 hs
    have hti := hit i.val i.isLt
    exact ⟨i, (congrArg (fun t => slotCodeLevel (P.idBits 1 / 4) t.f1) hti).trans hl,
      (congrArg (fun t => slotCodeSlot (P.idBits 1 / 4) t.f1) hti).trans hsc⟩

end Classify

/-! ## Section 3: Stage-3 Footprint Framing and Subtree Node Assembly -/

section SubFrame

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- At `2 ≤ ℓ₀`, `pass3SubFp` is empty outside `{.innerMeta, .sub3, .leafSpill, .valStore}` and
disjoint from every `nodeSpanWith` slot at any level `j < ℓ₀` (`2 ≤ j ≤ depth`). -/
theorem rebuild_subFp_ge2_empty (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} (h2₀ : 2 ≤ ℓ₀) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    (∀ {rg : CoreRegion},
      (rg ≠ .innerMeta ∧ rg ≠ .sub3 ∧ rg ≠ .leafSpill ∧ rg ≠ .valStore) →
      ∀ i, i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits rg) ∧
    (∀ {j : ℕ}, 2 ≤ j → j ≤ (canonicalSchedule h).depth → j < ℓ₀ →
      ∀ (v : Fin ((canonicalSchedule h).numNodes j)) (f : NodeSlot),
      ∀ i ∈ (nodeSpanWith h .seeds j v.val f).bits,
        i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits (nodeSpanWith h .seeds j v.val f).port) := by
  refine ⟨fun hne i hi => hi.elim (fun ⟨hℓ1, _⟩ => by omega)
      (fun ⟨m, _, _, x, _, hn⟩ => pass3SubNodeFp_port_empty h m x.val hne i hn),
    fun {j} h2j hjd hlt v f _ hi hF => ?_⟩
  rcases hF with ⟨hℓ1, _⟩ | ⟨m, h2m, hmd, x, ⟨h0m, _⟩, g, _, hp, hb⟩
  · omega
  · exact Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2j hjd h2m hmd
      v.isLt x.isLt (fun he => Nat.ne_of_lt (hlt.trans_le h0m) (Prod.mk.inj he).1)
      hp.symm) hi hb

private theorem rbs_subFp_disj_slot (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ j : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (h2j : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) (f : NodeSlot)
    (hf : f = .wait ∨ f = .sub3Seed ∨ f = .seed) :
    ∀ i ∈ (nodeSpanWith h .seeds j v.val f).bits,
      i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits (nodeSpanWith h .seeds j v.val f).port := by
  intro _ hi hF
  rcases hF with ⟨_, hr⟩ | ⟨m, h2m, hmd, x, _, g, hg, hp, hb⟩
  · exact pass3SubRootFp_disj_node h u₁ j v.val f hi hr
  · refine Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2j hjd h2m hmd
      v.isLt x.isLt (fun he => ?_) hp.symm) hi hb
    have hfg : f = g := (Prod.mk.inj (Prod.mk.inj he).2).2
    subst g
    rcases hf with rfl | rfl | rfl <;> rcases hg with hc | ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc

/-- `pass3SubFp` is disjoint from every level-1 root's `.hdr` span in `.rootMeta`. -/
theorem rebuild_subFp_disj_hdr (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ u : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hu : u < (canonicalSchedule h).numNodes 1) :
    ∀ i ∈ (rootSpanWith h .seeds u .hdr).bits, i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits .rootMeta := by
  intro i hi
  let fe0 := canonicalRootForestEnv h 0 0 0
  have hle : u * (2 * fe0.ptrBits) + 2 * fe0.ptrBits ≤ fe0.numRoots * (2 * fe0.ptrBits) :=
    mul_add_le_of_lt hu
  have heq : fe0.numRoots * (2 * fe0.ptrBits) = rootSlicesOff fe0 := by
    change fe0.numRoots * (2 * fe0.ptrBits) = 0 + 2 * fe0.numRoots * fe0.ptrBits
    rw [Nat.zero_add, ← Nat.mul_assoc, Nat.mul_comm fe0.numRoots 2]
  exact pass3SubFp_notMem_rootMeta_of_lt h u₀ (hi.2.trans_le (hle.trans_eq heq))

/-- Transport `RebuildItemLow` across `pass3InitSubFp`. -/
theorem rebuild_low_across_init {w ℓ₀ u₁ len opMode c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (hV : V ≤ 2 ^ w)
    (h1 : 1 ≤ ℓ₀) {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode : Fin len → ℕ} {valOf : Fin len → Fin V}
    {rawVals : ℕ → ℕ → ℕ} {s₀ s_p1 s₂ s_i : Memory.State}
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf k).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hmod : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 s₂.mem) (coreView h w 0 s_i.mem))
    (hit₂ : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s₂.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hlow : RebuildItemLow h w ℓ₀ u₁ len opMode rawVals valOf s₂.mem) :
    RebuildItemLow h w ℓ₀ u₁ len opMode rawVals valOf s_i.mem := by
  intro i hop
  have hlv_w : valLowBitsOf h ≤ w := valLowBitsOf_le_w h hV
  have hno : ∀ t, t ∉ (pass3InitSubFp h ℓ₀ u₀).bits .valStore :=
    pass3InitSubFp_port_empty h (rg := .valStore) (by decide)
  have hte : readItemTuple (canonicalItemBuf h w 0) s_i.mem i.val =
      readItemTuple (canonicalItemBuf h w 0) s₂.mem i.val :=
    (hit_i i.val i.isLt).trans (hit₂ i.val i.isLt).symm
  obtain ⟨hr, hin, hlf⟩ := hlow i hop
  have hpl := (rbs_mk_p3sub_place (opMode := opMode) h1 hxk_img hp1 hit₂
    (fun h0 => (hop h0).elim) i).1
  dsimp only
  rw [hte]
  refine ⟨hr, fun h2 hlt => ?_, fun hd => ?_⟩
  · rcases hpl with ⟨h', _⟩ | ⟨_, _, hsc, hv3, _⟩ | ⟨h', _⟩ | h'
    · omega
    · exact (rebuild_inner_low_of_mod h h2 hlt ⟨_, hv3⟩ hmod hlv_w
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
        ((Nat.add_le_add_left (valLowBitsOf_le h).1 _).trans (inner_slot_pay_le hsc))
        (fun _ _ _ _ => hno _)).trans (hin h2 hlt)
    · omega
    · omega
  · rcases hpl with ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨_, hv3, _, _, _, _, hsc⟩ | h'
    · have := (canonicalSchedule h).two_le_depth
      omega
    · omega
    · exact (rebuild_leaf_low_of_mod h ⟨_, hv3⟩ (lt_of_eq_of_lt hsc (Fin.isLt _)) hmod hlv_w
        (valLowBitsOf_le h).2 (fun _ _ => hno _)).trans (hlf hd)
    · omega

/-- Assembled inner and leaf nodes of `P.InSubtree ℓ₀ u₀` at final memory `mem`, parameterized by
the spliced storage-level map `sl` and external value map `valOf`. -/
structure RebuildSubNodes (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) : Prop where
  /-- Inner and leaf node families matching `g`'s seeds, store reps, semantics, and wait entries. -/
  nodes :
    let P := canonicalSchedule h
    let r := coreView h w 0 mem
    ∃ (inOf : ∀ j, 2 ≤ j → j < P.depth → Fin (P.numNodes j) → P.InnerNode j)
      (lfOf : Fin (P.numNodes P.depth) → P.LeafNode),
      (∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
        (inOf j h2 hlt v).seed = g.seed j hlt.le v) ∧
      (∀ v : Fin (P.numNodes P.depth),
        (lfOf v).leafMeta.seed = g.seed P.depth le_rfl v) ∧
      (∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
        P.InSubtree ℓ₀ u₀ j v →
        InnerNodeRep P w j (inOf j h2 hlt v) (fun f => (nodeSpanWith h .seeds j v.val f).get r) ∧
        NodeStoreSem g S sl valOf (Nat.one_le_of_lt h2) hlt.le v
          (inOf j h2 hlt v).table.tableMeta.dom (inOf j h2 hlt v).table.query ∧
        (inOf j h2 hlt v).table.tableMeta.dom.card = P.tableCap j ∧
        RebuildWaitSem g S sl h2 hlt.le v (inOf j h2 hlt v).wait ∧
        (inOf j h2 hlt v).wait.entries.map (fun p => (p.1.val, p.2.val)) =
          canonSubtreeWaitEntries P g S ℓ₀ hℓ₀ u₀ j v.val) ∧
      (∀ v : Fin (P.numNodes P.depth),
        P.InSubtree ℓ₀ u₀ P.depth v →
        LeafNodeRep P w scheme (lfOf v)
          (fun f => (nodeSpanWith h .seeds P.depth v.val f).get r) ∧
        NodeStoreSem g S sl valOf (Nat.one_le_of_lt P.two_le_depth) le_rfl v
          (lfOf v).dom ((lfOf v).query scheme) ∧
        RebuildWaitSem g S sl P.two_le_depth le_rfl v (lfOf v).leafMeta.wait ∧
        (lfOf v).leafMeta.wait.entries.map (fun p => (p.1.val, p.2.val)) =
          canonSubtreeWaitEntries P g S ℓ₀ hℓ₀ u₀ P.depth v.val)

/-- Extract node `(j, u)`'s primary `.seeds` span equality from `SeedsAndDescReady` at
`base = 0`. -/
theorem rebuild_seed_eq_of_ready {w j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    {g : (canonicalSchedule h).SeedAssignment} {mem : ℕ → ℕ}
    (hrdy : SeedsAndDescReady h w 0 g mem)
    (hj : j ≤ (canonicalSchedule h).depth) (u : Fin ((canonicalSchedule h).numNodes j)) :
    let P := canonicalSchedule h
    let p : BitSpan CoreRegion :=
      ⟨.seeds, (∑ k ∈ Finset.range j, levelSeedSliceBits P k) + u.val * P.nodeHashSeedBits j,
        P.nodeHashSeedBits j⟩
    g.seed j hj u = extractNodeSeed P j 0 0 P.cap w ((p.get (coreView h w 0 mem)).packWords w) := by
  intro _ _
  rw [seed_span_core_eq h hU (le_refl (0 + totalSpaceWords h w)) hj u.isLt mem]
  exact (congrArg (fun sa => sa.seed j hj u) hrdy.seeds_eq).symm

private theorem rbs_sub_seeds_keep {w ℓ₀ u₁ j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {g : (canonicalSchedule h).SeedAssignment} {s₂ s_i s_sub t : Memory.State}
    {F : StoreFootprint CoreRegion}
    (hrdy₂ : SeedsAndDescReady h w 0 g s₂.mem)
    (hinit : Pass3InitSubPost h w 0 ℓ₀ u₀ s₂ s_i)
    (hsub_mod : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁)
      (coreView h w 0 s_i.mem) (coreView h w 0 s_sub.mem))
    (hfin_mod : ModifiesStore F (coreView h w 0 s_sub.mem) (coreView h w 0 t.mem))
    (hfin_res : ∀ rg, rg ∉ F.resize)
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    (hfin_disj : ∀ (f : NodeSlot), ∀ i ∈ (nodeSpanWith h .seeds j v.val f).bits,
      i ∉ F.bits (nodeSpanWith h .seeds j v.val f).port) :
    let P := canonicalSchedule h
    g.seed j hjd v = extractNodeSeed P j 0 0 P.cap w
      (((nodeSpanWith h .seeds j v.val .seed).get (coreView h w 0 t.mem)).packWords w) ∧
    (3 ≤ j → g.seed j hjd v = extractNodeSeed P j 0 0 P.cap w
      (((nodeSpanWith h .seeds j v.val .sub3Seed).get (coreView h w 0 t.mem)).packWords w)) := by
  intro P
  refine ⟨?_, fun h3 => ?_⟩
  · have g1 := BitSpan.get_eq_of_disjoint (nodeSpanWith h .seeds j v.val .seed) hinit.modifies
      (Set.notMem_empty _)
      (Set.disjoint_left.mpr fun _ _ => pass3InitSubFp_port_empty h (rg := .seeds) (by decide) _)
    have g2 := BitSpan.get_eq_of_disjoint (nodeSpanWith h .seeds j v.val .seed) hsub_mod
      (Set.notMem_empty _) (Set.disjoint_left.mpr
        (rbs_subFp_disj_slot h u₀ h2 hjd v .seed (Or.inr (Or.inr rfl))))
    have g3 := BitSpan.get_eq_of_disjoint (nodeSpanWith h .seeds j v.val .seed) hfin_mod
      (hfin_res _) (Set.disjoint_left.mpr (hfin_disj .seed))
    rw [g3, g2, g1]
    exact rebuild_seed_eq_of_ready hU hrdy₂ hjd v
  · have hget := (BitSpan.get_eq_of_disjoint (nodeSpanWith h .seeds j v.val .sub3Seed)
      hfin_mod (hfin_res _) (Set.disjoint_left.mpr (hfin_disj .sub3Seed))).trans
      (BitSpan.get_eq_of_disjoint _ hsub_mod (Set.notMem_empty _)
        (Set.disjoint_left.mpr (rbs_subFp_disj_slot h u₀ h2 hjd v .sub3Seed (Or.inr (Or.inl rfl)))))
    have hs3_w : sub3TotalBits P (leafSubBitsOf P) ≤ w :=
      (canonical_sub3_width_bounds h hU (h3.trans hjd)).1
    have hns_w : P.nodeHashSeedBits j ≤ w :=
      (Nat.le_add_right _ _).trans ((sub3_node_bounds P h3 hjd v).1.trans hs3_w)
    rw [hget, (sub3_node_core_eq h (le_refl (0 + totalSpaceWords h w)) hs3_w h3 hjd v s_i.mem).1]
    have hcon := extractNodeSeed_congr_of_slice (P := P) (ℓ := j) (n_clmul := P.cap)
      (relOff := 0) hns_w (Nat.zero_add _).le (hinit.sub3_seed_eq j h3 hjd v hin)
    rw [Nat.add_zero, Nat.add_zero] at hcon
    exact (congrArg (fun sa => sa.seed j hjd v) hrdy₂.seeds_eq).symm.trans hcon.symm

section Assemble

variable {w ℓ₀ len c1 : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc : Fin len → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {s₀ s_p1 : Memory.State} {extLvl : ℕ → ℕ} {slBase : Fin (canonicalSchedule h).paddedUniv → ℕ}

private theorem rbs_wait_at {j : ℕ} {xk₀ : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oc₀ hv₀ hv : Fin len → ℕ} {m' : ℕ → ℕ} (h1 : 1 ≤ ℓ₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hsp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk₀ oc₀ hv₀ s₀ c1 s_p1)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc hv s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card →
      1 ≤ extLvl r ∧ extLvl r < ℓ₀)
    (h2j : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    (hkeep : ∀ wl, WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s_p1.mem →
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl m') :
    let P := canonicalSchedule h
    let sl := Function.extend xk
      (fun k => rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val) slBase
    ∃ wl : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j),
      WaitingListRep
        ⟨w, 0, 0, P.waitCap j, Nat.clog 2 (P.waitCap j + 1), P.idBits j, P.idBits (j - 1)⟩ wl
        (((nodeSpanWith h .seeds j v.val .wait).get (coreView h w 0 m')).packWords w) ∧
      RebuildWaitSem g S sl h2j hjd v wl ∧
      wl.entries.map (fun p => (p.1.val, p.2.val)) =
        canonSubtreeWaitEntries P g S ℓ₀ hℓ₀ u₀ j v.val := by
  intro P sl
  obtain ⟨h0j, hlo, hhi⟩ := (inSubtree_iff_range P u₀ v).mp hin
  let r := v.val - subtreeBase P ℓ₀ u₀.val j
  have hr : r < subtreeCount P ℓ₀ j := by omega
  have hbr : subtreeBase P ℓ₀ u₀.val j + r = v.val := Nat.add_sub_of_le hlo
  obtain ⟨wl, hwr, hwi⟩ := hp1.wait_rep j h2j h0j hjd r hr
  dsimp only at hwi
  rw [hbr] at hwr hwi
  have hsl_k (k : Fin len) :
      sl (xk k) = rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val :=
    hxk_inj.extend_apply _ _ k
  have hext' (h2 : 2 ≤ ℓ₀) (r : ℕ) (hr : r < (rebuildUext g xk h2).card) := (hext h2 r hr).2
  refine ⟨wl, (waitRep_core_iff h h2j hjd v (le_refl _) wl m').mp (hkeep wl hwr),
    ⟨?_, fun x hx hsl => ?_⟩, ?_⟩
  · rw [hwi.dom_eq]
    refine Finset.ext fun id => ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨k, hkf, hid⟩ := Finset.mem_image.mp hm
      obtain ⟨hkU, hkv⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hkf).1
      obtain ⟨hkS, _, _⟩ := xk_nodeAt_inSubtree hxk_img h0j hjd k
      refine Finset.mem_image.mpr ⟨xk k, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hkS, Fin.ext hkv⟩, ?_⟩, hid⟩
      rw [hsl_k k]
      exact ((rebuild_itemLvl_sub h1 hxk_img hp1 hext' k).2 j h2j h0j hjd).mpr hkU
    · obtain ⟨x, hxf, hid⟩ := Finset.mem_image.mp hm
      obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
      obtain ⟨k, rfl⟩ := rbs_find_xk hxk_img h0j hjd hin hx
      rw [hsl_k k] at hsl
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨((rebuild_itemLvl_sub h1 hxk_img hp1 hext' k).2 j h2j h0j hjd).mp hsl,
          congrArg Fin.val (mem_activeAt_iff.mp hx).2⟩, k.isLt⟩, hid⟩
  · obtain ⟨k, rfl⟩ := rbs_find_xk hxk_img h0j hjd hin hx
    rw [hsl_k k] at hsl
    exact hwi.lookup_eq k (Finset.mem_filter.mpr
      ⟨((rebuild_itemLvl_sub h1 hxk_img hp1 hext' k).2 j h2j h0j hjd).mp hsl,
        congrArg Fin.val (mem_activeAt_iff.mp hx).2⟩) k.isLt
  · have hwe := hsp.wait_entries j h2j hjd v
    dsimp only [extractWaitEntries] at hwe
    rw [ite_eq_left (And.intro h2j (And.intro hjd v.isLt)), ite_eq_left hin,
      extractWaitList_of_rep hwr] at hwe
    exact hwe

private theorem rbs_inner_card {j : ℕ} {hv : Fin len → ℕ} (h1 : 1 ≤ ℓ₀)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc hv s₀ c1 s_p1)
    (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    {dom : Finset (Fin (2 ^ (canonicalSchedule h).idBits j))}
    (hdom : ∀ id, id ∈ dom ↔ ∃ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
      slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1 = j ∧
        it.f3 = v.val ∧ it.f0 = id.val) :
    dom.card = (canonicalSchedule h).tableCap j := by
  let P := canonicalSchedule h
  have h0j : ℓ₀ ≤ j := hin.1
  let F := (canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)).filter fun i =>
    g.nodeAt j hlt.le (xk i) = v ∧ i ∉ rebuildUext g xk h2j
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hdeq : dom = F.image (fun i => g.idAt j (Nat.one_le_of_lt h2j) hlt.le (xk i)) := by
    ext id
    rw [hdom, Finset.mem_image]
    refine ⟨fun ⟨i, hlc, hf3, hf0⟩ => ?_, fun ⟨i, hiF, hid⟩ => ?_⟩
    · obtain ⟨_, _, _, ha, hb, _, heq, _⟩ := rbs_lc_inner_info h1 hxk_img hp1 h2j hlt i hlc
      exact ⟨i, Finset.mem_filter.mpr
        ⟨ha, Fin.ext ((congrArg ItemTuple.f3 heq).symm.trans hf3), hb⟩,
        Fin.ext ((congrArg ItemTuple.f0 heq).symm.trans hf0)⟩
    · obtain ⟨ha, hnv, hb⟩ := Finset.mem_filter.mp hiF
      obtain ⟨hr, hsl, heq⟩ := (hp1.inner_rep j h2j h0j hlt).2 i ha hb
      obtain ⟨_, _, hl⟩ := slotCode_packSlotCode (ℓ := j)
        (hr.trans (hp.subtreeCount_lt j h0j hlt.le)) (hsl.trans (hp.tableCap_lt j h0j hlt))
      exact ⟨i, (congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) heq).trans hl,
        (congrArg ItemTuple.f3 heq).trans (congrArg Fin.val hnv),
        (congrArg ItemTuple.f0 heq).trans (congrArg Fin.val hid)⟩
  rw [hdeq, Finset.card_image_of_injOn]
  · exact (hp1.inner_rep j h2j h0j hlt).1 v hin
  · intro a ha b hb hab
    obtain ⟨_, hva, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hvb, _⟩ := Finset.mem_filter.mp hb
    exact hload.fiber_id_inj hxk_inj hxk_img h0j h2j hlt.le (hva.trans hvb.symm) hab

private theorem rbs_inner_sem {j : ℕ} (h1 : 1 ≤ ℓ₀)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card →
      1 ≤ extLvl r ∧ extLvl r < ℓ₀)
    (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    {tbl : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
    (hdom : ∀ id : Fin (2 ^ (canonicalSchedule h).idBits j), id ∈ tbl.tableMeta.dom ↔
      ∃ i : Fin len,
        let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
        slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1 = j ∧
          it.f3 = v.val ∧ it.f0 = id.val)
    (hqry : ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
      slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1 = j → it.f3 = v.val →
      ∀ hk : it.f0 < 2 ^ (canonicalSchedule h).idBits j,
        (tbl.query ⟨it.f0, hk⟩).map (fun qv => (qv.1.val, qv.2.val)) =
          some (it.f2, (valOf (xk i)).val)) :
    let P := canonicalSchedule h
    let sl := Function.extend xk
      (fun k => rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val) slBase
    NodeStoreSem g S sl valOf (Nat.one_le_of_lt h2j) hlt.le v tbl.tableMeta.dom tbl.query ∧
    tbl.tableMeta.dom.card = P.tableCap j := by
  intro P sl
  have h0j : ℓ₀ ≤ j := hin.1
  have h1j : 1 ≤ j := Nat.one_le_of_lt h2j
  have hsl_k (k : Fin len) :
      sl (xk k) = rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val :=
    hxk_inj.extend_apply _ _ k
  have hext' (h2 : 2 ≤ ℓ₀) (r : ℕ) (hr : r < (rebuildUext g xk h2).card) := (hext h2 r hr).2
  refine ⟨⟨?_, fun x hx hsl => ?_⟩,
    rbs_inner_card h1 hload hxk_inj hxk_img hp1 h2j hlt v hin hdom⟩
  · ext id
    rw [hdom, Finset.mem_image]
    refine ⟨fun ⟨i, hlc, hf3, hf0⟩ => ?_, fun ⟨x, hxf, hid⟩ => ?_⟩
    · obtain ⟨_, _, _, _, _, _, heq, _⟩ := rbs_lc_inner_info h1 hxk_img hp1 h2j hlt i hlc
      obtain ⟨hiS, _, _⟩ := xk_nodeAt_inSubtree hxk_img h0j hlt.le i
      refine ⟨xk i, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hiS, Fin.ext ((congrArg ItemTuple.f3 heq).symm.trans hf3)⟩, ?_⟩,
        Fin.ext ((congrArg ItemTuple.f0 heq).symm.trans hf0)⟩
      rw [hsl_k i]
      exact ((rebuild_itemLvl_sub h1 hxk_img hp1 hext' i).1 j h0j hlt.le).mpr hlc
    · obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
      obtain ⟨i, rfl⟩ := rbs_find_xk hxk_img h0j hlt.le hin hx
      rw [hsl_k i] at hsl
      have hlc := ((rebuild_itemLvl_sub h1 hxk_img hp1 hext' i).1 j h0j hlt.le).mp hsl
      obtain ⟨_, _, _, _, _, _, heq, _⟩ := rbs_lc_inner_info h1 hxk_img hp1 h2j hlt i hlc
      exact ⟨i, hlc,
        (congrArg ItemTuple.f3 heq).trans (congrArg Fin.val (mem_activeAt_iff.mp hx).2),
        (congrArg ItemTuple.f0 heq).trans (congrArg Fin.val hid)⟩
  · obtain ⟨i, rfl⟩ := rbs_find_xk hxk_img h0j hlt.le hin hx
    rw [hsl_k i] at hsl
    have hlc := ((rebuild_itemLvl_sub h1 hxk_img hp1 hext' i).1 j h0j hlt.le).mp hsl
    obtain ⟨_, _, _, _, _, _, heq, _⟩ := rbs_lc_inner_info h1 hxk_img hp1 h2j hlt i hlc
    have e0 := congrArg ItemTuple.f0 heq
    have hk0 : (readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val).f0 < 2 ^ P.idBits j :=
      lt_of_eq_of_lt e0 (Fin.isLt _)
    have hq := hqry i hlc
      ((congrArg ItemTuple.f3 heq).trans (congrArg Fin.val (mem_activeAt_iff.mp hx).2)) hk0
    rw [show (⟨_, hk0⟩ : Fin (2 ^ P.idBits j)) = g.idAt j h1j hlt.le (xk i) from Fin.ext e0,
      congrArg ItemTuple.f2 heq] at hq
    obtain ⟨qv, hqv, hp⟩ := Option.map_eq_some_iff.mp hq
    exact hqv.trans (congrArg some (Prod.ext (Fin.ext (Prod.mk.inj hp).1)
      (Fin.ext (Prod.mk.inj hp).2)))

private theorem rbs_leaf_sem (h1 : 1 ≤ ℓ₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card →
      1 ≤ extLvl r ∧ extLvl r < ℓ₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v)
    {enc : Minimap.FixedEncoded (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth *
        (canonicalSchedule h).valBound)}
    (hact : Minimap.activeSet enc = rebuildLeafSet g xk v)
    (hqry : ∀ i : Fin len,
      let it := readItemTuple (canonicalItemBuf h w 0) s_p1.mem i.val
      slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1 = (canonicalSchedule h).depth →
      it.f3 = v.val → ∀ hk : it.f0 < leafU (canonicalSchedule h),
        (Minimap.queryFin scheme enc ⟨it.f0, hk⟩).map Fin.val =
          some (it.f2 * V + (valOf (xk i)).val))
    (wl : WaitingList ((canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).idBits ((canonicalSchedule h).depth - 1))
      ((canonicalSchedule h).waitCap (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let ln := TreeSchedule.LeafNode.ofFixedEncoded P (g.seed P.depth le_rfl v) wl enc
    let sl := Function.extend xk
      (fun k => rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val) slBase
    NodeStoreSem g S sl valOf (Nat.one_le_of_lt P.two_le_depth) le_rfl v
      ln.dom (ln.query scheme) := by
  intro P ln sl
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt hd2
  have hsl_k (k : Fin len) :
      sl (xk k) = rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl k.val :=
    hxk_inj.extend_apply _ _ k
  have hU1 : rebuildUext g xk hd2 = canonUnplacedDown P g xk 1 h1d :=
    canonUnplacedDown_congr g xk (show P.depth - P.depth + 1 = 1 by omega) _ _
  have heq_d (k : Fin len) : sl (xk k) = P.depth ↔ k ∉ canonUnplacedDown P g xk 1 h1d := by
    have hle := (rebuild_itemLvl_bounds h1 hxk_img hp1 hext k).2
    have hlt := (rebuild_itemLvl_sub h1 hxk_img hp1
      (fun h2 r hr => (hext h2 r hr).2) k).2 P.depth hd2 hℓ₀ le_rfl
    rw [hU1] at hlt
    rw [hsl_k k]
    exact ⟨fun he hk => Nat.ne_of_lt (hlt.mpr hk) he,
      fun hnk => Nat.le_antisymm hle (Nat.le_of_not_lt fun h' => hnk (hlt.mp h'))⟩
  refine ⟨?_, fun x hx hsl => ?_⟩
  · refine Finset.ext fun id => ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨k, hkf, hid⟩ := Finset.mem_image.mp (show id ∈ rebuildLeafSet g xk v from hact ▸ hm)
      obtain ⟨_, hkv, hnk⟩ := Finset.mem_filter.mp hkf
      obtain ⟨hkS, _, _⟩ := xk_nodeAt_inSubtree hxk_img hℓ₀ le_rfl k
      exact Finset.mem_image.mpr ⟨xk k, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hkS, Fin.ext hkv⟩, (heq_d k).mpr hnk⟩, hid⟩
    · obtain ⟨x, hxf, hid⟩ := Finset.mem_image.mp hm
      obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
      obtain ⟨k, rfl⟩ := rbs_find_xk hxk_img hℓ₀ le_rfl hin hx
      exact show id ∈ Minimap.activeSet enc from hact.symm ▸ Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ k, congrArg Fin.val (mem_activeAt_iff.mp hx).2, (heq_d k).mp hsl⟩, hid⟩
  · obtain ⟨k, rfl⟩ := rbs_find_xk hxk_img hℓ₀ le_rfl hin hx
    have hkv : (g.nodeAt P.depth le_rfl (xk k)).val = v.val :=
      congrArg Fin.val (mem_activeAt_iff.mp hx).2
    have hkL : k ∈ pass1LeafPlaced g xk v.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkv, (heq_d k).mp hsl⟩
    obtain ⟨hr, _, hcard, _, hlk⟩ := rbs_leaf_done_at hp1.leaf_rep v hin
    have heq := hlk k hkL
    have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
    let idOf : Fin len → Fin (leafU P) := fun i => g.idAt P.depth h1d le_rfl (xk i)
    let b := DynamicMatching.matching scheme (rebuildLeafSet g xk v) hcard.le
      ⟨idOf k, Finset.mem_image_of_mem idOf hkL⟩
    obtain ⟨_, _, hl⟩ := slotCode_packSlotCode (ℓ := P.depth)
      (hr.trans (hp.subtreeCount_lt P.depth hℓ₀ le_rfl)) (b.isLt.trans hp.leafN_lt)
    have hk0 : (readItemTuple (canonicalItemBuf h w 0) s_p1.mem k.val).f0 < leafU P :=
      lt_of_eq_of_lt (congrArg ItemTuple.f0 heq) (Fin.isLt _)
    have hq := hqry k ((congrArg (fun t => slotCodeLevel (P.idBits ℓ₀ / 4) t.f1) heq).trans hl)
      ((congrArg ItemTuple.f3 heq).trans hkv) hk0
    rw [show (⟨(readItemTuple (canonicalItemBuf h w 0) s_p1.mem k.val).f0, hk0⟩ : Fin (leafU P)) =
        g.idAt P.depth h1d le_rfl (xk k) from Fin.ext (congrArg ItemTuple.f0 heq),
      congrArg ItemTuple.f2 heq] at hq
    dsimp only [pass1CoordTuple] at hq
    obtain ⟨z, hqf, hze⟩ := Option.map_eq_some_iff.mp hq
    have hzv : z = finProdFinEquiv (g.quotAt P.depth h1d le_rfl (xk k), valOf (xk k)) := by
      apply Fin.ext
      rw [hze, finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
      exact congrArg (fun vb => (valOf (xk k)).val + vb * (g.quotAt P.depth h1d le_rfl (xk k)).val)
        (canonicalSchedule_valBound h).symm
    change (Minimap.queryFin scheme enc (g.idAt P.depth h1d le_rfl (xk k))).map
      finProdFinEquiv.symm = _
    rw [hqf, hzv, Option.map_some, Equiv.symm_apply_apply]

/-- Assemble `RebuildSubNodes` at final memory `t.mem` after `pass3InitSub`, `pass3Sub`, and any
subsequent finalization step whose footprint `F` is disjoint from every in-subtree node slot. -/
theorem rebuild_build_sub_nodes {u₁ : ℕ}
    {xk₀ : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc₀ hv₀ : Fin len → ℕ}
    {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ} {s₂ s_i s_sub t : Memory.State}
    {F : StoreFootprint CoreRegion}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀)
    (hload : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀)
    (hsp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk₀ oc₀ hv₀ s₀ c1 s_p1)
    (hp1 : Pass1Post h w 0 scheme g ℓ₀ hℓ₀ u₀ xk oc
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hext : ∀ (h2 : 2 ≤ ℓ₀) (r : ℕ), r < (rebuildUext g xk h2).card →
      1 ≤ extLvl r ∧ extLvl r < ℓ₀)
    (hrdy₂ : SeedsAndDescReady h w 0 g s₂.mem)
    (hinit : Pass3InitSubPost h w 0 ℓ₀ u₀ s₂ s_i)
    (hit_i : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_i.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i)
    (hsub : Pass3SubPost h w 0 ℓ₀ u₁ len c1 u₀ scheme cnts rawVals
      (fun k => ⟨(valOf (xk k)).val, (valOf (xk k)).isLt.trans_eq (canonicalSchedule_valBound h)⟩)
      (rebuildLeafSet g xk) s_i s_sub)
    (hw₂ : ∀ j (_ : 2 ≤ j) (_ : j ≤ (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)) wl,
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s_p1.mem →
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s₂.mem)
    (hfin_mod : ModifiesStore F (coreView h w 0 s_sub.mem) (coreView h w 0 t.mem))
    (hfin_res : ∀ rg, rg ∉ F.resize)
    (hfin_disj : ∀ j, 2 ≤ j → j ≤ (canonicalSchedule h).depth →
      ∀ (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      ∀ (f : NodeSlot), ∀ i ∈ (nodeSpanWith h .seeds j v.val f).bits,
        i ∉ F.bits (nodeSpanWith h .seeds j v.val f).port) :
    RebuildSubNodes h w ℓ₀ hℓ₀ u₀ scheme g S
      (Function.extend xk
        (fun k => rebuildItemLvl (canonicalSchedule h) ℓ₀ (canonicalItemBuf h w 0)
          s_p1.mem extLvl k.val) slBase) valOf t.mem := by
  let P := canonicalSchedule h
  have hwk {j : ℕ} (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j))
      (hin : P.InSubtree ℓ₀ u₀ j v) :=
    rbs_wait_at (slBase := slBase) h1 hxk_inj hxk_img hsp hp1 hext h2 hjd v hin fun wl hw =>
      pass3Anc_wait_of_mod h2 hjd v hfin_mod (hfin_res .wait) (hfin_disj j h2 hjd v hin .wait) <|
      pass3Anc_wait_of_mod h2 hjd v hsub.modifies (Set.notMem_empty CoreRegion.wait)
        (rbs_subFp_disj_slot h u₀ h2 hjd v .wait (Or.inl rfl)) <|
      pass3Anc_wait_of_mod h2 hjd v hinit.modifies (Set.notMem_empty CoreRegion.wait)
        (fun _ _ => pass3InitSubFp_port_empty h (rg := .wait) (by decide) _) (hw₂ j h2 hjd v wl hw)
  obtain ⟨hv0, hin0⟩ := inSubtree_of_rel hℓ₀ u₀ (Nat.two_pow_pos _)
  obtain ⟨enc₀, _⟩ := hsub.leaf_post ⟨_, hv0⟩ hin0
  let inOf : ∀ j, 2 ≤ j → j < P.depth → Fin (P.numNodes j) → P.InnerNode j := fun j h2 hlt v =>
    if hin : P.InSubtree ℓ₀ u₀ j v then
      ⟨g.seed j hlt.le v, (hwk h2 hlt.le v hin).choose, (hsub.inner_post j h2 hlt v hin).choose⟩
    else ⟨g.seed j hlt.le v, WaitingList.empty _ _ _,
      StorageTable.empty _ _ (P.quotUniv_pos j) P.val_pos⟩
  let lfOf : Fin (P.numNodes P.depth) → P.LeafNode := fun v =>
    if hin : P.InSubtree ℓ₀ u₀ P.depth v then
      TreeSchedule.LeafNode.ofFixedEncoded P (g.seed P.depth le_rfl v)
        (hwk P.two_le_depth le_rfl v hin).choose (hsub.leaf_post v hin).choose
    else TreeSchedule.LeafNode.ofFixedEncoded P (g.seed P.depth le_rfl v)
      (WaitingList.empty _ _ _) enc₀
  refine ⟨⟨inOf, lfOf, fun _ _ _ _ => ?_, fun _ => ?_,
    fun j h2 hlt v hin => ?_, fun v hin => ?_⟩⟩
  · dsimp only [inOf]
    split_ifs <;> rfl
  · dsimp only [lfOf]
    split_ifs <;> rfl
  · dsimp only [inOf]
    rw [dite_eq_left hin]
    obtain ⟨hsd, hs3⟩ := rbs_sub_seeds_keep hU hrdy₂ hinit hsub.modifies hfin_mod hfin_res
      h2 hlt.le v hin (hfin_disj j h2 hlt.le v hin)
    obtain ⟨hwr, hws, hwe⟩ := (hwk h2 hlt.le v hin).choose_spec
    obtain ⟨hir, hdm, hqr⟩ := (hsub.inner_post j h2 hlt v hin).choose_spec
    have hir' := rebuild_inner_of_mod h h2 hlt v hfin_mod hfin_res
      (fun f _ => hfin_disj j h2 hlt.le v hin f) hir
    obtain ⟨hm, hqw, hvw, hqe, hve⟩ :=
      (innerTableRep_core_iff h h2 hlt v (le_refl _) _ t.mem).mp hir'
    obtain ⟨hsem, hcard⟩ := rbs_inner_sem (slBase := slBase) h1 hload hxk_inj hxk_img hp1 hext
      h2 hlt v hin (fun id => (hdm id).trans (exists_congr fun i => by simp only [hit_i _ i.isLt]))
      (fun i => by
        have hqi := hqr i
        dsimp only at hqi
        rwa [hit_i i.val i.isLt] at hqi)
    exact ⟨⟨hsd, hm, hqw, hvw, hqe, hve, hs3, hwr⟩, hsem, hcard, hws, hwe⟩
  · dsimp only [lfOf]
    rw [dite_eq_left hin]
    obtain ⟨hsd, hs3⟩ := rbs_sub_seeds_keep hU hrdy₂ hinit hsub.modifies hfin_mod hfin_res
      P.two_le_depth le_rfl v hin (hfin_disj P.depth P.two_le_depth le_rfl v hin)
    obtain ⟨hwr, hws, hwe⟩ := (hwk P.two_le_depth le_rfl v hin).choose_spec
    obtain ⟨hlr, hact, hqr⟩ := (hsub.leaf_post v hin).choose_spec
    have hlr' := rebuild_leaf_of_mod h hU hV v hfin_mod hfin_res
      (fun f _ => hfin_disj P.depth P.two_le_depth le_rfl v hin f) hlr
    obtain ⟨hwf, hse, hsp', hsl'⟩ :=
      (splitLeafRep_core_iff h hU hV (le_refl _) v scheme _ t.mem).mp hlr'
    refine ⟨⟨hsd, hwf, hse, hsp', hsl', hs3, hwr⟩,
      rbs_leaf_sem h1 hxk_inj hxk_img hp1 hext v hin hact (fun i => by
        have hqi := hqr i
        dsimp only at hqi
        rwa [hit_i i.val i.isLt] at hqi) _, hws, hwe⟩

end Assemble

end SubFrame

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
