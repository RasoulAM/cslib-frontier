/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildSplice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildSubtree

/-!
# Strict-Ancestor `WaitEntries` and `2 ≤ ℓ₀` Full-Tree Splice

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Connects the `2 ≤ ℓ₀ ≤ depth` Stage-3
postcondition `RebuildStage3Ge2Post` and `RebuildGe2PreBundle` back to `RebuildSpliceOut` at
`base = 0` under `U ≤ 2 ^ w` (deriving `V ≤ 2 ^ w` from `TreeMemRep.val_le_two_pow`):
`st'.seeds = g_new`, `st'.sentCount = st.sentCount`, `TreeStoreRep` via
`TreeStoreRep.of_subtree_write`, `WellFormedPadded`, and
`waitEntriesOf P st' = stepWaitSubtreeRehash ...` across `opMode ∈ {1, 2, 3}`, without requiring
`Memory.WellFormed` on `m_pre`.

## Main results

* `SubtreeRebuild.rebuild_ge2_full_splice`: splices a `2 ≤ ℓ₀ ≤ depth` `RebuildStage3Ge2Post`
  into `st_pre` at `base = 0` via `rebuildSpliceState` and `TreeStoreRep.of_subtree_write`,
  proving `RebuildSpliceOut` (with `st'.seeds = g_new` and `st'.sentCount = st.sentCount`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open ClmulTabProg InnerStorageTable InnerStorageWait Layout LeafSort Ops RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.ForMathlib.Finset (exists_orderedRank_eq orderedRank_lt_card)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)

/-! ## Section 1: Drained External Levels and Canonical `WaitEntries` -/

private noncomputable abbrev rbpSl {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) {ℓ₀ len : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ) (m₀ m_p1 : ℕ → ℕ) :
    Fin (canonicalSchedule h).paddedUniv → ℕ :=
  let P := canonicalSchedule h
  let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
  Function.extend xk
    (fun k => rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) m_p1
      (fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m₀ r).jExt) k.val)
    sl_pre

section Ge2

variable {U V n R p_min q_min p_max q_max w padCard ℓ₀ len extLen opMode c1 : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st st_pre : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
  {d d' : (canonicalSchedule h).PaddedDict}
  {storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {key : Fin (canonicalSchedule h).paddedUniv}
  {vals_pre : ℕ → ℕ → ℕ} {ys : List (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc hv : Fin len → ℕ}
  {m_pre m₀ m_sub : ℕ → ℕ} {s₀ s_p1 : Memory.State}

private theorem rbp_storeLvl_del
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (hsem : RebuildAncSem scheme st st_pre d d' sl_pre ℓ₀ opMode h2₀ hℓ₀ u₀ key)
    (hSp_sub : rebuildPreDom (canonicalSchedule h) d key opMode ⊆
      (canonicalSchedule h).paddedDom d)
    (hwe_d : waitEntriesOf (canonicalSchedule h) st_pre =
      stepWaitDeleteAt (canonicalSchedule h) (waitEntriesOf (canonicalSchedule h) st) ℓ₀ u₀.val
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ key).val)
    {y : Fin (canonicalSchedule h).paddedUniv}
    (hyS : y ∈ rebuildPreDom (canonicalSchedule h) d key opMode)
    (hyu : st.seeds.nodeAt ℓ₀ hℓ₀ y = u₀) (hyl : sl_pre y < ℓ₀)
    {ep : Fin (2 ^ (canonicalSchedule h).idBits ℓ₀) ×
      Fin (2 ^ (canonicalSchedule h).idBits (ℓ₀ - 1))}
    (hep_mem : ep ∈ (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries)
    (hid : (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ y).val = ep.1.val) :
    sl_pre y = storeLvlOfWaitEntries (canonicalSchedule h) st.seeds
      (waitEntriesOf (canonicalSchedule h) st_pre) y := by
  let P := canonicalSchedule h
  have h1₀ := Nat.one_le_of_lt h2₀
  have hbd := hsem.sl_bd y hyS
  refine storeLvlOfWaitEntries_eq hbd.1 hbd.2 fun m h2 hm => ?_
  rcases lt_trichotomy m ℓ₀ with hml | rfl | hmg
  · rw [waitEntriesOf_eq st_pre h2 hm (st.seeds.nodeAt m hm y), ← mem_waitDom_iff_any,
      hsem.wait_dom m h2 hml, Finset.mem_image]
    refine ⟨fun ⟨x, hxf, hxi⟩ => ?_, fun h' =>
      ⟨y, Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr ⟨hyS, rfl⟩, h'⟩, rfl⟩⟩
    obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hxf
    have hxy := st.seeds.injOn_idAt_activeAt hwf.goodSeeds (Nat.one_le_of_lt h2) hm _
      (mem_activeAt_iff.mpr ⟨hSp_sub (mem_activeAt_iff.mp hxa).1, (mem_activeAt_iff.mp hxa).2⟩)
      (mem_activeAt_iff.mpr ⟨hSp_sub hyS, rfl⟩) hxi
    rwa [← hxy]
  · rw [hyu, waitEntriesOf_eq st_pre h2₀ hℓ₀ u₀, ← mem_waitDom_iff_any]
    exact iff_of_true ((WaitingList.mem_dom_iff _ _).mpr
      (List.mem_map.mpr ⟨ep, hep_mem, Fin.ext hid.symm⟩)) hyl
  · have hep_pre : (ep.1.val, ep.2.val) ∈ waitEntriesOf P st_pre ℓ₀ u₀.val := by
      rw [waitEntriesOf_eq st_pre h2₀ hℓ₀ u₀]
      exact List.mem_map_of_mem hep_mem
    have hep_old : (ep.1.val, ep.2.val) ∈ waitEntriesOf P st ℓ₀ u₀.val :=
      mem_of_stepWaitDeleteAt _ ℓ₀ u₀.val _ ℓ₀ u₀.val (by rwa [← hwe_d])
    have hy_old : st.seeds.idAt ℓ₀ h1₀ hℓ₀ y ∈ (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom := by
      rw [mem_waitDom_iff_any, List.any_eq_true]
      rw [waitEntriesOf_eq st h2₀ hℓ₀ u₀] at hep_old
      exact ⟨_, hep_old, beq_iff_eq.mpr hid.symm⟩
    rw [hwf.wait_dom_eq, st.seeds.mem_image_idAt_filter_iff hwf.goodSeeds h1₀ hℓ₀
      (mem_activeAt_iff.mpr ⟨hSp_sub hyS, hyu⟩)] at hy_old
    rw [hwe_d, stepWaitDeleteAt_eq_of_ne_ancestor _ u₀ _ (st.seeds.nodeAt m hm y)
      (fun hle => (Nat.not_lt.mpr hle hmg).elim),
      waitEntriesOf_eq st h2 hm (st.seeds.nodeAt m hm y), ← mem_waitDom_iff_any, hwf.wait_dom_eq]
    exact iff_of_true (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨mem_activeAt_iff.mpr ⟨hSp_sub hyS, rfl⟩, hy_old.trans hmg⟩)) (hyl.trans hmg)

private theorem rbp_extLvl_eq_canon
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀)
    (hsem : RebuildAncSem scheme st st_pre d d' sl_pre ℓ₀ opMode h2₀ hℓ₀ u₀ key)
    {r : ℕ} (hr : r < extLen) :
    let P := canonicalSchedule h
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m₀ r).jExt =
      canonDrainedExtLvl P st.seeds (rebuildPreDom P d key opMode) (waitEntriesOf P st_pre)
        opMode ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ u₀ r := by
  intro P u₁
  have h1₀ := Nat.one_le_of_lt h2₀
  obtain ⟨_, _, _, hSp_sub, _, _⟩ := rebuild_mode_dom b.mode
  have hwe_u := waitEntriesOf_eq st_pre h2₀ hℓ₀ u₀
  have hlen_w : ys.length = (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.length := by
    have hl := congrArg List.length b.ys_ids
    rwa [List.length_map, List.length_map] at hl
  rcases rebuild_ext_idx_cases b.extLen_eq hr with hlt | ⟨hop1, rfl⟩
  · let y := ys[r]'hlt
    have hje : (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m₀ r).jExt = sl_pre y :=
      (b.drained_ext r hlt).readExtSlotLvl_eq
    have hyD : y ∈ ys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hlt)
    rw [b.ys_toFinset, b.seeds_eq] at hyD
    obtain ⟨hya, hyl⟩ := Finset.mem_filter.mp hyD
    obtain ⟨hyS, hyu⟩ := mem_activeAt_iff.mp hya
    have hrw : r < (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.length := lt_of_lt_of_eq hlt hlen_w
    let ep := (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries[r]'hrw
    have hid : (st.seeds.idAt ℓ₀ h1₀ hℓ₀ y).val = ep.1.val := by
      have hg := congrArg (fun l => l[r]?) b.ys_ids
      rw [List.getElem?_eq_getElem (by rwa [List.length_map]),
        List.getElem?_eq_getElem (by rwa [List.length_map]),
        List.getElem_map, List.getElem_map, b.seeds_eq] at hg
      exact congrArg Fin.val (Option.some.inj hg)
    have hget : (waitEntriesOf P st_pre ℓ₀ u₀.val)[r]? = some (ep.1.val, ep.2.val) := by
      rw [hwe_u, List.getElem?_eq_getElem (by rwa [List.length_map]), List.getElem_map]
    have hinj0 := (st.seeds.injOn_idAt_activeAt b.wf_padded.goodSeeds h1₀ hℓ₀ u₀).mono
      (Finset.coe_subset.mpr fun x hx =>
        mem_activeAt_iff.mpr ⟨hSp_sub (mem_activeAt_iff.mp hx).1, (mem_activeAt_iff.mp hx).2⟩)
    rw [hje, canonDrainedExtLvl_of_getElem? hget hinj0 hya hid]
    by_cases hop2 : opMode = 2
    · have hwe_d := hsem.we_pre.trans (ite_eq_left (And.intro hop2 h2₀))
      exact rbp_storeLvl_del b.wf_padded hsem hSp_sub hwe_d hyS hyu hyl (List.getElem_mem hrw) hid
    · obtain ⟨hst, hsl⟩ := b.prefix_keep hop2
      rw [hst, hsl]
      exact storeLvl_eq_of_waitEntries b.wf_padded (hSp_sub hyS)
  · have hnone : (waitEntriesOf P st_pre ℓ₀ u₀.val)[ys.length]? = none :=
      List.getElem?_eq_none (by rw [hwe_u, List.length_map, hlen_w])
    rw [canonDrainedExtLvl, hnone, ite_eq_left hop1]
    exact congrArg ExtEntry.jExt (b.fresh_ext hop1)

/-! ## Section 2: Strict-Ancestor Root, Inner-Table, and Waiting-List Semantics -/

private structure RbpGe2Env
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ len extLen opMode c1 : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st_pre : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (vals_pre : ℕ → ℕ → ℕ) (ys : List (Fin (canonicalSchedule h).paddedUniv))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (oc hv : Fin len → ℕ)
    (m_pre m_sub : ℕ → ℕ) (s₀ s_p1 : Memory.State) : Prop where
  b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
    storeLvl sl_pre u₀ key vals_pre ys m_pre s₀.mem
  sem : RebuildAncSem scheme st st_pre d d' sl_pre ℓ₀ opMode h2₀ hℓ₀ u₀ key
  sd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v
  xk_inj : Function.Injective xk
  xk_img : Finset.univ.image xk = g_new.activeAt ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀
  p1 : Pass1Post h w 0 scheme g_new ℓ₀ hℓ₀ u₀ xk oc hv s₀ c1 s_p1
  u_card : (rebuildUext g_new xk h2₀).card = extLen
  ext_s :
    let dec := mkCanonicalSlotDecodeCfg h w 0 0
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    ∀ r < extLen, readExtEntry dec m_sub r = readExtEntry dec s₀.mem r

private theorem RbpGe2Env.sl_xk
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1) (i : Fin len) :
    rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem (xk i) =
      rebuildItemLvl (canonicalSchedule h) ℓ₀ (canonicalItemBuf h w 0) s_p1.mem
        (fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt)
        i.val :=
  ev.xk_inj.extend_apply _ _ i

private theorem RbpGe2Env.sl_off {x : Fin (canonicalSchedule h).paddedUniv}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (hne : g_new.nodeAt ℓ₀ hℓ₀ x ≠ u₀) :
    rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem x = sl_pre x :=
  Function.extend_apply' _ _ x fun ⟨k, hk⟩ => hne (hk ▸ (mem_activeAt_iff.mp
    (ev.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ k))).2)

private theorem RbpGe2Env.not_ext_sub {j s : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (hnr : ∀ r < extLen,
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt = j →
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).sExt ≠ s) :
    ∀ r < extLen,
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m_sub r).jExt = j →
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m_sub r).sExt ≠ s :=
  fun r hr hj hse => hnr r hr ((congrArg ExtEntry.jExt (ev.ext_s r hr)).symm.trans hj)
    ((congrArg ExtEntry.sExt (ev.ext_s r hr)).symm.trans hse)

private theorem RbpGe2Env.ys_active {r : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1) (hr : r < ys.length) :
    ys[r]'hr ∈ st.seeds.activeAt ((canonicalSchedule h).paddedDom d) ℓ₀ hℓ₀ u₀ := by
  obtain ⟨_, _, _, hSp_d, _, _⟩ := rebuild_mode_dom ev.b.mode
  have hyD : ys[r]'hr ∈ ys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hr)
  rw [ev.b.ys_toFinset, ev.b.seeds_eq] at hyD
  obtain ⟨hyS, hyu⟩ := mem_activeAt_iff.mp (Finset.mem_filter.mp hyD).1
  exact mem_activeAt_iff.mpr ⟨hSp_d hyS, hyu⟩

private theorem rbp_ge2_off_qry {j : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (h1j : 1 ≤ j) (hlt : j < ℓ₀)
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hx : x ∈ g_new.activeAt ((canonicalSchedule h).paddedDom d') j (hlt.le.trans hℓ₀)
      ((canonicalSchedule h).ancestorAt hlt.le u₀))
    (hxu : g_new.nodeAt ℓ₀ hℓ₀ x ≠ u₀) (hsl_x : sl_pre x = j) :
    let P := canonicalSchedule h
    let hjd := hlt.le.trans hℓ₀
    let uj := P.ancestorAt hlt.le u₀
    ∃ vx, st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ ∧ x ≠ key ∧ x ∈ rebuildPreDom P d key opMode ∧
      st.seeds.nodeAt j hjd x = uj ∧
      g_new.idAt j h1j hjd x = st.seeds.idAt j h1j hjd x ∧
      g_new.quotAt j h1j hjd x = st.seeds.quotAt j h1j hjd x ∧
      d x = some vx ∧
      st_pre.nodeQuery scheme j h1j hjd uj (st.seeds.idAt j h1j hjd x) =
        some (st.seeds.quotAt j h1j hjd x, vx) := by
  intro P hjd uj
  obtain ⟨_, _, _, hSp_d, _, hnew_Sp⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr ev.sd
  have hxo : st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ := fun h' => hxu ((hn_iff hℓ₀ x).mpr h')
  have hxk_ne : x ≠ key := fun h' => hxo (h' ▸ ev.b.key_node)
  have hxSp := hnew_Sp x (mem_activeAt_iff.mp hx).1 hxk_ne
  obtain ⟨hnj, hidj, hqtj⟩ := hcoord h1j hlt hjd x
  have hxnj := hnj.symm.trans (mem_activeAt_iff.mp hx).2
  obtain ⟨vx, hdx⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d x).mp (hSp_d hxSp))
  exact ⟨vx, hxo, hxk_ne, hxSp, hxnj, hidj, hqtj, hdx,
    ev.sem.query_eq j h1j hlt uj x vx hxSp hdx hxnj hsl_x⟩

private theorem rbp_ge2_root_not_ext {s : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (hxSp : x ∈ rebuildPreDom (canonicalSchedule h) d key opMode)
    (hxn1 : st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) x =
      (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀)
    (hxo : st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀)
    (hs : s < readRootCount (canonicalTreeLayout h w 0).fe m_pre
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val)
    (hks : readRootKey (canonicalTreeLayout h w 0).fe m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s =
      (st.seeds.idAt 1 le_rfl (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) x).val) :
    let dec := mkCanonicalSlotDecodeCfg h w 0 0
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    ∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 → (readExtEntry dec s₀.mem r).sExt ≠ s := by
  intro dec r hr hj1 hse
  obtain ⟨_, _, _, hSp_d, _, _⟩ := rebuild_mode_dom ev.b.mode
  rcases rebuild_ext_idx_cases ev.b.extLen_eq hr with hlt | ⟨hop1, rfl⟩
  · have hdi := ev.b.drained_ext r hlt
    obtain ⟨sE, _, hme, _, hre⟩ := hdi.lvl1_case (hdi.readExtSlotLvl_eq.symm.trans hj1)
    have hss : sE = s := (congrArg ExtEntry.sExt hre).symm.trans hse
    subst sE
    rw [ev.b.seeds_eq] at hme
    exact rebuild_anc_id_ne le_rfl (show 1 < ℓ₀ from h2₀) hℓ₀ u₀ ev.b.wf_padded.goodSeeds hSp_d
      (fun _ _ _ _ => rfl) (ev.ys_active hlt) (mem_activeAt_iff.mpr ⟨hxSp, hxn1⟩) hxo
      (Fin.ext ((of_rootMapPrefix_eq_some hme).2.symm.trans hks))
  · exact Nat.ne_of_lt hs (hse.symm.trans (congrArg ExtEntry.sExt (ev.b.fresh_ext hop1)))

private structure RbpRootView
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w ℓ₀ len extLen opMode : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (g_new : (canonicalSchedule h).SeedAssignment)
    (d' : (canonicalSchedule h).PaddedDict) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (vals_pre rawVals vals' : ℕ → ℕ → ℕ) (m_pre m₀ m_sub mt : ℕ → ℕ)
    (tbl : StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound) : Prop where
  cnt_s :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    readRootCount fe m_sub u₁ = readRootCount fe m_pre u₁
  kq_s :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    ∀ s < readRootCount fe m_pre u₁,
      readRootKey fe m_sub u₁ s = readRootKey fe m_pre u₁ s ∧
      readRootQuot fe m_sub u₁ s = readRootQuot fe m_pre u₁ s
  raw_keep :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0
    ∀ s < readRootCount fe m_pre u₁,
      (∀ r < extLen, (readExtEntry dec m₀ r).jExt = 1 → (readExtEntry dec m₀ r).sExt ≠ s) →
      rawVals u₁ s = vals_pre u₁ s
  new_s :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let Uext := rebuildUext g_new xk h2₀
    ∀ i ∈ Uext,
      let e := readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m_sub (Uext.orderedRank i)
      e.jExt = 1 →
        readRootKey fe mt u₁ e.sExt =
          (g_new.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
        readRootQuot fe mt u₁ e.sExt =
          (g_new.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) (xk i)).val ∧
        vals' u₁ e.sExt = ((d' (xk i)).getD ⟨0, P.val_pos⟩).val
  keep_s :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0
    ∀ s < readRootCount fe m_sub u₁,
      (∀ r < extLen, (readExtEntry dec m_sub r).jExt = 1 → (readExtEntry dec m_sub r).sExt ≠ s) →
      readRootKey fe mt u₁ s = readRootKey fe m_sub u₁ s ∧
      readRootQuot fe mt u₁ s = readRootQuot fe m_sub u₁ s ∧ vals' u₁ s = rawVals u₁ s
  inj_t :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let c := prePassCounts fe opMode u₁ m_pre u₁
    ∀ s₁ < c, ∀ s₂ < c, readRootKey fe mt u₁ s₁ = readRootKey fe mt u₁ s₂ → s₁ = s₂
  tq :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let c := prePassCounts fe opMode u₁ m_pre u₁
    ∀ k : Fin (2 ^ (canonicalSchedule h).idBits 1),
      (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapPrefix fe mt u₁ c k.val).map fun idx =>
          (readRootQuot fe mt u₁ idx, vals' u₁ idx)

private theorem rbp_ge2_root_qry {rawVals vals' : ℕ → ℕ → ℕ} {mt : ℕ → ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    {tbl : StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    (rv : RbpRootView h w ℓ₀ len extLen opMode h2₀ g_new d' u₀ xk vals_pre rawVals vals'
      m_pre s₀.mem m_sub mt tbl) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    ∀ x ∈ g_new.activeAt (P.paddedDom d') 1 h1d (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀),
      rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem x = 1 →
      tbl.query (g_new.idAt 1 le_rfl h1d x) =
        some (g_new.quotAt 1 le_rfl h1d x, (d' x).getD ⟨0, P.val_pos⟩) := by
  intro P h1d x hx hsl
  let fe := (canonicalTreeLayout h w 0).fe
  let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
  let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0
  let extLvl := fun r => (readExtEntry dec s₀.mem r).jExt
  let Uext := rebuildUext g_new xk h2₀
  obtain ⟨_, _, hd_eq, _, _, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨_, hev⟩ := rebuild_ge2_ext_valid ev.b ev.sd
  obtain ⟨_, hcore, hq0⟩ := ev.b.tree_rep.rootRep
  have hcnt_u := prePassCounts_self (fe := fe) (op := opMode) (mem := m_pre) u₁.isLt
  have hmap : (tbl.query (g_new.idAt 1 le_rfl h1d x)).map (fun qv => (qv.1.val, qv.2.val)) =
      some ((g_new.quotAt 1 le_rfl h1d x).val, ((d' x).getD ⟨0, P.val_pos⟩).val) := by
    by_cases hxu : g_new.nodeAt ℓ₀ hℓ₀ x = u₀
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp
        (ev.xk_img.symm ▸ mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hx).1, hxu⟩)
      have hsl_i : rebuildItemLvl P ℓ₀ (canonicalItemBuf h w 0) s_p1.mem extLvl i.val = 1 :=
        (ev.sl_xk i).symm.trans hsl
      obtain ⟨hi, hj1⟩ := (rebuild_itemLvl_anc (extLvl := extLvl) h2₀ (show 1 < ℓ₀ from h2₀)
        ev.xk_img ev.p1 i).1.mp hsl_i
      have hr := (orderedRank_lt_card hi).trans_eq ev.u_card
      have he := ev.ext_s _ hr
      obtain ⟨_, _, d1, _⟩ := hev.entry_valid _ hr
      have hs_lt : (readExtEntry dec m_sub (Uext.orderedRank i)).sExt <
          prePassCounts fe opMode u₁.val m_pre u₁.val :=
        lt_of_eq_of_lt (congrArg ExtEntry.sExt he) (d1 hj1)
      obtain ⟨dk, dq, dv⟩ := rv.new_s i hi ((congrArg ExtEntry.jExt he).trans hj1)
      rw [rv.tq, (rootMapPrefix_eq_some_iff rv.inj_t).mpr ⟨hs_lt, dk⟩, Option.map_some, dq, dv]
    · obtain ⟨vx, hxo, hxk_ne, hxSp, hxn1, hid1, hqt1, hdx, hqx⟩ :=
        rbp_ge2_off_qry ev le_rfl (show 1 < ℓ₀ from h2₀) hx hxu ((ev.sl_off hxu).symm.trans hsl)
      rw [st_pre.nodeQuery_one] at hqx
      have hm0 := hq0 u₁ (st.seeds.idAt 1 le_rfl h1d x)
      rw [hqx, Option.map_some] at hm0
      obtain ⟨s, hms, hqv0⟩ := Option.map_eq_some_iff.mp hm0.symm
      obtain ⟨hs, hks⟩ := of_rootMapPrefix_eq_some hms
      have hnr := rbp_ge2_root_not_ext ev hxSp hxn1 hxo hs hks
      obtain ⟨kk, kq, kv⟩ := rv.keep_s s (lt_of_lt_of_eq hs rv.cnt_s.symm) (ev.not_ext_sub hnr)
      obtain ⟨k2, q2⟩ := rv.kq_s s hs
      obtain ⟨_, hrd0, _⟩ := poolSlotOf_spec hcore.pool (lt_rootPoolEnv_numRoots (fe := fe) u₁.isLt)
        (lt_of_lt_of_eq hs (ite_eq_left (show u₁.val < fe.numRoots from u₁.isLt)).symm)
      rw [rv.tq, hid1, (rootMapPrefix_eq_some_iff rv.inj_t).mpr
        ⟨hs.trans_le ((Nat.le_add_right _ _).trans_eq hcnt_u.symm), kk.trans (k2.trans hks)⟩,
        Option.map_some, kq, q2, kv, rv.raw_keep s hs hnr, ev.b.vals_agree u₁.val u₁.isLt s hs,
        hrd0, hqv0, hqt1, hd_eq x hxk_ne, hdx, Option.getD_some]
  obtain ⟨qv, hq, hp⟩ := Option.map_eq_some_iff.mp hmap
  exact hq.trans (congrArg some (Prod.ext (Fin.ext (Prod.mk.inj hp).1)
    (Fin.ext (Prod.mk.inj hp).2)))

private theorem rbp_ge2_root_sem {rawVals vals' : ℕ → ℕ → ℕ} {mt : ℕ → ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    {tbl : StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
      ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    (rv : RbpRootView h w ℓ₀ len extLen opMode h2₀ g_new d' u₀ xk vals_pre rawVals vals'
      m_pre s₀.mem m_sub mt tbl) :
    let P := canonicalSchedule h
    NodeStoreSem g_new (P.paddedDom d') (rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem)
      (fun x => (d' x).getD ⟨0, P.val_pos⟩) le_rfl (Nat.one_le_of_lt P.two_le_depth)
      (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀) tbl.tableMeta.dom tbl.query := by
  intro P
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let fe := (canonicalTreeLayout h w 0).fe
  let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
  let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0
  let extLvl := fun r => (readExtEntry dec s₀.mem r).jExt
  let Uext := rebuildUext g_new xk h2₀
  obtain ⟨_, _, _, _, hSp_new, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr ev.sd
  obtain ⟨hro, _⟩ := rebuild_kept_owners ev.b
  have hcnt_u := prePassCounts_self (fe := fe) (op := opMode) (mem := m_pre) u₁.isLt
  have hqry := rbp_ge2_root_qry ev rv
  refine ⟨Finset.ext fun id => ⟨fun hmem => ?_, fun hmem => ?_⟩, hqry⟩
  · obtain ⟨s, hms⟩ := Option.isSome_iff_exists.mp
      ((mem_dom_iff_isSome_of_query_map (rv.tq id)).mp hmem)
    obtain ⟨hs, hks⟩ := of_rootMapPrefix_eq_some hms
    by_cases hex : ∃ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 ∧
        (readExtEntry dec s₀.mem r).sExt = s
    · obtain ⟨r, hr, hj1, hse⟩ := hex
      obtain ⟨i, hi, hir⟩ := exists_orderedRank_eq (hr.trans_eq ev.u_card.symm)
      have he : readExtEntry dec m_sub (Uext.orderedRank i) = readExtEntry dec s₀.mem r :=
        (ev.ext_s _ ((orderedRank_lt_card hi).trans_eq ev.u_card)).trans (congrArg _ hir)
      obtain ⟨dk, _, _⟩ := rv.new_s i hi ((congrArg ExtEntry.jExt he).trans hj1)
      rw [congrArg ExtEntry.sExt he, hse] at dk
      have hj1' : extLvl (Uext.orderedRank i) = 1 := by
        dsimp only [extLvl]
        rwa [hir]
      exact Finset.mem_image.mpr ⟨xk i, Finset.mem_filter.mpr
        ⟨g_new.activeAt_subset_ancestor (Nat.one_le_of_lt h2₀) hℓ₀ u₀
          (ev.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i)),
         (ev.sl_xk i).trans ((rebuild_itemLvl_anc (extLvl := extLvl) h2₀ (show 1 < ℓ₀ from h2₀)
          ev.xk_img ev.p1 i).1.mpr ⟨hi, hj1'⟩)⟩,
        Fin.ext (dk.symm.trans hks)⟩
    · have hnr : ∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = 1 →
          (readExtEntry dec s₀.mem r).sExt ≠ s := fun r hr hj hse => hex ⟨r, hr, hj, hse⟩
      have hs_old : s < readRootCount fe m_pre u₁.val :=
        (rebuild_ext_idx_cases hcnt_u hs).resolve_right fun ⟨hop1, hse⟩ => by
          have hrl : ys.length < extLen := by
            rw [ev.b.extLen_eq, ite_eq_left hop1]
            exact Nat.lt_succ_self _
          exact hnr ys.length hrl (congrArg ExtEntry.jExt (ev.b.fresh_ext hop1))
            ((congrArg ExtEntry.sExt (ev.b.fresh_ext hop1)).trans hse.symm)
      obtain ⟨x, hxa, hx1, hxo, hxk⟩ := hro s hs_old hnr
      obtain ⟨kk, _, _⟩ :=
        rv.keep_s s (lt_of_lt_of_eq hs_old rv.cnt_s.symm) (ev.not_ext_sub hnr)
      obtain ⟨hn1, hid1, _⟩ := hcoord le_rfl (show 1 < ℓ₀ from h2₀) h1d x
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hSp_new (mem_activeAt_iff.mp hxa).1,
          hn1.trans (mem_activeAt_iff.mp hxa).2⟩,
         (ev.sl_off fun h' => hxo ((hn_iff hℓ₀ x).mp h')).trans hx1⟩,
        Fin.ext ((congrArg Fin.val hid1).trans
          (hxk.trans ((kk.trans (rv.kq_s s hs_old).1).symm.trans hks)))⟩
  · obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
    exact (tbl.isSome_query_iff _).mp (Option.isSome_iff_exists.mpr ⟨_, hqry x hx hsl⟩)

private theorem rbp_inner_ext_info {j r : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀) (hr : r < extLen)
    (hje : (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt = j) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    ∃ (hrl : r < ys.length) (sE : ℕ) (hsE : sE < P.tableCap j),
      (readExtEntry dec s₀.mem r).sExt = sE ∧
      (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table.tableMeta.slots
          ⟨sE, hsE⟩ =
        some (st.seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (ys[r]'hrl)) := by
  intro P dec
  have hrl : r < ys.length :=
    (rebuild_ext_idx_cases ev.b.extLen_eq hr).resolve_right fun ⟨hop1, hre⟩ => by
      subst r
      exact absurd ((congrArg ExtEntry.jExt (ev.b.fresh_ext hop1)).symm.trans hje)
        (show 1 ≠ j by omega)
  have hdi0 := ev.b.drained_ext r hrl
  have hje' : sl_pre (ys[r]'hrl) = j := hdi0.readExtSlotLvl_eq.symm.trans hje
  rw [hje'] at hdi0
  obtain ⟨sE, hsE, hsE_eq, _, hre⟩ := hdi0.inner_case h2
  rw [ev.b.seeds_eq] at hsE_eq
  exact ⟨hrl, sE, hsE, congrArg ExtEntry.sExt hre, hsE_eq⟩

private structure RbpInnerView
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w ℓ₀ len extLen j : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (st_pre : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d' : (canonicalSchedule h).PaddedDict) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (m_sub : ℕ → ℕ)
    (tbl' : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound) : Prop where
  new_s :
    let P := canonicalSchedule h
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let Uext := rebuildUext g_new xk h2₀
    ∀ i ∈ Uext,
      let e := readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) m_sub (Uext.orderedRank i)
      e.jExt = j → ∀ hs : e.sExt < P.tableCap j,
        tbl'.tableMeta.slots ⟨e.sExt, hs⟩ =
          some (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) ∧
        (tbl'.payload ⟨e.sExt, hs⟩).1 =
          g_new.quotAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i) ∧
        (tbl'.payload ⟨e.sExt, hs⟩).2.val = ((d' (xk i)).getD ⟨0, P.val_pos⟩).val
  keep_s :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    let tbl₀ := (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table
    ∀ sl : Fin (P.tableCap j),
      (∀ r < extLen, (readExtEntry dec m_sub r).jExt = j →
        (readExtEntry dec m_sub r).sExt ≠ sl.val) →
      tbl'.tableMeta.slots sl = tbl₀.tableMeta.slots sl ∧ tbl'.payload sl = tbl₀.payload sl
  card_eq :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    let tbl₀ := (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table
    (∀ r < extLen,
      let e := readExtEntry dec m_sub r
      e.jExt = j → ∀ hs : e.sExt < P.tableCap j, (tbl₀.tableMeta.slots ⟨e.sExt, hs⟩).isSome) →
    tbl'.tableMeta.dom.card = tbl₀.tableMeta.dom.card

private theorem rbp_ge2_inner_qry {j : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {tbl' : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
    (iv : RbpInnerView h w ℓ₀ len extLen j h2₀ hℓ₀ h2 hlt st_pre g_new d' u₀ xk m_sub tbl') :
    let P := canonicalSchedule h
    ∀ x ∈ g_new.activeAt (P.paddedDom d') j (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀),
      rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem x = j →
      tbl'.query (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) x) =
        some (g_new.quotAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) x,
          (d' x).getD ⟨0, P.val_pos⟩) := by
  intro P x hx hsl
  have h1j := Nat.one_le_of_lt h2
  have hjd := hlt.le.trans hℓ₀
  let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
  let extLvl := fun r => (readExtEntry dec s₀.mem r).jExt
  obtain ⟨_, _, hd_eq, hSp_d, _, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨_, hev⟩ := rebuild_ge2_ext_valid ev.b ev.sd
  by_cases hxu : g_new.nodeAt ℓ₀ hℓ₀ x = u₀
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp
      (ev.xk_img.symm ▸ mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hx).1, hxu⟩)
    obtain ⟨hi, hje⟩ := (rebuild_itemLvl_anc (extLvl := extLvl) h2₀ hlt ev.xk_img ev.p1 i).1.mp
      ((ev.sl_xk i).symm.trans hsl)
    have hr := (orderedRank_lt_card hi).trans_eq ev.u_card
    have he := ev.ext_s _ hr
    obtain ⟨_, _, _, d2⟩ := hev.entry_valid _ hr
    have hs : (readExtEntry dec m_sub ((rebuildUext g_new xk h2₀).orderedRank i)).sExt <
        P.tableCap j :=
      lt_of_eq_of_lt (congrArg ExtEntry.sExt he)
        (lt_of_lt_of_eq (d2 (h2.trans_eq hje.symm)) (congrArg P.tableCap hje))
    obtain ⟨ds, dq, dv⟩ := iv.new_s i hi ((congrArg ExtEntry.jExt he).trans hje) hs
    rw [tbl'.query_eq_map_payload, (tbl'.tableMeta.locateSlot_eq_some_iff _ _).mpr ds,
      Option.map_some]
    exact congrArg some (Prod.ext dq (Fin.ext dv))
  · obtain ⟨vx, hxo, hxk_ne, hxSp, hxnj, hidj, hqtj, hdx, hqx⟩ :=
      rbp_ge2_off_qry ev h1j hlt hx hxu ((ev.sl_off hxu).symm.trans hsl)
    rw [st_pre.nodeQuery_inner scheme h1j h2 (hlt.trans_le hℓ₀) hjd,
      StorageTable.query_eq_map_payload] at hqx
    obtain ⟨sl, hloc, hp0⟩ := Option.map_eq_some_iff.mp hqx
    have hsl0 := (StorageTableMeta.locateSlot_eq_some_iff _ _ _).mp hloc
    have hnr : ∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = j →
        (readExtEntry dec s₀.mem r).sExt ≠ sl.val := fun r hr hje hse => by
      obtain ⟨hrl, sE, hsE, hsr, hsE_eq⟩ := rbp_inner_ext_info ev h2 hlt hr hje
      rw [show (⟨sE, hsE⟩ : Fin (P.tableCap j)) = sl from Fin.ext (hsr.symm.trans hse),
        hsl0] at hsE_eq
      exact rebuild_anc_id_ne h1j hlt hℓ₀ u₀ ev.b.wf_padded.goodSeeds hSp_d (fun _ _ _ _ => rfl)
        (ev.ys_active hrl) (mem_activeAt_iff.mpr ⟨hxSp, hxnj⟩) hxo (Option.some.inj hsE_eq).symm
    obtain ⟨ks, kp⟩ := iv.keep_s sl (ev.not_ext_sub hnr)
    rw [tbl'.query_eq_map_payload, hidj,
      (tbl'.tableMeta.locateSlot_eq_some_iff _ _).mpr (ks.trans hsl0),
      Option.map_some, kp, hp0, hqtj, hd_eq x hxk_ne, hdx, Option.getD_some]

private theorem rbp_ge2_inner_sem {j : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {tbl' : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
    (iv : RbpInnerView h w ℓ₀ len extLen j h2₀ hℓ₀ h2 hlt st_pre g_new d' u₀ xk m_sub tbl') :
    let P := canonicalSchedule h
    NodeStoreSem g_new (P.paddedDom d') (rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem)
      (fun x => (d' x).getD ⟨0, P.val_pos⟩) (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀)
      (P.ancestorAt hlt.le u₀) tbl'.tableMeta.dom tbl'.query ∧
    tbl'.tableMeta.dom.card = P.tableCap j := by
  intro P
  have h1j := Nat.one_le_of_lt h2
  have hjd := hlt.le.trans hℓ₀
  let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
  let extLvl := fun r => (readExtEntry dec s₀.mem r).jExt
  let Uext := rebuildUext g_new xk h2₀
  obtain ⟨_, _, _, _, hSp_new, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr ev.sd
  obtain ⟨_, hio⟩ := rebuild_kept_owners ev.b
  have hqry := rbp_ge2_inner_qry ev h2 hlt iv
  refine ⟨⟨Finset.ext fun id => ⟨fun hmem => ?_, fun hmem => ?_⟩, hqry⟩, ?_⟩
  · obtain ⟨sl, hsl_eq⟩ := (tbl'.tableMeta.mem_dom_iff id).mp hmem
    by_cases hex : ∃ r < extLen, (readExtEntry dec s₀.mem r).jExt = j ∧
        (readExtEntry dec s₀.mem r).sExt = sl.val
    · obtain ⟨r, hr, hje, hse⟩ := hex
      obtain ⟨i, hi, hir⟩ := exists_orderedRank_eq (hr.trans_eq ev.u_card.symm)
      have he : readExtEntry dec m_sub (Uext.orderedRank i) = readExtEntry dec s₀.mem r :=
        (ev.ext_s _ ((orderedRank_lt_card hi).trans_eq ev.u_card)).trans (congrArg _ hir)
      have hse_s : (readExtEntry dec m_sub (Uext.orderedRank i)).sExt = sl.val :=
        (congrArg ExtEntry.sExt he).trans hse
      have hs_i : (readExtEntry dec m_sub (Uext.orderedRank i)).sExt < P.tableCap j :=
        lt_of_eq_of_lt hse_s sl.isLt
      obtain ⟨ds, _, _⟩ := iv.new_s i hi ((congrArg ExtEntry.jExt he).trans hje) hs_i
      rw [show (⟨_, hs_i⟩ : Fin (P.tableCap j)) = sl from Fin.ext hse_s, hsl_eq] at ds
      have hje' : extLvl (Uext.orderedRank i) = j := by
        dsimp only [extLvl]
        rwa [hir]
      exact Finset.mem_image.mpr ⟨xk i, Finset.mem_filter.mpr
        ⟨g_new.activeAt_subset_ancestor hlt.le hℓ₀ u₀
          (ev.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i)),
         (ev.sl_xk i).trans
          ((rebuild_itemLvl_anc (extLvl := extLvl) h2₀ hlt ev.xk_img ev.p1 i).1.mpr ⟨hi, hje'⟩)⟩,
        (Option.some.inj ds).symm⟩
    · have hnr : ∀ r < extLen, (readExtEntry dec s₀.mem r).jExt = j →
          (readExtEntry dec s₀.mem r).sExt ≠ sl.val := fun r hr hj hse => hex ⟨r, hr, hj, hse⟩
      obtain ⟨x, hxa, hxj, hxo, hxk⟩ := hio j h2 hlt sl id hnr
        ((iv.keep_s sl (ev.not_ext_sub hnr)).1.symm.trans hsl_eq)
      obtain ⟨hnj, hidj, _⟩ := hcoord h1j hlt hjd x
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hSp_new (mem_activeAt_iff.mp hxa).1,
          hnj.trans (mem_activeAt_iff.mp hxa).2⟩,
         (ev.sl_off fun h' => hxo ((hn_iff hℓ₀ x).mp h')).trans hxj⟩, hidj.trans hxk⟩
  · obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
    exact (tbl'.isSome_query_iff _).mp (Option.isSome_iff_exists.mpr ⟨_, hqry x hx hsl⟩)
  · refine (iv.card_eq fun r hr hje hs => ?_).trans (ev.sem.inner_full j h2 hlt)
    have he := ev.ext_s r hr
    obtain ⟨_, sE, hsE, hsr, hsE_eq⟩ := rbp_inner_ext_info ev h2 hlt hr
      ((congrArg ExtEntry.jExt he).symm.trans hje)
    have hfe : (⟨_, hs⟩ : Fin (P.tableCap j)) = ⟨sE, hsE⟩ :=
      Fin.ext ((congrArg ExtEntry.sExt he).trans hsr)
    exact Option.isSome_iff_exists.mpr ⟨_, (congrArg (st_pre.inner j h2 (hlt.trans_le hℓ₀)
      (P.ancestorAt hlt.le u₀)).table.tableMeta.slots hfe).trans hsE_eq⟩

private theorem rbp_ge2_wait_entries {j : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (hofFn : List.ofFn xk = canonLeafSortedList (canonicalSchedule h) g_new
      ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {wl₀ wl' : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
    (hwl₀ : AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
      (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
      ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode) ℓ₀ hℓ₀ u₀).filter
        fun k => sl_pre k < ℓ₀) m_pre s₀.mem wl₀)
    (hent :
      let P := canonicalSchedule h
      let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
      let Uext := rebuildUext g_new xk h2₀
      wl'.entries =
        ((List.finRange len).filter fun i =>
          decide (i ∈ Uext ∧ (readExtEntry dec m_sub (Uext.orderedRank i)).jExt < j)).reverse.map
          (fun i => (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i),
            g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2)
              ((Nat.sub_le j 1).trans (hlt.le.trans hℓ₀)) (xk i))) ++
        wl₀.entries) :
    let P := canonicalSchedule h
    wl'.entries.map (fun p => (p.1.val, p.2.val)) =
      stepWaitSubtreeRehash P st.seeds g_new (P.paddedDom d) (P.paddedDom d')
        (waitEntriesOf P st) opMode ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ key j
        (P.ancestorAt hlt.le u₀).val := by
  intro P
  have h1j := Nat.one_le_of_lt h2
  have h1p : 1 ≤ j - 1 := Nat.le_sub_of_add_le h2
  have hjd := hlt.le.trans hℓ₀
  have hpd := (Nat.sub_le j 1).trans hjd
  let uj := P.ancestorAt hlt.le u₀
  obtain ⟨_, _, _, hSp_d, _, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨_, _, hent0⟩ := hwl₀
  let uk := st.seeds.nodeAt ℓ₀ hℓ₀ key
  let weK := if opMode = 2 ∧ 2 ≤ ℓ₀ then
    stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀ uk.val
      (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ key).val else waitEntriesOf P st
  let extC := canonDrainedExtLvl P st.seeds (rebuildPreDom P d key opMode)
    weK opMode ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ uk
  have hrem : P.depth - ℓ₀ + 1 ≤ P.depth :=
    Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth) (Nat.one_le_of_lt h2₀))
  let pushOf : (Σ m, Fin m → Fin P.paddedUniv) → List (ℕ × ℕ) := fun q =>
    let U := canonUnplacedDown P g_new q.2 (P.depth - ℓ₀ + 1) hrem
    ((List.finRange q.1).filter fun i =>
      decide (i ∈ U ∧ extC (U.orderedRank i) < j)).reverse.map fun i =>
      ((g_new.idAt j h1j hjd (q.2 i)).val, (g_new.idAt (j - 1) h1p hpd (q.2 i)).val)
  dsimp only [stepWaitSubtreeRehash]
  rw [dite_eq_left (And.intro h2 (And.intro hjd uj.isLt)), Fin.eta,
    ite_eq_right (show ¬ P.InSubtree ℓ₀ uk j uj from fun ⟨h0j, _⟩ => Nat.not_lt.mpr h0j hlt),
    dite_eq_left hlt,
    ite_eq_left (show uj = P.ancestorAt hlt.le uk from
      congrArg (P.ancestorAt hlt.le) ev.b.key_node.symm),
    hent, List.map_append, List.map_map]
  refine congr (congrArg (fun a b : List (ℕ × ℕ) => a ++ b) ?_) ?_
  · have hofFn' := hofFn.trans
      (congrArg (canonLeafSortedList P g_new (P.paddedDom d') ℓ₀ hℓ₀) ev.b.key_node.symm)
    have hsig := congrArg pushOf (List.ofFn_inj'.mp (List.ofFn_getElem.trans hofFn'.symm))
    refine Eq.trans ?_ hsig.symm
    dsimp only [pushOf, Function.comp_def, extC, weK, uk]
    refine congrArg (fun l : List (Fin len) => l.reverse.map _) (List.filter_congr fun i _ => ?_)
    refine decide_eq_decide.mpr (and_congr_right fun hi => ?_)
    have hr := (orderedRank_lt_card hi).trans_eq ev.u_card
    rw [ev.ext_s _ hr, rbp_extLvl_eq_canon ev.b ev.sem hr, ev.b.key_node, ← ev.sem.we_pre]
  · rw [ev.b.key_node, ← ev.sem.we_pre, hent0 _ (ev.b.tree_rep.waitRep j h2 hjd uj),
      waitEntriesOf_eq st_pre h2 hjd uj, List.filter_map]
    refine congrArg (List.map _) (List.filter_congr fun p hp => ?_)
    dsimp only [Function.comp_def]
    refine decide_eq_decide.mpr (not_congr ?_)
    rw [ev.b.seeds_eq, Finset.mem_image, Finset.mem_image]
    refine ⟨fun ⟨y, hy, hyi⟩ => ⟨y, (Finset.mem_filter.mp hy).1, congrArg Fin.val hyi⟩,
      fun ⟨y, hy, hyi⟩ => ?_⟩
    have hpd' : p.1 ∈ (st_pre.nodeWait j h2 hjd uj).dom :=
      (WaitingList.mem_dom_iff _ _).mpr (List.mem_map_of_mem hp)
    rw [ev.sem.wait_dom j h2 hlt uj] at hpd'
    obtain ⟨x, hxf, hxi⟩ := Finset.mem_image.mp hpd'
    obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hxf
    have hyj := st.seeds.activeAt_subset_ancestor hlt.le hℓ₀ u₀ hy
    have hyx := st.seeds.injOn_idAt_activeAt ev.b.wf_padded.goodSeeds h1j hjd uj
      (mem_activeAt_iff.mpr ⟨hSp_d (mem_activeAt_iff.mp hyj).1, (mem_activeAt_iff.mp hyj).2⟩)
      (mem_activeAt_iff.mpr ⟨hSp_d (mem_activeAt_iff.mp hxa).1, (mem_activeAt_iff.mp hxa).2⟩)
      ((Fin.ext hyi).trans hxi.symm)
    exact ⟨y, Finset.mem_filter.mpr
      ⟨hy, (lt_of_eq_of_lt (congrArg sl_pre hyx) hxl).trans hlt⟩, Fin.ext hyi⟩

private theorem rbp_ge2_wait_lookup {j : ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {wl₀ wl' : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
    (hwl₀ : AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
      (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
      ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode) ℓ₀ hℓ₀ u₀).filter
        fun k => sl_pre k < ℓ₀) m_pre s₀.mem wl₀)
    (hlk_new :
      let P := canonicalSchedule h
      let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
      let Uext := rebuildUext g_new xk h2₀
      ∀ i ∈ Uext, (readExtEntry dec m_sub (Uext.orderedRank i)).jExt < j →
        wl'.lookup (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) (xk i)) =
          some (g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2)
            ((Nat.sub_le j 1).trans (hlt.le.trans hℓ₀)) (xk i)))
    (hlk_old : ∀ k ∈ wl₀.dom, wl'.lookup k = wl₀.lookup k) :
    let P := canonicalSchedule h
    ∀ x ∈ g_new.activeAt (P.paddedDom d') j (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀),
      rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem x < j →
      wl'.lookup (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) x) =
        some (g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2)
          ((Nat.sub_le _ _).trans (hlt.le.trans hℓ₀)) x) := by
  intro P x hx hsl
  have hjd := hlt.le.trans hℓ₀
  let extLvl := fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
    (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt
  obtain ⟨_, _, _, _, _, hnew_Sp⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr ev.sd
  obtain ⟨_, hinv, _⟩ := hwl₀
  by_cases hxu : g_new.nodeAt ℓ₀ hℓ₀ x = u₀
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp
      (ev.xk_img.symm ▸ mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hx).1, hxu⟩)
    obtain ⟨hi, hjl⟩ := (rebuild_itemLvl_anc (extLvl := extLvl) h2₀ hlt ev.xk_img ev.p1 i).2.mp
      (lt_of_eq_of_lt (ev.sl_xk i).symm hsl)
    exact hlk_new i hi (by rwa [ev.ext_s _ ((orderedRank_lt_card hi).trans_eq ev.u_card)])
  · have hxo : st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ := fun h' => hxu ((hn_iff hℓ₀ x).mpr h')
    have hxSp := hnew_Sp x (mem_activeAt_iff.mp hx).1 (fun h' => hxo (h' ▸ ev.b.key_node))
    obtain ⟨hnj, hidj, _⟩ := hcoord (Nat.one_le_of_lt h2) hlt hjd x
    obtain ⟨_, hidp, _⟩ := hcoord (Nat.le_sub_of_add_le h2) ((Nat.sub_le j 1).trans_lt hlt)
      ((Nat.sub_le j 1).trans hjd) x
    have hxf : x ∈ (st_pre.seeds.activeAt (rebuildPreDom P d key opMode) j hjd
        (P.ancestorAt hlt.le u₀)).filter (fun y => sl_pre y < j) := by
      rw [ev.b.seeds_eq]
      exact Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr
        ⟨hxSp, hnj.symm.trans (mem_activeAt_iff.mp hx).2⟩,
        lt_of_eq_of_lt (ev.sl_off hxu).symm hsl⟩
    have hxnD : x ∉ (st_pre.seeds.activeAt (rebuildPreDom P d key opMode) ℓ₀ hℓ₀ u₀).filter
        (fun y => sl_pre y < ℓ₀) := fun hc => by
      rw [ev.b.seeds_eq] at hc
      exact hxo (mem_activeAt_iff.mp (Finset.mem_filter.mp hc).1).2
    rw [hidj, hidp, ← ev.b.seeds_eq,
      hlk_old _ (hinv.dom_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hxf, hxnD⟩))]
    exact hinv.lookup_eq x hxf hxnD

private theorem rbp_ge2_sl_bounds {sl_mid : Fin (canonicalSchedule h).paddedUniv → ℕ}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre m_sub s₀ s_p1)
    (hmid_eq : ∀ x, x ≠ key → sl_mid x = sl_pre x) :
    let P := canonicalSchedule h
    let extLvl := fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
      (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt
    let sl' := rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem
    (∀ r < (rebuildUext g_new xk h2₀).card, 1 ≤ extLvl r ∧ extLvl r < ℓ₀) ∧
    (∀ x ∈ P.paddedDom d', 1 ≤ sl' x ∧ sl' x ≤ P.depth) ∧
    (∀ x, x ∉ P.paddedDom d' → sl' x = 0) ∧
    (∀ x, g_new.nodeAt ℓ₀ hℓ₀ x ≠ u₀ → sl' x = sl_mid x) := by
  intro P extLvl sl'
  obtain ⟨_, _, _, _, hSp_new, hnew_Sp⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, _⟩ := rebuild_anc_congr ev.sd
  obtain ⟨_, hev⟩ := rebuild_ge2_ext_valid ev.b ev.sd
  have hext_rg : ∀ r < (rebuildUext g_new xk h2₀).card, 1 ≤ extLvl r ∧ extLvl r < ℓ₀ :=
    fun r hr =>
      let ⟨a, c, _⟩ := hev.entry_valid r (lt_of_lt_of_eq hr ev.u_card)
      ⟨a, c⟩
  refine ⟨hext_rg, fun x hx => ?_,
    fun x hx => (Function.extend_apply' _ _ x fun ⟨k, hk⟩ => hx (hk ▸ (mem_activeAt_iff.mp
      (ev.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ k))).1)).trans
      (ev.sem.sl_out x fun hs => hx (hSp_new hs)),
    fun x hne => (ev.sl_off hne).trans
      (hmid_eq x fun hk => hne ((hn_iff hℓ₀ x).mpr (hk ▸ ev.b.key_node))).symm⟩
  dsimp only [sl']
  by_cases hxu : g_new.nodeAt ℓ₀ hℓ₀ x = u₀
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (ev.xk_img.symm ▸ mem_activeAt_iff.mpr ⟨hx, hxu⟩)
    rw [ev.sl_xk k]
    exact rebuild_itemLvl_bounds (Nat.one_le_of_lt h2₀) ev.xk_img ev.p1 (fun _ => hext_rg) k
  · rw [ev.sl_off hxu]
    exact ev.sem.sl_bd x (hnew_Sp x hx fun hk => hxu ((hn_iff hℓ₀ x).mpr (hk ▸ ev.b.key_node)))

private theorem rbp_ge2_wait_sem {j : ℕ} {mt : ℕ → ℕ} {s_sub : Memory.State}
    (ev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre s_sub.mem s₀ s_p1)
    (hofFn : List.ofFn xk = canonLeafSortedList (canonicalSchedule h) g_new
      ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀)
    {wl₀ : ∀ m, 2 ≤ m → m < ℓ₀ → WaitingList ((canonicalSchedule h).idBits m)
      ((canonicalSchedule h).idBits (m - 1)) ((canonicalSchedule h).waitCap m)}
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (hwl₀ : AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
      (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
      ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode) ℓ₀ hℓ₀ u₀).filter
        fun k => sl_pre k < ℓ₀) m_pre s₀.mem (wl₀ j h2 hlt))
    (hwp : Pass3AncWaitPost h w 0 ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
      hℓ₀ u₀ g_new xk (rebuildUext g_new xk h2₀) wl₀ s_sub j h2 hlt mt) :
    let P := canonicalSchedule h
    let uj := P.ancestorAt hlt.le u₀
    ∃ wl' : WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j),
      WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w 0).mm.streamBase j uj.val) wl' mt ∧
      RebuildWaitSem g_new (P.paddedDom d') (rbpSl h w h2₀ u₀ xk sl_pre s₀.mem s_p1.mem)
        h2 (hlt.le.trans hℓ₀) uj wl' ∧
      wl'.entries.map (fun p => (p.1.val, p.2.val)) =
        stepWaitSubtreeRehash P st.seeds g_new (P.paddedDom d) (P.paddedDom d')
          (waitEntriesOf P st) opMode ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ key j uj.val := by
  intro P uj
  let extLvl := fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
    (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt
  obtain ⟨_, _, _, _, hSp_new, _⟩ := rebuild_mode_dom ev.b.mode
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr ev.sd
  obtain ⟨wl', hwr, hdom, hlk_new, hlk_old, hent⟩ := hwp
  have hlk := rbp_ge2_wait_lookup ev h2 hlt hwl₀ hlk_new hlk_old
  refine ⟨wl', hwr, ⟨Finset.ext fun id => ⟨fun hm => ?_, fun hm => ?_⟩, hlk⟩,
    rbp_ge2_wait_entries ev hofFn h2 hlt hwl₀ hent⟩
  · obtain ⟨_, hinv, _⟩ := hwl₀
    rw [hdom, hinv.dom_eq, ev.b.seeds_eq] at hm
    rcases Finset.mem_union.mp hm with hm1 | hm2
    · obtain ⟨x, hxs, hid⟩ := Finset.mem_image.mp hm1
      obtain ⟨hxf, hxnD⟩ := Finset.mem_sdiff.mp hxs
      obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hxf
      obtain ⟨hnj, hidj, _⟩ := hcoord (Nat.one_le_of_lt h2) hlt (hlt.le.trans hℓ₀) x
      have hxo : st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ := fun hxu => hxnD (Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hxa).1, hxu⟩, hxl.trans hlt⟩)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨hSp_new (mem_activeAt_iff.mp hxa).1,
          hnj.trans (mem_activeAt_iff.mp hxa).2⟩,
         lt_of_eq_of_lt (ev.sl_off fun h' => hxo ((hn_iff hℓ₀ x).mp h')) hxl⟩, hidj.trans hid⟩
    · obtain ⟨i, hif, hid⟩ := Finset.mem_image.mp hm2
      obtain ⟨hi, hjl⟩ := Finset.mem_filter.mp hif
      rw [ev.ext_s _ ((orderedRank_lt_card hi).trans_eq ev.u_card)] at hjl
      exact Finset.mem_image.mpr ⟨xk i, Finset.mem_filter.mpr
        ⟨g_new.activeAt_subset_ancestor hlt.le hℓ₀ u₀
          (ev.xk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i)),
         lt_of_eq_of_lt (ev.sl_xk i)
          ((rebuild_itemLvl_anc (extLvl := extLvl) h2₀ hlt ev.xk_img ev.p1 i).2.mpr ⟨hi, hjl⟩)⟩,
        hid⟩
  · obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hx, hsl⟩ := Finset.mem_filter.mp hxf
    exact (wl'.isSome_lookup_iff _).mp (Option.isSome_iff_exists.mpr ⟨_, hlk x hx hsl⟩)

/-! ## Section 3: `TreeStoreRep` Assembly and `rebuild_ge2_full_splice` -/

private theorem rbp_ge2_tsr (hU : U ≤ 2 ^ w)
    {rawVals vals' : ℕ → ℕ → ℕ} {s_sub t : Memory.State}
    {p : RebuildSpliceParts (canonicalSchedule h) ℓ₀}
    {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ → WaitingList ((canonicalSchedule h).idBits j)
      ((canonicalSchedule h).idBits (j - 1)) ((canonicalSchedule h).waitCap j)}
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀)
    (hp_sd : p.root.seed =
      (st_pre.roots ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀)).seed)
    (hreb_mod : ModifiesStore (rebuildFp h ℓ₀ u₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val opMode)
      (coreView h w 0 m₀) (coreView h w 0 t.mem))
    (hcl' : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w t.mem)
    (hanc : Pass3AncPost h w 0 ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val len extLen opMode hℓ₀ u₀
      g_new xk (rebuildUext g_new xk h2₀)
      (fun k => ⟨((d' (xk k)).getD ⟨0, (canonicalSchedule h).val_pos⟩).val,
        (Fin.isLt _).trans_eq (canonicalSchedule_valBound h)⟩)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) rawVals
      (fun j h2 hlt => (st_pre.inner j h2 (hlt.trans_le hℓ₀)
        ((canonicalSchedule h).ancestorAt hlt.le u₀)).table) wl₀ s_sub t)
    (hpool' : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) vals' t.mem)
    (hsib' : ∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots,
      u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i < prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre u,
        vals' u i = rawVals u i)
    (hraw_sib : ∀ u < (canonicalSchedule h).numNodes 1,
      u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i < readRootCount (canonicalTreeLayout h w 0).fe m_pre u, rawVals u i = vals_pre u i)
    (hrtq :
      let fe := (canonicalTreeLayout h w 0).fe
      let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
      ∀ k : Fin (2 ^ (canonicalSchedule h).idBits 1),
        (p.root.table.query k).map (fun qv => (qv.1.val, qv.2.val)) =
          (rootMapPrefix fe t.mem u₁ (prePassCounts fe opMode u₁ m_pre u₁) k.val).map fun idx =>
            (readRootQuot fe t.mem u₁ idx, vals' u₁ idx))
    (hin_rep : ∀ j (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      InnerNodeRep (canonicalSchedule h) w j (p.inOf j h2 hlt v)
        (fun f => (nodeSpanWith h .seeds j v.val f).get (coreView h w 0 t.mem)))
    (hlf_rep : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
      LeafNodeRep (canonicalSchedule h) w scheme (p.lfOf v)
        (fun f => (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val f).get
          (coreView h w 0 t.mem)))
    (htb_rep : ∀ j (h2 : 2 ≤ j) (hlt0 : j < ℓ₀),
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt0.le u₀).val) ((canonicalSchedule h).quotUniv j)
        (canonicalSchedule h).valBound (p.tbOf j h2 hlt0) t.mem)
    (hwl_rep : ∀ j (h2 : 2 ≤ j) (hlt0 : j < ℓ₀),
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt0.le u₀).val) (p.wlOf j h2 hlt0) t.mem) :
    TreeStoreRep h w scheme (rebuildSpliceState (Nat.one_le_of_lt h2₀) u₀ st_pre p) padCard
      (coreView h w 0 t.mem) := by
  let fe := (canonicalTreeLayout h w 0).fe
  let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
  have hV := b.tree_rep.val_le_two_pow
  have hmod_w := (b.pre_mod.mono (preRebuildFp_sub_subtreeWriteFp h h2₀ u₀) Set.Subset.rfl).trans
    (hreb_mod.mono (rebuildFp_sub_subtreeWriteFp h h2₀ u₀ opMode) Set.Subset.rfl)
  refine ((treeMemRep_iff_treeStoreRep h hU (le_refl _) scheme st_pre m_pre).mp
    b.tree_rep).of_subtree_write h2₀ hℓ₀ u₀ hmod_w
    ((clmulRep_core_iff h hU (le_refl _) t.mem).mp hcl') rfl rfl
    (fun _ hne => ite_eq_right hne) (fun _ _ _ _ => rebuildSpliceState_inner_off)
    (fun _ hns => ite_eq_right hns) fun _ _ hp hov hrn ha_old hrs has =>
    ⟨_, vals', (sharedRootPoolRep_core_iff h hU hV (le_refl _) _ vals' t.mem).mp hpool',
      rebuild_sib_from_pool hU hV hp hov hrn (fun _ _ hnu => prePassCounts_ne hnu)
        (fun u hu hnu i hi =>
          let hu2 := lt_rootPoolEnv_numRoots (fe := fe) hu
          let hi' := lt_of_lt_of_eq hi
            ((prePassCounts_ne (fe := fe) (op := opMode) (mem := m_pre) hnu).trans
              (ite_eq_left (show u < fe.numRoots from hu))).symm
          (hsib' u hu2 hnu i hi').trans ((hraw_sib u hu hnu i hi).trans (b.vals_agree u hu i hi))),
      (SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) ℓ₀ h2₀ hℓ₀ u₀ _).mpr
        ⟨fun j h2 hlt v hin => by
          dsimp only [rebuildSpliceState]
          rw [ite_eq_left hin]
          exact hin_rep j h2 hlt v hin,
         fun v hin => by
          dsimp only [rebuildSpliceState]
          rw [ite_eq_left hin]
          exact hlf_rep v hin⟩,
      ⟨?_, fun j h2 hlt0 => ?_⟩⟩
  · have hrt_eq : (rebuildSpliceState (Nat.one_le_of_lt h2₀) u₀ st_pre p).roots u₁ = p.root :=
      ite_eq_left rfl
    refine (rootNodeRep_core_iff h hU (le_refl _) u₁ _ (vals' u₁.val) t.mem ?_).mpr
      ⟨hanc.count_eq, hanc.count_le, hanc.insCount_le, hanc.root_quot_lt, hanc.root_key_inj,
        hanc.root_slice, by rwa [hrt_eq]⟩
    rw [hrt_eq, hp_sd, hrs]
    exact ha_old.rootNode.seed_eq
  · obtain ⟨hm, hqw, hvw, hqe, hve⟩ :=
      (innerTableRep_core_iff h h2 (hlt0.trans_le hℓ₀) _ (le_refl _) _ t.mem).mp
        (htb_rep j h2 hlt0)
    have hwr' := (waitRep_core_iff h h2 (hlt0.le.trans hℓ₀) _ (le_refl _) _ t.mem).mp
      (hwl_rep j h2 hlt0)
    have ho := ha_old.inner j h2 hlt0
    rw [rebuildSpliceState_inner_anc hlt0]
    exact ⟨by
        dsimp only [BitLayout.get, ancSpineLayoutWith]
        rw [has j h2 hlt0 .seed (Or.inl rfl)]
        exact ho.seed_eq,
      hm, hqw, hvw, hqe, hve,
      fun h3 => by
        dsimp only [BitLayout.get, ancSpineLayoutWith]
        rw [has j h2 hlt0 .sub3Seed (Or.inr rfl)]
        exact ho.sub3Seed_eq h3,
      hwr'⟩

/-- Splice a `2 ≤ ℓ₀ ≤ depth` `RebuildStage3Ge2Post` into `st_pre` at `base = 0` under
`U ≤ 2 ^ w` via `TreeStoreRep.of_subtree_write`, proving `RebuildSpliceOut` (including
`st'.seeds = g_new` and `st'.sentCount = st.sentCount`, and deriving `V ≤ 2 ^ w` from
`b.tree_rep.val_le_two_pow`). -/
theorem rebuild_ge2_full_splice (hU : U ≤ 2 ^ w)
    {rawVals : ℕ → ℕ → ℕ} {s₂ t : Memory.State}
    {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ → WaitingList ((canonicalSchedule h).idBits j)
      ((canonicalSchedule h).idBits (j - 1)) ((canonicalSchedule h).waitCap j)}
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre s₀.mem)
    (hwl₀ : ∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
        (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
        ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode)
          ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀) m_pre s₀.mem (wl₀ j h2 hlt))
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hofFn : List.ofFn xk = canonLeafSortedList (canonicalSchedule h) g_new
      ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g_new ℓ₀ hℓ₀ u₀ xk oc hv s₀ c1 s_p1)
    (hreb_mod : ModifiesStore (rebuildFp h ℓ₀ u₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val opMode)
      (coreView h w 0 s₀.mem) (coreView h w 0 t.mem))
    (hcl' : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w t.mem)
    (hext2 : ∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₂.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r)
    (hcnt2 : readRootCount (canonicalTreeLayout h w 0).fe s₂.mem
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val =
      readRootCount (canonicalTreeLayout h w 0).fe m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val)
    (hkq2 : ∀ s < readRootCount (canonicalTreeLayout h w 0).fe m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      let fe := (canonicalTreeLayout h w 0).fe
      let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
      readRootKey fe s₂.mem u₁ s = readRootKey fe m_pre u₁ s ∧
      readRootQuot fe s₂.mem u₁ s = readRootQuot fe m_pre u₁ s)
    (hraw_sib : ∀ u < (canonicalSchedule h).numNodes 1,
      u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i < readRootCount (canonicalTreeLayout h w 0).fe m_pre u, rawVals u i = vals_pre u i)
    (hraw_keep : ∀ s < readRootCount (canonicalTreeLayout h w 0).fe m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      (∀ r < extLen, (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).jExt = 1 →
        (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r).sExt ≠ s) →
      rawVals ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s =
        vals_pre ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s)
    (hs3 : RebuildStage3Ge2Post h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val len extLen opMode c1
      h2₀ hℓ₀ u₀ scheme g_new ((canonicalSchedule h).paddedDom d') xk
      (fun k => (d' k).getD ⟨0, (canonicalSchedule h).val_pos⟩)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) rawVals
      (fun j h2 hlt => (st_pre.inner j h2 (hlt.trans_le hℓ₀)
        ((canonicalSchedule h).ancestorAt hlt.le u₀)).table) wl₀ s_p1 s₂ t) :
    RebuildSpliceOut h w padCard ℓ₀ opMode (Nat.one_le_of_lt h2₀) hℓ₀
      scheme st g_new d d' key t.mem := by
  let P := canonicalSchedule h
  have h1₀ := Nat.one_le_of_lt h2₀
  have h1d := Nat.one_le_of_lt P.two_le_depth
  let u₁ := P.ancestorAt h1₀ u₀
  have hsem := rebuild_anc_sem b
  obtain ⟨hxk_inj, hxk_img⟩ := of_list_ofFn_eq_canonLeafSortedList
    (canonLeafKey_injOn (hlvl0 := hℓ₀) (u₀ := u₀) fun u _ =>
      g_new.injOn_idAt_activeAt b.good_new h1d le_rfl u) hofFn
  obtain ⟨hext_add, _⟩ := rebuild_ge2_ext_valid b hsd
  obtain ⟨sl_mid, hmid_eq, hpre0⟩ := hsem.pre_splice
  obtain ⟨s_sub, hext_s2, hhdr_s2, hkq_s2, hanc⟩ := hs3.anc
  have hev : RbpGe2Env h w padCard ℓ₀ len extLen opMode c1 h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys xk oc hv m_pre s_sub.mem s₀ s_p1 :=
    ⟨b, hsem, hsd, hxk_inj, hxk_img, hp1, rebuild_uext_card h2₀ hext_add hxk_inj hxk_img hp1,
      fun r hr => (hext_s2 r hr).trans (hext2 r hr)⟩
  obtain ⟨hext_rg, hbd, hout, hsl_off⟩ := rbp_ge2_sl_bounds hev hmid_eq
  obtain ⟨vals', hpool', hsib', hr_new, hr_keep, rtbl, hrtq⟩ := hanc.root_post
  obtain ⟨⟨inOf, lfOf, hin_sd, hlf_sd, hin_ok, hlf_ok⟩⟩ := hs3.sub_nodes
    (fun r => (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0) s₀.mem r).jExt)
    sl_pre hext_rg
  have hwa (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) :=
    rbp_ge2_wait_sem hev hofFn h2 hlt (hwl₀ j h2 hlt) (hanc.wait_post j h2 hlt)
  let p : RebuildSpliceParts P ℓ₀ := ⟨⟨(st_pre.roots u₁).seed, rtbl⟩, inOf, lfOf,
    fun j h2 hlt => (hwa j h2 hlt).choose, fun j h2 hlt => (hanc.inner_post j h2 hlt).choose⟩
  have hsd_pre (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
      (hns : ¬ P.InSubtree ℓ₀ u₀ j v) :=
    (hsd j hj v hns).trans (congrArg (fun sa => sa.seed j hj v) b.seeds_eq).symm
  have hsd_eq := rebuildSpliceState_seeds h1₀ u₀ st_pre p
    ((st_pre.seeds_one h1d u₁).symm.trans
      (hsd_pre 1 h1d u₁ fun ⟨hg, _⟩ => Nat.not_lt.mpr hg h2₀).symm)
    (fun j h2 hlt v _ => hin_sd j h2 hlt v) (fun v _ => hlf_sd v) hsd_pre
  obtain ⟨_, hcore, _⟩ := b.tree_rep.rootRep
  have hcnt_tc := rootCount_le_tc hcore u₁.isLt
  have hr_sem := rbp_ge2_root_sem hev ⟨(hhdr_s2 u₁.val u₁.isLt).1.trans hcnt2,
    fun s hs => ⟨(hkq_s2 s (hs.trans_le hcnt_tc)).1.trans (hkq2 s hs).1,
      (hkq_s2 s (hs.trans_le hcnt_tc)).2.trans (hkq2 s hs).2⟩,
    hraw_keep, hr_new, hr_keep, hanc.root_key_inj, hrtq⟩
  exact ⟨rebuildSpliceState h1₀ u₀ st_pre p, _, hsd_eq, hsem.sent_eq,
    rbp_ge2_tsr hU b rfl hreb_mod hcl' hanc hpool' hsib' hraw_sib hrtq
      (fun j h2 hlt v hin => (hin_ok j h2 hlt v hin).1) (fun v hin => (hlf_ok v hin).1)
      (fun j h2 hlt => (hanc.inner_post j h2 hlt).choose_spec.1)
      (fun j h2 hlt => (hwa j h2 hlt).choose_spec.1),
    rebuildSpliceState_wf h1₀ hℓ₀ hsd_eq hsd_pre b.good_new hpre0 hbd hout hsl_off hr_sem
      (fun j h2 hlt =>
        let ⟨_, hn, hk, hc⟩ := (hanc.inner_post j h2 hlt).choose_spec
        rbp_ge2_inner_sem hev h2 hlt ⟨hn, hk, hc⟩)
      (fun j h2 hlt v hin => match hin_ok j h2 hlt v hin with | ⟨_, a, c, ws, _⟩ => ⟨a, c, ws⟩)
      (fun v hin => match hlf_ok v hin with | ⟨_, a, ws, _⟩ => ⟨a, ws⟩)
      (fun j h2 hlt => match (hwa j h2 hlt).choose_spec with | ⟨_, ws, _⟩ => ws),
    rebuildSpliceState_wait h1₀ hℓ₀ hsd_eq b.key_node hsem.we_pre
      (fun j h2 hlt v hin => match hin_ok j h2 hlt v hin with | ⟨_, _, _, _, we⟩ => we)
      (fun v hin => match hlf_ok v hin with | ⟨_, _, _, we⟩ => we)
      (fun j h2 hlt => match (hwa j h2 hlt).choose_spec with | ⟨_, _, we⟩ => we)⟩

end Ge2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
