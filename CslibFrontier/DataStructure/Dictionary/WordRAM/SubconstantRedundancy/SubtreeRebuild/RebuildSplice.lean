/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.PushDrain
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildPlace

/-!
# Unified Subtree Splice, Level-1 Full Splice, and `2 ≤ ℓ₀` Pre-State Semantics

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Provides the shared single-key update-mode
definitions, the unified `rebuildSpliceState` constructor and its seed, `WellFormedPadded`, and
`stepWaitSubtreeRehash` theorems for `1 ≤ ℓ₀ ≤ depth`, the `ℓ₀ = 1` single-key
full-tree splice at `base = 0` under `U ≤ 2 ^ w` (deriving `V ≤ 2 ^ w` from
`TreeMemRep.val_le_two_pow`), and the `2 ≤ ℓ₀ ≤ depth` post-sampling pre-state bundle,
`ExtTabValid` derivation, and non-external slot-ownership lemmas, without requiring
`Memory.WellFormed` on `m_pre`.

## Main definitions

* `SubtreeRebuild.RebuildFullMode`, `SubtreeRebuild.rebuildPreDom`: single-key update mode
  predicate (`opMode ∈ {1, 2, 3}`) and pre-insert/post-delete active domain `S_pre`.
* `SubtreeRebuild.RebuildSpliceOut`: existential full-tree splice conclusion (`st'`, `sl'`,
  `st'.seeds = g_new`, `st'.sentCount = st.sentCount`, `TreeStoreRep` at `base = 0`,
  `WellFormedPadded`, and `waitEntriesOf P st' = stepWaitSubtreeRehash ...`).
* `SubtreeRebuild.RebuildSpliceParts`, `SubtreeRebuild.rebuildSpliceState`: replacement node data
  and unified spliced `TreeState` for `1 ≤ ℓ₀ ≤ depth`.
* `SubtreeRebuild.RebuildGe2PreBundle`, `SubtreeRebuild.RebuildAncSem`: post-sampling adaptation of
  `PrePassGe2PreState` at `base = 0` for `2 ≤ ℓ₀ ≤ depth` (including `vals_agree` and omitting
  `Memory.WellFormed` on `m_pre`), and the unified strict-ancestor semantic summary.

## Main results

* `SubtreeRebuild.rebuild_mode_dom`, `SubtreeRebuild.rebuild_anc_congr`,
  `SubtreeRebuild.rebuild_anc_id_ne`: update-domain inclusions, ancestor-coordinate congruence,
  and level-`j` ID distinctness between in-subtree and off-subtree keys.
* `SubtreeRebuild.rebuildSpliceState_seeds`, `SubtreeRebuild.rebuildSpliceState_wf`,
  `SubtreeRebuild.rebuildSpliceState_wait`: seed agreement, `WellFormedPadded`, and
  `stepWaitSubtreeRehash` tracking for `rebuildSpliceState`.
* `SubtreeRebuild.rebuild_sib_from_pool`, `SubtreeRebuild.rebuild_lvl1_full_splice`: bounded
  sibling root-pool row agreement and the `ℓ₀ = 1` full-tree splice via
  `TreeStoreRep.of_rootSubtree_write`.
* `SubtreeRebuild.RebuildGe2PreBundle.seeds_eq`, `SubtreeRebuild.RebuildGe2PreBundle.ys_nodup`,
  `SubtreeRebuild.rebuild_anc_sem`, `SubtreeRebuild.rebuild_ge2_ext_valid`,
  `SubtreeRebuild.rebuild_uext_card`, `SubtreeRebuild.rebuild_kept_owners`: derived pre-drain
  seed equality and duplicate-freeness, `2 ≤ ℓ₀ ≤ depth` strict-ancestor semantics, `ExtTabValid`
  and external-count identity, `rebuildUext` cardinality, and non-external slot ownership.

## Implementation notes

* `SubtreeRebuild.rebuildSpliceState_inner_off` and `SubtreeRebuild.rebuildSpliceState_inner_anc`
  simplify `rebuildSpliceState.inner` at off-spine and strict-ancestor nodes.
* `SubtreeRebuild.rebuild_ext_idx_cases` splits `r < wLen + (if opMode = 1 then 1 else 0)` into a
  drained index `r < wLen` or the fresh `opMode = 1` index `r = wLen`.
* `RebuildGe2PreBundle` differs from `PrePassGe2PreState` by carrying the newly sampled `g_new`
  and `good_new`, the post-sampling memory `m₀` framed by `preRebuildFp` from `m_pre`, and
  `RebuildFullMode` over `d'`, while omitting the existential `AncWaitAt` field and deriving
  `seeds_eq`, `ys_nodup`, and `opMode = 2` `stepWaitDeleteAt` tracking from the remaining fields.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream ClmulTabProg InnerStorageWait Layout LeafSort Ops RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open TreeSchedule.SeedAssignment (mem_activeAt_iff activeAt_congr_ancestors
  primCoordAt_congr_ancestors levelCoordEquiv_congr_ancestors)
open TreeSchedule.TreeState (PreSpliceValid DeletePreSplicePost)

/-! ## Section 1: Update Mode, Seed Congruence, and Unified `rebuildSpliceState` -/

/-- Single-key dictionary update mode for full-tree subtree rebuilds (`opMode ∈ {1, 2, 3}`):
`1` inserts fresh `key`, `2` deletes present `key`, and `3` rebuilds with `d' = d`. -/
@[expose] def RebuildFullMode (P : TreeSchedule) (d d' : P.PaddedDict)
    (key : Fin P.paddedUniv) (opMode : ℕ) : Prop :=
  (opMode = 1 ∧ key ∉ P.paddedDom d ∧
    ∃ v : Fin P.valBound, d' = Function.update d key (some v)) ∨
  (opMode = 2 ∧ key ∈ P.paddedDom d ∧ d' = Function.update d key none) ∨
  (opMode = 3 ∧ d' = d)

/-- Active domain of the pre-drain state `st_pre`: `(P.paddedDom d).erase key` at `opMode = 2`,
and `P.paddedDom d` otherwise. -/
@[expose] def rebuildPreDom (P : TreeSchedule) (d : P.PaddedDict)
    (key : Fin P.paddedUniv) (opMode : ℕ) : Finset (Fin P.paddedUniv) :=
  if opMode = 2 then (P.paddedDom d).erase key else P.paddedDom d

/-- Full-tree splice conclusion at `base = 0` shared by `ℓ₀ = 1` and `2 ≤ ℓ₀ ≤ depth`. -/
@[expose] def RebuildSpliceOut {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ opMode : ℕ)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict) (key : Fin (canonicalSchedule h).paddedUniv)
    (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∃ (st' : P.TreeState) (sl' : Fin P.paddedUniv → ℕ),
    st'.seeds = g_new ∧
    st'.sentCount = st.sentCount ∧
    TreeStoreRep h w scheme st' padCard (coreView h w 0 mem) ∧
    st'.WellFormedPadded scheme d' sl' ∧
    waitEntriesOf P st' = stepWaitSubtreeRehash P st.seeds st'.seeds
      (P.paddedDom d) (P.paddedDom d') (waitEntriesOf P st) opMode ℓ₀ h1₀ hℓ₀ key

/-- Basic mode bounds, off-`key` dictionary agreement, and `rebuildPreDom` inclusions for
`RebuildFullMode`. -/
theorem rebuild_mode_dom {P : TreeSchedule} {d d' : P.PaddedDict}
    {key : Fin P.paddedUniv} {opMode : ℕ} (hm : RebuildFullMode P d d' key opMode) :
    opMode ≠ 0 ∧ opMode ≤ 3 ∧
    (∀ y, y ≠ key → d' y = d y) ∧
    rebuildPreDom P d key opMode ⊆ P.paddedDom d ∧
    rebuildPreDom P d key opMode ⊆ P.paddedDom d' ∧
    (∀ y ∈ P.paddedDom d', y ≠ key → y ∈ rebuildPreDom P d key opMode) := by
  dsimp only [rebuildPreDom]
  rcases hm with ⟨rfl, _, v, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_right (by decide), P.paddedDom_update_some]
    exact ⟨by decide, by decide, fun _ h => Function.update_of_ne h _ _,
      Finset.Subset.rfl, Finset.subset_insert _ _,
      fun _ hy hne => (Finset.mem_insert.mp hy).resolve_left hne⟩
  · rw [ite_eq_left rfl, P.paddedDom_update_none]
    exact ⟨by decide, by decide, fun _ h => Function.update_of_ne h _ _,
      Finset.erase_subset _ _, Finset.Subset.rfl, fun _ hy _ => hy⟩
  · rw [ite_eq_right (by decide)]
    exact ⟨by decide, by decide, fun _ _ => rfl,
      Finset.Subset.rfl, Finset.Subset.rfl, fun _ hy _ => hy⟩

/-- Off-subtree seed agreement preserves routing into `(ℓ₀, u₀)`, active sets at `(ℓ₀, u₀)` and
every level `j < ℓ₀`, and `(nodeAt, idAt, quotAt)` at every level `1 ≤ j < ℓ₀`. -/
theorem rebuild_anc_congr {P : TreeSchedule} {g_new g_old : P.SeedAssignment}
    {ℓ₀ : ℕ} {u₀ : Fin (P.numNodes ℓ₀)}
    (hsd : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = g_old.seed j hj v) :
    (∀ (hℓ₀ : ℓ₀ ≤ P.depth) (x : Fin P.paddedUniv),
      g_new.nodeAt ℓ₀ hℓ₀ x = u₀ ↔ g_old.nodeAt ℓ₀ hℓ₀ x = u₀) ∧
    (∀ (hℓ₀ : ℓ₀ ≤ P.depth) (S : Finset (Fin P.paddedUniv)),
      g_new.activeAt S ℓ₀ hℓ₀ u₀ = g_old.activeAt S ℓ₀ hℓ₀ u₀) ∧
    (∀ {j : ℕ} (_ : j < ℓ₀) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j))
        (S : Finset (Fin P.paddedUniv)),
      g_new.activeAt S j hjd v = g_old.activeAt S j hjd v) ∧
    (∀ {j : ℕ} (h1 : 1 ≤ j) (_ : j < ℓ₀) (hjd : j ≤ P.depth) (x : Fin P.paddedUniv),
      g_new.nodeAt j hjd x = g_old.nodeAt j hjd x ∧
      g_new.idAt j h1 hjd x = g_old.idAt j h1 hjd x ∧
      g_new.quotAt j h1 hjd x = g_old.quotAt j h1 hjd x) := by
  have hlt_sd : ∀ i (hi : i ≤ P.depth), i < ℓ₀ → ∀ v, g_new.seed i hi v = g_old.seed i hi v :=
    fun i hi hilt v => hsd i hi v fun ⟨hge, _⟩ => Nat.not_lt.mpr hge hilt
  refine ⟨fun hℓ₀ x => (primCoordAt_congr_ancestors hℓ₀ u₀
      (fun i hi => hlt_sd i (hi.le.trans hℓ₀) hi _) x).1,
    fun hℓ₀ S => activeAt_congr_ancestors S hℓ₀ u₀ (fun i hi => hlt_sd i (hi.le.trans hℓ₀) hi _),
    fun {j} hlt hjd v S => activeAt_congr_ancestors S hjd v
      (fun i hi => hlt_sd i (hi.le.trans hjd) (hi.trans hlt) _),
    fun {j} h1 hlt hjd x => ?_⟩
  have hne := (primCoordAt_congr_ancestors hjd (g_new.nodeAt j hjd x)
    (fun i hi => hlt_sd i (hi.le.trans hjd) (hi.trans hlt) _) x).1.mp rfl
  have hce := levelCoordEquiv_congr_ancestors h1 hjd (g_new.nodeAt j hjd x)
    (fun i hi => hlt_sd i (hi.trans hjd) (hi.trans_lt hlt) _) x rfl
  exact ⟨hne.symm, congrArg TreeSchedule.LevelCoord.id hce,
    congrArg TreeSchedule.LevelCoord.quot hce⟩

/-- An active key in `(ℓ₀, u₀)` under `g_new` cannot share a level-`j` ID (`1 ≤ j < ℓ₀`) with an
active `S_pre` key at `P.ancestorAt hlt.le u₀` routed outside `(ℓ₀, u₀)` under `g_old`. -/
theorem rebuild_anc_id_ne {P : TreeSchedule} {g_new g_old : P.SeedAssignment}
    {S_pre S_new : Finset (Fin P.paddedUniv)} {ℓ₀ j : ℕ}
    (h1 : 1 ≤ j) (hlt : j < ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hgood' : g_new.AllGoodSeeds S_new) (hsub : S_pre ⊆ S_new)
    (hsd : ∀ m (hm : m ≤ P.depth) (v : Fin (P.numNodes m)),
      ¬ P.InSubtree ℓ₀ u₀ m v → g_new.seed m hm v = g_old.seed m hm v)
    {y x : Fin P.paddedUniv}
    (hy : y ∈ g_new.activeAt S_new ℓ₀ hℓ₀ u₀)
    (hx : x ∈ g_old.activeAt S_pre j (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀))
    (hx_ne : g_old.nodeAt ℓ₀ hℓ₀ x ≠ u₀) :
    g_new.idAt j h1 (hlt.le.trans hℓ₀) y ≠ g_old.idAt j h1 (hlt.le.trans hℓ₀) x := by
  obtain ⟨hn_iff, _, _, hcoord⟩ := rebuild_anc_congr hsd
  obtain ⟨hnx, hidx, _⟩ := hcoord h1 hlt (hlt.le.trans hℓ₀) x
  intro heq
  have hx' : x ∈ g_new.activeAt S_new j (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀) :=
    mem_activeAt_iff.mpr ⟨hsub (mem_activeAt_iff.mp hx).1,
      hnx.trans (mem_activeAt_iff.mp hx).2⟩
  have hy' := g_new.activeAt_subset_ancestor hlt.le hℓ₀ u₀ hy
  have hyx := g_new.injOn_idAt_activeAt hgood' h1 (hlt.le.trans hℓ₀) _ hy' hx'
    (heq.trans hidx.symm)
  exact hx_ne ((hn_iff hℓ₀ x).mp (hyx ▸ (mem_activeAt_iff.mp hy).2))

private theorem rebuild_wf_of_presplice {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st' : P.TreeState} {g_new : P.SeedAssignment} {d' : P.PaddedDict}
    {sl_mid sl' : Fin P.paddedUniv → ℕ} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (hsd_eq : st'.seeds = g_new)
    (hgood : g_new.AllGoodSeeds (P.paddedDom d'))
    (hpre : PreSpliceValid scheme st' d' sl_mid ℓ₀ hℓ₀ u₀)
    (hbd : ∀ x ∈ P.paddedDom d', 1 ≤ sl' x ∧ sl' x ≤ P.depth)
    (hout : ∀ x, x ∉ P.paddedDom d' → sl' x = 0)
    (hsl_off : ∀ x, g_new.nodeAt ℓ₀ hℓ₀ x ≠ u₀ → sl' x = sl_mid x)
    (hsem : ∀ j (h1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      (P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀) →
      NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩)
        h1 hj v (st'.nodeDom j h1 hj v) (st'.nodeQuery scheme j h1 hj v))
    (hfull : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      (P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt0 : j < ℓ₀, v = P.ancestorAt hlt0.le u₀) →
      (st'.inner j h2 hlt v).table.tableMeta.dom.card = P.tableCap j)
    (hwait : ∀ j (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      (P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀) →
      RebuildWaitSem g_new (P.paddedDom d') sl' h2 hj v (st'.nodeWait j h2 hj v)) :
    st'.WellFormedPadded scheme d' sl' := by
  have hne_u {j : ℕ} (hj : j ≤ P.depth) {v : Fin (P.numNodes j)}
      (hns : ¬ P.InSubtree ℓ₀ u₀ j v) (hna : ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀)
      {x : Fin P.paddedUniv} (hnx : st'.seeds.nodeAt j hj x = v) : sl' x = sl_mid x :=
    hsl_off x fun hxu => st'.seeds.nodeAt_ne_of_off_subtree hℓ₀ (by rwa [hsd_eq]) hj hns hna hnx
  have hsplit {j : ℕ} {v : Fin (P.numNodes j)}
      (hno : ¬ (P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀)) :
      ¬ P.InSubtree ℓ₀ u₀ j v ∧ ∀ hlt : j < ℓ₀, v ≠ P.ancestorAt hlt.le u₀ :=
    ⟨fun hs => hno (Or.inl hs), fun hlt ha => hno (Or.inr ⟨hlt, ha⟩)⟩
  refine ⟨by rwa [hsd_eq], hbd, hout, fun j h1 hj v => ?_, fun j h1 hj v x vx hdx hnx hsl => ?_,
    fun j h2 hlt v => ?_, fun j h2 hj v => ?_, fun j h2 hj v x hx hsl => ?_⟩
  · by_cases hon : P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀
    · rw [hsd_eq]
      exact (hsem j h1 hj v hon).dom_eq
    · obtain ⟨hns, hna⟩ := hsplit hon
      rw [hpre.dom_eq_off j h1 hj v hns hna]
      exact congrArg (Finset.image _) (Finset.filter_congr fun x hx => by
        rw [hne_u hj hns hna (mem_activeAt_iff.mp hx).2])
  · by_cases hon : P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀
    · rw [hsd_eq] at hnx ⊢
      have hxS : x ∈ P.paddedDom d' :=
        (P.mem_paddedDom_iff d' x).mpr (Option.isSome_iff_exists.mpr ⟨vx, hdx⟩)
      have hq := (hsem j h1 hj v hon).query_eq x (mem_activeAt_iff.mpr ⟨hxS, hnx⟩) hsl
      rwa [hdx, Option.getD_some] at hq
    · obtain ⟨hns, hna⟩ := hsplit hon
      exact hpre.query_eq_off j h1 hj v hns hna x vx hdx hnx
        ((hne_u hj hns hna hnx).symm.trans hsl)
  · by_cases hon : P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt0 : j < ℓ₀, v = P.ancestorAt hlt0.le u₀
    · exact hfull j h2 hlt v hon
    · obtain ⟨hns, hna⟩ := hsplit hon
      exact hpre.inner_full_off j h2 hlt v hns hna
  · by_cases hon : P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀
    · rw [hsd_eq]
      exact (hwait j h2 hj v hon).1
    · obtain ⟨hns, hna⟩ := hsplit hon
      rw [hpre.wait_dom_eq_off j h2 hj v hns hna]
      exact congrArg (Finset.image _) (Finset.filter_congr fun x hx => by
        rw [hne_u hj hns hna (mem_activeAt_iff.mp hx).2])
  · by_cases hon : P.InSubtree ℓ₀ u₀ j v ∨ ∃ hlt : j < ℓ₀, v = P.ancestorAt hlt.le u₀
    · rw [hsd_eq] at hx ⊢
      exact (hwait j h2 hj v hon).2 x hx hsl
    · obtain ⟨hns, hna⟩ := hsplit hon
      exact hpre.wait_lookup_eq_off j h2 hj v hns hna x hx
        (lt_of_eq_of_lt (hne_u hj hns hna (mem_activeAt_iff.mp hx).2).symm hsl)

/-- Replacement node data for splicing a rebuilt subtree `(ℓ₀, u₀)` and its strict ancestors into
a pre-splice `TreeState`. -/
structure RebuildSpliceParts (P : TreeSchedule) (ℓ₀ : ℕ) where
  /-- Replacement level-1 root node at `P.ancestorAt h1₀ u₀`. -/
  root : P.RootNode
  /-- Replacement inner-node family, read at nodes inside `P.InSubtree ℓ₀ u₀`. -/
  inOf : ∀ j, 2 ≤ j → j < P.depth → Fin (P.numNodes j) → P.InnerNode j
  /-- Replacement leaf-node family, read at leaves inside `P.InSubtree ℓ₀ u₀`. -/
  lfOf : Fin (P.numNodes P.depth) → P.LeafNode
  /-- Replacement waiting lists at strict ancestors `2 ≤ j < ℓ₀`. -/
  wlOf : ∀ j, 2 ≤ j → j < ℓ₀ → WaitingList (P.idBits j) (P.idBits (j - 1)) (P.waitCap j)
  /-- Replacement storage tables at strict ancestors `2 ≤ j < ℓ₀`. -/
  tbOf : ∀ j, 2 ≤ j → j < ℓ₀ →
    StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound

/-- Splice `p` into `st_pre` at the owning root `P.ancestorAt h1₀ u₀`, every node in
`P.InSubtree ℓ₀ u₀`, and every strict ancestor `(j, P.ancestorAt hlt0.le u₀)` (`2 ≤ j < ℓ₀`),
keeping `topSeed`, `sentCount`, strict-ancestor inner seeds, and all off-spine nodes. -/
@[expose] def rebuildSpliceState {P : TreeSchedule} {ℓ₀ : ℕ} (h1₀ : 1 ≤ ℓ₀)
    (u₀ : Fin (P.numNodes ℓ₀)) (st_pre : P.TreeState)
    (p : RebuildSpliceParts P ℓ₀) : P.TreeState where
  topSeed := st_pre.topSeed
  roots u := if u = P.ancestorAt h1₀ u₀ then p.root else st_pre.roots u
  inner j h2 hlt v :=
    if P.InSubtree ℓ₀ u₀ j v then p.inOf j h2 hlt v
    else if hlt0 : j < ℓ₀ then
      if v = P.ancestorAt hlt0.le u₀ then
        ⟨(st_pre.inner j h2 hlt v).seed, p.wlOf j h2 hlt0, p.tbOf j h2 hlt0⟩
      else st_pre.inner j h2 hlt v
    else st_pre.inner j h2 hlt v
  leaves v := if P.InSubtree ℓ₀ u₀ P.depth v then p.lfOf v else st_pre.leaves v
  sentCount := st_pre.sentCount

/-- `rebuildSpliceState` leaves every off-subtree, non-ancestor inner node equal to `st_pre`. -/
theorem rebuildSpliceState_inner_off {P : TreeSchedule} {ℓ₀ j : ℕ} {h1₀ : 1 ≤ ℓ₀}
    {u₀ : Fin (P.numNodes ℓ₀)} {st_pre : P.TreeState} {p : RebuildSpliceParts P ℓ₀}
    {h2 : 2 ≤ j} {hlt : j < P.depth} {v : Fin (P.numNodes j)}
    (hns : ¬ P.InSubtree ℓ₀ u₀ j v) (hna : ∀ hlt0 : j < ℓ₀, v ≠ P.ancestorAt hlt0.le u₀) :
    (rebuildSpliceState h1₀ u₀ st_pre p).inner j h2 hlt v = st_pre.inner j h2 hlt v := by
  dsimp only [rebuildSpliceState]
  rw [ite_eq_right hns]
  split_ifs with hlt0 hv
  · exact (hna hlt0 hv).elim
  · rfl
  · rfl

/-- `rebuildSpliceState` replaces the waiting list and table at each strict ancestor `2 ≤ j < ℓ₀`
while keeping `st_pre`'s seed. -/
theorem rebuildSpliceState_inner_anc {P : TreeSchedule} {ℓ₀ j : ℕ} {h1₀ : 1 ≤ ℓ₀}
    {u₀ : Fin (P.numNodes ℓ₀)} {st_pre : P.TreeState} {p : RebuildSpliceParts P ℓ₀}
    {h2 : 2 ≤ j} {hlt : j < P.depth} (hlt0 : j < ℓ₀) :
    (rebuildSpliceState h1₀ u₀ st_pre p).inner j h2 hlt (P.ancestorAt hlt0.le u₀) =
      ⟨(st_pre.inner j h2 hlt (P.ancestorAt hlt0.le u₀)).seed,
        p.wlOf j h2 hlt0, p.tbOf j h2 hlt0⟩ := by
  dsimp only [rebuildSpliceState]
  rw [ite_eq_right (show ¬ P.InSubtree ℓ₀ u₀ j (P.ancestorAt hlt0.le u₀) from
      fun ⟨h0j, _⟩ => Nat.not_lt.mpr h0j hlt0),
    dite_eq_left hlt0, ite_eq_left rfl]

/-- The seed assignment of `rebuildSpliceState` equals `g_new` whenever `p`'s root and in-subtree
inner and leaf seeds match `g_new` and `g_new` agrees with `st_pre.seeds` outside `(ℓ₀, u₀)`. -/
theorem rebuildSpliceState_seeds {P : TreeSchedule} {ℓ₀ : ℕ} (h1₀ : 1 ≤ ℓ₀)
    (u₀ : Fin (P.numNodes ℓ₀)) (st_pre : P.TreeState) {g_new : P.SeedAssignment}
    (p : RebuildSpliceParts P ℓ₀)
    (hrt_sd : p.root.seed = g_new.seed 1 (Nat.one_le_of_lt P.two_le_depth) (P.ancestorAt h1₀ u₀))
    (hin_sd : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j v → (p.inOf j h2 hlt v).seed = g_new.seed j hlt.le v)
    (hlf_sd : ∀ v : Fin (P.numNodes P.depth),
      P.InSubtree ℓ₀ u₀ P.depth v → (p.lfOf v).leafMeta.seed = g_new.seed P.depth le_rfl v)
    (hsd_pre : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st_pre.seeds.seed j hj v) :
    (rebuildSpliceState h1₀ u₀ st_pre p).seeds = g_new := by
  ext j hj v
  rcases eq_or_ne j 0 with rfl | h0
  · rw [TreeSchedule.TreeState.seeds_zero]
    exact (st_pre.seeds_zero hj v).symm.trans (hsd_pre 0 hj v fun ⟨hg, _⟩ => by omega).symm
  · rcases eq_or_ne j 1 with rfl | h1'
    · rw [TreeSchedule.TreeState.seeds_one]
      dsimp only [rebuildSpliceState]
      split_ifs with hv
      · rw [hv]
        exact hrt_sd
      · refine (st_pre.seeds_one hj v).symm.trans (hsd_pre 1 hj v fun ⟨hle, ha⟩ => ?_).symm
        have h1e : ℓ₀ = 1 := Nat.le_antisymm hle h1₀
        subst ℓ₀
        exact hv ((P.ancestorAt_refl v).symm.trans (ha.trans (P.ancestorAt_refl u₀).symm))
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [TreeSchedule.TreeState.seeds_inner _ (by omega) hlt hj]
        dsimp only [rebuildSpliceState]
        by_cases hin : P.InSubtree ℓ₀ u₀ j v
        · rw [ite_eq_left hin]
          exact hin_sd j (by omega) hlt v hin
        · rw [ite_eq_right hin]
          have hs : (if hlt0 : j < ℓ₀ then
              if v = P.ancestorAt hlt0.le u₀ then
                (⟨(st_pre.inner j (by omega) hlt v).seed, p.wlOf j (by omega) hlt0,
                  p.tbOf j (by omega) hlt0⟩ : P.InnerNode j)
              else st_pre.inner j (by omega) hlt v
            else st_pre.inner j (by omega) hlt v).seed =
              (st_pre.inner j (by omega) hlt v).seed := by split_ifs <;> rfl
          exact hs.trans ((st_pre.seeds_inner (by omega) hlt hj v).symm.trans
            (hsd_pre j hj v hin).symm)
      · rw [TreeSchedule.TreeState.seeds_depth]
        dsimp only [rebuildSpliceState]
        split_ifs with hin
        · exact hlf_sd v hin
        · exact (st_pre.seeds_depth hj v).symm.trans (hsd_pre P.depth hj v hin).symm

/-- `WellFormedPadded` for `rebuildSpliceState` from `PreSpliceValid` on `st_pre` and semantics on
the owning root, strict ancestors, and rebuilt subtree (`1 ≤ ℓ₀ ≤ depth`). -/
theorem rebuildSpliceState_wf {P : TreeSchedule} {ℓ₀ : ℕ} (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {u₀ : Fin (P.numNodes ℓ₀)} {st_pre : P.TreeState} {g_new : P.SeedAssignment}
    {d' : P.PaddedDict} {sl_mid sl' : Fin P.paddedUniv → ℕ} {p : RebuildSpliceParts P ℓ₀}
    (hsd_eq : (rebuildSpliceState h1₀ u₀ st_pre p).seeds = g_new)
    (hsd_pre : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st_pre.seeds.seed j hj v)
    (hgood : g_new.AllGoodSeeds (P.paddedDom d'))
    (hpre0 : PreSpliceValid scheme st_pre d' sl_mid ℓ₀ hℓ₀ u₀)
    (hbd : ∀ x ∈ P.paddedDom d', 1 ≤ sl' x ∧ sl' x ≤ P.depth)
    (hout : ∀ x, x ∉ P.paddedDom d' → sl' x = 0)
    (hsl_off : ∀ x, g_new.nodeAt ℓ₀ hℓ₀ x ≠ u₀ → sl' x = sl_mid x)
    (hr_sem : NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩)
      le_rfl (Nat.one_le_of_lt P.two_le_depth) (P.ancestorAt h1₀ u₀)
      p.root.table.tableMeta.dom p.root.table.query)
    (hia : ∀ j (h2 : 2 ≤ j) (hlt0 : j < ℓ₀),
      NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩)
        (Nat.one_le_of_lt h2) (hlt0.le.trans hℓ₀) (P.ancestorAt hlt0.le u₀)
        (p.tbOf j h2 hlt0).tableMeta.dom (p.tbOf j h2 hlt0).query ∧
      (p.tbOf j h2 hlt0).tableMeta.dom.card = P.tableCap j)
    (hin_s : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j v →
      NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩)
        (Nat.one_le_of_lt h2) hlt.le v (p.inOf j h2 hlt v).table.tableMeta.dom
        (p.inOf j h2 hlt v).table.query ∧
      (p.inOf j h2 hlt v).table.tableMeta.dom.card = P.tableCap j ∧
      RebuildWaitSem g_new (P.paddedDom d') sl' h2 hlt.le v (p.inOf j h2 hlt v).wait)
    (hlf_s : ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩)
        (Nat.one_le_of_lt P.two_le_depth) le_rfl v (p.lfOf v).dom ((p.lfOf v).query scheme) ∧
      RebuildWaitSem g_new (P.paddedDom d') sl' P.two_le_depth le_rfl v (p.lfOf v).leafMeta.wait)
    (hwa_s : ∀ j (h2 : 2 ≤ j) (hlt0 : j < ℓ₀),
      RebuildWaitSem g_new (P.paddedDom d') sl' h2 (hlt0.le.trans hℓ₀)
        (P.ancestorAt hlt0.le u₀) (p.wlOf j h2 hlt0)) :
    (rebuildSpliceState h1₀ u₀ st_pre p).WellFormedPadded scheme d' sl' := by
  have hpre1 := hpre0.congr_outside
    (fun j hj v hns => (congrArg (fun sa => sa.seed j hj v) hsd_eq).trans (hsd_pre j hj v hns))
    (fun u hns hna => ite_eq_right fun he => by
      rcases Nat.eq_or_lt_of_le h1₀ with rfl | h2₀
      · exact hns ⟨le_rfl, (P.ancestorAt_refl u).trans (he.trans (P.ancestorAt_refl u₀))⟩
      · exact hna h2₀ he)
    (fun _ _ _ => rebuildSpliceState_inner_off) (fun _ hns => ite_eq_right hns)
  refine rebuild_wf_of_presplice hℓ₀ u₀ hsd_eq hgood hpre1 hbd hout hsl_off
    (fun j h1j hjd v hon => ?_) (fun j h2 hlt v hon => ?_) (fun j h2 hjd v hon => ?_)
  · rcases Nat.eq_or_lt_of_le h1j with rfl | h2
    · have hv : v = P.ancestorAt h1₀ u₀ := by
        rcases hon with ⟨hle, ha⟩ | ⟨_, he⟩
        · have h1e : ℓ₀ = 1 := Nat.le_antisymm hle h1₀
          subst ℓ₀
          exact (P.ancestorAt_refl v).symm.trans (ha.trans (P.ancestorAt_refl u₀).symm)
        · exact he
      subst v
      rw [TreeSchedule.TreeState.nodeDom_one,
        funext (TreeSchedule.TreeState.nodeQuery_one scheme _ h1j hjd _)]
      dsimp only [rebuildSpliceState]
      rwa [ite_eq_left rfl]
    · rcases hon with hin | ⟨hlt0, rfl⟩
      · rcases lt_or_eq_of_le hjd with hlt | rfl
        · rw [TreeSchedule.TreeState.nodeDom_inner _ h1j h2 hlt hjd,
            funext (TreeSchedule.TreeState.nodeQuery_inner scheme _ h1j h2 hlt hjd v)]
          dsimp only [rebuildSpliceState]
          rw [ite_eq_left hin]
          exact (hin_s j h2 hlt v hin).1
        · rw [TreeSchedule.TreeState.nodeDom_depth,
            funext (TreeSchedule.TreeState.nodeQuery_depth scheme _ h1j hjd v)]
          dsimp only [rebuildSpliceState]
          rw [ite_eq_left hin]
          exact (hlf_s v hin).1
      · rw [TreeSchedule.TreeState.nodeDom_inner _ h1j h2 (hlt0.trans_le hℓ₀) hjd,
          funext (TreeSchedule.TreeState.nodeQuery_inner scheme _ h1j h2 (hlt0.trans_le hℓ₀) hjd _),
          rebuildSpliceState_inner_anc hlt0]
        exact (hia j h2 hlt0).1
  · rcases hon with hin | ⟨hlt0, rfl⟩
    · obtain ⟨_, hc, _⟩ := hin_s j h2 hlt v hin
      dsimp only [rebuildSpliceState]
      rwa [ite_eq_left hin]
    · rw [rebuildSpliceState_inner_anc hlt0]
      exact (hia j h2 hlt0).2
  · rcases hon with hin | ⟨hlt0, rfl⟩
    · rcases lt_or_eq_of_le hjd with hlt | rfl
      · obtain ⟨_, _, hw⟩ := hin_s j h2 hlt v hin
        rw [TreeSchedule.TreeState.nodeWait_inner _ h2 hlt hjd]
        dsimp only [rebuildSpliceState]
        rwa [ite_eq_left hin]
      · rw [TreeSchedule.TreeState.nodeWait_depth]
        dsimp only [rebuildSpliceState]
        rw [ite_eq_left hin]
        exact (hlf_s v hin).2
    · rw [TreeSchedule.TreeState.nodeWait_inner _ h2 (hlt0.trans_le hℓ₀) hjd,
        rebuildSpliceState_inner_anc hlt0]
      exact hwa_s j h2 hlt0

/-- `waitEntriesOf` of `rebuildSpliceState` matches `stepWaitSubtreeRehash` (`1 ≤ ℓ₀ ≤ depth`). -/
theorem rebuildSpliceState_wait {P : TreeSchedule} {ℓ₀ opMode : ℕ} (h1₀ : 1 ≤ ℓ₀)
    (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)} {st st_pre : P.TreeState}
    {g_new : P.SeedAssignment} {d d' : P.PaddedDict} {key : Fin P.paddedUniv}
    {p : RebuildSpliceParts P ℓ₀}
    (hsd_eq : (rebuildSpliceState h1₀ u₀ st_pre p).seeds = g_new)
    (hkey : st.seeds.nodeAt ℓ₀ hℓ₀ key = u₀)
    (hwe_pre : waitEntriesOf P st_pre =
      if opMode = 2 ∧ 2 ≤ ℓ₀ then
        stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀ u₀.val (st.seeds.idAt ℓ₀ h1₀ hℓ₀ key).val
      else waitEntriesOf P st)
    (hin_we : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j v →
      (p.inOf j h2 hlt v).wait.entries.map (fun q => (q.1.val, q.2.val)) =
        canonSubtreeWaitEntries P g_new (P.paddedDom d') ℓ₀ hℓ₀ u₀ j v.val)
    (hlf_we : ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      (p.lfOf v).leafMeta.wait.entries.map (fun q => (q.1.val, q.2.val)) =
        canonSubtreeWaitEntries P g_new (P.paddedDom d') ℓ₀ hℓ₀ u₀ P.depth v.val)
    (hwa_we : ∀ j (h2 : 2 ≤ j) (hlt0 : j < ℓ₀),
      (p.wlOf j h2 hlt0).entries.map (fun q => (q.1.val, q.2.val)) =
        stepWaitSubtreeRehash P st.seeds g_new (P.paddedDom d) (P.paddedDom d')
          (waitEntriesOf P st) opMode ℓ₀ h1₀ hℓ₀ key j (P.ancestorAt hlt0.le u₀).val) :
    waitEntriesOf P (rebuildSpliceState h1₀ u₀ st_pre p) =
      stepWaitSubtreeRehash P st.seeds (rebuildSpliceState h1₀ u₀ st_pre p).seeds
        (P.paddedDom d) (P.paddedDom d') (waitEntriesOf P st) opMode ℓ₀ h1₀ hℓ₀ key := by
  funext j v
  by_cases hc : 2 ≤ j ∧ j ≤ P.depth ∧ v < P.numNodes j
  · obtain ⟨h2, hj, hv⟩ := hc
    suffices ∀ u : Fin (P.numNodes j),
        waitEntriesOf P (rebuildSpliceState h1₀ u₀ st_pre p) j u.val =
          stepWaitSubtreeRehash P st.seeds (rebuildSpliceState h1₀ u₀ st_pre p).seeds
            (P.paddedDom d) (P.paddedDom d') (waitEntriesOf P st) opMode ℓ₀ h1₀ hℓ₀ key j u.val
      from this ⟨v, hv⟩
    intro u
    by_cases hin : P.InSubtree ℓ₀ u₀ j u
    · rw [hsd_eq, stepWaitSubtreeRehash_inSubtree P st.seeds g_new _ _ _ opMode ℓ₀ h1₀ hℓ₀ key
        h2 hj u (by rwa [hkey]), hkey, waitEntriesOf_eq _ h2 hj u]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [TreeSchedule.TreeState.nodeWait_inner _ h2 hlt hj]
        dsimp only [rebuildSpliceState]
        rw [ite_eq_left hin]
        exact hin_we j h2 hlt u hin
      · rw [TreeSchedule.TreeState.nodeWait_depth]
        dsimp only [rebuildSpliceState]
        rw [ite_eq_left hin]
        exact hlf_we u hin
    · by_cases ha : ∃ hlt0 : j < ℓ₀, u = P.ancestorAt hlt0.le u₀
      · obtain ⟨hlt0, hu⟩ := ha
        rw [waitEntriesOf_eq _ h2 hj u, hu,
          TreeSchedule.TreeState.nodeWait_inner _ h2 (hlt0.trans_le hℓ₀) hj,
          rebuildSpliceState_inner_anc hlt0, hsd_eq]
        exact hwa_we j h2 hlt0
      · have hna : ∀ hlt0 : j < ℓ₀, u ≠ P.ancestorAt hlt0.le u₀ := fun hlt0 hu => ha ⟨hlt0, hu⟩
        rw [stepWaitSubtreeRehash_outside P st.seeds _ _ _ _ opMode ℓ₀ h1₀ hℓ₀ key
          h2 hj u (by rwa [hkey]) (fun hlt0 => by
            rw [hkey]
            exact hna hlt0)]
        obtain ⟨_, _, hw⟩ := TreeSchedule.TreeState.node_congr
          (rebuildSpliceState h1₀ u₀ st_pre p) st_pre (Nat.one_le_of_lt h2) hj u
          (fun h' => by omega) (fun _ _ => rebuildSpliceState_inner_off hin hna)
          (fun he => by
            subst he
            exact ite_eq_right hin)
        rw [waitEntriesOf_eq _ h2 hj u, hw h2, ← waitEntriesOf_eq st_pre h2 hj u, hwe_pre]
        split_ifs
        · exact stepWaitDeleteAt_eq_of_ne_ancestor _ u₀ _ u fun hle => by
            rcases lt_or_eq_of_le hle with hlt0 | rfl
            · exact hna hlt0
            · exact fun he => hin ⟨le_rfl, (P.ancestorAt_refl u).trans
                (he.trans (P.ancestorAt_refl u₀))⟩
        · rfl
  · dsimp only [waitEntriesOf, stepWaitSubtreeRehash]
    rw [dite_eq_right hc, dite_eq_right hc]

/-! ## Section 2: Sibling Root-Pool Agreement and `ℓ₀ = 1` Full-Tree Splice -/

section Lvl1

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Discharge the bounded sibling count and value-row agreement obligation of
`TreeStoreRep.of_rootSubtree_write` and `TreeStoreRep.of_subtree_write` from `m_pre` pool
readback. -/
theorem rebuild_sib_from_pool {w u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {st_pre : (canonicalSchedule h).TreeState} {m_pre : ℕ → ℕ}
    {cnts cnts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    (hpool : SharedRootPoolRep h w cnts vals (coreView h w 0 m_pre .rootPoolDir)
      ((rootPoolValSpan h).get (coreView h w 0 m_pre)))
    (hov : RootPoolOverflowEmpty (canonicalSchedule h) cnts)
    (hrn : ∀ u : Fin ((canonicalSchedule h).numNodes 1),
      RootNodeRep (canonicalSchedule h) w (st_pre.roots u) (cnts u.val)
        (fun f => (rootSpanWith h .seeds u.val f).get (coreView h w 0 m_pre)) (vals u.val))
    (hcnt' : ∀ u < 2 * (canonicalSchedule h).numNodes 1, u ≠ u₁ →
      cnts' u = rootCountsOf (canonicalTreeLayout h w 0).fe m_pre u)
    (hval' : ∀ u < (canonicalSchedule h).numNodes 1, u ≠ u₁ →
      ∀ i < readRootCount (canonicalTreeLayout h w 0).fe m_pre u,
        vals' u i = readPoolSlot (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre
          (poolSlotOf (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre u i)) :
    ∀ u < 2 * (canonicalSchedule h).numNodes 1, u ≠ u₁ →
      cnts' u = cnts u ∧ ∀ i < cnts u, vals' u i = vals u i := by
  have hce := rebuild_rootPool_counts_eq h hU hov hrn
  have hflat := (sharedRootPoolRep_core_iff h hU hV (le_refl _) cnts vals m_pre).mpr hpool
  intro u hu2 hnu
  refine ⟨(hcnt' u hu2 hnu).trans (hce u hu2).symm, fun i hi => ?_⟩
  by_cases hu : u < (canonicalSchedule h).numNodes 1
  · have hcu : cnts u = readRootCount (canonicalTreeLayout h w 0).fe m_pre u :=
      (hce u hu2).trans
        (ite_eq_left (show u < (canonicalTreeLayout h w 0).fe.numRoots from hu))
    obtain ⟨_, hrd, _⟩ := poolSlotOf_spec hflat hu2 hi
    exact (hval' u hu hnu i (lt_of_lt_of_eq hi hcu)).trans hrd
  · exact absurd (lt_of_lt_of_eq hi (hov u (Nat.le_of_not_lt hu) hu2)) (Nat.not_lt_zero _)

private abbrev rbpLvl1Parts {P : TreeSchedule} (st_u : P.TreeState)
    (u₁ : Fin (P.numNodes 1)) : RebuildSpliceParts P 1 :=
  ⟨st_u.roots u₁, st_u.inner, st_u.leaves,
    fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide),
    fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide)⟩

private theorem rbp_lvl1_wf {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_u : P.TreeState} {g_new : P.SeedAssignment} {d' : P.PaddedDict}
    {sl_mid sl_u : Fin P.paddedUniv → ℕ} {u₁ : Fin (P.numNodes 1)}
    (hsd_eq : (rebuildSpliceState le_rfl u₁ st (rbpLvl1Parts st_u u₁)).seeds = g_new)
    (hsd : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree 1 u₁ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hgood' : g_new.AllGoodSeeds (P.paddedDom d'))
    (hpre0 : PreSpliceValid scheme st d' sl_mid 1 (Nat.one_le_of_lt P.two_le_depth) u₁)
    (hsl_bd : ∀ x ∈ g_new.activeAt (P.paddedDom d') 1 (Nat.one_le_of_lt P.two_le_depth) u₁,
      1 ≤ sl_u x ∧ sl_u x ≤ P.depth)
    (hsem_u : ∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v →
      NodeStoreSem g_new (P.paddedDom d') sl_u (fun x => (d' x).getD ⟨0, P.val_pos⟩) h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v))
    (hfull_u : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v → (st_u.inner j h2 hlt v).table.tableMeta.dom.card = P.tableCap j)
    (hwait_u : ∀ j (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u₁ j v →
      RebuildWaitSem g_new (P.paddedDom d') sl_u h2 hjd v (st_u.nodeWait j h2 hjd v)) :
    (rebuildSpliceState le_rfl u₁ st (rbpLvl1Parts st_u u₁)).WellFormedPadded scheme d' (fun x =>
      if x ∈ g_new.activeAt (P.paddedDom d') 1 (Nat.one_le_of_lt P.two_le_depth) u₁
      then sl_u x else sl_mid x) := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let sl' : Fin P.paddedUniv → ℕ := fun x =>
    if x ∈ g_new.activeAt (P.paddedDom d') 1 h1d u₁ then sl_u x else sl_mid x
  have hsl_in {j : ℕ} (h1j : 1 ≤ j) (hjd : j ≤ P.depth) {v : Fin (P.numNodes j)}
      (hin : P.InSubtree 1 u₁ j v) {x : Fin P.paddedUniv}
      (hx : x ∈ g_new.activeAt (P.paddedDom d') j hjd v) : sl' x = sl_u x :=
    ite_eq_left (mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hx).1,
      harvest_nodeAt_of_inSubtree h1j hjd hin (mem_activeAt_iff.mp hx).2⟩)
  have hsem' (j : ℕ) (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j))
      (hin : P.InSubtree 1 u₁ j v) :
      NodeStoreSem g_new (P.paddedDom d') sl' (fun x => (d' x).getD ⟨0, P.val_pos⟩) h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v) :=
    let ⟨hdm, hqr⟩ := hsem_u j h1j hjd v hin
    ⟨hdm.trans (congrArg (Finset.image _) (Finset.filter_congr fun x hx => by
        rw [hsl_in h1j hjd hin hx])),
      fun x hx hsl => hqr x hx ((hsl_in h1j hjd hin hx).symm.trans hsl)⟩
  have hwait' (j : ℕ) (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j))
      (hin : P.InSubtree 1 u₁ j v) :
      RebuildWaitSem g_new (P.paddedDom d') sl' h2 hjd v (st_u.nodeWait j h2 hjd v) :=
    let ⟨hwd, hwl⟩ := hwait_u j h2 hjd v hin
    ⟨hwd.trans (congrArg (Finset.image _) (Finset.filter_congr fun x hx => by
        rw [hsl_in (Nat.one_le_of_lt h2) hjd hin hx])),
      fun x hx hsl => hwl x hx (lt_of_eq_of_lt (hsl_in (Nat.one_le_of_lt h2) hjd hin hx).symm hsl)⟩
  refine rebuildSpliceState_wf le_rfl h1d hsd_eq hsd hgood' hpre0
    (fun x hx => by
      split_ifs with ha
      · exact hsl_bd x ha
      · exact hpre0.storeLvl_bounds x hx)
    (fun x hx => Eq.trans (ite_eq_right fun ha => hx (mem_activeAt_iff.mp ha).1)
      (hpre0.storeLvl_outside x hx))
    (fun x hne => ite_eq_right fun ha => hne (mem_activeAt_iff.mp ha).2)
    ?_ (fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide))
    (fun j h2 hlt v hin => ?_) (fun v hin => ?_)
    (fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide))
  · rw [P.ancestorAt_refl]
    have hs := hsem' 1 le_rfl h1d u₁ (P.inSubtree_refl u₁)
    rwa [st_u.nodeDom_one,
      funext (TreeSchedule.TreeState.nodeQuery_one scheme st_u le_rfl h1d u₁)] at hs
  · have hs := hsem' j (Nat.one_le_of_lt h2) hlt.le v hin
    have hw := hwait' j h2 hlt.le v hin
    rw [st_u.nodeDom_inner _ h2 hlt,
      funext (TreeSchedule.TreeState.nodeQuery_inner scheme st_u (Nat.one_le_of_lt h2)
        h2 hlt hlt.le v)] at hs
    rw [st_u.nodeWait_inner h2 hlt hlt.le] at hw
    exact ⟨hs, hfull_u j h2 hlt v hin, hw⟩
  · have hs := hsem' P.depth h1d le_rfl v hin
    have hw := hwait' P.depth P.two_le_depth le_rfl v hin
    rw [st_u.nodeDom_depth,
      funext (TreeSchedule.TreeState.nodeQuery_depth scheme st_u h1d le_rfl v)] at hs
    rw [st_u.nodeWait_depth] at hw
    exact ⟨hs, hw⟩

/-- Splice a rebuilt level-1 `RootSubtreeRep` (`st_u`, `sl_u`) into `st` at `base = 0` via
`TreeStoreRep.of_rootSubtree_write`, proving `RebuildSpliceOut` for `ℓ₀ = 1` (deriving
`V ≤ 2 ^ w` from `hrep.val_le_two_pow`). -/
theorem rebuild_lvl1_full_splice {w padCard opMode c1 : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st_u : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
    {d d' : (canonicalSchedule h).PaddedDict}
    {storeLvl sl_u : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {key : Fin (canonicalSchedule h).paddedUniv}
    {vals' : ℕ → ℕ → ℕ} {m_pre m₀ mt : ℕ → ℕ}
    (hrep : TreeMemRep h w 0 scheme st padCard m_pre)
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (hd_eq : ∀ y, y ≠ key → d' y = d y)
    (hkey : st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) key = u₁)
    (hgood' : g_new.AllGoodSeeds ((canonicalSchedule h).paddedDom d'))
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hpre_mod : ModifiesStore (preRebuildFp h 1 u₁ u₁.val)
      (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hreb_mod : ModifiesStore (rebuildFp h 1 u₁ u₁.val opMode)
      (coreView h w 0 m₀) (coreView h w 0 mt))
    (hcl' : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mt)
    (hpool' : SharedRootPoolRep h w
      (Function.update (rootCountsOf (canonicalTreeLayout h w 0).fe m_pre) u₁.val c1) vals'
      (coreView h w 0 mt .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mt)))
    (hval' : ∀ u < (canonicalSchedule h).numNodes 1, u ≠ u₁.val →
      ∀ i < readRootCount (canonicalTreeLayout h w 0).fe m_pre u,
        vals' u i = readPoolSlot (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre
          (poolSlotOf (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre u i))
    (hstu_sd : st_u.seeds = g_new)
    (hru' : RootSubtreeRep (canonicalSchedule h) w scheme st_u u₁ c1
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w 0 mt)) (vals' u₁.val))
    (hsl_bd : ∀ x ∈ g_new.activeAt ((canonicalSchedule h).paddedDom d') 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
      1 ≤ sl_u x ∧ sl_u x ≤ (canonicalSchedule h).depth)
    (hsem_u : ∀ j (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u₁ j v →
      NodeStoreSem g_new ((canonicalSchedule h).paddedDom d') sl_u
        (fun x => (d' x).getD ⟨0, (canonicalSchedule h).val_pos⟩) h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v))
    (hfull_u : ∀ j (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u₁ j v →
      (st_u.inner j h2 hlt v).table.tableMeta.dom.card = (canonicalSchedule h).tableCap j)
    (hwait_u : ∀ j (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u₁ j v →
      (st_u.nodeWait j h2 hjd v).dom =
        ((g_new.activeAt ((canonicalSchedule h).paddedDom d') j hjd v).filter
          fun x => sl_u x < j).image (g_new.idAt j (Nat.one_le_of_lt h2) hjd) ∧
      (∀ x ∈ g_new.activeAt ((canonicalSchedule h).paddedDom d') j hjd v, sl_u x < j →
        (st_u.nodeWait j h2 hjd v).lookup (g_new.idAt j (Nat.one_le_of_lt h2) hjd x) =
          some (g_new.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hjd) x)) ∧
      (st_u.nodeWait j h2 hjd v).entries.map (fun p => (p.1.val, p.2.val)) =
        canonSubtreeWaitEntries (canonicalSchedule h) g_new ((canonicalSchedule h).paddedDom d')
          1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ j v.val) :
    RebuildSpliceOut h w padCard 1 opMode le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) scheme st g_new d d' key mt := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let sl_mid : Fin P.paddedUniv → ℕ := fun x =>
    if x = key then (if x ∈ P.paddedDom d' then 1 else 0) else storeLvl x
  have hsd_eq := rebuildSpliceState_seeds le_rfl u₁ st (rbpLvl1Parts st_u u₁)
    (by
      rw [P.ancestorAt_refl]
      exact (st_u.seeds_one h1d u₁).symm.trans (congrArg (fun s => s.seed 1 h1d u₁) hstu_sd))
    (fun j h2 hlt v _ => (st_u.seeds_inner h2 hlt hlt.le v).symm.trans
      (congrArg (fun s => s.seed j hlt.le v) hstu_sd))
    (fun v _ => (st_u.seeds_depth le_rfl v).symm.trans
      (congrArg (fun s => s.seed P.depth le_rfl v) hstu_sd)) hsd
  have hpre0 : PreSpliceValid scheme st d' sl_mid 1 h1d u₁ :=
    PreSpliceValid.of_singleKey_diff hwf h1d hkey hd_eq (fun _ h => ite_eq_right h)
      (fun hk => by
        dsimp only [sl_mid]
        rw [ite_eq_left rfl, ite_eq_left hk]
        exact ⟨le_rfl, h1d⟩)
      (fun hk => by
        dsimp only [sl_mid]
        rw [ite_eq_left rfl, ite_eq_right hk])
      (fun h2 => absurd h2 (by decide)) (fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide))
  have hmod_w := (hpre_mod.mono (preRebuildFp_sub_rootSubtreeWriteFp h u₁) Set.Subset.rfl).trans
    (hreb_mod.mono (rebuildFp_sub_rootSubtreeWriteFp h u₁ opMode) Set.Subset.rfl)
  refine ⟨rebuildSpliceState le_rfl u₁ st (rbpLvl1Parts st_u u₁), _, hsd_eq, rfl, ?_,
    rbp_lvl1_wf hsd_eq hsd hgood' hpre0 hsl_bd hsem_u hfull_u (fun j h2 hjd v hin =>
      let ⟨a, c, _⟩ := hwait_u j h2 hjd v hin
      ⟨a, c⟩),
    rebuildSpliceState_wait le_rfl h1d hsd_eq hkey
      (ite_eq_right (show ¬ (opMode = 2 ∧ 2 ≤ 1) from fun hc => absurd hc.2 (by decide))).symm
      (fun j h2 hlt v hin => ?_) (fun v hin => ?_)
      (fun _ h2 hlt => absurd (h2.trans_lt hlt) (by decide))⟩
  · refine ((treeMemRep_iff_treeStoreRep h hU (le_refl _) scheme st m_pre).mp
      hrep).of_rootSubtree_write u₁ hmod_w ((clmulRep_core_iff h hU (le_refl _) mt).mp hcl')
      rfl rfl (fun _ hne => ite_eq_right fun he => hne (he.trans (P.ancestorAt_refl u₁)))
      (fun _ h2 _ _ hns => rebuildSpliceState_inner_off hns fun hlt =>
        absurd (h2.trans_lt hlt) (by decide))
      (fun _ hns => ite_eq_right hns) fun _ _ hp hov hfor =>
      ⟨_, vals', hpool',
        rebuild_sib_from_pool hU hrep.val_le_two_pow hp hov (fun u => (hfor u).rootNode)
          (fun _ _ hnu => Function.update_of_ne hnu _ _) hval', ?_⟩
    rw [Function.update_self]
    refine ⟨?_, fun b => (hru'.children b).congr_state
      (fun _ _ _ _ hx => ite_eq_left ((P.inSubtree_step_iff u₁ _).mpr (Or.inr ⟨b, hx⟩)))
      (fun _ hx => ite_eq_left ((P.inSubtree_step_iff u₁ _).mpr (Or.inr ⟨b, hx⟩)))⟩
    dsimp only [rebuildSpliceState]
    rw [ite_eq_left (P.ancestorAt_refl u₁).symm]
    exact hru'.rootNode
  · obtain ⟨_, _, e⟩ := hwait_u j h2 hlt.le v hin
    rwa [st_u.nodeWait_inner h2 hlt hlt.le] at e
  · obtain ⟨_, _, e⟩ := hwait_u P.depth P.two_le_depth le_rfl v hin
    rwa [st_u.nodeWait_depth] at e

end Lvl1

/-! ## Section 3: `2 ≤ ℓ₀ ≤ depth` Pre-State Bundle, `ExtTabValid`, and Kept-Slot Owners -/

/-- Split an external-table index `r < extLen` into a drained index `r < wLen` or the fresh
`opMode = 1` slot `r = wLen`. -/
theorem rebuild_ext_idx_cases {extLen wLen opMode r : ℕ}
    (hlen : extLen = wLen + if opMode = 1 then 1 else 0) (hr : r < extLen) :
    r < wLen ∨ (opMode = 1 ∧ r = wLen) := by
  by_cases hop1 : opMode = 1
  · rw [hlen, ite_eq_left hop1] at hr
    exact (Nat.lt_succ_iff_lt_or_eq.mp hr).imp_right (And.intro hop1)
  · rw [hlen, ite_eq_right hop1, Nat.add_zero] at hr
    exact Or.inl hr

section Ge2

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Post-sampling adaptation of `PrePassGe2PreState` bundling `m_pre`, delete-prefix,
waiting-list, and drained external-table invariants for `2 ≤ ℓ₀ ≤ depth` at `base = 0` (no
`Memory.WellFormed` on `m_pre`). -/
structure RebuildGe2PreBundle (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w padCard ℓ₀ extLen opMode : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st_pre : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (vals_pre : ℕ → ℕ → ℕ) (ys : List (Fin (canonicalSchedule h).paddedUniv))
    (m_pre m₀ : ℕ → ℕ) : Prop where
  /-- Flat-memory tree representation of the pre-drain state `st_pre` in `m_pre` at `base = 0`. -/
  tree_rep : TreeMemRep h w 0 scheme st_pre padCard m_pre
  /-- Padded well-formedness of the pre-update state `st` for `(d, storeLvl)`. -/
  wf_padded : st.WellFormedPadded scheme d storeLvl
  /-- Single-key update mode relating `d`, `d'`, `key`, and `opMode ∈ {1, 2, 3}`. -/
  mode : RebuildFullMode (canonicalSchedule h) d d' key opMode
  /-- The updated `key` routes to `u₀` at level `ℓ₀` under `st.seeds`. -/
  key_node : st.seeds.nodeAt ℓ₀ hℓ₀ key = u₀
  /-- The newly sampled seed assignment `g_new` is good on `P.paddedDom d'`. -/
  good_new : g_new.AllGoodSeeds ((canonicalSchedule h).paddedDom d')
  /-- At `opMode = 2`, `st_pre` satisfies `DeletePreSplicePost`. -/
  prefix_del : opMode = 2 →
    DeletePreSplicePost scheme st st_pre d storeLvl sl_pre key h2₀ hℓ₀
  /-- At `opMode ≠ 2`, no delete prefix ran, so `(st_pre, sl_pre) = (st, storeLvl)`. -/
  prefix_keep : opMode ≠ 2 → st_pre = st ∧ sl_pre = storeLvl
  /-- Pre-pass and sampling modify `coreView` from `m_pre` to `m₀` only inside `preRebuildFp`. -/
  pre_mod : ModifiesStore
    (preRebuildFp h ℓ₀ u₀ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val)
    (coreView h w 0 m_pre) (coreView h w 0 m₀)
  /-- Logical root-pool values `vals_pre` match `m_pre` pool-slot readback on active roots. -/
  vals_agree : ∀ u < (canonicalSchedule h).numNodes 1,
    ∀ i < readRootCount (canonicalTreeLayout h w 0).fe m_pre u,
      vals_pre u i = readPoolSlot (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre
        (poolSlotOf (rootPoolEnv (canonicalTreeLayout h w 0).fe) m_pre u i)
  /-- `ys` contains precisely the `rebuildPreDom` keys in `(ℓ₀, u₀)` stored above level `ℓ₀`. -/
  ys_toFinset :
    let P := canonicalSchedule h
    ys.toFinset = (st_pre.seeds.activeAt (rebuildPreDom P d key opMode) ℓ₀ hℓ₀ u₀).filter
      fun k => sl_pre k < ℓ₀
  /-- Level-`ℓ₀` IDs of `ys` match `st_pre`'s waiting list at `(ℓ₀, u₀)` in entry order. -/
  ys_ids : ys.map (st_pre.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀) =
    (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).entries.map Prod.fst
  /-- External-table length equals `ys.length`, plus one fresh slot at `opMode = 1`. -/
  extLen_eq : extLen = ys.length + if opMode = 1 then 1 else 0
  /-- The first `ys.length` external-table entries in `m₀` record the drained slots of `ys`. -/
  drained_ext : DrainedExtPrefix h w 0 ℓ₀ hℓ₀ st_pre vals_pre m_pre m₀ u₀ sl_pre
    (fun k => (d k).getD ⟨0, (canonicalSchedule h).val_pos⟩) ys
  /-- At `opMode = 1`, entry `ys.length` points to the fresh level-1 slot `readRootCount m_pre`. -/
  fresh_ext : opMode = 1 →
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀
    readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁.val u₀.val) m₀ ys.length =
      ⟨1, readRootCount (canonicalTreeLayout h w 0).fe m_pre u₁.val, 0, 0⟩

/-- Unified strict-ancestor semantic summary of `st_pre` and `sl_pre` across `opMode ∈ {1, 2, 3}`
at `2 ≤ ℓ₀ ≤ depth`. -/
structure RebuildAncSem {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st st_pre : P.TreeState) (d d' : P.PaddedDict) (sl_pre : Fin P.paddedUniv → ℕ)
    (ℓ₀ opMode : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (key : Fin P.paddedUniv) : Prop where
  /-- Sentinel count of `st_pre` matches `st`. -/
  sent_eq : st_pre.sentCount = st.sentCount
  /-- Every key in `rebuildPreDom` has `sl_pre` in `[1, P.depth]`. -/
  sl_bd : ∀ x ∈ rebuildPreDom P d key opMode, 1 ≤ sl_pre x ∧ sl_pre x ≤ P.depth
  /-- Every key outside `rebuildPreDom` has `sl_pre = 0`. -/
  sl_out : ∀ x, x ∉ rebuildPreDom P d key opMode → sl_pre x = 0
  /-- Exactly `P.nLow ℓ₀` keys of `rebuildPreDom` in `(ℓ₀, u₀)` are stored at levels `≥ ℓ₀`. -/
  sub_card : ((st.seeds.activeAt (rebuildPreDom P d key opMode) ℓ₀ hℓ₀ u₀).filter
    fun x => ℓ₀ ≤ sl_pre x).card = P.nLow ℓ₀
  /-- Storage-table domain at every node of level `1 ≤ j < ℓ₀` matches `sl_pre = j`. -/
  dom_eq : ∀ j (h1 : 1 ≤ j) (hlt : j < ℓ₀) (v : Fin (P.numNodes j)),
    st_pre.nodeDom j h1 (hlt.le.trans hℓ₀) v =
      ((st.seeds.activeAt (rebuildPreDom P d key opMode) j (hlt.le.trans hℓ₀) v).filter
        fun x => sl_pre x = j).image (st.seeds.idAt j h1 (hlt.le.trans hℓ₀))
  /-- Storage-table queries at levels `1 ≤ j < ℓ₀` return `(quotAt, d x)` for `sl_pre x = j`. -/
  query_eq : ∀ j (h1 : 1 ≤ j) (hlt : j < ℓ₀) (v : Fin (P.numNodes j))
      (x : Fin P.paddedUniv) (vx : Fin P.valBound),
    x ∈ rebuildPreDom P d key opMode → d x = some vx →
    st.seeds.nodeAt j (hlt.le.trans hℓ₀) x = v → sl_pre x = j →
    st_pre.nodeQuery scheme j h1 (hlt.le.trans hℓ₀) v
      (st.seeds.idAt j h1 (hlt.le.trans hℓ₀) x) =
      some (st.seeds.quotAt j h1 (hlt.le.trans hℓ₀) x, vx)
  /-- Every strict-ancestor inner table (`2 ≤ j < ℓ₀`) is full at capacity `P.tableCap j`. -/
  inner_full : ∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀),
    (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table.tableMeta.dom.card =
      P.tableCap j
  /-- Waiting-list domain at every node of level `2 ≤ j < ℓ₀` matches `sl_pre < j`. -/
  wait_dom : ∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀) (v : Fin (P.numNodes j)),
    (st_pre.nodeWait j h2 (hlt.le.trans hℓ₀) v).dom =
      ((st.seeds.activeAt (rebuildPreDom P d key opMode) j (hlt.le.trans hℓ₀) v).filter
        fun x => sl_pre x < j).image (st.seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀))
  /-- `waitEntriesOf P st_pre` equals `stepWaitDeleteAt` at `opMode = 2` and `st`'s otherwise. -/
  we_pre : waitEntriesOf P st_pre =
    if opMode = 2 ∧ 2 ≤ ℓ₀ then
      stepWaitDeleteAt P (waitEntriesOf P st) ℓ₀ u₀.val
        (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ key).val
    else waitEntriesOf P st
  /-- `PreSpliceValid` holds on `st_pre` for `d'` with a level map matching `sl_pre` off `key`. -/
  pre_splice : ∃ sl_mid : Fin P.paddedUniv → ℕ,
    (∀ x, x ≠ key → sl_mid x = sl_pre x) ∧
    PreSpliceValid scheme st_pre d' sl_mid ℓ₀ hℓ₀ u₀

private theorem rbp_anc_sem_keep {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d d' : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    {ℓ₀ opMode : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} {key : Fin P.paddedUniv}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (hmode : RebuildFullMode P d d' key opMode) (hop2 : opMode ≠ 2)
    (hkey : st.seeds.nodeAt ℓ₀ hℓ₀ key = u₀) :
    RebuildAncSem scheme st st d d' storeLvl ℓ₀ opMode h2₀ hℓ₀ u₀ key := by
  have hSp : rebuildPreDom P d key opMode = P.paddedDom d := ite_eq_right hop2
  refine ⟨rfl, fun x hx => hwf.storeLvl_bounds x (hSp ▸ hx),
    fun x hx => hwf.storeLvl_outside x (hSp ▸ hx),
    hSp.symm ▸ TreeSchedule.TreeState.subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀,
    fun j h1 hlt v => hSp.symm ▸ hwf.dom_eq j h1 (hlt.le.trans hℓ₀) v,
    fun j h1 hlt v x vx _ => hwf.query_eq_of_storeLvl j h1 (hlt.le.trans hℓ₀) v x vx,
    fun j h2 hlt => hwf.inner_full j h2 (hlt.trans_le hℓ₀) _,
    fun j h2 hlt v => hSp.symm ▸ hwf.wait_dom_eq j h2 (hlt.le.trans hℓ₀) v,
    (ite_eq_right (show ¬ (opMode = 2 ∧ 2 ≤ ℓ₀) from fun hc => hop2 hc.1)).symm, ?_⟩
  rcases hmode with ⟨_, hnk, v, rfl⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩
  · exact ⟨Function.update storeLvl key 1, fun _ h => Function.update_of_ne h _ _,
      PreSpliceValid.of_insertFresh hwf hnk v hℓ₀ hkey⟩
  · exact (hop2 h2).elim
  · exact ⟨storeLvl, fun _ _ => rfl, PreSpliceValid.of_singleKey_diff hwf hℓ₀ hkey
      (fun _ _ => rfl) (fun _ _ => rfl) (hwf.storeLvl_bounds key) (hwf.storeLvl_outside key)
      (fun _ => TreeSchedule.TreeState.subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀)
      fun j h2 hlt => (TreeSchedule.ValidStoreLvl.of_wellFormedPadded hwf).inner_card j h2
        (hlt.trans_le hℓ₀) _⟩

variable {w padCard ℓ₀ len extLen opMode c1 : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {h2₀ : 2 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st st_pre : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
  {d d' : (canonicalSchedule h).PaddedDict}
  {storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {key : Fin (canonicalSchedule h).paddedUniv}
  {vals_pre : ℕ → ℕ → ℕ} {ys : List (Fin (canonicalSchedule h).paddedUniv)} {m_pre m₀ : ℕ → ℕ}

/-- The pre-drain state `st_pre` retains `st`'s seed assignment. -/
theorem RebuildGe2PreBundle.seeds_eq
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀) :
    st_pre.seeds = st.seeds := by
  by_cases hop2 : opMode = 2
  · exact (b.prefix_del hop2).seeds_eq
  · rw [(b.prefix_keep hop2).1]

/-- The drained external-key list `ys` has no duplicates. -/
theorem RebuildGe2PreBundle.ys_nodup
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀) :
    ys.Nodup :=
  List.Nodup.of_map _
    (Eq.mpr (congrArg List.Nodup b.ys_ids) (st_pre.nodeWait ℓ₀ h2₀ hℓ₀ u₀).nodup_fst)

/-- Extract `RebuildAncSem` from `RebuildGe2PreBundle` across `opMode ∈ {1, 2, 3}`. -/
theorem rebuild_anc_sem
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀) :
    RebuildAncSem scheme st st_pre d d' sl_pre ℓ₀ opMode h2₀ hℓ₀ u₀ key := by
  let P := canonicalSchedule h
  by_cases hop2 : opMode = 2
  · have hdel := b.prefix_del hop2
    have hwe := waitEntriesOf_deletePrefix_eq b.wf_padded h2₀ hℓ₀
      hdel.st_post_of_some hdel.st_post_of_none
    have hd' : d' = Function.update d key none := by
      rcases b.mode with ⟨h', _⟩ | ⟨_, _, he⟩ | ⟨h', _⟩
      · omega
      · exact he
      · omega
    have hSp : rebuildPreDom P d key opMode = (P.paddedDom d).erase key := ite_eq_left hop2
    have hps := hdel.preSplice
    rw [b.key_node] at hps hwe
    refine ⟨hdel.sentCount_eq,
      fun x hx => hps.storeLvl_bounds x (by rwa [P.paddedDom_update_none, ← hSp]),
      fun x hx => hps.storeLvl_outside x (by rwa [P.paddedDom_update_none, ← hSp]),
      by
        have hs := hps.subtree_card h2₀
        rwa [b.seeds_eq, P.paddedDom_update_none, ← hSp] at hs,
      fun j h1 hlt v => (hdel.below_dom_eq j h1 hlt v).trans (by rw [hSp]),
      fun j h1 hlt v x vx hx hdx hnx hsl => hdel.below_query_eq j h1 hlt v x vx
        ((Function.update_of_ne (Finset.ne_of_mem_erase
          (show x ∈ (P.paddedDom d).erase key by rwa [← hSp])) none d).trans hdx) hnx hsl,
      fun j h2 hlt => ?_,
      fun j h2 hlt v => (hdel.below_wait_dom_eq j h2 hlt v).trans (by rw [hSp]),
      hwe.trans (ite_eq_left (And.intro hop2 h2₀)).symm,
      ⟨sl_pre, fun _ _ => rfl, by rwa [hd']⟩⟩
    have hd := hdel.below_dom_eq j (Nat.one_le_of_lt h2) hlt (P.ancestorAt hlt.le u₀)
    rw [st_pre.nodeDom_inner _ h2 (hlt.trans_le hℓ₀)] at hd
    rw [hd, Finset.card_image_of_injOn]
    · have hc := hps.inner_card_ancestors j h2 hlt
      rwa [b.seeds_eq, P.paddedDom_update_none] at hc
    · exact (st.seeds.injOn_idAt_activeAt b.wf_padded.goodSeeds (Nat.one_le_of_lt h2)
        (hlt.le.trans hℓ₀) _).mono (Finset.coe_subset.mpr fun x hx =>
          let ⟨hxS, hxn⟩ := mem_activeAt_iff.mp (Finset.mem_filter.mp hx).1
          mem_activeAt_iff.mpr ⟨Finset.mem_of_mem_erase hxS, hxn⟩)
  · obtain ⟨hst, hsl⟩ := b.prefix_keep hop2
    subst st_pre
    subst sl_pre
    exact rbp_anc_sem_keep h2₀ hℓ₀ b.wf_padded b.mode hop2 b.key_node

/-- Derive `extLen + P.nLow ℓ₀ = #(g_new.activeAt (P.paddedDom d') ℓ₀ u₀)` and `ExtTabValid` at
`m₀` from `RebuildGe2PreBundle`. -/
theorem rebuild_ge2_ext_valid
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀)
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    extLen + P.nLow ℓ₀ = (g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card ∧
    ExtTabValid P (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁.val u₀.val) ℓ₀
      (prePassCounts fe opMode u₁.val m_pre u₁.val) extLen m₀ := by
  intro P fe u₁
  have h1₀ := Nat.one_le_of_lt h2₀
  have hsem := rebuild_anc_sem b
  obtain ⟨_, _, _, hSp_sub, _, _⟩ := rebuild_mode_dom b.mode
  obtain ⟨_, hact_eq, _, _⟩ := rebuild_anc_congr hsd
  let S_pre := rebuildPreDom P d key opMode
  have hys_add : ys.length + P.nLow ℓ₀ = (st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀) (p := fun k => sl_pre k < ℓ₀)
    simp only [Nat.not_lt] at hpart
    rw [← List.toFinset_card_of_nodup b.ys_nodup, b.ys_toFinset, b.seeds_eq, ← hsem.sub_card]
    exact hpart
  have hnew_card : (g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card =
      (st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).card + if opMode = 1 then 1 else 0 := by
    rw [hact_eq hℓ₀]
    dsimp only [S_pre, rebuildPreDom]
    rcases b.mode with ⟨rfl, hnk, v, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (by decide : (1 : ℕ) ≠ 2), ite_eq_left rfl, P.paddedDom_update_some,
        ← b.key_node, st.seeds.activeAt_insert_self, b.key_node,
        Finset.card_insert_of_notMem (fun ha => hnk (mem_activeAt_iff.mp ha).1)]
    · rw [ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 1), P.paddedDom_update_none,
        Nat.add_zero]
    · rw [ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_eq_right (by decide : (3 : ℕ) ≠ 1),
        Nat.add_zero]
  have hext_add : extLen + P.nLow ℓ₀ = (g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card := by
    rw [b.extLen_eq, hnew_card, ← hys_add]
    omega
  have hext_dl : extLen ≤ 2 * P.delta ℓ₀ + 2 := by
    have hhi : (g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀).card ≤ P.nHigh ℓ₀ :=
      (g_new.load_bounds_of_allGoodSeeds b.good_new hℓ₀ u₀).2
    have hwc : P.nHigh ℓ₀ - P.nLow ℓ₀ = 2 * P.delta ℓ₀ := P.nHigh_sub_nLow h1₀ hℓ₀
    omega
  have hbase := extTabValid_of_drained (S_dom := S_pre) h1₀ hℓ₀ u₀
    (fun m h1m hm_lt => by
      rw [b.seeds_eq]
      exact (st.seeds.injOn_idAt_activeAt b.wf_padded.goodSeeds h1m (hm_lt.le.trans hℓ₀) _).mono
        (Finset.coe_subset.mpr fun x hx =>
          mem_activeAt_iff.mpr ⟨hSp_sub (mem_activeAt_iff.mp hx).1, (mem_activeAt_iff.mp hx).2⟩))
    b.ys_nodup ((Nat.le_add_right _ _).trans (b.extLen_eq.symm.le.trans hext_dl))
    (fun y hy => (Finset.mem_filter.mp (b.ys_toFinset ▸ List.mem_toFinset.mpr hy)).1)
    b.drained_ext
  refine ⟨hext_add, ?_⟩
  rw [prePassCounts_self (fe := fe) u₁.isLt]
  by_cases hop1 : opMode = 1
  · have hlen : extLen = ys.length + 1 := b.extLen_eq.trans (by rw [ite_eq_left hop1])
    rw [ite_eq_left hop1, hlen]
    exact prePass_extTabValid_snoc_fresh h2₀ (hlen.symm.le.trans hext_dl) hbase (b.fresh_ext hop1)
  · rw [ite_eq_right hop1, Nat.add_zero, b.extLen_eq, ite_eq_right hop1, Nat.add_zero]
    exact hbase

/-- The unplaced external-item set `rebuildUext g_new xk h2₀` has cardinality `extLen` whenever
`extLen + P.nLow ℓ₀` matches the active-set size enumerated by `xk`. -/
theorem rebuild_uext_card {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc hv : Fin len → ℕ}
    {s₀ s_p1 : Memory.State} (h2₀ : 2 ≤ ℓ₀)
    (hext_add : extLen + (canonicalSchedule h).nLow ℓ₀ = (g_new.activeAt S ℓ₀ hℓ₀ u₀).card)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g_new.activeAt S ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g_new ℓ₀ hℓ₀ u₀ xk oc hv s₀ c1 s_p1) :
    (rebuildUext g_new xk h2₀).card = extLen :=
  Nat.add_right_cancel <| (hp1.ext_items h2₀).1.trans <|
    (Finset.card_fin len).symm.trans <|
      (Finset.card_image_of_injective Finset.univ hxk_inj).symm.trans <|
        (congrArg Finset.card hxk_img).trans hext_add.symm

/-- Every occupied root or strict-ancestor inner slot of `st_pre` outside the drained external
table is owned by an active `rebuildPreDom` key routed outside `(ℓ₀, u₀)`. -/
theorem rebuild_kept_owners
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁.val 0
    let S_pre := rebuildPreDom P d key opMode
    (∀ s < readRootCount fe m_pre u₁.val,
      (∀ r < extLen, (readExtEntry dec m₀ r).jExt = 1 → (readExtEntry dec m₀ r).sExt ≠ s) →
      ∃ x ∈ st.seeds.activeAt S_pre 1 (Nat.one_le_of_lt P.two_le_depth) u₁,
        sl_pre x = 1 ∧ st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ ∧
        (st.seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x).val =
          readRootKey fe m_pre u₁.val s) ∧
    (∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀) (sl : Fin (P.tableCap j)) (id : Fin (2 ^ P.idBits j)),
      (∀ r < extLen, (readExtEntry dec m₀ r).jExt = j → (readExtEntry dec m₀ r).sExt ≠ sl.val) →
      (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table.tableMeta.slots sl =
        some id →
      ∃ x ∈ st.seeds.activeAt S_pre j (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀),
        sl_pre x = j ∧ st.seeds.nodeAt ℓ₀ hℓ₀ x ≠ u₀ ∧
        st.seeds.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) x = id) := by
  intro P fe u₁ dec S_pre
  have hsem := rebuild_anc_sem b
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hys_le : ys.length ≤ extLen := (Nat.le_add_right _ _).trans_eq b.extLen_eq.symm
  have hmem_ys {x : Fin P.paddedUniv} (hxS : x ∈ S_pre) (hxu : st.seeds.nodeAt ℓ₀ hℓ₀ x = u₀)
      (hsl : sl_pre x < ℓ₀) : ∃ r, ∃ hr : r < ys.length, ys[r]'hr = x := by
    have hm : x ∈ ys.toFinset := by
      rw [b.ys_toFinset, b.seeds_eq]
      exact Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr ⟨hxS, hxu⟩, hsl⟩
    exact List.getElem_of_mem (List.mem_toFinset.mp hm)
  refine ⟨fun s hs hnr => ?_, fun j h2 hlt sl id hnr hsl_eq => ?_⟩
  · obtain ⟨_, hcore, hq⟩ := b.tree_rep.rootRep
    let k : Fin (2 ^ P.idBits 1) := ⟨readRootKey fe m_pre u₁.val s, readBitsAt_lt _ _ _ _ _⟩
    have hms : rootMapOf fe m_pre u₁.val k.val = some s :=
      (rootMapPrefix_eq_some_iff (hcore.key_inj u₁.val u₁.isLt)).mpr ⟨hs, rfl⟩
    have hkd : k ∈ st_pre.nodeDom 1 le_rfl h1d u₁ := by
      rw [st_pre.nodeDom_one]
      exact (mem_dom_iff_isSome_of_query_map (hq u₁ k)).mpr (Option.isSome_iff_exists.mpr ⟨s, hms⟩)
    rw [hsem.dom_eq 1 le_rfl h2₀ u₁] at hkd
    obtain ⟨x, hxf, hxk⟩ := Finset.mem_image.mp hkd
    obtain ⟨hxa, hx1⟩ := Finset.mem_filter.mp hxf
    refine ⟨x, hxa, hx1, fun hxu => ?_, congrArg Fin.val hxk⟩
    obtain ⟨r, hr, hrx⟩ := hmem_ys (mem_activeAt_iff.mp hxa).1 hxu (lt_of_eq_of_lt hx1 h2₀)
    have hdi := b.drained_ext r hr
    rw [hrx] at hdi
    obtain ⟨sE, _, hme, _, hre⟩ := hdi.lvl1_case hx1
    rw [b.seeds_eq, hxk] at hme
    exact hnr r (hr.trans_le hys_le) (congrArg ExtEntry.jExt hre)
      ((congrArg ExtEntry.sExt hre).trans (Option.some.inj (hme.symm.trans hms)))
  · have hkd : id ∈ st_pre.nodeDom j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀)
        (P.ancestorAt hlt.le u₀) := by
      rw [st_pre.nodeDom_inner _ h2 (hlt.trans_le hℓ₀), StorageTableMeta.mem_dom_iff]
      exact ⟨sl, hsl_eq⟩
    rw [hsem.dom_eq j (Nat.one_le_of_lt h2) hlt] at hkd
    obtain ⟨x, hxf, hxk⟩ := Finset.mem_image.mp hkd
    obtain ⟨hxa, hxj⟩ := Finset.mem_filter.mp hxf
    refine ⟨x, hxa, hxj, fun hxu => ?_, hxk⟩
    obtain ⟨r, hr, hrx⟩ := hmem_ys (mem_activeAt_iff.mp hxa).1 hxu (lt_of_eq_of_lt hxj hlt)
    have hdi : DrainedExtInfo h w 0 ℓ₀ hℓ₀ st_pre vals_pre m_pre m₀ u₀ r x
        ((d x).getD ⟨0, P.val_pos⟩) j := by
      have hd0 := b.drained_ext r hr
      rwa [hrx, hxj] at hd0
    obtain ⟨sE, hsE, hse, _, hre⟩ := hdi.inner_case h2
    rw [b.seeds_eq, hxk] at hse
    have hss := (st_pre.inner j h2 (hlt.trans_le hℓ₀)
      (P.ancestorAt hlt.le u₀)).table.tableMeta.inj_slots ⟨sE, hsE⟩ sl id hse hsl_eq
    exact hnr r (hr.trans_le hys_le) (congrArg ExtEntry.jExt hre)
      ((congrArg ExtEntry.sExt hre).trans (congrArg Fin.val hss))

end Ge2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
