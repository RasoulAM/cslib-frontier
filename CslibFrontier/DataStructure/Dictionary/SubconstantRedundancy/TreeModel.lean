/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Params
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeDelete
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeRehash

/-!
# Pure Multi-Level Subconstant-Redundancy Dictionary Tree Model

This module is an **intermediate pure-model step toward `#5349`** serving as the top-level entry
point for the pure multi-level dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and
Renfei Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key*
([LiLiangYuZhou2024, Section 5, Sections 5.1–5.6];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 25–36 / printed pp. 24–35).

It publicly re-exports the parameter schedule and `infoBits + O(R)` bit budget (`Params.lean`),
pure node-level storage structures and Section 5.6 metadata separation (`StorageNode.lean`),
sentinel-padded routing (`TreeRouting.lean`), tree invariants and Section 5.6 DFS subtree metadata
(`TreeCore.lean`), canonical tree construction and good-seed existence (`TreeBuild.lean`),
root-to-leaf `query` and `rawOverwrite` (`TreeQuery.lean`), normal-path insertion
(`TreeInsert.lean`), `Algorithm 3` (`deleteAndGetQuotient`, PDF p. 31 / printed p. 30,
`TreeDelete.lean`), and this formalization's deterministic subtree-splicing construction based on
`Algorithm 4`, lines 6–10, under supplied validated seeds (`PreSpliceValid`, `SplicePost`,
`rehashSubtreeOfPre`, `rehashSubtreeInsert`, PDF pp. 31 and 34 / printed pp. 30 and 33,
`TreeRehash.lean`; `rehashSubtreeOfPre` draws spliced subtree components from a whole-domain
canonical build and can rebuild strict ancestors, which `Algorithm 4`'s pseudocode does not
specify, and locality is stated as equality of returned `TreeState` components).

In addition, this file provides:
1. Original post-deletion subtree-splicing construction (`rehashSubtreeDelete`), combining an
   `Algorithm 3` prefix step above `ℓ₀` with `rehashSubtreeOfPre` under replacement seeds validated
   solely on `(P.paddedDom d).erase z`.
2. Internal single-key padded updates `rawInsertFresh` and `rawDeleteMem` combining the normal
   root-to-leaf update path (`normalInsertFresh`, `normalDeleteMem`) with direct post-update
   localized subtree splicing (`rehashSubtreeInsert`, `rehashSubtreeDelete`) under their
   fresh-key / member-key raw contracts.
3. The external dictionary interface `TreeSchedule.initTree`, `TreeState.insert`, and
   `TreeState.delete` maintaining sentinel padding (`|S_padded| ∈ {cap - 1, cap}`, `Section 4,
   Footnote 5`, PDF p. 12 / printed p. 11; `Section 5`, PDF p. 26 / printed p. 25) and satisfying
   the exact `Dictionary.State` `Function.update` laws (`query_initTree`, `query_insert`,
   `query_delete`). On valid (`WellFormed`) states, absent external `delete` and capacity-rejected
   fresh external `insert` are guarded no-ops; arbitrary malformed states and raw-helper calls
   carry no blanket no-op guarantee.

## Formalization adaptations and explicit scope boundaries

* **Clamped redundancy (`effRedundancy`)**: clamps `R` internally to
  `min R (max 1 (n / max 256 (2 ^ log* n)))` (`Section 5`, PDF p. 26 / printed p. 25) so inverse
  redundancy `r ≥ max 256 (2 ^ log* n)` holds across all `n / log₂ ^ 0.1 n ≤ R ≤ n` without
  inflating `thresholdN`.
* **Small-node child-router regime switch (`NodeSeeds.lean`)**: nodes with
  `FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ` use
  `FeistelPerm.ChildRouterSeed` (`DoubleTabulation`), while deeper nodes with
  `P.nLow ℓ < FeistelPerm.childRouterThreshold P.epsInv P.alphaInv` switch to exact `(2 * m)`-wise
  `Cslib.Probability.trinomialPolyHash` (`m = FeistelPerm.childRouterHalfInd (P.nHigh ℓ) = O(1)`,
  adapting `[LiLiangYuZhou2024, Sections 5.1 & 5.4, Claim B.2]`, PDF pp. 27, 32–33, 41 /
  printed pp. 26, 31–32, 40).
* **Out of scope (tracked in `#5349`)**: uniform seed sampling, failed-seed rejection, recursive
  `Algorithm 4` resampling, randomized `OracleComp` operation histories, Claim 5.4 multi-step seed
  survival, Lemma 5.3 expected rehashing work bounds (`initTree`, `TreeState.insert`, and
  `TreeState.delete` here are pure mathematical `noncomputable` specifications selecting validated
  seeds via `Classical.choose`), Word-RAM `Memory.Prog` compilation and lookup-table realization,
  Section 4 small-parameter variable-length adapter trees (`R < n / log₂ ^ 0.1 n`), strong history
  independence, dynamic capacity resizing in `|S|`, and super-polynomial key universes
  (`U > n ^ (1 + α_max)`).

## Main definitions

* `TreeSchedule.TreeState.rehashSubtreeDelete`: post-deletion subtree-splicing construction
  (`Algorithm 3` prefix step + `rehashSubtreeOfPre`) under seeds validated solely on
  `(P.paddedDom d).erase z`.
* `TreeSchedule.TreeState.DeletePreSplicePost`: pure pre-splice postcondition for the `2 ≤ ℓ₀`
  prefix-deletion state after removing the deleted or popped key from `WaitingList(ℓ₀, u₀)`.
* `TreeSchedule.TreeState.LocalizedSubtreeRepair`: localized repair postcondition witness (stating
  equality of returned `TreeState` components off `InSubtree ℓ₀ u₀` and off strict ancestors)
  shared by `wellFormedPadded_rawInsertFresh` and `wellFormedPadded_rawDeleteMem`.
* `TreeSchedule.TreeState.rawInsertFresh`, `TreeSchedule.TreeState.rawDeleteMem`: internal padded
  fresh insertion and member deletion with localized subtree seed repair.
* `TreeSchedule.initTree`, `TreeSchedule.TreeState.insert`, `TreeSchedule.TreeState.delete`:
  external dictionary initialization, insertion, and deletion.

## Main results

* `TreeSchedule.TreeState.rehashSubtreeDelete_spec`: bundled `SplicePost` preservation and
  returned-state-component equality for `rehashSubtreeDelete`.
* `TreeSchedule.TreeState.rehashSubtreeDelete_preSplice_spec`: exposes the `2 ≤ ℓ₀` prefix-deletion
  witness key, `deleteAndGetQuotient` payload, and `DeletePreSplicePost` (including exact
  `rehashSubtreeOfPre = rehashSubtreeDelete` equality across all valid replacement seeds).
* `TreeSchedule.TreeState.wellFormedPadded_rawInsertFresh`,
  `TreeSchedule.TreeState.wellFormedPadded_rawDeleteMem`: internal `WellFormedPadded` preservation
  and localized subtree seed- and node-preservation clauses.
* `TreeSchedule.wellFormed_initTree`, `TreeSchedule.query_initTree`: initialization correctness.
* `TreeSchedule.TreeState.wellFormed_insert`, `TreeSchedule.TreeState.query_insert`,
  `TreeSchedule.TreeState.wellFormed_delete`, `TreeSchedule.TreeState.query_delete`: invariant
  preservation and `Function.update` lookup specifications.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.Probability
open Finset
open scoped TreeSchedule TreeSchedule.SeedAssignment

namespace TreeSchedule

/-! ## Section 1: Localized post-deletion splice (`rehashSubtreeDelete`) -/

namespace TreeState

variable {P : TreeSchedule}

/-- Whether `seeds` has a failing node seed at level `ℓ` on `S'`. -/
@[expose] def hasBadSeedOn (seeds : P.SeedAssignment) (S' : Finset (Fin P.paddedUniv))
    (ℓ : ℕ) : Prop :=
  ∃ hℓ : ℓ ≤ P.depth, ∃ w : Fin (P.numNodes ℓ),
    ¬ P.IsGoodNodeSeed ℓ (seeds.seed ℓ hℓ w) (seeds.primSetAt S' ℓ hℓ w)

/-- If `seeds` was good on `S_cur`, `S'` differs from `S_cur` only at `z`, and some level-`ℓ₀` node
fails on `S'`, then `z`'s level-`ℓ₀` node fails on `S'`. -/
theorem not_isGoodNodeSeed_at_changed {seeds : P.SeedAssignment}
    {S_cur S' : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv}
    (hgood : seeds.AllGoodSeeds S_cur)
    (hdiff_z : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ y = z)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {w_bad : Fin (P.numNodes ℓ₀)}
    (hw_bad : ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ w_bad) (seeds.primSetAt S' ℓ₀ hℓ₀ w_bad)) :
    ¬ P.IsGoodNodeSeed ℓ₀ (seeds.seed ℓ₀ hℓ₀ (seeds.nodeAt ℓ₀ hℓ₀ z))
      (seeds.primSetAt S' ℓ₀ hℓ₀ (seeds.nodeAt ℓ₀ hℓ₀ z)) := by
  rcases eq_or_ne w_bad (seeds.nodeAt ℓ₀ hℓ₀ z) with rfl | hwz
  · exact hw_bad
  · have hact_eq := seeds.activeAt_eq_of_off_subtree_diff hℓ₀
      (fun y => (hdiff_z y).elim Or.inl fun hy => Or.inr (congrArg (seeds.nodeAt ℓ₀ hℓ₀) hy))
      hℓ₀ w_bad (fun ⟨_, hanc⟩ => hwz (P.ancestorAt_refl w_bad ▸ hanc)) (fun _ => by omega)
    exact absurd (by simpa only [SeedAssignment.primSetAt, hact_eq] using hgood.2 ℓ₀ hℓ₀ w_bad)
      hw_bad

/-- When `#S'` lies in `[nLow 0, nHigh 0]` and `seeds` fails `AllGoodSeeds S'`, there is a level
`ℓ` satisfying `hasBadSeedOn seeds S' ℓ`. -/
theorem exists_hasBadSeedOn_of_not_allGoodSeeds {seeds : P.SeedAssignment}
    {S' : Finset (Fin P.paddedUniv)} (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (hnot_good : ¬ seeds.AllGoodSeeds S') :
    ∃ ℓ, hasBadSeedOn seeds S' ℓ := by
  by_contra hno
  exact hnot_good ⟨hcard', fun ℓ hℓ w => Classical.byContradiction fun hn => hno ⟨ℓ, hℓ, w, hn⟩⟩

section DeleteSplice

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  {st st_mid : P.TreeState} {d : P.PaddedDict} {storeLvl storeLvl_mid : Fin P.paddedUniv → ℕ}

private theorem deletePrefixPost_storeLvl_bounds (hwf : st.WellFormedPadded scheme d storeLvl)
    {m : ℕ} {hm : m ≤ P.depth} {y : Fin P.paddedUniv}
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl storeLvl_mid m hm y)
    {w : Fin P.paddedUniv} (hw : w ∈ (P.paddedDom d).erase y) :
    1 ≤ storeLvl_mid w ∧ storeLvl_mid w ≤ P.depth := by
  by_cases hle : storeLvl w ≤ m
  · exact ⟨(hpost.storeLvl_le_bounds w hw hle).1, (hpost.storeLvl_le_bounds w hw hle).2.trans hm⟩
  · exact hpost.storeLvl_gt_eq w hw (not_le.mp hle) ▸ hwf.storeLvl_bounds w (mem_of_mem_erase hw)

private theorem preSpliceValid_deleteMem_le_one (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (hnot2 : ¬ 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀) :
    PreSpliceValid scheme st (Function.update d z none) (Function.update storeLvl z 0)
      ℓ₀ hℓ₀ u₀ :=
  PreSpliceValid.of_singleKey_diff hwf hℓ₀ hu₀
    (fun _ hy => Function.update_of_ne hy none d)
    (fun _ hy => Function.update_of_ne hy 0 storeLvl)
    (fun hz => False.elim (notMem_erase z (P.paddedDom d) (P.paddedDom_update_none d z ▸ hz)))
    (fun _ => Function.update_self ..)
    (fun h2 => False.elim (hnot2 h2))
    (fun _ h2 hjlt => False.elim (hnot2 (by omega)))

private theorem ancestor_loads_gt_nLow_of_delete {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)}
    (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀) {seeds' : P.SeedAssignment}
    (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
    (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z)) {j : ℕ} (hj : j ≤ ℓ₀) :
    P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans hℓ₀) (P.ancestorAt hj u₀)).card := by
  have hlo := (seeds'.load_bounds_of_allGoodSeeds hgood' (hj.trans hℓ₀) (P.ancestorAt hj u₀)).1
  rw [SeedAssignment.activeAt_congr_ancestors ((P.paddedDom d).erase z) (hj.trans hℓ₀) _
      fun i hi => houtside i (hi.le.trans (hj.trans hℓ₀)) _ fun ⟨hg, _⟩ => by omega,
    SeedAssignment.activeAt, filter_erase] at hlo
  exact hlo.trans_lt (card_erase_lt_of_mem (SeedAssignment.mem_activeAt_iff.mpr
    ⟨hz, by rw [← hu₀, st.seeds.ancestorAt_nodeAt hj hℓ₀ z]⟩))

private theorem preSpliceValid_of_deletePrefix (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    {y_del : Fin P.paddedUniv} (hny0 : st.seeds.nodeAt ℓ₀ hℓ₀ y_del = u₀)
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl storeLvl_mid (ℓ₀ - 1) (by omega) y_del)
    {storeLvl₁ : Fin P.paddedUniv → ℕ}
    (hbds₁ : ∀ w ∈ (P.paddedDom d).erase z, 1 ≤ storeLvl₁ w ∧ storeLvl₁ w ≤ P.depth)
    (hout₁ : ∀ w ∉ (P.paddedDom d).erase z, storeLvl₁ w = 0)
    (hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun w => ℓ₀ ≤ storeLvl₁ w).card = P.nLow ℓ₀)
    (hagree_off : ∀ w, w ≠ z → w ≠ y_del → storeLvl₁ w = storeLvl_mid w)
    (hbelow_zy : ∀ j, 2 ≤ j → j ≤ ℓ₀ - 1 → storeLvl_mid z ≠ j ∧ storeLvl₁ y_del ≠ j) :
    PreSpliceValid scheme st_mid (Function.update d z none) storeLvl₁ ℓ₀ hℓ₀ u₀ := by
  have hdom' := P.paddedDom_update_none d z
  have hact_off {k} (hk : st.seeds.nodeAt ℓ₀ hℓ₀ k = u₀) {j} (hj : j ≤ P.depth) (w)
      (hsub : ¬ P.InSubtree ℓ₀ u₀ j w) (hanc : ∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) :
      st.seeds.activeAt ((P.paddedDom d).erase k) j hj w =
        st.seeds.activeAt (P.paddedDom d) j hj w :=
    st.seeds.activeAt_eq_of_off_subtree_diff hℓ₀ (fun _ => by grind) hj w hsub hanc
  have hzy_off {j} (hj : j ≤ P.depth) {w} (hsub : ¬ P.InSubtree ℓ₀ u₀ j w)
      (hanc : ∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) {x} (hnx : st.seeds.nodeAt j hj x = w) :
      x ≠ z ∧ x ≠ y_del :=
    ⟨fun h => st.seeds.nodeAt_ne_of_off_subtree hℓ₀ hu₀ hj hsub hanc (h ▸ hnx),
      fun h => st.seeds.nodeAt_ne_of_off_subtree hℓ₀ hny0 hj hsub hanc (h ▸ hnx)⟩
  have hfilt_off {j} (hj : j ≤ P.depth) (w) (hsub : ¬ P.InSubtree ℓ₀ u₀ j w)
      (hanc : ∀ hlt : j < ℓ₀, w ≠ P.ancestorAt hlt.le u₀) {f : Fin P.paddedUniv → ℕ}
      (p : ℕ → Prop) [DecidablePred p]
      (hp : ∀ x, x ≠ z → x ≠ y_del → (p (f x) ↔ p (storeLvl₁ x))) :
      ((st.seeds.activeAt (P.paddedDom d) j hj w).filter fun x => p (f x)) =
        (st.seeds.activeAt ((P.paddedDom d).erase z) j hj w).filter fun x => p (storeLvl₁ x) :=
    hact_off hu₀ hj w hsub hanc ▸ filter_congr fun x hx =>
      let ⟨hxz, hxy⟩ := hzy_off hj hsub hanc (SeedAssignment.mem_activeAt_iff.mp hx).2
      hp x hxz hxy
  exact
    { storeLvl_bounds := fun w hw => hbds₁ w (hdom' ▸ hw)
      storeLvl_outside := fun w hw => hout₁ w (hdom' ▸ hw)
      subtree_card := fun _ => by simpa only [hpost.seeds_eq, hdom'] using hsub₁
      inner_card_ancestors := fun j h2 hjlt => by
        have hlt : j < P.depth := hjlt.trans_le hℓ₀
        have ⟨_, _⟩ := hbelow_zy j h2 (by omega)
        have := hout₁ z (notMem_erase _ _)
        have := hpost.storeLvl_zero_z
        have heq : ((st.seeds.activeAt ((P.paddedDom d).erase z) j hlt.le
              (P.ancestorAt hjlt.le u₀)).filter (storeLvl₁ · = j)) =
            (st.seeds.activeAt ((P.paddedDom d).erase y_del) j hlt.le
              (P.ancestorAt hjlt.le u₀)).filter (storeLvl_mid · = j) := Finset.ext fun x => by
          have := hagree_off x
          simp only [mem_filter, SeedAssignment.mem_activeAt_iff, mem_erase]
          grind
        rw [hpost.seeds_eq, hdom', heq, ← card_image_of_injOn
            ((st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hlt.le _).mono fun _ hx => by
              simp only [mem_coe, mem_filter, SeedAssignment.mem_activeAt_iff, mem_erase] at hx ⊢
              exact ⟨hx.1.1.2, hx.1.2⟩),
          ← hpost.le_dom_eq j (by omega) (by omega) _,
          nodeDom_inner st_mid (by omega) h2 hlt hlt.le]
        exact hpost.le_inner_full j h2 hlt (by omega) _
      dom_eq_off := fun j hj1 hj w hsub hanc => by
        rw [hpost.seeds_eq, hdom']
        by_cases hj_le : j ≤ ℓ₀ - 1
        · rw [hpost.le_dom_eq j hj1 hj_le w, hact_off hny0 hj w hsub hanc,
            hfilt_off hj w hsub hanc (· = j) fun x hxz hxy => by rw [hagree_off x hxz hxy]]
        · rw [hpost.above_dom_eq j hj1 hj (by omega) w, hwf.dom_eq j hj1 hj w,
            hfilt_off hj w hsub hanc (· = j) fun x hxz hxy => by
              rw [hagree_off x hxz hxy, (hpost.storeLvl_iff hwf hxy (by omega)).1]]
      query_eq_off := fun j hj1 hj w hsub hanc x vx hdx hnx hslx => by
        rw [hpost.seeds_eq] at hnx ⊢
        obtain ⟨hxz, hxy⟩ := hzy_off hj hsub hanc hnx
        rw [Function.update_of_ne hxz] at hdx
        rw [hagree_off x hxz hxy] at hslx
        by_cases hj_le : j ≤ ℓ₀ - 1
        · exact hpost.le_query_eq j hj1 hj_le w x vx (by rwa [Function.update_of_ne hxy]) hnx hslx
        · exact (hpost.above_query_eq j hj1 hj (by omega) w _).trans
            (hwf.query_eq_of_storeLvl j hj1 hj w x vx hdx hnx
              ((hpost.storeLvl_iff hwf hxy (by omega)).1.mp hslx))
      inner_full_off := fun j hj2 hlt w _ _ =>
        nodeDom_inner st_mid (by omega) hj2 hlt hlt.le w ▸ hpost.card_nodeDom hwf hj2 hlt w
      wait_dom_eq_off := fun j hj2 hj w hsub hanc => by
        rw [hpost.seeds_eq, hdom']
        by_cases hj_le : j ≤ ℓ₀ - 1
        · rw [hpost.le_wait_dom_eq j hj2 hj_le w, hact_off hny0 hj w hsub hanc,
            hfilt_off hj w hsub hanc (· < j) fun x hxz hxy => by rw [hagree_off x hxz hxy]]
        · rw [hpost.above_wait_eq j hj2 hj (by omega) w, hwf.wait_dom_eq j hj2 hj w,
            hfilt_off hj w hsub hanc (· < j) fun x hxz hxy => by
              rw [hagree_off x hxz hxy, (hpost.storeLvl_iff hwf hxy (by omega)).2]]
      wait_lookup_eq_off := fun j hj2 hj w hsub hanc x hx hslx => by
        rw [hpost.seeds_eq] at hx ⊢
        rw [hdom', hact_off hu₀ hj w hsub hanc] at hx
        obtain ⟨hxz, hxy⟩ := hzy_off hj hsub hanc (SeedAssignment.mem_activeAt_iff.mp hx).2
        rw [hagree_off x hxz hxy] at hslx
        by_cases hj_le : j ≤ ℓ₀ - 1
        · exact hpost.le_wait_lookup_eq j hj2 hj_le w x (by rwa [hact_off hny0 hj w hsub hanc]) hslx
        · rw [hpost.above_wait_eq j hj2 hj (by omega) w]
          exact hwf.wait_lookup_eq j hj2 hj w x hx
            ((hpost.storeLvl_iff hwf hxy (by omega)).2.mp hslx) }

private noncomputable def deletePreMidState
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) : P.TreeState :=
  let u_prev := P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀
  let w_list := st.nodeWait ℓ₀ h2₀ hℓ₀ u₀
  match w_list.lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) with
  | some z_id_prev =>
    (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega) u_prev z_id_prev).1
  | none =>
    if hne : w_list.dom.Nonempty then
      (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega) u_prev (w_list.pop hne).1.2).1
    else st

private structure DeletePreMidSpec
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st st_mid : P.TreeState) (d : P.PaddedDict) (storeLvl sl_mid : Fin P.paddedUniv → ℕ)
    (z : Fin P.paddedUniv) (ℓ₀ : ℕ) (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) : Prop where
  pre : PreSpliceValid scheme st_mid (Function.update d z none) sl_mid ℓ₀ hℓ₀ u₀
  seeds_eq : st_mid.seeds = st.seeds
  sentCount_eq : st_mid.sentCount = st.sentCount
  untouched_roots : ∀ u₁ : Fin (P.numNodes 1),
    (∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le u₀) → st_mid.roots u₁ = st.roots u₁
  untouched_inner : ∀ {j : ℕ} (h2 : 2 ≤ j) (hlt : j < P.depth) (w : Fin (P.numNodes j)),
    (∀ hlt₀ : j < ℓ₀, w ≠ P.ancestorAt hlt₀.le u₀) → st_mid.inner j h2 hlt w = st.inner j h2 hlt w
  leaves_eq : st_mid.leaves = st.leaves
  prefix_post : ∃ (y : Fin P.paddedUniv) (sl : Fin P.paddedUniv → ℕ),
    y ∈ st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀ ∧ storeLvl y < ℓ₀ ∧
    DeletePrefixPost scheme st st_mid d storeLvl sl (ℓ₀ - 1) (by omega) y ∧
    sl_mid = Function.update (Function.update sl y ℓ₀) z 0 ∧
    (∀ zPrev, (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) =
      some zPrev → y = z) ∧
    ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) = none →
      ∃ hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty,
        st.seeds.idAt ℓ₀ (by omega) hℓ₀ y = ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).popEntry hne).1 ∧
        st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y =
          ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).popEntry hne).2)

private theorem deletePreMidSpec_of_post {sl sl_mid : Fin P.paddedUniv → ℕ}
    {z : Fin P.paddedUniv} {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} {y : Fin P.paddedUniv} (id_prev : Fin (2 ^ P.idBits (ℓ₀ - 1)))
    (hmid : st_mid = (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
      (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) id_prev).1)
    (hpre : PreSpliceValid scheme st_mid (Function.update d z none) sl_mid ℓ₀ hℓ₀ u₀)
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl sl (ℓ₀ - 1) (by omega) y)
    (hy_act : y ∈ st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀) (hsly : storeLvl y < ℓ₀)
    (hsl_eq : sl_mid = Function.update (Function.update sl y ℓ₀) z 0)
    (hsome : ∀ zPrev, (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) =
      some zPrev → y = z)
    (hnone : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) = none →
      ∃ hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty,
        st.seeds.idAt ℓ₀ (by omega) hℓ₀ y = ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).popEntry hne).1 ∧
        st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y =
          ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).popEntry hne).2) :
    DeletePreMidSpec scheme st st_mid d storeLvl sl_mid z ℓ₀ h2₀ hℓ₀ u₀ := by
  subst hmid
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hm_lt_d : ℓ₀ - 1 < P.depth := hm_lt0.trans_le hℓ₀
  obtain ⟨hrt_u, hin_u, hlf_u⟩ := st.deleteAndGetQuotient_untouched scheme (ℓ₀ - 1) (by omega)
    hm_lt_d.le (P.ancestorAt hm_lt0.le u₀) id_prev
  exact
    { pre := hpre, seeds_eq := hpost.seeds_eq, sentCount_eq := hpost.sentCount_eq
      untouched_roots := fun u₁ hu₁ =>
        hrt_u u₁ (P.ancestorAt_trans (by omega : 1 ≤ ℓ₀ - 1) hm_lt0.le u₀ ▸ hu₁ (by omega))
      untouched_inner := fun {j} hj2 hjlt w hw =>
        hin_u hj2 hjlt w fun hjm => P.ancestorAt_trans hjm hm_lt0.le u₀ ▸ hw (by omega)
      leaves_eq := hlf_u hm_lt_d
      prefix_post := ⟨y, sl, hy_act, hsly, hpost, hsl_eq, hsome, hnone⟩ }

private theorem deletePreMid_spec_pop (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card)
    (hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) = none)
    (hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) ((st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).pop hne).1.2).1
        d storeLvl sl₁ z ℓ₀ h2₀ hℓ₀ u₀ := by
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hslz_ge := hwf.nodeWait_lookup_none h2₀ hℓ₀ (SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hu₀⟩)
    hlk
  obtain ⟨y₀, vy₀, hy₀_act, hdy₀, hsly₀_lt, hy₀_id, hy₀_lk⟩ :=
    hwf.nodeWait_pop_spec h2₀ hℓ₀ u₀ hne
  obtain ⟨hy₀_in, hny₀⟩ := SeedAssignment.mem_activeAt_iff.mp hy₀_act
  obtain ⟨_, _, sl_mid, hpost⟩ := deleteAndGetQuotient_spec hwf (ℓ₀ - 1) (by omega)
    (hm_lt0.trans_le hℓ₀).le (P.ancestorAt hm_lt0.le u₀) y₀ vy₀ hdy₀
    (by rw [← hny₀, st.seeds.ancestorAt_nodeAt hm_lt0.le hℓ₀ y₀]) (by omega) hloads_prev
  rw [hy₀_lk] at hpost
  have hyz : y₀ ≠ z := fun h => absurd (h ▸ hsly₀_lt) (not_lt.mpr hslz_ge)
  let sl₁ := Function.update (Function.update sl_mid y₀ ℓ₀) z 0
  have hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      (ℓ₀ ≤ sl₁ ·)).card = P.nLow ℓ₀ := by
    let F := (st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀).filter (ℓ₀ ≤ storeLvl ·)
    rw [show ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter (ℓ₀ ≤ sl₁ ·)) =
          Insert.insert y₀ (F.erase z) from Finset.ext fun w => by
        have := fun hwy => (hpost.storeLvl_iff hwf (w := w) hwy hm_lt0).2
        grind,
      card_insert_of_notMem (by grind : y₀ ∉ F.erase z),
      card_erase_add_one (by grind : z ∈ F), subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀]
  refine ⟨sl₁, deletePreMidSpec_of_post h2₀ hℓ₀ _ rfl
    (preSpliceValid_of_deletePrefix hwf h2₀ hℓ₀ hu₀ hny₀ hpost
      (fun w hw => by
        obtain ⟨hwz, hwS⟩ := mem_erase.mp hw
        rcases eq_or_ne w y₀ with rfl | hwy
        · simp [sl₁, hwz, hℓ₀, Nat.one_le_of_lt h2₀]
        · simpa only [sl₁, Function.update_of_ne hwz, Function.update_of_ne hwy] using
            deletePrefixPost_storeLvl_bounds hwf hpost (mem_erase.mpr ⟨hwy, hwS⟩))
      (fun w _ => by
        have := hpost.storeLvl_outside w
        grind)
      hsub₁ (fun _ _ _ => by grind)
      (fun j _ hj => by
        have := (hpost.storeLvl_iff hwf (Ne.symm hyz) hm_lt0).2
        grind)) hpost hy₀_act hsly₀_lt rfl
    (fun _ h => (Option.some_ne_none _ (h.symm.trans hlk)).elim)
    (fun _ => ⟨hne, hy₀_id, hy₀_lk⟩)⟩

private theorem deletePreMid_spec_inWait (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    {u₀ : Fin (P.numNodes ℓ₀)} (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card)
    {z_id_prev : Fin (2 ^ P.idBits (ℓ₀ - 1))}
    (hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) =
      some z_id_prev) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st
        (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
          (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀) z_id_prev).1
        d storeLvl sl₁ z ℓ₀ h2₀ hℓ₀ u₀ := by
  have hm_lt0 : ℓ₀ - 1 < ℓ₀ := by omega
  have hz_act : z ∈ st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ u₀ :=
    SeedAssignment.mem_activeAt_iff.mpr ⟨hz, hu₀⟩
  obtain ⟨hslz_lt, hz_prev_eq⟩ := hwf.nodeWait_lookup_some h2₀ hℓ₀ hz_act hlk
  obtain ⟨vz, hdz⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d z).mp hz)
  obtain ⟨_, _, sl₁, hpost⟩ := deleteAndGetQuotient_spec hwf (ℓ₀ - 1) (by omega)
    (hm_lt0.trans_le hℓ₀).le (P.ancestorAt hm_lt0.le u₀) z vz hdz
    (by rw [← hu₀, st.seeds.ancestorAt_nodeAt hm_lt0.le hℓ₀ z]) (by omega) hloads_prev
  rw [hz_prev_eq] at hpost
  have hsub₁ : ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
      fun w => ℓ₀ ≤ sl₁ w).card = P.nLow ℓ₀ :=
    (congrArg card (Finset.ext fun w => by
      have := fun hwz => (hpost.storeLvl_iff hwf (w := w) hwz hm_lt0).2
      grind)).trans (subtree_stored_card_eq_nLow hwf h2₀ hℓ₀ u₀)
  exact ⟨sl₁, deletePreMidSpec_of_post h2₀ hℓ₀ z_id_prev rfl
    (preSpliceValid_of_deletePrefix (storeLvl₁ := sl₁) hwf h2₀ hℓ₀ hu₀ hu₀ hpost
      (fun _ => deletePrefixPost_storeLvl_bounds hwf hpost)
      hpost.storeLvl_outside hsub₁ (fun _ _ _ => rfl)
      (fun _ h2 _ => ⟨hpost.storeLvl_zero_z.symm ▸ by omega,
        hpost.storeLvl_zero_z.symm ▸ by omega⟩)) hpost hz_act hslz_lt
    (by rw [Function.update_idem, ← hpost.storeLvl_zero_z, Function.update_eq_self])
    (fun _ _ => rfl) (fun h => (Option.some_ne_none _ (hlk.symm.trans h)).elim)⟩

private theorem deletePreMidState_spec (hwf : st.WellFormedPadded scheme d storeLvl)
    (z : Fin P.paddedUniv) (hz : z ∈ P.paddedDom d) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (u₀ : Fin (P.numNodes ℓ₀)) (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
    (hloads : ∀ j, 2 ≤ j → (hj : j ≤ ℓ₀) →
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans hℓ₀)
        (P.ancestorAt hj u₀)).card) :
    ∃ sl₁ : Fin P.paddedUniv → ℕ,
      DeletePreMidSpec scheme st (deletePreMidState scheme st z h2₀ hℓ₀ u₀) d storeLvl sl₁ z ℓ₀
        h2₀ hℓ₀ u₀ := by
  have hloads_prev : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (hj : j ≤ ℓ₀ - 1),
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans (by omega))
        (P.ancestorAt hj (P.ancestorAt (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀))).card := fun j hj2 hj =>
    P.ancestorAt_trans hj (by omega : ℓ₀ - 1 ≤ ℓ₀) u₀ ▸ hloads j hj2 (hj.trans (by omega))
  dsimp only [deletePreMidState]
  rcases hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) with
    _ | z_id_prev
  · have hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom.Nonempty := hwf.nodeWait_dom_nonempty h2₀ hℓ₀ <|
      P.ancestorAt_refl u₀ ▸ hloads ℓ₀ h2₀ le_rfl
    simpa only [dite_eq_left hne] using
      deletePreMid_spec_pop hwf hz h2₀ hℓ₀ hu₀ hloads_prev hlk hne
  · exact deletePreMid_spec_inWait hwf hz h2₀ hℓ₀ hu₀ hloads_prev hlk

end DeleteSplice

section RehashDelete

variable {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
  (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
  (hwf : st.WellFormedPadded scheme d storeLvl)
  (z : Fin P.paddedUniv) (hz : z ∈ P.paddedDom d)
  {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
  (hu₀ : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)
  (seeds' : P.SeedAssignment)
  (houtside : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ u₀ j w → seeds'.seed j hj w = st.seeds.seed j hj w)
  (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z))

/-- Intermediate pure-model step toward `#5349`: this formalization's post-deletion
subtree-splicing construction combining an `Algorithm 3` prefix step (`deleteAndGetQuotient`) above
`ℓ₀` with `rehashSubtreeOfPre` (based on `Algorithm 4`, lines 6–10, under caller-supplied validated
seeds; [LiLiangYuZhou2024, Sections 5.3 & 5.5], PDF pp. 31 and 34 / printed pp. 30 and 33). Takes
`InSubtree ℓ₀ u₀` (`u₀ = st.seeds.nodeAt ℓ₀ hℓ₀ z`) components from a whole-domain canonical build
and rebuilds the `ℓ₀ - 1` strict ancestor nodes onto `Function.update d z none` under replacement
seeds `seeds'` validated solely on `(P.paddedDom d).erase z`, returning identical `TreeState`
components at all other nodes. Uniform seed sampling, failed-seed rejection, and recursive
resampling remain out of scope (`#5349`). -/
noncomputable def rehashSubtreeDelete : P.TreeState :=
  if h2₀ : 2 ≤ ℓ₀ then
    let st_mid := deletePreMidState scheme st z h2₀ hℓ₀ u₀
    have hspec := Classical.choose_spec (deletePreMidState_spec hwf z hz h2₀ hℓ₀ u₀ hu₀
      fun _ _ hj => ancestor_loads_gt_nLow_of_delete hz hℓ₀ hu₀ houtside hgood' hj)
    st_mid.rehashSubtreeOfPre hspec.pre seeds'
      (fun j hj w hnot => hspec.seeds_eq ▸ houtside j hj w hnot)
      ((P.paddedDom_update_none d z).symm ▸ hgood')
  else
    st.rehashSubtreeOfPre (preSpliceValid_deleteMem_le_one hwf h2₀ hℓ₀ hu₀) seeds' houtside
      ((P.paddedDom_update_none d z).symm ▸ hgood')

/-- Intermediate pure-model specification step toward `#5349`: `rehashSubtreeDelete` satisfies
`SplicePost` on `Function.update d z none` (preservation and equality of returned `TreeState`
components off `InSubtree ℓ₀ u₀` and off `u₀`'s strict ancestor path). -/
theorem rehashSubtreeDelete_spec :
    SplicePost scheme st
      (st.rehashSubtreeDelete hwf z hz hℓ₀ u₀ hu₀ seeds' houtside hgood')
      (Function.update d z none) ℓ₀ u₀ seeds' := by
  dsimp only [rehashSubtreeDelete]
  split_ifs with h2₀
  · have hspec := Classical.choose_spec (deletePreMidState_spec hwf z hz h2₀ hℓ₀ u₀ hu₀
      fun _ _ hj => ancestor_loads_gt_nLow_of_delete hz hℓ₀ hu₀ houtside hgood' hj)
    have hsp := (deletePreMidState scheme st z h2₀ hℓ₀ u₀).rehashSubtreeOfPre_spec hspec.pre seeds'
      (fun j hj w hnot => hspec.seeds_eq ▸ houtside j hj w hnot)
      ((P.paddedDom_update_none d z).symm ▸ hgood')
    exact ⟨hsp.sentCount.trans hspec.sentCount_eq, hsp.seeds, hsp.wellFormedPadded,
      fun u₁ hsub hanc => (hsp.untouched_roots u₁ hsub hanc).trans (hspec.untouched_roots u₁ hanc),
      fun h2 hlt w hsub hanc =>
        (hsp.untouched_inner h2 hlt w hsub hanc).trans (hspec.untouched_inner h2 hlt w hanc),
      fun w hsub => (hsp.untouched_leaves w hsub).trans (congrFun hspec.leaves_eq w)⟩
  · exact st.rehashSubtreeOfPre_spec _ seeds' houtside _

end RehashDelete

private theorem ne_of_not_inSubtree {ℓ₀ j : ℕ} {u₀ : Fin (P.numNodes ℓ₀)}
    {v : Fin (P.numNodes j)} (hsub : ¬ P.InSubtree ℓ₀ u₀ j v) :
    ∀ heq : j = ℓ₀, heq ▸ v ≠ u₀
  | rfl, rfl => hsub (P.inSubtree_refl _)

private theorem activeAt_filter_erase_swap {seeds : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {sl : Fin P.paddedUniv → ℕ}
    {z y : Fin P.paddedUniv} {ℓ₀ j : ℕ} (hjd : j ≤ P.depth) (v : Fin (P.numNodes j))
    (hslz : y ≠ z → ℓ₀ ≤ sl z) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ k, ℓ₀ ≤ k → ¬ p k) :
    (seeds.activeAt (S.erase y) j hjd v).filter (fun x => p (sl x)) =
      (seeds.activeAt (S.erase z) j hjd v).filter
        (fun x => p (Function.update (Function.update sl y ℓ₀) z 0 x)) := by
  ext x
  simp only [mem_filter, SeedAssignment.mem_activeAt_iff, mem_erase]
  grind

/-- Pure postcondition for the `2 ≤ ℓ₀ ≤ P.depth` prefix-deletion state `st_post` obtained by
running `deleteAndGetQuotient` at `ℓ₀ - 1` on `z` (when present in `WaitingList(ℓ₀, u₀)`) or on the
popped head of `WaitingList(ℓ₀, u₀)`, and removing that key from `WaitingList(ℓ₀, u₀)` before
splicing `InSubtree ℓ₀ u₀` ([LiLiangYuZhou2024, Sections 5.3 & 5.5, Algorithms 3–4]). -/
structure DeletePreSplicePost
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st st_post : P.TreeState) (d : P.PaddedDict)
    (storeLvl storeLvl_pre : Fin P.paddedUniv → ℕ)
    (z : Fin P.paddedUniv) {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth) : Prop where
  /-- All node seeds remain equal to `st.seeds`. -/
  seeds_eq : st_post.seeds = st.seeds
  /-- Active sentinel count is unchanged. -/
  sentCount_eq : st_post.sentCount = st.sentCount
  /-- `(st_post, Function.update d z none, storeLvl_pre)` satisfies `PreSpliceValid` at
  `(ℓ₀, nodeAt ℓ₀ z)`. -/
  preSplice : PreSpliceValid scheme st_post (Function.update d z none) storeLvl_pre ℓ₀ hℓ₀
    (st.seeds.nodeAt ℓ₀ hℓ₀ z)
  /-- Splicing `st_post` with any valid replacement seeds equals `st.rehashSubtreeDelete`. -/
  rehash_eq : ∀ (hwfp : st.WellFormedPadded scheme d storeLvl) (hz : z ∈ P.paddedDom d)
    (seeds' : P.SeedAssignment)
    (hout : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) j v → seeds'.seed j hj v = st.seeds.seed j hj v)
    (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z)),
    st_post.rehashSubtreeOfPre preSplice seeds'
      (fun j hj v hnot => seeds_eq ▸ hout j hj v hnot)
      ((P.paddedDom_update_none d z).symm ▸ hgood') =
      st.rehashSubtreeDelete hwfp z hz hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) rfl seeds' hout hgood'
  /-- Storage domains at levels `1 ≤ j < ℓ₀` match `storeLvl_pre = j` on `(P.paddedDom d).erase z`.
  -/
  below_dom_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < ℓ₀) (v : Fin (P.numNodes j)),
    st_post.nodeDom j hj1 (hjm.le.trans hℓ₀) v =
      ((st.seeds.activeAt ((P.paddedDom d).erase z) j (hjm.le.trans hℓ₀) v).filter
        fun x => storeLvl_pre x = j).image (st.seeds.idAt j hj1 (hjm.le.trans hℓ₀))
  /-- Node queries at levels `1 ≤ j < ℓ₀` recover `(quotAt j x, vx)` for `storeLvl_pre x = j`. -/
  below_query_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j < ℓ₀) (v : Fin (P.numNodes j)),
    let hjd : j ≤ P.depth := hjm.le.trans hℓ₀
    ∀ x vx, Function.update d z none x = some vx →
      st.seeds.nodeAt j hjd x = v → storeLvl_pre x = j →
      st_post.nodeQuery scheme j hj1 hjd v (st.seeds.idAt j hj1 hjd x) =
        some (st.seeds.quotAt j hj1 hjd x, vx)
  /-- Waiting-list domains at levels `2 ≤ j < ℓ₀` match `storeLvl_pre < j`. -/
  below_wait_dom_eq : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjm : j < ℓ₀) (v : Fin (P.numNodes j)),
    (st_post.nodeWait j hj2 (hjm.le.trans hℓ₀) v).dom =
      ((st.seeds.activeAt ((P.paddedDom d).erase z) j (hjm.le.trans hℓ₀) v).filter
        fun x => storeLvl_pre x < j).image (st.seeds.idAt j (by omega) (hjm.le.trans hℓ₀))
  /-- Waiting-list lookups at levels `2 ≤ j < ℓ₀` recover `idAt (j - 1) x`. -/
  below_wait_lookup_eq : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjm : j < ℓ₀) (v : Fin (P.numNodes j)),
    let hjd : j ≤ P.depth := hjm.le.trans hℓ₀
    ∀ x ∈ st.seeds.activeAt ((P.paddedDom d).erase z) j hjd v, storeLvl_pre x < j →
      (st_post.nodeWait j hj2 hjd v).lookup (st.seeds.idAt j (by omega) hjd x) =
        some (st.seeds.idAt (j - 1) (by omega) (by omega) x)
  /-- Waiting-list domain at the splice root `(ℓ₀, nodeAt ℓ₀ z)` matches `storeLvl_pre < ℓ₀`. -/
  root_wait_dom_eq :
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ z
    (st_post.nodeWait ℓ₀ h2₀ hℓ₀ u₀).dom =
      ((st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀).filter
        fun x => storeLvl_pre x < ℓ₀).image (st.seeds.idAt ℓ₀ (by omega) hℓ₀)
  /-- Waiting-list lookups at `(ℓ₀, nodeAt ℓ₀ z)` recover `idAt (ℓ₀ - 1) x`. -/
  root_wait_lookup_eq :
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ z
    ∀ x ∈ st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀, storeLvl_pre x < ℓ₀ →
      (st_post.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ x) =
        some (st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) x)
  /-- Storage tables at levels `ℓ₀ ≤ j ≤ P.depth` are unchanged from `st`. -/
  sub_dom_query_eq : ∀ (j : ℕ) (hj1 : 1 ≤ j), ℓ₀ ≤ j → ∀ (hjd : j ≤ P.depth)
    (v : Fin (P.numNodes j)),
    st_post.nodeDom j hj1 hjd v = st.nodeDom j hj1 hjd v ∧
    ∀ k, st_post.nodeQuery scheme j hj1 hjd v k = st.nodeQuery scheme j hj1 hjd v k
  /-- Exact `TreeState` formula when `z` hits `WaitingList(ℓ₀, nodeAt ℓ₀ z)`. -/
  st_post_of_some : ∀ zPrev,
    (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
      (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = some zPrev →
    st_post =
      (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
        (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) zPrev).1.removeWaitAtNode
        ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z)
  /-- Exact `TreeState` formula when `z` misses `WaitingList(ℓ₀, nodeAt ℓ₀ z)`. -/
  st_post_of_none :
    (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
      (st.seeds.idAt ℓ₀ (Nat.one_le_of_lt h2₀) hℓ₀ z) = none →
    ∃ hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).dom.Nonempty,
      match (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).pop hne with
      | ((kPop, prevPop), _) =>
        st_post =
          (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
            (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) prevPop).1.removeWaitAtNode
            ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) kPop

private theorem deletePreSplicePost_of_post
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st_mid : P.TreeState} {d : P.PaddedDict} {storeLvl sl sl_pre : Fin P.paddedUniv → ℕ}
    {z y : Fin P.paddedUniv} {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (hwf : st.WellFormedPadded scheme d storeLvl) (hz : z ∈ P.paddedDom d)
    (hy_act : y ∈ st.seeds.activeAt (P.paddedDom d) ℓ₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z))
    (hpost : DeletePrefixPost scheme st st_mid d storeLvl sl (ℓ₀ - 1) (by omega) y)
    (hsl_eq : sl_pre = Function.update (Function.update sl y ℓ₀) z 0)
    (hslz_ne : y ≠ z → ℓ₀ ≤ storeLvl z)
    (hpre : PreSpliceValid scheme st_mid (Function.update d z none) sl_pre ℓ₀ hℓ₀
      (st.seeds.nodeAt ℓ₀ hℓ₀ z))
    (hreh : ∀ (seeds' : P.SeedAssignment)
      (hout : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
        ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) j v → seeds'.seed j hj v = st.seeds.seed j hj v)
      (hgood' : seeds'.AllGoodSeeds ((P.paddedDom d).erase z)),
      st_mid.rehashSubtreeOfPre hpre seeds' (fun j hj v hn => hpost.seeds_eq ▸ hout j hj v hn)
        ((P.paddedDom_update_none d z).symm ▸ hgood') =
        st.rehashSubtreeDelete hwf z hz hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z) rfl seeds' hout hgood')
    (hmid : st_mid = (st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
      (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) (st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y)).1)
    (hsome : ∀ zPrev, (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) = some zPrev →
      y = z ∧ st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) z = zPrev)
    (hnone : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).lookup
        (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) = none →
      ∃ hne : (st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).dom.Nonempty,
        st.seeds.idAt ℓ₀ (by omega) hℓ₀ y =
          ((st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).popEntry hne).1 ∧
        st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y =
          ((st.nodeWait ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)).popEntry hne).2) :
    DeletePreSplicePost scheme st
      (st_mid.removeWaitAtNode ℓ₀ h2₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ z)
        (st.seeds.idAt ℓ₀ (by omega) hℓ₀ y)) d storeLvl sl_pre z h2₀ hℓ₀ := by
  subst hsl_eq
  let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ z
  let idy := st.seeds.idAt ℓ₀ (by omega) hℓ₀ y
  obtain ⟨hrt₀, hin₀, hlf₀⟩ := st_mid.untouched_removeWaitAtNode h2₀ hℓ₀ u₀ idy
  have hrt u₁ (_ : ¬ P.InSubtree ℓ₀ u₀ 1 u₁) (_ : ∀ h : 1 < ℓ₀, u₁ ≠ P.ancestorAt h.le u₀) :=
    congrFun hrt₀ u₁
  have hin {ℓ} h2 hlt v (hs : ¬ P.InSubtree ℓ₀ u₀ ℓ v)
      (_ : ∀ h : ℓ < ℓ₀, v ≠ P.ancestorAt h.le u₀) := hin₀ h2 hlt v (ne_of_not_inSubtree hs)
  have hlf v (hs : ¬ P.InSubtree ℓ₀ u₀ P.depth v) := hlf₀ v (ne_of_not_inSubtree hs)
  have hsd := st_mid.seeds_removeWaitAtNode h2₀ hℓ₀ u₀ idy
  have hsc := st_mid.sentCount_removeWaitAtNode h2₀ hℓ₀ u₀ idy
  have hpre_r := hpre.congr_outside (fun _ _ _ _ => by rw [hsd]) hrt hin hlf
  have hiff := fun x (hxy : x ≠ y) => (hpost.storeLvl_iff hwf hxy (j := ℓ₀) (by omega)).2
  have hslz_m (h : y ≠ z) : ℓ₀ ≤ sl z := not_lt.mp (mt (hiff z h.symm).mp (not_lt.mpr (hslz_ne h)))
  have hinj := st.seeds.injOn_idAt_activeAt hwf.goodSeeds (by omega) hℓ₀ u₀
  refine ⟨hsd.trans hpost.seeds_eq, hsc.trans hpost.sentCount_eq, hpre_r,
    fun _ _ s' ho hg => (rehashSubtreeOfPre_congr_outside hpre_r hpre s' _ _ _ hsc hrt hin
      hlf).trans (hreh s' ho hg),
    fun j hj1 hjm v => by rw [nodeDom_removeWaitAtNode, hpost.le_dom_eq j hj1 (by omega) v,
      activeAt_filter_erase_swap (hjm.le.trans hℓ₀) v hslz_m (· = j) fun _ _ => by omega],
    fun j hj1 hjm v x vx hdx hnx hslx =>
      (st_mid.nodeQuery_removeWaitAtNode scheme h2₀ hℓ₀ _ _ hj1 _ v _).trans
        (hpost.le_query_eq j hj1 (by omega) v x vx (by grind) hnx (by grind)),
    fun j hj2 hjm v => by rw [nodeWait_removeWaitAtNode_other _ _ _ _ _ _ _ _ fun _ => by omega,
      hpost.le_wait_dom_eq j hj2 (by omega) v,
      activeAt_filter_erase_swap (hjm.le.trans hℓ₀) v hslz_m (· < j) fun _ _ => by omega],
    fun j hj2 hjm v x hx hlt => by
      rw [nodeWait_removeWaitAtNode_other _ _ _ _ _ _ _ _ fun _ => by omega]
      exact hpost.le_wait_lookup_eq j hj2 (by omega) v x (by grind) (by grind),
    Finset.ext fun k => by
      simp only [nodeWait_removeWaitAtNode_same, hpost.above_wait_eq ℓ₀ h2₀ hℓ₀ (by omega),
        WaitingList.dom_remove, hwf.wait_dom_eq ℓ₀ h2₀ hℓ₀, mem_erase, mem_image, mem_filter]
      grind [Set.InjOn],
    fun x hx hlt => by
      have hxy : x ≠ y := by grind
      rw [nodeWait_removeWaitAtNode_same, hpost.above_wait_eq ℓ₀ h2₀ hℓ₀ (by omega),
        WaitingList.lookup_remove, Function.update_of_ne (hinj.ne (by grind) hy_act hxy)]
      exact hwf.wait_lookup_eq ℓ₀ h2₀ hℓ₀ u₀ x (by grind) ((hiff x hxy).mp (by grind)),
    fun j hj1 _ hjd v =>
      ⟨(st_mid.nodeDom_removeWaitAtNode h2₀ hℓ₀ _ _ hj1 hjd v).trans
          (hpost.above_dom_eq j hj1 hjd (by omega) v), fun k =>
        (st_mid.nodeQuery_removeWaitAtNode scheme h2₀ hℓ₀ _ _ hj1 hjd v k).trans
          (hpost.above_query_eq j hj1 hjd (by omega) v k)⟩,
    fun zPrev hlk => by rw [hmid, (hsome zPrev hlk).1, (hsome zPrev hlk).2],
    fun hlk => (hnone hlk).imp fun _ ⟨h1, h2⟩ => by simp only [hmid, h1, h2, WaitingList.popEntry]⟩

/-- For `2 ≤ ℓ₀ ≤ P.depth` and `z ∈ P.paddedDom d` whose path nodes at levels `2 ≤ j ≤ ℓ₀` strictly
exceed `P.nLow j`, exposes the prefix key `y` deleted at level `ℓ₀ - 1` (`z` on a waiting-list hit
at `(ℓ₀, nodeAt ℓ₀ z)`, the popped waiting-list head on a miss), its ancestor-path equality with
`z`, its `deleteAndGetQuotient` return payload, its branch `storeLvl` invariants, and the
seed-independent `DeletePreSplicePost` tying `st_post` back to `st.rehashSubtreeDelete`. -/
theorem rehashSubtreeDelete_preSplice_spec
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    {ℓ₀ : ℕ} (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ P.depth)
    (hloads : ∀ j, 2 ≤ j → (hj : j ≤ ℓ₀) →
      P.nLow j < (st.seeds.activeAt (P.paddedDom d) j (hj.trans hℓ₀)
        (st.seeds.nodeAt j (hj.trans hℓ₀) z)).card) :
    let u₀ := st.seeds.nodeAt ℓ₀ hℓ₀ z
    let wl := st.nodeWait ℓ₀ h2₀ hℓ₀ u₀
    let idz := st.seeds.idAt ℓ₀ (by omega) hℓ₀ z
    let A' := st.seeds.activeAt ((P.paddedDom d).erase z) ℓ₀ hℓ₀ u₀
    ∃ (y : Fin P.paddedUniv) (vy : Fin P.valBound) (sl_pre : Fin P.paddedUniv → ℕ),
      let res := st.deleteAndGetQuotient scheme (ℓ₀ - 1) (by omega) (by omega)
        (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z) (st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y)
      let st_post := res.1.removeWaitAtNode ℓ₀ h2₀ hℓ₀ u₀ (st.seeds.idAt ℓ₀ (by omega) hℓ₀ y)
      y ∈ P.paddedDom d ∧ storeLvl y < ℓ₀ ∧
      (∀ j (hj : j ≤ ℓ₀),
        st.seeds.nodeAt j (hj.trans hℓ₀) y = st.seeds.nodeAt j (hj.trans hℓ₀) z) ∧
      res.1.seeds = st.seeds ∧
      deleteQuot res = st.seeds.quotAt (ℓ₀ - 1) (by omega) (by omega) y ∧ deleteVal res = vy ∧
      (∀ zPrev, wl.lookup idz = some zPrev →
        st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y = zPrev ∧ storeLvl z < ℓ₀ ∧
        ∀ x ∈ A', ∀ j, ℓ₀ ≤ j → (sl_pre x = j ↔ storeLvl x = j)) ∧
      (wl.lookup idz = none →
        (∃ hne : wl.dom.Nonempty,
          st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y = (wl.popEntry hne).2) ∧
        ℓ₀ ≤ storeLvl z ∧ y ≠ z ∧ Function.update d z none y = some vy ∧ y ∈ A' ∧ sl_pre y = ℓ₀ ∧
        ∀ x ∈ A'.erase y, ∀ j, ℓ₀ ≤ j → (sl_pre x = j ↔ storeLvl x = j)) ∧
      DeletePreSplicePost scheme st st_post d storeLvl sl_pre z h2₀ hℓ₀ := by
  intro u₀ wl idz A'
  have hex := deletePreMidState_spec hwf z hz h2₀ hℓ₀ u₀ rfl fun j hj2 hj =>
    (st.seeds.ancestorAt_nodeAt hj hℓ₀ z).symm ▸ hloads j hj2 hj
  let sl_pre := Classical.choose hex
  have hspec : DeletePreMidSpec _ _ _ _ _ sl_pre _ _ _ _ _ := Classical.choose_spec hex
  obtain ⟨y, sl, hy_act, hsly, hpost, hsl_eq, hs0, hn0⟩ := hspec.prefix_post
  have hz_act := SeedAssignment.mem_activeAt_iff.mpr ⟨hz, (rfl : st.seeds.nodeAt ℓ₀ hℓ₀ z = u₀)⟩
  have hsome pv hlk := And.intro (hs0 pv hlk) (hwf.nodeWait_lookup_some h2₀ hℓ₀ hz_act hlk).2
  have hup := st.seeds.ancestorAt_nodeAt (Nat.sub_le ℓ₀ 1) hℓ₀ z
  have hmid : deletePreMidState scheme st z h2₀ hℓ₀ u₀ = (st.deleteAndGetQuotient scheme (ℓ₀ - 1)
      (by omega) (by omega) (st.seeds.nodeAt (ℓ₀ - 1) (by omega) z)
      (st.seeds.idAt (ℓ₀ - 1) (by omega) (by omega) y)).1 := by
    dsimp only [deletePreMidState]
    rcases hlk : (st.nodeWait ℓ₀ h2₀ hℓ₀ u₀).lookup (st.seeds.idAt ℓ₀ (by omega) hℓ₀ z) with _ | pv
    · obtain ⟨hne, _, hpv⟩ := hn0 hlk
      rw [dite_eq_left hne, hup, hpv]
    · rw [hup, (hsome pv hlk).1, (hsome pv hlk).2]
  obtain ⟨hy_in, hny₀⟩ := SeedAssignment.mem_activeAt_iff.mp hy_act
  have hny (j) (hj : j ≤ ℓ₀) := (st.seeds.ancestorAt_nodeAt hj hℓ₀ y).symm.trans
    ((congrArg (P.ancestorAt hj) hny₀).trans (st.seeds.ancestorAt_nodeAt hj hℓ₀ z))
  obtain ⟨vy, hdy⟩ := Option.isSome_iff_exists.mp ((P.mem_paddedDom_iff d y).mp hy_in)
  obtain ⟨hq, hv, _⟩ := deleteAndGetQuotient_spec hwf (ℓ₀ - 1) (by omega) (by omega) _ y vy hdy
    (hny _ (by omega)) (by omega) fun j hj2 hj =>
      (st.seeds.ancestorAt_nodeAt hj (by omega) z).symm ▸ hloads j hj2 (by omega)
  have hiff x (hxz : x ≠ z) (hxy : x ≠ y) j (hj : ℓ₀ ≤ j) : sl_pre x = j ↔ storeLvl x = j := by
    rw [hsl_eq, ← (hpost.storeLvl_iff hwf hxy (j := j) (by omega)).1]
    grind
  refine ⟨y, vy, sl_pre, hy_in, hsly, hny, hmid ▸ hpost.seeds_eq, hq, hv, fun pv hlk => by
      obtain ⟨rfl, hpv⟩ := hsome pv hlk
      exact ⟨hpv, hsly, fun x hx => hiff x (by grind) (by grind)⟩,
    fun hlk => by
      have hge := hwf.nodeWait_lookup_none h2₀ hℓ₀ hz_act hlk
      have hyz : y ≠ z := fun h => not_lt.mpr hge (h ▸ hsly)
      obtain ⟨hne, _, hpv⟩ := hn0 hlk
      exact ⟨⟨hne, hpv⟩, hge, hyz, by grind, by grind,
        by simp only [hsl_eq, Function.update_of_ne hyz, Function.update_self],
        fun x hx => hiff x (by grind) (by grind)⟩,
    hmid ▸ deletePreSplicePost_of_post h2₀ hℓ₀ hwf hz hy_act hpost hsl_eq
      (fun hyz => hwf.nodeWait_lookup_none h2₀ hℓ₀ hz_act
        (Option.eq_none_iff_forall_ne_some.mpr fun pv h => hyz (hs0 pv h)))
      hspec.pre (fun _ _ _ => by simp only [rehashSubtreeDelete, dite_eq_left h2₀, sl_pre, u₀])
      hmid hsome hn0⟩

/-! ## Section 2: Internal padded updates with localized subtree seed repair -/

private structure LocalizedSeedRepair (seeds : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) (z : Fin P.paddedUniv) where
  level : ℕ
  level_le : level ≤ P.depth
  bad_at_key : ¬ P.IsGoodNodeSeed level
    (seeds.seed level level_le (seeds.nodeAt level level_le z))
    (seeds.primSetAt S' level level_le (seeds.nodeAt level level_le z))
  seeds' : P.SeedAssignment
  outside_eq : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree level (seeds.nodeAt level level_le z) j w →
      seeds'.seed j hj w = seeds.seed j hj w
  good_new : seeds'.AllGoodSeeds S'

open scoped Classical in
private noncomputable def localizedSeedRepair (hcr : P.ConcentrationReady)
    {seeds : P.SeedAssignment} {S_cur S' : Finset (Fin P.paddedUniv)} {z : Fin P.paddedUniv}
    (hgood : seeds.AllGoodSeeds S_cur) (hcard' : P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0)
    (hdiff_z : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ y = z)
    (hnot_good : ¬ seeds.AllGoodSeeds S') : LocalizedSeedRepair seeds S' z :=
  have h_bad := exists_hasBadSeedOn_of_not_allGoodSeeds hcard' hnot_good
  let ℓ₀ := Nat.find h_bad
  have hspec := Nat.find_spec h_bad
  have hℓ₀ : ℓ₀ ≤ P.depth := hspec.1
  let u₀ := seeds.nodeAt ℓ₀ hℓ₀ z
  have hdiff : ∀ y, (y ∈ S' ↔ y ∈ S_cur) ∨ seeds.nodeAt ℓ₀ hℓ₀ y = u₀ := fun y =>
    (hdiff_z y).elim Or.inl fun hy => Or.inr (congrArg (seeds.nodeAt ℓ₀ hℓ₀) hy)
  have hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀)) := fun _ hj =>
    Classical.byContradiction fun hnot =>
      Nat.find_min h_bad hj ⟨hj.le.trans hℓ₀, P.ancestorAt hj.le u₀, hnot⟩
  let hex := exists_allGoodSeeds_localized hcr seeds hgood hcard' hℓ₀ u₀ hdiff hbelow
  have hch := Classical.choose_spec hex
  { level := ℓ₀, level_le := hℓ₀
    bad_at_key := not_isGoodNodeSeed_at_changed hgood hdiff_z hℓ₀ hspec.2.choose_spec
    seeds' := Classical.choose hex, outside_eq := hch.1, good_new := hch.2 }

/-- Witness that `st'` localized a subtree repair of `st` to `(ℓ₀, st.seeds.nodeAt ℓ₀ hℓ₀ key)`
for updated padded domain `S'`, preserving all outside seeds and asserting equality of returned
`TreeState` components (`roots`, `inner`, `leaves`) off `InSubtree ℓ₀ (nodeAt ℓ₀ key)` and off
its strict ancestor path (strict ancestor roots/inner nodes at levels `< ℓ₀` are excluded because
rebuilding the subtree — and prefix deletion above `ℓ₀` — may rebuild those ancestors). -/
structure LocalizedSubtreeRepair
    (st st' : P.TreeState) (S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth) : Prop where
  /-- The pre-update seed at the splice root `(ℓ₀, st.seeds.nodeAt ℓ₀ hℓ₀ key)` fails
  `IsGoodNodeSeed` on the post-update domain `S'`. -/
  bad_at_key : ¬ P.IsGoodNodeSeed ℓ₀
    (st.seeds.seed ℓ₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key))
    (st.seeds.primSetAt S' ℓ₀ hℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key))
  /-- Every node outside `InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key)` retains its seed in `st'`. -/
  outside_seeds : ∀ (j : ℕ) (hj : j ≤ P.depth) (w : Fin (P.numNodes j)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) j w →
      st'.seeds.seed j hj w = st.seeds.seed j hj w
  /-- Equality of returned root components `st'.roots u₁ = st.roots u₁` outside the spliced
  subtree and off `key`'s strict ancestor path (`1 < ℓ₀` excludes `key`'s root ancestor, which may
  be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_roots : ∀ (u₁ : Fin (P.numNodes 1)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) 1 u₁ →
    (∀ hlt₀ : 1 < ℓ₀, u₁ ≠ P.ancestorAt hlt₀.le (st.seeds.nodeAt ℓ₀ hℓ₀ key)) →
    st'.roots u₁ = st.roots u₁
  /-- Equality of returned inner-node components `st'.inner ℓ _ _ w = st.inner ℓ _ _ w` outside the
  spliced subtree and off `key`'s strict ancestor path (`ℓ < ℓ₀` excludes strict ancestors of the
  splice root, which may be rebuilt when `2 ≤ ℓ₀`). -/
  untouched_inner : ∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (w : Fin (P.numNodes ℓ)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) ℓ w →
    (∀ hlt₀ : ℓ < ℓ₀, w ≠ P.ancestorAt hlt₀.le (st.seeds.nodeAt ℓ₀ hℓ₀ key)) →
    st'.inner ℓ h2 hlt w = st.inner ℓ h2 hlt w
  /-- Equality of returned leaf components `st'.leaves w = st.leaves w` outside the spliced
  subtree (leaves at `P.depth ≥ ℓ₀` are never strict ancestors of the splice root). -/
  untouched_leaves : ∀ (w : Fin (P.numNodes P.depth)),
    ¬ P.InSubtree ℓ₀ (st.seeds.nodeAt ℓ₀ hℓ₀ key) P.depth w → st'.leaves w = st.leaves w

private theorem localizedUpdate_of_splice
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st st' : P.TreeState} {S' : Finset (Fin P.paddedUniv)} {d' : P.PaddedDict}
    {key : Fin P.paddedUniv} (rep : LocalizedSeedRepair st.seeds S' key)
    (hsp : SplicePost scheme st st' d' rep.level
      (st.seeds.nodeAt rep.level rep.level_le key) rep.seeds') :
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth), LocalizedSubtreeRepair st st' S' key ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ, st'.WellFormedPadded scheme d' storeLvl' :=
  ⟨hsp.sentCount, Or.inr ⟨rep.level, rep.level_le,
    ⟨rep.bad_at_key, fun j hj w hnot => hsp.seeds ▸ rep.outside_eq j hj w hnot,
      hsp.untouched_roots, hsp.untouched_inner, hsp.untouched_leaves⟩⟩,
    hsp.wellFormedPadded⟩

open scoped Classical in
/-- Internal fresh-key insertion on `st` (contract: `WellFormedPadded`, `x ∉ paddedDom d`, and
`#S' ∈ [nLow 0, nHigh 0]`): runs `normalInsertFresh` when `st.seeds` stays good on
`Insert.insert x S`, and otherwise invokes `st.rehashSubtreeInsert` (this formalization's
post-insertion subtree-splicing construction based on `Algorithm 4`, lines 6–10) at the highest
failing node `(ℓ₀, nodeAt ℓ₀ x)` using `Classical.choose` to supply validated replacement seeds.
Carries no blanket no-op guarantee on arbitrary malformed states. -/
noncomputable def rawInsertFresh (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (x : Fin P.paddedUniv) (v : Fin P.valBound) : P.TreeState :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := Insert.insert x S_cur
    if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        x ∉ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hx_fresh, hcard'⟩ := Classical.choose_spec h_wf
      if hgood' : st.seeds.AllGoodSeeds S' then
        st.normalInsertFresh hwf x v hx_fresh hgood'
      else
        let rep := localizedSeedRepair hcr hwf.goodSeeds hcard'
          (fun y => by grind) hgood'
        st.rehashSubtreeInsert hwf x hx_fresh v rep.level_le
          (st.seeds.nodeAt rep.level rep.level_le x) rfl rep.seeds' rep.outside_eq rep.good_new
    else st) (st.rawQuery scheme)

open scoped Classical in
/-- `rawInsertFresh` preserves `WellFormedPadded` and sentinel count, and either keeps all seeds
unchanged (normal path) or repairs only a failing subtree `(ℓ₀, nodeAt ℓ₀ x)` via
`LocalizedSubtreeRepair` (intermediate pure-model step toward `#5349`). -/
theorem wellFormedPadded_rawInsertFresh (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {x : Fin P.paddedUniv} (hx_fresh : x ∉ P.paddedDom d) (v : Fin P.valBound)
    (hcard' : P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
      #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) :
    let st' := st.rawInsertFresh hcr scheme x v
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
        LocalizedSubtreeRepair st st' (Insert.insert x (P.paddedDom d)) x ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ,
      st'.WellFormedPadded scheme (Function.update d x (some v)) storeLvl' := by
  have h_wf : ∃ sl, st.WellFormedPadded scheme d sl ∧ x ∉ P.paddedDom d ∧
      (P.nLow 0 ≤ #(Insert.insert x (P.paddedDom d)) ∧
        #(Insert.insert x (P.paddedDom d)) ≤ P.nHigh 0) := ⟨storeLvl, hwf, hx_fresh, hcard'⟩
  dsimp only [rawInsertFresh]
  rw [funext (st.rawQuery_eq hwf), dite_eq_left h_wf]
  have ⟨hwf₀, hx₀, hcard₀⟩ := Classical.choose_spec h_wf
  split_ifs with hgood'
  · exact ⟨st.sentCount_normalInsertFresh hwf₀ x v hx₀ hgood',
      Or.inl (st.seeds_normalInsertFresh hwf₀ x v hx₀ hgood'),
      _, st.wellFormedPadded_normalInsertFresh hwf₀ x v hx₀ hgood'⟩
  · exact localizedUpdate_of_splice _ (st.rehashSubtreeInsert_spec hwf₀ x hx₀ v _ _ rfl _ _ _)

open scoped Classical in
/-- Internal **member-only** deletion on `st` (contract: `WellFormedPadded`, `z ∈ paddedDom d`,
and `#S' ∈ [nLow 0, nHigh 0]`): runs `normalDeleteMem` (`Algorithm 3`) when `st.seeds` stays good
on `S.erase z`, and otherwise invokes `st.rehashSubtreeDelete` (`Algorithm 3` prefix step +
`rehashSubtreeOfPre`, based on `Algorithm 4`, lines 6–10) at `(ℓ₀, nodeAt ℓ₀ z)` using
`Classical.choose` to supply validated replacement seeds. Because the `AllGoodSeeds S'` branch
runs `normalDeleteMem` by compressed ID without checking membership or `WellFormedPadded`, this raw
helper is not a no-op on absent keys or malformed states (external `TreeState.delete` guards exact
membership first). -/
noncomputable def rawDeleteMem (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (z : Fin P.paddedUniv) : P.TreeState :=
  (fun d_cur : P.PaddedDict =>
    let S_cur := P.paddedDom d_cur
    let S' := S_cur.erase z
    if hgood' : st.seeds.AllGoodSeeds S' then
      st.normalDeleteMem scheme z
    else if h_wf : ∃ storeLvl, st.WellFormedPadded scheme d_cur storeLvl ∧
        z ∈ S_cur ∧ (P.nLow 0 ≤ #S' ∧ #S' ≤ P.nHigh 0) then
      have ⟨hwf, hz, hcard'⟩ := Classical.choose_spec h_wf
      let rep := localizedSeedRepair hcr hwf.goodSeeds hcard' (fun y => by grind) hgood'
      st.rehashSubtreeDelete hwf z hz rep.level_le
        (st.seeds.nodeAt rep.level rep.level_le z) rfl rep.seeds' rep.outside_eq rep.good_new
    else st) (st.rawQuery scheme)

open scoped Classical in
/-- `rawDeleteMem` preserves `WellFormedPadded` and sentinel count, and either keeps all seeds
unchanged (normal path) or repairs only a failing subtree `(ℓ₀, nodeAt ℓ₀ z)` via
`LocalizedSubtreeRepair` (intermediate pure-model step toward `#5349`). -/
theorem wellFormedPadded_rawDeleteMem (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    {z : Fin P.paddedUniv} (hz : z ∈ P.paddedDom d)
    (hcard' : P.nLow 0 ≤ #((P.paddedDom d).erase z) ∧
      #((P.paddedDom d).erase z) ≤ P.nHigh 0) :
    let st' := st.rawDeleteMem hcr scheme z
    st'.sentCount = st.sentCount ∧
    (st'.seeds = st.seeds ∨
      ∃ (ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ P.depth),
        LocalizedSubtreeRepair st st' ((P.paddedDom d).erase z) z ℓ₀ hℓ₀) ∧
    ∃ storeLvl' : Fin P.paddedUniv → ℕ,
      st'.WellFormedPadded scheme (Function.update d z none) storeLvl' := by
  dsimp only [rawDeleteMem]
  rw [funext (st.rawQuery_eq hwf)]
  split_ifs with hgood' h_wf
  · obtain ⟨hsc, hsd, sl', hwf'⟩ := wellFormedPadded_normalDeleteMem hwf hz hgood'
    exact ⟨hsc, Or.inl hsd, sl', hwf'⟩
  · have ⟨hwf₀, hz₀, _⟩ := Classical.choose_spec h_wf
    exact localizedUpdate_of_splice _ (st.rehashSubtreeDelete_spec hwf₀ z hz₀ _ _ rfl _ _ _)
  · exact absurd ⟨storeLvl, hwf, hz, hcard'⟩ h_wf

theorem WellFormedPadded.withSentCount
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) (sc : ℕ) :
    ({ st with sentCount := sc } : P.TreeState).WellFormedPadded scheme d storeLvl :=
  ⟨by simpa using hwf.goodSeeds, hwf.storeLvl_bounds, hwf.storeLvl_outside,
    fun ℓ h1 hℓ u => by simpa using hwf.dom_eq ℓ h1 hℓ u,
    fun ℓ h1 hℓ u x vx hdx hnx hsl => by
      simpa using hwf.query_eq_of_storeLvl ℓ h1 hℓ u x vx hdx (by simpa using hnx) hsl,
    hwf.inner_full, fun ℓ h2 hℓ u => by simpa using hwf.wait_dom_eq ℓ h2 hℓ u,
    fun ℓ h2 hℓ u x hx hsl => by simpa using hwf.wait_lookup_eq ℓ h2 hℓ u x (by simpa using hx) hsl⟩

end TreeState

/-! ## Section 3: External Dictionary Interface (`initTree`, `insert`, `delete`) -/

theorem nLow_zero_eq (P : TreeSchedule) : P.nLow 0 = P.cap - 1 := by rfl

theorem nHigh_zero_eq (P : TreeSchedule) : P.nHigh 0 = P.cap := by rfl

/-- Initialize an empty external dictionary (`Dictionary.empty P.univ`) padded with `P.cap`
sentinel keys (`Section 4, Footnote 5` & `Section 5`). -/
noncomputable def initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) : P.TreeState :=
  have hm := P.matchesExternal_initPaddedDict
  have hcard0 : P.nLow 0 ≤ #(P.paddedDom P.initPaddedDict) ∧
      #(P.paddedDom P.initPaddedDict) ≤ P.nHigh 0 := by
    rw [P.nLow_zero_eq, P.nHigh_zero_eq]
    exact ⟨hm.card_lo, hm.card_hi⟩
  let hex := exists_allGoodSeeds hcr hcard0
  P.buildTreeFromSeeds scheme P.initPaddedDict P.cap (Classical.choose hex)
    (Classical.choose_spec hex)

/-- **`initTree` satisfies `WellFormed` for `Dictionary.empty P.univ`**. -/
theorem wellFormed_initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) :
    (P.initTree hcr scheme).WellFormed scheme (Dictionary.empty P.univ) :=
  ⟨P.initPaddedDict, _, P.sentCount_buildTreeFromSeeds .. ▸ P.matchesExternal_initPaddedDict,
    P.wellFormedPadded_buildTreeFromSeeds scheme P.initPaddedDict P.cap _ _⟩

@[simp]
theorem query_initTree (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (u : Fin P.univ) :
    (P.initTree hcr scheme).query scheme u = none :=
  TreeState.query_eq_apply (P.wellFormed_initTree hcr scheme) u

private theorem MatchesExternal.update_real {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (u : Fin P.univ) (o : Option (Fin P.valBound))
    (hlo : P.cap - 1 ≤ #(P.paddedDom (Function.update d (P.embedReal u) o)))
    (hhi : #(P.paddedDom (Function.update d (P.embedReal u) o)) ≤ P.cap) :
    P.MatchesExternal (Function.update d (P.embedReal u) o) sc
      (Function.update dict u (o.map Fin.val)) :=
  ⟨hm.sentCount_le, hlo, hhi,
    fun u' => by
      rcases eq_or_ne u' u with rfl | hu
      · simp
      · simp [hu, P.embedReal_injective.ne hu, hm.real_eq u'],
    fun y hy => by
      rw [Function.update_of_ne
        (fun h : y = P.embedReal u => Nat.not_lt.mpr hy (congrArg Fin.val h ▸ u.isLt)),
        hm.sentinel_eq y hy]⟩

theorem MatchesExternal.overwrite {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hmem : (d (P.embedReal u)).isSome) (v : Fin P.valBound) :
    P.MatchesExternal (Function.update d (P.embedReal u) (some v)) sc
      (Function.update dict u (some v.val)) :=
  have hdom_eq : P.paddedDom (Function.update d (P.embedReal u) (some v)) = P.paddedDom d :=
    (P.paddedDom_update_some ..).trans (insert_eq_of_mem ((P.mem_paddedDom_iff d _).mpr hmem))
  hm.update_real u (some v) (hdom_eq ▸ hm.card_lo) (hdom_eq ▸ hm.card_hi)

theorem MatchesExternal.insert_fresh_lt {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_fresh : P.embedReal u ∉ P.paddedDom d)
    (hlt_pad : #(P.paddedDom d) < P.cap) (v : Fin P.valBound) :
    P.MatchesExternal (Function.update d (P.embedReal u) (some v)) sc
      (Function.update dict u (some v.val)) := by
  have hdom' : #(P.paddedDom (Function.update d (P.embedReal u) (some v))) = P.cap := by
    rw [P.paddedDom_update_some, card_insert_of_notMem hx_fresh]
    have := hm.card_lo
    omega
  exact hm.update_real u (some v) (by omega) (by omega)

/-- Under `MatchesExternal d sc dict`, sentinel key `i` lies in `paddedDom d` iff `i.val < sc`. -/
theorem MatchesExternal.sentinelKey_mem_paddedDom_iff {P : TreeSchedule}
    {d : P.PaddedDict} {sc : ℕ} {dict : Dictionary.State P.univ}
    (hm : P.MatchesExternal d sc dict) (i : Fin P.cap) :
    P.sentinelKey i ∈ P.paddedDom d ↔ i.val < sc := by
  rw [P.mem_paddedDom_iff, hm.sentinel_eq _ (by grind)]
  by_cases hlt : i.val < sc <;> simp [hlt]

/-- Erasing a member from a size-`P.cap` padded domain keeps cardinality in `[nLow 0, nHigh 0]`. -/
theorem card_erase_bounds_of_eq_cap {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {z : Fin P.paddedUniv} (hz : z ∈ S) (hcard : #S = P.cap) :
    P.nLow 0 ≤ #(S.erase z) ∧ #(S.erase z) ≤ P.nHigh 0 := by
  grind [card_erase_of_mem hz]

/-- Inserting a fresh key into a padded domain of size `P.cap - 1` keeps cardinality in
`[nLow 0, nHigh 0]`. -/
theorem card_insert_bounds_of_eq_pred_cap {P : TreeSchedule}
    {S : Finset (Fin P.paddedUniv)} {x : Fin P.paddedUniv}
    (hx_fresh : x ∉ S) (hcard : #S = P.cap - 1) :
    P.nLow 0 ≤ #(Insert.insert x S) ∧ #(Insert.insert x S) ≤ P.nHigh 0 := by
  grind [card_insert_of_notMem hx_fresh]

private theorem MatchesExternal.update_sentinel {P : TreeSchedule} {d : P.PaddedDict} {sc sc' : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (i : Fin P.cap) (o : Option (Fin P.valBound)) (hsc' : sc' ≤ P.cap)
    (hlo : P.cap - 1 ≤ #(P.paddedDom (Function.update d (P.sentinelKey i) o)))
    (hhi : #(P.paddedDom (Function.update d (P.sentinelKey i) o)) ≤ P.cap)
    (ho : o = if i.val < sc' then some ⟨0, P.val_pos⟩ else none)
    (hother : ∀ y : Fin P.paddedUniv, P.univ ≤ y.val → y ≠ P.sentinelKey i →
      (y.val < P.univ + sc ↔ y.val < P.univ + sc')) :
    P.MatchesExternal (Function.update d (P.sentinelKey i) o) sc' dict :=
  ⟨hsc', hlo, hhi,
    fun u' => by rw [Function.update_of_ne (P.embedReal_ne_sentinelKey u' i), hm.real_eq u'],
    fun y hy => by
      rcases eq_or_ne y (P.sentinelKey i) with rfl | hys
      · simpa [sentinelKey] using ho
      · rw [Function.update_of_ne hys, hm.sentinel_eq y hy]
        exact if_congr (hother y hy hys) rfl rfl⟩

private theorem MatchesExternal.pop_sentinel {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (hnot_lt : ¬ #(P.paddedDom d) < P.cap) (hsc : 0 < sc ∧ sc ≤ P.cap) :
    let s_last := P.sentinelKey ⟨sc - 1, by omega⟩
    P.MatchesExternal (Function.update d s_last none) (sc - 1) dict ∧
      #(P.paddedDom (Function.update d s_last none)) = P.cap - 1 := by
  intro s_last
  have hdom₁ : #(P.paddedDom (Function.update d s_last none)) = P.cap - 1 := by
    rw [P.paddedDom_update_none, card_erase_of_mem
      ((hm.sentinelKey_mem_paddedDom_iff ⟨sc - 1, by omega⟩).mpr (Nat.sub_lt hsc.1 Nat.one_pos))]
    have := hm.card_hi
    omega
  refine ⟨hm.update_sentinel ⟨sc - 1, by omega⟩ none (by omega) hdom₁.ge
    (hdom₁.le.trans (Nat.sub_le _ _)) (by simp) fun y _ _ => by grind [Fin.ext_iff], hdom₁⟩

theorem MatchesExternal.insert_fresh_full {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_fresh : P.embedReal u ∉ P.paddedDom d)
    (hnot_lt : ¬ #(P.paddedDom d) < P.cap) (hsc : 0 < sc ∧ sc ≤ P.cap) (v : Fin P.valBound) :
    let s_last := P.sentinelKey ⟨sc - 1, by omega⟩
    P.MatchesExternal (Function.update (Function.update d s_last none) (P.embedReal u) (some v))
      (sc - 1) (Function.update dict u (some v.val)) := by
  intro s_last
  obtain ⟨hm₁, hdom₁⟩ := hm.pop_sentinel hnot_lt hsc
  exact hm₁.insert_fresh_lt (by grind) (by grind) v

theorem MatchesExternal.delete_ge {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_dom : P.embedReal u ∈ P.paddedDom d)
    (hge_cap : P.cap ≤ #(P.paddedDom d)) :
    P.MatchesExternal (Function.update d (P.embedReal u) none) sc
      (Function.update dict u none) := by
  have hdom' : #(P.paddedDom (Function.update d (P.embedReal u) none)) = P.cap - 1 := by
    rw [P.paddedDom_update_none, card_erase_of_mem hx_dom]
    have := hm.card_hi
    omega
  exact hm.update_real u none (by omega) (by omega)

/-- Appending sentinel key `sc` (with value `0`) to a padded dictionary of size strictly below
`P.cap` preserves `MatchesExternal` with sentinel count `sc + 1` and restores padded size
`P.cap`. -/
theorem MatchesExternal.push_sentinel {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    (hnot_ge : ¬ P.cap ≤ #(P.paddedDom d)) (hsc_lt : sc < P.cap) :
    let s_new := P.sentinelKey ⟨sc, hsc_lt⟩
    P.MatchesExternal (Function.update d s_new (some ⟨0, P.val_pos⟩)) (sc + 1) dict ∧
      #(P.paddedDom (Function.update d s_new (some ⟨0, P.val_pos⟩))) = P.cap := by
  intro s_new
  have hdom₁ : #(P.paddedDom (Function.update d s_new (some ⟨0, P.val_pos⟩))) = P.cap := by
    rw [P.paddedDom_update_some, card_insert_of_notMem
      (mt (hm.sentinelKey_mem_paddedDom_iff ⟨sc, hsc_lt⟩).mp (Nat.lt_irrefl sc))]
    have := hm.card_lo
    grind
  refine ⟨hm.update_sentinel ⟨sc, hsc_lt⟩ (some ⟨0, P.val_pos⟩) (by omega)
    ((Nat.sub_le _ _).trans_eq hdom₁.symm) hdom₁.le (by simp)
    fun y _ _ => by grind [Fin.ext_iff], hdom₁⟩

theorem MatchesExternal.delete_lt {P : TreeSchedule} {d : P.PaddedDict} {sc : ℕ}
    {dict : Dictionary.State P.univ} (hm : P.MatchesExternal d sc dict)
    {u : Fin P.univ} (hx_dom : P.embedReal u ∈ P.paddedDom d)
    (hnot_ge : ¬ P.cap ≤ #(P.paddedDom d)) (hsc_lt : sc < P.cap) :
    let s_new := P.sentinelKey ⟨sc, hsc_lt⟩
    P.MatchesExternal
      (Function.update (Function.update d s_new (some ⟨0, P.val_pos⟩)) (P.embedReal u) none)
      (sc + 1) (Function.update dict u none) := by
  intro s_new
  obtain ⟨hm₁, hdom₁⟩ := hm.push_sentinel hnot_ge hsc_lt
  exact hm₁.delete_ge (by grind) (by omega)

namespace TreeState

variable {P : TreeSchedule}

/-- Insert or overwrite external key `u : Fin P.univ` with bounded value `v : Fin P.valBound`,
maintaining sentinel padding in `{cap - 1, cap}` (`Section 5.3`). On valid (`WellFormed`) states,
fresh insertion at full capacity (`(dom dict).card = P.cap`, where `sentCount = 0` and
`#(paddedDom d) = P.cap`) is a guarded no-op via the final `else` branch; arbitrary malformed
states have no blanket no-op guarantee. Uses `Classical.choose` inside `rawInsertFresh` /
`rawDeleteMem` to select validated replacement seeds on subtree-reconstruction branches. -/
noncomputable def insert (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) (v : Fin P.valBound) : P.TreeState :=
  let x := P.embedReal u
  if (st.rawQuery scheme x).isSome then
    st.rawOverwrite scheme x v
  else if #(P.paddedDom (st.rawQuery scheme)) < P.cap then
    st.rawInsertFresh hcr scheme x v
  else if hsc : 0 < st.sentCount ∧ st.sentCount ≤ P.cap then
    let s_last := P.sentinelKey ⟨st.sentCount - 1, by omega⟩
    let st₁ : P.TreeState :=
      { st.rawDeleteMem hcr scheme s_last with sentCount := st.sentCount - 1 }
    st₁.rawInsertFresh hcr scheme x v
  else
    st

/-- **External `insert` preserves `WellFormed`** (either overwriting an existing key `u ∈ dom dict`
or inserting a fresh key when `(dom dict).card < P.cap`). -/
theorem wellFormed_insert (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) (v : Fin P.valBound)
    (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap) :
    (st.insert hcr scheme u v).WellFormed scheme (Function.update dict u (some v.val)) := by
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwf
  simp only [insert, funext (st.rawQuery_eq hwfp)]
  split_ifs with hmem hlt_pad hsc_ok
  · exact ⟨_, storeLvl, st.sentCount_rawOverwrite .. ▸ hm.overwrite hmem v,
      st.wellFormedPadded_rawOverwrite hwfp ((P.mem_paddedDom_iff d _).mpr hmem) v⟩
  · have hx_fresh : P.embedReal u ∉ P.paddedDom d := mt (P.mem_paddedDom_iff d _).mp hmem
    obtain ⟨hsc, _, sl', hwfp'⟩ := st.wellFormedPadded_rawInsertFresh hcr hwfp hx_fresh v
      (card_insert_bounds_of_eq_pred_cap hx_fresh
        (le_antisymm (Nat.le_sub_one_of_lt hlt_pad) hm.card_lo))
    exact ⟨_, sl', hsc ▸ hm.insert_fresh_lt hx_fresh hlt_pad v, hwfp'⟩
  · have hx_fresh : P.embedReal u ∉ P.paddedDom d := mt (P.mem_paddedDom_iff d _).mp hmem
    let s_last := P.sentinelKey ⟨st.sentCount - 1, by omega⟩
    have hs_mem : s_last ∈ P.paddedDom d :=
      (hm.sentinelKey_mem_paddedDom_iff ⟨st.sentCount - 1, by omega⟩).mpr
        (Nat.sub_lt hsc_ok.1 Nat.one_pos)
    obtain ⟨_, _, _, hwfp₁⟩ := st.wellFormedPadded_rawDeleteMem hcr hwfp hs_mem
      (card_erase_bounds_of_eq_cap hs_mem (by linarith [hm.card_hi]))
    have hx_fresh₁ : P.embedReal u ∉ P.paddedDom (Function.update d s_last none) :=
      P.paddedDom_update_none d s_last ▸ Finset.notMem_mono (erase_subset _ _) hx_fresh
    obtain ⟨hsc₂, _, sl₂, hwfp₂⟩ :=
      wellFormedPadded_rawInsertFresh hcr (hwfp₁.withSentCount (st.sentCount - 1)) hx_fresh₁ v
        (card_insert_bounds_of_eq_pred_cap hx_fresh₁ (hm.pop_sentinel hlt_pad hsc_ok).2)
    exact ⟨_, sl₂, hsc₂ ▸ hm.insert_fresh_full hx_fresh hlt_pad hsc_ok v, hwfp₂⟩
  · have hlt_cap : (Dictionary.dom dict).card < P.cap := hcap.resolve_left fun hu => hmem (by
      simpa only [Dictionary.mem_dom_iff_isSome, ← hm.real_eq u, Option.isSome_map] using hu)
    exact absurd ⟨by linarith [P.card_paddedDom_eq hm], hm.sentCount_le⟩ hsc_ok

/-- **Lookup after `insert` satisfies `Function.update`**. -/
theorem query_insert (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) (v : Fin P.valBound)
    (hcap : u ∈ Dictionary.dom dict ∨ (Dictionary.dom dict).card < P.cap)
    (u' : Fin P.univ) :
    (st.insert hcr scheme u v).query scheme u' =
      Function.update (st.query scheme) u (some v.val) u' := by
  rw [query_eq_apply (st.wellFormed_insert hcr hwf u v hcap) u', funext (query_eq_apply hwf)]

/-- Delete external key `u : Fin P.univ`, maintaining sentinel padding in `{cap - 1, cap}`
(`Section 5.3` & `Algorithm 3`). On valid (`WellFormed`) states, deleting an absent key is a
guarded no-op via the exact `rawQuery` membership check before invoking member-only
`rawDeleteMem`; arbitrary malformed states have no blanket no-op guarantee. Uses
`Classical.choose` inside `rawInsertFresh` / `rawDeleteMem` to select validated replacement seeds
on subtree-reconstruction branches. -/
noncomputable def delete (hcr : P.ConcentrationReady)
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin P.univ) : P.TreeState :=
  let x := P.embedReal u
  if !(st.rawQuery scheme x).isSome then
    st
  else if P.cap ≤ #(P.paddedDom (st.rawQuery scheme)) then
    st.rawDeleteMem hcr scheme x
  else if hsc : st.sentCount < P.cap then
    let s_new := P.sentinelKey ⟨st.sentCount, hsc⟩
    let st₁ : P.TreeState :=
      { st.rawInsertFresh hcr scheme s_new ⟨0, P.val_pos⟩ with sentCount := st.sentCount + 1 }
    st₁.rawDeleteMem hcr scheme x
  else
    st

/-- **External `delete` preserves `WellFormed`**. -/
theorem wellFormed_delete (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u : Fin P.univ) :
    (st.delete hcr scheme u).WellFormed scheme (Function.update dict u none) := by
  obtain ⟨d, storeLvl, hm, hwfp⟩ := hwf
  simp only [delete, funext (st.rawQuery_eq hwfp)]
  by_cases hmem : (d (P.embedReal u)).isSome
  · have hx_dom : P.embedReal u ∈ P.paddedDom d := (P.mem_paddedDom_iff d _).mpr hmem
    simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hge_cap hsc_lt
    · obtain ⟨hsc, _, sl', hwfp'⟩ := st.wellFormedPadded_rawDeleteMem hcr hwfp hx_dom
        (card_erase_bounds_of_eq_cap hx_dom (by linarith [hm.card_hi]))
      exact ⟨_, sl', hsc ▸ hm.delete_ge hx_dom hge_cap, hwfp'⟩
    · let s_new := P.sentinelKey ⟨st.sentCount, hsc_lt⟩
      have hs_fresh : s_new ∉ P.paddedDom d :=
        mt (hm.sentinelKey_mem_paddedDom_iff ⟨st.sentCount, hsc_lt⟩).mp (Nat.lt_irrefl _)
      obtain ⟨_, _, _, hwfp₁⟩ := st.wellFormedPadded_rawInsertFresh hcr hwfp hs_fresh ⟨0, P.val_pos⟩
        (card_insert_bounds_of_eq_pred_cap hs_fresh
          (le_antisymm (Nat.le_sub_one_of_lt (Nat.lt_of_not_ge hge_cap)) hm.card_lo))
      have hx_dom₁ := P.paddedDom_update_some d s_new ⟨0, P.val_pos⟩ ▸ mem_insert_of_mem hx_dom
      obtain ⟨hsc₂, _, sl₂, hwfp₂⟩ :=
        wellFormedPadded_rawDeleteMem hcr (hwfp₁.withSentCount (st.sentCount + 1)) hx_dom₁
          (card_erase_bounds_of_eq_cap hx_dom₁ (hm.push_sentinel hge_cap hsc_lt).2)
      exact ⟨_, sl₂, hsc₂ ▸ hm.delete_lt hx_dom hge_cap hsc_lt, hwfp₂⟩
    · have := P.card_paddedDom_eq hm
      omega
  · have hnone := Option.not_isSome_iff_eq_none.mp hmem
    simp only [hnone, Option.isSome_none, Bool.not_false, ↓reduceIte]
    rw [Function.update_eq_self_iff.mpr (by rw [← hm.real_eq u, hnone, Option.map_none])]
    exact ⟨d, storeLvl, hm, hwfp⟩

/-- **Lookup after `delete` satisfies `Function.update`**. -/
theorem query_delete (hcr : P.ConcentrationReady)
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {dict : Dictionary.State P.univ} (hwf : st.WellFormed scheme dict)
    (u u' : Fin P.univ) :
    (st.delete hcr scheme u).query scheme u' =
      Function.update (st.query scheme) u none u' := by
  rw [query_eq_apply (st.wellFormed_delete hcr hwf u) u', funext (query_eq_apply hwf)]

end TreeState

end TreeSchedule

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
