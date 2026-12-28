/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildSplice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildStages

/-!
# Pre-Rebuild Framing, Level-1 Pre-Facts, and `2 ≤ ℓ₀` `Pass3AncCtx` Construction

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Provides `preRebuildFp` framing of `.tabs`,
`.rootMeta`, and off-subtree primary hash seeds, level-1 pre-rebuild root-pool and push-capacity
extraction, shared root-metadata framing across `preRebuildFp`, Pass 1, and Pass 2, and the
`2 ≤ ℓ₀ ≤ depth` `Pass3AncCtx` constructor at `base = 0` under `U ≤ 2 ^ w` (deriving `V ≤ 2 ^ w`
from `TreeMemRep.val_le_two_pow` and omitting `Memory.WellFormed` on `m_pre`).

## Main results

* `SubtreeRebuild.rebuild_preFp_empty_tabs_rootMeta`, `SubtreeRebuild.rebuild_seeds_off_of_pre`:
  `preRebuildFp` framing of `.tabs`, `.rootMeta` (and `.rootPoolDir`/`rootPoolValSpan` at
  `ℓ₀ = 1`), and off-subtree primary hash-seed agreement from any footprint bounded by
  `preRebuildFp` on `.seeds`.
* `SubtreeRebuild.rebuild_lvl1_pre_facts`: level-1 pre-rebuild pool, count, and `opMode = 1`
  push-capacity extraction (via `prePass_push_caps`).
* `SubtreeRebuild.rebuild_ge2_rootMeta_frame`: root-header, key/quotient, and B+-tree slice
  preservation across `preRebuildFp`, `pass1Footprint`, and `pass2Footprint Set.univ`.
* `SubtreeRebuild.rebuild_ge2_mk_anc_ctx`: builds `Pass3AncCtx` at the post-`pass3Sub` state
  `s_sub` for `2 ≤ ℓ₀ ≤ depth` from `RebuildGe2PreBundle`, fixed `AncWaitOk` witnesses, and
  `RebuildPass2Post`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream InnerStorageTable InnerStorageWait Layout Ops RootBTree RootPool RootStorage
open RouterEvalProg SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.ForMathlib.Finset (orderedRank_lt_card)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

/-! ## Section 1: `preRebuildFp` Framing and Level-1 Pre-Facts -/

private def rbpKeepPort (r : CoreRegion) (S : Set ℕ) : StoreFootprint CoreRegion :=
  ⟨fun rg => if rg = r then S else Set.univ, ∅⟩

private theorem rbp_keepPort_self (r : CoreRegion) (S : Set ℕ) :
    (rbpKeepPort r S).bits r = S :=
  ite_eq_left rfl

private theorem rbp_sub_keepPort {G : StoreFootprint CoreRegion} {r : CoreRegion} {S : Set ℕ}
    (hs : G.bits r ⊆ S) (rg : CoreRegion) : G.bits rg ⊆ (rbpKeepPort r S).bits rg := by
  dsimp only [rbpKeepPort]
  split_ifs with hr
  · exact hr ▸ hs
  · exact Set.subset_univ _

section PreAndLvl1

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- `preRebuildFp` is empty on `.tabs` and `.rootMeta` for every `ℓ₀`, and at `ℓ₀ = 1` is also
empty on `.rootPoolDir` and disjoint from `rootPoolValSpan h`. -/
theorem rebuild_preFp_empty_tabs_rootMeta (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ : ℕ) :
    (∀ i, i ∉ (preRebuildFp h ℓ₀ u₀ u₁).bits .tabs) ∧
    (∀ i, i ∉ (preRebuildFp h ℓ₀ u₀ u₁).bits .rootMeta) ∧
    (ℓ₀ = 1 → ∀ i, i ∉ (preRebuildFp h ℓ₀ u₀ u₁).bits .rootPoolDir) ∧
    (ℓ₀ = 1 → ∀ i ∈ (rootPoolValSpan h).bits, i ∉ (preRebuildFp h ℓ₀ u₀ u₁).bits .valStore) := by
  have hnr (rg : CoreRegion)
      (hr : rg = .tabs ∨ rg = .rootMeta ∨ rg = .rootPoolDir ∨ rg = .valStore) :
      rg ∉ nonRepStreamRegions := by
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [nonRepStreamRegions, Set.mem_ofPred_eq] <;> decide
  refine ⟨fun _ hi => ?_, fun _ hi => ?_, fun h1 _ hi => ?_, fun h1 _ hbv hi => ?_⟩
  · rcases hi with a | ⟨_, hp, _⟩ | ⟨_, hd | ⟨hv, _⟩ | ⟨_, _, _, _, hp, _⟩⟩ |
        ⟨j, _, _, v, f, _, hp, _⟩
    · exact hnr .tabs (Or.inl rfl) a
    · cases hp
    · cases hd
    · cases hv
    · cases hp
    · exact nodeSpan_port_ne_shared h j v.val f (Or.inr (Or.inl rfl)) hp
  · rcases hi with a | ⟨_, hp, _⟩ | ⟨_, hd | ⟨hv, _⟩ | ⟨_, _, _, _, hp, _⟩⟩ |
        ⟨j, _, _, v, f, _, hp, _⟩
    · exact hnr .rootMeta (Or.inr (Or.inl rfl)) a
    · cases hp
    · cases hd
    · cases hv
    · cases hp
    · exact nodeSpan_port_ne_shared h j v.val f (Or.inr (Or.inr (Or.inl rfl))) hp
  · rcases hi with a | ⟨_, hp, _⟩ | ⟨h2, _⟩ | ⟨j, _, _, v, f, _, hp, _⟩
    · exact hnr .rootPoolDir (Or.inr (Or.inr (Or.inl rfl))) a
    · cases hp
    · omega
    · exact nodeSpan_port_ne_shared h j v.val f (Or.inr (Or.inr (Or.inr rfl))) hp
  · rcases hi with a | ⟨_, hp, _⟩ | ⟨h2, _⟩ | ⟨j, _, _, v, f, _, hp, hb⟩
    · exact hnr .valStore (Or.inr (Or.inr (Or.inr rfl))) a
    · cases hp
    · omega
    · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j v.val f hp) hbv hb

/-- Derive off-subtree seed agreement `g_new.seed = st_pre.seeds.seed` from any footprint bounded
by `preRebuildFp` on `.seeds`, without requiring `Memory.WellFormed` on `m_pre`. -/
theorem rebuild_seeds_off_of_pre {w padCard ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (hu₁ : ℓ₀ = 1 → u₁ = u₀.val)
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st_pre : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
    {F : StoreFootprint CoreRegion} {m_pre m₀ : ℕ → ℕ}
    (hrep : TreeMemRep h w 0 scheme st_pre padCard m_pre)
    (hrdy : SeedsAndDescReady h w 0 g_new m₀)
    (hmod : ModifiesStore F (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hres : .seeds ∉ F.resize)
    (hsub : F.bits .seeds ⊆ (preRebuildFp h ℓ₀ u₀ u₁).bits .seeds) :
    ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      g_new.seed j hj v = st_pre.seeds.seed j hj v := by
  let P := canonicalSchedule h
  intro j hj v hns
  let p : BitSpan CoreRegion :=
    ⟨.seeds, (∑ k ∈ Finset.range j, levelSeedSliceBits P k) + v.val * P.nodeHashSeedBits j,
      P.nodeHashSeedBits j⟩
  have hdis : Disjoint p.bits ((preRebuildFp h ℓ₀ u₀ u₁).bits .seeds) :=
    Set.disjoint_left.mpr fun _ hi hF => by
      rcases hF with hnr | ⟨h1, _, hb⟩ | ⟨_, hd | ⟨hv, _⟩ | ⟨_, _, _, _, hp, _⟩⟩ |
          ⟨m, _, hmd, x, f, hin, hp, hb⟩
      · simp only [nonRepStreamRegions, Set.mem_ofPred_eq] at hnr
        exact absurd hnr (by decide)
      · subst h1
        have hu := hu₁ rfl
        subst u₁
        refine Set.disjoint_left.mp
          (seed_slot_disj P hj (Nat.one_le_of_lt P.two_le_depth) v.isLt u₀.isLt ?_) hi hb
        by_cases hj1 : j = 1
        · subst j
          exact Or.inr fun hve => hns ⟨le_rfl, (P.ancestorAt_refl v).trans (Fin.ext hve)⟩
        · exact Or.inl hj1
      · cases hd
      · cases hv
      · cases hp
      · cases f with
        | seed =>
          refine Set.disjoint_left.mp (seed_slot_disj P hj hmd v.isLt x.isLt ?_) hi hb
          by_cases hjm : j = m
          · subst m
            exact Or.inr fun hve => hns ((Fin.ext hve : v = x).symm ▸ hin)
          · exact Or.inl hjm
        | wait => cases hp
        | nodeMeta | sub3Seed | spillHdr | payload =>
          dsimp only [nodeSpanWith] at hp
          split_ifs at hp
  have hget := BitSpan.get_eq_of_disjoint p hmod hres (hdis.mono_right hsub)
  exact (rebuild_seed_eq_of_ready hU hrdy hj v).trans
    ((congrArg (fun bs => extractNodeSeed P j 0 0 P.cap w (bs.packWords w)) hget).trans
      (rebuild_seed_eq_of_ready hU (SeedsAndDescReady.of_treeMemRep hrep) hj v).symm)

section Lvl1

variable {w padCard len opMode : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {g_new : (canonicalSchedule h).SeedAssignment}
  {d d' : (canonicalSchedule h).PaddedDict} {storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {key : Fin (canonicalSchedule h).paddedUniv}
  {m_pre m₀ : ℕ → ℕ}

private theorem rbp_lvl1_push_cap
    (hrep : TreeMemRep h w 0 scheme st padCard m_pre)
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (hmode : RebuildFullMode (canonicalSchedule h) d d' key opMode) (hop1 : opMode = 1)
    (hkey : st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) key = u₁)
    (hgood' : g_new.AllGoodSeeds ((canonicalSchedule h).paddedDom d'))
    (hact : g_new.activeAt ((canonicalSchedule h).paddedDom d') 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ =
      st.seeds.activeAt ((canonicalSchedule h).paddedDom d') 1
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁) :
    let fe := (canonicalTreeLayout h w 0).fe
    (∑ u ∈ Finset.range (2 * fe.numRoots), rootCountsOf fe m_pre u) +
      rebuildStage1Add (canonicalSchedule h) 1 len opMode ≤ fe.poolCap := by
  intro fe
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  rcases hmode with ⟨_, hnk, v, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · have hcap : (P.paddedDom d).card < P.cap := by
      obtain ⟨⟨_, hhi0⟩, _⟩ := hgood'
      have hhi : (P.paddedDom (Function.update d key (some v))).card ≤ P.cap := hhi0
      rw [P.paddedDom_update_some, Finset.card_insert_of_notMem hnk] at hhi
      exact Nat.lt_of_succ_le hhi
    have hld : (st.seeds.activeAt (P.paddedDom d) 1 h1d u₁).card < P.nHigh 1 := by
      have hhi : (g_new.activeAt (P.paddedDom (Function.update d key (some v))) 1 h1d u₁).card ≤
          P.nHigh 1 := (g_new.load_bounds_of_allGoodSeeds hgood' h1d u₁).2
      rw [hact, P.paddedDom_update_some, ← hkey, st.seeds.activeAt_insert_self, hkey,
        Finset.card_insert_of_notMem (fun ha => hnk (mem_activeAt_iff.mp ha).1)] at hhi
      exact Nat.lt_of_succ_le hhi
    obtain ⟨_, hpc, _⟩ := prePass_push_caps hrep hwf u₁ hcap hld
    dsimp only [rebuildStage1Add]
    rw [hop1, ite_eq_left rfl, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl]
    exact hpc
  · omega
  · omega

/-- Extract level-1 pre-rebuild pool, count, and `opMode = 1` push-capacity facts (via
`prePass_push_caps`) from `TreeMemRep` on `m_pre` and `preRebuildFp`, deriving `V ≤ 2 ^ w` from
`hrep.val_le_two_pow` (no `Memory.WellFormed` on `m_pre`). -/
theorem rebuild_lvl1_pre_facts (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w 0 scheme st padCard m_pre)
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (hmode : RebuildFullMode (canonicalSchedule h) d d' key opMode)
    (hkey : st.seeds.nodeAt 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) key = u₁)
    (hgood' : g_new.AllGoodSeeds ((canonicalSchedule h).paddedDom d'))
    (hsd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ j v → g_new.seed j hj v = st.seeds.seed j hj v)
    (hpre_mod : ModifiesStore (preRebuildFp h 1 u₁ u₁.val)
      (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hlen : len = (g_new.activeAt ((canonicalSchedule h).paddedDom d') 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let cnts := rootCountsOf fe m_pre
    let c1 := len - P.branchFactor 1 * P.nLow 2
    opMode ≠ 0 ∧ opMode ≤ 3 ∧
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe m₀ u) ∧
    (∃ vals, SharedRootPoolRep h w cnts vals (coreView h w 0 m₀ .rootPoolDir)
        ((rootPoolValSpan h).get (coreView h w 0 m₀)) ∧
      ∀ u < P.numNodes 1, ∀ i < readRootCount fe m_pre u,
        vals u i = readPoolSlot (rootPoolEnv fe) m_pre (poolSlotOf (rootPoolEnv fe) m_pre u i)) ∧
    ((opMode = 0 → cnts u₁.val = 0) ∧ (opMode = 1 → cnts u₁.val + 1 = c1) ∧
      (opMode = 2 → cnts u₁.val = c1 + 1) ∧ (opMode = 3 → cnts u₁.val = c1)) ∧
    ((opMode = 0 ∨ opMode = 1) → readRootCount fe m₀ u₁.val = cnts u₁.val ∧
      (∑ u ∈ Finset.range (2 * fe.numRoots), cnts u) + rebuildStage1Add P 1 len opMode ≤
        fe.poolCap) := by
  intro P fe cnts c1
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hV := hrep.val_le_two_pow
  obtain ⟨_, hrm, hdir, hval⟩ := rebuild_preFp_empty_tabs_rootMeta h u₁ u₁.val
  obtain ⟨_, hact_eq, _, _⟩ := rebuild_anc_congr hsd
  have hlen' : len = (st.seeds.activeAt (P.paddedDom d') 1 h1d u₁).card :=
    hlen.trans (congrArg Finset.card (hact_eq h1d _))
  have hhdr (u : ℕ) (hu : u < fe.numRoots) :=
    (rebuild_rootHdr_of_mod h hU hpre_mod hu (fun _ _ => hrm _)).1
  obtain ⟨vals, hcore, _⟩ := hrep.rootRep
  have hpool0 := rebuild_pool_of_mod h hU hV hpre_mod (hdir rfl) (hval rfl) hcore.pool
  have hcu : cnts u₁.val = readRootCount fe m_pre u₁.val :=
    ite_eq_left (show u₁.val < fe.numRoots from u₁.isLt)
  have hru : cnts u₁.val + P.branchFactor 1 * P.nLow 2 =
      (st.seeds.activeAt (P.paddedDom d) 1 h1d u₁).card := by
    rw [hcu, hrep.rootRep.count_eq_card_dom u₁]
    exact TreeSchedule.TreeState.card_root_dom_add_eq hwf u₁
  have hB_le : P.branchFactor 1 * P.nLow 2 ≤ len :=
    (((Nat.le_add_right _ _).trans (canonical_bridge_pool_params h).1).trans
      (g_new.load_bounds_of_allGoodSeeds hgood' h1d u₁).1).trans_eq hlen.symm
  obtain ⟨hne0, hle3, _⟩ := rebuild_mode_dom hmode
  refine ⟨hne0, hle3, fun u _ => (rootCountsOf_apply_congr (hhdr u)).symm,
    ⟨vals, (sharedRootPoolRep_core_iff h hU hV (le_refl _) cnts vals m₀).mp hpool0,
      fun u hu i hi => by
        obtain ⟨_, hrd, _⟩ := poolSlotOf_spec hcore.pool (lt_rootPoolEnv_numRoots (fe := fe) hu)
          (lt_of_lt_of_eq hi (ite_eq_left (show u < fe.numRoots from hu)).symm)
        exact hrd.symm⟩, ?_, fun h01 => ⟨(hhdr u₁.val u₁.isLt).trans hcu.symm,
      rbp_lvl1_push_cap hrep hwf hmode (h01.resolve_left hne0) hkey hgood' (hact_eq h1d _)⟩⟩
  dsimp only [c1]
  rcases hmode with ⟨rfl, hnk, v, rfl⟩ | ⟨rfl, hk, rfl⟩ | ⟨rfl, rfl⟩
  · rw [P.paddedDom_update_some, ← hkey, st.seeds.activeAt_insert_self, hkey,
      Finset.card_insert_of_notMem (fun ha => hnk (mem_activeAt_iff.mp ha).1)] at hlen'
    change len = (st.seeds.activeAt (P.paddedDom d) 1 h1d u₁).card + 1 at hlen'
    exact ⟨fun h' => by omega, fun _ => by omega, fun h' => by omega, fun h' => by omega⟩
  · have hma : key ∈ st.seeds.activeAt (P.paddedDom d) 1 h1d u₁ := mem_activeAt_iff.mpr ⟨hk, hkey⟩
    rw [P.paddedDom_update_none, st.seeds.activeAt_erase, Finset.card_erase_of_mem hma] at hlen'
    have hpos : 1 ≤ (st.seeds.activeAt (P.paddedDom d) 1 h1d u₁).card :=
      Finset.card_pos.mpr ⟨key, hma⟩
    exact ⟨fun h' => by omega, fun h' => by omega, fun _ => by omega, fun h' => by omega⟩
  · exact ⟨fun h' => by omega, fun h' => by omega, fun h' => by omega, fun _ => by omega⟩

end Lvl1

/-- Preserve root headers (at `m₀` and `m₂`), root `u₁`'s key/quotient arrays, and root `u₁`'s
B+-tree slice across `preRebuildFp`, `pass1Footprint`, and `pass2Footprint Set.univ`. -/
theorem rebuild_ge2_rootMeta_frame {w ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (hu₁ : u₁ < (canonicalSchedule h).numNodes 1)
    {m_pre m₀ m₁ m₂ : ℕ → ℕ}
    (hm0 : ModifiesStore (preRebuildFp h ℓ₀ u₀ u₁) (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀) (coreView h w 0 m₀) (coreView h w 0 m₁))
    (hm2 : ModifiesStore (pass2Footprint Set.univ) (coreView h w 0 m₁) (coreView h w 0 m₂)) :
    let fe := (canonicalTreeLayout h w 0).fe
    (∀ u < fe.numRoots,
      readRootCount fe m₀ u = readRootCount fe m_pre u ∧
      readRootInsCount fe m₀ u = readRootInsCount fe m_pre u) ∧
    (∀ u < fe.numRoots,
      readRootCount fe m₂ u = readRootCount fe m_pre u ∧
      readRootInsCount fe m₂ u = readRootInsCount fe m_pre u) ∧
    (∀ s < fe.tableCap1,
      readRootKey fe m₂ u₁ s = readRootKey fe m_pre u₁ s ∧
      readRootQuot fe m₂ u₁ s = readRootQuot fe m_pre u₁ s) ∧
    extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m₂ =
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_pre := by
  obtain ⟨_, hrm0, _, _⟩ := rebuild_preFp_empty_tabs_rootMeta h u₀ u₁
  have hFrm : ∀ i, i ∉ (rbpKeepPort .rootMeta ∅).bits .rootMeta := fun i hi =>
    Set.notMem_empty i ((rbp_keepPort_self .rootMeta ∅).subset hi)
  have hm_all := ((hm0.mono (rbp_sub_keepPort (r := .rootMeta) (S := ∅)
      (fun i hi => (hrm0 i hi).elim)) Set.Subset.rfl).trans
    (hm1.mono (rbp_sub_keepPort Set.Subset.rfl) Set.Subset.rfl)).trans
    (hm2.mono (rbp_sub_keepPort Set.Subset.rfl) Set.Subset.rfl)
  obtain ⟨hkq, hsl⟩ :=
    rebuild_rootMeta_of_mod h hU hm_all (Set.notMem_empty CoreRegion.rootMeta) hFrm ⟨u₁, hu₁⟩
  exact ⟨fun u hu => rebuild_rootHdr_of_mod h hU hm0 hu (fun _ _ => hrm0 _),
    fun u hu => rebuild_rootHdr_of_mod h hU hm_all hu (fun _ _ => hFrm _), hkq, hsl⟩

end PreAndLvl1

/-! ## Section 2: `2 ≤ ℓ₀ ≤ depth` Strict-Ancestor Framing and `Pass3AncCtx` -/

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
  {m_pre m₀ m₁ m₂ m_i m_sub : ℕ → ℕ}

private theorem rbp_wait_ys_card
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀) (j : ℕ) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    let D := (st.seeds.activeAt (rebuildPreDom P d key opMode) ℓ₀ hℓ₀ u₀).filter
      fun k => sl_pre k < ℓ₀
    ((Finset.range ys.length).filter fun r => (readExtEntry dec m₀ r).jExt < j).card =
      (D.filter fun x => sl_pre x < j).card := by
  intro P dec D
  refine Finset.card_bij (fun r hr => ys[r]'(Finset.mem_range.mp (Finset.mem_filter.mp hr).1))
    (fun r hr => ?_) (fun _ _ _ _ he => b.ys_nodup.getElem_inj_iff.mp he) (fun x hx => ?_)
  · obtain ⟨hrr, hjl⟩ := Finset.mem_filter.mp hr
    have hrl := Finset.mem_range.mp hrr
    have hje : (readExtEntry dec m₀ r).jExt = sl_pre (ys[r]'hrl) :=
      (b.drained_ext r hrl).readExtSlotLvl_eq
    refine Finset.mem_filter.mpr ⟨?_, lt_of_eq_of_lt hje.symm hjl⟩
    have hm : ys[r]'hrl ∈ ys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hrl)
    rwa [b.ys_toFinset, b.seeds_eq] at hm
  · obtain ⟨hxD, hxl⟩ := Finset.mem_filter.mp hx
    have hm : x ∈ ys.toFinset := by rwa [b.ys_toFinset, b.seeds_eq]
    obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    have hje : (readExtEntry dec m₀ r).jExt = sl_pre (ys[r]'hr) :=
      (b.drained_ext r hr).readExtSlotLvl_eq
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
      lt_of_eq_of_lt (hje.trans (congrArg sl_pre hrx)) hxl⟩, hrx⟩

private theorem rbp_ge2_anc_inner_frame {u₁ j : ℕ} (h2₀ : 2 ≤ ℓ₀)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    (hm0 : ModifiesStore (preRebuildFp h ℓ₀ u₀ u₁) (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀) (coreView h w 0 m₀) (coreView h w 0 m₁))
    (hm2 : ModifiesStore (pass2Footprint Set.univ) (coreView h w 0 m₁) (coreView h w 0 m₂))
    (hmi : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 m₂) (coreView h w 0 m_i))
    (hms : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w 0 m_i) (coreView h w 0 m_sub))
    {tbl : StorageTable ((canonicalSchedule h).idBits j) ((canonicalSchedule h).tableCap j)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound}
    (hir : InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val) ((canonicalSchedule h).quotUniv j)
      (canonicalSchedule h).valBound tbl m_pre) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
      (P.ancestorAt hlt.le u₀).val
    InnerTableRep ie (P.quotUniv j) P.valBound tbl m₁ ∧
    InnerTableMetaRep ie tbl.tableMeta m_sub := by
  intro P ie
  let uj := P.ancestorAt hlt.le u₀
  have hjd := hlt.trans_le hℓ₀
  have hir0 := rebuild_inner_of_mod h h2 hjd uj hm0 (fun _ => Set.notMem_empty _)
    (fun f hf _ hi hF => by
      rcases hF with hnr | ⟨h1, _⟩ | ⟨_, hd | ⟨hv, hbv⟩ | ⟨_, _, _, _, hp, _⟩⟩ |
          ⟨m, h2m, hmd, x, g, ⟨h0m, _⟩, hp, hb⟩
      · exact nodeSpan_port_not_nonRep h j uj.val f hnr
      · omega
      · exact nodeSpan_port_ne_shared h j uj.val f (Or.inr (Or.inr (Or.inr rfl))) hd
      · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j uj.val f hv) hbv hi
      · rcases hf with rfl | rfl <;> dsimp only [nodeSpanWith] at hp <;>
          split_ifs at hp
      · exact Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2 hjd.le h2m hmd
          uj.isLt x.isLt (fun he => Nat.ne_of_lt (hlt.trans_le h0m) (Prod.mk.inj he).1)
          hp.symm) hi hb) hir
  have hir1 := rebuild_inner_of_mod h h2 hjd uj hm1 (fun _ => Set.notMem_empty _)
    (fun f hf _ hi hF => by
      rcases hf with rfl | rfl
      · dsimp only [nodeSpanWith] at hF
        by_cases h3 : 3 ≤ j
        · rw [ite_eq_left h3] at hF
          obtain ⟨h3d, v, _, hb⟩ := hF
          exact Set.disjoint_left.mp (nodeSpanWith_disjoint (f₁ := .nodeMeta) (f₂ := .nodeMeta)
            h (Or.inl rfl) h2 hjd.le P.two_le_depth le_rfl uj.isLt v.isLt
            (fun he => Nat.ne_of_lt hjd (Prod.mk.inj he).1) (by
              dsimp only [nodeSpanWith]
              rw [ite_eq_left h3, ite_eq_left h3d])) hi hb
        · rw [ite_eq_right h3, ite_eq_left hjd] at hF
          exact Set.notMem_empty _ hF
      · rw [nodeSpan_payload_port] at hF
        exact Set.notMem_empty _ hF) hir0
  have hmeta2 := rebuild_innerMeta_of_mod h h2 hjd uj hm2 (fun _ _ hF => by
    dsimp only [nodeSpanWith] at hF
    split_ifs at hF <;> exact Set.notMem_empty _ hF) hir1.metaRep
  have hmetai := rebuild_innerMeta_of_mod h h2 hjd uj hmi (fun _ hi ⟨m, h2m, hmd, x, ⟨h0m, _⟩,
      _, _, hp, hb⟩ => Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2 hjd.le
        h2m hmd uj.isLt x.isLt (fun he => Nat.ne_of_lt (hlt.trans_le h0m) (Prod.mk.inj he).1)
        hp.symm) hi hb) hmeta2
  exact ⟨hir1, rebuild_innerMeta_of_mod h h2 hjd uj hms
    ((rebuild_subFp_ge2_empty (u₁ := u₁) h h2₀ u₀).2 h2 hjd.le hlt uj .nodeMeta) hmetai⟩

private theorem rbp_ge2_anc_frame {u₁ : ℕ} (hU : U ≤ 2 ^ w)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (hu₁ : u₁ < (canonicalSchedule h).numNodes 1)
    (hrep : TreeMemRep h w 0 scheme st_pre padCard m_pre)
    (hrdy_s : SeedsAndDescReady h w 0 g_new m_sub) (hseeds : st_pre.seeds = st.seeds)
    (hm0 : ModifiesStore (preRebuildFp h ℓ₀ u₀ u₁) (coreView h w 0 m_pre) (coreView h w 0 m₀))
    (hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀) (coreView h w 0 m₀) (coreView h w 0 m₁))
    (hm2 : ModifiesStore (pass2Footprint Set.univ) (coreView h w 0 m₁) (coreView h w 0 m₂))
    (hmi : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 m₂) (coreView h w 0 m_i))
    (hms : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w 0 m_i) (coreView h w 0 m_sub)) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    (∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v) ∧
    (readRootCount fe m_sub u₁ = readRootCount fe m_pre u₁ ∧
      readRootInsCount fe m_sub u₁ = readRootInsCount fe m_pre u₁) ∧
    (∀ s < fe.tableCap1,
      readRootKey fe m_sub u₁ s = readRootKey fe m_pre u₁ s ∧
      readRootQuot fe m_sub u₁ s = readRootQuot fe m_pre u₁ s) ∧
    extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_sub =
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_pre ∧
    (∀ j (_ : 2 ≤ j) (hlt : j < ℓ₀) tbl,
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) (P.quotUniv j) P.valBound tbl m_pre →
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) (P.quotUniv j) P.valBound tbl m₁ ∧
      InnerTableMetaRep (nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) tbl.tableMeta m_sub) ∧
    (∀ j (_ : 2 ≤ j) (hlt : j < ℓ₀) off k, k ≤ w →
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val
      ie.payloadBitOff ≤ off → off + k ≤ ie.payloadBitOff + innerPayloadBits ie →
      readBitsAt ie.streamBase off k w m_sub = readBitsAt ie.streamBase off k w m₂) ∧
    (∀ j (_ : 2 ≤ j) (hlt : j < ℓ₀) wl,
      WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) wl m₀ →
      WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val) wl m_sub) := by
  intro P fe
  obtain ⟨_, hhdr2, hkq2, hsl2⟩ := rebuild_ge2_rootMeta_frame hU u₀ hu₁ hm0 hm1 hm2
  obtain ⟨hse, hsd_s⟩ := rebuild_subFp_ge2_empty (u₁ := u₁) h h2₀ u₀
  have hFrm : ∀ i, i ∉ (rbpKeepPort .rootMeta ∅).bits .rootMeta := fun i hi =>
    Set.notMem_empty i ((rbp_keepPort_self .rootMeta ∅).subset hi)
  have hm_is := (hmi.mono (rbp_sub_keepPort (r := .rootMeta) (S := ∅)
      (fun i hi => (pass3InitSubFp_port_empty (rg := .rootMeta) h (by decide) i hi).elim))
      Set.Subset.rfl).trans
    (hms.mono (rbp_sub_keepPort (fun i hi => (hse (rg := .rootMeta) (by decide) i hi).elim))
      Set.Subset.rfl)
  obtain ⟨hc_s, hi_s⟩ := rebuild_rootHdr_of_mod h hU hm_is hu₁ (fun _ _ => hFrm _)
  obtain ⟨hkq_s, hsl_s⟩ :=
    rebuild_rootMeta_of_mod h hU hm_is (Set.notMem_empty CoreRegion.rootMeta) hFrm ⟨u₁, hu₁⟩
  have hm_sd := ((((hm0.mono (rbp_sub_keepPort (r := .seeds) Set.Subset.rfl) Set.Subset.rfl).trans
    (hm1.mono (rbp_sub_keepPort (Set.empty_subset _)) Set.Subset.rfl)).trans
    (hm2.mono (rbp_sub_keepPort (Set.empty_subset _)) Set.Subset.rfl)).trans
    (hmi.mono (rbp_sub_keepPort
      (fun i hi => (pass3InitSubFp_port_empty (rg := .seeds) h (by decide) i hi).elim))
      Set.Subset.rfl)).trans
    (hms.mono (rbp_sub_keepPort (fun i hi => (hse (rg := .seeds) (by decide) i hi).elim))
      Set.Subset.rfl)
  refine ⟨fun j hj v hns => (rebuild_seeds_off_of_pre hU u₀ (fun h1 => absurd h1 (Nat.ne_of_gt h2₀))
      hrep hrdy_s hm_sd (Set.notMem_empty _) (rbp_keepPort_self _ _).subset j hj v hns).trans
      (congrArg (fun sa => sa.seed j hj v) hseeds),
    ⟨hc_s.trans (hhdr2 u₁ hu₁).1, hi_s.trans (hhdr2 u₁ hu₁).2⟩,
    fun s hs => ⟨(hkq_s s hs).1.trans (hkq2 s hs).1, (hkq_s s hs).2.trans (hkq2 s hs).2⟩,
    hsl_s.trans hsl2, fun _ h2 hlt _ => rbp_ge2_anc_inner_frame h2₀ hℓ₀ h2 hlt hm0 hm1 hm2 hmi hms,
    fun j h2 hlt off k hkw hlo hhi => ?_, fun j h2 hlt wl hwl => ?_⟩
  · let uj := P.ancestorAt hlt.le u₀
    have hjd := hlt.trans_le hℓ₀
    exact (rebuild_inner_low_of_mod h h2 hjd uj hms hkw hlo hhi fun i hi _ _ hF =>
        hsd_s h2 hjd.le hlt uj .payload i hi (by rwa [nodeSpan_payload_port])).trans
      (rebuild_inner_low_of_mod h h2 hjd uj hmi hkw hlo hhi fun _ _ _ _ =>
        pass3InitSubFp_port_empty (rg := .valStore) h (by decide) _)
  · let uj := P.ancestorAt hlt.le u₀
    have hjd := hlt.le.trans hℓ₀
    exact pass3Anc_wait_of_mod h2 hjd uj hms (Set.notMem_empty _)
        (fun _ _ => hse (rg := .wait) (by decide) _) <|
      pass3Anc_wait_of_mod h2 hjd uj hmi (Set.notMem_empty _)
        (fun _ _ => pass3InitSubFp_port_empty (rg := .wait) h (by decide) _) <|
      pass3Anc_wait_of_mod h2 hjd uj hm2 (Set.notMem_empty _) (fun _ _ => Set.notMem_empty _) <|
      pass3Anc_wait_of_mod h2 hjd uj hm1 (Set.notMem_empty _)
        (fun _ hi ⟨m, h2m, hmd, x, ⟨h0m, _⟩, hb⟩ => Set.disjoint_left.mp
          (nodeSpanWith_disjoint (f₁ := .wait) (f₂ := .wait) h (Or.inl rfl) h2 hjd h2m hmd
            uj.isLt x.isLt (fun he => Nat.ne_of_lt (hlt.trans_le h0m) (Prod.mk.inj he).1) rfl)
          hi hb) hwl

private structure RbpAncEnv
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w padCard ℓ₀ extLen opMode : ℕ)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st st_pre : (canonicalSchedule h).TreeState) (g_new : (canonicalSchedule h).SeedAssignment)
    (d d' : (canonicalSchedule h).PaddedDict)
    (storeLvl sl_pre : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (key : Fin (canonicalSchedule h).paddedUniv)
    (vals_pre : ℕ → ℕ → ℕ) (ys : List (Fin (canonicalSchedule h).paddedUniv))
    (m_pre m₀ m₁ m_sub : ℕ → ℕ) : Prop where
  b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
    storeLvl sl_pre u₀ key vals_pre ys m_pre m₀
  sem : RebuildAncSem scheme st st_pre d d' sl_pre ℓ₀ opMode h2₀ hℓ₀ u₀ key
  sd : ∀ j (hj : j ≤ (canonicalSchedule h).depth) (v : Fin ((canonicalSchedule h).numNodes j)),
    ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v → g_new.seed j hj v = st.seeds.seed j hj v
  ev :
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    ExtTabValid (canonicalSchedule h) (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) ℓ₀
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode u₁ m_pre u₁) extLen m₀
  ext1 :
    let dec := mkCanonicalSlotDecodeCfg h w 0 0
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    ∀ r < extLen, readExtEntry dec m₁ r = readExtEntry dec m₀ r
  ext_s :
    let dec := mkCanonicalSlotDecodeCfg h w 0 0
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    ∀ r < extLen, readExtEntry dec m_sub r = readExtEntry dec m₀ r
  cnt_old :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    readRootCount fe m_sub u₁ = readRootCount fe m_pre u₁
  cnt_tc :
    let fe := (canonicalTreeLayout h w 0).fe
    readRootCount fe m_pre ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val ≤
      (canonicalSchedule h).tableCap 1
  kq :
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    ∀ s < fe.tableCap1,
      readRootKey fe m_sub u₁ s = readRootKey fe m_pre u₁ s ∧
      readRootQuot fe m_sub u₁ s = readRootQuot fe m_pre u₁ s

private theorem RbpAncEnv.not_ext_1 {j s : ℕ}
    (ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀ m₁ m_sub)
    (hnr : ∀ r < extLen,
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m_sub r).jExt = j →
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) m_sub r).sExt ≠ s) :
    ∀ r < extLen,
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁ r).jExt = j →
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁ r).sExt ≠ s :=
  fun r hr hj hse =>
    let he := (ae.ext_s r hr).trans (ae.ext1 r hr).symm
    hnr r hr ((congrArg ExtEntry.jExt he).trans hj) ((congrArg ExtEntry.sExt he).trans hse)

private theorem rbp_wait_cap {j : ℕ}
    (ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀ m₁ m_sub)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {wl : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
    (hinv : WaitListActiveInv st_pre.seeds (rebuildPreDom (canonicalSchedule h) d key opMode)
      sl_pre j h2 (hlt.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hlt.le u₀)
      ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode) ℓ₀ hℓ₀ u₀).filter
        fun k => sl_pre k < ℓ₀) wl) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    wl.entries.length + ((Finset.range extLen).filter fun r =>
      (readExtEntry dec m₀ r).jExt < j).card ≤ P.waitCap j := by
  intro P dec
  have hjd := hlt.le.trans hℓ₀
  let uj := P.ancestorAt hlt.le u₀
  let S_pre := rebuildPreDom P d key opMode
  let A := (st.seeds.activeAt S_pre j hjd uj).filter fun x => sl_pre x < j
  let D := (st.seeds.activeAt S_pre ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀
  obtain ⟨_, _, _, hSp_sub, _, _⟩ := rebuild_mode_dom ae.b.mode
  have hinj : Set.InjOn (st.seeds.idAt j (Nat.one_le_of_lt h2) hjd) A :=
    (st.seeds.injOn_idAt_activeAt ae.b.wf_padded.goodSeeds (Nat.one_le_of_lt h2) hjd uj).mono
      (Finset.coe_subset.mpr fun x hx =>
        let ⟨hS, hn⟩ := mem_activeAt_iff.mp (Finset.mem_filter.mp hx).1
        mem_activeAt_iff.mpr ⟨hSp_sub hS, hn⟩)
  have hwl_le : wl.entries.length ≤ (A \ D).card := by
    rw [← wl.card_dom, hinv.dom_eq, ae.b.seeds_eq]
    exact Finset.card_image_le
  have hys_f : ((Finset.range ys.length).filter fun r =>
      (readExtEntry dec m₀ r).jExt < j).card = (D.filter fun x => sl_pre x < j).card :=
    rbp_wait_ys_card ae.b j
  have hsum_A : (A \ D).card + (D.filter fun x => sl_pre x < j).card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp hb).1)]
    refine Finset.card_le_card (Finset.union_subset Finset.sdiff_subset fun x hx => ?_)
    obtain ⟨hxD, hxl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr
      ⟨st.seeds.activeAt_subset_ancestor hlt.le hℓ₀ u₀ (Finset.mem_filter.mp hxD).1, hxl⟩
  have hA_eq : A.card = (st_pre.nodeWait j h2 hjd uj).dom.card := by
    rw [ae.sem.wait_dom j h2 hlt uj, Finset.card_image_of_injOn hinj]
  by_cases hop1 : opMode = 1
  · have hlen : extLen = ys.length + 1 := ae.b.extLen_eq.trans (by rw [ite_eq_left hop1])
    have hf1 : ((Finset.range extLen).filter fun r => (readExtEntry dec m₀ r).jExt < j).card ≤
        ((Finset.range ys.length).filter fun r => (readExtEntry dec m₀ r).jExt < j).card + 1 := by
      rw [hlen, Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · exact Finset.card_insert_le _ _
      · exact Nat.le_succ _
    obtain ⟨hst, _⟩ := ae.b.prefix_keep (by omega)
    rcases ae.b.mode with ⟨_, hnk, v, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · obtain ⟨_, _, hact_j, _⟩ := rebuild_anc_congr ae.sd
      have hkj : st.seeds.nodeAt j hjd key = uj :=
        (st.seeds.ancestorAt_nodeAt hlt.le hℓ₀ key).symm.trans (congrArg _ ae.b.key_node)
      have hhi : (g_new.activeAt (P.paddedDom (Function.update d key (some v))) j hjd uj).card ≤
          P.nHigh j := (g_new.load_bounds_of_allGoodSeeds ae.b.good_new hjd uj).2
      rw [hact_j hlt hjd, P.paddedDom_update_some, ← hkj, st.seeds.activeAt_insert_self, hkj,
        Finset.card_insert_of_notMem (fun ha => hnk (mem_activeAt_iff.mp ha).1)] at hhi
      change (st.seeds.activeAt (P.paddedDom d) j hjd uj).card + 1 ≤ P.nHigh j at hhi
      have hlo : P.nLow j ≤ (st.seeds.activeAt (P.paddedDom d) j hjd uj).card :=
        (st.seeds.load_bounds_of_allGoodSeeds ae.b.wf_padded.goodSeeds hjd uj).1
      have hwd : (st.nodeWait j h2 hjd uj).dom.card =
          (st.seeds.activeAt (P.paddedDom d) j hjd uj).card - P.nLow j :=
        TreeSchedule.TreeState.card_nodeWait_dom_eq ae.b.wf_padded h2 hjd uj
      have hwc : P.nHigh j - P.nLow j = 2 * P.delta j := P.nHigh_sub_nLow (Nat.one_le_of_lt h2) hjd
      have hwc_def : P.waitCap j = 2 * P.delta j := rfl
      rw [hst, hwd] at hA_eq
      omega
    · omega
    · omega
  · have hlen : extLen = ys.length := by rw [ae.b.extLen_eq, ite_eq_right hop1, Nat.add_zero]
    rw [hlen, hys_f]
    exact ((Nat.add_le_add_right hwl_le _).trans hsum_A).trans
      (hA_eq.le.trans (WaitingList.card_dom_le _))

private theorem rbp_anc_root {vals₁ rawVals : ℕ → ℕ → ℕ}
    (ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀ m₁ m_sub)
    (hrep₁ : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) vals₁ m₁)
    (hraw_keep : ∀ s < prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      (∀ r < extLen, (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁ r).jExt = 1 →
        (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) m₁ r).sExt
          ≠ s) → rawVals ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s =
        vals₁ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s)
    (hins_old : readRootInsCount (canonicalTreeLayout h w 0).fe m_sub
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val =
      readRootInsCount (canonicalTreeLayout h w 0).fe m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val)
    (hsl :
      let fe := (canonicalTreeLayout h w 0).fe
      let u₁ := ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_sub =
        extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_pre) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0
    (∀ r < extLen, 1 ≤ (readExtEntry dec m_sub r).jExt ∧ (readExtEntry dec m_sub r).jExt < ℓ₀) ∧
    (∀ r₁ < extLen, ∀ r₂ < extLen,
      (readExtEntry dec m_sub r₁).jExt = (readExtEntry dec m_sub r₂).jExt →
      (readExtEntry dec m_sub r₁).sExt = (readExtEntry dec m_sub r₂).sExt → r₁ = r₂) ∧
    (∀ r < extLen, 2 ≤ (readExtEntry dec m_sub r).jExt →
      (readExtEntry dec m_sub r).sExt < P.tableCap (readExtEntry dec m_sub r).jExt) ∧
    (∀ r < extLen, (readExtEntry dec m_sub r).jExt = 1 →
      ((readExtEntry dec m_sub r).sExt < readRootCount fe m_sub u₁ ∧
        (readExtEntry dec m_sub r).hasOld = 1 ∧
        (readExtEntry dec m_sub r).oldId1 =
          readRootKey fe m_sub u₁ (readExtEntry dec m_sub r).sExt)
      ∨ (opMode = 1 ∧ (readExtEntry dec m_sub r).sExt = readRootCount fe m_sub u₁ ∧
        (readExtEntry dec m_sub r).hasOld ≠ 1)) ∧
    (opMode = 1 → ∃ r < extLen, (readExtEntry dec m_sub r).jExt = 1 ∧
      (readExtEntry dec m_sub r).sExt = readRootCount fe m_sub u₁) ∧
    readRootInsCount fe m_sub u₁ ≤ 2 * P.tableCap 1 ∧
    (∀ s₁ < readRootCount fe m_sub u₁, ∀ s₂ < readRootCount fe m_sub u₁,
      readRootKey fe m_sub u₁ s₁ = readRootKey fe m_sub u₁ s₂ → s₁ = s₂) ∧
    ValidRootSlice P (readRootInsCount fe m_sub u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice m_sub) (rootMapOf fe m_sub u₁) ∧
    (∀ s < readRootCount fe m_sub u₁,
      (∀ r < extLen, (readExtEntry dec m_sub r).jExt = 1 → (readExtEntry dec m_sub r).sExt ≠ s) →
      readRootQuot fe m_sub u₁ s < P.quotUniv 1 ∧ rawVals u₁ s < V) := by
  intro P fe u₁ dec
  have hu₁ : u₁ < P.numNodes 1 := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).isLt
  obtain ⟨_, hcore, _⟩ := ae.b.tree_rep.rootRep
  have hcnt_u := prePassCounts_self (fe := fe) (op := opMode) (mem := m_pre) hu₁
  refine ⟨fun r hr => ?_, fun r₁ h₁ r₂ h₂ hl hs => ae.ev.entry_inj r₁ h₁ r₂ h₂
      (by rwa [ae.ext_s r₁ h₁, ae.ext_s r₂ h₂] at hl)
      (by rwa [ae.ext_s r₁ h₁, ae.ext_s r₂ h₂] at hs),
    fun r hr hj2 => ?_, fun r hr hj1 => ?_, fun hop1 => ?_,
    hins_old.le.trans (hcore.insCount_le u₁ hu₁), fun s₁ h₁ s₂ h₂ he => ?_, ?_, fun s hs hnr => ?_⟩
  · obtain ⟨a, c, _⟩ := ae.ev.entry_valid r hr
    rw [ae.ext_s r hr]
    exact ⟨a, c⟩
  · obtain ⟨_, _, _, d2⟩ := ae.ev.entry_valid r hr
    rw [ae.ext_s r hr] at hj2 ⊢
    exact d2 hj2
  · rw [ae.ext_s r hr] at hj1 ⊢
    have hcfg : readExtEntry dec m₀ r =
        readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₀ r := rfl
    rw [ae.cnt_old, hcfg]
    rcases rebuild_ext_idx_cases ae.b.extLen_eq hr with hlt | ⟨hop1, rfl⟩
    · have hdi := ae.b.drained_ext r hlt
      obtain ⟨sE, hsE, hme, _, hre⟩ := hdi.lvl1_case (hdi.readExtSlotLvl_eq.symm.trans hj1)
      rw [hre]
      exact Or.inl ⟨hsE, rfl,
        (of_rootMapPrefix_eq_some hme).2.symm.trans (ae.kq sE (hsE.trans_le ae.cnt_tc)).1.symm⟩
    · rw [ae.b.fresh_ext hop1]
      exact Or.inr ⟨hop1, rfl, Nat.zero_ne_one⟩
  · have hrl : ys.length < extLen := by
      rw [ae.b.extLen_eq, ite_eq_left hop1]
      exact Nat.lt_succ_self _
    have he : readExtEntry dec m_sub ys.length = ⟨1, readRootCount fe m_pre u₁, 0, 0⟩ :=
      (ae.ext_s ys.length hrl).trans (ae.b.fresh_ext hop1)
    exact ⟨ys.length, hrl, congrArg ExtEntry.jExt he,
      (congrArg ExtEntry.sExt he).trans ae.cnt_old.symm⟩
  · rw [ae.cnt_old] at h₁ h₂
    exact hcore.key_inj u₁ hu₁ s₁ h₁ s₂ h₂
      ((ae.kq s₁ (h₁.trans_le ae.cnt_tc)).1.symm.trans
        (he.trans (ae.kq s₂ (h₂.trans_le ae.cnt_tc)).1))
  · rw [hins_old, hsl, rootMapOf, ae.cnt_old,
      rootMapPrefix_congr fun s hs => (ae.kq s (hs.trans_le ae.cnt_tc)).1]
    exact hcore.slice_valid u₁ hu₁
  · rw [ae.cnt_old] at hs
    have hsc := hs.trans_le ((Nat.le_add_right _ _).trans_eq hcnt_u.symm)
    obtain ⟨_, _, _, hv⟩ := hrep₁.root_bounds u₁ (lt_rootPoolEnv_numRoots (fe := fe) hu₁)
    exact ⟨lt_of_eq_of_lt (ae.kq s (hs.trans_le ae.cnt_tc)).2 (hcore.quot_lt u₁ hu₁ s hs),
      lt_of_eq_of_lt (hraw_keep s hsc (ae.not_ext_1 hnr)) (hv s hsc)⟩

private theorem rbp_anc_fresh
    (ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀ m₁ m_sub) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0
    (∀ y ∈ g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀, ∀ s < readRootCount fe m_sub u₁,
      (∀ r < extLen, (readExtEntry dec m_sub r).jExt = 1 → (readExtEntry dec m_sub r).sExt ≠ s) →
      (g_new.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) y).val ≠ readRootKey fe m_sub u₁ s) ∧
    (∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀), ∀ y ∈ g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀,
      ∀ sl : Fin (P.tableCap j),
      (∀ r < extLen, (readExtEntry dec m_sub r).jExt = j →
        (readExtEntry dec m_sub r).sExt ≠ sl.val) →
      (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table.tableMeta.slots sl ≠
        some (g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) y)) := by
  intro P fe u₁ dec
  obtain ⟨_, _, _, _, hSp_new, _⟩ := rebuild_mode_dom ae.b.mode
  obtain ⟨hro, hio⟩ := rebuild_kept_owners ae.b
  refine ⟨fun y hy s hs hnr => ?_, fun j h2 hlt y hy sl hnr heq => ?_⟩
  · rw [ae.cnt_old] at hs
    obtain ⟨x, hxa, _, hxne, hxk⟩ := hro s hs fun r hr hj hse =>
      hnr r hr ((congrArg ExtEntry.jExt (ae.ext_s r hr)).trans hj)
        ((congrArg ExtEntry.sExt (ae.ext_s r hr)).trans hse)
    rw [(ae.kq s (hs.trans_le ae.cnt_tc)).1, ← hxk]
    exact fun he => rebuild_anc_id_ne le_rfl (show 1 < ℓ₀ from h2₀) hℓ₀ u₀ ae.b.good_new hSp_new
      ae.sd hy hxa hxne (Fin.ext he)
  · obtain ⟨x, hxa, _, hxne, hxk⟩ := hio j h2 hlt sl _ (fun r hr hj hse =>
      hnr r hr ((congrArg ExtEntry.jExt (ae.ext_s r hr)).trans hj)
        ((congrArg ExtEntry.sExt (ae.ext_s r hr)).trans hse)) heq
    exact rebuild_anc_id_ne (Nat.one_le_of_lt h2) hlt hℓ₀ u₀ ae.b.good_new hSp_new ae.sd hy hxa
      hxne hxk.symm

private theorem rbp_anc_wait_init {j : ℕ}
    (ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre m₀ m₁ m_sub)
    (h2 : 2 ≤ j) (hlt : j < ℓ₀)
    {wl : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
      ((canonicalSchedule h).waitCap j)}
    (hwl : AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
      (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
      ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode) ℓ₀ hℓ₀ u₀).filter
        fun k => sl_pre k < ℓ₀) m_pre m₀ wl)
    (hwf_w : ∀ wl',
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt.le u₀).val) wl' m₀ →
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt.le u₀).val) wl' m_sub) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 0 (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0
    WaitingListRep (nodeWaitEnv P w (canonicalTreeLayout h w 0).mm.streamBase j
      (P.ancestorAt hlt.le u₀).val) wl m_sub ∧
    wl.entries.length + ((Finset.range extLen).filter fun r =>
      (readExtEntry dec m_sub r).jExt < j).card ≤ P.waitCap j ∧
    ∀ y ∈ g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀,
      g_new.idAt j (Nat.one_le_of_lt h2) (hlt.le.trans hℓ₀) y ∉ wl.dom := by
  intro P dec
  obtain ⟨_, _, _, _, hSp_new, _⟩ := rebuild_mode_dom ae.b.mode
  obtain ⟨hwr, hinv, _⟩ := hwl
  refine ⟨hwf_w _ hwr, ?_, fun y hy hmem => ?_⟩
  · rw [Finset.filter_congr (q := fun r => (readExtEntry dec m₀ r).jExt < j)
      (fun r hr => by rw [ae.ext_s r (Finset.mem_range.mp hr)])]
    exact rbp_wait_cap ae h2 hlt hinv
  · rw [hinv.dom_eq, ae.b.seeds_eq] at hmem
    obtain ⟨x, hxs, hxk⟩ := Finset.mem_image.mp hmem
    obtain ⟨hxf, hxnD⟩ := Finset.mem_sdiff.mp hxs
    obtain ⟨hxa, hxl⟩ := Finset.mem_filter.mp hxf
    exact rebuild_anc_id_ne (Nat.one_le_of_lt h2) hlt hℓ₀ u₀ ae.b.good_new hSp_new ae.sd hy hxa
      (fun hxu => hxnD (Finset.mem_filter.mpr
        ⟨mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp hxa).1, hxu⟩, hxl.trans hlt⟩)) hxk.symm

private theorem rbp_anc_inner_low {e₁ e₂ : ExtEntry} {rhs : ℕ} (hV : V ≤ 2 ^ w)
    (hpay : ∀ j (_ : 2 ≤ j) (hlt : j < ℓ₀) off k, k ≤ w →
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        ((canonicalSchedule h).ancestorAt hlt.le u₀).val
      ie.payloadBitOff ≤ off → off + k ≤ ie.payloadBitOff + innerPayloadBits ie →
      readBitsAt ie.streamBase off k w m_sub = readBitsAt ie.streamBase off k w m₂)
    (he : e₁ = e₂) (h2' : 2 ≤ e₁.jExt) (hlt' : e₁.jExt < ℓ₀)
    (hs' : e₂.sExt < (canonicalSchedule h).tableCap e₂.jExt)
    (h2m : ∀ (_ : 2 ≤ e₂.jExt) (hlt'' : e₂.jExt < ℓ₀),
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase e₂.jExt
        ((canonicalSchedule h).ancestorAt hlt''.le u₀).val
      readBitsAt ie.streamBase
        (ie.payloadBitOff + e₂.sExt * (ie.quotBits + ie.valBits) + ie.quotBits)
        (valLowBitsOf h) w m₂ = rhs) :
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase e₁.jExt
      ((canonicalSchedule h).ancestorAt hlt'.le u₀).val
    readBitsAt ie.streamBase
      (ie.payloadBitOff + e₁.sExt * (ie.quotBits + ie.valBits) + ie.quotBits)
      (valLowBitsOf h) w m_sub = rhs := by
  subst e₂
  intro ie
  exact (hpay e₁.jExt h2' hlt' _ _ (valLowBitsOf_le_w h hV)
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    ((Nat.add_le_add_left (valLowBitsOf_le h).1 _).trans
      (inner_slot_pay_le (e := ie) hs'))).trans (h2m h2' hlt')

/-- Build `Pass3AncCtx` at the post-`pass3Sub` state `s_sub` for `2 ≤ ℓ₀ ≤ depth` at `base = 0`
under `U ≤ 2 ^ w`, deriving `V ≤ 2 ^ w` from `b.tree_rep.val_le_two_pow` and off-subtree seed
agreement from the five-step footprint chain. -/
theorem rebuild_ge2_mk_anc_ctx (hU : U ≤ 2 ^ w)
    {vals₁ rawVals : ℕ → ℕ → ℕ}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv} {oc : Fin len → ℕ}
    {s₀ s_p1 s₁ s₂ s_i s_sub : Memory.State}
    {wl₀ : ∀ j, 2 ≤ j → j < ℓ₀ → WaitingList ((canonicalSchedule h).idBits j)
      ((canonicalSchedule h).idBits (j - 1)) ((canonicalSchedule h).waitCap j)}
    (b : RebuildGe2PreBundle h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre s₀.mem)
    (hwl₀ : ∀ j (h2 : 2 ≤ j) (hlt : j < ℓ₀),
      AncWaitOk h w 0 ℓ₀ hℓ₀ st_pre.seeds
        (rebuildPreDom (canonicalSchedule h) d key opMode) sl_pre u₀ j h2 hlt
        ((st_pre.seeds.activeAt (rebuildPreDom (canonicalSchedule h) d key opMode)
          ℓ₀ hℓ₀ u₀).filter fun k => sl_pre k < ℓ₀) m_pre s₀.mem (wl₀ j h2 hlt))
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g_new.activeAt ((canonicalSchedule h).paddedDom d') ℓ₀ hℓ₀ u₀)
    (hp1 : Pass1Post h w 0 scheme g_new ℓ₀ hℓ₀ u₀ xk oc
      (fun k => ((d' (xk k)).getD ⟨0, (canonicalSchedule h).val_pos⟩).val >>> valLowBitsOf h)
      s₀ c1 s_p1)
    (hrep₁ : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) vals₁ s₁.mem)
    (hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀) (coreView h w 0 s₀.mem) (coreView h w 0 s₁.mem))
    (hp2 : RebuildPass2Post h w ℓ₀
      ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val extLen opMode u₀
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) vals₁ s₁ s₂)
    (hraw_sib : ∀ u < 2 * (canonicalTreeLayout h w 0).fe.numRoots,
      u ≠ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val →
      ∀ i < prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre u,
        rawVals u i = vals₁ u i)
    (hraw_keep : ∀ s < prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val,
      (∀ r < extLen, (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) s₁.mem r).jExt
          = 1 →
        (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀
          ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val u₀.val) s₁.mem r).sExt
          ≠ s) → rawVals ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s =
        vals₁ ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val s)
    (hext_low :
      let P := canonicalSchedule h
      let u₁ := (P.ancestorAt (Nat.one_le_of_lt h2₀) u₀).val
      let Uext := rebuildUext g_new xk h2₀
      ∀ i ∈ Uext,
        let e := readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0 u₁ 0) s₁.mem (Uext.orderedRank i)
        (e.jExt = 1 → rawVals u₁ e.sExt % 2 ^ valLowBitsOf h =
          ((d' (xk i)).getD ⟨0, P.val_pos⟩).val % 2 ^ valLowBitsOf h) ∧
        (2 ≤ e.jExt → ∀ hlt : e.jExt < ℓ₀,
          let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase e.jExt
            (P.ancestorAt hlt.le u₀).val
          readBitsAt ie.streamBase
            (ie.payloadBitOff + e.sExt * (ie.quotBits + ie.valBits) + ie.quotBits)
            (valLowBitsOf h) w s₂.mem =
            ((d' (xk i)).getD ⟨0, P.val_pos⟩).val % 2 ^ valLowBitsOf h))
    (hext1 : ∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₁.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r)
    (hext_s : ∀ r < extLen, readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s_sub.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 0
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val 0) s₀.mem r)
    (hfr_s : totalSpaceWords h w ≤ s_sub.frontier) (hwf_s : Memory.WellFormed w s_sub)
    (hmi : ModifiesStore (pass3InitSubFp h ℓ₀ u₀) (coreView h w 0 s₂.mem) (coreView h w 0 s_i.mem))
    (hms : ModifiesStore (pass3SubFp h ℓ₀ u₀
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val)
      (coreView h w 0 s_i.mem) (coreView h w 0 s_sub.mem))
    (hrdy_s : SeedsAndDescReady h w 0 g_new s_sub.mem)
    (hpool_s : RootPoolRep (2 ^ (canonicalTreeLayout h w 0).fe.valBits)
      (rootPoolEnv (canonicalTreeLayout h w 0).fe)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode
        ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2₀) u₀).val m_pre) rawVals s_sub.mem)
    (hit_s : ∀ i < len, readItemTuple (canonicalItemBuf h w 0) s_sub.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i) :
    let P := canonicalSchedule h
    let u₁ := P.ancestorAt (Nat.one_le_of_lt h2₀) u₀
    Pass3AncCtx h w 0 ℓ₀ u₁.val len extLen opMode h2₀ hℓ₀ u₀ g_new xk (rebuildUext g_new xk h2₀)
      (fun k => ⟨((d' (xk k)).getD ⟨0, (canonicalSchedule h).val_pos⟩).val,
        (Fin.isLt _).trans_eq (canonicalSchedule_valBound h)⟩)
      (prePassCounts (canonicalTreeLayout h w 0).fe opMode u₁.val m_pre) rawVals
      (fun j h2 hlt => (st_pre.inner j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀)).table)
      wl₀ s_sub := by
  intro P u₁
  have h1₀ := Nat.one_le_of_lt h2₀
  obtain ⟨hsd, ⟨hcnt_old, hins_old⟩, hkq, hsl, hinf, hpay, hwf_w⟩ := rbp_ge2_anc_frame hU h2₀ hℓ₀
    u₀ u₁.isLt b.tree_rep hrdy_s b.seeds_eq b.pre_mod hm1 hp2.mod_p2 hmi hms
  obtain ⟨hext_add, hev⟩ := rebuild_ge2_ext_valid b hsd
  obtain ⟨_, hcore, _⟩ := b.tree_rep.rootRep
  have ae : RbpAncEnv h w padCard ℓ₀ extLen opMode h2₀ hℓ₀ scheme st st_pre g_new d d'
      storeLvl sl_pre u₀ key vals_pre ys m_pre s₀.mem s₁.mem s_sub.mem :=
    ⟨b, rebuild_anc_sem b, hsd, hev, hext1, hext_s, hcnt_old, rootCount_le_tc hcore u₁.isLt, hkq⟩
  obtain ⟨he_rg, he_inj, he_in, he_rt, he_rf, hr_ins, hr_inj, hr_sl, hr_keep⟩ :=
    rbp_anc_root ae hrep₁ hraw_keep hins_old hsl
  obtain ⟨hr_fr, hi_fr⟩ := rbp_anc_fresh ae
  have hU_card := rebuild_uext_card h2₀ hext_add hxk_inj hxk_img hp1
  obtain ⟨hi_iff, hi_ext⟩ := rebuild_item_ext_spec h2₀ hxk_img hp1 hit_s
  have hxk_act (i : Fin len) : xk i ∈ g_new.activeAt (P.paddedDom d') ℓ₀ hℓ₀ u₀ :=
    hxk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ i)
  have hload := SubtreeLoadReady.of_allGoodSeeds hℓ₀ u₀ b.good_new
  have hcnt_u := prePassCounts_self (fe := (canonicalTreeLayout h w 0).fe)
    (op := opMode) (mem := m_pre) u₁.isLt
  have hin_at (j : ℕ) (h2 : 2 ≤ j) (hlt : j < ℓ₀) :=
    hinf j h2 hlt _ (b.tree_rep.innerRep j h2 (hlt.trans_le hℓ₀) (P.ancestorAt hlt.le u₀))
  exact
    { univ_le := hU, frontier_le := (Nat.zero_add _).le.trans hfr_s, wf := hwf_s
      ready := hrdy_s, root_lt := u₁.isLt, uext_card := hU_card, item_ext_iff := hi_iff
      item_ext := hi_ext, ext_range := he_rg, ext_inj := he_inj, ext_root := he_rt
      ext_root_fresh := he_rf, pool_rep := hpool_s, cnt_u := hcnt_u.trans (by rw [hcnt_old])
      len_le := (hload.len_le_nHigh hxk_inj hxk_img h1₀).trans (nHigh_le_workMax P h1₀ hℓ₀)
      vals_oth := fun u hu hnu i hi => match hrep₁.root_bounds u hu with
        | ⟨_, _, _, hv⟩ => lt_of_eq_of_lt (hraw_sib u hu hnu i hi) (hv i hi)
      root_ins_le := hr_ins, root_key_inj := hr_inj, root_slice := hr_sl, root_keep := hr_keep
      root_low := fun i hi hj1 => by
        have hr := (orderedRank_lt_card hi).trans_eq hU_card
        rw [(hext_s _ hr).trans (hext1 _ hr).symm] at hj1 ⊢
        exact (hext_low i hi).1 hj1
      id_inj := fun j h1 hlt i₁ _ i₂ _ _ he => hxk_inj
        (g_new.injOn_idAt_activeAt b.good_new h1 (hlt.le.trans hℓ₀) (P.ancestorAt hlt.le u₀)
          (g_new.activeAt_subset_ancestor hlt.le hℓ₀ u₀ (hxk_act i₁))
          (g_new.activeAt_subset_ancestor hlt.le hℓ₀ u₀ (hxk_act i₂)) he)
      root_fresh := fun i _ _ => hr_fr (xk i) (hxk_act i), ext_inner := he_in
      val_le := b.tree_rep.val_le_two_pow, inner_meta := fun j h2 hlt => (hin_at j h2 hlt).2
      inner_keep := fun j h2 hlt sl hnr hsome => by
        have hir1 := (hin_at j h2 hlt).1
        obtain ⟨hq2, hv2⟩ := hp2.anc_inner_keep j h2 hlt sl (ae.not_ext_1 hnr)
        have hsp := inner_slot_pay_le (e := nodeInnerTableEnv h w
          (canonicalTreeLayout h w 0).mm.streamBase j (P.ancestorAt hlt.le u₀).val) sl.isLt
        exact ⟨(hpay j h2 hlt _ _ hir1.quotBits_le_w (Nat.le_add_right _ _)
            ((Nat.le_add_right _ _).trans hsp)).trans (hq2.trans (hir1.quot_eq sl hsome)),
          (hpay j h2 hlt _ _ hir1.valBits_le_w ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
            hsp).trans (hv2.trans (hir1.val_eq sl hsome))⟩
      inner_low := fun i hi hj2 hlt => by
        have hr := (orderedRank_lt_card hi).trans_eq hU_card
        obtain ⟨_, _, _, d2⟩ := hev.entry_valid _ hr
        refine rbp_anc_inner_low b.tree_rep.val_le_two_pow hpay
          ((hext_s _ hr).trans (hext1 _ hr).symm) hj2 hlt ?_ (hext_low i hi).2
        rw [hext1 _ hr]
        exact d2 (hj2.trans_eq (congrArg ExtEntry.jExt (hext_s _ hr)))
      inner_fresh := fun j h2 hlt i _ _ => hi_fr j h2 hlt (xk i) (hxk_act i)
      wait_init := fun j h2 hlt =>
        match rbp_anc_wait_init ae h2 hlt (hwl₀ j h2 hlt) (hwf_w j h2 hlt) with
        | ⟨a, c, f⟩ => ⟨a, c, fun i _ _ => f (xk i) (hxk_act i)⟩ }

end Ge2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
