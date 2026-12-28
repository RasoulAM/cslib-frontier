/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Base
import CslibFrontier.Computability.WordRAM.AddressSpace.ForLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.SentinelTop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.Stage
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Init
import CslibFrontier.Probability.PMF.Independence
import Mathlib.Tactic.Ring

/-!
# Full Tree Initialization on `coreSig`

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5, Algorithm 4) on the two-port
`coreSig` interface (`CorePort.cfg` read-only, `CorePort.core` anchored at `base = 0`), over
`Basis.exact` with `¬ReadsWidth`.

Defines the private prefix memory invariant (`InitMemInv`) and level-`1` initialization loop
(`loopPrologueCode` plus a `Code.loop` over `u₁ = 0, ..., P.numNodes 1 - 1` running
`exists_stageInit_core`, `SubtreeRehash.exists_initRootSubtree_core`, and `LoopRegsAt.inc_step`,
telescoping `cPot * rootForestPot` from `0`), then composes `exists_initStaticTables_core`,
`exists_writeHdr_core` (`sentCount = P.cap`, `padCard = 1`),
`exists_sampleTopRouterSentinel_core`, and the root loop into `exists_initTree_core`, establishing
`InitTreePost`, the exact independent `(scheme, seeds)` product law, and expected time
`cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n`.

## Main definitions

* `InitTreePost`: exposed `base = 0` memory postcondition witnessing `TreeState` and storage levels
  for `initPaddedDict` (`padCard = 1`, `sentCount = P.cap`, extracted seeds, `TreeStoreRep`,
  `TreeState.WellFormedPadded`, and `waitEntriesOf P st = canonFullWait P st.seeds S`).

## Main results

* `exists_initTree_core`: `h`-indexed, `w`-independent (not parameter-free), `¬ReadsWidth`
  two-port `CodeExecDist` initializer under strict `Fits w U`, strict `Fits w V`, and
  `Fits w (x.addressSpaces .core).frontier` (no `Fits w (U + n)` or zero-init required), achieving
  the exact `(scheme, seeds)` product law and `InitTreePost` in at most
  `cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n` expected steps.

## Implementation notes

* **Order and framing**: writing `(sentCount, padCard)` before top-router sampling keeps both the
  header and `StaticInitPost` via `TopRouterSentinelPost.read_eq_pre_forest` (packaged in
  `initMemInv_zero`). Populating the `6`-word packed header and `95` `canonicalCfgWord` slots
  belongs to the flat caller (`CorePort.cfg` is read-only).
* **Law**: `CodeExecDist.seq_const_exists`, `SubtreeSample.foldRootSubtrees_eq_initIdealTrunc`, and
  `Cslib.Probability.PMF.map_bind_pair_eq_of_fixed_second` yield the exact `(scheme, seeds)`
  product law.
* **Slots and boundaries**: `78` of `95` `canonicalCfgWord` slots are used logically (`94` of `95`
  physically read, `0..93`, slot `94` unread). Strict `Fits w U` (excluding `U = 2 ^ w`) comes
  from `exists_sampleTopRouterSentinel_core`; strict `Fits w V` and
  `Fits w (x.addressSpaces .core).frontier` come from `SubtreeRehash.exists_initRootSubtree_core`.
* **Closed witnesses**: two unconditional `private example`s (without unfolding `thresholdLogN`)
  run over dirty (all-`1`) memory: `depth = 2` (`U = 2 ^ w - 1`, `¬Fits w (U + n)`,
  `V ∈ {1, 2 ^ w - 1}`) lowered at `base = 2` via `Layout.exists_lowerCore_dirty_base_two`
  (witnessing `TreeStoreRep`, `TreeMemRep`, and `TreeState.WellFormedPadded`), and `4 ≤ depth`
  (`w = 2 * L + 1`, `U = 2 ^ (2 * L)`, `V = 2`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM
open Cslib.WordRAM.Realization (WordEncoding)
open Cslib.WordRAM.AddressSpace (CodeExecDist ofMem_bounded)
open Cslib.WordRAM.AddressSpace.Code (readsWidth_loop readsWidth_op)
open Cslib.DataStructure.WordRAM.AddressSpace (ModifiesStore)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open TreeSchedule.SeedAssignment
  (activeAt_congr_ancestors levelCoordEquiv_congr_ancestors mem_activeAt_iff
    primSetAt_congr_ancestors)
open Bitstream ClmulTabProg DfsCoordSpec Layout LeafSort RootStorage SchemeSampler
open SubtreePrePass SubtreeRehash SubtreeSample SubtreeSpace
open RouterEvalProg (extractNodeSeed)
open SubtreeRebuild (RebuildWaitSem)
open Cslib.Probability.PMF
  (RepInv bind_congr_on_support map_bind_pair_eq_of_fixed_second map_congr_on_support
    tsum_pure_mul)
open scoped ENNReal

section TreeInit

variable {U V n R p_min q_min p_max q_max : ℕ}
/-! ## Section 1: Prefix Memory Invariant -/

private abbrev InitScheme (h : ValidRegime U V n R p_min q_min p_max q_max) : Type :=
  DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))

private abbrev initSentSet (P : TreeSchedule) : Finset (Fin P.paddedUniv) :=
  P.paddedDom P.initPaddedDict

private abbrev initZeroVal (P : TreeSchedule) : Fin P.paddedUniv → Fin P.valBound :=
  fun _ => ⟨0, P.val_pos⟩

private structure InitRootDone (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : InitScheme h) (g : (canonicalSchedule h).SeedAssignment)
    (u : Fin ((canonicalSchedule h).numNodes 1)) (tc : ℕ)
    (st_u : (canonicalSchedule h).TreeState) (sl_u : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (rs : AddressSpaceStore CoreRegion) (row : ℕ → ℕ) : Prop where
  cnt_add :
    let P := canonicalSchedule h
    tc + P.branchFactor 1 * P.nLow 2 =
      (g.activeAt (initSentSet P) 1 (Nat.one_le_of_lt P.two_le_depth) u).card
  seed_good :
    ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (canonicalSchedule h).InSubtree 1 u j v →
      (canonicalSchedule h).IsGoodNodeSeed j (g.seed j hj v)
        (g.primSetAt (initSentSet (canonicalSchedule h)) j hj v)
  rep : RootSubtreeRep (canonicalSchedule h) w scheme st_u u tc
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get rs) row
  sl_bounds :
    let P := canonicalSchedule h
    ∀ x ∈ g.activeAt (initSentSet P) 1 (Nat.one_le_of_lt P.two_le_depth) u,
      1 ≤ sl_u x ∧ sl_u x ≤ P.depth
  node_sem :
    let P := canonicalSchedule h
    ∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v →
      NodeStoreSem g (initSentSet P) sl_u (initZeroVal P) h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v)
  inner_full :
    let P := canonicalSchedule h
    ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v →
      (st_u.inner j h2 hlt v).table.tableMeta.dom.card = P.tableCap j
  wait_sem :
    let P := canonicalSchedule h
    ∀ j (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v →
      RebuildWaitSem g (initSentSet P) sl_u h2 hjd v (st_u.nodeWait j h2 hjd v) ∧
      waitEntriesOf P st_u j v.val =
        canonSubtreeWaitEntries P g (initSentSet P) 1 (Nat.one_le_of_lt P.two_le_depth) u j v.val

/-- Non-exposed predicate asserting that every level-`1` root `u` with `u.val < k` holds a
completed `RootSubtreeRep`, good subtree seeds, exact node/waiting-list semantics, and canonical
waiting-list entries against pool row `vals u.val`. -/
private def InitDonePrefix (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (k : ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (u : Fin ((canonicalSchedule h).numNodes 1)), u.val < k →
    ∃ st_u sl_u, InitRootDone h w scheme (coreSeedsOf h w mem) u
      (readRootCount (canonicalTreeLayout h w 0).fe mem u.val) st_u sl_u
      (coreView h w 0 mem) (vals u.val)

/-- Flat `base = 0` memory invariant after initializing the first `k` level-`1` subtrees. -/
private structure InitMemInv (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (k : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Carry-less multiplication lookup table is valid. -/
  clmul : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w mem
  /-- Header region stores `sentCount = P.cap` and `padCard = 1`. -/
  hdr :
    let P := canonicalSchedule h
    let rs := coreView h w 0 mem
    (rs .hdr).readBits 0 (sentCountBitsOf P) = P.cap ∧ 1 ≤ 1 ∧
      (rs .hdr).readBits (sentCountBitsOf P) 1 = 1
  /-- Static tables and extracted leaf scheme hold in `CoreRegion.tabs`. -/
  tabs : StaticTabsRep (canonicalSchedule h) w scheme (coreView h w 0 mem .tabs)
  /-- Extracted level-`0` top-router seed is good on the initial sentinel domain. -/
  top_good :
    let P := canonicalSchedule h
    P.IsGoodNodeSeed 0
      ((coreSeedsOf h w mem).seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P (P.paddedDom P.initPaddedDict))
  /-- Every uninitialized level-`1` root `u ∈ [k, P.numNodes 1)` has stored count `0`. -/
  uninit_zero :
    ∀ u, k ≤ u → u < (canonicalSchedule h).numNodes 1 →
      readRootCount (canonicalTreeLayout h w 0).fe mem u = 0
  /-- Shared root value pool holds for `rootCountsOf` together with `InitDonePrefix` on `[0, k)`. -/
  forest :
    let rs := coreView h w 0 mem
    ∃ vals : ℕ → ℕ → ℕ,
      SharedRootPoolRep h w (rootCountsOf (canonicalTreeLayout h w 0).fe mem) vals
        (rs .rootPoolDir) ((rootPoolValSpan h).get rs) ∧
      InitDonePrefix h w scheme k vals mem

/-! ## Section 2: Pool Capacity, Invariant Lifecycle, and Full-Tree Splicing -/

private theorem init_card_activeAt_one_bounds {P : TreeSchedule} {g : P.SeedAssignment}
    (htop : P.IsGoodNodeSeed 0 (g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
      (primSetZero P (initSentSet P)))
    (u : Fin (P.numNodes 1)) :
    P.nLow 1 ≤ (g.activeAt (initSentSet P) 1 (Nat.one_le_of_lt P.two_le_depth) u).card ∧
      (g.activeAt (initSentSet P) 1 (Nat.one_le_of_lt P.two_le_depth) u).card ≤ P.nHigh 1 := by
  have hp : P.parentNode 0 u = ⟨0, P.numNodes_pos 0⟩ := Subsingleton.elim _ _
  rcases hs0 : g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ with ⟨r₀⟩
  rw [hs0] at htop
  have hc := g.card_activeAt_one_eq_bucketLoad (initSentSet P) u (by rwa [hp])
  rw [primSetAt_zero] at hc
  rw [hc]
  exact htop (P.childBranch 0 u)

private theorem init_coreSeeds_zero {w : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (mem : ℕ → ℕ) :
    (coreSeedsOf h w mem).seed 0 (Nat.zero_le _) ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ =
      extractNodeSeed (canonicalSchedule h) 0 (canonicalTreeLayout h w 0).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) 0) (canonicalSchedule h).cap w mem := by
  dsimp only [coreSeedsOf, extractAllSeeds, seedNodeBitOff, seedLevelBaseOff]
  rw [ite_eq_left rfl, Nat.zero_mul, Nat.add_zero]

private theorem init_rootCounts_lt {w u : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (mem : ℕ → ℕ) (hu : u < (canonicalSchedule h).numNodes 1) :
    rootCountsOf (canonicalTreeLayout h w 0).fe mem u =
      readRootCount (canonicalTreeLayout h w 0).fe mem u := by
  dsimp only [rootCountsOf]
  exact ite_eq_left hu

private theorem init_rootCounts_ge {w u : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (mem : ℕ → ℕ) (hu : (canonicalSchedule h).numNodes 1 ≤ u) :
    rootCountsOf (canonicalTreeLayout h w 0).fe mem u = 0 := by
  dsimp only [rootCountsOf]
  exact ite_eq_right (Nat.not_lt.mpr hu)

private theorem init_pool_cap {w len : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : InitScheme h} {mem : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hinv : InitMemInv h w scheme u₁.val mem) (hdone : InitDonePrefix h w scheme u₁.val vals mem)
    (hlen : len = ((coreSeedsOf h w mem).activeAt (initSentSet (canonicalSchedule h)) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card) :
    let P := canonicalSchedule h
    (∑ u ∈ Finset.range (2 * P.numNodes 1), rootCountsOf (canonicalTreeLayout h w 0).fe mem u) +
      (len - P.branchFactor 1 * P.nLow 2) ≤ P.rootValPoolCap := by
  intro P
  let fe := (canonicalTreeLayout h w 0).fe
  let g := coreSeedsOf h w mem
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let M := P.branchFactor 1 * P.nLow 2
  let c1 := len - M
  have hz : ∀ u, u₁.val ≤ u → u < P.numNodes 1 → readRootCount fe mem u = 0 := hinv.uninit_zero
  have hM_le : M ≤ P.nLow 1 := (Nat.le_add_right M _).trans (canonical_bridge_pool_params h).1
  have hclip : ∑ u ∈ Finset.range (2 * P.numNodes 1), rootCountsOf fe mem u =
      ∑ u : Fin (P.numNodes 1), readRootCount fe mem u.val := by
    have hhi : ∑ i ∈ Finset.range (P.numNodes 1), rootCountsOf fe mem (P.numNodes 1 + i) = 0 :=
      Finset.sum_eq_zero fun i _ => init_rootCounts_ge h mem (Nat.le_add_right _ i)
    rw [Nat.two_mul, Finset.sum_range_add, hhi, Nat.add_zero, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => init_rootCounts_lt h mem u.isLt
  have hpt (u : Fin (P.numNodes 1)) :
      (readRootCount fe mem u.val + if u = u₁ then c1 else 0) + M ≤
        (g.activeAt (initSentSet P) 1 h1d u).card := by
    have hlo := hM_le.trans (init_card_activeAt_one_bounds hinv.top_good u).1
    by_cases heq : u = u₁
    · rw [heq] at hlo ⊢
      rw [ite_eq_left rfl, hz u₁.val le_rfl u₁.isLt, Nat.zero_add]
      exact (Nat.sub_add_cancel (hlo.trans_eq hlen.symm)).le.trans_eq hlen
    · rw [ite_eq_right heq, Nat.add_zero]
      rcases Nat.lt_or_ge u.val u₁.val with hlt | hge
      · exact match hdone u hlt with | ⟨_, _, hd⟩ => hd.cnt_add.le
      · rw [hz u.val hge u.isLt, Nat.zero_add]
        exact hlo
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  have hcard : (initSentSet P).card = P.cap := by
    rw [initSentSet, P.paddedDom_initPaddedDict, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hact_sum : ∑ u : Fin (P.numNodes 1), (g.activeAt (initSentSet P) 1 h1d u).card = P.cap :=
    (Finset.card_eq_sum_card_fiberwise (s := initSentSet P) (t := Finset.univ)
      (f := g.nodeAt 1 h1d) (fun _ _ => Finset.mem_univ _)).symm.trans hcard
  have hNM : P.numNodes 1 * M = P.numNodes 2 * P.nLow 2 :=
    (Nat.mul_assoc _ _ _).symm.trans (congrArg (· * P.nLow 2) (P.numNodes_succ 1).symm)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ u₁ (fun _ => c1), ite_eq_left (Finset.mem_univ u₁),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hact_sum, hNM] at hsum
  change (∑ u ∈ Finset.range (2 * P.numNodes 1), rootCountsOf fe mem u) + c1 ≤ P.rootValPoolCap
  rw [hclip]
  exact Nat.le_sub_of_add_le hsum

private theorem InitRootDone.of_sibling {w tc tc' : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {scheme : InitScheme h}
    {g g' : (canonicalSchedule h).SeedAssignment}
    {u u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {st_u : (canonicalSchedule h).TreeState} {sl_u : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {rs rs' : AddressSpaceStore CoreRegion} {row row' : ℕ → ℕ}
    (hd : InitRootDone h w scheme g u tc st_u sl_u rs row)
    (hne : u ≠ u₁) (hmod : ModifiesStore (rootSubtreeWriteFp h u₁) rs rs')
    (hcnt : tc' = tc) (hrow : ∀ i < tc, row' i = row i)
    (hoff : ∀ (j : ℕ) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ j v → g'.seed j hj v = g.seed j hj v) :
    InitRootDone h w scheme g' u tc' st_u sl_u rs' row' := by
  let P := canonicalSchedule h
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnot {j : ℕ} {v : Fin (P.numNodes j)} (hv : P.InSubtree 1 u j v) :
      ¬ P.InSubtree 1 u₁ j v := fun ⟨_, ha₁⟩ => match hv with | ⟨_, ha⟩ => hne (ha.symm.trans ha₁)
  have hanc {j : ℕ} (hj : j ≤ P.depth) {v : Fin (P.numNodes j)} (hv : P.InSubtree 1 u j v)
      (i : ℕ) (hi : i ≤ j) :
      g'.seed i (hi.trans hj) (P.ancestorAt hi v) = g.seed i (hi.trans hj) (P.ancestorAt hi v) :=
    hoff i (hi.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi (hnot hv))
  have hact {j : ℕ} (hj : j ≤ P.depth) {v : Fin (P.numNodes j)} (hv : P.InSubtree 1 u j v) :
      g'.activeAt (initSentSet P) j hj v = g.activeAt (initSentSet P) j hj v :=
    activeAt_congr_ancestors (initSentSet P) hj v fun i hi => hanc hj hv i hi.le
  have hid {j : ℕ} (h1j : 1 ≤ j) (hj : j ≤ P.depth) {v : Fin (P.numNodes j)}
      (hv : P.InSubtree 1 u j v) {x : Fin P.paddedUniv} (hx : g.nodeAt j hj x = v) :
      g'.idAt j h1j hj x = g.idAt j h1j hj x :=
    (congrArg TreeSchedule.LevelCoord.id
      (levelCoordEquiv_congr_ancestors h1j hj v (fun i hi => (hanc hj hv i hi).symm) x hx)).symm
  have hact1 := hact h1d (P.inSubtree_refl u)
  refine ⟨(congrArg (· + P.branchFactor 1 * P.nLow 2) hcnt).trans
      (hd.cnt_add.trans (congrArg Finset.card hact1.symm)),
    fun j hj v hv => ?_, hd.rep.of_sibling_write hne hmod hcnt hrow,
    fun x hx => hd.sl_bounds x (Eq.mp (congrArg (x ∈ ·) hact1) hx),
    fun j h1j hjd v hv => (hd.node_sem j h1j hjd v hv).congr_ancestors (hanc hjd hv),
    hd.inner_full, fun j h2 hjd v hv => ?_⟩
  · rw [hoff j hj v (hnot hv),
      primSetAt_congr_ancestors (initSentSet P) hj v fun i hi => hanc hj hv i hi.le]
    exact hd.seed_good j hj v hv
  · obtain ⟨⟨hwd, hwl⟩, hwe⟩ := hd.wait_sem j h2 hjd v hv
    refine ⟨⟨?_, fun x hx hsl => ?_⟩, ?_⟩
    · rw [hwd, hact hjd hv]
      exact Finset.image_congr fun x hx =>
        (hid (Nat.one_le_of_lt h2) hjd hv (mem_activeAt_iff.mp (Finset.mem_filter.mp hx).1).2).symm
    · have hx' := Eq.mp (congrArg (x ∈ ·) (hact hjd hv)) hx
      have hnx := (mem_activeAt_iff.mp hx').2
      have ⟨h1p, hpj⟩ : 1 ≤ j - 1 ∧ j - 1 ≤ j := ⟨Nat.le_sub_of_add_le h2, Nat.sub_le j 1⟩
      have hvp : P.InSubtree 1 u (j - 1) (P.ancestorAt hpj v) :=
        ⟨h1p, (P.ancestorAt_trans h1p hpj v).trans (match hv with | ⟨_, ha⟩ => ha)⟩
      have hnxp := (g.ancestorAt_nodeAt hpj hjd x).symm.trans (congrArg (P.ancestorAt hpj) hnx)
      rw [hid (Nat.one_le_of_lt h2) hjd hv hnx, hid h1p (hpj.trans hjd) hvp hnxp]
      exact hwl x hx' hsl
    · rw [hwe, canonSubtreeWaitEntries_congr (g₁ := g') (g₂ := g) (initSentSet P) h1d u
        (fun i hi => hanc h1d (P.inSubtree_refl u) i hi.le)
        (fun m hm v' hv' => hoff m hm v' (hnot hv'))]

/-- Establish `InitMemInv` at `k = 0` and zero `rootForestPot` from the written header,
`StaticInitPost`, and `TopRouterSentinelPost`. -/
private theorem initMemInv_zero {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem₀ mem₁ : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hsc : readBitsAt (canonicalTreeLayout h w 0).mm.streamBase 0
      (sentCountBitsOf (canonicalSchedule h)) w mem₀ = (canonicalSchedule h).cap)
    (hpc : readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
      (sentCountBitsOf (canonicalSchedule h)) 1 w mem₀ = 1)
    (hst : StaticInitPost h w scheme mem₀) (htop : TopRouterSentinelPost h w mem₀ mem₁) :
    InitMemInv h w scheme 0 mem₁ ∧ rootForestPot (canonicalTreeLayout h w 0).fe mem₁ = 0 := by
  let P := canonicalSchedule h
  obtain ⟨hw_pos, _, hptr_w⟩ := basic_widths_of_hU h hU
  have hscb_w : sentCountBitsOf P ≤ w :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_left (by decide : 1 ≤ 2) P.cap)).trans hptr_w
  have hsch_sr : schemeBitOffOf P ≤ seedRegionOffOf P := coreStreamCut_mono h (by decide : 3 ≤ 4)
  have hst' : StaticInitPost h w scheme mem₁ := hst.congr_of_bits hU htop.clmul
    (fun _ _ hk _ hhi => htop.read_eq_pre_forest hU hk (Or.inl hhi))
    (fun _ _ hk hlo hhi => htop.read_eq_pre_forest hU hk (Or.inr ⟨hlo, hhi⟩))
  have hsc' := (htop.read_eq_pre_forest (off := 0) hU hscb_w
    (Or.inl ((by omega : 0 + sentCountBitsOf P ≤ sentCountBitsOf P + 1).trans hsch_sr))).trans hsc
  have hpc' := (htop.read_eq_pre_forest (off := sentCountBitsOf P) (width := 1) hU hw_pos
    (Or.inl hsch_sr)).trans hpc
  obtain ⟨hh1, hh2, _⟩ := hdr_top_core_eq (base := 0) h hU le_rfl mem₁
  have htabs := (staticTabsRep_core_iff (base := 0) h hU le_rfl scheme mem₁).mp
    ⟨hst'.schemeExtracted, hst'.mmTabRep, hst'.mmTransRep, hst'.chooseRep,
      hst'.descRep, hst'.dfsTabRep⟩
  obtain ⟨vals, hcore, _⟩ := hst'.rootRep
  have hpool := (sharedRootPoolRep_core_iff (base := 0) h hU hV le_rfl
    (rootCountsOf (canonicalTreeLayout h w 0).fe mem₁) vals mem₁).mp hcore.pool
  refine ⟨⟨hst'.clmulRep, ⟨hh1.trans hsc', le_rfl, hh2.trans hpc'⟩, htabs,
    Eq.mpr (congrArg (fun s => P.IsGoodNodeSeed 0 s _) (init_coreSeeds_zero h mem₁))
      htop.seed_good,
    fun u _ hu => by
      rw [hst'.rootRep.count_eq_card_dom ⟨u, hu⟩, StorageTable.dom_empty, Finset.card_empty],
    vals, hpool, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, hst'.rootPot_zero⟩

/-- Build `SubtreeRehash.InitRootSubtreeCtx` (and record preserved root counts and
`rootForestPot`) after staging root `u₁` from `InitMemInv` at `u₁.val`. -/
private theorem init_stage_ctx {w len : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem₀ mem₁ : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} (hU : U ≤ 2 ^ w) (hV : Fits w V)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (hinv : InitMemInv h w scheme u₁.val mem₀)
    (hpool : SharedRootPoolRep h w (rootCountsOf (canonicalTreeLayout h w 0).fe mem₀) vals
      (coreView h w 0 mem₀ .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem₀)))
    (hdone : InitDonePrefix h w scheme u₁.val vals mem₀)
    (hsp : StageInitPost h w u₁ ⟨mem₀, coreWords h w⟩ len ⟨mem₁, coreWords h w⟩) :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let g := coreSeedsOf h w mem₀
    P.nLow 1 ≤ len ∧
    len = (g.activeAt (P.paddedDom P.initPaddedDict) 1 (Nat.one_le_of_lt P.two_le_depth) u₁).card ∧
    rootCountsOf fe mem₁ = rootCountsOf fe mem₀ ∧
    (∀ u < P.numNodes 1, readRootCount fe mem₁ u = readRootCount fe mem₀ u) ∧
    rootForestPot fe mem₁ = rootForestPot fe mem₀ ∧
    ∃ origKey : Fin len → Fin P.paddedUniv,
      InitRootSubtreeCtx h w scheme g (P.paddedDom P.initPaddedDict) u₁ ⟨u₁.val, len⟩ origKey
        (fun _ => ⟨0, P.val_pos⟩) (rootCountsOf fe mem₀) vals mem₁ := by
  intro P fe g
  obtain ⟨_, htabs₁⟩ := hdr_tabs_of_toBits rfl
    (hsp.core_mod.toBits_eq (Set.notMem_empty _) Set.notMem_empty)
    (hsp.core_mod.toBits_eq (Set.notMem_empty _) Set.notMem_empty) hinv.hdr hinv.tabs
  obtain ⟨_, hmm₁, _, hch₁, hdesc₁, _⟩ :=
    (staticTabsRep_core_iff (base := 0) h hU le_rfl scheme mem₁).mpr htabs₁
  obtain ⟨hrc_eq, hcnt_eq, _, hpot_eq⟩ :=
    rootMeta_and_pot_of_coreModifies hU hsp.core_mod rfl rfl
  obtain ⟨origKey, hinj, himg, htup⟩ := hsp.items
  have hlen_eq : len = (g.activeAt (initSentSet P) 1
      (Nat.one_le_of_lt P.two_le_depth) u₁).card := by
    have hc := congrArg Finset.card himg
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
  obtain ⟨hnlo, hnhi⟩ := init_card_activeAt_one_bounds hinv.top_good u₁
  have hlen_lo : P.nLow 1 ≤ len := hnlo.trans_eq hlen_eq.symm
  have hcnt0 : readRootCount fe mem₀ u₁.val = 0 := hinv.uninit_zero u₁.val le_rfl u₁.isLt
  exact ⟨hlen_lo, hlen_eq, hrc_eq, fun u hu => (hcnt_eq u hu).1, hpot_eq, origKey,
    ⟨hU, hV, rfl, ⟨(Nat.sub_le _ _).trans hlen_lo, hlen_eq.le.trans hnhi⟩,
      ⟨hsp.ready.htab, hdesc₁, hsp.seeds_eq⟩, hmm₁, hch₁,
      harvestFootprint_preserves_pool hsp.core_mod (Set.disjoint_empty _) hpool,
      (init_rootCounts_lt h mem₀ u₁.isLt).trans hcnt0,
      (hcnt_eq u₁.val u₁.isLt).1.trans hcnt0, init_pool_cap u₁ hinv hdone hlen_eq, hinj, himg,
      fun k => { htup k with
        tags_eq := Prod.ext rfl
          ((Prod.mk.inj (htup k).tags_eq).2.trans (Nat.zero_shiftRight _).symm) },
      fun _ => Nat.zero_mod _⟩⟩

/-- Advance `InitMemInv` from `u₁.val` to `u₁.val + 1` across staging (`harvestFootprint ∅`) and
`SubtreeRehash.RehashLvl1Post` at `opMode = 0`, preserving all sibling roots `u < u₁`. -/
private theorem initMemInv_step {w len : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem₀ mem₁ mem₂ : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hinv : InitMemInv h w scheme u₁.val mem₀) (hdone : InitDonePrefix h w scheme u₁.val vals mem₀)
    (hmod_st : ModifiesStore (harvestFootprint ∅) (coreView h w 0 mem₀) (coreView h w 0 mem₁))
    (hcnt_st : ∀ u < (canonicalSchedule h).numNodes 1,
      readRootCount (canonicalTreeLayout h w 0).fe mem₁ u =
        readRootCount (canonicalTreeLayout h w 0).fe mem₀ u)
    (hlen_eq : len = ((coreSeedsOf h w mem₀).activeAt
      ((canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict) 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card)
    (hpost : RehashLvl1Post h w 0 len scheme (coreSeedsOf h w mem₀)
      ((canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict) u₁
      (fun _ => ⟨0, (canonicalSchedule h).val_pos⟩)
      (rootCountsOf (canonicalTreeLayout h w 0).fe mem₀) vals mem₁ mem₂) :
    InitMemInv h w scheme (u₁.val + 1) mem₂ := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w 0).fe
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hsub : ∀ rg, (harvestFootprint ∅).bits rg ⊆ (rehashLvl1Fp h 0 u₁).bits rg := fun rg => by
    cases rg with
    | scratch | items => exact Set.Subset.rfl
    | _ => exact Set.empty_subset _
  have hmod := (hmod_st.mono hsub Set.Subset.rfl).trans hpost.modifies
  have hmod_w := hmod.mono (rehashLvl1Fp_subset_rootSubtreeWriteFp 0 u₁) Set.Subset.rfl
  obtain ⟨hhdr', htabs'⟩ := hdr_tabs_of_toBits rfl
    (hmod.toBits_eq (Set.notMem_empty _) Set.notMem_empty)
    (hmod.toBits_eq (Set.notMem_empty _) Set.notMem_empty) hinv.hdr hinv.tabs
  have hcnt_oth (u : ℕ) (hu : u < P.numNodes 1) (hne : u ≠ u₁.val) :
      readRootCount fe mem₂ u = readRootCount fe mem₀ u :=
    (hpost.count_oth u hu hne).trans (hcnt_st u hu)
  have hrc_upd : Function.update (rootCountsOf fe mem₀) u₁.val
      (len - P.branchFactor 1 * P.nLow 2) = rootCountsOf fe mem₂ :=
    (rootCountsOf_update (fe := fe) u₁.isLt hpost.count_eq hcnt_oth).symm
  obtain ⟨vals', st_u, sl', hpool', hvals', _, hrep_u, hsl_u, hsem_u, hfull_u, hwait_u⟩ :=
    hpost.state
  refine ⟨hpost.ready.clmulRep, hhdr', htabs',
    Eq.mpr (congrArg (fun s => P.IsGoodNodeSeed 0 s _)
      (hpost.seed_off 0 (Nat.zero_le _) _ fun ⟨h1, _⟩ => Nat.not_succ_le_zero 0 h1)) hinv.top_good,
    fun u hge hu => (hcnt_oth u hu (by omega)).trans (hinv.uninit_zero u (by omega) hu),
    vals', Eq.mp (congrArg (fun c => SharedRootPoolRep h w c vals' _ _) hrc_upd) hpool',
    fun u hu => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
  · obtain ⟨st₀, sl₀, hd₀⟩ := hdone u hlt
    have hne_v : u.val ≠ u₁.val := Nat.ne_of_lt hlt
    have hu2 : u.val < 2 * P.numNodes 1 :=
      u.isLt.trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos)
    exact ⟨st₀, sl₀, hd₀.of_sibling (Fin.ne_of_val_ne hne_v) hmod_w (hcnt_oth u.val u.isLt hne_v)
      (fun i hi => hvals' u.val hu2 hne_v i (hi.trans_eq (init_rootCounts_lt h mem₀ u.isLt).symm))
      hpost.seed_off⟩
  · rw [Fin.ext heq]
    have hact_u1 : (coreSeedsOf h w mem₂).activeAt (initSentSet P) 1 h1d u₁ =
        (coreSeedsOf h w mem₀).activeAt (initSentSet P) 1 h1d u₁ :=
      activeAt_congr_ancestors (initSentSet P) h1d u₁ fun i hi =>
        hpost.seed_off i (hi.le.trans h1d) _ fun ⟨h1, _⟩ => Nat.not_lt.mpr h1 hi
    exact ⟨st_u, sl', (congrArg (· + P.branchFactor 1 * P.nLow 2) hpost.count_eq).trans
        (hpost.c1_add.trans (hlen_eq.trans (congrArg Finset.card hact_u1.symm))),
      hpost.seed_good,
      Eq.mpr (congrArg (fun tc => RootSubtreeRep P w scheme st_u u₁ tc _ _) hpost.count_eq) hrep_u,
      hsl_u, hsem_u, hfull_u, hwait_u⟩

private def initSpliceState (P : TreeSchedule) (g : P.SeedAssignment)
    (stOf : Fin (P.numNodes 1) → P.TreeState) : P.TreeState where
  topSeed := g.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
  roots u := (stOf u).roots u
  inner j h2 hlt v := (stOf (P.ancestorAt (Nat.one_le_of_lt h2) v)).inner j h2 hlt v
  leaves v := (stOf (P.ancestorAt (Nat.one_le_of_lt P.two_le_depth) v)).leaves v
  sentCount := P.cap

private theorem initSpliceState_node_congr (P : TreeSchedule) (g : P.SeedAssignment)
    (stOf : Fin (P.numNodes 1) → P.TreeState) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ P.depth)
    (v : Fin (P.numNodes j)) :
    let st := initSpliceState P g stOf
    let su := stOf (P.ancestorAt h1 v)
    st.nodeDom j h1 hj v = su.nodeDom j h1 hj v ∧
    (∀ (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) k,
      st.nodeQuery scheme j h1 hj v k = su.nodeQuery scheme j h1 hj v k) ∧
    (∀ h2 : 2 ≤ j, st.nodeWait j h2 hj v = su.nodeWait j h2 hj v) :=
  (initSpliceState P g stOf).node_congr (stOf (P.ancestorAt h1 v)) h1 hj v
    (fun he => by
      subst he
      dsimp only [initSpliceState]
      rw [P.ancestorAt_refl])
    (fun _ _ => rfl) (fun he => by
      subst he
      rfl)

private theorem init_splice_wf {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : InitScheme h} {g : (canonicalSchedule h).SeedAssignment}
    {tc : Fin ((canonicalSchedule h).numNodes 1) → ℕ}
    {stOf : Fin ((canonicalSchedule h).numNodes 1) → (canonicalSchedule h).TreeState}
    {slOf : Fin ((canonicalSchedule h).numNodes 1) → Fin (canonicalSchedule h).paddedUniv → ℕ}
    {rs : AddressSpaceStore CoreRegion} {vals : ℕ → ℕ → ℕ}
    (hseeds : (initSpliceState (canonicalSchedule h) g stOf).seeds = g)
    (htop : (canonicalSchedule h).IsGoodNodeSeed 0
      (g.seed 0 (Nat.zero_le _) ⟨0, (canonicalSchedule h).numNodes_pos 0⟩)
      (primSetZero (canonicalSchedule h) (initSentSet (canonicalSchedule h))))
    (hd : ∀ u : Fin ((canonicalSchedule h).numNodes 1),
      InitRootDone h w scheme g u (tc u) (stOf u) (slOf u) rs (vals u.val)) :
    let P := canonicalSchedule h
    ∃ sl : Fin P.paddedUniv → ℕ,
      (initSpliceState P g stOf).WellFormedPadded scheme P.initPaddedDict sl := by
  intro P
  let st := initSpliceState P g stOf
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let sl (x : Fin P.paddedUniv) : ℕ :=
    if x ∈ initSentSet P then slOf (g.nodeAt 1 h1d x) x else 0
  have hsd : st.seeds = g := hseeds
  have hsl_eq {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ P.depth) {v : Fin (P.numNodes j)}
      {x : Fin P.paddedUniv} (hx : x ∈ g.activeAt (initSentSet P) j hj v) :
      sl x = slOf (P.ancestorAt h1 v) x := by
    obtain ⟨hxS, hnx⟩ := mem_activeAt_iff.mp hx
    dsimp only [sl]
    rw [ite_eq_left hxS, harvest_nodeAt_of_inSubtree (u₀ := P.ancestorAt h1 v) h1 hj ⟨h1, rfl⟩ hnx]
  refine ⟨sl, show st.WellFormedPadded scheme P.initPaddedDict sl from
    ⟨?_, fun x hx => ?_, fun _ hx => ite_eq_right hx, fun j h1 hj v => ?_,
      fun j h1 hj v x val hdx hnx hslx => ?_,
      fun j h2 hlt v => (hd _).inner_full j h2 hlt v ⟨Nat.one_le_of_lt h2, rfl⟩,
      fun j h2 hj v => ?_, fun j h2 hj v x hxa hslx => ?_⟩⟩
  · rw [hsd]
    refine ⟨⟨P.matchesExternal_initPaddedDict.card_lo, P.matchesExternal_initPaddedDict.card_hi⟩,
      fun j hj v => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [primSetAt_zero, Subsingleton.elim v ⟨0, P.numNodes_pos 0⟩]
      exact htop
    · exact (hd (P.ancestorAt h1 v)).seed_good j hj v ⟨h1, rfl⟩
  · dsimp only [sl, initSentSet]
    rw [ite_eq_left hx]
    exact (hd (g.nodeAt 1 h1d x)).sl_bounds x (mem_activeAt_iff.mpr ⟨hx, rfl⟩)
  · obtain ⟨hnd, _, _⟩ := initSpliceState_node_congr P g stOf h1 hj v
    rw [hsd]
    exact (hnd.trans ((hd (P.ancestorAt h1 v)).node_sem j h1 hj v ⟨h1, rfl⟩).dom_eq).trans
      (congrArg (Finset.image _) (Finset.filter_congr fun x hx => by rw [hsl_eq h1 hj hx]))
  · obtain ⟨_, hnq, _⟩ := initSpliceState_node_congr P g stOf h1 hj v
    rw [hsd] at hnx ⊢
    have hxS : x ∈ initSentSet P :=
      (P.mem_paddedDom_iff P.initPaddedDict x).mpr (by rw [hdx, Option.isSome_some])
    have hval : val = ⟨0, P.val_pos⟩ := by
      dsimp only [TreeSchedule.initPaddedDict] at hdx
      split_ifs at hdx
      exact (Option.some.inj hdx).symm
    have hxa : x ∈ g.activeAt (initSentSet P) j hj v := mem_activeAt_iff.mpr ⟨hxS, hnx⟩
    rw [hval]
    exact (hnq scheme _).trans (((hd (P.ancestorAt h1 v)).node_sem j h1 hj v ⟨h1, rfl⟩).query_eq
      x hxa ((hsl_eq h1 hj hxa).symm.trans hslx))
  · obtain ⟨_, _, hnw⟩ := initSpliceState_node_congr P g stOf (Nat.one_le_of_lt h2) hj v
    obtain ⟨⟨hwd, _⟩, _⟩ := (hd _).wait_sem j h2 hj v ⟨Nat.one_le_of_lt h2, rfl⟩
    rw [hsd]
    exact ((congrArg WaitingList.dom (hnw h2)).trans hwd).trans (congrArg (Finset.image _)
      (Finset.filter_congr fun x hx => by rw [hsl_eq (Nat.one_le_of_lt h2) hj hx]))
  · obtain ⟨_, _, hnw⟩ := initSpliceState_node_congr P g stOf (Nat.one_le_of_lt h2) hj v
    obtain ⟨⟨_, hwl⟩, _⟩ := (hd _).wait_sem j h2 hj v ⟨Nat.one_le_of_lt h2, rfl⟩
    rw [hsd] at hxa ⊢
    exact (congrFun (congrArg WaitingList.lookup (hnw h2)) _).trans
      (hwl x hxa ((hsl_eq (Nat.one_le_of_lt h2) hj hxa).symm.trans_lt hslx))

/-- Splice a completed `InitMemInv` at `k = P.numNodes 1` into preserved `extractScheme` and a
full-tree `TreeState` and storage-level map satisfying `TreeStoreRep`,
`TreeState.WellFormedPadded`, and `waitEntriesOf P st = canonFullWait P st.seeds S`. -/
private theorem initMemInv_to_post {w : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem : ℕ → ℕ} (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hinv : InitMemInv h w scheme ((canonicalSchedule h).numNodes 1) mem) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w 0).mm.streamBase
    extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) mem = scheme ∧
    ∃ (st : P.TreeState) (sl : Fin P.paddedUniv → ℕ),
      st.seeds = extractAllSeeds P 0 sb P.cap w mem ∧
      st.sentCount = P.cap ∧
      TreeStoreRep h w scheme st 1 (coreView h w 0 mem) ∧
      st.WellFormedPadded scheme P.initPaddedDict sl ∧
      waitEntriesOf P st = canonFullWait P st.seeds (P.paddedDom P.initPaddedDict) := by
  intro P sb
  let g := coreSeedsOf h w mem
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨vals, hpool, hdone⟩ := hinv.forest
  let stOf (u : Fin (P.numNodes 1)) := (hdone u u.isLt).choose
  let slOf (u : Fin (P.numNodes 1)) := (hdone u u.isLt).choose_spec.choose
  have hd (u : Fin (P.numNodes 1)) := (hdone u u.isLt).choose_spec.choose_spec
  let st := initSpliceState P g stOf
  obtain ⟨_, _, htop_eq⟩ := hdr_top_core_eq (base := 0) h hU le_rfl mem
  have hstore : TreeStoreRep h w scheme st 1 (coreView h w 0 mem) := by
    refine ⟨hV, (clmulRep_core_iff (base := 0) h hU le_rfl mem).mp hinv.clmul, hinv.hdr,
      hinv.tabs, (init_coreSeeds_zero h mem).trans htop_eq.symm,
      rootCountsOf (canonicalTreeLayout h w 0).fe mem, vals, hpool,
      fun u hlo _ => init_rootCounts_ge h mem hlo, fun u => ?_⟩
    rw [init_rootCounts_lt h mem u.isLt]
    have hanc_ch (b : Fin (2 ^ P.branchBits 1)) {m : ℕ} (h1m : 1 ≤ m)
        {x : Fin (P.numNodes m)} (hx : P.InSubtree 2 (P.childNodeEquiv 1 (u, b)) m x) :
        P.ancestorAt h1m x = u :=
      match (P.inSubtree_step_iff u x).mpr (Or.inr ⟨b, hx⟩) with | ⟨_, ha⟩ => ha
    exact ⟨(hd u).rep.rootNode, fun b => ((hd u).rep.children b).congr_state
      (fun j h2j hlt x hx => congrArg (fun u' => (stOf u').inner j h2j hlt x)
        (hanc_ch b (Nat.one_le_of_lt h2j) hx))
      (fun x hx => congrArg (fun u' => (stOf u').leaves x) (hanc_ch b h1d hx))⟩
  have hmem_rep := (treeMemRep_iff_treeStoreRep (base := 0) h hU le_rfl scheme st mem).mpr hstore
  have hseeds : st.seeds = g := (extractAllSeeds_eq_of_treeMemRep hmem_rep).symm
  obtain ⟨sl, hwf⟩ := init_splice_wf (slOf := slOf) hseeds hinv.top_good hd
  refine ⟨((staticTabsRep_core_iff (base := 0) h hU le_rfl scheme mem).mpr hinv.tabs).1,
    st, sl, hseeds, rfl, hstore, hwf, ?_⟩
  rw [hseeds]
  funext j v
  dsimp only [waitEntriesOf, canonFullWait]
  split_ifs with hc
  · obtain ⟨h2, hj, hv⟩ := hc
    let u := P.ancestorAt (Nat.one_le_of_lt h2) ⟨v, hv⟩
    obtain ⟨_, _, hnw⟩ := initSpliceState_node_congr P g stOf (Nat.one_le_of_lt h2) hj ⟨v, hv⟩
    obtain ⟨_, hwe⟩ := (hd u).wait_sem j h2 hj ⟨v, hv⟩ ⟨Nat.one_le_of_lt h2, rfl⟩
    exact (congrArg (fun wl : WaitingList _ _ _ => wl.entries.map fun p => (p.1.val, p.2.val))
      (hnw h2)).trans ((waitEntriesOf_eq (stOf u) h2 hj ⟨v, hv⟩).symm.trans hwe)
  · rfl

/-! ## Section 3: Expected-Time Unit and Level-`1` Root Loop -/

/-- Expected-time scaling unit `(maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n` for full
tree initialization. -/
private abbrev initTimeUnit (q_min p_max n : ℕ) : ℕ :=
  (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n

/-- Component bounds comparing `1`, `n`, top-router round cost, depth, and level-`1` node counts
against `initTimeUnit q_min p_max n` and `Nat.logStar n`. -/
private theorem init_unit_bounds (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let u := initTimeUnit q_min p_max n
    1 ≤ u ∧ n ≤ u ∧ n * (routerRoundCostBound P 0 P.cap + 1) ≤ u ∧
      P.depth ≤ 3 * Nat.logStar n ∧ P.numNodes 1 * P.nFloor 1 ≤ n ∧ P.numNodes 1 ≤ n := by
  intro P u
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hrc : routerRoundCostBound P 0 P.cap ≤ maxLevelStepCost q_min p_max :=
    ((Nat.le_add_right _ _).trans
      (PathCheck.edgeCost_le_maxEdgeCost P (Nat.zero_lt_of_lt P.two_le_depth))).trans
      (maxEdgeCost_le_maxLevelStepCost h)
  have hls1 : 1 ≤ Nat.logStar n := (by decide : 1 ≤ 3).trans h.three_le_logStar
  exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_of_lt h.two_le_n)) hls1,
    (Nat.le_mul_of_pos_left n (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ hls1),
    ((Nat.mul_comm n _).le.trans (Nat.mul_le_mul_right n (Nat.add_le_add_right hrc 1))).trans
      (Nat.le_mul_of_pos_right _ hls1),
    Nat.le_of_succ_le ((congrArg (· + 1) (canonicalSchedule_depth h)).le.trans
      h.treeDepth_add_one_le_three_mul_logStar),
    (P.numNodes_mul_nFloor_le_cap h1d).trans_eq (canonicalSchedule_cap h),
    (P.numNodes_le_cap h1d).trans_eq (canonicalSchedule_cap h)⟩

/-- Bound the `33`-step prologue plus `P.numNodes 1` amortized root-initialization iterations by
`(cSt + 3 * cPot * cTot + 38) * initTimeUnit q_min p_max n`. -/
private theorem init_loop_cost_le (h : ValidRegime U V n R p_min q_min p_max q_max)
    (cSt cPot cTot : ℕ) :
    let P := canonicalSchedule h
    let bStep := cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1 +
      cPot * (cTot * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1) + 1
    33 + (2 + P.numNodes 1 * (bStep + 2)) ≤
      (cSt + 3 * cPot * cTot + 38) * initTimeUnit q_min p_max n := by
  intro P bStep
  let u := initTimeUnit q_min p_max n
  let Mq := maxLevelStepCost q_min p_max + 1
  let rc := routerRoundCostBound P 0 P.cap + 1
  obtain ⟨hU1, hn_U, hn_rc, hd_le, hNnf, hN1⟩ := init_unit_bounds h
  have hSt : P.numNodes 1 * (cSt * rc * P.nFloor 1) ≤ cSt * u :=
    (show P.numNodes 1 * (cSt * rc * P.nFloor 1) = cSt * ((P.numNodes 1 * P.nFloor 1) * rc) by
      ring).le.trans (Nat.mul_le_mul_left cSt ((Nat.mul_le_mul_right _ hNnf).trans hn_rc))
  have hIR : P.numNodes 1 * (cPot * (cTot * Mq * P.depth * P.nFloor 1)) ≤ 3 * cPot * cTot * u :=
    ((show P.numNodes 1 * (cPot * (cTot * Mq * P.depth * P.nFloor 1)) =
        cPot * cTot * (Mq * (P.numNodes 1 * P.nFloor 1) * P.depth) by ring).le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hNnf) hd_le))).trans_eq
      (show cPot * cTot * (Mq * n * (3 * Nat.logStar n)) =
        3 * cPot * cTot * (Mq * n * Nat.logStar n) by ring)
  have h3 : P.numNodes 1 * 3 ≤ 3 * u :=
    (Nat.mul_comm _ 3).le.trans (Nat.mul_le_mul_left 3 (hN1.trans hn_U))
  exact ((show 33 + (2 + P.numNodes 1 * (bStep + 2)) = 35 + P.numNodes 1 * (cSt * rc * P.nFloor 1) +
      P.numNodes 1 * (cPot * (cTot * Mq * P.depth * P.nFloor 1)) + P.numNodes 1 * 3 by
      dsimp only [bStep, Mq, rc]
      ring).le.trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.le_mul_of_pos_right 35 hU1) hSt) hIR) h3)).trans_eq
      (show 35 * u + cSt * u + 3 * cPot * cTot * u + 3 * u =
        (cSt + 3 * cPot * cTot + 38) * u by ring)

/-- Per-root seed-sampling kernel for the level-`1` initialization sweep, applying
`subtreeSeedPMF` on the initial sentinel domain for `u₁ < P.numNodes 1` and `PMF.pure` otherwise. -/
private noncomputable def initStepKernel (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : ℕ) (s : (canonicalSchedule h).SeedAssignment) :
    PMF (canonicalSchedule h).SeedAssignment :=
  if hu : u₁ < (canonicalSchedule h).numNodes 1 then
    subtreeSeedPMF (canonicalSchedule h) (canonicalSchedule_concentrationReady h)
      ((canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict) 1 ⟨u₁, hu⟩ s
  else PMF.pure s

/-- Append a `coreWords h w`-preserving `Layout.CoreStep` onto a `CoreRehashFrame`. -/
private theorem initFrame_of_step {r m w T : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
    {tmp : Fin m → Fin r} {c : AddressSpace.Code coreSig .exact r}
    {x y z : AddressSpace.Data CorePort r}
    (hf : CoreRehashFrame h w tmp x y) (hs : CoreStep w (coreWords h w) tmp c y z T) :
    CoreRehashFrame h w tmp x z :=
  hf.trans ⟨hs.bounded, hs.cfg_eq, hs.width_eq.trans hf.width_eq, hs.fr_eq,
    hs.regs_eq, hs.tail_eq⟩ fun j => ⟨j, rfl⟩

private structure InitLoopInv {r m : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (tmp : Fin m → Fin r) (hm : 18 ≤ m)
    (x₀ : AddressSpace.Data CorePort r) (k : ℕ) (z : AddressSpace.Data CorePort r) : Prop where
  frame : CoreRehashFrame h w tmp x₀ z
  regs : LoopRegsAt h w tmp hm k z
  mem : InitMemInv h w scheme k (z.addressSpaces .core).mem

private theorem exists_initLoopBody_core :
    ∃ (nB cSt cPot cTot : ℕ) (_ : 19 ≤ nB)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nB ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nB ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h))
            (leafN (canonicalSchedule h)))
          (x₀ : AddressSpace.Data CorePort r) (hm18 : 18 ≤ m),
          U ≤ 2 ^ w → Fits w V → CoreRehashReady h w x₀ →
          ∀ k < (canonicalSchedule h).numNodes 1, ∀ z,
            InitLoopInv h w scheme tmp hm18 x₀ k z →
            let P := canonicalSchedule h
            let fe := (canonicalTreeLayout h w 0).fe
            let Φ (q : AddressSpace.Data CorePort r) : ℝ≥0∞ :=
              ((cPot * rootForestPot fe (q.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
            let obs (q : AddressSpace.Data CorePort r) :=
              coreSeedsOf h w (q.addressSpaces .core).mem
            let bStep := cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1 +
              cPot * (cTot * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1) + 1
            ∃ (T₁ : ℝ≥0∞) (μ₁ : PMF (AddressSpace.Data CorePort r)),
              CodeExecDist w (emit tmp hm) z (fun t => (x₀.addressSpaces t).frontier) T₁ μ₁ ∧
              T₁ + ∑' y, μ₁ y * Φ y ≤ Φ z + (bStep : ℝ≥0∞) ∧
              μ₁.map obs = initStepKernel h k (obs z) ∧
              ∀ y ∈ μ₁.support, InitLoopInv h w scheme tmp hm18 x₀ (k + 1) y := by
  obtain ⟨nSt, cSt, _, eSt, hSt⟩ := exists_stageInit_core
  obtain ⟨nIR, cPot, cTot, eIR, hIR⟩ := exists_initRootSubtree_core
  refine ⟨max nSt (19 + nIR), cSt, cPot, cTot, (Nat.le_add_right 19 nIR).trans (le_max_right _ _),
    fun tmp hm => .seq (eSt tmp ((le_max_left _ _).trans hm))
      (.seq (eIR (fun i => tmp ⟨17 + i.val, by omega⟩) (fun j => tmp ⟨19 + j.val, by omega⟩))
        (.op (.exactBin .add (tmp ⟨17, by omega⟩) (tmp ⟨17, by omega⟩) (tmp ⟨16, by omega⟩)))),
    fun {r m} tmp hm htmp => ?_⟩
  have ⟨hmSt, hmIR⟩ := And.intro ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm)
  obtain ⟨hnwSt, hrunSt⟩ := hSt tmp hmSt htmp
  obtain ⟨hnwIR, hrunIR⟩ := hIR (fun i => tmp ⟨17 + i.val, by omega⟩)
    (fun j => tmp ⟨19 + j.val, by omega⟩) (slice_inj (off := 19) htmp hmIR)
    (fun i j => htmp.ne (Fin.ne_of_val_ne (show 17 + i.val ≠ 19 + j.val by omega)))
  refine ⟨nrw_seq hnwSt (nrw_seq hnwIR
      (mt (readsWidth_op _).mp fun hr => StandardOp.noConfusion hr)), ?_⟩
  intro U V n R p_min q_min p_max q_max w h scheme x₀ hm18 hU hV hx₀ k hk z ⟨hf, hregs, hinv⟩
    P fe Φ obs bStep
  let r17 : Fin r := tmp ⟨17, by omega⟩
  let tSt := cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1
  have hrdy := hf.toReady hx₀
  obtain ⟨_, _, _, _, hdesc₀, _⟩ :=
    (staticTabsRep_core_iff (base := 0) h hU le_rfl scheme _).mpr hinv.tabs
  obtain ⟨len, z₁, hs₁, hlen_reg, hregs₁, hsp⟩ :=
    hrunSt h ⟨k, hk⟩ z hrdy.bounded hrdy.width_eq hrdy.frontier_le hregs hinv.clmul hdesc₀
  have hf₁ := initFrame_of_step hf hs₁
  obtain ⟨vals, hpool, hdone⟩ := hinv.forest
  obtain ⟨hlen_lo, hlen_eq, hrc_st, hcnt_st, hpot_st, _, hctx⟩ :=
    init_stage_ctx hU hV ⟨k, hk⟩ hinv hpool hdone hsp
  have hin : z₁.regs ∘ (fun i : Fin 2 => tmp ⟨17 + i.val, by omega⟩) =
      WordEncoding.encode (⟨k, len⟩ : InitRootSubtreeArgs) := funext fun
    | ⟨0, _⟩ => hregs₁.u1_eq.trans (encInitRootSubtreeArgs_coord_0 ⟨k, len⟩).symm
    | ⟨1, _⟩ => hlen_reg.trans (encInitRootSubtreeArgs_coord_1 ⟨k, len⟩).symm
  obtain ⟨μ_ir, _, hcd_ir, hlaw_ir, hsup_ir, _, hfam⟩ := hrunIR z₁ (hf₁.toReady hx₀) hin hctx
  have hinc q (hq : q ∈ μ_ir.support) := hregs₁.inc_step htmp (hsup_ir q hq).1.bounded
    ((Nat.succ_le_of_lt hk).trans_lt (canonicalCfgWord_fits h hU hV.le 5)) fun j hj =>
      (hsup_ir q hq).1.regs_eq _ fun t => htmp.ne (Fin.ne_of_val_ne (show 19 + t.val ≠ j by omega))
  obtain ⟨hcd₂, hpot₂⟩ := (hcd_ir.mono_peak fun t => (hf₁.fr_eq t).le).seq_potential
    (μ₂ := fun q => PMF.pure (q.set r17 (k + 1))) (T₂ := fun _ => ((1 : ℕ) : ℝ≥0∞))
    (Φ₁ := Φ) (Φ₂ := Φ) (B₂ := ((1 : ℕ) : ℝ≥0∞))
    (fun q hq => (hinc q hq).1.toDist fun t =>
      ((hsup_ir q hq).1.fr_eq t).le.trans (hf₁.fr_eq t).le)
    (hfam (fun u _ => (congrFun hrc_st u).symm) cPot le_rfl)
    (fun q _ => (congrArg (((1 : ℕ) : ℝ≥0∞) + ·) (tsum_pure_mul (q.set r17 (k + 1)) Φ)).le.trans_eq
      (add_comm _ _))
  refine ⟨_, _, (hs₁.toDist fun t => (hf.fr_eq t).le).seq_pure hcd₂, ?_, ?_, fun y hy => ?_⟩
  · refine ((add_assoc (tSt : ℝ≥0∞) _ _).le.trans (add_le_add le_rfl hpot₂)).trans_eq ?_
    dsimp only [Φ, bStep, tSt, fe, P]
    rw [hpot_st, Nat.cast_add, Nat.cast_add, Nat.cast_add]
    ac_rfl
  · refine (PMF.map_comp (fun q : AddressSpace.Data CorePort r => q.set r17 (k + 1))
      μ_ir obs).trans ((hlaw_ir hlen_lo).trans ?_)
    dsimp only [initStepKernel]
    rw [dite_eq_left hk]
  · obtain ⟨q, hq, hyq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
    obtain ⟨hs_a, hr'⟩ := hinc q hq
    exact Eq.mpr (congrArg (InitLoopInv h w scheme tmp hm18 x₀ (k + 1))
      ((PMF.mem_support_pure_iff _ _).mp hyq))
      ⟨initFrame_of_step (hf₁.trans (hsup_ir q hq).1 fun t => ⟨⟨19 + t.val, by omega⟩, rfl⟩) hs_a,
        hr', initMemInv_step hinv hdone hsp.core_mod hcnt_st hlen_eq (hsup_ir q hq).2⟩

/-- Parameter-free, `¬ReadsWidth` two-port `coreSig` (`Basis.exact`) emitter running
`loopPrologueCode` and the level-`1` root-initialization loop `u₁ = 0, ..., P.numNodes 1 - 1` under
weak `U ≤ 2 ^ w` and strict `Fits w V`, telescoping `rootForestPot` from `0` to finish in at most
`cL * initTimeUnit q_min p_max n` expected steps with `foldStepPMF (initStepKernel h)` seed
marginal and `InitMemInv` at `P.numNodes 1`. -/
private theorem exists_initRootLoop_core :
    ∃ (nL cL : ℕ)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nL ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nL ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max)
          (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h))
            (leafN (canonicalSchedule h)))
          (x₀ y : AddressSpace.Data CorePort r),
          U ≤ 2 ^ w → Fits w V → CoreRehashReady h w x₀ → CoreRehashFrame h w tmp x₀ y →
          InitMemInv h w scheme 0 (y.addressSpaces .core).mem →
          rootForestPot (canonicalTreeLayout h w 0).fe (y.addressSpaces .core).mem = 0 →
          ∃ μ : PMF (AddressSpace.Data CorePort r),
            CodeExecDist w (emit tmp hm) y (fun t => (x₀.addressSpaces t).frontier)
              ((cL * initTimeUnit q_min p_max n : ℕ) : ℝ≥0∞) μ ∧
            μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
              foldStepPMF (initStepKernel h) 0 ((canonicalSchedule h).numNodes 1)
                (coreSeedsOf h w (y.addressSpaces .core).mem) ∧
            ∀ z ∈ μ.support, CoreRehashFrame h w tmp x₀ z ∧
              InitMemInv h w scheme ((canonicalSchedule h).numNodes 1)
                (z.addressSpaces .core).mem := by
  obtain ⟨nB, cSt, cPot, cTot, h19, eB, hB⟩ := exists_initLoopBody_core
  refine ⟨nB, cSt + 3 * cPot * cTot + 38, fun tmp hm => .seq (loopPrologueCode tmp (by omega))
      (.loop (.lt (tmp ⟨17, by omega⟩) (tmp ⟨14, by omega⟩)) (eB tmp hm)),
    fun {r m} tmp hm htmp => ?_⟩
  have hm18 : 18 ≤ m := by omega
  obtain ⟨hnwB, hrunB⟩ := hB tmp hm htmp
  refine ⟨nrw_seq (loopPrologue_nrw tmp hm18) (mt (readsWidth_loop _ _).mp hnwB), ?_⟩
  intro U V n R p_min q_min p_max q_max w h scheme x₀ y hU hV hx₀ hf hinv₀ hpot₀
  let P := canonicalSchedule h
  let bStep := cSt * (routerRoundCostBound P 0 P.cap + 1) * P.nFloor 1 +
    cPot * (cTot * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1) + 1
  have hrdy := hf.toReady hx₀
  obtain ⟨y₁, hs₁, hm₁, hregs₁⟩ := loopPrologue_exec h hU hV.le htmp hm18 hrdy.bounded hrdy.cfg
  have hf₁ := initFrame_of_step hf hs₁
  have h14 {k z} (hr : LoopRegsAt h w tmp hm18 k z) : z.regs (tmp ⟨14, by omega⟩) = P.numNodes 1 :=
    (hr.cfg_eq 14).trans (show canonicalCfgWord h w (loopSlots 14) = P.numNodes 1 from rfl)
  let Φ (q : AddressSpace.Data CorePort r) : ℝ≥0∞ :=
    ((cPot * rootForestPot (canonicalTreeLayout h w 0).fe (q.addressSpaces .core).mem : ℕ) : ℝ≥0∞)
  obtain ⟨T, μ, hcd, hpot, hlaw, hsup⟩ := CodeExecDist.loop_for_law_potential (n := P.numNodes 1)
    (cond := .lt (tmp ⟨17, by omega⟩) (tmp ⟨14, by omega⟩)) (body := eB tmp hm)
    (peakBound := fun t => (x₀.addressSpaces t).frontier) (B_step := fun _ => (bStep : ℝ≥0∞))
    (I := InitLoopInv h w scheme tmp hm18 x₀) (stepLaw := initStepKernel h)
    (obs := fun q => coreSeedsOf h w (q.addressSpaces .core).mem) (Φ := Φ)
    (fun k hk z hz => ⟨hz.regs.u1_eq.trans_lt (hk.trans_eq (h14 hz.regs).symm),
      hrunB h scheme x₀ hm18 hU hV hx₀ k hk z hz⟩)
    (fun _ hz hl => Nat.lt_irrefl _ (hz.regs.u1_eq.symm.trans_lt (lt_of_lt_of_eq hl (h14 hz.regs))))
    (P.numNodes 1) 0 (Nat.zero_add _) y₁
    ⟨hf₁, hregs₁, Eq.mpr (congrArg (InitMemInv h w scheme 0) hm₁) hinv₀⟩ (fun t => (hf₁.fr_eq t).le)
  have hT : T ≤ ((2 + P.numNodes 1 * (bStep + 2) : ℕ) : ℝ≥0∞) := by
    refine (le_self_add.trans hpot).trans_eq ?_
    dsimp only [Φ]
    rw [hm₁, hpot₀, Nat.mul_zero, Nat.cast_zero, zero_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add 2, Nat.cast_mul (P.numNodes 1), Nat.cast_add bStep 2,
      Nat.cast_ofNat]
  exact ⟨μ, ((hs₁.toDist fun t => (hf.fr_eq t).le).seq_pure hcd).mono
      (((add_le_add le_rfl hT).trans_eq (Nat.cast_add _ _).symm).trans
        (Nat.cast_le.mpr (init_loop_cost_le h cSt cPot cTot))),
    hlaw.trans (congrArg (foldStepPMF (initStepKernel h) 0 (P.numNodes 1) ∘ coreSeedsOf h w) hm₁),
    fun z hz => ⟨(hsup z hz).frame, (hsup z hz).mem⟩⟩

/-! ## Section 4: Public Postcondition and Full-Tree Composition -/

/-- Flat `base = 0` per-outcome memory postcondition for full tree initialization on
`CorePort.core`, witnessing an abstract `TreeState` and storage-level map for the all-sentinel
empty dictionary `initPaddedDict` with `padCard = 1`, `sentCount = P.cap`, primary-bank extracted
seeds, `TreeStoreRep` on `coreView h w 0 mem`, `TreeState.WellFormedPadded`, and canonical
waiting-list snapshot `canonFullWait`. -/
@[expose] def InitTreePost (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∃ (st : P.TreeState) (sl : Fin P.paddedUniv → ℕ),
    st.seeds = extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w mem ∧
    st.sentCount = P.cap ∧
    TreeStoreRep h w scheme st 1 (coreView h w 0 mem) ∧
    st.WellFormedPadded scheme P.initPaddedDict sl ∧
    waitEntriesOf P st = canonFullWait P st.seeds (P.paddedDom P.initPaddedDict)

private noncomputable abbrev initExtractScheme (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) (mem : ℕ → ℕ) : InitScheme h :=
  let P := canonicalSchedule h
  extractScheme (canonicalTreeLayout h w 0).mm.streamBase (schemeBitOffOf P) (schemeElemBitsOf P) w
    (leafU P) (leafN P) mem

private noncomputable abbrev initIdealSeedLaw (h : ValidRegime U V n R p_min q_min p_max q_max) :
    PMF (canonicalSchedule h).SeedAssignment :=
  let P := canonicalSchedule h
  Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
    (P.initIdealTrunc (P.depth + 1) le_rfl (P.paddedDom P.initPaddedDict) >>= fun ts =>
      pure ts.toFull)

private abbrev InitRootLoopPost {r m : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : InitScheme h) (tmp : Fin m → Fin r) (x₀ : AddressSpace.Data CorePort r)
    (s₀ : (canonicalSchedule h).SeedAssignment) (μ : PMF (AddressSpace.Data CorePort r)) : Prop :=
  μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) =
    foldStepPMF (initStepKernel h) 0 ((canonicalSchedule h).numNodes 1) s₀ ∧
  ∀ z ∈ μ.support, CoreRehashFrame h w tmp x₀ z ∧
    InitMemInv h w scheme ((canonicalSchedule h).numNodes 1) (z.addressSpaces .core).mem

private abbrev InitLoopPost {r m : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : InitScheme h) (tmp : Fin m → Fin r) (x₀ : AddressSpace.Data CorePort r)
    (law : PMF (canonicalSchedule h).SeedAssignment) (μ : PMF (AddressSpace.Data CorePort r)) :
    Prop :=
  μ.map (fun z => coreSeedsOf h w (z.addressSpaces .core).mem) = law ∧
  ∀ z ∈ μ.support, CoreRehashFrame h w tmp x₀ z ∧
    initExtractScheme h w (z.addressSpaces .core).mem = scheme ∧
    InitTreePost h w scheme (z.addressSpaces .core).mem

private theorem exists_initAfterStatic_core :
    ∃ (nA cA : ℕ)
      (emit : ∀ {r m : ℕ}, (Fin m → Fin r) → nA ≤ m → AddressSpace.Code coreSig .exact r),
      ∀ {r m : ℕ} (tmp : Fin m → Fin r) (hm : nA ≤ m), Function.Injective tmp →
        ¬(emit tmp hm).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max w : ℕ}
          (h : ValidRegime U V n R p_min q_min p_max q_max) (scheme : InitScheme h)
          (x₀ y : AddressSpace.Data CorePort r),
          Fits w U → Fits w V → CoreRehashReady h w x₀ → CoreRehashFrame h w tmp x₀ y →
          StaticInitPost h w scheme (y.addressSpaces .core).mem →
          ∃ μ : PMF (AddressSpace.Data CorePort r),
            CodeExecDist w (emit tmp hm) y (fun t => (x₀.addressSpaces t).frontier)
              ((cA * initTimeUnit q_min p_max n : ℕ) : ℝ≥0∞) μ ∧
            InitLoopPost h w scheme tmp x₀ (initIdealSeedLaw h) μ := by
  obtain ⟨nH, cH, eH, hH⟩ := exists_writeHdr_core
  obtain ⟨nTop, cTop, eTop, hTop⟩ := exists_sampleTopRouterSentinel_core
  obtain ⟨nL, cL, eL, hL⟩ := exists_initRootLoop_core
  refine ⟨max nH (max nTop nL), cH + cTop + cL, fun tmp hm =>
      .seq (eH tmp ((le_max_left _ _).trans hm))
        (.seq (eTop (tmp ∘ Fin.castLE (((le_max_left _ _).trans (le_max_right _ _)).trans hm)))
          (eL tmp (((le_max_right _ _).trans (le_max_right _ _)).trans hm))),
    fun {r m} tmp hm htmp => ?_⟩
  have hmTop : nTop ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  obtain ⟨hnwH, hrunH⟩ := hH tmp ((le_max_left _ _).trans hm) htmp
  obtain ⟨hnwTop, hrunTop⟩ := hTop _ (htmp.comp (Fin.castLE_injective hmTop))
  obtain ⟨hnwL, hrunL⟩ := hL tmp (((le_max_right _ _).trans (le_max_right _ _)).trans hm) htmp
  refine ⟨nrw_seq hnwH (nrw_seq hnwTop hnwL), ?_⟩
  intro U V n R p_min q_min p_max q_max w h scheme x₀ y hfitU hfitV hx₀ hf hst
  let P := canonicalSchedule h
  let u := initTimeUnit q_min p_max n
  let obs (q : AddressSpace.Data CorePort r) := coreSeedsOf h w (q.addressSpaces .core).mem
  have hrdy := hf.toReady hx₀
  obtain ⟨y₁, hs₁, hsc, hpc, hpres⟩ :=
    hrunH h y hfitU.le hfitV.le hrdy.bounded hrdy.cfg hrdy.width_eq hrdy.frontier_le
  have hf₁ := initFrame_of_step hf hs₁
  have ⟨hrdy₁, hst₁⟩ := And.intro (hf₁.toReady hx₀) (hpres scheme hst)
  obtain ⟨μ_top, hcd_top, hlaw_top, hsup_top⟩ := hrunTop h y₁ hfitU hfitV.le hrdy₁.bounded
    hrdy₁.cfg hrdy₁.width_eq hrdy₁.frontier_le hst₁.clmulRep hst₁.descRep
  obtain ⟨kL, hcd_tl, hkL⟩ := (hcd_top.mono_peak fun t => (hf₁.fr_eq t).le).seq_const_exists
    (B₂ := ((cL * u : ℕ) : ℝ≥0∞))
    (Q := fun y₂ μ₂ => InitRootLoopPost h w scheme tmp x₀ (obs y₂) μ₂) fun y₂ hy₂ => by
      obtain ⟨hbd, hce, hwe, hfe, hre, htp⟩ := hsup_top y₂ hy₂
      obtain ⟨hinv₀, hpot₀⟩ := initMemInv_zero hfitU.le hfitV.le hsc hpc hst₁ htp
      exact hrunL h scheme x₀ y₂ hfitU.le hfitV hx₀
        (hf₁.trans ⟨hbd, hce, hwe, hfe, hre, htp.tail_eq⟩ fun j => ⟨Fin.castLE hmTop j, rfl⟩)
        hinv₀ hpot₀
  obtain ⟨hU1, _, hn_rc, _, _, _⟩ := init_unit_bounds h
  have hcost : cH + (cTop * n * (routerRoundCostBound P 0 P.cap + 1) + cL * u) ≤
      (cH + cTop + cL) * u :=
    (Nat.add_le_add (Nat.le_mul_of_pos_right cH hU1) (Nat.add_le_add_right
      ((Nat.mul_assoc cTop n _).le.trans (Nat.mul_le_mul_left cTop hn_rc)) _)).trans_eq
      (by rw [Nat.add_mul (cH + cTop) cL u, Nat.add_mul cH cTop u, Nat.add_assoc (cH * u)])
  refine ⟨μ_top.bind kL, ((hs₁.toDist fun t => (hf.fr_eq t).le).seq_pure
      (hcd_tl.mono (Nat.cast_add _ _).symm.le)).mono
      ((Nat.cast_add _ _).symm.le.trans (Nat.cast_le.mpr hcost)), ?_, fun z hz => ?_⟩
  · let exG (q : AddressSpace.Data CorePort r) := extractNodeSeed P 0
      (canonicalTreeLayout h w 0).mm.streamBase (seedBaseOffOf P 0) P.cap w
      (q.addressSpaces .core).mem
    let rep (g0 : P.NodeSeed 0) := replaceSeedRow (obs y₁) 0 fun _ => g0
    have hμ₀ := ((map_congr_on_support μ_top obs (rep ∘ exG) fun y₂ hy₂ =>
        match hsup_top y₂ hy₂ with | ⟨_, _, _, _, _, htp⟩ => htp.seeds_eq).trans
      (PMF.map_comp exG μ_top rep).symm).trans (congrArg (PMF.map rep) hlaw_top)
    rw [PMF.map_bind, bind_congr_on_support μ_top _
      (fun y₂ => foldStepPMF (initStepKernel h) 0 (P.numNodes 1) (obs y₂))
      (fun y₂ hy₂ => (hkL y₂ hy₂).1)]
    refine (PMF.bind_map μ_top obs (foldStepPMF (initStepKernel h) 0 (P.numNodes 1))).symm.trans ?_
    exact foldRootSubtrees_eq_initIdealTrunc (canonicalSchedule_concentrationReady h)
      (P.paddedDom P.initPaddedDict) (obs y₁) hμ₀ (initStepKernel h) fun u₁ hu₁ s g => by
        dsimp only [initStepKernel]
        rw [dite_eq_left hu₁, subtreeSeedPMF_apply]
  · obtain ⟨y₂, hy₂, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hfz, hmz⟩ := (hkL y₂ hy₂).2 z hzy
    exact ⟨hfz, initMemInv_to_post hfitU.le hfitV.le hmz⟩

/-- Two-port `coreSig` (`Basis.exact`, `¬ReadsWidth`) full-tree initializer for the all-sentinel
empty dictionary, establishing `InitTreePost` on every outcome and the exact independent product
law of the extracted leaf permutation scheme (`DynamicMatching.schemePMF`) and the full-forest
primary-bank seed assignment (`initIdealTrunc`) in at most
`cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n` expected steps, with universal
scratch count `nScr` and constant `cInitTree`.

`emit h tmp` is indexed by the regime proof `h` (`w`-independent) and is **not** parameter-free,
inheriting its `h`-dependence from `exists_initStaticTables_core` (whose level-descriptor stage
unrolls `depth + 1` canonical rows; the header-write, top-router sampling, loop-prologue, staging,
and level-`1` subtree-initialization stages are parameter-free, and the theorem statement does not
bound code size).

Requires strict `Fits w U` (excluding `U = 2 ^ w`), strict `Fits w V`, and
`Fits w (x.addressSpaces .core).frontier`, without requiring `Fits w (U + n)` or zero-initialized
`CorePort.core` memory. Preserves `CorePort.cfg`, `CorePort.core` width and frontier, all registers
outside `tmp`, and all `CorePort.core` words at or above `coreWords h w` (not
`[totalSpaceWords h w, coreWords h w)`). -/
theorem exists_initTree_core :
    ∃ (nScr cInitTree : ℕ)
      (emit : ∀ {r U V n R p_min q_min p_max q_max : ℕ},
        ValidRegime U V n R p_min q_min p_max q_max → (Fin nScr → Fin r) →
        Cslib.WordRAM.AddressSpace.Code coreSig .exact r),
      ∀ {r U V n R p_min q_min p_max q_max : ℕ}
        (h : ValidRegime U V n R p_min q_min p_max q_max)
        (tmp : Fin nScr → Fin r), Function.Injective tmp →
        ¬(emit h tmp).ReadsWidth ∧
        ∀ {w : ℕ} (x : Cslib.WordRAM.AddressSpace.Data CorePort r),
          let P := canonicalSchedule h
          let sb := (canonicalTreeLayout h w 0).mm.streamBase
          let S := P.paddedDom P.initPaddedDict
          let exS (m : ℕ → ℕ) :=
            extractScheme sb (schemeBitOffOf P) (schemeElemBitsOf P) w (leafU P) (leafN P) m
          let q_init := Cslib.OracleComp.evalWith
            (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
            (P.initIdealTrunc (P.depth + 1) le_rfl S >>= fun ts => pure ts.toFull)
          Fits w U → Fits w V → x.Bounded w → CfgRep h w (x.addressSpaces .cfg) →
          (x.addressSpaces .core).width = w → coreWords h w ≤ (x.addressSpaces .core).frontier →
          Fits w (x.addressSpaces .core).frontier →
          ∃ μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort r),
            CodeExecDist w (emit h tmp) x (fun t => (x.addressSpaces t).frontier)
              ((cInitTree * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n : ℕ) : ℝ≥0∞)
              μ ∧
            μ.map (fun z => (exS (z.addressSpaces .core).mem,
                extractAllSeeds P 0 sb P.cap w (z.addressSpaces .core).mem)) =
              (DynamicMatching.schemePMF (leafU P) (leafN P)).bind (fun sc => q_init.map (sc, ·)) ∧
            ∀ z ∈ μ.support,
              z.Bounded w ∧ z.addressSpaces .cfg = x.addressSpaces .cfg ∧
              (z.addressSpaces .core).width = w ∧
              (z.addressSpaces .core).frontier = (x.addressSpaces .core).frontier ∧
              (∀ i, (∀ j, tmp j ≠ i) → z.regs i = x.regs i) ∧
              (∀ a, coreWords h w ≤ a →
                (z.addressSpaces .core).mem a = (x.addressSpaces .core).mem a) ∧
              InitTreePost h w (exS (z.addressSpaces .core).mem) (z.addressSpaces .core).mem := by
  obtain ⟨nI, cI, eI, hI⟩ := exists_initStaticTables_core
  obtain ⟨nA, cA, eA, hA⟩ := exists_initAfterStatic_core
  refine ⟨max nI nA, cI + cA, fun h tmp =>
      .seq (eI h (tmp ∘ Fin.castLE (le_max_left _ _))) (eA tmp (le_max_right _ _)),
    fun {r _ _ n _ _ q_min p_max _} h tmp htmp => ?_⟩
  obtain ⟨hnwI, hrunI⟩ := hI h _ (htmp.comp (Fin.castLE_injective (le_max_left nI nA)))
  obtain ⟨hnwA, hrunA⟩ := hA tmp (le_max_right nI nA) htmp
  refine ⟨nrw_seq hnwI hnwA, fun {w} x hfitU hfitV hx hcfg hw hfr hfr_fit => ?_⟩
  let unit := initTimeUnit q_min p_max n
  obtain ⟨μ_I, hcd_I, hlaw_I, hsup_I⟩ := hrunI x hfitU.le hfitV.le hx hcfg hw hfr
  obtain ⟨k, hcd, hk⟩ := hcd_I.seq_const_exists (B₂ := ((cA * unit : ℕ) : ℝ≥0∞))
    (Q := fun y μ₂ => InitLoopPost h w (initExtractScheme h w (y.addressSpaces .core).mem)
      tmp x (initIdealSeedLaw h) μ₂) fun y hy => by
      obtain ⟨hbd, hce, hwe, hfe, hre, hte, hst⟩ := hsup_I y hy
      exact hrunA h (initExtractScheme h w (y.addressSpaces .core).mem) x y hfitU hfitV
        ⟨hx, hcfg, hw, hfr, hfr_fit⟩
        ⟨hbd, hce, hwe, hfe, fun i hi => hre i fun j => hi (Fin.castLE (le_max_left _ _) j), hte⟩
        hst
  obtain ⟨_, hn_U, _, _, _, _⟩ := init_unit_bounds h
  have hcost : cI * n + cA * unit ≤
      (cI + cA) * (maxLevelStepCost q_min p_max + 1) * n * Nat.logStar n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left cI hn_U) _).trans_eq
      (by rw [Nat.mul_assoc (cI + cA), Nat.mul_assoc (cI + cA), Nat.add_mul cI cA])
  refine ⟨μ_I.bind k, hcd.mono ((Nat.cast_add _ _).symm.le.trans (Nat.cast_le.mpr hcost)),
    ?_, fun z hz => ?_⟩
  · refine (map_bind_pair_eq_of_fixed_second μ_I k _
      (fun y => initExtractScheme h w (y.addressSpaces .core).mem)
      (initIdealSeedLaw h) fun y hy => ?_).trans
      (congrArg (fun p => PMF.bind p fun sc => (initIdealSeedLaw h).map (sc, ·)) hlaw_I)
    obtain ⟨hl₂, hs₂⟩ := hk y hy
    refine Eq.trans ?_
      (congrArg (PMF.map (initExtractScheme h w (y.addressSpaces .core).mem, ·)) hl₂)
    rw [PMF.map_comp]
    exact map_congr_on_support (k y) _ _ fun z hz =>
      Prod.ext (match hs₂ z hz with | ⟨_, hsc, _⟩ => hsc) rfl
  · obtain ⟨y, hy, hzy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hf, hsc, hpost⟩ := (hk y hy).2 z hzy
    exact ⟨hf.bounded, hf.cfg_eq, hf.width_eq, hf.frontier_eq, hf.regs_eq, hf.tail_eq,
      Eq.mpr (congrArg (fun sc => InitTreePost h w sc _) hsc) hpost⟩


end TreeInit

/-! ## Section 5: Closed Non-Vacuity Witnesses -/


section Witnesses

private abbrev InitWitnessRep {U V n R p_min q_min p_max q_max r : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (μ : PMF (AddressSpace.Data CorePort r)) : Prop :=
  let P := canonicalSchedule h
  μ.map (fun z => (initExtractScheme h w (z.addressSpaces .core).mem,
      coreSeedsOf h w (z.addressSpaces .core).mem)) =
    (DynamicMatching.schemePMF (leafU P) (leafN P)).bind
      (fun sc => (initIdealSeedLaw h).map (sc, ·)) ∧
  ∃ (z : AddressSpace.Data CorePort r) (st : P.TreeState) (sl : Fin P.paddedUniv → ℕ),
    let m := (z.addressSpaces .core).mem
    let sc := initExtractScheme h w m
    z ∈ μ.support ∧ TreeStoreRep h w sc st 1 (coreView h w 0 m) ∧
    TreeMemRep h w 0 sc st 1 m ∧ st.WellFormedPadded sc P.initPaddedDict sl

/-- Unconditional `depth = 2` overflow-boundary witness (`U = 2 ^ w - 1`, `¬Fits w (U + n)`) at
both `V = 1` and `V = 2 ^ w - 1` over dirty (all-`1`) `CorePort.core` memory, verifying the exact
`(scheme, seeds)` product law, concrete `TreeStoreRep` / `TreeMemRep` / `WellFormedPadded`
inhabitation, and flat lowering at `base = 2` via `Layout.exists_lowerCore_dirty_base_two`. -/
private example :
    let s := thresholdLogN 1 2
    let L := 2 ^ (10 * s)
    let w := 2 * L + 1
    ∀ V, V = 1 ∨ V = 2 ^ w - 1 →
      ∃ (h : ValidRegime (2 ^ w - 1) V (2 ^ L) (2 ^ (L - s)) 1 1 2 1) (nScr T : ℕ)
        (flat : Cslib.WordRAM.Code .exact (nScr + 2 * 6 + 2 + 1 + 2))
        (x₀ : Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))
        (μ_c : PMF (AddressSpace.Data CorePort nScr))
        (ν : PMF (Cslib.WordRAM.Data (nScr + 2 * 6 + 2 + 1 + 2))),
        let Lf := 2 + fullSpaceWords h w
        let rg := CoreFlatRegs.mkContiguous nScr
        let st₀ := decodePhysStore h w 2 Lf x₀.mem
        (canonicalSchedule h).depth = 2 ∧ ¬Fits w ((2 ^ w - 1) + 2 ^ L) ∧ ¬flat.ReadsWidth ∧
        ExecCodeDistBounded w Lf flat x₀ ν ((3 : ℕ) + (26 + 3 * (T : ℝ≥0∞))) ∧
        RepInv ν (μ_c.map (AddressSpace.Data.embedPort CorePort.toPhys st₀))
          (decodePhysData h w 2 Lf rg) (PhysFlatFrame h w 2 Lf rg (x₀.set rg.rW w)) ∧
        InitWitnessRep h w μ_c ∧
        ∀ z ∈ ν.support, z.Bounded w ∧ z.mem 0 = 1 ∧ z.mem 1 = 1 ∧ z.mem Lf = 1 := by
  intro s L w V hV
  have h2w : 2 ≤ 2 ^ w := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have ⟨hV1, hfitV⟩ : 1 ≤ V ∧ Fits w V := hV.elim
    (fun he => ⟨he.ge, show V < 2 ^ w by omega⟩) (fun _ => ⟨by omega, show V < 2 ^ w by omega⟩)
  obtain ⟨h, hd2, hfitU, hnofit⟩ := Ops.exists_validRegime_depth_two_overflow hV1
  obtain ⟨nScr, cInit, emit, hInit⟩ := exists_initTree_core
  obtain ⟨hnw, hrun⟩ := hInit h id Function.injective_id
  let T := cInit * (maxLevelStepCost 1 2 + 1) * 2 ^ L * Nat.logStar (2 ^ L)
  obtain ⟨flat, x₀, μ_c, ν, hnw_f, hex_f, hrep, hwrep, hbd_f⟩ :=
    exists_lowerCore_dirty_base_two (T := T) (Q := InitWitnessRep h w) h hfitU.le hfitV.le hnw
      fun x hx hcfg hw hfr hfrf => by
        obtain ⟨μ, hcd, hl, hs⟩ := hrun x hfitU hfitV hx hcfg hw hfr hfrf
        obtain ⟨z, hz⟩ := μ.support_nonempty
        obtain ⟨_, _, _, _, _, _, ⟨st, sl, _, _, hr, hwf, _⟩⟩ := hs z hz
        exact ⟨μ, hcd, ⟨hl, z, st, sl, hz, hr,
          (treeMemRep_iff_treeStoreRep (base := 0) h hfitU.le le_rfl _ st _).mpr hr, hwf⟩⟩
  exact ⟨h, nScr, T, flat, x₀, μ_c, ν, hd2, hnofit, hnw_f, hex_f, hrep, hwrep, hbd_f⟩

/-- Unconditional `4 ≤ depth` witness (via `Ops.exists_validRegime_four_le_depth`, `w = 2 * L + 1`,
`U = 2 ^ (2 * L)`, `V = 2`) over dirty (all-`1`) `CorePort.core` memory, exercising inner-level
tables and the `3 ≤ depth` DFS lookup-table branch of `exists_initTree_core`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (nScr T : ℕ) (code : AddressSpace.Code coreSig .exact nScr)
      (x : AddressSpace.Data CorePort nScr) (μ : PMF (AddressSpace.Data CorePort nScr)),
      let w := 2 * L + 1
      4 ≤ (canonicalSchedule h).depth ∧ ¬code.ReadsWidth ∧
      CodeExecDist w code x (fun t => (x.addressSpaces t).frontier) (T : ℝ≥0∞) μ ∧
      InitWitnessRep h w μ := by
  obtain ⟨L, h, hL1, hd4⟩ := Ops.exists_validRegime_four_le_depth
  let w := 2 * L + 1
  have hfitU : Fits w (2 ^ (2 * L)) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hfitV : Fits w 2 :=
    show 2 < 2 ^ w from Nat.pow_lt_pow_right Nat.one_lt_two (show 1 < w by omega)
  have h1 : Fits w 1 := (by decide : 1 < 2).trans hfitV
  obtain ⟨nScr, cInit, emit, hInit⟩ := exists_initTree_core
  obtain ⟨hnw, hrun⟩ := hInit h id Function.injective_id
  let x : AddressSpace.Data CorePort nScr :=
    ⟨fun _ => 0, fun
      | .cfg => AddressSpace.ofMem w cfgWords (canonicalCfgWord h w)
      | .core => AddressSpace.ofMem w (coreWords h w) (fun _ => 1)⟩
  have hx : x.Bounded w := ⟨fun _ => fits_zero w, fun
    | .cfg => ofMem_bounded fun a _ => canonicalCfgWord_fits h hfitU.le hfitV.le a
    | .core => ofMem_bounded fun _ _ => h1⟩
  obtain ⟨μ, hcd, hlaw, hsup⟩ := hrun x hfitU hfitV hx ⟨le_rfl, fun _ hi => ite_eq_left hi⟩
    rfl le_rfl (canonicalCfgWord_fits h hfitU.le hfitV.le 36)
  obtain ⟨z, hz⟩ := μ.support_nonempty
  obtain ⟨_, _, _, _, _, _, ⟨st, sl, _, _, hr, hwf, _⟩⟩ := hsup z hz
  exact ⟨L, h, nScr, cInit * (maxLevelStepCost 1 1 + 1) * 2 ^ L * Nat.logStar (2 ^ L),
    emit h id, x, μ, hd4, hnw, hcd, ⟨hlaw, z, st, sl, hz, hr,
      (treeMemRep_iff_treeStoreRep (base := 0) h hfitU.le le_rfl _ st _).mpr hr, hwf⟩⟩

end Witnesses

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
