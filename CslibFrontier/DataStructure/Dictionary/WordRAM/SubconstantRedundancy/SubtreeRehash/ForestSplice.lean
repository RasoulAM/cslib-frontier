/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Tail

/-!
# Shared Level-`1` Forest-Splicing and Sibling-Transport Helpers (`SubtreeRehash.ForestSplice`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the per-root stored-subtree and post-resampling invariants
(`RootStored` and `RootDone`), their sibling-write / off-subtree seed-transport lemmas, and the
full-forest `TreeState` splicer `assembleRootState` with its `TreeStoreRep`, canonical
waiting-list, and `TreeState.WellFormedPadded` proofs, shared by `Init.Tree` and
`GlobalRehash.Exec`.

## Main definitions

* `RootStored`: per-root count, `RootSubtreeRep`, storage-level bounds, and `NodeStoreSem` at a
  level-`1` root `u` for an arbitrary active set `S` and value map `valOf`.
* `RootDone`: per-root post-resampling seed goodness, full inner tables, `RebuildWaitSem`, and
  canonical waiting-list entries over an arbitrary `TreeSchedule` and active set `S`.
* `assembleRootState`: splices per-root `TreeState` witnesses under a given level-`0` seed `s0'`
  and sentinel count `sc`.

## Main results

* `RootStored.of_sibling`: transports `RootStored` at `u ≠ u₁` across a `rootSubtreeWriteFp h u₁`
  store write and off-subtree seed agreement.
* `RootDone.of_sibling`: transports `RootDone` at `u ≠ u₁` across off-subtree seed agreement.
* `assembleRootState_storeRep`: proves `TreeStoreRep` and `st'.seeds = coreSeedsOf h w mem` at
  `base = 0` under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w`.
* `assembleRootState_wait_eq`: proves `waitEntriesOf P st' = canonFullWait P st'.seeds S`.
* `assembleRootState_wf`: proves `TreeState.WellFormedPadded` for `d'` over an arbitrary
  `TreeSchedule`, active set `S`, and value map `valOf`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

open Cslib.WordRAM
open Cslib.DataStructure.WordRAM.AddressSpace (ModifiesStore)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open TreeSchedule.SeedAssignment
  (activeAt_congr_ancestors levelCoordEquiv_congr_ancestors mem_activeAt_iff
    primSetAt_congr_ancestors)
open Bitstream ClmulTabProg DfsCoordSpec Layout LeafSort RootStorage
open SubtreePrePass SubtreeSample SubtreeSpace
open RouterEvalProg (extractNodeSeed)
open SubtreeRebuild (RebuildWaitSem)

/-! ## Section 1: Per-Root Invariants and Sibling Transport -/

section Stored

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Per-root count, `RootSubtreeRep`, storage-level bounds, and `NodeStoreSem` for level-`1` root
`u` over active set `S` and value map `valOf`. -/
structure RootStored (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (g : (canonicalSchedule h).SeedAssignment) (u : Fin ((canonicalSchedule h).numNodes 1))
    (tc : ℕ) (st_u : (canonicalSchedule h).TreeState)
    (sl_u : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (rs : AddressSpaceStore CoreRegion) (row : ℕ → ℕ) : Prop where
  /-- Root-table count plus saturated level-`2` child loads equals `u`'s active-set size. -/
  cnt_add :
    let P := canonicalSchedule h
    tc + P.branchFactor 1 * P.nLow 2 = (g.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u).card
  /-- Primary-bank `RootSubtreeRep` for `st_u` at root `u` against pool row `row`. -/
  rep : RootSubtreeRep (canonicalSchedule h) w scheme st_u u tc
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get rs) row
  /-- Every active key routed to `u` has assigned storage level in `[1, P.depth]`. -/
  sl_bounds :
    let P := canonicalSchedule h
    ∀ y ∈ g.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u, 1 ≤ sl_u y ∧ sl_u y ≤ P.depth
  /-- Every node in `u`'s subtree satisfies `NodeStoreSem` for `S`, `sl_u`, and `valOf`. -/
  node_sem :
    let P := canonicalSchedule h
    ∀ j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v →
      NodeStoreSem g S sl_u valOf h1j hjd v
        (st_u.nodeDom j h1j hjd v) (st_u.nodeQuery scheme j h1j hjd v)

/-- Transport `RootStored` at a sibling root `u ≠ u₁` across a `rootSubtreeWriteFp h u₁` write,
preserved count and pool-row prefix, and off-subtree seed agreement. -/
theorem RootStored.of_sibling {w tc tc' : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {g₁ g₂ : (canonicalSchedule h).SeedAssignment}
    {u u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {st_u : (canonicalSchedule h).TreeState} {sl_u : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {rs₁ rs₂ : AddressSpaceStore CoreRegion} {row₁ row₂ : ℕ → ℕ}
    (hs : RootStored h w scheme S valOf g₁ u tc st_u sl_u rs₁ row₁)
    (hne : u ≠ u₁) (hmod : ModifiesStore (rootSubtreeWriteFp h u₁) rs₁ rs₂)
    (hcnt : tc' = tc) (hrow : ∀ i < tc, row₂ i = row₁ i)
    (hoff : ∀ j (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬(canonicalSchedule h).InSubtree 1 u₁ j v → g₂.seed j hj v = g₁.seed j hj v) :
    RootStored h w scheme S valOf g₂ u tc' st_u sl_u rs₂ row₂ := by
  let P := canonicalSchedule h
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hact1 : g₂.activeAt S 1 h1d u = g₁.activeAt S 1 h1d u :=
    activeAt_congr_ancestors S h1d u fun i hi =>
      hoff i (hi.le.trans h1d) _ fun ⟨h1, _⟩ => Nat.not_lt.mpr h1 hi
  refine ⟨(congrArg (· + P.branchFactor 1 * P.nLow 2) hcnt).trans
      (hs.cnt_add.trans (congrArg Finset.card hact1.symm)),
    hs.rep.of_sibling_write hne hmod hcnt hrow,
    fun y hy => hs.sl_bounds y (Eq.mp (congrArg (y ∈ ·) hact1) hy),
    fun j h1j hjd v hv => (hs.node_sem j h1j hjd v hv).congr_ancestors fun i hi =>
      hoff i (hi.trans hjd) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi
        (fun ⟨_, hb⟩ => match hv with | ⟨_, ha⟩ => hne (ha.symm.trans hb)))⟩

end Stored

section Pure

/-- Per-root post-resampling seed goodness, full-inner-table, and canonical waiting-list invariant
over active set `S`. -/
structure RootDone {P : TreeSchedule} (S : Finset (Fin P.paddedUniv))
    (g : P.SeedAssignment) (u : Fin (P.numNodes 1))
    (st_u : P.TreeState) (sl_u : Fin P.paddedUniv → ℕ) : Prop where
  /-- Every seed in `u`'s subtree is good on `S`. -/
  good : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree 1 u j v → P.IsGoodNodeSeed j (g.seed j hj v) (g.primSetAt S j hj v)
  /-- Every inner table in `u`'s subtree is full. -/
  inner_full : ∀ j (h2 : 2 ≤ j) (hlt : j < P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree 1 u j v → (st_u.inner j h2 hlt v).table.tableMeta.dom.card = P.tableCap j
  /-- Every waiting list in `u`'s subtree satisfies `RebuildWaitSem` and matches
  `canonSubtreeWaitEntries`. -/
  wait_ok : ∀ j (h2 : 2 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree 1 u j v →
    RebuildWaitSem g S sl_u h2 hjd v (st_u.nodeWait j h2 hjd v) ∧
    waitEntriesOf P st_u j v.val =
      canonSubtreeWaitEntries P g S 1 (Nat.one_le_of_lt P.two_le_depth) u j v.val

/-- Transport `RootDone` at a sibling root `u ≠ u₁` across seed agreement outside `u₁`'s
subtree. -/
theorem RootDone.of_sibling {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {g₁ g₂ : P.SeedAssignment} {u u₁ : Fin (P.numNodes 1)}
    {st_u : P.TreeState} {sl_u : Fin P.paddedUniv → ℕ}
    (hd : RootDone S g₁ u st_u sl_u) (hne : u ≠ u₁)
    (hoff : ∀ j (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬P.InSubtree 1 u₁ j v → g₂.seed j hj v = g₁.seed j hj v) :
    RootDone S g₂ u st_u sl_u := by
  have hout {j : ℕ} {v : Fin (P.numNodes j)} (hin : P.InSubtree 1 u j v) :
      ¬P.InSubtree 1 u₁ j v := fun ⟨_, hb⟩ =>
    match hin with | ⟨_, ha⟩ => hne (ha.symm.trans hb)
  have hcanon := canonSubtreeWaitEntries_congr S (Nat.one_le_of_lt P.two_le_depth) u
    (fun j hj => (hoff j _ _ fun ⟨h1, _⟩ => by omega).symm)
    (fun j hj v hin => (hoff j hj v (hout hin)).symm)
  refine ⟨fun j hj v hin => ?_, hd.inner_full, fun j h2 hjd v hin => ?_⟩
  · rw [hoff j hj v (hout hin), primSetAt_congr_ancestors S hj v fun i hi =>
      hoff i (hi.le.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi.le (hout hin))]
    exact hd.good j hj v hin
  · obtain ⟨⟨hdom, hlk⟩, hent⟩ := hd.wait_ok j h2 hjd v hin
    have hanc (i : ℕ) (hi : i ≤ j) :=
      hoff i (hi.trans hjd) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi (hout hin))
    have hact : g₂.activeAt S j hjd v = g₁.activeAt S j hjd v :=
      activeAt_congr_ancestors S hjd v fun i hi => hanc i hi.le
    have hce {x : Fin P.paddedUniv} (hx : x ∈ g₂.activeAt S j hjd v) :=
      levelCoordEquiv_congr_ancestors (Nat.one_le_of_lt h2) hjd v hanc x (mem_activeAt_iff.mp hx).2
    refine ⟨⟨?_, fun x hx hsl => ?_⟩, hent.trans (congrFun (congrFun hcanon j) v.val)⟩
    · rw [hdom, ← hact]
      exact Finset.image_congr fun x hx =>
        (congrArg TreeSchedule.LevelCoord.id (hce (Finset.mem_filter.mp hx).1)).symm
    · have hnx := (mem_activeAt_iff.mp hx).2
      let vp := P.ancestorAt (Nat.sub_le j 1) v
      have hout_p : ¬P.InSubtree 1 u₁ (j - 1) vp :=
        P.not_inSubtree_ancestor_of_not_inSubtree (Nat.sub_le j 1) (hout hin)
      have hcep := levelCoordEquiv_congr_ancestors (Nat.le_sub_of_add_le h2)
        ((Nat.sub_le _ _).trans hjd) vp
        (fun i hi => hoff i _ _ (P.not_inSubtree_ancestor_of_not_inSubtree hi hout_p)) x
        ((g₂.ancestorAt_nodeAt (Nat.sub_le j 1) hjd x).symm.trans
          (congrArg (P.ancestorAt (Nat.sub_le j 1)) hnx))
      rw [show g₂.idAt j (Nat.one_le_of_lt h2) hjd x = g₁.idAt j (Nat.one_le_of_lt h2) hjd x from
          congrArg TreeSchedule.LevelCoord.id (hce hx),
        show g₂.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hjd) x =
          g₁.idAt (j - 1) (Nat.le_sub_of_add_le h2) ((Nat.sub_le _ _).trans hjd) x from
          congrArg TreeSchedule.LevelCoord.id hcep]
      exact hlk x (Eq.mp (congrArg (x ∈ ·) hact) hx) hsl

/-! ## Section 2: Full-Forest Splicing -/

/-- Splice per-root `TreeState` witnesses `stOf` under top seed `s0'` and sentinel count `sc`. -/
@[expose] def assembleRootState {P : TreeSchedule} (s0' : P.NodeSeed 0) (sc : ℕ)
    (stOf : Fin (P.numNodes 1) → P.TreeState) : P.TreeState where
  topSeed := s0'
  roots u := (stOf u).roots u
  inner j h2 hlt v := (stOf (P.ancestorAt (Nat.one_le_of_lt h2) v)).inner j h2 hlt v
  leaves v := (stOf (P.ancestorAt (Nat.one_le_of_lt P.two_le_depth) v)).leaves v
  sentCount := sc

private theorem assembleRootState_node_congr {P : TreeSchedule}
    (s0' : P.NodeSeed 0) (sc : ℕ) (stOf : Fin (P.numNodes 1) → P.TreeState)
    {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) :
    let st' := assembleRootState s0' sc stOf
    let u := P.ancestorAt h1 v
    st'.nodeDom j h1 hj v = (stOf u).nodeDom j h1 hj v ∧
    (∀ (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) k,
      st'.nodeQuery scheme j h1 hj v k = (stOf u).nodeQuery scheme j h1 hj v k) ∧
    (∀ h2 : 2 ≤ j, st'.nodeWait j h2 hj v = (stOf u).nodeWait j h2 hj v) :=
  (assembleRootState s0' sc stOf).node_congr (stOf (P.ancestorAt h1 v)) h1 hj v
    (fun he => by
      subst he
      exact congrArg (fun w => (stOf w).roots v) (P.ancestorAt_refl v).symm)
    (fun _ _ => rfl)
    (fun he => by
      subst he
      rfl)

/-- `assembleRootState` has canonical waiting lists `canonFullWait P st'.seeds S`. -/
theorem assembleRootState_wait_eq {P : TreeSchedule} {S : Finset (Fin P.paddedUniv)}
    {s0' : P.NodeSeed 0} {sc : ℕ} {g : P.SeedAssignment}
    {stOf : Fin (P.numNodes 1) → P.TreeState}
    {slOf : Fin (P.numNodes 1) → Fin P.paddedUniv → ℕ}
    (hsd : (assembleRootState s0' sc stOf).seeds = g)
    (hdone : ∀ u, RootDone S g u (stOf u) (slOf u)) :
    let st' := assembleRootState s0' sc stOf
    waitEntriesOf P st' = canonFullWait P st'.seeds S := by
  intro st'
  funext j v
  dsimp only [waitEntriesOf, canonFullWait]
  split_ifs with hc
  · obtain ⟨h2, hj, hv⟩ := hc
    let u := P.ancestorAt (Nat.one_le_of_lt h2) ⟨v, hv⟩
    obtain ⟨_, _, hwn⟩ := assembleRootState_node_congr s0' sc stOf
      (Nat.one_le_of_lt h2) hj ⟨v, hv⟩
    obtain ⟨_, hent⟩ := (hdone u).wait_ok j h2 hj ⟨v, hv⟩ ⟨Nat.one_le_of_lt h2, rfl⟩
    dsimp only [st']
    rw [hwn h2, hsd]
    exact (waitEntriesOf_eq (stOf u) h2 hj ⟨v, hv⟩).symm.trans hent
  · rfl

/-- `assembleRootState` satisfies `WellFormedPadded` for `d'` under the spliced storage-level
map. -/
theorem assembleRootState_wf {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {d' : P.PaddedDict} {S : Finset (Fin P.paddedUniv)}
    {valOf : Fin P.paddedUniv → Fin P.valBound}
    {s0' : P.NodeSeed 0} {sc : ℕ} {g : P.SeedAssignment}
    {stOf : Fin (P.numNodes 1) → P.TreeState}
    {slOf : Fin (P.numNodes 1) → Fin P.paddedUniv → ℕ}
    (hdom : P.paddedDom d' = S)
    (hcard : P.nLow 0 ≤ S.card ∧ S.card ≤ P.nHigh 0)
    (hsd : (assembleRootState s0' sc stOf).seeds = g)
    (htop_good : P.IsGoodNodeSeed 0 s0' (primSetZero P S))
    (hsl : ∀ u y, y ∈ g.activeAt S 1 (Nat.one_le_of_lt P.two_le_depth) u →
      1 ≤ slOf u y ∧ slOf u y ≤ P.depth)
    (hsem : ∀ u j (h1j : 1 ≤ j) (hjd : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree 1 u j v →
      NodeStoreSem g S (slOf u) valOf h1j hjd v
        ((stOf u).nodeDom j h1j hjd v) ((stOf u).nodeQuery scheme j h1j hjd v))
    (hval : ∀ y vy, d' y = some vy → valOf y = vy)
    (hdone : ∀ u, RootDone S g u (stOf u) (slOf u)) :
    (assembleRootState s0' sc stOf).WellFormedPadded scheme d'
      (fun y => if y ∈ S then
        slOf (g.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) y) y else 0) := by
  let h1d := Nat.one_le_of_lt P.two_le_depth
  have hsl_at {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ P.depth) {v : Fin (P.numNodes j)}
      {y : Fin P.paddedUniv} (hy : y ∈ g.activeAt S j hj v) :
      (if y ∈ S then slOf (g.nodeAt 1 h1d y) y else 0) = slOf (P.ancestorAt h1 v) y := by
    obtain ⟨hyS, hyv⟩ := mem_activeAt_iff.mp hy
    rw [ite_eq_left hyS, harvest_nodeAt_of_inSubtree h1 hj ⟨h1, rfl⟩ hyv]
  have hgood : g.AllGoodSeeds S := ⟨hcard, fun j hj v => by
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [primSetAt_zero, ← hsd, TreeSchedule.TreeState.seeds_zero]
      exact htop_good
    · exact (hdone (P.ancestorAt h1 v)).good j hj v ⟨h1, rfl⟩⟩
  have hwn {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) :=
    match assembleRootState_node_congr s0' sc stOf (Nat.one_le_of_lt h2) hj v with
    | ⟨_, _, hw⟩ => hw h2
  refine ⟨by rwa [hsd, hdom], fun y hy => ?_, fun y hy => ?_,
    fun j h1 hj v => ?_, fun j h1 hj v y vy hdy hny hsly => ?_,
    fun j h2 hlt v => (hdone (P.ancestorAt (Nat.one_le_of_lt h2) v)).inner_full
      j h2 hlt v ⟨Nat.one_le_of_lt h2, rfl⟩,
    fun j h2 hj v => ?_, fun j h2 hj v y hy hsly => ?_⟩
  · rw [hdom] at hy
    rw [ite_eq_left hy]
    exact hsl _ y (mem_activeAt_iff.mpr ⟨hy, rfl⟩)
  · rw [hdom] at hy
    exact ite_eq_right hy
  · rw [hsd, hdom, (assembleRootState_node_congr s0' sc stOf h1 hj v).1,
      (hsem (P.ancestorAt h1 v) j h1 hj v ⟨h1, rfl⟩).dom_eq]
    exact congrArg (Finset.image _) (Finset.filter_congr fun y hy => by rw [hsl_at h1 hj hy])
  · rw [hsd] at hny ⊢
    have hyA : y ∈ g.activeAt S j hj v := mem_activeAt_iff.mpr ⟨Eq.mp (congrArg (y ∈ ·) hdom)
      ((P.mem_paddedDom_iff d' y).mpr (Option.isSome_iff_exists.mpr ⟨vy, hdy⟩)), hny⟩
    obtain ⟨_, hqn, _⟩ := assembleRootState_node_congr s0' sc stOf h1 hj v
    rw [hqn scheme, (hsem (P.ancestorAt h1 v) j h1 hj v ⟨h1, rfl⟩).query_eq y hyA
      ((hsl_at h1 hj hyA).symm.trans hsly), hval y vy hdy]
  · obtain ⟨⟨hwd, _⟩, _⟩ := (hdone (P.ancestorAt (Nat.one_le_of_lt h2) v)).wait_ok
      j h2 hj v ⟨Nat.one_le_of_lt h2, rfl⟩
    rw [hsd, hdom, hwn h2 hj v, hwd]
    exact congrArg (Finset.image _) (Finset.filter_congr fun y hy => by
      rw [hsl_at (Nat.one_le_of_lt h2) hj hy])
  · rw [hsd, hdom] at hy
    obtain ⟨⟨_, hlk⟩, _⟩ := (hdone (P.ancestorAt (Nat.one_le_of_lt h2) v)).wait_ok
      j h2 hj v ⟨Nat.one_le_of_lt h2, rfl⟩
    rw [hsd, hwn h2 hj v]
    exact hlk y hy ((hsl_at (Nat.one_le_of_lt h2) hj hy).symm.trans_lt hsly)

end Pure

section StoreRep

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- `assembleRootState` satisfies `TreeStoreRep` at `base = 0` and extracts to
`coreSeedsOf h w mem` under weak `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. -/
theorem assembleRootState_storeRep {w sc padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {s0' : (canonicalSchedule h).NodeSeed 0} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    {stOf : Fin ((canonicalSchedule h).numNodes 1) → (canonicalSchedule h).TreeState}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem)
    (hhdr :
      let P := canonicalSchedule h
      let rh := coreView h w 0 mem .hdr
      rh.readBits 0 (sentCountBitsOf P) = sc ∧
        padCard ≤ 1 ∧ rh.readBits (sentCountBitsOf P) 1 = padCard)
    (htabs : StaticTabsRep (canonicalSchedule h) w scheme (coreView h w 0 mem .tabs))
    (htop : (coreSeedsOf h w mem).seed 0 (Nat.zero_le _)
      ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ = s0')
    (hpool : SharedRootPoolRep h w cnts vals
      (coreView h w 0 mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w 0 mem)))
    (hemp : RootPoolOverflowEmpty (canonicalSchedule h) cnts)
    (hsub : ∀ u : Fin ((canonicalSchedule h).numNodes 1),
      RootSubtreeRep (canonicalSchedule h) w scheme (stOf u) u (cnts u.val)
        ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get (coreView h w 0 mem))
        (vals u.val)) :
    let st' := assembleRootState s0' sc stOf
    TreeStoreRep h w scheme st' padCard (coreView h w 0 mem) ∧
      st'.seeds = coreSeedsOf h w mem := by
  intro st'
  let P := canonicalSchedule h
  have htop_span : s0' = extractNodeSeed P 0 0 0 P.cap w
      (((topSeedSpan P).get (coreView h w 0 mem)).packWords w) := by
    obtain ⟨_, _, hsp⟩ := hdr_top_core_eq (base := 0) h hU le_rfl mem
    have ht := htop
    simp only [coreSeedsOf, extractAllSeeds, seedNodeBitOff, seedLevelBaseOff, ↓reduceIte,
      Nat.zero_mul, Nat.add_zero] at ht
    exact ht.symm.trans hsp.symm
  have hanc {u : Fin (P.numNodes 1)} {b : Fin (P.branchFactor 1)} {j : ℕ}
      {v : Fin (P.numNodes j)} (h1 : 1 ≤ j)
      (hin : P.InSubtree 2 (P.childNodeEquiv 1 (u, b)) j v) : P.ancestorAt h1 v = u :=
    match (P.inSubtree_step_iff u v).mpr (Or.inr ⟨b, hin⟩) with | ⟨_, ha⟩ => ha
  have hsr : TreeStoreRep h w scheme st' padCard (coreView h w 0 mem) :=
    ⟨hV, (clmulRep_core_iff (base := 0) h hU le_rfl mem).mp hclmul,
      hhdr, htabs, htop_span, cnts, vals, hpool, hemp, fun u => ⟨(hsub u).rootNode, fun b =>
        ((hsub u).children b).congr_state
          (fun j h2 hlt v hin => by
            dsimp only [st', assembleRootState]
            rw [hanc (Nat.one_le_of_lt h2) hin])
          (fun v hin => by
            dsimp only [st', assembleRootState]
            rw [hanc (Nat.one_le_of_lt P.two_le_depth) hin])⟩⟩
  exact ⟨hsr, (extractAllSeeds_eq_of_treeMemRep
    ((treeMemRep_iff_treeStoreRep (base := 0) h hU le_rfl scheme st' mem).mpr hsr)).symm⟩

end StoreRep

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

end
