/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.WaitEntries
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Common
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace.Base
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.Finset.Lowest
import CslibFrontier.Foundations.Data.Finset.OrderGlue

/-!
# Pass-1 Overflow Cardinalities and Leaf Scan for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5). Provides the pure bottom-up overflow cardinality facts for
`LeafSort.canonUnplacedDown`, shared Pass-1 coordinate, framing, and item-read helpers, and the
leaf-level Pass-1 scan loop (without `TreeMemRep` or any `V ≤ 2 ^ w` bound on its
`Memory.FramedTriple` specification):

1. **Pure overflow cardinalities and shared helpers (`§1`)**: `SubtreeLoadReady`, `pass1EdgeCost`,
   `pass1CoordTuple`, `pass1LeafPlaced`, `Pass1LeafDone`, `canonUnplacedDown` congruence and
   unfolding, per-fiber placement and overflow counts (`canonUnplacedDown_fiber_card`), the
   level-`1` root overflow count (`canonUnplacedDown_root_card`), and shared framing and item-read
   helpers (`pass1_waitLevel_end_le`, `pass1_waitRow_in_region`, `pass1_tables_congr`,
   `pass1_readItem_step`).
2. **Leaf-scan loop (`§2`)**: `pass1LeafScanLoopProg` sweeps a leaf-node-monotone item buffer once,
   collecting the first `leafN P` items of each leaf via `pass1LeafCollectProg` (finalizing its
   `leafSubBitOff` subset rank and `DynamicMatching.matching` slot codes on the `leafN P`-th item)
   and routing each remaining item upward via `pass1InnerOverflowProg`, with
   `RealizesBounded .exact` (`work = 0`) and amortized cost
   `(294 + pass1EdgeCost P P.depth) * len + 278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth)`.

## Main definitions

* `SubtreeRebuild.SubtreeLoadReady`: post-sampling load-window and per-node ID-injectivity predicate
  for a subtree rooted at `(lvl0, u₀)` (requiring only `card ≤ P.nHigh 1` at `lvl0 = 1`, with no
  separate level-`1` lower bound beyond the level-`2` child bounds).
* `SubtreeRebuild.pass1EdgeCost`: per-overflow upward-step cost
  `idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap`.
* `SubtreeRebuild.pass1CoordTuple`: `6`-field item record holding level-`j` coordinates, a slot
  code in `f1`, and preserved `(oldCode, highVal)` tags.
* `SubtreeRebuild.pass1LeafPlaced`, `SubtreeRebuild.Pass1LeafDone`: placed index set of a leaf and
  its finalized `leafSubBitOff` and item-tuple predicate.
* `SubtreeRebuild.Pass1LeafScanEnv`, `SubtreeRebuild.encPass1LeafScanEnv`: `48`-word runtime
  environment for `pass1LeafScanLoopProg` and its faithful register encoding.
* `SubtreeRebuild.pass1LeafScanLoopProg`, `SubtreeRebuild.Pass1LeafScanPre`,
  `SubtreeRebuild.Pass1LeafScanPost`: leaf-scan loop, non-exposed safety domain, and postcondition.

## Main results

* `SubtreeRebuild.Pass1LeafDone.congr`: congruence of `Pass1LeafDone` under agreement on the leaf's
  `leafSubBitOff` slice and placed item records.
* `SubtreeRebuild.pass1_waitLevel_end_le`, `SubtreeRebuild.pass1_waitRow_in_region`,
  `SubtreeRebuild.pass1_tables_congr`, `SubtreeRebuild.pass1_readItem_step`: waiting-list level and
  row bounds, minimap/choose-table congruence below `descBaseOffOf`, and bundled
  `readItemTupleGenProg` safety, `f1`-offset, result, state, and framed-triple facts.
* `SubtreeRebuild.xk_nodeAt_inSubtree`, `SubtreeRebuild.SubtreeLoadReady.of_allGoodSeeds`,
  `SubtreeRebuild.SubtreeLoadReady.fiber_id_inj`,
  `SubtreeRebuild.SubtreeLoadReady.len_le_nHigh`: subtree-membership, `AllGoodSeeds` readiness,
  per-node ID-injectivity, and subtree length-bound lemmas.
* `SubtreeRebuild.canonUnplacedDown_fiber_card`, `SubtreeRebuild.canonUnplacedDown_root_card`:
  exact placed-fiber, overflow-fiber, and level-`1` root overflow cardinalities.
* `SubtreeRebuild.realizesBounded_pass1LeafScanLoop`, `SubtreeRebuild.pass1LeafScan_spec`: exact
  realization (`work = 0`) and amortized pre-forest `Memory.FramedTriple` for
  `pass1LeafScanLoopProg`.

## Implementation notes

`pass1LeafScan_spec` requires only `U ≤ 2 ^ w` (no `V ≤ 2 ^ w`) on its `Memory.FramedTriple`;
instantiating `RealizesBounded` on a word-bounded `Pass1LeafScanEnv` still needs `V ≤ 2 ^ w` solely
for `lg.ls.leafSlotsBaseOff`. At `lvl0 = 1`, `canonUnplacedDown_root_card` derives
`P.branchFactor 1 * P.nLow 2 ≤ len` directly by summing the level-`2` child lower bounds, so
relaxed root-rebuild sizes below `P.nLow 1` work unchanged. The dependent-index rewriters
`SubtreeRebuild.canonUnplacedDown_congr` and `SubtreeRebuild.canonUnplacedDown_succ_eq` are small
`subst`/`rfl` interface lemmas kept outside `## Main results`. The sibling `Pass1Scan.lean` module
publicly re-exports this module and checks `realizesBounded_pass1LeafScanLoop` alongside the
single-level inner-scan witnesses.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Pure `canonUnplacedDown` Cardinalities and Shared Pass-1 Helpers -/

/-- Post-sampling load-window and per-node ID-injectivity invariants on the subtree rooted at
`(lvl0, u₀)`. At `lvl0 = 1`, only the upper bound `P.nHigh 1` is required; the level-`2` child
lower bounds suffice for Pass-1 root-capacity accounting. -/
structure SubtreeLoadReady (P : TreeSchedule) (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (hlvl0_d : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) : Prop where
  /-- When `lvl0 = 1`, the root subtree holds at most `P.nHigh 1` active keys. -/
  lvl1_le_high : lvl0 = 1 → (g.activeAt S lvl0 hlvl0_d u₀).card ≤ P.nHigh 1
  /-- Every subtree node at level `2 ≤ j ≤ P.depth` lies within `[P.nLow j, P.nHigh j]`. -/
  node_bounds : ∀ j, 2 ≤ j → ∀ (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree lvl0 u₀ j v →
    P.nLow j ≤ (g.activeAt S j hj v).card ∧ (g.activeAt S j hj v).card ≤ P.nHigh j
  /-- Level-`j` compressed IDs are injective on every subtree node at level `2 ≤ j ≤ P.depth`. -/
  id_inj : ∀ j (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
    P.InSubtree lvl0 u₀ j v →
    Set.InjOn (g.idAt j (Nat.one_le_of_lt h2) hj) (g.activeAt S j hj v)

/-- Derive `SubtreeLoadReady` on any subtree `(lvl0, u₀)` from `AllGoodSeeds`. -/
theorem SubtreeLoadReady.of_allGoodSeeds {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 : ℕ} (hlvl0_d : lvl0 ≤ P.depth)
    (u₀ : Fin (P.numNodes lvl0)) (hgood : g.AllGoodSeeds S) :
    SubtreeLoadReady P g S lvl0 hlvl0_d u₀ :=
  ⟨fun h1 => (g.load_bounds_of_allGoodSeeds hgood hlvl0_d u₀).2.trans_eq (congrArg P.nHigh h1),
   fun _ _ hj v _ => g.load_bounds_of_allGoodSeeds hgood hj v,
   fun _ h2 hj v _ => g.injOn_idAt_activeAt hgood (Nat.one_le_of_lt h2) hj v⟩

/-- Per-overflow upward coordinate-step cost bound at level `j` (`2 ≤ j ≤ P.depth`). -/
@[expose] def pass1EdgeCost (P : TreeSchedule) (j : ℕ) : ℕ :=
  idCompressorCostBound P j P.cap + routerRoundCostBound P (j - 1) P.cap

/-- Six-field item record storing the level-`j` coordinates `(id, quot, node)` of `x`, slot code
`code` in `f1`, and preserved `(oldCode, highVal)` tags in `(f4, f5)`. -/
@[expose] noncomputable def pass1CoordTuple {P : TreeSchedule} (g : P.SeedAssignment) (j : ℕ)
    (h1 : 1 ≤ j) (hj : j ≤ P.depth) (x : Fin P.paddedUniv)
    (code oldCode highVal : ℕ) : ItemTuple :=
  ⟨(g.idAt j h1 hj x).val, code, (g.quotAt j h1 hj x).val, (g.nodeAt j hj x).val, oldCode, highVal⟩

/-- Indices in `Fin len` routed to leaf `uVal` and placed at the leaf level (not in
`canonUnplacedDown P g xk 1`). -/
@[expose] noncomputable def pass1LeafPlaced {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (uVal : ℕ) : Finset (Fin len) :=
  Finset.univ.filter fun k =>
    (g.nodeAt P.depth le_rfl (xk k)).val = uVal ∧
      k ∉ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)

/-- Finalized Pass-1 state of relative leaf `r` (global index
`subtreeBase P lvl0 subRoot P.depth + r`): its placed ID set has size `leafN P`, its
`leafSubBitOff` slice encodes `subsetEquiv`, and every placed item carries its packed
`DynamicMatching.matching` slot code with leaf coordinates and original tags. -/
structure Pass1LeafDone {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot r : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The placed leaf-ID image has exact cardinality `leafN P`. -/
  card_eq :
    ((pass1LeafPlaced g xk
        (subtreeBase (canonicalSchedule h) lvl0 subRoot (canonicalSchedule h).depth + r)).image
      (fun k => (g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k) :
        Fin (leafU (canonicalSchedule h))))).card = leafN (canonicalSchedule h)
  /-- The leaf's `leafSubBitOff` slice holds the `subsetEquiv` rank of its placed ID set. -/
  subIdx_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let uVal := subtreeBase P lvl0 subRoot P.depth + r
    let LP := pass1LeafPlaced g xk uVal
    let idOf : Fin len → Fin (leafU P) :=
      fun k => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
    readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem =
      (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨LP.image idOf, card_eq⟩).val
  /-- Every placed item holds leaf coordinates, its packed matching slot code, and original tags. -/
  item_eq :
    let P := canonicalSchedule h
    let uVal := subtreeBase P lvl0 subRoot P.depth + r
    let LP := pass1LeafPlaced g xk uVal
    let idOf : Fin len → Fin (leafU P) :=
      fun k => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
    ∀ (k : Fin len) (hk : k ∈ LP),
      let b := DynamicMatching.matching scheme (LP.image idOf) card_eq.le
        ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩
      readItemTuple (canonicalItemBuf h w base) mem k.val =
        pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)
          (packSlotCode (P.idBits lvl0 / 4) P.depth r b.val) (oldCode k) (highVal k)

/-- Transport `Pass1LeafDone` across any memory update preserving the leaf's `leafSubBitOff` slice
and the item tuples of all its placed indices. -/
theorem Pass1LeafDone.congr {U V n R p_min q_min p_max q_max len w base lvl0 subRoot r : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {oldCode highVal : Fin len → ℕ} {mem mem' : ℕ → ℕ}
    (hd : Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal mem)
    (hsub :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let uVal := subtreeBase P lvl0 subRoot P.depth + r
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem' =
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w mem)
    (hitem :
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w base
      ∀ k ∈ pass1LeafPlaced g xk (subtreeBase P lvl0 subRoot P.depth + r),
        readItemTuple buf mem' k.val = readItemTuple buf mem k.val) :
    Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal mem' :=
  ⟨hd.card_eq, hsub.trans hd.subIdx_eq, fun k hk => (hitem k hk).trans (hd.item_eq k hk)⟩

/-- The entire level-`j` waiting-list array (`2 ≤ j ≤ P.depth`) ends at or before
`waitBaseOffOf P N` for every `N > j` (in particular `metaRegionOffOf P` at `N = P.depth + 1`). -/
theorem pass1_waitLevel_end_le (P : TreeSchedule) {j N : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (hjN : j < N) :
    waitBaseOffOf P j + P.numNodes j * nodeWaitSliceBits P j ≤ waitBaseOffOf P N := by
  have hnn := P.numNodes_pos j
  have hend : waitBaseOffOf P j + (P.numNodes j - 1) * nodeWaitSliceBits P j +
      nodeWaitSliceBits P j ≤ waitBaseOffOf P N :=
    waitSlice_end_le P 0 0 h2 hj hjN ⟨P.numNodes j - 1, Nat.sub_lt hnn Nat.one_pos⟩
  rwa [Nat.add_assoc, ← Nat.succ_mul, show (P.numNodes j - 1).succ = P.numNodes j by omega] at hend

/-- Preserve both `MinimapTablesRep` and `ChooseTabRep` whenever all bitstream slices ending at or
before `descBaseOffOf P` are unchanged. -/
theorem pass1_tables_congr {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {mem mem' : ℕ → ℕ}
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme mem)
    (hch : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) mem)
    (hframe : ∀ off wd, off + wd ≤ descBaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme mem' ∧
    ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) mem' := by
  let P := canonicalSchedule h
  let mm := canonicalMinimapEnv P 0 0
  let rl := canonicalMinimapReplaceLayout P
  have hel : elemTabOffOf P ≤ descBaseOffOf P :=
    (Nat.le_add_right (elemTabOffOf P) _).trans
      ((Nat.le_add_right (mmActOffOf P) _).trans (Nat.le_add_right (mmBufOffOf P) _))
  have hlkp : mmLookupEndOff mm ≤ elemTabOffOf P :=
    (Nat.le_add_right (mmLookupEndOff mm) _).trans
      ((Nat.le_add_right (mmTransMetaOff mm rl) _).trans
        ((Nat.le_add_right (mmRelocOff mm rl) _).trans (Nat.le_add_right (chooseTabOffOf P) _)))
  exact ⟨htab.congr fun _ _ _ hhi => hframe _ _ (hhi.trans (hlkp.trans hel)),
    hch.congr fun _ _ _ hhi => hframe _ _ (hhi.trans hel)⟩

/-- Index-congruence lemma for `canonUnplacedDown` absorbing its dependent bound proof. -/
theorem canonUnplacedDown_congr {P : TreeSchedule} (g : P.SeedAssignment) {len r₁ r₂ : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hr : r₁ = r₂) (h₁ : r₁ ≤ P.depth) (h₂ : r₂ ≤ P.depth) :
    canonUnplacedDown P g xk r₁ h₁ = canonUnplacedDown P g xk r₂ h₂ := by
  subst hr
  rfl

/-- Unfold one step of `canonUnplacedDown` at an explicit level `j = P.depth - rem`. -/
theorem canonUnplacedDown_succ_eq {P : TreeSchedule} (g : P.SeedAssignment) {len rem j : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hrem : rem + 1 ≤ P.depth) (hj : j ≤ P.depth)
    (hm : P.depth - rem = j) :
    canonUnplacedDown P g xk (rem + 1) hrem =
      (canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun k =>
        P.tableCap j ≤
          ((canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
            g.nodeAt j hj (xk i) = g.nodeAt j hj (xk k)).orderedRank k := by
  subst hm
  rfl

/-- Every element of a listing of `g.activeAt S lvl0 hlvl0_d u₀` lies in `S`, routes to `u₀` at
`lvl0`, and routes inside `P.InSubtree lvl0 u₀` at every descendant level `lvl0 ≤ j ≤ P.depth`. -/
theorem xk_nodeAt_inSubtree {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 j len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h0j : lvl0 ≤ j) (hj : j ≤ P.depth) (k : Fin len) :
    xk k ∈ S ∧ g.nodeAt lvl0 hlvl0_d (xk k) = u₀ ∧
      P.InSubtree lvl0 u₀ j (g.nodeAt j hj (xk k)) := by
  have hm : xk k ∈ g.activeAt S lvl0 hlvl0_d u₀ :=
    hxk_img ▸ Finset.mem_image_of_mem xk (Finset.mem_univ k)
  obtain ⟨hS, hn⟩ := Finset.mem_filter.mp hm
  exact ⟨hS, hn, h0j, (g.ancestorAt_nodeAt h0j hj (xk k)).trans hn⟩

/-- Pointwise injectivity of level-`j` compressed IDs within any shared level-`j` node of an
injective listing of `g.activeAt S lvl0 hlvl0_d u₀`. -/
theorem SubtreeLoadReady.fiber_id_inj {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 j len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h0j : lvl0 ≤ j) (h2 : 2 ≤ j) (hj : j ≤ P.depth) {i₁ i₂ : Fin len}
    (hn : g.nodeAt j hj (xk i₁) = g.nodeAt j hj (xk i₂))
    (hid : g.idAt j (Nat.one_le_of_lt h2) hj (xk i₁) =
      g.idAt j (Nat.one_le_of_lt h2) hj (xk i₂)) : i₁ = i₂ := by
  obtain ⟨hS₁, -, hin₁⟩ := xk_nodeAt_inSubtree hxk_img h0j hj i₁
  obtain ⟨hS₂, -, -⟩ := xk_nodeAt_inSubtree hxk_img h0j hj i₂
  exact hxk_inj (hload.id_inj j h2 hj _ hin₁
    (Finset.mem_filter.mpr ⟨hS₁, rfl⟩) (Finset.mem_filter.mpr ⟨hS₂, hn.symm⟩) hid)

/-- An injective listing of `g.activeAt S lvl0 hlvl0_d u₀` has length at most `P.nHigh lvl0` for
every `1 ≤ lvl0 ≤ P.depth`. -/
theorem SubtreeLoadReady.len_le_nHigh {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (h1 : 1 ≤ lvl0) : len ≤ P.nHigh lvl0 := by
  have hlen : len = (g.activeAt S lvl0 hlvl0_d u₀).card := by
    rw [← hxk_img, Finset.card_image_of_injective _ hxk_inj, Finset.card_fin]
  rw [hlen]
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2
  · exact hload.lvl1_le_high rfl
  · exact (hload.node_bounds lvl0 h2 hlvl0_d u₀ (P.inSubtree_refl u₀)).2

private theorem sum_children_overflow {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {j len : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (U : Finset (Fin len)) (hlt : j < P.depth) (v : Fin (P.numNodes j))
    (hch : ∀ b : Fin (2 ^ P.branchBits j),
      (U.filter fun i => g.nodeAt (j + 1) hlt (xk i) = P.childNodeEquiv j (v, b)).card +
        P.nLow (j + 1) = (g.activeAt S (j + 1) hlt (P.childNodeEquiv j (v, b))).card) :
    (U.filter fun i => g.nodeAt j hlt.le (xk i) = v).card +
      P.branchFactor j * P.nLow (j + 1) = (g.activeAt S j hlt.le v).card := by
  have hfib : (U.filter fun i => g.nodeAt j hlt.le (xk i) = v).card =
      ∑ b : Fin (2 ^ P.branchBits j),
        (U.filter fun i => g.nodeAt (j + 1) hlt (xk i) = P.childNodeEquiv j (v, b)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun i => P.childBranch j (g.nodeAt (j + 1) hlt (xk i)))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => congrArg Finset.card (Finset.ext fun i => ?_)
    simp only [Finset.mem_filter]
    have hp := g.parentNode_nodeAt hlt (xk i)
    refine ⟨fun ⟨⟨hi, hv⟩, hb⟩ => ⟨hi, ?_⟩, fun ⟨hi, hc⟩ => ⟨⟨hi, ?_⟩, ?_⟩⟩
    · rw [← hv, ← hp, ← hb, P.childNodeEquiv_parent_branch]
    · rw [← hp, hc, P.parentNode_childNodeEquiv]
    · rw [hc, P.childBranch_childNodeEquiv]
  have hact :=
    TreeSchedule.TreeState.activeAt_filter_card_eq_sum_children g S hlt v (fun _ => True)
  simp only [Finset.filter_true] at hact
  have hconst : P.branchFactor j * P.nLow (j + 1) =
      ∑ _b : Fin (2 ^ P.branchBits j), P.nLow (j + 1) := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, TreeSchedule.branchFactor]
  rw [hfib, hconst, ← Finset.sum_add_distrib, hact]
  exact Finset.sum_congr rfl fun b _ => hch b

private theorem split_unplaced_fiber {P : TreeSchedule} {g : P.SeedAssignment}
    {len rem j actCard : ℕ} {xk : Fin len → Fin P.paddedUniv}
    (hrem : rem + 1 ≤ P.depth) (h2 : 2 ≤ j) (hj : j ≤ P.depth) (hm : P.depth - rem = j)
    (v : Fin (P.numNodes j)) (hlo : P.nLow j ≤ actCard) (hhi : actCard ≤ P.nHigh j)
    (hF : ((canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)).filter fun i =>
        g.nodeAt j hj (xk i) = v).card + (P.nLow j - P.tableCap j) = actCard) :
    let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
    let U' := canonUnplacedDown P g xk (rem + 1) hrem
    (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U').card = P.tableCap j ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card + P.nLow j = actCard ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card ≤ P.waitCap j := by
  intro U U'
  set F := U.filter fun i => g.nodeAt j hj (xk i) = v
  change F.card + (P.nLow j - P.tableCap j) = actCard at hF
  have htc_le := P.tableCap_le_nLow h2 hj
  have hsub := P.nHigh_sub_nLow (Nat.one_le_of_lt h2) hj
  have hmem (i : Fin len) (hi : i ∈ U) (hn : g.nodeAt j hj (xk i) = v) :
      i ∈ U' ↔ P.tableCap j ≤ F.orderedRank i := by
    dsimp only [U', F, U] at hi ⊢
    rw [canonUnplacedDown_succ_eq g xk hrem hj hm, Finset.mem_filter, hn]
    exact and_iff_right hi
  have hpl : (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U') =
      F.filter fun i => F.orderedRank i < P.tableCap j := Finset.ext fun i => by
    simp only [F, Finset.mem_filter, ← Nat.not_le]
    exact ⟨fun ⟨h1, h2', h3⟩ => ⟨⟨h1, h2'⟩, mt (hmem i h1 h2').mpr h3⟩,
      fun ⟨⟨h1, h2'⟩, h3⟩ => ⟨h1, h2', mt (hmem i h1 h2').mp h3⟩⟩
  have hov : (U'.filter fun i => g.nodeAt j hj (xk i) = v) =
      F.filter fun i => ¬ F.orderedRank i < P.tableCap j := Finset.ext fun i => by
    simp only [F, Finset.mem_filter, Nat.not_lt]
    exact ⟨fun ⟨h1, h2'⟩ =>
        let hu := canonUnplacedDown_antitone P g xk (Nat.le_succ rem) hrem h1
        ⟨⟨hu, h2'⟩, (hmem i hu h2').mp h1⟩,
      fun ⟨⟨h1, h2'⟩, h3⟩ => ⟨(hmem i h1 h2').mpr h3, h2'⟩⟩
  have hpc : (F.filter fun i => F.orderedRank i < P.tableCap j).card = P.tableCap j :=
    (Finset.card_lowest (P.tableCap j) F).trans (min_eq_left (by omega))
  have hsp := Finset.card_filter_add_card_filter_not (s := F)
    (p := fun i => F.orderedRank i < P.tableCap j)
  rw [hpl, hov]
  omega

/-- Exact placed-fiber cardinality (`P.tableCap j`), overflow-fiber identity
(`card + P.nLow j = (g.activeAt S j hj v).card`), and `P.waitCap j` bound for every subtree node
at level `2 ≤ j ≤ P.depth`. -/
theorem canonUnplacedDown_fiber_card {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth) (v : Fin (P.numNodes j))
    (hv : P.InSubtree lvl0 u₀ j v) :
    let hrem : P.depth - j + 1 ≤ P.depth :=
      Nat.succ_le_of_lt (Nat.sub_lt (Nat.zero_lt_two.trans_le P.two_le_depth)
        (Nat.zero_lt_two.trans_le h2))
    let U := canonUnplacedDown P g xk (P.depth - j) (Nat.sub_le _ _)
    let U' := canonUnplacedDown P g xk (P.depth - j + 1) hrem
    (U.filter fun i => g.nodeAt j hj (xk i) = v ∧ i ∉ U').card = P.tableCap j ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card + P.nLow j = (g.activeAt S j hj v).card ∧
    (U'.filter fun i => g.nodeAt j hj (xk i) = v).card ≤ P.waitCap j := by
  suffices hmain : ∀ rem (hrem : rem + 1 ≤ P.depth) m (h2m : 2 ≤ m) (hm : m ≤ P.depth),
      P.depth - rem = m → ∀ u : Fin (P.numNodes m), P.InSubtree lvl0 u₀ m u →
      let U := canonUnplacedDown P g xk rem (Nat.le_of_succ_le hrem)
      let U' := canonUnplacedDown P g xk (rem + 1) hrem
      (U.filter fun i => g.nodeAt m hm (xk i) = u ∧ i ∉ U').card = P.tableCap m ∧
      (U'.filter fun i => g.nodeAt m hm (xk i) = u).card + P.nLow m =
        (g.activeAt S m hm u).card ∧
      (U'.filter fun i => g.nodeAt m hm (xk i) = u).card ≤ P.waitCap m from
    hmain (P.depth - j) _ j h2 hj (Nat.sub_sub_self hj) v hv
  intro rem
  induction rem with
  | zero =>
    intro hrem m h2m hm heq u hu
    obtain rfl : m = P.depth := heq.symm
    obtain ⟨hlo, hhi⟩ := hload.node_bounds P.depth h2m le_rfl u hu
    have himg : (Finset.univ.filter fun i => g.nodeAt P.depth le_rfl (xk i) = u).image xk =
        g.activeAt S P.depth le_rfl u := Finset.ext fun x => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        TreeSchedule.SeedAssignment.mem_activeAt_iff]
      refine ⟨fun ⟨i, hni, hxi⟩ => hxi ▸ ⟨(xk_nodeAt_inSubtree hxk_img hu.1 le_rfl i).1, hni⟩,
        fun ⟨hxS, hxn⟩ => ?_⟩
      obtain ⟨h0d, hanc⟩ := hu
      have hxA : x ∈ Finset.univ.image xk := hxk_img.symm ▸ Finset.mem_filter.mpr
        ⟨hxS, (g.ancestorAt_nodeAt h0d le_rfl x).symm.trans (hxn.symm ▸ hanc)⟩
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp hxA
      exact ⟨i, hxi.symm ▸ hxn, hxi⟩
    have htc : P.tableCap P.depth = P.nLow P.depth := by
      rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
        ite_eq_right (Nat.lt_irrefl _)]
    refine split_unplaced_fiber hrem h2m hm heq u hlo hhi ?_
    rw [htc, Nat.sub_self, Nat.add_zero, ← himg, Finset.card_image_of_injective _ hxk_inj]
    rfl
  | succ r ih =>
    intro hrem m h2m hm heq u hu
    have hlt : m < P.depth := by omega
    obtain ⟨hlo, hhi⟩ := hload.node_bounds m h2m hm u hu
    obtain ⟨h0m, hanc⟩ := hu
    have hsum := sum_children_overflow (S := S)
      (canonUnplacedDown P g xk (r + 1) (Nat.le_of_succ_le hrem)) hlt u fun b => by
        have hch_in : P.InSubtree lvl0 u₀ (m + 1) (P.childNodeEquiv m (u, b)) :=
          ⟨Nat.le_succ_of_le h0m, by
            rw [P.ancestorAt_succ h0m, P.parentNode_childNodeEquiv, hanc]⟩
        obtain ⟨-, hov, -⟩ := ih (Nat.le_of_succ_le hrem) (m + 1) (by omega) hlt (by omega) _ hch_in
        exact hov
    have htc := P.tableCap_add_branchFactor_mul_nLow_succ h2m hlt
    refine split_unplaced_fiber hrem h2m hm heq u hlo hhi ?_
    omega

/-- At `lvl0 = 1`, the level-`1` unplaced set `canonUnplacedDown P g xk (P.depth - 1)` satisfies
`card + P.branchFactor 1 * P.nLow 2 = len` and `card ≤ P.tableCap 1`. -/
theorem canonUnplacedDown_root_card {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {len : ℕ} {hlvl0_d : 1 ≤ P.depth}
    {u₀ : Fin (P.numNodes 1)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S 1 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S 1 hlvl0_d u₀) :
    let U := canonUnplacedDown P g xk (P.depth - 1) (Nat.sub_le _ _)
    U.card + P.branchFactor 1 * P.nLow 2 = len ∧ U.card ≤ P.tableCap 1 := by
  intro U
  have h1_lt : 1 < P.depth := P.two_le_depth
  have hsum := sum_children_overflow (S := S) U h1_lt u₀ fun b => by
    have hch_in : P.InSubtree 1 u₀ 2 (P.childNodeEquiv 1 (u₀, b)) :=
      ⟨Nat.le_succ 1, by rw [P.ancestorAt_le_succ, P.parentNode_childNodeEquiv]⟩
    obtain ⟨-, hov, -⟩ := canonUnplacedDown_fiber_card hload hxk_inj hxk_img le_rfl h1_lt _ hch_in
    rwa [canonUnplacedDown_congr g xk (by omega : P.depth - 2 + 1 = P.depth - 1) _
      (Nat.sub_le _ _)] at hov
  have hfilt : (U.filter fun i => g.nodeAt 1 h1_lt.le (xk i) = u₀) = U :=
    Finset.filter_true_of_mem fun i _ => by
      obtain ⟨-, hn, -⟩ := xk_nodeAt_inSubtree hxk_img le_rfl h1_lt.le i
      exact hn
  have hlen : (g.activeAt S 1 h1_lt.le u₀).card = len := by
    rw [← hxk_img, Finset.card_image_of_injective _ hxk_inj, Finset.card_fin]
  have hhi := hload.lvl1_le_high rfl
  have htc : P.tableCap 1 = P.nHigh 1 - P.branchFactor 1 * P.nLow 2 := rfl
  rw [hfilt, hlen] at hsum
  change U.card + P.branchFactor 1 * P.nLow 2 = len at hsum
  omega

/-- Any contiguous level-`j` waiting-list row `[b, b + c)` with `b + c ≤ P.numNodes j`
(`2 ≤ j ≤ P.depth`) lies inside `[waitRegionOffOf P, metaRegionOffOf P)`. -/
theorem pass1_waitRow_in_region (P : TreeSchedule) {j b c : ℕ} (h2 : 2 ≤ j) (hj : j ≤ P.depth)
    (hbc : b + c ≤ P.numNodes j) :
    waitRegionOffOf P ≤ waitBaseOffOf P j + b * nodeWaitSliceBits P j ∧
    waitBaseOffOf P j + (b + c) * nodeWaitSliceBits P j ≤ metaRegionOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
   (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbc) _).trans
     (pass1_waitLevel_end_le P h2 hj (Nat.lt_succ_of_le hj))⟩

private theorem leafSub_disj {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₁ u₂ : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    (hne : u₁.val ≠ u₂.val) :
    let P := canonicalSchedule h
    let ls := (canonicalTreeLayout h w base).leafStageEnv
    leafSubBitOff ls u₁.val + leafSubBitsOf P ≤ leafSubBitOff ls u₂.val ∨
      leafSubBitOff ls u₂.val + leafSubBitsOf P ≤ leafSubBitOff ls u₁.val := by
  intro P ls
  have hp : (SubtreeSpace.nodeSpanWith h .seeds P.depth u₁.val .nodeMeta).port =
      (SubtreeSpace.nodeSpanWith h .seeds P.depth u₂.val .nodeMeta).port := by
    dsimp only [SubtreeSpace.nodeSpanWith]
    split_ifs <;> rfl
  obtain ⟨ho₁, hl₁⟩ := SubtreeSpace.nodeSpan_leaf_nodeMeta_eq h .seeds w base u₁
  obtain ⟨ho₂, hl₂⟩ := SubtreeSpace.nodeSpan_leaf_nodeMeta_eq h .seeds w base u₂
  have hd := Set.Ico_disjoint_Ico.mp (SubtreeSpace.nodeSpanWith_disjoint h (Or.inl rfl)
    P.two_le_depth le_rfl P.two_le_depth le_rfl u₁.isLt u₂.isLt
    (fun he => hne (Prod.mk.inj (Prod.mk.inj he).2).1) hp)
  dsimp only [P, ls] at hp hd ⊢
  rw [hp] at ho₁
  omega

/-- Bundle `ReadItemTuplePre`, the `f1`-field offset bound, the `Memory.spec 0` result and state
equations, and the cost-`12` `Memory.FramedTriple` for `readItemTupleGenProg (buf, k)`. -/
theorem pass1_readItem_step {w totalBits k : ℕ} {buf : ItemBufEnv} {s : Memory.State}
    (hval : ItemBufValid w totalBits (k + 1) buf s) :
    ReadItemTuplePre w (buf, k) s ∧
    itemSlotBitOff buf k + buf.fieldBits < totalBits ∧
    (Memory.spec 0).clientResult s (readItemTupleGenProg (buf, k)) = readItemTuple buf s.mem k ∧
    (Memory.spec 0).clientState s (readItemTupleGenProg (buf, k)) = s ∧
    Memory.FramedTriple w s (readItemTupleGenProg (buf, k)) 12 ∅
      (fun r t => r = readItemTuple buf s.mem k ∧ t = s) := by
  obtain ⟨hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩ := hval
  have hft := readItemTupleGenProg_framedTriple (e := buf) (idx := k) hew
    (lt_of_lt_of_le hfb_pos hfb_w) hst hbd hfr
  obtain ⟨r, t, hres, hst', -, -, hr, ht⟩ := hft.exists_eq
  have hpos : itemSlotBitOff buf k + buf.fieldBits < totalBits := by
    dsimp only [itemSlotBitOff]
    rw [Nat.succ_mul] at hbd
    omega
  exact ⟨⟨totalBits, hew, hfb_pos, hfb_w, hst, hbd, hfit, hfr⟩,
    hpos, hres.trans hr, hst'.trans ht, hft⟩

private theorem fiber_val_eq_node {P : TreeSchedule} (g : P.SeedAssignment) {len j : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hj : j ≤ P.depth) (U : Finset (Fin len))
    (v : Fin (P.numNodes j)) :
    (U.filter fun i => (g.nodeAt j hj (xk i)).val = v.val) =
      U.filter fun i => g.nodeAt j hj (xk i) = v :=
  Finset.filter_congr fun _ _ => Fin.ext_iff.symm

/-! ## Section 2: Leaf-Scan Loop -/

/-- `48`-word runtime environment for `pass1LeafScanLoopProg`. -/
structure Pass1LeafScanEnv where
  /-- Leaf-group collection and finalization environment (`32` words). -/
  lg : LeafGroupEnv
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Packed subtree-item buffer environment (`5` words). -/
  buf : ItemBufEnv
  /-- Root level `lvl0` of the rebuilt subtree. -/
  lvl0 : ℕ
  deriving DecidableEq

/-- Faithful `48`-word register encoding of `Pass1LeafScanEnv`. -/
word_enc_structure encPass1LeafScanEnv : Pass1LeafScanEnv where
  lg : encLeafGroupEnv, sw : encStepWaitCtx, buf : encItemBufEnv, lvl0 : wordWords

instance : WordEncoding Pass1LeafScanEnv := ⟨48, encPass1LeafScanEnv⟩

private abbrev Pass1LeafState := (ℕ × ℕ) × (ℕ × ℕ)

private def pass1LeafScanStepProg : Pass1LeafScanEnv × Pass1LeafState → Memory.Prog Pass1LeafState
  | (e, ((k, curU), (placedU, extCur))) => do
    let it ← readItemTupleGenProg (e.buf, k)
    let p0 ← resetCursorProg ((it.f3, curU), placedU)
    if p0 < e.lg.ls.mm.nLeaf then
      pass1LeafCollectProg ⟨e.lg, it.f3 - e.lg.baseU, p0, it.f0, k⟩
      pure ((k + 1, it.f3), (p0 + 1, extCur))
    else
      let ext' ← pass1InnerOverflowProg ⟨e.sw, e.buf, e.lg.qB, e.lvl0, e.sw.depth, extCur, k, it⟩
      pure ((k + 1, it.f3), (p0 + 1, ext'))

private def Pass1LeafScanStepPre (w : ℕ) :
    Pass1LeafScanEnv × Pass1LeafState → Memory.State → Prop
  | (e, ((k, curU), (placedU, extCur))), s =>
    let it := (Memory.spec 0).clientResult s (readItemTupleGenProg (e.buf, k))
    let s₁ := (Memory.spec 0).clientState s (readItemTupleGenProg (e.buf, k))
    let p0 := (Memory.spec 0).clientResult s₁ (resetCursorProg ((it.f3, curU), placedU))
    let s₂ := (Memory.spec 0).clientState s₁ (resetCursorProg ((it.f3, curU), placedU))
    ReadItemTuplePre w (e.buf, k) s ∧
    Fits w (k + 1) ∧
    Fits w (p0 + 1) ∧
    (p0 < e.lg.ls.mm.nLeaf →
      e.lg.baseU ≤ it.f3 ∧
      Pass1LeafCollectPre w ⟨e.lg, it.f3 - e.lg.baseU, p0, it.f0, k⟩ s₂) ∧
    (¬ p0 < e.lg.ls.mm.nLeaf →
      Pass1InnerOverflowPre w ⟨e.sw, e.buf, e.lg.qB, e.lvl0, e.sw.depth, extCur, k, it⟩ s₂)

private theorem realizesBounded_pass1LeafScanStep :
    RealizesBounded .exact pass1LeafScanStepProg WordEncoding.encode WordEncoding.encode
      Pass1LeafScanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readItemTupleGen, realizesBounded_resetCursor,
    realizesBounded_pass1LeafCollect, realizesBounded_pass1InnerOverflow]
  all_goals
    rcases d with ⟨e, ⟨⟨k, curU⟩, ⟨placedU, extCur⟩⟩⟩
    obtain ⟨hrd, hk1, hp1, hlt, hge⟩ := h
    dsimp only at *
    first
    | assumption
    | (obtain ⟨hble, hcol⟩ := hlt (by omega)
       assumption)
    | exact hge (by omega)

private def pass1LeafScanRawProg :
    (Pass1LeafScanEnv × Pass1LeafState) × ℕ → Memory.Prog Pass1LeafState :=
  fun ((e, st), fuel) => iterate pass1LeafScanStepProg e fuel st

private theorem realizesBounded_pass1LeafScanRaw :
    RealizesBounded .exact pass1LeafScanRawProg
      (WordEncoding.encode (α := (Pass1LeafScanEnv × Pass1LeafState) × ℕ))
      (WordEncoding.encode (α := Pass1LeafState))
      (fun w ((e, st), fuel) s =>
        iterationSafe pass1LeafScanStepProg Pass1LeafScanStepPre w e fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (WordEncoding.encode (α := Pass1LeafScanEnv))
    (WordEncoding.encode (α := Pass1LeafState)) realizesBounded_pass1LeafScanStep
    fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ _ => by
      dsimp only [pass1LeafScanStepProg]
      rw [memoryCost_bind', memoryCost_bind']
      refine (Nat.le_trans ?_ (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
      split_ifs
      · rw [memoryCost_bind']
        exact (one_le_memoryCost_pass1LeafCollect _ _).trans (Nat.le_add_right _ _)
      · rw [memoryCost_bind']
        exact (one_le_memoryCost_pass1InnerOverflow _ _).trans (Nat.le_add_right _ _)

/-- Sweep all `len` leaf-node-monotone items in `e.buf`, collecting and finalizing each leaf's
first `e.lg.ls.mm.nLeaf` items and pushing/routing every overflowing item upward. -/
def pass1LeafScanLoopProg : Pass1LeafScanEnv × ℕ → Memory.Prog Unit
  | (e, len) => do
    let _ ← pass1LeafScanRawProg ((e, ((0, 0), (0, 0))), len)
    pure ()

/-- Non-exposed safety domain for `pass1LeafScanLoopProg`, discharged by `pass1LeafScan_spec`. -/
def Pass1LeafScanPre (w : ℕ) : Pass1LeafScanEnv × ℕ → Memory.State → Prop
  | (e, len), s =>
    iterationSafe pass1LeafScanStepProg Pass1LeafScanStepPre w e len ((0, 0), (0, 0)) s

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`pass1LeafScanLoopProg`. -/
theorem realizesBounded_pass1LeafScanLoop :
    RealizesBounded .exact pass1LeafScanLoopProg WordEncoding.encode WordEncoding.encode
      Pass1LeafScanPre (fun _ _ => 0) := by
  realize [realizesBounded_pass1LeafScanRaw]
  rcases d with ⟨e, len⟩
  exact h

/-- Postcondition of `pass1LeafScan_spec` after sweeping all `len` items at the leaf level. -/
structure Pass1LeafScanPost {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base g s'.mem
  /-- Every leaf in subtree `(lvl0, u₀)` is finalized with its `subsetEquiv` rank and slot codes. -/
  leaf_rep : ∀ r < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth,
    Pass1LeafDone h w base lvl0 u₀.val r scheme g xk oldCode highVal s'.mem
  /-- The subtree's leaf waiting-list row holds all `canonUnplacedDown ... 1` overflows. -/
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 u₀.val P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
      (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
      (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) len s'.mem
  /-- Every leaf-overflowing item holds level-`(depth - 1)` coordinates, `f1 = 0` when
  `lvl0 < depth` or its packed external slot code when `lvl0 = depth`, and original tags. -/
  ov_items :
    let P := canonicalSchedule h
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    ∀ i ∈ U₁,
      readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        pass1CoordTuple g (P.depth - 1) (Nat.le_sub_of_add_le P.two_le_depth) (Nat.sub_le _ _)
          (xk i)
          (if lvl0 < P.depth then 0
           else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (U₁.orderedRank i))
          (oldCode i) (highVal i)
  /-- Every bitstream slice disjoint from the subtree leaf waiting-list row, every subtree leaf's
  `leafSubBitOff` slice, and `[workRadixArrOffOf P, workSubtreeItemsOffOf P + len * stride)` is
  unchanged from `s₀.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let b := subtreeBase P lvl0 u₀.val P.depth
    let c := subtreeCount P lvl0 P.depth
    ∀ off wd,
      (off + wd ≤ waitBaseOffOf P P.depth + b * nodeWaitSliceBits P P.depth ∨
        waitBaseOffOf P P.depth + (b + c) * nodeWaitSliceBits P P.depth ≤ off) →
      (∀ r < c,
        off + wd ≤ leafSubBitOff tl.leafStageEnv (b + r) ∨
          leafSubBitOff tl.leafStageEnv (b + r) + leafSubBitsOf P ≤ off) →
      (off + wd ≤ workRadixArrOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt tl.mm.streamBase off wd w s'.mem = readBitsAt tl.mm.streamBase off wd w s₀.mem

private abbrev Pass1LeafOutside {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot len : ℕ)
    (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let b := subtreeBase P lvl0 subRoot P.depth
  let c := subtreeCount P lvl0 P.depth
  ∀ off wd,
    (off + wd ≤ waitBaseOffOf P P.depth + b * nodeWaitSliceBits P P.depth ∨
      waitBaseOffOf P P.depth + (b + c) * nodeWaitSliceBits P P.depth ≤ off) →
    (∀ r < c,
      off + wd ≤ leafSubBitOff tl.leafStageEnv (b + r) ∨
        leafSubBitOff tl.leafStageEnv (b + r) + leafSubBitsOf P ≤ off) →
    (off + wd ≤ workRadixArrOffOf P ∨
      workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
    readBitsAt tl.mm.streamBase off wd w mem = readBitsAt tl.mm.streamBase off wd w mem₀

private abbrev Pass1LeafOpen {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot r cnt : ℕ)
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let LP := pass1LeafPlaced g xk (subtreeBase P lvl0 subRoot P.depth + r)
  (∀ i ∈ LP, readItemTuple (canonicalItemBuf h w base) mem i.val =
    pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) 0
      (oldCode i) (highVal i)) ∧
  (0 < cnt → ∀ (hcard : LP.card = leafN P) (j : Fin (leafN P)), j.val < cnt →
    let i := LP.orderEmbOfFin hcard j
    readPairAt (canonicalTreeLayout h w base).mm.streamBase (workRadixArrOffOf P)
      (P.idBits P.depth) (ptrBitsOf P) w mem j.val =
      ((g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)).val, i.val))

private structure Pass1LeafInvBody {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State)
    (k curU placedU extCur : ℕ) (s : Memory.State) : Prop where
  frontier_eq : s.frontier = s₀.frontier
  wf : Memory.WellFormed w s
  cursor : FiberCursorInv Finset.univ
    (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) k curU placedU
  ext_eq : extCur = pass1ExtCount lvl0 (canonicalSchedule h).depth
    (canonUnplacedDown (canonicalSchedule h) g xk 1
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)) k
  wait_row :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
      (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
      (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) k s.mem
  leaf_done :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    ∀ r < subtreeCount P lvl0 P.depth,
      ((pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k).card = leafN P →
      Pass1LeafDone h w base lvl0 subRoot r scheme g xk oldCode highVal s.mem
  leaf_open :
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 subRoot P.depth
    ∀ r < subtreeCount P lvl0 P.depth,
      let cnt := ((pass1LeafPlaced g xk (b + r)).filter fun i => i.val < k).card
      cnt < leafN P → Pass1LeafOpen h w base lvl0 subRoot r cnt g xk oldCode highVal s.mem
  ov_items :
    let P := canonicalSchedule h
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    ∀ i ∈ U₁,
      readItemTuple (canonicalItemBuf h w base) s.mem i.val =
        if i.val < k then
          pass1CoordTuple g (P.depth - 1) (Nat.le_sub_of_add_le P.two_le_depth) (Nat.sub_le _ _)
            (xk i)
            (if lvl0 < P.depth then 0
             else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (U₁.orderedRank i))
            (oldCode i) (highVal i)
        else
          pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i) 0
            (oldCode i) (highVal i)
  outside_eq : Pass1LeafOutside h w base lvl0 subRoot len s₀.mem s.mem

private def Pass1LeafInv {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode highVal : Fin len → ℕ) (s₀ : Memory.State) (k : ℕ) :
    Pass1LeafState → Memory.State → Prop
  | ((k', curU), (placedU, extCur)), s =>
    k' = k ∧ Pass1LeafInvBody h w base lvl0 subRoot scheme g xk oldCode highVal s₀
      k curU placedU extCur s

private theorem leaf_outside_below_alt {U V n R p_min q_min p_max q_max w base lvl0 len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {mem₀ mem : ℕ → ℕ}
    (hctx : CanonicalPreForestCtx h w) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (hout : Pass1LeafOutside h w base lvl0 u₀.val len mem₀ mem) :
    ∀ off wd, off + wd ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀ := by
  intro off wd hhi
  have ro := canonical_region_order h
  have hbc := subtreeBase_add_count_le (canonicalSchedule h) hlvl0_d u₀
  have hw := (pass1_waitRow_in_region _ (canonicalSchedule h).two_le_depth le_rfl hbc).1
  have halt_s3 := ro.alt_w.trans (ro.w_m.trans ro.m_s3)
  have halt_arr := halt_s3.trans
    (ro.s3_l2.trans (ro.l2_lsh.trans (ro.lsh_lt_wth.le.trans hctx.wth_le_arr)))
  exact hout off wd (Or.inl (hhi.trans (ro.alt_w.trans hw)))
    (fun r hr => Or.inl (hhi.trans (halt_s3.trans
      (leaf_hdr_bounds h ⟨_, (Nat.add_lt_add_left hr _).trans_le hbc⟩).1)))
    (Or.inl (hhi.trans halt_arr))

private theorem mem_leaf_unplaced_iff {P : TreeSchedule} (g : P.SeedAssignment) {len : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (k : Fin len) :
    k ∈ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth) ↔
      leafN P ≤ (Finset.univ.filter fun i =>
        (g.nodeAt P.depth le_rfl (xk i)).val = (g.nodeAt P.depth le_rfl (xk k)).val).orderedRank
        k := by
  have h2 := P.two_le_depth
  have htc : P.tableCap P.depth = leafN P := by
    rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
      ite_eq_right (Nat.lt_irrefl _)]
    rfl
  rw [canonUnplacedDown_succ_eq g xk (Nat.one_le_of_lt h2) le_rfl (Nat.sub_zero _),
    Finset.mem_filter, htc, fiber_val_eq_node]
  exact and_iff_right (Finset.mem_univ k)

private theorem leaf_partial_mem_cur {P : TreeSchedule} {g : P.SeedAssignment} {len u k : ℕ}
    {xk : Fin len → Fin P.paddedUniv}
    (hmono : Monotone fun i => (g.nodeAt P.depth le_rfl (xk i)).val)
    (hcard : (pass1LeafPlaced g xk u).card = leafN P) (hk : k < len)
    (hpos : 0 < ((pass1LeafPlaced g xk u).filter fun i => i.val < k).card)
    (hlt : ((pass1LeafPlaced g xk u).filter fun i => i.val < k).card < leafN P) :
    (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk u := by
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hpos
  obtain ⟨hi₁_lp, hi₁_lt⟩ := Finset.mem_filter.mp hi₁
  have hns : ¬ pass1LeafPlaced g xk u ⊆ (pass1LeafPlaced g xk u).filter fun i => i.val < k :=
    fun hs => Nat.not_le_of_lt hlt (hcard.symm.trans_le (Finset.card_le_card hs))
  obtain ⟨i₂, hi₂_lp, hi₂_not⟩ := Finset.not_subset.mp hns
  have hi₂_ge : k ≤ i₂.val := Nat.le_of_not_lt fun h => hi₂_not (Finset.mem_filter.mpr ⟨hi₂_lp, h⟩)
  obtain ⟨-, hn₁, -⟩ := Finset.mem_filter.mp hi₁_lp
  obtain ⟨-, hn₂, hnot₂⟩ := Finset.mem_filter.mp hi₂_lp
  have hnk : (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val = u :=
    le_antisymm ((hmono (Fin.le_def.mpr hi₂_ge : ⟨k, hk⟩ ≤ i₂)).trans_eq hn₂)
      (hn₁.symm.trans_le (hmono (Fin.le_def.mpr hi₁_lt.le : i₁ ≤ ⟨k, hk⟩)))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnk, fun hov => ?_⟩
  have hge := (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mp hov
  rw [hnk, ← hn₂] at hge
  exact hnot₂ ((mem_leaf_unplaced_iff g xk i₂).mpr
    (hge.trans (Finset.orderedRank_mono _ (Fin.le_def.mpr hi₂_ge))))

private theorem leaf_pref_card_of_lt {P : TreeSchedule} (g : P.SeedAssignment) {len k : ℕ}
    (xk : Fin len → Fin P.paddedUniv) (hk : k < len)
    (hlt : (Finset.univ.filter fun i =>
      (g.nodeAt P.depth le_rfl (xk i)).val =
        (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val).orderedRank ⟨k, hk⟩ < leafN P) :
    let u := (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val
    let LP := pass1LeafPlaced g xk u
    let F := Finset.univ.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = u
    (LP.filter fun i => i.val < k).card = F.orderedRank ⟨k, hk⟩ ∧
    LP.orderedRank ⟨k, hk⟩ = F.orderedRank ⟨k, hk⟩ := by
  intro u LP F
  have heq : LP.filter (fun i => i < (⟨k, hk⟩ : Fin len)) = F.filter (· < ⟨k, hk⟩) := by
    ext i
    simp only [LP, F, pass1LeafPlaced, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_leaf_unplaced_iff, Nat.not_le]
    refine ⟨fun ⟨⟨hn, _⟩, hi⟩ => ⟨hn, hi⟩, fun ⟨hn, hi⟩ => ⟨⟨hn, ?_⟩, hi⟩⟩
    rw [hn]
    exact (Finset.orderedRank_mono F hi.le).trans_lt hlt
  have h1 : (LP.filter fun i => i.val < k) = LP.filter (· < ⟨k, hk⟩) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  exact ⟨congrArg Finset.card (h1.trans heq), congrArg Finset.card heq⟩

private theorem leaf_fiber_stats {P : TreeSchedule} {g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {lvl0 len r : ℕ} {hlvl0_d : lvl0 ≤ P.depth}
    {u₀ : Fin (P.numNodes lvl0)} {xk : Fin len → Fin P.paddedUniv}
    (hload : SubtreeLoadReady P g S lvl0 hlvl0_d u₀)
    (hxk_inj : Function.Injective xk)
    (hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀)
    (hr : r < subtreeCount P lvl0 P.depth) :
    let b := subtreeBase P lvl0 u₀.val P.depth
    let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
    (pass1LeafPlaced g xk (b + r)).card = leafN P ∧
    (U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r).card ≤
      P.waitCap P.depth := by
  intro b U₁
  have hbc := subtreeBase_add_count_le P hlvl0_d u₀
  let v : Fin (P.numNodes P.depth) := ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩
  have hv := (inSubtree_iff_range P u₀ v).mpr
    ⟨hlvl0_d, Nat.le_add_right b r, Nat.add_lt_add_left hr b⟩
  obtain ⟨hpl, -, hcap⟩ :=
    canonUnplacedDown_fiber_card hload hxk_inj hxk_img P.two_le_depth le_rfl v hv
  have h2 := P.two_le_depth
  have h0 := canonUnplacedDown_congr g xk (Nat.sub_self P.depth) (Nat.sub_le _ _) (Nat.zero_le _)
  have h1 := canonUnplacedDown_congr g xk (by omega : P.depth - P.depth + 1 = 1)
    (by omega) (Nat.one_le_of_lt h2)
  have htc : P.tableCap P.depth = leafN P := by
    rw [TreeSchedule.tableCap, ite_eq_right (Nat.ne_of_gt P.two_le_depth),
      ite_eq_right (Nat.lt_irrefl _)]
    rfl
  rw [h0, h1, htc] at hpl
  rw [h1, ← fiber_val_eq_node] at hcap
  exact ⟨(congrArg Finset.card (Finset.filter_congr fun _ _ =>
    and_congr_left fun _ => Fin.ext_iff.symm)).trans hpl, hcap⟩

private theorem leaf_scan_step_of {w totalBits k curU placedU extCur uVal c c' : ℕ}
    {env : Pass1LeafScanEnv} {s : Memory.State} {S : Set ℕ}
    {Q : Pass1LeafState → Memory.State → Prop}
    (hval : ItemBufValid w totalBits (k + 1) env.buf s)
    (hf3 : (readItemTuple env.buf s.mem k).f3 = uVal)
    (hk1 : Fits w (k + 1)) (hp1 : Fits w ((if uVal = curU then placedU else 0) + 1))
    (hpre_lt : (if uVal = curU then placedU else 0) < env.lg.ls.mm.nLeaf →
      env.lg.baseU ≤ uVal ∧ Pass1LeafCollectPre w
        ⟨env.lg, uVal - env.lg.baseU, if uVal = curU then placedU else 0,
          (readItemTuple env.buf s.mem k).f0, k⟩ s)
    (hpre_ge : ¬ (if uVal = curU then placedU else 0) < env.lg.ls.mm.nLeaf →
      Pass1InnerOverflowPre w ⟨env.sw, env.buf, env.lg.qB, env.lvl0, env.sw.depth, extCur, k,
        readItemTuple env.buf s.mem k⟩ s)
    (hbody :
      let it := readItemTuple env.buf s.mem k
      let p0 := if uVal = curU then placedU else 0
      Memory.FramedTriple w s
        (if p0 < env.lg.ls.mm.nLeaf then do
          pass1LeafCollectProg ⟨env.lg, uVal - env.lg.baseU, p0, it.f0, k⟩
          pure ((k + 1, uVal), (p0 + 1, extCur))
         else do
          let ext' ← pass1InnerOverflowProg
            ⟨env.sw, env.buf, env.lg.qB, env.lvl0, env.sw.depth, extCur, k, it⟩
          pure ((k + 1, uVal), (p0 + 1, ext'))) c S Q)
    (hc : 12 + c ≤ c') :
    Pass1LeafScanStepPre w (env, ((k, curU), (placedU, extCur))) s ∧
    Memory.FramedTriple w s (pass1LeafScanStepProg (env, ((k, curU), (placedU, extCur))))
      c' S Q := by
  obtain ⟨hrd_pre, -, hrd_res, hrd_st, hrd_ft⟩ := pass1_readItem_step hval
  refine ⟨?_, ?_⟩
  · dsimp only [Pass1LeafScanStepPre]
    rw [hrd_res, hrd_st, resetCursorProg_eq_pure, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientState_pure, hf3]
    exact ⟨hrd_pre, hk1, hp1, hpre_lt, hpre_ge⟩
  · dsimp only [pass1LeafScanStepProg]
    refine Memory.FramedTriple.mono ?_ (show 12 + (0 + c) ≤ c' by omega) (fun _ _ => id)
    refine hrd_ft.call_eq (Set.empty_subset _)
      ((resetCursor_framedTriple _ _ _ s).call_eq (Set.empty_subset _) ?_)
    rw [hf3]
    exact hbody

private structure LeafScanCtx {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes lvl0))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (s₀ : Memory.State) : Prop where
  hU : U ≤ 2 ^ w
  hctx : CanonicalPreForestCtx h w
  hfr : base + totalSpaceWords h w ≤ s₀.frontier
  hsd₀ : SeedsAndDescReady h w base g s₀.mem
  htab₀ : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  hch₀ : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
    (chooseTabOffOf (canonicalSchedule h)) s₀.mem
  hlvl0_1 : 1 ≤ lvl0
  hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth
  hload : SubtreeLoadReady (canonicalSchedule h) g S lvl0 hlvl0_d u₀
  hxk_inj : Function.Injective xk
  hxk_img : Finset.univ.image xk = g.activeAt S lvl0 hlvl0_d u₀
  hmono : Monotone fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val
  hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)
  hlen_fit : len < 2 ^ w
  hdesc_alt : descBaseOffOf (canonicalSchedule h) ≤ altSeedRegionOffOf (canonicalSchedule h)
  hrng : ∀ i : Fin len,
    let P := canonicalSchedule h
    let b := subtreeBase P lvl0 u₀.val P.depth
    b ≤ (g.nodeAt P.depth le_rfl (xk i)).val ∧
      (g.nodeAt P.depth le_rfl (xk i)).val < b + subtreeCount P lvl0 P.depth

section LeafScan

open Cslib.ForMathlib.Finset (card_filter_lt_orderEmbOfFin)

variable {U V n R p_min q_min p_max q_max len w base lvl0 : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment}
  {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
  {oldCode highVal : Fin len → ℕ} {s₀ : Memory.State}
  {u₀ : Fin ((canonicalSchedule h).numNodes lvl0)}

private theorem LeafScanCtx.leaf_id_inj
    (cx : LeafScanCtx h w base lvl0 u₀ scheme g S xk s₀) {i₁ i₂ : Fin len}
    (hn : (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i₁)).val =
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i₂)).val)
    (hid : g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk i₁) =
      g.idAt (canonicalSchedule h).depth
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk i₂)) : i₁ = i₂ :=
  cx.hload.fiber_id_inj cx.hxk_inj cx.hxk_img cx.hlvl0_d
    (canonicalSchedule h).two_le_depth le_rfl (Fin.ext hn) hid

private theorem Pass1LeafInvBody.step_leaf {k curU placedU extCur ext' p0 : ℕ}
    {s s' : Memory.State}
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (cx : LeafScanCtx h w base lvl0 u₀ scheme g S xk s₀) (hk : k < len)
    (hfr' : s'.frontier = s.frontier) (hwf' : Memory.WellFormed w s')
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1))
    (hout' :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let b := subtreeBase P lvl0 u₀.val P.depth
      let c := subtreeCount P lvl0 P.depth
      let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
      ∀ off wd,
        ((⟨k, hk⟩ : Fin len) ∈ U₁ →
          off + wd ≤ waitBaseOffOf P P.depth + b * nodeWaitSliceBits P P.depth ∨
            waitBaseOffOf P P.depth + (b + c) * nodeWaitSliceBits P P.depth ≤ off) →
        (∀ r < c, (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk (b + r) →
          off + wd ≤ leafSubBitOff tl.leafStageEnv (b + r) ∨
            leafSubBitOff tl.leafStageEnv (b + r) + leafSubBitsOf P ≤ off) →
        (off + wd ≤ workRadixArrOffOf P ∨
          workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
        readBitsAt tl.mm.streamBase off wd w s'.mem = readBitsAt tl.mm.streamBase off wd w s.mem)
    (hoth_it : ∀ i : Fin len, i.val ≠ k →
      (∀ u, (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk u → i ∉ pass1LeafPlaced g xk u) →
      readItemTuple (canonicalItemBuf h w base) s'.mem i.val =
        readItemTuple (canonicalItemBuf h w base) s.mem i.val)
    (hmode :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val P.depth
      let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
      let rK := (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val - b
      let cnt := ((pass1LeafPlaced g xk (b + rK)).filter fun i => i.val < k + 1).card
      ((⟨k, hk⟩ : Fin len) ∉ U₁ ∧ ext' = extCur ∧
        (cnt = leafN P →
          Pass1LeafDone h w base lvl0 u₀.val rK scheme g xk oldCode highVal s'.mem) ∧
        (cnt < leafN P →
          Pass1LeafOpen h w base lvl0 u₀.val rK cnt g xk oldCode highVal s'.mem)) ∨
      ((⟨k, hk⟩ : Fin len) ∈ U₁ ∧
        ext' = pass1ExtCount lvl0 P.depth U₁ (k + 1) ∧
        SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
          (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
          (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r)
          (k + 1) s'.mem ∧
        readItemTuple (canonicalItemBuf h w base) s'.mem k =
          pass1CoordTuple g (P.depth - 1) (Nat.le_sub_of_add_le P.two_le_depth)
            (Nat.sub_le _ _) (xk ⟨k, hk⟩)
            (if lvl0 < P.depth then 0
             else packSlotCode (P.idBits lvl0 / 4) (P.depth + 1) 0 (U₁.orderedRank ⟨k, hk⟩))
            (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩))) :
    Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ (k + 1)
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1) ext' s' := by
  let P := canonicalSchedule h
  let b := subtreeBase P lvl0 u₀.val P.depth
  have ro := canonical_region_order h
  have hbc := subtreeBase_add_count_le P cx.hlvl0_d u₀
  have hw_s3 := (pass1_waitRow_in_region P P.two_le_depth le_rfl hbc).2.trans ro.m_s3
  have hlsh_arr := ro.lsh_lt_wth.le.trans cx.hctx.wth_le_arr
  have hkeep_it {u : ℕ} (hnot : (⟨k, hk⟩ : Fin len) ∉ pass1LeafPlaced g xk u)
      {i : Fin len} (hi : i ∈ pass1LeafPlaced g xk u) :=
    hoth_it i (fun he => hnot ((Fin.ext he : i = ⟨k, hk⟩) ▸ hi)) fun _ hk' hi' =>
      match Finset.mem_filter.mp hi, Finset.mem_filter.mp hi' with
      | ⟨_, h1, _⟩, ⟨_, h2, _⟩ => hnot ((h2.symm.trans h1) ▸ hk')
  have hcur_eq {r : ℕ} (hmk : (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk (b + r)) :
      r = (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val - b ∧
        (⟨k, hk⟩ : Fin len) ∉ canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth) :=
    match Finset.mem_filter.mp hmk with
    | ⟨_, hnr, hnov⟩ => ⟨by rw [hnr, Nat.add_sub_cancel_left], hnov⟩
  refine ⟨hfr'.trans hinv.frontier_eq, hwf', hcur',
    Or.elim hmode (fun ⟨hnov, he, _, _⟩ =>
      he.trans (hinv.ext_eq.trans (pass1ExtCount_skip lvl0 P.depth hk hnov).symm))
      (fun ⟨_, he, _, _⟩ => he),
    Or.elim hmode (fun ⟨hnov, _, _, _⟩ => subtreeWaitRow_skip hinv.wait_row hk
      (fun _ _ hm => hnov (Finset.mem_filter.mp hm).1) fun _ _ _ hhi =>
        hout' _ _ (fun hov => absurd hov hnov)
          (fun r hr _ => Or.inl (hhi.trans (hw_s3.trans
            (leaf_hdr_bounds (w := w) (base := base) h
              ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩).1)))
          (Or.inl (hhi.trans (hw_s3.trans (ro.s3_l2.trans (ro.l2_lsh.trans hlsh_arr))))))
      (fun ⟨_, _, hrow, _⟩ => hrow),
    fun r hr hc => ?_, fun r hr hc => ?_, fun i hi => ?_,
    fun o d hw hs hwk => (hout' o d (fun _ => hw) (fun r hr _ => hs r hr) hwk).trans
      (hinv.outside_eq o d hw hs hwk)⟩
  · by_cases hmk : (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk (b + r)
    · obtain ⟨rfl, hnov⟩ := hcur_eq hmk
      exact Or.elim hmode (fun ⟨_, _, hd, _⟩ => hd hc) (fun ⟨hov, _, _, _⟩ => absurd hov hnov)
    · rw [Fin.card_filter_val_lt_succ hk, ite_eq_right hmk, Nat.add_zero] at hc
      let uR : Fin (P.numNodes P.depth) := ⟨b + r, (Nat.add_lt_add_left hr b).trans_le hbc⟩
      obtain ⟨hs_lo, hs_hi, -⟩ := leaf_hdr_bounds (w := w) (base := base) h uR
      exact (hinv.leaf_done r hr hc).congr
        (hout' _ _ (fun _ => Or.inr (hw_s3.trans hs_lo))
          (fun r' hr' hm' => leafSub_disj h (u₁ := uR)
            (u₂ := ⟨b + r', (Nat.add_lt_add_left hr' b).trans_le hbc⟩)
            (fun he => hmk (Nat.add_left_cancel (show b + r' = b + r from he.symm) ▸ hm')))
          (Or.inl (hs_hi.trans hlsh_arr)))
        (fun _ hi => hkeep_it hmk hi)
  · by_cases hmk : (⟨k, hk⟩ : Fin len) ∈ pass1LeafPlaced g xk (b + r)
    · obtain ⟨rfl, hnov⟩ := hcur_eq hmk
      exact Or.elim hmode (fun ⟨_, _, _, ho⟩ => ho hc) (fun ⟨hov, _, _, _⟩ => absurd hov hnov)
    · dsimp only [Pass1LeafOpen] at hc ⊢
      rw [Fin.card_filter_val_lt_succ hk, ite_eq_right hmk, Nat.add_zero] at hc ⊢
      exact ⟨fun _ hi => (hkeep_it hmk hi).trans ((hinv.leaf_open r hr hc).1 _ hi),
        fun hpos => absurd (leaf_partial_mem_cur cx.hmono
          (leaf_fiber_stats cx.hload cx.hxk_inj cx.hxk_img hr).1 hk hpos hc) hmk⟩
  · rcases eq_or_ne i.val k with he | hne
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext he
      exact Eq.trans
        (Or.elim hmode (fun ⟨hnov, _, _, _⟩ => absurd hi hnov) (fun ⟨_, _, _, hki⟩ => hki))
        (Eq.symm (ite_eq_left (Nat.lt_succ_self k)))
    · rw [hoth_it i hne (fun _ _ hm => match Finset.mem_filter.mp hm with | ⟨_, _, hn⟩ => hn hi),
        hinv.ov_items i hi]
      exact if_congr (by omega) rfl rfl

private theorem leaf_collect_branch {k curU placedU extCur p0 : ℕ} {s : Memory.State}
    (cx : LeafScanCtx h w base lvl0 u₀ scheme g S xk s₀)
    (hfr_f : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hlow : ∀ off wd, off + wd ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem)
    (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hp0_eq : p0 = (Finset.univ.filter fun i =>
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val =
        (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val).orderedRank ⟨k, hk⟩)
    (hp0_lt : p0 < leafN (canonicalSchedule h))
    (hcur' : FiberCursorInv Finset.univ
      (fun i => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk i)).val) (k + 1)
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk ⟨k, hk⟩)).val (p0 + 1)) :
    let P := canonicalSchedule h
    let uVal := (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val
    let rK := uVal - subtreeBase P lvl0 u₀.val P.depth
    let idVal := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk ⟨k, hk⟩)).val
    let arg : Pass1LeafCollectArgs :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, rK, p0, idVal, k⟩
    readItemTuple (canonicalItemBuf h w base) s.mem k =
      pass1CoordTuple g P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk ⟨k, hk⟩) 0
        (oldCode ⟨k, hk⟩) (highVal ⟨k, hk⟩) ∧
    Pass1LeafCollectPre w arg s ∧
    Memory.FramedTriple w s (pass1LeafCollectProg arg)
      (12 + if p0 + 1 = leafN P then 278 * P.nFloor P.depth else 0) (Ops.queryModSet h w base)
      (fun _ s' => Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
        (k + 1) uVal (p0 + 1) extCur s') := by
  intro P _ rK _ _
  let b := subtreeBase P lvl0 u₀.val P.depth
  let idOf : Fin len → Fin (leafU P) :=
    fun i => g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk i)
  let LP := pass1LeafPlaced g xk (b + rK)
  obtain ⟨hk_lo, hk_hi⟩ := cx.hrng ⟨k, hk⟩
  have hrK : rK < subtreeCount P lvl0 P.depth := Nat.sub_lt_left_of_lt_add hk_lo hk_hi
  have hnK : (g.nodeAt P.depth le_rfl (xk ⟨k, hk⟩)).val = b + rK := (Nat.add_sub_of_le hk_lo).symm
  have hrk_lt := lt_of_eq_of_lt hp0_eq.symm hp0_lt
  have hk_nov := mt (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mp (Nat.not_le_of_lt hrk_lt)
  have hk_lp : (⟨k, hk⟩ : Fin len) ∈ LP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnK, hk_nov⟩
  obtain ⟨hpref, hrk_lp⟩ := leaf_pref_card_of_lt g xk hk hrk_lt
  rw [← hp0_eq, hnK] at hpref hrk_lp
  have hprefK : (LP.filter fun i => i.val < k + 1).card = p0 + 1 := by
    rw [Fin.card_filter_val_lt_succ hk, ite_eq_left hk_lp, hpref]
  obtain ⟨hopen_it, hopen_pr⟩ := hinv.leaf_open rK hrK (lt_of_eq_of_lt hpref hp0_lt)
  have hcardK := (leaf_fiber_stats cx.hload cx.hxk_inj cx.hxk_img hrK).1
  have hprev (j : Fin (leafN P)) (hj : j.val < p0) :=
    hopen_pr ((Nat.zero_lt_of_lt hj).trans_eq hpref.symm) hcardK j (hj.trans_eq hpref.symm)
  have hemb : (pass1LeafPlaced g xk (b + rK)).orderEmbOfFin hcardK ⟨p0, hp0_lt⟩ = ⟨k, hk⟩ :=
    (Finset.orderedRank_strictMonoOn LP).injOn (LP.orderEmbOfFin_mem hcardK _) hk_lp
      ((card_filter_lt_orderEmbOfFin LP hcardK ⟨p0, hp0_lt⟩).trans hrk_lp.symm)
  refine ⟨hopen_it ⟨k, hk⟩ hk_lp, ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hp0_lt) with hacc | hfin
  · obtain ⟨hpre, hft⟩ := pass1LeafCollect_accum_spec (lvl0 := lvl0) (subRoot := u₀.val)
      (rLeaf := rK) cx.hU hfr_f hinv.wf hacc (idOf ⟨k, hk⟩).isLt
      ((hk.trans_le cx.hlen).trans (canonical_workMax_lt_two_pow_ptrBits h))
    refine ⟨hpre, (hft.frame_mono (S' := Ops.queryModSet h w base) Set.subset_union_right).mono
      (by omega) fun _ s' hp => ?_⟩
    have hit (i : Fin len) := readItemTuple_congr (e := canonicalItemBuf h w base) (idx := i.val)
      fun _ _ hlo _ => hp.outside_eq _ _ (Or.inr ((Nat.le_add_right _ _).trans hlo))
    exact hinv.step_leaf cx hk hp.frontier_eq hp.wf hcur'
      (fun o d _ _ hwk => hp.outside_eq o d (hwk.imp id (Nat.le_add_right _ _).trans))
      (fun i _ _ => hit i) (Or.inl ⟨hk_nov, rfl, fun hc => absurd (hprefK.symm.trans hc) hacc.ne,
        fun _ => ⟨fun i hi => (hit i).trans (hopen_it i hi), fun _ _ j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hj.trans_eq hprefK)) with hjlt | hjeq
          · exact (hp.pair_other j.val hjlt.ne).trans (hprev j hjlt)
          · dsimp only
            rw [show j = ⟨p0, hp0_lt⟩ from Fin.ext hjeq, hemb]
            exact hp.pair_eq⟩⟩)
  · obtain ⟨htab, hch⟩ := pass1_tables_congr cx.htab₀ cx.hch₀
      fun _ _ hh => hlow _ _ (hh.trans cx.hdesc_alt)
    obtain ⟨hpre, hft⟩ := pass1LeafCollect_finish_spec (idOf := idOf) cx.hU hfr_f hinv.wf htab hch
      cx.hlvl0_1 cx.hlvl0_d u₀.isLt cx.hlen hrK hcardK
      (fun _ h₁ _ h₂ hid => cx.leaf_id_inj
        (match Finset.mem_filter.mp h₁, Finset.mem_filter.mp h₂ with
         | ⟨_, hn₁, _⟩, ⟨_, hn₂, _⟩ => hn₁.trans hn₂.symm) hid) hfin hprev
    dsimp only [b, P] at hemb hpre hft
    rw [hemb] at hpre hft
    refine ⟨hpre, (hft.frame_mono (S' := Ops.queryModSet h w base) Set.subset_union_right).mono
      (le_of_eq (by rw [ite_eq_left hfin, Nat.add_comm])) fun _ s' hp => ?_⟩
    exact hinv.step_leaf cx hk hp.frontier_eq hp.wf hcur'
      (fun o d _ hs hwk => hp.outside_eq o d (hs rK hrK hk_lp) hwk)
      (fun i _ hni => hp.unplaced_eq i (hni _ hk_lp))
      (Or.inl ⟨hk_nov, rfl, fun _ => ⟨hp.card_eq, hp.subIdx_eq, fun i hi => by
        rw [hp.placed_eq i hi, hopen_it i hi]
        rfl⟩, fun hlt => absurd (lt_of_eq_of_lt hprefK.symm hlt) (Nat.not_lt.mpr hfin.ge)⟩)

private theorem leaf_scan_step {k curU placedU extCur : ℕ} {s : Memory.State}
    (cx : LeafScanCtx h w base lvl0 u₀ scheme g S xk s₀) (hk : k < len)
    (hinv : Pass1LeafInvBody h w base lvl0 u₀.val scheme g xk oldCode highVal s₀
      k curU placedU extCur s)
    (hmod : Memory.Modifies (Ops.queryModSet h w base) s₀ s) :
    let P := canonicalSchedule h
    let fLeaf : Fin len → ℕ := fun i => (g.nodeAt P.depth le_rfl (xk i)).val
    let trig := (Finset.univ.filter fun i : Fin len =>
      (Finset.univ.filter fun j => fLeaf j = fLeaf i).orderedRank i + 1 = leafN P).image Fin.val
    let env : Pass1LeafScanEnv :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, stepWaitCtxOf (canonicalTreeLayout h w base),
        canonicalItemBuf h w base, lvl0⟩
    Pass1LeafScanStepPre w (env, ((k, curU), (placedU, extCur))) s ∧
    Memory.FramedTriple w s (pass1LeafScanStepProg (env, ((k, curU), (placedU, extCur))))
      ((294 + pass1EdgeCost P P.depth) + if k ∈ trig then 278 * P.nFloor P.depth else 0)
      (Ops.queryModSet h w base)
      (Pass1LeafInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀ (k + 1)) := by
  intro P fLeaf trig env
  have hfr_s := cx.hfr.trans_eq hinv.frontier_eq.symm
  have hfr_f := canonical_forest_frontier hfr_s
  have hlow := leaf_outside_below_alt cx.hctx cx.hlvl0_d u₀ hinv.outside_eq
  have hval := cx.hctx.itemBuf_valid hfr_f ((Nat.succ_le_of_lt hk).trans cx.hlen)
  obtain ⟨hp0_eq, hp0_le, hcur'⟩ :=
    fiberCursorInv_step (cx.hmono.monotoneOn _) hk (Finset.mem_univ _) hinv.cursor
  let p0 := if fLeaf ⟨k, hk⟩ = curU then placedU else 0
  have hk1 : Fits w (k + 1) := lt_of_le_of_lt (Nat.succ_le_of_lt hk) cx.hlen_fit
  have hp1 : Fits w (p0 + 1) := lt_of_le_of_lt (Nat.succ_le_succ hp0_le) hk1
  by_cases hp0_lt : p0 < leafN P
  · obtain ⟨ht₀, hc_pre, hc_ft⟩ := leaf_collect_branch cx hfr_f hlow hk hinv hp0_eq hp0_lt hcur'
    have hf0 : (readItemTuple env.buf s.mem k).f0 = _ := congrArg ItemTuple.f0 ht₀
    refine leaf_scan_step_of (env := env) (uVal := fLeaf ⟨k, hk⟩)
      (c := 12 + if p0 + 1 = leafN P then 278 * P.nFloor P.depth else 0)
      hval (congrArg ItemTuple.f3 ht₀) hk1 hp1
      (fun _ => ⟨(cx.hrng ⟨k, hk⟩).1, by rwa [hf0]⟩) (fun hn => absurd hp0_lt hn)
      (Memory.FramedTriple.ite (fun _ => ?_) (fun hn => absurd hp0_lt hn)) ?_
    · rw [hf0]
      exact hc_ft.call (c₂ := 0) subset_rfl fun _ _ hi _ => Memory.FramedTriple.pure ⟨rfl, hi⟩
    · by_cases hf : p0 + 1 = leafN P
      · have hkt : k ∈ trig := Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (congrArg (· + 1) hp0_eq.symm).trans hf⟩, rfl⟩
        rw [ite_eq_left hf, ite_eq_left hkt]
        omega
      · rw [ite_eq_right hf]
        omega
  · have hk_ov := (mem_leaf_unplaced_iff g xk ⟨k, hk⟩).mpr
      ((Nat.le_of_not_lt hp0_lt).trans_eq hp0_eq)
    have ht₀ : readItemTuple (canonicalItemBuf h w base) s.mem k = _ :=
      (hinv.ov_items ⟨k, hk⟩ hk_ov).trans (ite_eq_right (Nat.lt_irrefl k))
    have hsd := ready_of_scratch_stream_mod cx.hsd₀
      ((Nat.le_add_right _ _).trans (canonical_forest_frontier cx.hfr)) hmod hlow
    have hrK := Nat.sub_lt_left_of_lt_add (cx.hrng ⟨k, hk⟩).1 (cx.hrng ⟨k, hk⟩).2
    obtain ⟨ho_pre, ho_ft⟩ := pass1InnerOverflow_row_spec (subRoot := u₀.val) cx.hU hfr_s hinv.wf
      hsd P.two_le_depth le_rfl cx.hlvl0_d cx.hlen hk (fun i _ => cx.hrng i) hk_ov
      (fun _ h₁ _ h₂ hid => cx.leaf_id_inj
        ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hid)
      (leaf_fiber_stats cx.hload cx.hxk_inj cx.hxk_img hrK).2 hinv.wait_row
      ⟨congrArg ItemTuple.f0 ht₀, congrArg ItemTuple.f2 ht₀, congrArg ItemTuple.f3 ht₀⟩
    refine leaf_scan_step_of (env := env) (uVal := fLeaf ⟨k, hk⟩)
      (c := 282 + pass1EdgeCost P P.depth) hval (congrArg ItemTuple.f3 ht₀) hk1 hp1
      (fun hc => absurd hc hp0_lt) (fun _ => by rwa [hinv.ext_eq])
      (Memory.FramedTriple.ite (fun hc => absurd hc hp0_lt) fun _ => ?_) (by omega)
    rw [hinv.ext_eq]
    exact ho_ft.call (c₂ := 0) subset_rfl fun _ _ hp _ => Memory.FramedTriple.pure
      ⟨rfl, hinv.step_leaf cx hk hp.frontier_eq hp.wf hcur'
        (fun o d hw _ hwk => hp.outside_eq o d (hw hk_ov)
          (hwk.imp (·.trans cx.hctx.arr_le_items) id))
        (fun i hne _ => hp.other_eq i.val hne)
        (Or.inr ⟨hk_ov, hp.result_eq, hp.wait_row, by
          rw [hp.item_eq, ht₀]
          rfl⟩)⟩

end LeafScan

/-- Amortized pre-forest `Memory.FramedTriple` and `Pass1LeafScanPre` for `pass1LeafScanLoopProg`
under `U ≤ 2 ^ w` (no `V ≤ 2 ^ w` or `TreeMemRep`). -/
theorem pass1LeafScan_spec {U V n R p_min q_min p_max q_max w base lvl0 len : ℕ}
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
    (hrow₀ :
      let P := canonicalSchedule h
      let b := subtreeBase P lvl0 u₀.val P.depth
      let U₁ := canonUnplacedDown P g xk 1 (Nat.one_le_of_lt P.two_le_depth)
      SubtreeWaitRow g xk w (canonicalTreeLayout h w base).mm.streamBase P.depth b
        (subtreeCount P lvl0 P.depth) P.two_le_depth le_rfl
        (fun r => U₁.filter fun i => (g.nodeAt P.depth le_rfl (xk i)).val = b + r) 0 s₀.mem)
    (hbuf₀ : ∀ k : Fin len,
      readItemTuple (canonicalItemBuf h w base) s₀.mem k.val =
        pass1CoordTuple g (canonicalSchedule h).depth
          (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl (xk k) 0
          (oldCode k) (highVal k)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env : Pass1LeafScanEnv :=
      ⟨canonicalLeafGroupEnv h w base lvl0 u₀.val, stepWaitCtxOf tl,
        canonicalItemBuf h w base, lvl0⟩
    Pass1LeafScanPre w (env, len) s₀ ∧
    Memory.FramedTriple w s₀ (pass1LeafScanLoopProg (env, len))
      ((294 + pass1EdgeCost P P.depth) * len +
        278 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ s' => Pass1LeafScanPost h w base lvl0 u₀ scheme g xk oldCode highVal s₀ s') := by
  intro P tl env
  let b := subtreeBase P lvl0 u₀.val P.depth
  let fLeaf : Fin len → ℕ := fun i => (g.nodeAt P.depth le_rfl (xk i)).val
  let F (u : ℕ) := Finset.univ.filter fun j => fLeaf j = u
  let T := Finset.univ.filter fun i => (F (fLeaf i)).orderedRank i + 1 = leafN P
  have hctx := canonical_preForest_ctx h hU
  have hlen : len ≤ workMaxSubtreeItems P :=
    (hload.len_le_nHigh hxk_inj hxk_img hlvl0_1).trans (nHigh_le_workMax P hlvl0_1 hlvl0_d)
  obtain ⟨hds, hsa, -, -⟩ := seedRegion_le_waitRegion P
  have hrng (i : Fin len) : b ≤ fLeaf i ∧ fLeaf i < b + subtreeCount P lvl0 P.depth :=
    match xk_nodeAt_inSubtree hxk_img hlvl0_d le_rfl i with
    | ⟨_, _, hin⟩ => ((inSubtree_iff_range P u₀ _).mp hin).2
  have cx : LeafScanCtx h w base lvl0 u₀ scheme g S xk s₀ :=
    ⟨hU, hctx, hfr, hsd₀, htab₀, hch₀, hlvl0_1, hlvl0_d, hload, hxk_inj, hxk_img, hxk_mono, hlen,
      (hlen.trans_lt (canonical_workMax_lt_two_pow_ptrBits h)).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (canonical_ptrBits_bounds h hU).2),
      ((Nat.le_add_right _ _).trans hds).trans hsa, hrng⟩
  have hzero (u : ℕ) : ((pass1LeafPlaced g xk u).filter fun i => i.val < 0).card = 0 := by
    rw [Finset.filter_eq_empty_iff.mpr fun _ _ => Nat.not_lt_zero _, Finset.card_empty]
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate_sum (w := w) (s := s₀) (d := env)
    (n := len) (a₀ := ((0, 0), (0, 0))) (S := Ops.queryModSet h w base)
    (body := pass1LeafScanStepProg) (safe := Pass1LeafScanStepPre)
    (Q := fun _ s' => Pass1LeafScanPost h w base lvl0 u₀ scheme g xk oldCode highVal s₀ s')
    (fun k => (294 + pass1EdgeCost P P.depth) +
      if k ∈ T.image Fin.val then 278 * P.nFloor P.depth else 0)
    (Pass1LeafInv h w base lvl0 u₀.val scheme g xk oldCode highVal s₀)
    ⟨rfl, rfl, hwf₀, fiberCursorInv_zero _ _, (pass1ExtCount_zero _ _ _).symm, hrow₀,
      fun _ _ hc => absurd (hc.symm.trans (hzero _)) (Nat.ne_of_gt (P.nLow_pos le_rfl)),
      fun _ _ _ => ⟨fun i _ => hbuf₀ i, fun hp => (Nat.lt_irrefl 0 (hp.trans_eq (hzero _))).elim⟩,
      fun i _ => (hbuf₀ i).trans (ite_eq_right (Nat.not_lt_zero _)).symm, fun _ _ _ _ _ => rfl⟩
    (fun k hk ⟨⟨k', _⟩, ⟨_, _⟩⟩ _ ⟨hk_eq, hinv⟩ hmod => by
      subst hk_eq
      exact leaf_scan_step cx hk hinv hmod)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨_, hinv⟩ hmod => ⟨hinv.frontier_eq, hinv.wf,
      ready_of_scratch_stream_mod hsd₀ ((Nat.le_add_right _ _).trans (canonical_forest_frontier
        hfr)) hmod (leaf_outside_below_alt hctx hlvl0_d u₀ hinv.outside_eq),
      fun r hr => hinv.leaf_done r hr ((congrArg Finset.card (Finset.filter_true_of_mem
        fun i _ => i.isLt)).trans (leaf_fiber_stats hload hxk_inj hxk_img hr).1),
      hinv.wait_row, fun i hi => (hinv.ov_items i hi).trans (ite_eq_left i.isLt), hinv.outside_eq⟩)
  refine ⟨hsafe, ?_⟩
  dsimp only [pass1LeafScanLoopProg, pass1LeafScanRawProg]
  refine Memory.FramedTriple.mono (c := ∑ k ∈ Finset.range len, (294 + pass1EdgeCost P P.depth +
      if k ∈ T.image Fin.val then 278 * P.nFloor P.depth else 0)) ?_ ?_ (fun _ _ => id)
  · exact hloop.call (c₂ := 0) subset_rfl fun _ _ hp _ => Memory.FramedTriple.pure (a := ()) hp
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm len, Nat.mul_left_comm _ 278]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left 278 (Nat.mul_le_mul_right _ ?_)) _
    refine ((Finset.card_le_card (t := T.image Fin.val)
      fun _ hx => (Finset.mem_filter.mp hx).2).trans (Finset.card_image_le (s := T))).trans ?_
    refine (Finset.card_le_card_of_injOn (s := T) (t := Finset.range _) (fun i => fLeaf i - b)
      (fun i _ => Finset.mem_range.mpr (Nat.sub_lt_left_of_lt_add (hrng i).1 (hrng i).2))
      fun i₁ h₁ i₂ h₂ heq => ?_).trans_eq (Finset.card_range _)
    have hf : fLeaf i₁ = fLeaf i₂ := (Nat.add_sub_of_le (hrng i₁).1).symm.trans
      ((congrArg (b + ·) heq).trans (Nat.add_sub_of_le (hrng i₂).1))
    have hr₂ := (Finset.mem_filter.mp h₂).2
    rw [← hf] at hr₂
    exact (Finset.orderedRank_strictMonoOn (F (fLeaf i₁))).injOn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm⟩)
      (Nat.succ.inj ((Finset.mem_filter.mp h₁).2.trans hr₂.symm))

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
