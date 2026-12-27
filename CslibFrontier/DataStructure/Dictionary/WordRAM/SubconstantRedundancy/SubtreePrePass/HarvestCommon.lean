/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Query
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Unified Subtree Harvest: Shared Contracts, Framing, and Step-Up Emitter

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the `TreeMemRep`-free contracts, `CoreRegion` framing helpers,
reusable loop-prefix invariant, and upward coordinate step-and-emit primitive
(`stepUpAndEmitGenProg`, 26 words, `RealizesBounded .exact`, `work = 0`) shared by
`SubtreePrePass.Harvest` (root and inner levels) and leaf-level harvesting.

## Main definitions

* `SubtreePrePass.NodeStoreSem`, `SubtreePrePass.HarvestItemBounds`,
  `SubtreePrePass.HarvestedRecOk`: per-node domain/query semantics (against an external
  `SeedAssignment`), canonical item-buffer ordering bounds, and per-record value,
  `CanonicalActiveCode`, level-range, and guarded low-value-bit invariant.
* `SubtreePrePass.ItemWindowFrame`, `SubtreePrePass.harvestFootprint`: bitstream-slice agreement
  outside an item-buffer window and the non-resizing `CoreRegion` footprint (`.scratch`, `.items`,
  and `valBits ⊆ .valStore`).
* `SubtreePrePass.HarvestStagePost`, `SubtreePrePass.HarvestRecsInv`: shared stage postcondition
  and reusable loop-prefix invariant (parameterized by `recMem`).
* `SubtreePrePass.StepUpEmitArgs`, `SubtreePrePass.encStepUpEmitArgs`,
  `SubtreePrePass.stepUpEmitCost`, `SubtreePrePass.stepUpAndEmitGenProg`,
  `SubtreePrePass.StepUpEmitPre`: 26-word upward coordinate step-and-emit primitive.

## Main results

* `NodeStoreSem.exists_of_mem_dom`, `NodeStoreSem.slot_key_succ_iff`,
  `NodeStoreSem.node_key_end_iff`, `harvest_nodeAt_of_inSubtree`, `harvest_inSubtree_of_rel`,
  `harvest_nodeAt_range`: domain-witness, slot-prefix induction, and subtree-routing helpers.
* `harvest_eleven_le_w`, `canonical_harvestItemBounds`, `harvest_decodeSlotOff_root_eq`,
  `harvest_decodeSlotOff_inner_eq`, `HarvestedRecOk.mono_active`,
  `HarvestedRecOk.congr_below_leaf`: width/layout bounds, canonical root/inner slot-offset
  decoding, and below-leaf record transport.
* `ItemWindowFrame.to_agreesStatic`, `ItemWindowFrame.snoc_emit`,
  `coreModifies_of_scratch_stream_bits`, `ItemWindowFrame.to_coreModifies`,
  `harvestFootprint_preserves_pool`, `harvestFootprint_preserves_rootSubtree`,
  `harvestFootprint_preserves_pot`, `rootSubtree_focus_at`: `CoreRegion` lifting (leaving `.clmul`,
  `.guard`, `.bridgeSeed`, and `.altSeeds` intact), preservation of `SharedRootPoolRep` (arbitrary
  `cnts` on `[0, 2 * P.numNodes 1)`), `RootSubtreeRep`, and `rootForestPot`, and the
  `RootSubtreeRep.focus` extractor.
* `harvest_del_branch`, `harvest_readSubtreeRangeCap_canonical`, `HarvestRecsInv.empty_init`,
  `HarvestRecsInv.map_pred`, `HarvestRecsInv.skip_del`, `HarvestRecsInv.res_le_cap`,
  `HarvestRecsInv.res_lt_cap`, `HarvestRecsInv.snoc_stage`, `HarvestRecsInv.to_stagePost`: shared
  loop-prefix and deletion-branch helpers.
* `realizesBounded_stepUpAndEmit`, `stepUpAndEmit_canonical_spec`: `RealizesBounded .exact`
  (`work = 0`) and canonical `Memory.FramedTriple` for `stepUpAndEmitGenProg`.

## Implementation notes

* `stepUpAndEmit_canonical_spec` reads live primary-bank seeds (`useAlt = 0`) via
  `SeedsAndDescReady` and pins `a.emit.lvl0 ≤ a.level` in `StepUpEmitPre`.
* `NodeStoreSem` keeps `seeds` independent of `TreeState.seeds` and imposes no lower bound on
  subtree cardinality, supporting relaxed-size level-1 roots during global rehash.
* Section 5 records an unconditional closed `private example` from
  `SubtreeHarvest.exists_canonical_desc_witness` and `ClmulTabProg.initClmulTabGenProg_framedTriple`
  exercising `stepUpAndEmit_canonical_spec`, `ItemWindowFrame.snoc_emit`,
  `ItemWindowFrame.to_agreesStatic`, `ItemWindowFrame.to_coreModifies`,
  `harvestFootprint_preserves_pot`, and `realizesBounded_stepUpAndEmit`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc Layout Ops RootPool
open RootStorage SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace ValPerm
open Cslib.DataStructure.StateTransitionSpec (clientResult_pure clientState_pure)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

/-! ## Section 1: Shared Node Semantics, Record Contracts, and Workspace Bounds -/

/-- Semantic agreement of node `(j, v)`'s active-ID domain and query map with keys of `S_dom`
routed to `v` under `seeds` at storage level `sl x = j`. -/
structure NodeStoreSem {P : TreeSchedule} (seeds : P.SeedAssignment)
    (S_dom : Finset (Fin P.paddedUniv)) (sl : Fin P.paddedUniv → ℕ)
    (valOf : Fin P.paddedUniv → Fin P.valBound) {j : ℕ} (h1j : 1 ≤ j) (hjd : j ≤ P.depth)
    (v : Fin (P.numNodes j)) (dom : Finset (Fin (2 ^ P.idBits j)))
    (qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)) : Prop where
  /-- Active IDs equal the level-`j` IDs of keys active at `v` with `sl x = j`. -/
  dom_eq : dom = ((seeds.activeAt S_dom j hjd v).filter (sl · = j)).image (seeds.idAt j h1j hjd)
  /-- Querying a stored key's level-`j` ID yields its level-`j` quotient and value. -/
  query_eq : ∀ x ∈ seeds.activeAt S_dom j hjd v, sl x = j →
    qry (seeds.idAt j h1j hjd x) = some (seeds.quotAt j h1j hjd x, valOf x)

/-- A key routed to `v` in `P.InSubtree ℓ₀ u₀ j v` also routes to `u₀` at level `ℓ₀`. -/
theorem harvest_nodeAt_of_inSubtree {P : TreeSchedule} {seeds : P.SeedAssignment} {ℓ₀ j : ℕ}
    (h0j : ℓ₀ ≤ j) (hjd : j ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)} {v : Fin (P.numNodes j)}
    (hin : P.InSubtree ℓ₀ u₀ j v) {x : Fin P.paddedUniv} (hx : seeds.nodeAt j hjd x = v) :
    seeds.nodeAt ℓ₀ (h0j.trans hjd) x = u₀ := by
  obtain ⟨_, ha⟩ := hin
  rw [← seeds.ancestorAt_nodeAt h0j hjd x, hx, ha]

/-- Every relative index `rel < subtreeCount P ℓ₀ j` gives a descendant node of `(ℓ₀, u₀)`. -/
theorem harvest_inSubtree_of_rel {P : TreeSchedule} {ℓ₀ j rel : ℕ} (h0j : ℓ₀ ≤ j)
    (u₀ : Fin (P.numNodes ℓ₀)) (hrel : rel < subtreeCount P ℓ₀ j) :
    ∃ hv : subtreeBase P ℓ₀ u₀.val j + rel < P.numNodes j,
      P.InSubtree ℓ₀ u₀ j ⟨subtreeBase P ℓ₀ u₀.val j + rel, hv⟩ :=
  let hv := (Nat.add_lt_add_left hrel _).trans_le (subtreeBase_add_count_le P h0j u₀)
  ⟨hv, (inSubtree_iff_range P u₀ ⟨_, hv⟩).mpr
    ⟨h0j, Nat.le_add_right _ _, Nat.add_lt_add_left hrel _⟩⟩

/-- A key routed to `u₀` at `ℓ₀` lands in `[subtreeBase, subtreeBase + subtreeCount)` at `j`. -/
theorem harvest_nodeAt_range {P : TreeSchedule} {seeds : P.SeedAssignment} {ℓ₀ j : ℕ}
    (h0j : ℓ₀ ≤ j) (hjd : j ≤ P.depth) {u₀ : Fin (P.numNodes ℓ₀)} {x : Fin P.paddedUniv}
    (hx : seeds.nodeAt ℓ₀ (h0j.trans hjd) x = u₀) :
    subtreeBase P ℓ₀ u₀.val j ≤ (seeds.nodeAt j hjd x).val ∧
      (seeds.nodeAt j hjd x).val < subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j :=
  ((inSubtree_iff_range P u₀ _).mp ⟨h0j, (seeds.ancestorAt_nodeAt h0j hjd x).trans hx⟩).2

section NodeSem
variable {P : TreeSchedule} {seeds : P.SeedAssignment} {S_dom delSet : Finset (Fin P.paddedUniv)}
  {sl : Fin P.paddedUniv → ℕ} {valOf : Fin P.paddedUniv → Fin P.valBound} {j : ℕ} {h1j : 1 ≤ j}
  {hjd : j ≤ P.depth} {v : Fin (P.numNodes j)} {dom : Finset (Fin (2 ^ P.idBits j))}
  {qry : Fin (2 ^ P.idBits j) → Option (Fin (P.quotUniv j) × Fin P.valBound)}

/-- Under `NodeStoreSem`, `seeds.idAt j` is injective on keys active at `v` with `sl x = j`. -/
private theorem NodeStoreSem.eq_of_id_eq
    (hsem : NodeStoreSem seeds S_dom sl valOf h1j hjd v dom qry)
    {x y : Fin P.paddedUniv} (hx : x ∈ seeds.activeAt S_dom j hjd v) (hsx : sl x = j)
    (hy : y ∈ seeds.activeAt S_dom j hjd v) (hsy : sl y = j)
    (hid : seeds.idAt j h1j hjd x = seeds.idAt j h1j hjd y) : x = y := by
  have hqx := hsem.query_eq x hx hsx
  rw [hid, hsem.query_eq y hy hsy] at hqx
  refine (seeds.levelCoordEquiv j h1j hjd).injective
    (TreeSchedule.LevelCoord.ext ?_ hid (Prod.mk.inj (Option.some.inj hqx)).1.symm)
  rw [seeds.levelCoordEquiv_node h1j hjd x, seeds.levelCoordEquiv_node h1j hjd y,
    (mem_activeAt_iff.mp hx).2, (mem_activeAt_iff.mp hy).2]

/-- Every active ID `k ∈ dom` comes from a key active at `v` with `sl x = j`. -/
theorem NodeStoreSem.exists_of_mem_dom (hsem : NodeStoreSem seeds S_dom sl valOf h1j hjd v dom qry)
    {k : Fin (2 ^ P.idBits j)} (hk : k ∈ dom) :
    ∃ x ∈ seeds.activeAt S_dom j hjd v, sl x = j ∧ seeds.idAt j h1j hjd x = k := by
  obtain ⟨x, hxf, hxk⟩ := Finset.mem_image.mp (hsem.dom_eq ▸ hk)
  obtain ⟨hxa, hxs⟩ := Finset.mem_filter.mp hxf
  exact ⟨x, hxa, hxs, hxk⟩

/-- One-slot step for a `prev ∨ in-node-prefix` key predicate when slot `k` holds `x`'s ID. -/
theorem NodeStoreSem.slot_key_succ_iff (hsem : NodeStoreSem seeds S_dom sl valOf h1j hjd v dom qry)
    {prev : Fin P.paddedUniv → Prop} {atSlot : ℕ → Fin (2 ^ P.idBits j) → Prop} {k : ℕ}
    {x : Fin P.paddedUniv} (hxa : x ∈ seeds.activeAt S_dom j hjd v) (hxs : sl x = j)
    (hat : ∀ idK, atSlot k idK ↔ idK = seeds.idAt j h1j hjd x) (y : Fin P.paddedUniv) :
    (prev y ∨ (y ∈ seeds.activeAt S_dom j hjd v ∧ sl y = j ∧ y ∉ delSet ∧
      ∃ i < k + 1, atSlot i (seeds.idAt j h1j hjd y))) ↔
    (y = x ∧ x ∉ delSet) ∨ (prev y ∨ (y ∈ seeds.activeAt S_dom j hjd v ∧ sl y = j ∧ y ∉ delSet ∧
      ∃ i < k, atSlot i (seeds.idAt j h1j hjd y))) :=
  ⟨fun h => h.elim (fun hp => Or.inr (Or.inl hp)) fun ⟨hya, hys, hyd, i, hi, hsi⟩ =>
    (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
      (fun hlt => Or.inr (Or.inr ⟨hya, hys, hyd, i, hlt, hsi⟩)) fun he => by
        subst he
        have hyx := hsem.eq_of_id_eq hya hys hxa hxs ((hat _).mp hsi)
        exact Or.inl ⟨hyx, hyx ▸ hyd⟩,
   fun h => h.elim (fun ⟨he, hxd⟩ => he ▸ Or.inr ⟨hxa, hxs, hxd, k, Nat.lt_succ_self k,
      (hat _).mpr rfl⟩) fun h' => h'.elim Or.inl fun ⟨hya, hys, hyd, i, hi, hsi⟩ =>
      Or.inr ⟨hya, hys, hyd, i, Nat.lt_succ_of_lt hi, hsi⟩⟩

/-- Close a finished node's slot prefix into the next node-index prefix `baseU + (rel + 1)`. -/
theorem NodeStoreSem.node_key_end_iff (hsem : NodeStoreSem seeds S_dom sl valOf h1j hjd v dom qry)
    {ℓ₀ rel cap : ℕ} (h0j : ℓ₀ ≤ j) {u₀ : Fin (P.numNodes ℓ₀)}
    (hin : P.InSubtree ℓ₀ u₀ j v) (hv_eq : v.val = subtreeBase P ℓ₀ u₀.val j + rel)
    {atSlot : ℕ → Fin (2 ^ P.idBits j) → Prop}
    (hcov : ∀ idK ∈ dom, ∃ i < cap, atSlot i idK) (y : Fin P.paddedUniv) :
    ((y ∈ seeds.activeAt S_dom ℓ₀ (h0j.trans hjd) u₀ ∧ sl y = j ∧ y ∉ delSet ∧
        (seeds.nodeAt j hjd y).val < subtreeBase P ℓ₀ u₀.val j + rel) ∨
      (y ∈ seeds.activeAt S_dom j hjd v ∧ sl y = j ∧ y ∉ delSet ∧
        ∃ i < cap, atSlot i (seeds.idAt j h1j hjd y))) ↔
    (y ∈ seeds.activeAt S_dom ℓ₀ (h0j.trans hjd) u₀ ∧ sl y = j ∧ y ∉ delSet ∧
      (seeds.nodeAt j hjd y).val < subtreeBase P ℓ₀ u₀.val j + (rel + 1)) :=
  ⟨fun h => h.elim (fun ⟨ha, hs, hd, hn⟩ => ⟨ha, hs, hd, by omega⟩) fun ⟨hav, hs, hd, _⟩ => by
    obtain ⟨hS, hny⟩ := mem_activeAt_iff.mp hav
    refine ⟨mem_activeAt_iff.mpr ⟨hS, harvest_nodeAt_of_inSubtree h0j hjd hin hny⟩, hs, hd, ?_⟩
    rw [hny, hv_eq, ← Nat.add_assoc]
    exact Nat.lt_succ_self _,
   fun ⟨ha, hs, hd, hn⟩ =>
    (Nat.lt_succ_iff_lt_or_eq.mp (by omega : (seeds.nodeAt j hjd y).val < v.val + 1)).elim
      (fun hlt => Or.inl ⟨ha, hs, hd, hv_eq ▸ hlt⟩) fun heq =>
        have hav := mem_activeAt_iff.mpr ⟨(mem_activeAt_iff.mp ha).1, Fin.ext heq⟩
        Or.inr ⟨hav, hs, hd, hcov _
          (hsem.dom_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hav, hs⟩))⟩⟩
end NodeSem

/-- Dispatch `checkDelMatchProg` followed by `if isDel = 1 then pure skip else cont`. -/
theorem harvest_del_branch {α : Type} {w c : ℕ} {S : Set ℕ} {t : Memory.State}
    {dm : DelMatchArgs} {skip : α} {cont : Memory.Prog α} {P Pre : Prop}
    {Q : α → Memory.State → Prop}
    (hdi : (dm.opMode = 2 ∧ dm.node = dm.delNode ∧ dm.idVal = dm.delId) ↔ P)
    (hemit : ¬ P → Pre ∧ Memory.FramedTriple w t cont c S Q) (hskip : P → Q skip t) :
    ((if dm.opMode = 2 ∧ dm.node = dm.delNode ∧ dm.idVal = dm.delId then (1 : ℕ) else 0) ≠ 1 →
      Pre) ∧
    Memory.FramedTriple w t
      (checkDelMatchProg dm >>= fun isDel => if isDel = 1 then pure skip else cont) c S Q := by
  rw [checkDelMatchProg_eq_pure, pure_bind]
  by_cases hP : P
  · rw [ite_eq_left (hdi.mpr hP), ite_eq_left (rfl : (1 : ℕ) = 1)]
    exact ⟨fun hn => absurd rfl hn, .pure (hskip hP)⟩
  · obtain ⟨hp, hft⟩ := hemit hP
    rw [ite_eq_right (fun hm => hP (hdi.mp hm)), ite_eq_right Nat.zero_ne_one]
    exact ⟨fun _ => hp, hft⟩

section Regime
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Across `ValidRegime`, `U ≤ 2 ^ w` forces `11 ≤ w`. -/
theorem harvest_eleven_le_w (h : ValidRegime U V n R p_min q_min p_max q_max) {w : ℕ}
    (hU : U ≤ 2 ^ w) : 11 ≤ w := by
  have hp := h.mul_param_le_log (c := 3) (by decide)
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hL : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr (by omega)
  omega

/-- Bundled canonical ordering bounds around `canonicalItemBuf h w base`. -/
structure HarvestItemBounds (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) : Prop where
  /-- Alternate-seed region precedes `workTmpHdrOffOf P`. -/
  alt_le_wth : altSeedRegionOffOf (canonicalSchedule h) ≤ workTmpHdrOffOf (canonicalSchedule h)
  /-- Staged-header workspace precedes `workSubtreeItemsOffOf P`. -/
  wth_le_items : workTmpHdrOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  /-- Full path-descriptor stack precedes `workSubtreeItemsOffOf P`. -/
  path_le_items : workPathOffOf (canonicalSchedule h) +
    ((canonicalSchedule h).depth + 1) * (4 * descFieldBits (canonicalSchedule h)) ≤
    workSubtreeItemsOffOf (canonicalSchedule h)
  /-- `itemSlotBitOff` is monotone in the record index. -/
  slot_mono : ∀ {a b : ℕ}, a ≤ b →
    itemSlotBitOff (canonicalItemBuf h w base) a ≤ itemSlotBitOff (canonicalItemBuf h w base) b
  /-- Each 6-field tuple ends at or before the next record's start. -/
  done_le_succ : ∀ i : ℕ, itemDoneBitOff (canonicalItemBuf h w base) i ≤
    itemSlotBitOff (canonicalItemBuf h w base) (i + 1)
  /-- Every in-capacity record boundary lies at or before `workBucketCntOffOf P`. -/
  slot_le_bucket : ∀ {e : ℕ}, e ≤ workMaxSubtreeItems (canonicalSchedule h) →
    itemSlotBitOff (canonicalItemBuf h w base) e ≤ workBucketCntOffOf (canonicalSchedule h)
  /-- `workBucketCntOffOf P` precedes `forestBitOffOf P`. -/
  bucket_le_forest : workBucketCntOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h)

/-- Establish `HarvestItemBounds h w base` unconditionally from `ValidRegime`. -/
theorem canonical_harvestItemBounds (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) : HarvestItemBounds h w base :=
  let r := canonical_region_order h
  let wo := canonical_prePassWorkOrder h
  let hp := wo.path_radix.trans wo.radix_items
  ⟨r.alt_w.trans (r.w_m.trans (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le)))),
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hp), hp,
    fun hab => Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _,
    fun i => by
      dsimp only [itemDoneBitOff, itemSlotBitOff, canonicalItemBuf]
      rw [Nat.add_mul, Nat.one_mul]
      omega,
    fun he => (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _).trans wo.items_bucket,
    wo.bucket_ext.trans ((Nat.le_add_right _ _).trans wo.ext_forest)⟩

/-- Per-record invariant for an item harvested from `(ℓ₀, u₀)` at level in `[lo, hi)`, with
`low_eq` guarded by `chk`. -/
structure HarvestedRecOk (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ rootU1 u₀ count1 lo hi : ℕ) (chk : Prop)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) (r : EmittedRec (canonicalSchedule h)) : Prop where
  /-- Recorded value matches `valOf r.key`. -/
  val_eq : r.val = valOf r.key
  /-- Slot code is an active non-external canonical code with root-slot bound `count1`. -/
  active : CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
    ℓ₀ count1 0 r.code
  /-- Decoded slot-code level falls in `[lo, hi)`. -/
  lvl_range : lo ≤ slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) r.code ∧
    slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) r.code < hi
  /-- Under `chk`, the `valLowBitsOf h`-bit prefix at `decodeSlotOff` holds `r.val % 2 ^ lv`. -/
  low_eq : chk → readBitsAt (canonicalTreeLayout h w base).mm.streamBase
    (decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem r.code)
    (valLowBitsOf h) w mem = r.val.val % 2 ^ valLowBitsOf h

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- Widen the `count1` and `extLen` bounds of a harvested record's `CanonicalActiveCode`. -/
theorem HarvestedRecOk.mono_active {w base ℓ₀ rootU1 u₀ count1 count1' lo hi : ℕ} {chk : Prop}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {mem : ℕ → ℕ} {r : EmittedRec (canonicalSchedule h)}
    (hok : HarvestedRecOk h w base ℓ₀ rootU1 u₀ count1 lo hi chk valOf mem r)
    (hc : count1 ≤ count1') (extLen : ℕ) :
    CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
      ℓ₀ count1' extLen r.code :=
  hok.active.elim (fun ⟨h1, s, hs, he⟩ => Or.inl ⟨h1, s, hs.trans_le hc, he⟩) fun h' =>
    Or.inr (h'.imp id fun h'' => h''.imp id fun ⟨_, _, hi, _⟩ => absurd hi (Nat.not_lt_zero _))

/-- Evaluate canonical `decodeSlotOff` on a level-1 root slot code `(1, 0, sl)`. -/
theorem harvest_decodeSlotOff_root_eq {w base rootU1 u₀ sl : ℕ} (mem : ℕ → ℕ)
    (hsl : sl < 2 ^ ((canonicalSchedule h).idBits 1 / 4)) :
    decodeSlotOff (mkCanonicalSlotDecodeCfg h w base 1 rootU1 u₀) mem
        (packSlotCode ((canonicalSchedule h).idBits 1 / 4) 1 0 sl) =
      decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w base).fe) rootU1 sl mem := by
  obtain ⟨hs, _, hℓ⟩ := slotCode_packSlotCode (ℓ := 1) (Nat.two_pow_pos _) hsl
  dsimp only [decodeSlotOff, mkCanonicalSlotDecodeCfg]
  rw [hℓ, hs, ite_eq_left (Nat.le_refl 1)]

/-- Evaluate canonical `decodeSlotOff` on an inner-level slot code `(ℓ, rel, sl)` (`2 ≤ ℓ < depth`).
-/
theorem harvest_decodeSlotOff_inner_eq {w base ℓ₀ rootU1 u₀ ℓ rel sl : ℕ} {mem : ℕ → ℕ}
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap mem)
    (h2 : 2 ≤ ℓ) (hℓd : ℓ < (canonicalSchedule h).depth)
    (hrel : rel < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hsl : sl < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4)) :
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ
      (subtreeBase (canonicalSchedule h) ℓ₀ u₀ ℓ + rel)
    decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem
        (packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ rel sl) =
      ie.payloadBitOff + sl * (ie.quotBits + ie.valBits) + ie.quotBits := by
  obtain ⟨hs, hr, hℓ⟩ := slotCode_packSlotCode (ℓ := ℓ) hrel hsl
  let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
  have hdℓ : readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem =
      mkCanonicalLevelDesc (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
        (canonicalSchedule h).cap ℓ := hdesc ℓ hℓd.le
  change decodeSlotOff dec mem _ = _
  dsimp only [decodeSlotOff]
  rw [show dec.shiftBits = (canonicalSchedule h).idBits ℓ₀ / 4 from rfl,
    show dec.depth = (canonicalSchedule h).depth from rfl, hℓ, hr, hs,
    ite_eq_right (by omega : ¬ ℓ ≤ 1), ite_eq_left hℓd, hdℓ]
  simp only [mkCanonicalLevelDesc, ite_eq_left (Nat.one_le_of_lt h2), Nat.shiftLeft_eq]
  rfl

/-- Transport canonical `RootPoolRep` across writes preserving `[rootPoolOff, payloadBaseOffOf h)`.
-/
private theorem harvest_rootPoolRep_congr_below {w base : ℕ} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ}
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals mem)
    (hbelow : ∀ off wd, rootPoolOff (canonicalTreeLayout h w base).fe ≤ off →
      off + wd ≤ payloadBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals mem' := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨_, _, htail, _⟩ :=
    hrep.root_bounds 0 (lt_rootPoolEnv_numRoots (fe := fe) ((canonicalSchedule h).numNodes_pos 1))
  have hdf := poolDirFields_rootPoolEnv (fe := fe) (by
    change _ < 2 * fe.slabSize at htail
    omega)
  have hvp : rootPoolValOff fe + fe.poolCap * fe.valBits = payloadBaseOffOf h :=
    rootPoolVal_add_eq h
  refine hrep.congr (fun idx hidx => hbelow _ _ (Nat.le_add_right _ _) ?_)
    (fun p hp => hbelow _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) ?_)
  · exact ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (mul_add_le_of_lt (s := fe.ptrBits) (hidx.trans_eq hdf)) _)).trans
      ((Nat.le_add_right _ _).trans_eq hvp)
  · exact ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
      (mul_add_le_of_lt (s := fe.valBits) hp) _)).trans_eq hvp

/-- Transport `HarvestedRecOk` for a non-leaf record (`hi ≤ P.depth`) across writes preserving the
`LevelDesc` table and `[rootPoolOff, leafSlotsBaseOffOf h)`. -/
theorem HarvestedRecOk.congr_below_leaf {w base ℓ₀ rootU1 u₀ count1 lo hi : ℕ} {chk : Prop}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {mem mem' : ℕ → ℕ} {r : EmittedRec (canonicalSchedule h)}
    (hok : HarvestedRecOk h w base ℓ₀ rootU1 u₀ count1 lo hi chk valOf mem r)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes ℓ₀) (hhi : hi ≤ (canonicalSchedule h).depth)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap mem)
    (hpool : ℓ₀ = 1 → 0 < count1 → V ≤ 2 ^ w ∧ rootU1 < (canonicalSchedule h).numNodes 1 ∧
      ∃ cnts vals, count1 ≤ cnts rootU1 ∧
        RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals mem)
    (hdesc_eq : ∀ off, descBaseOffOf (canonicalSchedule h) ≤ off →
      off + descFieldBits (canonicalSchedule h) ≤ descBaseOffOf (canonicalSchedule h) +
        ((canonicalSchedule h).depth + 1) * (24 * descFieldBits (canonicalSchedule h)) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off
        (descFieldBits (canonicalSchedule h)) w mem' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off
        (descFieldBits (canonicalSchedule h)) w mem)
    (hbelow : ∀ off wd, rootPoolOff (canonicalTreeLayout h w base).fe ≤ off →
      off + wd ≤ leafSlotsBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem) :
    HarvestedRecOk h w base ℓ₀ rootU1 u₀ count1 lo hi chk valOf mem' r := by
  refine ⟨hok.val_eq, hok.active, hok.lvl_range, fun hchk => ?_⟩
  have hps := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hlow := hok.low_eq hchk
  rcases hok.active with ⟨rfl, sl, hsl, he⟩ | ⟨ℓ, rel, sl, h2, h0ℓ, hℓd, hrel, hsl, he⟩ |
      ⟨rel, sl, hrel, hsl, he⟩ | ⟨_, _, hidx, _⟩
  · obtain ⟨hV, hru, cnts, vals, hcnt1, hrep⟩ := hpool rfl (Nat.zero_lt_of_lt hsl)
    have htc := (hrep.root_bounds rootU1
      (lt_rootPoolEnv_numRoots (fe := (canonicalTreeLayout h w base).fe) hru)).1
    have hsq := (hsl.trans_le (hcnt1.trans htc)).trans
      (hps.tableCap_lt 1 le_rfl (canonicalSchedule h).two_le_depth)
    have hrep' := harvest_rootPoolRep_congr_below hrep fun o wd hlo hup =>
      hbelow o wd hlo (hup.trans (canonical_region_order h).pay_sl)
    rwa [he, harvest_decodeSlotOff_root_eq mem' hsq,
      decodePoolSlotOff_lowBits_of_rep hV hrep' hru (hsl.trans_le hcnt1),
      ← decodePoolSlotOff_lowBits_of_rep hV hrep hru (hsl.trans_le hcnt1),
      ← harvest_decodeSlotOff_root_eq mem hsq, ← he]
  · have hrq := hrel.trans (hps.subtreeCount_lt ℓ h0ℓ hℓd.le)
    have hsq := hsl.trans (hps.tableCap_lt ℓ h0ℓ hℓd)
    have hu := (Nat.add_lt_add_left hrel _).trans_le (subtreeBase_add_count_le _ h0ℓ ⟨u₀, hu₀⟩)
    obtain ⟨hlo, hup⟩ := innerSlot_valLow_bounds (w := w)
      (streamBase := (canonicalTreeLayout h w base).mm.streamBase) h h2 hℓd hu hsl
    rwa [he, harvest_decodeSlotOff_inner_eq (hdesc.congr hdesc_eq) h2 hℓd hrq hsq,
      hbelow _ _ (((Nat.le_add_right _ _).trans (valStore_subregion_le h).1).trans hlo) hup,
      ← harvest_decodeSlotOff_inner_eq hdesc h2 hℓd hrq hsq, ← he]
  · obtain ⟨_, _, hℓ⟩ := slotCode_packSlotCode (ℓ := (canonicalSchedule h).depth)
      (hrel.trans (hps.subtreeCount_lt _ hℓ₀ le_rfl)) (hsl.trans hps.leafN_lt)
    have hlt := hok.lvl_range.2
    rw [he, hℓ] at hlt
    omega
  · exact absurd hidx (Nat.not_lt_zero _)

/-! ## Section 2: Frames, `CoreRegion` Footprint, and `RootSubtreeRep` Helpers -/

/-- Bitstream-slice agreement outside `[itemSlotBitOff buf e₀, itemSlotBitOff buf e₁)`. -/
@[expose] def ItemWindowFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base e₀ e₁ : ℕ) (mem₀ mem : ℕ → ℕ) : Prop :=
  let buf := canonicalItemBuf h w base
  ∀ off wd, (off + wd ≤ itemSlotBitOff buf e₀ ∨ itemSlotBitOff buf e₁ ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀

/-- An `ItemWindowFrame` with frontier equality and `Memory.WellFormed` gives `AgreesStaticWith`. -/
theorem ItemWindowFrame.to_agreesStatic {w base e₀ e₁ : ℕ} {s₀ s' : Memory.State}
    (hwin : ItemWindowFrame h w base e₀ e₁ s₀.mem s'.mem)
    (hfeq : s'.frontier = s₀.frontier) (hwf : Memory.WellFormed w s') :
    AgreesStaticWith h w base s₀ s' :=
  let r := canonical_region_order h
  have hwth : workTmpHdrOffOf (canonicalSchedule h) ≤
      itemSlotBitOff (canonicalItemBuf h w base) e₀ :=
    (canonical_harvestItemBounds h w base).wth_le_items.trans (Nat.le_add_right _ _)
  have hw := r.w_m.trans (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le)))
  ⟨hfeq, hwf, fun o wd hhi => hwin o wd (Or.inl (hhi.trans (hw.trans hwth))),
    fun o wd _ hhi => hwin o wd (Or.inl (hhi.trans hwth))⟩

/-- Extend `ItemWindowFrame` from `[e₀, e)` to `[e₀, e + 1)` across one item-tuple write at `e`. -/
theorem ItemWindowFrame.snoc_emit {w base e₀ e : ℕ} {m₀ m m' : ℕ → ℕ}
    (hwin : ItemWindowFrame h w base e₀ e m₀ m) (hle : e₀ ≤ e)
    (hout : ∀ off wd, (off + wd ≤ itemSlotBitOff (canonicalItemBuf h w base) e ∨
        itemDoneBitOff (canonicalItemBuf h w base) e ≤ off) →
      readBitsAt (canonicalItemBuf h w base).streamBase off wd w m' =
        readBitsAt (canonicalItemBuf h w base).streamBase off wd w m) :
    ItemWindowFrame h w base e₀ (e + 1) m₀ m' := fun o wd hd =>
  let hib := canonical_harvestItemBounds h w base
  (hout o wd (hd.imp (·.trans (hib.slot_mono hle)) ((hib.done_le_succ e).trans ·))).trans
    (hwin o wd (hd.imp id ((hib.slot_mono (Nat.le_succ e)).trans ·)))

/-- Non-resizing `CoreRegion` footprint covering `.scratch`, `.items`, and `valBits ⊆ .valStore`. -/
@[expose] def harvestFootprint (valBits : Set ℕ) : StoreFootprint CoreRegion where
  bits | .scratch | .items => Set.univ | .valStore => valBits | _ => ∅
  resize := ∅

/-- Lift a scratch-plus-bitstream `Memory.Modifies` bound and single-bit bitstream preservation into
`ModifiesStore ⟨G.bits, ∅⟩` on `coreLayout`, dropping `.clmul` and `.guard`. -/
theorem coreModifies_of_scratch_stream_bits {w fr base tot : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State} (hscr : ∀ j, j ∈ G.bits .scratch)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪
      Set.Ico (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
          packedWords tot 1 w)) s s')
    (hfr : fr ≤ s.frontier)
    (hbits : ∀ o < packedWords tot 1 w * w,
      (∀ (r : CoreRegion) {a b : ℕ}, coreStreamCut h r.toFin.val ≤ a →
        b ≤ coreStreamCut h (r.toFin.val + 1) →
        (∀ j, a ≤ coreStreamCut h r.toFin.val + j →
          coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r) → o + 1 ≤ a ∨ b ≤ o) →
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s'.mem =
      readBitsAt (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
        o 1 w s.mem) :
    ModifiesStore ⟨G.bits, ∅⟩ ((coreLayout h w base).get (ofMemStore w fr s.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  let P := canonicalSchedule h
  let L := coreLayout h w base
  let mMid (a : ℕ) := if base ≤ a ∧ a < base + scratchWords P w then s'.mem a else s.mem a
  have h1 : ModifiesStore ⟨G.bits, ∅⟩
      (L.get (ofMemStore w fr s.mem)) (L.get (ofMemStore w fr mMid)) :=
    L.modifies_get_of_bits G fun k j hj hp hjG => by
      have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hp)
      set p := (L.span k).off + j
      have hlt := Nat.mod_lt p hw
      have hdm : p / w * w + p % w = p := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hnot : ¬ (base ≤ p / w ∧ p / w < base + scratchWords P w) := fun ⟨hlo, hhi⟩ => by
        refine Set.disjoint_left.mp (L.disjoint .scratch k (fun he => hjG (he ▸ hscr j)) rfl) ?_
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
        have hoff : (L.span .scratch).off = base * w := by
          simp only [L, coreLayout, BitLayout.ofPrefix, CoreRegion.toFin, Fin.val_zero,
            List.take_zero, List.sum_nil, Nat.add_zero]
        have hm1 := Nat.mul_le_mul_right w hlo
        have hm2 := mul_add_le_of_lt (s := w) hhi
        rw [Nat.add_mul] at hm2
        change (L.span .scratch).off ≤ p ∧ p < (L.span .scratch).off + scratchWords P w * w
        omega
      have hp_eq : p = (0 + p / w) * w + p % w := by rw [Nat.zero_add, hdm]
      have hfr_p : (0 + p / w) * w + p % w + 1 ≤ fr * w := by omega
      rw [hp_eq, readBits_ofMem_eq_readBitSlice mMid hlt hw hfr_p,
        readBits_ofMem_eq_readBitSlice s.mem hlt hw hfr_p]
      dsimp only [readBitSlice]
      rw [Nat.min_eq_left (by omega : 1 ≤ w - p % w), Nat.sub_self 1, Nat.pow_zero, Nat.sub_self 1,
        Nat.and_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, Nat.xor_zero, Nat.zero_add,
        show mMid (p / w) = s.mem (p / w) from ite_eq_right hnot]
  have hmid : Memory.Modifies (Set.Ico (base + scratchWords P w + clmulWords P w)
      (base + scratchWords P w + clmulWords P w + packedWords tot 1 w)) ⟨mMid, s.frontier⟩ s' :=
    ⟨hmod.1, fun a ha haS => if hsc : base ≤ a ∧ a < base + scratchWords P w
      then (ite_eq_left hsc).symm
      else (hmod.2 a ha fun hu => hu.elim hsc haS).trans (ite_eq_right hsc).symm⟩
  exact h1.trans (coreModifies_of_stream_bits h G hmid hfr fun o ho hout =>
    (hbits o ho hout).trans (readBitsAt_congr_ge fun a ha =>
      (ite_eq_right fun hsc : base ≤ a ∧ a < base + scratchWords P w =>
        Nat.not_le.mpr (hsc.2.trans_le (Nat.le_add_right _ _)) ha).symm))

/-- Lift `ItemWindowFrame` and `Memory.Modifies (queryModSet h w base)` to `harvestFootprint ∅`. -/
theorem ItemWindowFrame.to_coreModifies {w fr base e₀ e₁ : ℕ} {s₀ s' : Memory.State}
    (hwin : ItemWindowFrame h w base e₀ e₁ s₀.mem s'.mem)
    (hmod : Memory.Modifies (queryModSet h w base) s₀ s')
    (hfr : fr ≤ s₀.frontier) (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    ModifiesStore (harvestFootprint ∅) ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) :=
  coreModifies_of_scratch_stream_bits h (harvestFootprint ∅) (fun _ => trivial) hmod hfr
    fun o _ hout => hwin o 1 (hout .items (Nat.le_add_right _ _)
      ((canonical_harvestItemBounds h w base).slot_le_bucket he₁) fun _ _ _ => trivial)

/-- `harvestFootprint valBits` preserves `SharedRootPoolRep` (arbitrary `cnts`) when `valBits` is
disjoint from `rootPoolValSpan h`. -/
theorem harvestFootprint_preserves_pool {w : ℕ} {valBits : Set ℕ} {cnts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {r r' : AddressSpaceStore CoreRegion}
    (hmod : ModifiesStore (harvestFootprint valBits) r r')
    (hdisj : Disjoint (rootPoolValSpan h).bits valBits)
    (hpool : SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r)) :
    SharedRootPoolRep h w cnts vals (r' .rootPoolDir) ((rootPoolValSpan h).get r') := by
  dsimp only [SharedRootPoolRep] at hpool ⊢
  rwa [hmod.toBits_eq (t := .rootPoolDir) (Set.notMem_empty _) Set.notMem_empty,
    BitSpan.get_eq_of_disjoint (rootPoolValSpan h) hmod (Set.notMem_empty _) hdisj]

/-- `harvestFootprint valBits` preserves `rootForestPot` for every `valBits` under `U ≤ 2 ^ w`. -/
theorem harvestFootprint_preserves_pot {w fr base : ℕ} {valBits : Set ℕ} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ fr)
    (hmod : ModifiesStore (harvestFootprint valBits)
      ((coreLayout h w base).get (ofMemStore w fr mem))
      ((coreLayout h w base).get (ofMemStore w fr mem'))) :
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem :=
  rootForestPot_congr h hU hfr (hmod.toBits_eq (Set.notMem_empty _) Set.notMem_empty)
    (hmod.toBits_eq (Set.notMem_empty _) Set.notMem_empty)

section SubtreeVars
variable {w base tc ℓ₀ j : ℕ} {st : (canonicalSchedule h).TreeState} {row : ℕ → ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}

/-- `harvestFootprint valBits` preserves `RootSubtreeRep` of `u₁` whenever `valBits` is disjoint
from every descendant node's `.payload` span in `u₁`. -/
theorem harvestFootprint_preserves_rootSubtree {valBits : Set ℕ} {seedPort : CoreRegion}
    (hsp : seedPort = .seeds ∨ seedPort = .altSeeds) {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {r r' : AddressSpaceStore CoreRegion} (hmod : ModifiesStore (harvestFootprint valBits) r r')
    (hdisj : ∀ (j : ℕ), 2 ≤ j → j ≤ (canonicalSchedule h).depth →
      ∀ (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree 1 u₁ j v →
        Disjoint (nodeSpanWith h seedPort j v.val .payload).bits valBits)
    (hsub : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ tc
      ((rootSubtreeLayoutWith h seedPort hsp u₁).get r) row) :
    RootSubtreeRep (canonicalSchedule h) w scheme st u₁ tc
      ((rootSubtreeLayoutWith h seedPort hsp u₁).get r') row := by
  let P := canonicalSchedule h
  have hnd : ∀ {j}, 2 ≤ j → j ≤ P.depth → ∀ v : Fin (P.numNodes j), P.InSubtree 1 u₁ j v →
      (fun f => (nodeSpanWith h seedPort j v.val f).get r') =
        (fun f => (nodeSpanWith h seedPort j v.val f).get r) :=
    fun {j} h2j hjd v hin => funext fun f =>
      BitSpan.get_eq_of_disjoint _ hmod (Set.notMem_empty _) <| by
        cases f with
        | seed => rcases hsp with rfl | rfl <;> exact Set.disjoint_empty _
        | wait => exact Set.disjoint_empty _
        | nodeMeta | sub3Seed | spillHdr =>
          dsimp only [nodeSpanWith]
          split_ifs <;> exact Set.disjoint_empty _
        | payload =>
          have hp : (nodeSpanWith h seedPort j v.val .payload).port = .valStore := by
            dsimp only [nodeSpanWith]
            split_ifs <;> rfl
          rw [hp]
          exact hdisj j h2j hjd v hin
  have hrt : (fun f => (rootSpanWith h seedPort u₁.val f).get r') =
      (fun f => (rootSpanWith h seedPort u₁.val f).get r) := funext fun f =>
    BitSpan.get_eq_of_disjoint _ hmod (Set.notMem_empty _) <| by
      cases f <;> (rcases hsp with rfl | rfl <;> exact Set.disjoint_empty _)
  refine ⟨?_, fun b => ?_⟩
  · change RootNodeRep P w (st.roots u₁) tc (fun f => (rootSpanWith h seedPort u₁.val f).get r') row
    rw [hrt]
    exact hsub.rootNode
  · let c := P.childNodeEquiv 1 (u₁, b)
    have hlift : ∀ {j} (v : Fin (P.numNodes j)), P.InSubtree 2 c j v → P.InSubtree 1 u₁ j v :=
      fun v ⟨h2j, ha⟩ => ⟨(Nat.le_succ 1).trans h2j, by
        rw [← P.ancestorAt_trans (Nat.le_succ 1) h2j v, ha, P.ancestorAt_le_succ,
          P.parentNode_childNodeEquiv]⟩
    obtain ⟨hinn, hlf⟩ :=
      (SubtreeRep.iff_forall_inSubtree h hsp 2 le_rfl P.two_le_depth c r).mp (hsub.children b)
    exact (SubtreeRep.iff_forall_inSubtree h hsp 2 le_rfl P.two_le_depth c r').mpr
      ⟨fun j h2j hlt v hin => by
        rw [hnd h2j hlt.le v (hlift v hin)]
        exact hinn j h2j hlt v hin,
       fun v hin => by
        rw [hnd P.two_le_depth le_rfl v (hlift v hin)]
        exact hlf v hin⟩

/-- Focus `RootSubtreeRep` at a descendant node `(j, v)` (`2 ≤ j ≤ depth`) of `(ℓ₀, u₀)`. -/
theorem rootSubtree_focus_at (h1₀ : 1 ≤ ℓ₀) {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    (h2j : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v)
    {r : AddressSpaceStore CoreRegion}
    (hsub : RootSubtreeRep (canonicalSchedule h) w scheme st
      ((canonicalSchedule h).ancestorAt h1₀ u₀) tc ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
        ((canonicalSchedule h).ancestorAt h1₀ u₀)).get r) row) :
    SubtreeRep (canonicalSchedule h) w scheme st j h2j hjd v
      ((subtreeLayoutWith h .seeds (Or.inl rfl) j h2j hjd v).get r) := by
  obtain ⟨h0j, ha⟩ := hin
  have hanc : (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2j) v =
      (canonicalSchedule h).ancestorAt h1₀ u₀ := by
    rw [← (canonicalSchedule h).ancestorAt_trans h1₀ h0j v, ha]
  refine ((RootSubtreeRep.focus h (Or.inl rfl) h2j hjd v tc r row).mp ?_).1
  rwa [hanc]
end SubtreeVars

/-! ## Section 3: `HarvestStagePost` and Shared Loop-Prefix Invariant -/

/-- Shared postcondition of a subtree-harvest stage appending `tgt` onto `acc₀`. -/
structure HarvestStagePost (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (rootU1 count1 lo hi : ℕ) (chk : Prop)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (tgt : Finset (Fin (canonicalSchedule h).paddedUniv))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (s₀ : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Primary-bank seed, descriptor, and `clmul`-table invariants are preserved. -/
  ready : SeedsAndDescReady h w base seeds s'.mem
  /-- Emitted suffix witnessing `res`, key/code `Nodup`, `tgt`, `EmitPrefixOk`, `HarvestedRecOk`. -/
  emitted : ∃ recs : List (EmittedRec (canonicalSchedule h)),
    res = acc₀.length + recs.length ∧ (recs.map (·.key)).Nodup ∧ (recs.map (·.code)).Nodup ∧
    (recs.map (·.key)).toFinset = tgt ∧
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s'.mem (acc₀ ++ recs) ∧
    ∀ r ∈ recs, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf s'.mem r

/-- A duplicate-free emitted prefix contained in `tgt` stays within `cap`. -/
private theorem harvest_len_le_cap {P : TreeSchedule} {accLen cap : ℕ} {recs : List (EmittedRec P)}
    {tgt : Finset (Fin P.paddedUniv)} (hnd : (recs.map (·.key)).Nodup)
    (hsub : (recs.map (·.key)).toFinset ⊆ tgt) (hcap : accLen + tgt.card ≤ cap) :
    accLen + recs.length ≤ cap := by
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
  omega

/-- Canonical `readSubtreeRangeCap_spec` under `SeedsAndDescReady` and the full frontier. -/
theorem harvest_readSubtreeRangeCap_canonical {w base ℓ₀ j : ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hsd : SeedsAndDescReady h w base seeds s.mem) (h0j : ℓ₀ ≤ j)
    (hjd : j ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let a : SubtreeRangeArgs :=
      ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, ℓ₀, u₀.val, j⟩
    ReadSubtreeRangeCapPre w a s ∧ Memory.FramedTriple w s (readSubtreeRangeCapProg a) 96 ∅
      fun r t => r = ⟨subtreeBase P ℓ₀ u₀.val j, subtreeCount P ℓ₀ j,
        if 1 ≤ j then P.tableCap j else 0⟩ ∧ t = s :=
  let pf := canonical_preForest_ctx h hU
  readSubtreeRangeCap_spec rfl pf.fb_le_w hsd.descRep pf.desc_le_fbo pf.fit_fbo
    (canonical_forest_frontier hfr) h0j hjd u₀.isLt

/-- Reusable loop-prefix invariant tracking emitted keys via `keyP`, emitted codes via `codeP`, and
`HarvestedRecOk` in `recMem` (`s₀.mem` for root/inner, `t.mem` for leaf). -/
structure HarvestRecsInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ : ℕ) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (rootU1 count1 lo hi : ℕ) (chk : Prop)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₀ : List (EmittedRec (canonicalSchedule h)))
    (keyP : Fin (canonicalSchedule h).paddedUniv → Prop) (codeP : ℕ → Prop)
    (recMem : ℕ → ℕ) (s₀ : Memory.State) (res : ℕ) (t : Memory.State) : Prop where
  /-- Memory frontier matches `s₀.frontier`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Current state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready in `t.mem`. -/
  ready : SeedsAndDescReady h w base seeds t.mem
  /-- Emitted suffix satisfying `keyP`, `codeP`, `EmitPrefixOk`, and `HarvestedRecOk`. -/
  recs_ex : ∃ recs : List (EmittedRec (canonicalSchedule h)),
    res = acc₀.length + recs.length ∧ (recs.map (·.key)).Nodup ∧ (recs.map (·.code)).Nodup ∧
    (∀ x, x ∈ (recs.map (·.key)).toFinset ↔ keyP x) ∧
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ t.mem (acc₀ ++ recs) ∧
    ∀ r ∈ recs, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf recMem r ∧
      codeP r.code

section RecsInv
variable {w base ℓ₀ rootU1 count1 lo hi res res' code : ℕ} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {chk : Prop} {seeds : (canonicalSchedule h).SeedAssignment}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {acc₀ : List (EmittedRec (canonicalSchedule h))}
  {keyP keyP' : Fin (canonicalSchedule h).paddedUniv → Prop} {codeP codeP' : ℕ → Prop}
  {recMem recMem' : ℕ → ℕ} {s₀ t t₁ t' : Memory.State}
  {tgt : Finset (Fin (canonicalSchedule h).paddedUniv)}

/-- Initialize `HarvestRecsInv` at `res = acc₀.length` for an initially empty `keyP`. -/
theorem HarvestRecsInv.empty_init (hwf : Memory.WellFormed w s₀)
    (hsd : SeedsAndDescReady h w base seeds s₀.mem)
    (hpref : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₀.mem acc₀) (hempty : ∀ x, ¬ keyP x) :
    HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      s₀.mem s₀ acc₀.length s₀ :=
  ⟨rfl, hwf, hsd, [], rfl, List.nodup_nil, List.nodup_nil,
    fun x => ⟨by simp only [List.map_nil, List.toFinset_nil, Finset.notMem_empty, false_implies],
      fun hx => absurd hx (hempty x)⟩,
    by simpa only [List.append_nil] using hpref, fun _ hr => nomatch hr⟩

/-- Rewrite `keyP` and weaken `codeP` in `HarvestRecsInv`. -/
theorem HarvestRecsInv.map_pred
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (hk : ∀ x, keyP x ↔ keyP' x) (hc : ∀ c, codeP c → codeP' c) :
    HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP' codeP'
      recMem s₀ res t :=
  let ⟨rs, hl, nk, nc, ki, pr, ok⟩ := hinv.recs_ex
  ⟨hinv.frontier_eq, hinv.wf, hinv.ready, rs, hl, nk, nc, fun x => (ki x).trans (hk x), pr,
    fun r hr => ⟨(ok r hr).1, hc _ (ok r hr).2⟩⟩

/-- Advance `HarvestRecsInv` across a skipped slot whose key satisfies the deletion predicate. -/
theorem HarvestRecsInv.skip_del {x : Fin (canonicalSchedule h).paddedUniv} {D : Prop}
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (hsucc : ∀ y, keyP' y ↔ (y = x ∧ ¬ D) ∨ keyP y) (hD : D)
    (hc : ∀ c, codeP c → codeP' c) :
    HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP' codeP'
      recMem s₀ res t :=
  hinv.map_pred (fun y => ⟨fun h => (hsucc y).mpr (Or.inr h),
    fun h => ((hsucc y).mp h).elim (fun ⟨_, hn⟩ => absurd hD hn) id⟩) hc

/-- Bound `acc₀.length ≤ res ≤ cap` from `keyP ⊆ tgt`. -/
theorem HarvestRecsInv.res_le_cap {cap : ℕ}
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (hsub : ∀ y, keyP y → y ∈ tgt) (hcap : acc₀.length + tgt.card ≤ cap) :
    acc₀.length ≤ res ∧ res ≤ cap :=
  let ⟨_, hl, nk, _, ki, _, _⟩ := hinv.recs_ex
  ⟨hl ▸ Nat.le_add_right _ _, hl ▸ harvest_len_le_cap nk (fun y hy => hsub y ((ki y).mp hy)) hcap⟩

/-- Bound `res < cap` when a fresh `x ∈ tgt` satisfies `¬ keyP x`. -/
theorem HarvestRecsInv.res_lt_cap {cap : ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (hsub : ∀ y, keyP y → y ∈ tgt) (hx : x ∈ tgt) (hfk : ¬ keyP x)
    (hcap : acc₀.length + tgt.card ≤ cap) : res < cap := by
  obtain ⟨rs, hl, nk, _, ki, _, _⟩ := hinv.recs_ex
  have hfr : x ∉ (rs.map (·.key)).toFinset := fun hm => hfk ((ki x).mp hm)
  have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨hx, fun y hy => hsub y ((ki y).mp hy)⟩)
  rw [Finset.card_insert_of_notMem hfr, List.toFinset_card_of_nodup nk, List.length_map] at hc
  omega

/-- Append one emitted record (optionally after a prefix-preserving step `t → t₁`). -/
theorem HarvestRecsInv.snoc_stage {x : Fin (canonicalSchedule h).paddedUniv}
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (hfr₁ : t₁.frontier = t.frontier)
    (hmid : ∀ o wd, o + wd ≤ itemSlotBitOff (canonicalItemBuf h w base) res →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t.mem)
    (hp : EmitCoordItemPost h w base ℓ₀ hℓ₀ seeds u₀ t₁ res x code (valOf x) res' t')
    (hfk : ¬ keyP x) (hfc : ¬ codeP code)
    (hcongr : ∀ r, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf recMem r →
      codeP r.code → HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf recMem' r)
    (hrec : HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf recMem'
      ⟨x, code, valOf x⟩)
    (hk : ∀ y, (y = x ∨ keyP y) ↔ keyP' y)
    (hc_old : ∀ c, codeP c → codeP' c) (hc_new : codeP' code) :
    HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP' codeP'
      recMem' s₀ res' t' := by
  obtain ⟨rs, hl, nk, nc, ki, pr, ok⟩ := hinv.recs_ex
  have hal : (acc₀ ++ rs).length = res := by rw [List.length_append, hl]
  have hpr' := pr.snoc (r := ⟨x, code, valOf x⟩) (fun o wd _ hhi =>
    (hp.outside_eq o wd (Or.inl (hal ▸ hhi))).trans (hmid o wd (hal ▸ hhi))) (hal.symm ▸ hp.emitted)
  refine ⟨hp.coord.frontier_eq.trans (hfr₁.trans hinv.frontier_eq), hp.coord.wf, hp.coord.ready,
    rs ++ [⟨x, code, valOf x⟩],
    by rw [List.length_append, List.length_singleton, hp.coord.result_eq, hl, Nat.add_assoc],
    ?_, ?_, fun y => ?_, by rwa [← List.append_assoc], fun r hr => ?_⟩
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨nk, List.nodup_singleton _, fun a ha _ hb he =>
      hfk ((ki x).mp (List.mem_toFinset.mpr
        ((show a = x from he.trans (List.mem_singleton.mp hb)) ▸ ha)))⟩
  · rw [List.map_append, List.map_singleton]
    exact List.nodup_append.mpr ⟨nc, List.nodup_singleton _, fun _ ha _ hb he =>
      let ⟨r', hr', hre⟩ := List.mem_map.mp ha
      hfc ((show r'.code = code from hre.trans (he.trans (List.mem_singleton.mp hb))) ▸
        (ok r' hr').2)⟩
  · simp only [List.mem_toFinset, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton]
    rw [← List.mem_toFinset, ki y, or_comm]
    exact hk y
  · exact (List.mem_append.mp hr).elim
      (fun h1 => ⟨hcongr r (ok r h1).1 (ok r h1).2, hc_old _ (ok r h1).2⟩)
      (fun h2 => List.mem_singleton.mp h2 ▸ ⟨hrec, hc_new⟩)

/-- Convert `HarvestRecsInv` into `HarvestStagePost` by transporting `recMem` to `t.mem`. -/
theorem HarvestRecsInv.to_stagePost
    (hinv : HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ valOf acc₀ keyP codeP
      recMem s₀ res t) (htgt : ∀ x, keyP x ↔ x ∈ tgt)
    (hcongr : ∀ r, HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf recMem r →
      HarvestedRecOk h w base ℓ₀ rootU1 u₀.val count1 lo hi chk valOf t.mem r) :
    HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 count1 lo hi chk seeds u₀ tgt valOf acc₀ s₀ res t :=
  let ⟨rs, hl, nk, nc, ki, pr, ok⟩ := hinv.recs_ex
  ⟨hinv.frontier_eq, hinv.wf, hinv.ready, rs, hl, nk, nc,
    Finset.ext fun x => (ki x).trans (htgt x), pr, fun r hr => hcongr r (ok r hr).1⟩
end RecsInv
end Regime

/-! ## Section 4: Upward Coordinate Step-and-Emit (`stepUpAndEmitGenProg`) -/

/-- `26`-word argument record for `stepUpAndEmitGenProg` (`EmitCoordEnv` [17] + 9 scalars). -/
structure StepUpEmitArgs where
  /-- Emitter environment targeting subtree `(lvl0, subRoot)`. -/
  emit : EmitCoordEnv
  /-- Slot-code shift width `P.idBits ℓ₀ / 4`. -/
  qB : ℕ
  /-- Source level `j` (`lvl0 ≤ j ≤ depth`). -/
  level : ℕ
  /-- Source level-`j` node index. -/
  node : ℕ
  /-- Relative node index inside subtree `(lvl0, subRoot)` at level `j`. -/
  relNode : ℕ
  /-- Local slot index within the source node. -/
  slot : ℕ
  /-- Source level-`j` compressed key ID. -/
  idVal : ℕ
  /-- Source level-`j` quotient. -/
  quotVal : ℕ
  /-- Full dictionary value. -/
  fullVal : ℕ
  /-- Destination record index in `emit.buf`. -/
  emitIdx : ℕ
  deriving DecidableEq

/-- Faithful `26`-word register encoding of `StepUpEmitArgs`. -/
word_enc_structure encStepUpEmitArgs : StepUpEmitArgs where
  emit : encEmitCoordEnv, qB : wordWords, level : wordWords, node : wordWords, relNode : wordWords,
  slot : wordWords, idVal : wordWords, quotVal : wordWords, fullVal : wordWords, emitIdx : wordWords
instance : WordEncoding StepUpEmitArgs := ⟨26, encStepUpEmitArgs⟩

/-- Memory-operation cost bound for stepping from level `j` up to `ℓ₀` and emitting one item. -/
@[expose] def stepUpEmitCost (P : TreeSchedule) (ℓ₀ j : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (j - ℓ₀),
    (96 + (idCompressorCostBound P (j - k) P.cap + routerRoundCostBound P (j - k - 1) P.cap))) +
    (120 + idCompressorCostBound P ℓ₀ P.cap)

/-- Non-exposed `Memory.Prog` stepping a level-`a.level` coordinate up to `a.emit.lvl0`, packing
`(a.level, a.relNode, a.slot)`, and emitting the item tuple at `a.emitIdx`. -/
def stepUpAndEmitGenProg (a : StepUpEmitArgs) : Memory.Prog ℕ := do
  let c0 ← stepCoordUpLoopGenProg
    (⟨a.emit.de, a.level, ⟨a.node, a.idVal, a.quotVal⟩⟩, a.level - a.emit.lvl0)
  let code ← packSlotCodeGenProg ⟨a.qB, a.level, a.relNode, a.slot⟩
  emitCoordItemGenProg (a.emit, ⟨a.emitIdx, c0.id, c0.quot, code, a.fullVal⟩)

/-- Non-exposed safety domain for `stepUpAndEmitGenProg` (pinning `a.emit.lvl0 ≤ a.level`). -/
def StepUpEmitPre (w : ℕ) (a : StepUpEmitArgs) (s : Memory.State) : Prop :=
  let pUp := stepCoordUpLoopGenProg
    (⟨a.emit.de, a.level, ⟨a.node, a.idVal, a.quotVal⟩⟩, a.level - a.emit.lvl0)
  let c0 := (Memory.spec 0).clientResult s pUp
  let s₁ := (Memory.spec 0).clientState s pUp
  let pPk := packSlotCodeGenProg ⟨a.qB, a.level, a.relNode, a.slot⟩
  a.emit.lvl0 ≤ a.level ∧
  StepCoordUpLoopPre w (⟨a.emit.de, a.level, ⟨a.node, a.idVal, a.quotVal⟩⟩, a.level - a.emit.lvl0)
    s ∧ Fits w (packSlotCode a.qB a.level a.relNode a.slot) ∧
  EmitCoordItemPre w a.emit ⟨a.emitIdx, c0.id, c0.quot, (Memory.spec 0).clientResult s₁ pPk,
    a.fullVal⟩ ((Memory.spec 0).clientState s₁ pPk)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `stepUpAndEmitGenProg`. -/
theorem realizesBounded_stepUpAndEmit :
    RealizesBounded .exact stepUpAndEmitGenProg encode encode StepUpEmitPre (fun _ _ => 0) := by
  realize [realizesBounded_stepCoordUpLoopGen, realizesBounded_packSlotCodeGen,
    realizesBounded_emitCoordItemGen]
  all_goals
    obtain ⟨hle, hup, hfit, hem⟩ := h
    first | exact hle | exact hup | exact hfit | exact hem

/-- Canonical spec for `stepUpAndEmitGenProg` under `SeedsAndDescReady` (frame `queryModSet`). -/
theorem stepUpAndEmit_canonical_spec
    {U V n R p_min q_min p_max q_max w base ℓ₀ j relNode slot emitIdx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1₀ : 1 ≤ ℓ₀) (h0j : ℓ₀ ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {x : Fin (canonicalSchedule h).paddedUniv}
    (hx_node : seeds.nodeAt ℓ₀ (h0j.trans hjd) x = u₀) (val : Fin (canonicalSchedule h).valBound)
    (hrel_lt : relNode < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hsl_lt : slot < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hemit : emitIdx < workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    let cj := seeds.levelCoordEquiv j (h1₀.trans h0j) hjd x
    let arg : StepUpEmitArgs := ⟨canonicalEmitCoordEnv h w base ℓ₀ u₀.val, qB, j, cj.node.val,
      relNode, slot, cj.id.val, cj.quot.val, val.val, emitIdx⟩
    StepUpEmitPre w arg s₀ ∧ Memory.FramedTriple w s₀ (stepUpAndEmitGenProg arg)
      (stepUpEmitCost P ℓ₀ j) (queryModSet h w base)
      (EmitCoordItemPost h w base ℓ₀ (h0j.trans hjd) seeds u₀ s₀ emitIdx x
        (packSlotCode qB j relNode slot) val) := by
  intro P qB cj arg
  obtain ⟨hup_p, hup_ft⟩ := stepCoordUpLoop_seeds_spec hU hfr hwf₀ hsd₀ h1₀ h0j hjd x
  obtain ⟨_, s₁, hr₁, hs₁, hup_eq, _, hp₁⟩ := hup_ft.exists_eq
  have hj_lt := (Nat.lt_succ_of_le hjd).trans
    (canonical_slotCode_parts_lt_shiftBits h h1₀ (h0j.trans hjd)).depth_succ_lt
  obtain ⟨hc_fb, hc_fit⟩ :=
    packSlotCode_canonical_bounds h hU h1₀ (h0j.trans hjd) hj_lt hrel_lt hsl_lt
  obtain ⟨hem_p, hem_ft⟩ := emitCoordItem_canonical_spec (emitIdx := emitIdx)
    (code := packSlotCode qB j relNode slot) hU (hfr.trans_eq hp₁.frontier_eq.symm)
    hp₁.wf hp₁.ready h1₀ (h0j.trans hjd) hx_node val hc_fb hemit
  have hmem₁ : ∀ a, (canonicalTreeLayout h w base).mm.streamBase ≤ a → s₁.mem a = s₀.mem a :=
    fun a ha => by
      rw [← (clientState_width w _ s₀).trans hs₁]
      exact hup_ft.mem_eq_of_frontier_eq hup_ft.post.frontier_eq a fun hS =>
        Nat.not_le.mpr (hS.2.trans_le (Nat.le_add_right _ _)) ha
  refine ⟨⟨h0j, hup_p, hc_fit, ?_⟩, ?_⟩
  · dsimp only [arg, canonicalEmitCoordEnv]
    rwa [packSlotCodeGenProg_eq_pure, clientResult_pure, clientState_pure, hr₁, hs₁, hp₁.result_eq]
  · dsimp only [stepUpAndEmitGenProg, stepUpEmitCost, arg, canonicalEmitCoordEnv]
    rw [hp₁.result_eq] at hup_eq
    refine hup_eq.call_eq Set.subset_union_left ?_
    rw [packSlotCodeGenProg_eq_pure, pure_bind]
    exact hem_ft.mono le_rfl fun _ _ hp₂ =>
      ⟨⟨hp₂.coord.result_eq, hp₂.coord.frontier_eq.trans hp₁.frontier_eq, hp₂.coord.wf,
        hp₂.coord.ready⟩, hp₂.emitted,
        fun o wd hd => (hp₂.outside_eq o wd hd).trans (readBitsAt_congr_ge hmem₁)⟩

/-! ## Section 5: Closed Non-Vacuity Witness -/

/-- Unconditional closed witness from `exists_canonical_desc_witness` (`U = V = 2 ^ (2 * L)`,
`4 ≤ depth`) exercising `stepUpAndEmit_canonical_spec`, `ItemWindowFrame.snoc_emit`,
`ItemWindowFrame.to_agreesStatic`, `ItemWindowFrame.to_coreModifies`,
`harvestFootprint_preserves_pot`, and `realizesBounded_stepUpAndEmit`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s₁ : Memory.State) (seeds : (canonicalSchedule h).SeedAssignment)
      (x : Fin (canonicalSchedule h).paddedUniv) (val : Fin (canonicalSchedule h).valBound),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let h1 := Nat.one_le_of_lt P.two_le_depth
      EmittedItemAt h w 0 1 h1 seeds (seeds.nodeAt 1 h1 x) s₁.mem 0 x
        (packSlotCode (P.idBits 1 / 4) 2 0 0) val ∧
      AgreesStaticWith h w 0 s s₁ ∧
      ModifiesStore (harvestFootprint ∅) (coreView h w 0 s.mem) (coreView h w 0 s₁.mem) ∧
      rootForestPot tl.fe s₁.mem = rootForestPot tl.fe s.mem ∧
      RealizesBounded .exact stepUpAndEmitGenProg encode encode StepUpEmitPre (fun _ _ => 0) := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := s₀) hwf₀
    ((Nat.le_add_right _ _).trans ((canonical_streamBase_add_eq h).trans_le hfr₀))
  obtain ⟨_, s, _, hs_eq, _, _, hfr_i, hwf, hcl⟩ := hinit.exists_eq
  have hdesc := hdesc₀.congr (mem' := s.mem) fun _ _ _ => readBitsAt_congr_ge fun a ha => by
    rw [← (clientState_width w _ s₀).trans hs_eq]
    exact hinit.mem_eq_of_frontier_eq hinit.post.1 a fun hS =>
      Nat.not_le.mpr (show a < tl.mm.streamBase from hS.2) ha
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s.mem
  have hfr : 0 + totalSpaceWords h w ≤ s.frontier := hfr₀.trans_eq hfr_i.symm
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  let val : Fin P.valBound := ⟨0, P.val_pos⟩
  have hwm := (canonical_preForest_ctx (w := w) h le_rfl).wm_pos
  obtain ⟨_, hem_ft⟩ := stepUpAndEmit_canonical_spec (w := w) (relNode := 0) (slot := 0)
    (emitIdx := 0) (seeds := seeds) (u₀ := seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)
    (x := x) le_rfl hfr hwf ⟨hcl, hdesc, rfl⟩ le_rfl (by decide : 1 ≤ 2) P.two_le_depth rfl val
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) hwm
  obtain ⟨_, s₁, _, _, _, hmod, hp⟩ := hem_ft.exists_eq
  have hwin := ItemWindowFrame.snoc_emit (e₀ := 0) (m₀ := s.mem)
    (fun _ _ _ => rfl) le_rfl hp.outside_eq
  have hcm := hwin.to_coreModifies hmod hfr hwm
  exact ⟨L, h, s, s₁, seeds, x, val, hp.emitted,
    hwin.to_agreesStatic hp.coord.frontier_eq hp.coord.wf, hcm,
    harvestFootprint_preserves_pot le_rfl le_rfl hcm, realizesBounded_stepUpAndEmit⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
