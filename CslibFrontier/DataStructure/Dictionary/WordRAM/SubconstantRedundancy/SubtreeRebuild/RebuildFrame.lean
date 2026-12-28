/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass1Assign
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Root
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3SubSteps
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Subtree Rebuild Footprints, Cost Bounds, and `coreView` Framing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Defines the canonical `CoreRegion`
footprint `rebuildFp`, the Pass-1 cost formula `rebuildPass1Cost`, Stage-1 footprint inclusions,
and reusable `coreView` framing helpers (including `Memory.WellFormed`-free transfers) shared
across the subtree-rebuild stages.

## Main definitions

* `SubtreeRebuild.rebuildFp`: non-resizing `CoreRegion` footprint for subtree rebuild.
* `SubtreeRebuild.rebuildPass1Cost`: worst-case Pass-1 sort-and-assign cost bound.

## Main results

* `SubtreeRebuild.pass1Fp_sub_rebuildFp`, `SubtreeRebuild.preAllocFp_sub_rebuildFp`: Stage-1
  footprint inclusions into `rebuildFp`.
* `SubtreeRebuild.rebuild_ready_of_mod`, `SubtreeRebuild.rebuild_mm_of_mod`,
  `SubtreeRebuild.rebuild_item_of_mod`, `SubtreeRebuild.rebuild_ext_of_mod`,
  `SubtreeRebuild.rebuild_rootHdr_of_mod`, `SubtreeRebuild.rebuild_dir_of_mod`,
  `SubtreeRebuild.rebuild_poolSlot_of_mod`, `SubtreeRebuild.rebuild_pool_of_mod`,
  `SubtreeRebuild.rebuild_leafSub_of_mod`, `SubtreeRebuild.rebuild_inner_low_of_mod`,
  `SubtreeRebuild.rebuild_leaf_low_of_mod`: shared `coreView` framing helpers.

## Implementation notes

* Every `nodeSpanWith` quantifier in `rebuildFp` is guarded by `2 ≤ j ∧ j ≤ P.depth`.
* `rebuild_mm_of_mod`, `rebuild_rootHdr_of_mod`, `rebuild_dir_of_mod`,
  `rebuild_poolSlot_of_mod`, `rebuild_pool_of_mod`, `rebuild_inner_low_of_mod`, and
  `rebuild_leaf_low_of_mod` require no `Memory.WellFormed` premise; only `rebuild_ready_of_mod`,
  `rebuild_item_of_mod`, `rebuild_ext_of_mod`, and `rebuild_leafSub_of_mod` take
  `Memory.WellFormed`.
* Also exposes the small `.valStore` payload-span alignment helpers
  `SubtreeRebuild.rebuild_inner_pay_eq` and `SubtreeRebuild.rebuild_leaf_pay_eq`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream ClmulTabProg DfsCoordSpec DfsLevelDesc InnerStorageTable Layout
open LeafMinimap LeafMinimapReplace LeafSort Ops RootBTree RootPool RootStorage
open SubtreeHarvest SubtreePrePass SubtreeSample SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open scoped BigOperators

/-! ## Section 1: Footprints, Cost Formulas, and Footprint Inclusions -/

/-- Non-resizing `CoreRegion` write footprint of `subtreeRebuild` at `(ℓ₀, u₀)` with owning level-1
root `u₁` and mode `opMode`. Leaves `.clmul`, `.hdr`, `.tabs`, `.seeds`, `.altSeeds`, `.tmpHdr`,
`.path`, `.rootPref`, `.bridgeSeed`, `.rootOverflowSlots`, and `.guard` empty in every mode; also
leaves `.bucketCnt`, `.rootOverflowCnt`, and `.rKeys` empty at `opMode = 0`, and `.rootPoolDir`
empty unless `ℓ₀ = 1 ∧ opMode ≤ 2`. -/
@[expose] def rebuildFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ opMode : ℕ) :
    StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    (rg = .scratch ∨ rg = .workRadixArr ∨ rg = .workRadixTmp ∨
      rg = .workRadixCnt ∨ rg = .items) ∨
    (opMode ≠ 0 ∧ (rg = .bucketCnt ∨ rg = .rootOverflowCnt ∨ rg = .rKeys)) ∨
    (ℓ₀ = 1 ∧ opMode ≤ 2 ∧ rg = .rootPoolDir) ∨
    (rg = .valStore ∧ i ∈ (rootPoolValSpan h).bits) ∨
    (∃ f : RootSlot, f ≠ .seed ∧ (rootSpanWith h .seeds u₁ f).port = rg ∧
      i ∈ (rootSpanWith h .seeds u₁ f).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (v : Fin (P.numNodes j)) (f : NodeSlot),
      P.InSubtree ℓ₀ u₀ j v ∧ f ≠ .seed ∧ (nodeSpanWith h .seeds j v.val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j v.val f).bits) ∨
    (2 ≤ ℓ₀ ∧ ∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (hlt : j < ℓ₀) (f : NodeSlot),
      (f = .wait ∨ f = .nodeMeta ∨ f = .payload) ∧
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).bits), ∅⟩

/-- Pass-1 memory-operation cost bound `2912 * S + len * E` on a level-`ℓ₀` subtree. -/
@[expose] def rebuildPass1Cost (P : TreeSchedule) (ℓ₀ len : ℕ) : ℕ :=
  2912 * (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j) +
    len * ∑ j ∈ Finset.Icc (max 2 ℓ₀) P.depth, pass1EdgeCost P j

section Footprints

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem rb_in_node {h : ValidRegime U V n R p_min q_min p_max q_max}
    {ℓ₀ u₁ opMode j i : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {rg : CoreRegion}
    (h2j : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) (f : NodeSlot)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v) (hf : f ≠ .seed)
    (hp : (nodeSpanWith h .seeds j v.val f).port = rg)
    (hb : i ∈ (nodeSpanWith h .seeds j v.val f).bits) :
    i ∈ (rebuildFp h ℓ₀ u₀ u₁ opMode).bits rg :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h2j, hjd, v, f, hin, hf, hp, hb⟩)))))

private theorem rb_in_root {h : ValidRegime U V n R p_min q_min p_max q_max}
    {ℓ₀ u₁ opMode i : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {rg : CoreRegion}
    (f : RootSlot) (hf : f ≠ .seed)
    (hp : (rootSpanWith h .seeds u₁ f).port = rg)
    (hb : i ∈ (rootSpanWith h .seeds u₁ f).bits) :
    i ∈ (rebuildFp h ℓ₀ u₀ u₁ opMode).bits rg :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, hp, hb⟩))))

/-- `pass1Footprint` sits inside `rebuildFp` for every `u₁` and `opMode`. -/
theorem pass1Fp_sub_rebuildFp (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ opMode : ℕ) (rg : CoreRegion) :
    (pass1Footprint h ℓ₀ u₀).bits rg ⊆ (rebuildFp h ℓ₀ u₀ u₁ opMode).bits rg := by
  intro i hi
  cases rg with
  | scratch | workRadixArr | workRadixTmp | workRadixCnt | items => exact Or.inl (by decide)
  | wait =>
    obtain ⟨j, h2j, hjd, v, hin, hb⟩ := hi
    exact rb_in_node h2j hjd v .wait hin (by decide) rfl hb
  | sub3 =>
    obtain ⟨h3, v, hin, hb⟩ := hi
    exact rb_in_node (canonicalSchedule h).two_le_depth le_rfl v .nodeMeta hin (by decide)
      (by dsimp only [nodeSpanWith]
          rw [ite_eq_left h3]) hb
  | leafSub2 =>
    obtain ⟨hlt3, v, hin, hb⟩ := hi
    exact rb_in_node (canonicalSchedule h).two_le_depth le_rfl v .nodeMeta hin (by decide)
      (by dsimp only [nodeSpanWith]
          rw [ite_eq_right (Nat.not_le.mpr hlt3), ite_eq_right (Nat.lt_irrefl _)]) hb
  | _ => exact (Set.notMem_empty i hi).elim

/-- At `ℓ₀ = 1` and `opMode ≤ 2`, `rootPoolPreAllocFp` sits inside `rebuildFp`. -/
theorem preAllocFp_sub_rebuildFp (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ opMode : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (h1 : ℓ₀ = 1) (hop : opMode ≤ 2) (rg : CoreRegion) :
    (rootPoolPreAllocFp h u₁).bits rg ⊆ (rebuildFp h ℓ₀ u₀ u₁ opMode).bits rg :=
  fun _ hi => by
    rcases hi with ⟨hp, hb⟩ | hd | ⟨hp, hb⟩
    · exact rb_in_root .hdr (by decide) hp hb
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hop, hd⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp.symm, hb⟩)))

end Footprints

/-! ## Section 2: Shared `coreView` Framing Helpers -/

section CoreFrame

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem rebuild_clmul_of_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hres : .clmul ∉ F.resize) (hout : ∀ i, i ∉ F.bits .clmul)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w m) :
    ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w m' := by
  have hpw : (coreView h w base m' .clmul).packWords w =
      (coreView h w base m .clmul).packWords w := funext fun _ => by
    dsimp only [Cslib.WordRAM.AddressSpace.packWords, Cslib.WordRAM.AddressSpace.readBits]
    rw [hmod.toBits_eq hres hout]
  dsimp only [coreView] at hpw
  refine (clmulRep_core_iff h hU (le_refl (base + totalSpaceWords h w)) m').mpr ?_
  rw [hpw]
  exact (clmulRep_core_iff h hU (le_refl (base + totalSpaceWords h w)) m).mp hcl

/-- Preserve `SeedsAndDescReady` between well-formed states across a `coreView` modification leaving
`.clmul`, `.tabs`, and `.seeds` untouched. -/
theorem rebuild_ready_of_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    {g : (canonicalSchedule h).SeedAssignment}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hres : .clmul ∉ F.resize) (hcl : ∀ i, i ∉ F.bits .clmul)
    (htab : ∀ i, i ∉ F.bits .tabs) (hsd : ∀ i, i ∉ F.bits .seeds)
    (hr : SeedsAndDescReady h w base g s.mem) :
    SeedsAndDescReady h w base g s'.mem := by
  obtain ⟨hd_lo, hd_hi⟩ := desc_in_tabs (canonicalSchedule h)
  refine ⟨rebuild_clmul_of_mod h hU hmod hres hcl hr.clmulRep,
    hr.descRep.congr fun _ hlo hhi =>
      pass3Sub_read_fits h .tabs hwf hwf' hmod (hd_lo.trans hlo) (hhi.trans hd_hi)
        (fun _ _ => htab _), ?_⟩
  exact (extractAllSeeds_congr_reads (canonicalSchedule h) (useAlt := 0) fun _ _ hlo hhi =>
    pass3Sub_read_fits h .seeds hwf hwf' hmod hlo hhi (fun _ _ => hsd _)).trans hr.seeds_eq

/-- `Memory.WellFormed`-free preservation of `MinimapTablesRep` when `.tabs` is untouched. -/
theorem rebuild_mm_of_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (htab : ∀ i, i ∉ F.bits .tabs)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme m) :
    MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme m' := by
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w base).mm.streamBase
  obtain ⟨hm_lo, hm_hi⟩ := pass3Sub_mm_in_tabs P
  have hend : mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ seedRegionOffOf P :=
    hm_hi.trans ((Nat.le_add_right _ _).trans (desc_in_tabs P).2)
  exact minimapTablesRep_congr_w (sb₁ := sb) (sb₂ := sb) hmm.toValid (fun _ _ hk ha hb =>
    readBitsAt_eq_of_coreView h .tabs hmod hk (hm_lo.trans ha) (hb.trans hend)
      (fun _ _ => htab _)) hmm

/-- Preserve `readItemTuple` for `i < workMaxSubtreeItems P` when `.items` is untouched. -/
theorem rebuild_item_of_mod {w base i : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hout : ∀ j, j ∉ F.bits .items) (hi : i < workMaxSubtreeItems (canonicalSchedule h)) :
    readItemTuple (canonicalItemBuf h w base) s'.mem i =
      readItemTuple (canonicalItemBuf h w base) s.mem i :=
  let hib := canonical_harvestItemBounds h w base
  readItemTuple_congr fun _ _ hlo hhi =>
    pass3Sub_read_fits h .items hwf hwf' hmod
      ((Nat.le_add_right _ _).trans hlo)
      (hhi.trans ((hib.done_le_succ i).trans (hib.slot_le_bucket hi)))
      (fun _ _ => hout _)

/-- Preserve `readExtEntry` for `r < workMaxSubtreeItems P` when `.rootOverflowSlots` is
untouched. -/
theorem rebuild_ext_of_mod {w base ℓ₀ u₁ u₀ r : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (hout : ∀ j, j ∉ F.bits .rootOverflowSlots)
    (hr : r < workMaxSubtreeItems (canonicalSchedule h)) :
    readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀) s'.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀) s.mem r :=
  readExtEntry_congr fun _ _ hlo hhi =>
    pass3Sub_read_fits h .rootOverflowSlots hwf hwf' hmod
      ((Nat.le_add_right _ _).trans hlo)
      (hhi.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _).trans
        (canonical_extTab_end_le_workRKeys h)))
      (fun _ _ => hout _)

/-- `Memory.WellFormed`-free preservation of `readRootCount` and `readRootInsCount` at root `u` when
`rootSpanWith h .seeds u .hdr` is disjoint from `F.bits .rootMeta`. -/
theorem rebuild_rootHdr_of_mod {w base u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hu : u < (canonicalSchedule h).numNodes 1)
    (hout : ∀ i ∈ (rootSpanWith h .seeds u .hdr).bits, i ∉ F.bits .rootMeta) :
    let fe := (canonicalTreeLayout h w base).fe
    readRootCount fe m' u = readRootCount fe m u ∧
      readRootInsCount fe m' u = readRootInsCount fe m u := by
  intro fe
  obtain ⟨-, -, hpb0⟩ := basic_widths_of_hU h hU
  have hpb : fe.ptrBits ≤ w := hpb0
  have hfit : forestBitOffOf (canonicalSchedule h) + u * (2 * fe.ptrBits) + 2 * fe.ptrBits ≤
      coreStreamCut h 24 := rootSpanWith_fit h (Or.inl rfl) hu .hdr
  have hmul : 2 * u * fe.ptrBits = u * (2 * fe.ptrBits) := by
    rw [Nat.mul_comm 2 u, Nat.mul_assoc]
  have hmul1 : (2 * u + 1) * fe.ptrBits = u * (2 * fe.ptrBits) + fe.ptrBits := by
    rw [Nat.add_mul, Nat.one_mul, hmul]
  refine ⟨readBitsAt_eq_of_coreView (k := fe.ptrBits) h .rootMeta hmod hpb
      (Nat.le_add_right _ _) ?_ ?_,
    readBitsAt_eq_of_coreView (k := fe.ptrBits) h .rootMeta hmod hpb (Nat.le_add_right _ _) ?_ ?_⟩
  · change forestBitOffOf (canonicalSchedule h) + 2 * u * fe.ptrBits + fe.ptrBits ≤
      coreStreamCut h 24
    omega
  · intro j hj
    refine hout _ ?_
    change u * (2 * fe.ptrBits) ≤
        forestBitOffOf (canonicalSchedule h) + 2 * u * fe.ptrBits + j -
          forestBitOffOf (canonicalSchedule h) ∧
      forestBitOffOf (canonicalSchedule h) + 2 * u * fe.ptrBits + j -
          forestBitOffOf (canonicalSchedule h) < u * (2 * fe.ptrBits) + 2 * fe.ptrBits
    omega
  · change forestBitOffOf (canonicalSchedule h) + (2 * u + 1) * fe.ptrBits + fe.ptrBits ≤
      coreStreamCut h 24
    omega
  · intro j hj
    refine hout _ ?_
    change u * (2 * fe.ptrBits) ≤
        forestBitOffOf (canonicalSchedule h) + (2 * u + 1) * fe.ptrBits + j -
          forestBitOffOf (canonicalSchedule h) ∧
      forestBitOffOf (canonicalSchedule h) + (2 * u + 1) * fe.ptrBits + j -
          forestBitOffOf (canonicalSchedule h) < u * (2 * fe.ptrBits) + 2 * fe.ptrBits
    omega

/-- `Memory.WellFormed`-free preservation of all root-pool directory fields and `rootPoolPot` when
`.rootPoolDir` is untouched. -/
theorem rebuild_dir_of_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hout : ∀ i, i ∉ F.bits .rootPoolDir) :
    let pe := rootPoolEnv (canonicalTreeLayout h w base).fe
    (∀ idx < poolDirFields pe, readDirField pe m' idx = readDirField pe m idx) ∧
    (∀ cnts, rootPoolPot pe cnts m' = rootPoolPot pe cnts m) := by
  intro pe
  obtain ⟨-, -, hpb⟩ := basic_widths_of_hU h hU
  have hK1 : 1 ≤ (canonicalTreeLayout h w base).fe.slabSize :=
    (by decide : 1 ≤ 64).trans (canonical_rootSlabSize_ge_64 h)
  have hdir : ∀ idx < poolDirFields pe, readDirField pe m' idx = readDirField pe m idx := by
    intro idx hidx
    rw [poolDirFields_rootPoolEnv hK1] at hidx
    exact readBitsAt_eq_of_coreView h .rootPoolDir hmod hpb (Nat.le_add_right _ _)
      ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt hidx) _))
      (fun _ _ => hout _)
  refine ⟨hdir, fun cnts => Finset.sum_congr rfl fun u hu => ?_⟩
  rw [hdir _ (dir_slabCnt_lt_poolDirFields (Finset.mem_range.mp hu))]

/-- `Memory.WellFormed`-free preservation of a single physical root-pool slot `p < fe.poolCap` when
its `.valStore` bits `[p * fe.valBits, (p + 1) * fe.valBits)` are untouched. -/
theorem rebuild_poolSlot_of_mod {w base p : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hV : V ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hp : p < (canonicalTreeLayout h w base).fe.poolCap)
    (hout : ∀ t ∈ (rootPoolValSpan h).bits,
      p * (canonicalTreeLayout h w base).fe.valBits ≤ t →
      t < p * (canonicalTreeLayout h w base).fe.valBits +
        (canonicalTreeLayout h w base).fe.valBits →
      t ∉ F.bits .valStore) :
    let pe := rootPoolEnv (canonicalTreeLayout h w base).fe
    readPoolSlot pe m' p = readPoolSlot pe m p := by
  let fe := (canonicalTreeLayout h w base).fe
  let vp := rootPoolValOff fe
  have hvw : fe.valBits ≤ w :=
    Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).le.trans hV)
  have hvp_end : vp + fe.poolCap * fe.valBits ≤ coreStreamCut h 26 := rootPoolValSpan_fit h
  have hpm : p * fe.valBits + fe.valBits ≤ fe.poolCap * fe.valBits := mul_add_le_of_lt hp
  refine readBitsAt_eq_of_coreView (k := fe.valBits) h .valStore hmod hvw (Nat.le_add_right _ _)
    ((Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left hpm _).trans hvp_end)) fun j hj =>
    hout _
      (show 0 ≤ vp + p * fe.valBits + j - vp ∧
        vp + p * fe.valBits + j - vp < 0 + fe.poolCap * fe.valBits by omega)
      (show p * fe.valBits ≤ vp + p * fe.valBits + j - vp by omega)
      (show vp + p * fe.valBits + j - vp < p * fe.valBits + fe.valBits by omega)

/-- `Memory.WellFormed`-free preservation of `RootPoolRep V'` (for arbitrary `V'`) when
`.rootPoolDir` and `rootPoolValSpan h` are untouched. -/
theorem rebuild_pool_of_mod {w base V' : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hdir : ∀ i, i ∉ F.bits .rootPoolDir)
    (hval : ∀ i ∈ (rootPoolValSpan h).bits, i ∉ F.bits .valStore)
    (hrep : RootPoolRep V' (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals m) :
    RootPoolRep V' (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals m' :=
  hrep.congr (rebuild_dir_of_mod h hU hmod hdir).1 fun _ hp =>
    rebuild_poolSlot_of_mod h hV hmod hp fun t ht _ _ => hval t ht

/-- Preserve leaf `v`'s `leafSubBitOff` slice when its `.nodeMeta` span is untouched. -/
theorem rebuild_leafSub_of_mod {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hout : ∀ i ∈ (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val .nodeMeta).bits,
      i ∉ F.bits (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val .nodeMeta).port) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w s'.mem =
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w
        s.mem := by
  dsimp only
  obtain ⟨hoff, hlen⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base v
  rw [← hoff, ← hlen]
  exact pass3_span_read_eq h hwf hwf' hmod (canonicalSchedule h).two_le_depth le_rfl
    v.isLt .nodeMeta hout

/-- Align inner node `(j, u)`'s `.payload` span with `nodeInnerTableEnv` on `.valStore`. -/
theorem rebuild_inner_pay_eq {w base j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlt : j < (canonicalSchedule h).depth) (u : ℕ) :
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
    let p := nodeSpanWith h .seeds j u .payload
    coreStreamCut h 25 + p.off = ie.payloadBitOff ∧ p.len = innerPayloadBits ie := by
  obtain ⟨hoff, hlen⟩ := (pass3Sub_node_spans_eq (w := w) (base := base) h).1 j u hlt
  refine ⟨?_, hlen⟩
  rwa [nodeSpan_payload_port h j u] at hoff

/-- Align leaf `u`'s `.payload` span with `leafSlotsBitOff` on `CoreRegion.valStore`. -/
theorem rebuild_leaf_pay_eq {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u : ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let p := nodeSpanWith h .seeds P.depth u .payload
    coreStreamCut h 25 + p.off = leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u ∧
      p.len = leafN P * tl.sp.memBits := by
  obtain ⟨_, hlf, _⟩ := pass3Sub_node_spans_eq (w := w) (base := base) h
  obtain ⟨hoff, hlen⟩ := hlf u
  refine ⟨?_, hlen⟩
  rwa [nodeSpan_payload_port h (canonicalSchedule h).depth u] at hoff

private theorem rb_payload_read_of_mod {w base j off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hkw : k ≤ w)
    (hlo : coreStreamCut h 25 + (nodeSpanWith h .seeds j v.val .payload).off ≤ off)
    (hhi : off + k ≤ coreStreamCut h 25 + (nodeSpanWith h .seeds j v.val .payload).off +
      (nodeSpanWith h .seeds j v.val .payload).len)
    (hout : ∀ i ∈ (nodeSpanWith h .seeds j v.val .payload).bits,
      off ≤ coreStreamCut h 25 + i → coreStreamCut h 25 + i < off + k →
      i ∉ F.bits .valStore) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m := by
  have hfit := nodeSpanWith_fit h (Or.inl rfl) h2 hjd v.isLt .payload
  dsimp only at hfit
  rw [nodeSpan_payload_port h j v.val] at hfit
  have hfit' : coreStreamCut h 25 + (nodeSpanWith h .seeds j v.val .payload).off +
      (nodeSpanWith h .seeds j v.val .payload).len ≤ coreStreamCut h 26 := hfit
  refine readBitsAt_eq_of_coreView h .valStore hmod hkw (show coreStreamCut h 25 ≤ off by omega)
    (show off + k ≤ coreStreamCut h 26 by omega) fun t ht =>
    hout _ (show (nodeSpanWith h .seeds j v.val .payload).off ≤ off + t - coreStreamCut h 25 ∧
        off + t - coreStreamCut h 25 < (nodeSpanWith h .seeds j v.val .payload).off +
          (nodeSpanWith h .seeds j v.val .payload).len by omega)
      (show off ≤ coreStreamCut h 25 + (off + t - coreStreamCut h 25) by omega)
      (show coreStreamCut h 25 + (off + t - coreStreamCut h 25) < off + k by omega)

/-- Preserve a `k ≤ w` slice inside inner node `(j, v)`'s `.payload` span across a `coreView`
modification disjoint from the slice's `.valStore` bits (no `Memory.WellFormed` required). -/
theorem rebuild_inner_low_of_mod {w base j off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hkw : k ≤ w)
    (hlo :
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val).payloadBitOff ≤
        off)
    (hhi : off + k ≤
      (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val).payloadBitOff +
        innerPayloadBits
          (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val))
    (hout : ∀ i ∈ (nodeSpanWith h .seeds j v.val .payload).bits,
      off ≤ coreStreamCut h 25 + i → coreStreamCut h 25 + i < off + k →
      i ∉ F.bits .valStore) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w m :=
  let ⟨hoff, hlen⟩ := rebuild_inner_pay_eq (w := w) (base := base) h hlt v.val
  rb_payload_read_of_mod h h2 hlt.le v hmod hkw (hoff.le.trans hlo)
    (hhi.trans_eq (congrArg₂ (· + ·) hoff hlen).symm) hout

/-- Preserve a `k ≤ w` slice inside leaf `v`'s `.payload` span across a `coreView` modification
disjoint from `(nodeSpanWith h .seeds depth v.val .payload).bits` (no `Memory.WellFormed`). -/
theorem rebuild_leaf_low_of_mod {w base sl k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hsl : sl < leafN (canonicalSchedule h))
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hkw : k ≤ w) (hkm : k ≤ (canonicalTreeLayout h w base).sp.memBits)
    (hout : ∀ i ∈ (nodeSpanWith h .seeds (canonicalSchedule h).depth v.val .payload).bits,
      i ∉ F.bits .valStore) :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val + sl * tl.sp.memBits) k w m' =
      readBitsAt tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val + sl * tl.sp.memBits) k w m := by
  obtain ⟨hoff, hlen⟩ := rebuild_leaf_pay_eq (w := w) (base := base) h v.val
  have hsm := (Nat.add_le_add_left hkm _).trans (mul_add_le_of_lt hsl)
  exact rb_payload_read_of_mod h (canonicalSchedule h).two_le_depth le_rfl v hmod hkw
    (hoff.le.trans (Nat.le_add_right _ _))
    (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left hsm _)).trans_eq
      (congrArg₂ (· + ·) hoff hlen).symm)
    (fun i hi _ _ => hout i hi)

end CoreFrame

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
