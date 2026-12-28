/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3SubSteps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Pass-3 Subtree Materialization: Full Specification and Witness

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5, with leaf spillover and minimap encoding from Section 5.2
and single-copy inner SWAR storage from Section 5.6). Re-exports `pass3SubGenProg`,
`Pass3SubArgs`, `encPass3SubArgs`, `Pass3SubPre`, `Pass3SubCtx`, and
`realizesBounded_pass3Sub` from `Pass3SubSteps.lean`, defines `pass3SubFp` and `Pass3SubPost`, and
instantiates `pass3Sub_of_rules` to prove the full `TreeMemRep`-free specification `pass3Sub_spec`
(`cost ≤ 48 + 76 * len`) under `U ≤ 2 ^ w` and strict `V < 2 ^ w`:

* Level-1 items (`lc = 1`, occurring only at `ℓ₀ = 1`) write to `u₁` (ignoring `f3`) inside
  `RootPoolRep (2 ^ fe.valBits)` over arbitrary `2 * fe.numRoots`-bucket counts `cnts`, preserving
  all sibling roots and overflow buckets `[fe.numRoots, 2 * fe.numRoots)` and exporting
  `readRootQuot < P.quotUniv 1`, `vals' u₁ s < V`, and key injectivity on `[0, c1)` directly for
  downstream level-1 root finalization. When `2 ≤ ℓ₀`, no root or pool writes occur and
  `vals' = rawVals`.
* Inner items establish `InnerTableRep` with matching domain and `StorageTable.query` on every
  inner node of `InSubtree ℓ₀ u₀`.
* Leaf items establish `SplitLeafRep` with matching `Minimap.activeSet` and `Minimap.queryFin` on
  every leaf of `InSubtree ℓ₀ u₀`, deriving leaf slot injectivity from `Pass3SubCtx.leaf_id_inj`
  and `DynamicMatching.matching`.
* `opMode = 0` uses zero low value bits; every `opMode ≠ 0` (including `1`, `2`, `3`, and any
  `opMode ≥ 4`) reads relocated low `valLowBitsOf h` bits from target slots.

Includes a closed unconditional non-vacuity witness at `V = 2 < 2 ^ w`, `4 ≤ depth`,
`ℓ₀ = depth`, `len = leafN P`, and `opMode = 0`.

## Main definitions

* `SubtreeRebuild.pass3SubFp`: `CoreRegion` write footprint of `pass3SubGenProg`.
* `SubtreeRebuild.Pass3SubPost`: bundled postcondition of `pass3Sub_spec`.

## Main results

* `SubtreeRebuild.pass3Sub_spec`: paired `Pass3SubPre` and `Memory.FramedTriple`
  (`cost ≤ 48 + 76 * len`) certificate for `pass3SubGenProg`.

## Implementation notes

* Also exposes the footprint-disjointness helpers `SubtreeRebuild.pass3SubNodeFp_port_empty`,
  `SubtreeRebuild.pass3SubRootFp_disj_node`, and `SubtreeRebuild.pass3SubFp_notMem_rootMeta_of_lt`
  for reuse across sibling subtree-rebuild framing modules.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Footprint, Bundled Postcondition, and `coreView` Framing -/

/-- `CoreRegion` write footprint of `pass3SubGenProg`: at `ℓ₀ = 1`, `pass3SubRootFp h u₁` (root
`u₁`'s `.keys` and `.quots` slots plus `rootPoolValSpan h`); for every node `(j, v)`
(`2 ≤ j ≤ depth`) in `InSubtree ℓ₀ u₀`, `pass3SubNodeFp h j v.val` (`.payload` plus `.nodeMeta`
when `j < depth` or `.spillHdr` when `j = depth`). -/
@[expose] def pass3SubFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (u₁ : ℕ) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    (ℓ₀ = 1 ∧ i ∈ (pass3SubRootFp h u₁).bits rg) ∨
    (∃ j, 2 ≤ j ∧ j ≤ P.depth ∧ ∃ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v ∧
      i ∈ (pass3SubNodeFp h j v.val).bits rg), ∅⟩

/-- Postcondition of `pass3Sub_spec`, exporting the level-1 `readRootQuot`, `vals'`, and key
injectivity bounds on `[0, c1)` that directly feed downstream level-1 root finalization, alongside
`InnerTableRep` for every subtree inner node and `SplitLeafRep` for every subtree leaf. -/
structure Pass3SubPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len c1 : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (valOf : Fin len → Fin V)
    (leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      Finset (Fin (leafU (canonicalSchedule h))))
    (s₀ t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- All bit changes on `coreView` lie inside `pass3SubFp h ℓ₀ u₀ u₁`. -/
  modifies : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁)
    (coreView h w base s₀.mem) (coreView h w base t.mem)
  /-- Total level-1 forest potential is unchanged. -/
  forestPot_eq : rootForestPot (canonicalTreeLayout h w base).fe t.mem =
    rootForestPot (canonicalTreeLayout h w base).fe s₀.mem
  /-- Shared root-pool potential is unchanged for every count vector `cnts'`. -/
  poolPot_eq : ∀ cnts',
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' t.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' s₀.mem
  /-- Raw shared-pool invariant and materialized level-1 root slots (when `ℓ₀ = 1`). -/
  root_post :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w base).fe
    let qB := P.idBits ℓ₀ / 4
    ∃ vals',
      RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vals' t.mem ∧
      (∀ u, u ≠ u₁ → ∀ s, vals' u s = rawVals u s) ∧
      (2 ≤ ℓ₀ → vals' = rawVals) ∧
      (ℓ₀ = 1 →
        (∀ i : Fin len,
          let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
          slotCodeLevel qB it.f1 = 1 →
            readRootKey fe t.mem u₁ (slotCodeSlot qB it.f1) = it.f0 ∧
            readRootQuot fe t.mem u₁ (slotCodeSlot qB it.f1) = it.f2 ∧
            vals' u₁ (slotCodeSlot qB it.f1) = (valOf i).val) ∧
        (∀ s < c1, readRootQuot fe t.mem u₁ s < P.quotUniv 1) ∧
        (∀ s < c1, vals' u₁ s < V) ∧
        (∀ s₁ < c1, ∀ s₂ < c1,
          readRootKey fe t.mem u₁ s₁ = readRootKey fe t.mem u₁ s₂ → s₁ = s₂))
  /-- Every inner node in the subtree satisfies `InnerTableRep` with matching domain and queries. -/
  inner_post :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∀ j, 2 ≤ j → j < P.depth → ∀ v : Fin (P.numNodes j), P.InSubtree ℓ₀ u₀ j v →
      ∃ tbl : StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound,
        InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
          (P.quotUniv j) P.valBound tbl t.mem ∧
        (∀ k : Fin (2 ^ P.idBits j), k ∈ tbl.tableMeta.dom ↔
          ∃ i : Fin len,
            let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
            slotCodeLevel qB it.f1 = j ∧ it.f3 = v.val ∧ it.f0 = k.val) ∧
        (∀ i : Fin len,
          let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
          slotCodeLevel qB it.f1 = j → it.f3 = v.val → ∀ hk : it.f0 < 2 ^ P.idBits j,
            (tbl.query ⟨it.f0, hk⟩).map (fun qv => (qv.1.val, qv.2.val)) =
              some (it.f2, (valOf i).val))
  /-- Every leaf in the subtree satisfies `SplitLeafRep` with matching `activeSet` and
  `queryFin`. -/
  leaf_post :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let qB := P.idBits ℓ₀ / 4
    ∀ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v →
      ∃ enc : Minimap.FixedEncoded (leafU P) (leafN P) (P.quotUniv P.depth * P.valBound),
        SplitLeafRep tl.leafStageEnv tl.sp.memBits (P.quotUniv P.depth) P.valBound
          scheme v.val enc t.mem ∧
        Minimap.activeSet enc = leafSet v ∧
        (∀ i : Fin len,
          let it := readItemTuple (canonicalItemBuf h w base) s₀.mem i.val
          slotCodeLevel qB it.f1 = P.depth → it.f3 = v.val → ∀ hk : it.f0 < leafU P,
            (Minimap.queryFin scheme enc ⟨it.f0, hk⟩).map Fin.val =
              some (it.f2 * V + (valOf i).val))

section Frames

variable {U V n R p_min q_min p_max q_max : ℕ}

private def P3OtherNodes (h : ValidRegime U V n R p_min q_min p_max q_max) (w base j u : ℕ)
    (s t : Memory.State) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  (∀ j', 2 ≤ j' → j' < P.depth → ∀ u' < P.numNodes j', (j' ≠ j ∨ u' ≠ u) →
    let ie := nodeInnerTableEnv h w tl.mm.streamBase j' u'
    readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w t.mem =
      readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w s.mem ∧
    ∀ o wd, ie.payloadBitOff ≤ o → o + wd ≤ ie.payloadBitOff + innerPayloadBits ie →
      readBitsAt ie.streamBase o wd w t.mem = readBitsAt ie.streamBase o wd w s.mem) ∧
  (∀ u' < P.numNodes P.depth, (P.depth ≠ j ∨ u' ≠ u) →
    readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u')
      (leafSpillHdrBitsOf P) w t.mem =
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u')
        (leafSpillHdrBitsOf P) w s.mem ∧
    ∀ o wd, leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u' ≤ o →
      o + wd ≤ leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u' + leafN P * tl.sp.memBits →
      readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem)

private theorem p3s_read_in_nodeSpan {w base ℓ u off k : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s s' : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w s')
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base s'.mem))
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes ℓ) (f : NodeSlot)
    (hlo : coreStreamCut h (nodeSpanWith h .seeds ℓ u f).port.toFin.val +
      (nodeSpanWith h .seeds ℓ u f).off ≤ off)
    (hhi : off + k ≤ coreStreamCut h (nodeSpanWith h .seeds ℓ u f).port.toFin.val +
      (nodeSpanWith h .seeds ℓ u f).off + (nodeSpanWith h .seeds ℓ u f).len)
    (hout : ∀ i ∈ (nodeSpanWith h .seeds ℓ u f).bits,
      i ∉ F.bits (nodeSpanWith h .seeds ℓ u f).port) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s'.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w s.mem :=
  pass3Sub_read_fits h (nodeSpanWith h .seeds ℓ u f).port hwf hwf' hmod
    ((Nat.le_add_right _ _).trans hlo)
    (hhi.trans (nodeSpanWith_fit h (.inl rfl) h2 hℓ hu f))
    fun j hj => hout _ ⟨by omega, by omega⟩

/-- `pass3SubNodeFp` is empty on every `CoreRegion` other than `.innerMeta`, `.sub3`, `.leafSpill`,
and `.valStore`. -/
theorem pass3SubNodeFp_port_empty (h : ValidRegime U V n R p_min q_min p_max q_max)
    (j u : ℕ) {rg : CoreRegion}
    (hne : rg ≠ .innerMeta ∧ rg ≠ .sub3 ∧ rg ≠ .leafSpill ∧ rg ≠ .valStore) (i : ℕ) :
    i ∉ (pass3SubNodeFp h j u).bits rg := by
  obtain ⟨h1, h2, h3, h4⟩ := hne
  rintro ⟨f, hf, hp, _⟩
  rcases hf with rfl | ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · exact h4 (hp.symm.trans (nodeSpan_payload_port h j u))
  · dsimp only [nodeSpanWith] at hp
    by_cases hj3 : 3 ≤ j
    · rw [ite_eq_left hj3] at hp
      exact h2 hp.symm
    · rw [ite_eq_right hj3, ite_eq_left hlt] at hp
      exact h1 hp.symm
  · dsimp only [nodeSpanWith] at hp
    split_ifs at hp <;> exact h3 hp.symm

/-- Every primary-bank node slot `(j, u, f)` is disjoint from `pass3SubRootFp h u₁`. -/
theorem pass3SubRootFp_disj_node (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ j u : ℕ) (f : NodeSlot) {i : ℕ} (hi : i ∈ (nodeSpanWith h .seeds j u f).bits) :
    i ∉ (pass3SubRootFp h u₁).bits (nodeSpanWith h .seeds j u f).port := by
  have hrm : (nodeSpanWith h .seeds j u f).port ≠ .rootMeta := by
    cases f <;> dsimp only [nodeSpanWith] <;> (try split_ifs) <;> (try dsimp only) <;> decide
  rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, hpv⟩)
  · exact hrm hp.symm
  · exact hrm hp.symm
  · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h j u f hp.symm) hpv hi

private theorem p3s_subFp_port_empty (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {rg : CoreRegion}
    (hrg : rg = .tabs ∨ rg = .items ∨ rg = .rootPoolDir) (i : ℕ) :
    i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits rg := by
  rintro (⟨_, ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩⟩ | ⟨j, _, _, v, _, hn⟩)
  · rcases hrg with rfl | rfl | rfl <;> cases hp
  · rcases hrg with rfl | rfl | rfl <;> cases hp
  · rcases hrg with rfl | rfl | rfl <;> cases hp
  · rcases hrg with rfl | rfl | rfl <;>
      exact pass3SubNodeFp_port_empty h j v.val (by decide) i hn

/-- `pass3SubFp` leaves every `.rootMeta` bit strictly below `rootSlicesOff` (the entire level-1
root header array) untouched. -/
theorem pass3SubFp_notMem_rootMeta_of_lt (h : ValidRegime U V n R p_min q_min p_max q_max)
    {ℓ₀ u₁ : ℕ} (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) {i : ℕ}
    (hlt : i < rootSlicesOff (canonicalRootForestEnv h 0 0 0)) :
    i ∉ (pass3SubFp h ℓ₀ u₀ u₁).bits .rootMeta := by
  let fe0 := canonicalRootForestEnv h 0 0 0
  obtain ⟨_, o12, o23, _⟩ := rootOff_le fe0
  rintro (⟨_, ⟨_, hk⟩ | ⟨_, hq⟩ | ⟨hp, _⟩⟩ | ⟨j', _, _, v, _, hn⟩)
  · exact absurd (o12.trans (Nat.le_trans
      (Nat.le_add_right _ (u₁ * (fe0.tableCap1 * fe0.fpBits))) hk.1)) (Nat.not_le.mpr hlt)
  · exact absurd ((o12.trans o23).trans (Nat.le_trans
      (Nat.le_add_right _ (u₁ * (fe0.tableCap1 * fe0.quot1Bits))) hq.1)) (Nat.not_le.mpr hlt)
  · cases hp
  · exact pass3SubNodeFp_port_empty h j' v.val (by decide) i hn

private theorem p3s_otherNodes_of_mod {w base j u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {s t : Memory.State}
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w t)
    (hmod : ModifiesStore F (coreView h w base s.mem) (coreView h w base t.mem))
    (hout : ∀ j' u' f', 2 ≤ j' → j' ≤ (canonicalSchedule h).depth →
      u' < (canonicalSchedule h).numNodes j' → (j' ≠ j ∨ u' ≠ u) →
      ∀ i ∈ (nodeSpanWith h .seeds j' u' f').bits,
        i ∉ F.bits (nodeSpanWith h .seeds j' u' f').port) :
    P3OtherNodes h w base j u s t := by
  let P := canonicalSchedule h
  obtain ⟨hpi, hplf, hps⟩ := pass3Sub_node_spans_eq (w := w) (base := base) h
  refine ⟨fun j' h2' hlt' u' hu' hne => ?_, fun u' hu' hne => ?_⟩
  · obtain ⟨hmo, hml⟩ := nodeSpan_inner_nodeMeta_eq h .seeds w
      (canonicalTreeLayout h w base).mm.streamBase hlt' u'
    obtain ⟨hpo, hpl⟩ := hpi j' u' hlt'
    exact ⟨p3s_read_in_nodeSpan h hwf hwf' hmod h2' hlt'.le hu' .nodeMeta hmo.le
        (congrArg₂ (· + ·) hmo hml).ge (hout j' u' .nodeMeta h2' hlt'.le hu' hne),
      fun _ _ h1 h2 => p3s_read_in_nodeSpan h hwf hwf' hmod h2' hlt'.le hu' .payload
        (hpo.le.trans h1) (h2.trans_eq (congrArg₂ (· + ·) hpo hpl).symm)
        (hout j' u' .payload h2' hlt'.le hu' hne)⟩
  · obtain ⟨hso, hsl⟩ := hps u'
    obtain ⟨hpo, hpl⟩ := hplf u'
    exact ⟨p3s_read_in_nodeSpan h hwf hwf' hmod P.two_le_depth le_rfl hu' .spillHdr hso.le
        (congrArg₂ (· + ·) hso hsl).ge (hout P.depth u' .spillHdr P.two_le_depth le_rfl hu' hne),
      fun _ _ h1 h2 => p3s_read_in_nodeSpan h hwf hwf' hmod P.two_le_depth le_rfl hu' .payload
        (hpo.le.trans h1) (h2.trans_eq (congrArg₂ (· + ·) hpo hpl).symm)
        (hout P.depth u' .payload P.two_le_depth le_rfl hu' hne)⟩

private theorem p3s_node_widen {w base ℓ₀ u₁ j u : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ s t : Memory.State}
    (h2 : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j ⟨u, hu⟩)
    (hwf : Memory.WellFormed w s) (hwf' : Memory.WellFormed w t)
    (hm₀ : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁)
      (coreView h w base s₀.mem) (coreView h w base s.mem))
    (hm : ModifiesStore (pass3SubNodeFp h j u)
      (coreView h w base s.mem) (coreView h w base t.mem)) :
    ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem) (coreView h w base t.mem) ∧
      P3OtherNodes h w base j u s t :=
  ⟨hm₀.trans (hm.mono (fun _ _ hx => .inr ⟨j, h2, hjd, ⟨u, hu⟩, hin, hx⟩) subset_rfl),
    p3s_otherNodes_of_mod h hwf hwf' hm fun _ _ _ h2' hjd' hu' hne _ hi' ⟨_, _, hp, hi⟩ =>
      Set.disjoint_left.mp (nodeSpanWith_disjoint h (.inl rfl) h2 hjd h2' hjd' hu hu'
        (fun heq => by
          rcases Prod.mk.inj heq with ⟨rfl, h2e⟩
          rcases Prod.mk.inj h2e with ⟨rfl, _⟩
          exact hne.elim (fun hx => hx rfl) (fun hx => hx rfl)) hp) hi hi'⟩

private theorem p3s_subFp_keep_static {w base ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s₀ t : Memory.State} (hwf₀ : Memory.WellFormed w s₀) (hwf : Memory.WellFormed w t)
    (hmod : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁)
      (coreView h w base s₀.mem) (coreView h w base t.mem))
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s₀.mem)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s₀.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
      tl.dfs.descFieldBits w P.cap t.mem ∧
    MinimapTablesRep tl.mm (leafX P) scheme t.mem ∧
    (∀ i < workMaxSubtreeItems P,
      readItemTuple (canonicalItemBuf h w base) t.mem i =
        readItemTuple (canonicalItemBuf h w base) s₀.mem i) ∧
    (∀ v : Fin (P.numNodes P.depth),
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val) (leafSubBitsOf P) w t.mem =
        readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv v.val)
          (leafSubBitsOf P) w s₀.mem) := by
  intro P tl
  obtain ⟨hd_lo, hd_hi⟩ := desc_in_tabs P
  obtain ⟨hm_lo, hm_hi⟩ := pass3Sub_mm_in_tabs P
  have htab (o wd : ℕ) (h1 : schemeBitOffOf P ≤ o) (h2 : o + wd ≤ seedRegionOffOf P) :=
    pass3Sub_read_fits h .tabs hwf₀ hwf hmod h1 h2 fun _ _ => p3s_subFp_port_empty h (.inl rfl) _
  refine ⟨hdesc.congr fun o h1 h2 => htab o _ (hd_lo.trans h1) (h2.trans hd_hi),
    hmm.congr fun o wd h1 h2 =>
      htab o wd (hm_lo.trans h1) (h2.trans (hm_hi.trans ((Nat.le_add_right _ _).trans hd_hi))),
    fun i hi => readItemTuple_congr fun o wd h1 h2 => ?_,
    fun v => ?_⟩
  · have hend : itemDoneBitOff (canonicalItemBuf h w base) i ≤ workBucketCntOffOf P := by
      have hw := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P (Nat.succ_le_of_lt hi)
      dsimp only [itemDoneBitOff, canonicalItemBuf, P] at hw ⊢
      rw [Nat.succ_mul] at hw
      omega
    exact pass3Sub_read_fits h .items hwf₀ hwf hmod ((Nat.le_add_right _ _).trans h1)
      (h2.trans hend) fun _ _ => p3s_subFp_port_empty h (.inr (.inl rfl)) _
  · obtain ⟨ho, hl⟩ := nodeSpan_leaf_nodeMeta_eq h .seeds w base v
    refine p3s_read_in_nodeSpan h hwf₀ hwf hmod P.two_le_depth le_rfl v.isLt .nodeMeta
      ho.le (congrArg₂ (· + ·) ho hl).ge fun x hx hm => ?_
    rcases hm with ⟨_, hr⟩ | ⟨j, h2, hjd, v', _, f, hf, hp, hi⟩
    · exact pass3SubRootFp_disj_node h u₁ P.depth v.val .nodeMeta hx hr
    · exact Set.disjoint_left.mp (nodeSpanWith_disjoint h (.inl rfl) h2 hjd P.two_le_depth le_rfl
        v'.isLt v.isLt (fun heq => by
          rcases Prod.mk.inj heq with ⟨rfl, h2e⟩
          rcases Prod.mk.inj h2e with ⟨_, rfl⟩
          rcases hf with h1 | ⟨hlt, _⟩ | ⟨_, h1⟩
          · cases h1
          · exact Nat.lt_irrefl _ hlt
          · cases h1) hp) hi hx

private theorem p3s_subFp_pots {w base ℓ₀ u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {s₀ t : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hwf : Memory.WellFormed w t)
    (hmod : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁)
      (coreView h w base s₀.mem) (coreView h w base t.mem)) :
    let fe := (canonicalTreeLayout h w base).fe
    rootForestPot fe t.mem = rootForestPot fe s₀.mem ∧
    ∀ cnts', rootPoolPot (rootPoolEnv fe) cnts' t.mem =
      rootPoolPot (rootPoolEnv fe) cnts' s₀.mem := by
  intro fe
  let fe0 := canonicalRootForestEnv h 0 0 0
  obtain ⟨_, h12, h23, h34, _, _, _, _, _, _, h2n⟩ := rootOff_le fe
  obtain ⟨hs, _, _, _⟩ := rootOff_shift h w (canonicalTreeLayout h w base).mm.streamBase
    (forestBitOffOf (canonicalSchedule h))
  have hdir (o : ℕ) (h1 : rootPoolOff fe ≤ o) (h2 : o + fe.ptrBits ≤ rootPoolValOff fe) :
      readBitsAt fe.streamBase o fe.ptrBits fe.w t.mem =
        readBitsAt fe.streamBase o fe.ptrBits fe.w s₀.mem :=
    pass3Sub_read_fits h .rootPoolDir hwf₀ hwf hmod h1 h2
      fun _ _ => p3s_subFp_port_empty h (.inr (.inr rfl)) _
  refine ⟨rootForestPot_eq_of_hdr_dir (fun o h1 h2 => ?_) hdir,
    fun _ => Finset.sum_congr rfl fun u hu => congrArg (rootSlabPot _ _) <|
      hdir _ (Nat.le_add_right _ _) (show rootPoolOff fe + (2 + u) * fe.ptrBits + fe.ptrBits ≤
        rootPoolValOff fe from (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
            ((Nat.add_lt_add_left (Finset.mem_range.mp hu) 2).trans_le h2n)) _))⟩
  refine pass3Sub_read_fits h .rootMeta hwf₀ hwf hmod h1 (h2.trans (h12.trans (h23.trans h34)))
    fun j hj hm => ?_
  have hlt : o + j - coreStreamCut h CoreRegion.rootMeta.toFin.val < rootSlicesOff fe0 := by
    change forestBitOffOf (canonicalSchedule h) ≤ o at h1
    change rootSlicesOff fe = forestBitOffOf (canonicalSchedule h) + rootSlicesOff fe0 at hs
    change o + j - forestBitOffOf (canonicalSchedule h) < rootSlicesOff fe0
    omega
  exact pass3SubFp_notMem_rootMeta_of_lt h _ hlt hm

end Frames

/-! ## Section 2: Loop Invariant and Preservation Helpers -/

section Loop

variable {U V n R p_min q_min p_max q_max w base ℓ₀ u₁ len opMode c1 : ℕ}
variable {h : ValidRegime U V n R p_min q_min p_max q_max}
variable {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
variable {scheme :
  DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
variable {cnts : ℕ → ℕ} {rawVals : ℕ → ℕ → ℕ} {valOf : Fin len → Fin V}
variable {leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
  Finset (Fin (leafU (canonicalSchedule h)))}
variable {s₀ : Memory.State}

private abbrev p3s_it (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (s₀ : Memory.State) (i : Fin len) : ItemTuple :=
  readItemTuple (canonicalItemBuf h w base) s₀.mem i.val

private def P3PoolInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len : ℕ) (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (valOf : Fin len → Fin V)
    (s₀ : Memory.State) (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let fe := (canonicalTreeLayout h w base).fe
  let qB := (canonicalSchedule h).idBits ℓ₀ / 4
  ∃ vs,
    RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vs mem ∧
    (∀ u, u ≠ u₁ → ∀ sl, vs u sl = rawVals u sl) ∧
    (2 ≤ ℓ₀ → vs = rawVals) ∧
    (∀ i : Fin len, i.val < k → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = 1 →
      readRootKey fe mem u₁ (slotCodeSlot qB (p3s_it h w base s₀ i).f1) =
        (p3s_it h w base s₀ i).f0 ∧
      readRootQuot fe mem u₁ (slotCodeSlot qB (p3s_it h w base s₀ i).f1) =
        (p3s_it h w base s₀ i).f2 ∧
      vs u₁ (slotCodeSlot qB (p3s_it h w base s₀ i).f1) = (valOf i).val) ∧
    (∀ i : Fin len, k ≤ i.val → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = 1 →
      vs u₁ (slotCodeSlot qB (p3s_it h w base s₀ i).f1) =
        rawVals u₁ (slotCodeSlot qB (p3s_it h w base s₀ i).f1))

private def P3InnerNodeInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ len : ℕ) (valOf : Fin len → Fin V) (s₀ : Memory.State)
    (j u k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let qB := (canonicalSchedule h).idBits ℓ₀ / 4
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
  (∀ i : Fin len, i.val < k → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j →
    (p3s_it h w base s₀ i).f3 = u →
    let sc := slotCodeSlot qB (p3s_it h w base s₀ i).f1
    laneGet (ie.idBits + 4) (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w mem) sc =
      (p3s_it h w base s₀ i).f0 + 1 ∧
    readBitsAt ie.streamBase (ie.payloadBitOff + sc * innerSlotBits ie) ie.quotBits w mem =
      (p3s_it h w base s₀ i).f2 ∧
    readBitsAt ie.streamBase (ie.payloadBitOff + sc * innerSlotBits ie + ie.quotBits)
      ie.valBits w mem = (valOf i).val) ∧
  (∀ sl < ie.cap,
    (∀ i : Fin len, i.val < k → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j →
      (p3s_it h w base s₀ i).f3 = u → slotCodeSlot qB (p3s_it h w base s₀ i).f1 ≠ sl) →
    laneGet (ie.idBits + 4) (readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w mem) sl =
      0 ∧
    readBitsAt ie.streamBase (ie.payloadBitOff + sl * innerSlotBits ie + ie.quotBits)
      (valLowBitsOf h) w mem =
      readBitsAt ie.streamBase (ie.payloadBitOff + sl * innerSlotBits ie + ie.quotBits)
        (valLowBitsOf h) w s₀.mem)

private def P3LeafNodeInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ len : ℕ) (valOf : Fin len → Fin V)
    (S : Finset (Fin (leafU (canonicalSchedule h)))) (s₀ : Memory.State)
    (u k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let mSp := tl.sp.memBits
  let qB := P.idBits ℓ₀ / 4
  ∃ (hcard : S.card = leafN P) (sv : Fin (leafN P) → Fin (leafSpillRadix P)),
    readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u)
      (leafSpillHdrBitsOf P) w mem = (finFunctionFinEquiv sv).val ∧
    (∀ i : Fin len, i.val < k → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = P.depth →
      (p3s_it h w base s₀ i).f3 = u →
      ∀ (hk0 : (p3s_it h w base s₀ i).f0 < leafU P)
        (hq : (p3s_it h w base s₀ i).f2 < P.quotUniv P.depth)
        (hmem : (⟨(p3s_it h w base s₀ i).f0, hk0⟩ : Fin (leafU P)) ∈ S),
        let enc := Spillover.encode (leafN P)
          (pass3SubPackQV h (p3s_it h w base s₀ i).f2 (valOf i) hq)
        sv ((S.orderIsoOfFin hcard).symm ⟨⟨(p3s_it h w base s₀ i).f0, hk0⟩, hmem⟩) = enc.1 ∧
        readLeafSlotVal tl.mm.streamBase
          (leafSlotsBitOff tl.leafStageEnv mSp u +
            slotCodeSlot qB (p3s_it h w base s₀ i).f1 * mSp) mSp w mem = enc.2.val) ∧
    (∀ i : Fin len, k ≤ i.val → slotCodeLevel qB (p3s_it h w base s₀ i).f1 = P.depth →
      (p3s_it h w base s₀ i).f3 = u →
      ∀ (hk0 : (p3s_it h w base s₀ i).f0 < leafU P)
        (hmem : (⟨(p3s_it h w base s₀ i).f0, hk0⟩ : Fin (leafU P)) ∈ S),
        (sv ((S.orderIsoOfFin hcard).symm ⟨⟨(p3s_it h w base s₀ i).f0, hk0⟩, hmem⟩)).val = 0 ∧
        readBitsAt tl.mm.streamBase
          (leafSlotsBitOff tl.leafStageEnv mSp u +
            slotCodeSlot qB (p3s_it h w base s₀ i).f1 * mSp) (valLowBitsOf h) w mem =
          readBitsAt tl.mm.streamBase
            (leafSlotsBitOff tl.leafStageEnv mSp u +
              slotCodeSlot qB (p3s_it h w base s₀ i).f1 * mSp) (valLowBitsOf h) w s₀.mem)

private structure P3SubInv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ len : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (cnts : ℕ → ℕ) (rawVals : ℕ → ℕ → ℕ) (valOf : Fin len → Fin V)
    (leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      Finset (Fin (leafU (canonicalSchedule h))))
    (s₀ : Memory.State) (k : ℕ) (s : Memory.State) : Prop where
  fr : s.frontier = s₀.frontier
  wf : Memory.WellFormed w s
  mod : ModifiesStore (pass3SubFp h ℓ₀ u₀ u₁) (coreView h w base s₀.mem) (coreView h w base s.mem)
  pool : P3PoolInv h w base ℓ₀ u₁ len cnts rawVals valOf s₀ k s.mem
  inner : ∀ j, 2 ≤ j → j < (canonicalSchedule h).depth →
    ∀ v : Fin ((canonicalSchedule h).numNodes j),
      (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      P3InnerNodeInv h w base ℓ₀ len valOf s₀ j v.val k s.mem
  leaf : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
    P3LeafNodeInv h w base ℓ₀ len valOf (leafSet v) s₀ v.val k s.mem

private theorem p3s_root_sc_lt
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {i : Fin len}
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 = 1) :
    ℓ₀ = 1 ∧ slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 < c1 := by
  have hd2 := (canonicalSchedule h).two_le_depth
  dsimp only [p3s_it] at hlc
  rcases ctx.item_place i with ⟨_, hℓ1, hsc⟩ | ⟨h2, _⟩ | ⟨hd, _⟩ | hd
  · exact ⟨hℓ1, hsc⟩
  · omega
  · omega
  · omega

private theorem p3s_inner_sc_lt
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {i : Fin len} {j : ℕ} (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 = j) :
    slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 <
      (canonicalSchedule h).tableCap j := by
  dsimp only [p3s_it] at hlc
  rcases ctx.item_place i with ⟨h1, _⟩ | ⟨_, _, hsc, _⟩ | ⟨hd, _⟩ | hd
  · omega
  · exact hlc ▸ hsc
  · omega
  · omega

private theorem p3s_leaf_place
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {i : Fin len} {v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 =
      (canonicalSchedule h).depth)
    (hf3 : (p3s_it h w base s₀ i).f3 = v.val) :
    ∃ (hk0 : (p3s_it h w base s₀ i).f0 < leafU (canonicalSchedule h))
      (hcard : (leafSet v).card = leafN (canonicalSchedule h))
      (hmem : (⟨(p3s_it h w base s₀ i).f0, hk0⟩ : Fin (leafU (canonicalSchedule h))) ∈ leafSet v),
      slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 =
        (DynamicMatching.matching scheme (leafSet v) hcard.le
          ⟨⟨(p3s_it h w base s₀ i).f0, hk0⟩, hmem⟩).val := by
  have hd2 := (canonicalSchedule h).two_le_depth
  dsimp only [p3s_it] at hlc
  rcases ctx.item_place i with ⟨h1, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hv, hk0, hrest⟩ | hd
  · omega
  · omega
  · have hve : (⟨(p3s_it h w base s₀ i).f3, hv⟩ :
        Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) = v := Fin.ext hf3
    rw [hve] at hrest
    obtain ⟨hcard, hmem, _, hsc⟩ := hrest
    exact ⟨hk0, hcard, hmem, hsc⟩
  · omega

private theorem p3s_leaf_slot_inj
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {i₁ i₂ : Fin len} {v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    (hl₁ : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i₁).f1 =
      (canonicalSchedule h).depth)
    (hl₂ : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i₂).f1 =
      (canonicalSchedule h).depth)
    (hf₁ : (p3s_it h w base s₀ i₁).f3 = v.val) (hf₂ : (p3s_it h w base s₀ i₂).f3 = v.val)
    (hsc : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i₁).f1 =
      slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i₂).f1) :
    i₁ = i₂ := by
  obtain ⟨_, hcard, _, hs₁⟩ := p3s_leaf_place ctx hl₁ hf₁
  obtain ⟨_, _, _, hs₂⟩ := p3s_leaf_place ctx hl₂ hf₂
  have hinj := (DynamicMatching.matching scheme (leafSet v) hcard.le).injective
    (Fin.ext (hs₁.symm.trans (hsc.trans hs₂)))
  exact ctx.leaf_id_inj i₁ i₂ hl₁ hl₂ (hf₁.trans hf₂.symm)
    (congrArg (fun x => x.val.val) hinj)

private theorem p3s_inv_zero
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀) :
    P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ 0 s₀ := by
  refine ⟨rfl, ctx.wf, ModifiesStore.refl _ _,
    ⟨rawVals, ctx.pool_rep, fun _ _ _ => rfl, fun _ => rfl,
      fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ => rfl⟩,
    fun j h2 hlt v hin => ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun sl hsl _ => ?_⟩,
    fun v hin => ?_⟩
  · have hl : _ = ((StorageTableMeta.empty ((canonicalSchedule h).idBits j)
        ((canonicalSchedule h).tableCap j)).slots ⟨sl, hsl⟩).elim 0 (fun k => k.val + 1) :=
      (ctx.inner_empty j h2 hlt v hin).lane_eq ⟨sl, hsl⟩
    rw [StorageTableMeta.slots_empty] at hl
    exact ⟨hl, rfl⟩
  · obtain ⟨hcard, hsp0, _⟩ := ctx.leaf_init v hin
    refine ⟨hcard, fun _ => ⟨0, ctx.mm_rep.spillRadix_pos⟩, ?_,
      fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    rw [hsp0]
    simp only [finFunctionFinEquiv_apply, Nat.zero_mul, Finset.sum_const_zero]

private theorem p3s_keep_pool
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {k : Fin len} {s t : Memory.State}
    (hne : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 ≠ 1)
    (hfo : ∀ o wd, forestBitOffOf (canonicalSchedule h) ≤ o → o + wd ≤ payloadBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s.mem)
    (hp : P3PoolInv h w base ℓ₀ u₁ len cnts rawVals valOf s₀ k.val s.mem) :
    P3PoolInv h w base ℓ₀ u₁ len cnts rawVals valOf s₀ (k.val + 1) t.mem := by
  let fe := (canonicalTreeLayout h w base).fe
  let pe := rootPoolEnv fe
  have hv₀ := canonical_rootForestEnvValid (base := base) h ctx.univ_le ctx.val_lt.le
    ctx.frontier_le
  obtain ⟨h01, h12, h23, h34, h45, hvp, _⟩ := rootOff_le fe
  have hvp' : rootPoolValOff fe + poolValBits pe = payloadBaseOffOf h := hvp
  obtain ⟨vs, hrep, hsib, hge2, hdone, htodo⟩ := hp
  have hrep' : RootPoolRep (2 ^ fe.valBits) pe cnts vs t.mem :=
    hrep.congr
      (fun idx hidx => hfo _ _
        ((h01.trans (h12.trans (h23.trans h34))).trans (Nat.le_add_right _ _))
        (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hidx) _)).trans
          (hv₀.pool.hdir_val.trans ((Nat.le_add_right _ _).trans_eq hvp'))))
      (fun p hp' => hfo _ _
        ((h01.trans (h12.trans (h23.trans (h34.trans h45)))).trans (Nat.le_add_right _ _))
        (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hp') _)).trans_eq hvp'))
  refine ⟨vs, hrep', hsib, hge2, fun i hi hlc => ?_,
    fun i hi => htodo i (Nat.le_of_succ_le hi)⟩
  have hik : i.val < k.val := by
    by_contra hge
    have heq : i = k := Fin.ext (by omega)
    exact hne (heq ▸ hlc)
  obtain ⟨hℓ1, hsc⟩ := p3s_root_sc_lt ctx hlc
  have hu := ctx.root_lt hℓ1
  have hsc_tc : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 <
      fe.tableCap1 :=
    (hsc.trans_le (ctx.c1_le hℓ1)).trans_le
      (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots hu)).1
  have hlin : u₁ * fe.tableCap1 +
      slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 <
      fe.numRoots * fe.tableCap1 :=
    Nat.mul_comm u₁ fe.tableCap1 ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hsc_tc
  obtain ⟨hkr, hqr, hvr⟩ := hdone i hik hlc
  have hp_end : rootPoolOff fe ≤ payloadBaseOffOf h :=
    h45.trans ((Nat.le_add_right _ _).trans_eq hvp')
  exact ⟨(hfo _ _ ((h01.trans h12).trans (Nat.le_add_right _ _))
      (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlin) _)).trans (h34.trans hp_end))).trans hkr,
    (hfo _ _ ((h01.trans (h12.trans h23)).trans (Nat.le_add_right _ _))
      (((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlin) _)).trans hp_end)).trans hqr,
    hvr⟩

private theorem p3s_keep_inner_node
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {k : Fin len} {j u : ℕ} {s t : Memory.State}
    (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hne : j ≠ slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 ∨
      u ≠ (p3s_it h w base s₀ k).f3)
    (hm : let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
      readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w t.mem =
        readBitsAt ie.streamBase ie.metaBitOff (innerMetaBits ie) w s.mem)
    (hp : let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
      ∀ o wd, ie.payloadBitOff ≤ o → o + wd ≤ ie.payloadBitOff + innerPayloadBits ie →
        readBitsAt ie.streamBase o wd w t.mem = readBitsAt ie.streamBase o wd w s.mem)
    (hinv : P3InnerNodeInv h w base ℓ₀ len valOf s₀ j u k.val s.mem) :
    P3InnerNodeInv h w base ℓ₀ len valOf s₀ j u (k.val + 1) t.mem := by
  dsimp only at hm hp
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
  have hsb : innerSlotBits ie = ie.quotBits + ie.valBits := rfl
  have hlv : valLowBitsOf h ≤ ie.valBits := (valLowBitsOf_le h).1
  dsimp only [ie] at hsb hlv
  obtain ⟨hdone, hfree⟩ := hinv
  refine ⟨fun i hi hlc hf3 => ?_, fun sl hsl hno => ?_⟩
  · have hik : i.val < k.val := by
      by_contra hge
      have heq : i = k := Fin.ext (by omega)
      exact hne.elim (fun hx => hx (heq ▸ hlc).symm) (fun hx => hx (heq ▸ hf3).symm)
    have hsm : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 *
        innerSlotBits ie + innerSlotBits ie ≤ innerPayloadBits ie :=
      Cslib.Tactic.StrideOmega.mul_add_le_of_lt (p3s_inner_sc_lt ctx h2 hlt hlc)
    dsimp only [ie] at hsm
    obtain ⟨hl, hq, hv⟩ := hdone i hik hlc hf3
    exact ⟨hm ▸ hl, (hp _ _ (by omega) (by omega)).trans hq,
      (hp _ _ (by omega) (by omega)).trans hv⟩
  · have hsm : sl * innerSlotBits ie + innerSlotBits ie ≤ innerPayloadBits ie :=
      Cslib.Tactic.StrideOmega.mul_add_le_of_lt hsl
    dsimp only [ie] at hsm
    obtain ⟨hl, hlo⟩ := hfree sl hsl fun i hi => hno i (Nat.lt_succ_of_lt hi)
    exact ⟨hm ▸ hl, (hp _ _ (by omega) (by omega)).trans hlo⟩

private theorem p3s_keep_leaf_node
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {k : Fin len} {v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    {s t : Memory.State}
    (hne : (canonicalSchedule h).depth ≠
        slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 ∨
      v.val ≠ (p3s_it h w base s₀ k).f3)
    (hh : let tl := canonicalTreeLayout h w base
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv v.val)
        (leafSpillHdrBitsOf (canonicalSchedule h)) w t.mem =
        readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv v.val)
          (leafSpillHdrBitsOf (canonicalSchedule h)) w s.mem)
    (hp : let tl := canonicalTreeLayout h w base
      ∀ o wd, leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val ≤ o →
        o + wd ≤ leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val +
          leafN (canonicalSchedule h) * tl.sp.memBits →
        readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w s.mem)
    (hinv : P3LeafNodeInv h w base ℓ₀ len valOf (leafSet v) s₀ v.val k.val s.mem) :
    P3LeafNodeInv h w base ℓ₀ len valOf (leafSet v) s₀ v.val (k.val + 1) t.mem := by
  dsimp only at hh hp
  let mSp := (canonicalTreeLayout h w base).sp.memBits
  have hlv : valLowBitsOf h ≤ mSp := (valLowBitsOf_le h).2
  have hsm_of {i : Fin len}
      (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 =
        (canonicalSchedule h).depth)
      (hf3 : (p3s_it h w base s₀ i).f3 = v.val) :
      slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 *
        mSp + mSp ≤ leafN (canonicalSchedule h) * mSp := by
    obtain ⟨_, _, _, hsc⟩ := p3s_leaf_place ctx hlc hf3
    exact Cslib.Tactic.StrideOmega.mul_add_le_of_lt (hsc ▸ Fin.isLt _)
  dsimp only [mSp] at hlv hsm_of
  obtain ⟨hcard, sv, hacc, hdone, htodo⟩ := hinv
  refine ⟨hcard, sv, hh.trans hacc, fun i hi hlc hf3 hk0 hq hmem => ?_,
    fun i hi hlc hf3 hk0 hmem => ?_⟩
  · have hik : i.val < k.val := by
      by_contra hge
      have heq : i = k := Fin.ext (by omega)
      exact hne.elim (fun hx => hx (heq ▸ hlc).symm) (fun hx => hx (heq ▸ hf3).symm)
    have hsm := hsm_of hlc hf3
    obtain ⟨hsv, hsl⟩ := hdone i hik hlc hf3 hk0 hq hmem
    refine ⟨hsv, ?_⟩
    dsimp only [readLeafSlotVal] at hsl ⊢
    rwa [readLeafSlot_congr fun _ _ ⟨_, _⟩ => hp _ _ (by omega) (by omega)]
  · have hsm := hsm_of hlc hf3
    obtain ⟨hsv0, hlo⟩ := htodo i (Nat.le_of_succ_le hi) hlc hf3 hk0 hmem
    exact ⟨hsv0, (hp _ _ (by omega) (by omega)).trans hlo⟩

/-! ## Section 3: Four-Branch Invariant Steps -/

private theorem p3s_step_root
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (k : Fin len) (s : Memory.State)
    (hinv : P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ k.val s)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 = 1)
    (hℓ1 : ℓ₀ = 1) :
    let fe := (canonicalTreeLayout h w base).fe
    let it := p3s_it h w base s₀ k
    let sc := slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) it.f1
    ∃ vs, RootPoolRep (2 ^ fe.valBits) (rootPoolEnv fe) cnts vs s.mem ∧
      (opMode ≠ 0 → vs u₁ sc % 2 ^ valLowBitsOf h = (valOf k).val % 2 ^ valLowBitsOf h) ∧
      ∀ t, Pass3SubRootEffect h w base u₁ sc it.f0 it.f2 (valOf k).val cnts vs s t →
        P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ (k.val + 1) t := by
  intro fe it sc
  have hd2 := (canonicalSchedule h).two_le_depth
  obtain ⟨vs, hrep, hsib, _, hdone, htodo⟩ := hinv.pool
  refine ⟨vs, hrep, fun hop => by
      rw [htodo k le_rfl hlc]
      exact (ctx.item_low k hop).1 hlc,
    fun t ⟨hft, hwft, hmt, hrep', hkr, hqr, hoth⟩ => ?_⟩
  have hon := p3s_otherNodes_of_mod (j := 1) (u := 0) h hinv.wf hwft hmt
    fun _ _ f' _ _ _ _ _ hi' => pass3SubRootFp_disj_node h u₁ _ _ f' hi'
  refine ⟨hft.trans hinv.fr, hwft,
    hinv.mod.trans (hmt.mono (fun _ _ hx => .inl ⟨hℓ1, hx⟩) subset_rfl), ?_, ?_, ?_⟩
  · refine ⟨_, hrep', fun u hu sl => by
        rw [Function.update_of_ne hu]
        exact hsib u hu sl,
      fun _ => by omega, fun i hi hli => ?_, fun i hi hli => ?_⟩
    · by_cases heq : i = k
      · subst heq
        exact ⟨hkr, hqr, by rw [Function.update_self, Function.update_self]⟩
      · have hik : i.val < k.val := by
          have : i.val ≠ k.val := fun hx => heq (Fin.ext hx)
          omega
        have hsne : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4)
            (p3s_it h w base s₀ i).f1 ≠ sc :=
          fun hx => heq (ctx.root_inj i k hli hlc (.inl hx))
        have hu := ctx.root_lt hℓ1
        have hsi_tc := ((p3s_root_sc_lt ctx hli).2.trans_le (ctx.c1_le hℓ1)).trans_le
          (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots hu)).1
        obtain ⟨ok, oq⟩ := hoth _ hsi_tc hsne
        obtain ⟨dk, dq, dv⟩ := hdone i hik hli
        refine ⟨ok.trans dk, oq.trans dq, ?_⟩
        rw [Function.update_self, Function.update_of_ne hsne]
        exact dv
    · have hsne : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4)
          (p3s_it h w base s₀ i).f1 ≠ sc := fun hx => by
        have heq := congrArg Fin.val (ctx.root_inj i k hli hlc (.inl hx))
        omega
      rw [Function.update_self, Function.update_of_ne hsne]
      exact htodo i (Nat.le_of_succ_le hi) hli
  · intro j h2 hlt v hin
    obtain ⟨hm, hp⟩ := hon.1 j h2 hlt v.val v.isLt (.inl (by omega))
    exact p3s_keep_inner_node ctx h2 hlt (.inl (by omega)) hm hp (hinv.inner j h2 hlt v hin)
  · intro v hin
    obtain ⟨hh, hp⟩ := hon.2 v.val v.isLt (.inl (by omega))
    exact p3s_keep_leaf_node (v := v) ctx (.inl (by omega)) hh hp (hinv.leaf v hin)

private theorem p3s_step_inner
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (k : Fin len) (s : Memory.State)
    (hinv : P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ k.val s)
    (h2 : 2 ≤ slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1)
    (hlt : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 <
      (canonicalSchedule h).depth)
    (hsc : slotCodeSlot ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 <
      (canonicalSchedule h).tableCap
        (slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1))
    (hv : (p3s_it h w base s₀ k).f3 < (canonicalSchedule h).numNodes
      (slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀
      (slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1)
      ⟨(p3s_it h w base s₀ k).f3, hv⟩) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let it := p3s_it h w base s₀ k
    let lc := slotCodeLevel (P.idBits ℓ₀ / 4) it.f1
    let sc := slotCodeSlot (P.idBits ℓ₀ / 4) it.f1
    let ie := nodeInnerTableEnv h w tl.mm.streamBase lc it.f3
    (opMode ≠ 0 → readBitsAt ie.streamBase
      (ie.payloadBitOff + sc * (ie.quotBits + ie.valBits) + ie.quotBits)
      (valLowBitsOf h) w s.mem = (valOf k).val % 2 ^ valLowBitsOf h) ∧
    ∀ t, Pass3SubInnerEffect h w base lc it.f3 sc it.f0 it.f2 (valOf k).val s t →
      P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ (k.val + 1) t := by
  intro P tl it lc sc ie
  obtain ⟨hdone, hfree⟩ := hinv.inner lc h2 hlt ⟨it.f3, hv⟩ hin
  refine ⟨fun hop => ?_, fun t ⟨hft, hwft, hmt, hfo, hmw, hqr, hvr, hoth⟩ => ?_⟩
  · obtain ⟨_, hlo_in, _⟩ := ctx.item_low k hop
    exact (hfree sc hsc fun i hi hli hfi hsi => by
      have heq := congrArg Fin.val
        (ctx.inner_inj i k (h2.trans_eq hli.symm) (hli.trans_lt hlt) hli hfi (.inl hsi))
      omega).2.trans (hlo_in h2 hlt)
  obtain ⟨hm', hon⟩ := p3s_node_widen h h2 hlt.le hv hin hinv.wf hwft hinv.mod hmt
  refine ⟨hft.trans hinv.fr, hwft, hm', p3s_keep_pool ctx (by omega) hfo hinv.pool, ?_, ?_⟩
  · intro j h2' hlt' v hin'
    by_cases heq : j = lc ∧ v.val = it.f3
    · rcases heq with ⟨rfl, hvu⟩
      rw [hvu]
      have hk1 : it.f0 + 1 < 2 ^ (ie.idBits + 4) := by
        have hf0 : it.f0 < 2 ^ P.idBits lc := (ctx.item_fields k hlt.le).1
        have hpow : 2 ^ (P.idBits lc + 4) = 2 ^ P.idBits lc * 16 := Nat.pow_add _ _ _
        change it.f0 + 1 < 2 ^ (P.idBits lc + 4)
        omega
      refine ⟨fun i hi hli hfi => ?_, fun sl hsl hno => ?_⟩
      · by_cases hik_eq : i = k
        · subst hik_eq
          exact ⟨by rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_left rfl], hqr, hvr⟩
        · have hik := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun hx => hik_eq (Fin.ext hx))
          have hsne : slotCodeSlot (P.idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 ≠ sc :=
            fun hx => hik_eq (ctx.inner_inj i k (h2.trans_eq hli.symm) (hli.trans_lt hlt)
              hli hfi (.inl hx))
          have hsi := p3s_inner_sc_lt ctx h2 hlt hli
          obtain ⟨dl, dq, dv⟩ := hdone i hik hli hfi
          refine ⟨?_,
            (hoth _ hsi hsne _ _ le_rfl (Nat.add_le_add_left (Nat.le_add_right _ _) _)).trans dq,
            (hoth _ hsi hsne _ _ (Nat.le_add_right _ _) (Nat.add_assoc _ _ _).le).trans dv⟩
          rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_right hsne]
          exact dl
      · have hsne : sl ≠ sc := (hno k (Nat.lt_succ_self _) rfl rfl).symm
        obtain ⟨fl, flo⟩ := hfree sl hsl fun i hi => hno i (Nat.lt_succ_of_lt hi)
        refine ⟨?_, (hoth sl hsl hsne _ _ (Nat.le_add_right _ _) ((Nat.add_assoc _ _ _).le.trans
          (Nat.add_le_add_left (Nat.add_le_add_left (valLowBitsOf_le h).1 _) _))).trans flo⟩
        rw [hmw, laneGet_wordUpdateAt hk1, ite_eq_right hsne]
        exact fl
    · have hne : j ≠ lc ∨ v.val ≠ it.f3 := not_and_or.mp heq
      obtain ⟨hm, hp⟩ := hon.1 j h2' hlt' v.val v.isLt hne
      exact p3s_keep_inner_node ctx h2' hlt' hne hm hp (hinv.inner j h2' hlt' v hin')
  · intro v hin'
    obtain ⟨hh, hp⟩ := hon.2 v.val v.isLt (.inl hlt.ne')
    exact p3s_keep_leaf_node (v := v) ctx (.inl hlt.ne') hh hp (hinv.leaf v hin')

private theorem p3s_step_leaf
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (k : Fin len) (s : Memory.State)
    (hinv : P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ k.val s)
    (hlc : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4) (p3s_it h w base s₀ k).f1 =
      (canonicalSchedule h).depth)
    (hv : (p3s_it h w base s₀ k).f3 < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hk0 : (p3s_it h w base s₀ k).f0 < leafU (canonicalSchedule h))
    (hq : (p3s_it h w base s₀ k).f2 < (canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
    (hcard : (leafSet ⟨(p3s_it h w base s₀ k).f3, hv⟩).card = leafN (canonicalSchedule h))
    (hmem : (⟨(p3s_it h w base s₀ k).f0, hk0⟩ : Fin (leafU (canonicalSchedule h))) ∈
      leafSet ⟨(p3s_it h w base s₀ k).f3, hv⟩)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth
      ⟨(p3s_it h w base s₀ k).f3, hv⟩) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let mSp := tl.sp.memBits
    let it := p3s_it h w base s₀ k
    let sc := slotCodeSlot (P.idBits ℓ₀ / 4) it.f1
    let r := ((leafSet ⟨it.f3, hv⟩).orderIsoOfFin hcard).symm ⟨⟨it.f0, hk0⟩, hmem⟩
    let enc := Spillover.encode (leafN P) (pass3SubPackQV h it.f2 (valOf k) hq)
    ∃ sv : Fin (leafN P) → Fin (leafSpillRadix P),
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv it.f3)
        (leafSpillHdrBitsOf P) w s.mem = (finFunctionFinEquiv sv).val ∧
      (sv r).val = 0 ∧
      (opMode ≠ 0 → readBitsAt tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv mSp it.f3 + sc * mSp)
        (valLowBitsOf h) w s.mem = (valOf k).val % 2 ^ valLowBitsOf h) ∧
      ∀ t, Pass3SubLeafEffect h w base it.f3 sc
        (finFunctionFinEquiv (Function.update sv r enc.1)).val enc.2.val s t →
        P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀ (k.val + 1) t := by
  intro P tl mSp it sc r enc
  let vk : Fin (P.numNodes P.depth) := ⟨it.f3, hv⟩
  have hd2 := (canonicalSchedule h).two_le_depth
  have hlv : valLowBitsOf h ≤ mSp := (valLowBitsOf_le h).2
  obtain ⟨_, sv, hacc, hdone, htodo⟩ := hinv.leaf vk hin
  obtain ⟨hsv0, hlo_k⟩ := htodo k le_rfl hlc rfl hk0 hmem
  have hdisj (i : Fin len) (hne : i ≠ k)
      (hli : slotCodeLevel (P.idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 = P.depth)
      (hfi : (p3s_it h w base s₀ i).f3 = it.f3)
      (hki : (p3s_it h w base s₀ i).f0 < leafU P)
      (hmi : (⟨(p3s_it h w base s₀ i).f0, hki⟩ : Fin (leafU P)) ∈ leafSet vk) :
      ((leafSet vk).orderIsoOfFin hcard).symm ⟨⟨(p3s_it h w base s₀ i).f0, hki⟩, hmi⟩ ≠ r ∧
      slotCodeSlot (P.idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 < leafN P ∧
      slotCodeSlot (P.idBits ℓ₀ / 4) (p3s_it h w base s₀ i).f1 ≠ sc := by
    obtain ⟨_, _, _, hsi⟩ := p3s_leaf_place (v := vk) ctx hli hfi
    exact ⟨fun hr => hne (ctx.leaf_id_inj i k hli hlc hfi
        (congrArg (fun x => x.val.val) (((leafSet vk).orderIsoOfFin hcard).symm.injective hr))),
      hsi ▸ Fin.isLt _,
      fun hs => hne (p3s_leaf_slot_inj (v := vk) ctx hli hlc hfi rfl hs)⟩
  refine ⟨sv, hacc, hsv0, fun hop => ?_, fun t ⟨hft, hwft, hmt, hfo, hsp, hsl, hoth⟩ => ?_⟩
  · obtain ⟨_, _, hlo_lf⟩ := ctx.item_low k hop
    exact hlo_k.trans (hlo_lf hlc)
  obtain ⟨hm', hon⟩ := p3s_node_widen h hd2 le_rfl hv hin hinv.wf hwft hinv.mod hmt
  refine ⟨hft.trans hinv.fr, hwft, hm', p3s_keep_pool ctx (by omega) hfo hinv.pool, ?_, ?_⟩
  · intro j h2' hlt' v hin'
    obtain ⟨hm, hp⟩ := hon.1 j h2' hlt' v.val v.isLt (.inl hlt'.ne)
    exact p3s_keep_inner_node ctx h2' hlt' (.inl (hlt'.trans_eq hlc.symm).ne) hm hp
      (hinv.inner j h2' hlt' v hin')
  · intro v hin'
    by_cases hve : v = vk
    · subst hve
      refine ⟨hcard, Function.update sv r enc.1, hsp,
        fun i hi hli hfi hki hqi hmi => ?_, fun i hi hli hfi hki hmi => ?_⟩
      · by_cases heq : i = k
        · subst heq
          exact ⟨Function.update_self r _ sv, hsl⟩
        · have hik : i.val < k.val := by
            have : i.val ≠ k.val := fun hx => heq (Fin.ext hx)
            omega
          obtain ⟨hrne, hsi_lt, hsne⟩ := hdisj i heq hli hfi hki hmi
          obtain ⟨dsv, dsl⟩ := hdone i hik hli hfi hki hqi hmi
          refine ⟨(Function.update_of_ne hrne _ sv).trans dsv, ?_⟩
          dsimp only [readLeafSlotVal, vk, P] at dsl hsi_lt ⊢
          rwa [readLeafSlot_congr fun o wd ⟨h1, h2⟩ => hoth _ hsi_lt hsne o wd h1 h2]
      · have hne : i ≠ k := fun hx => by
          have := congrArg Fin.val hx
          omega
        obtain ⟨hrne, hsi_lt, hsne⟩ := hdisj i hne hli hfi hki hmi
        obtain ⟨tsv, tlo⟩ := htodo i (Nat.le_of_succ_le hi) hli hfi hki hmi
        exact ⟨(congrArg Fin.val (Function.update_of_ne hrne _ sv)).trans tsv,
          (hoth _ hsi_lt hsne _ _ le_rfl (Nat.add_le_add_left hlv _)).trans tlo⟩
    · have hne : v.val ≠ it.f3 := fun hx => hve (Fin.ext hx)
      obtain ⟨hh, hp⟩ := hon.2 v.val v.isLt (.inr hne)
      exact p3s_keep_leaf_node (v := v) ctx (.inr hne) hh hp (hinv.leaf v hin')

/-! ## Section 4: Postcondition Assembly and `pass3Sub_spec` -/

private theorem p3s_mk_inner_tbl
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {j : ℕ} (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∃ tbl : StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound,
      ∀ sl : Fin (P.tableCap j),
        (∃ i : Fin len, slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j ∧
          (p3s_it h w base s₀ i).f3 = v.val ∧ slotCodeSlot qB (p3s_it h w base s₀ i).f1 = sl.val ∧
          (∃ hk : (p3s_it h w base s₀ i).f0 < 2 ^ P.idBits j,
            tbl.tableMeta.slots sl = some ⟨(p3s_it h w base s₀ i).f0, hk⟩) ∧
          (tbl.payload sl).1.val = (p3s_it h w base s₀ i).f2 ∧
          (tbl.payload sl).2.val = (valOf i).val) ∨
        (tbl.tableMeta.slots sl = none ∧ ∀ i : Fin len,
          slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j → (p3s_it h w base s₀ i).f3 = v.val →
          slotCodeSlot qB (p3s_it h w base s₀ i).f1 ≠ sl.val) := by
  classical
  intro P qB
  let occ (sl : Fin (P.tableCap j)) : Prop :=
    ∃ i : Fin len, slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j ∧
      (p3s_it h w base s₀ i).f3 = v.val ∧ slotCodeSlot qB (p3s_it h w base s₀ i).f1 = sl.val
  have hf (i : Fin len) (hlc : slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j) :
      (p3s_it h w base s₀ i).f0 < 2 ^ P.idBits j ∧ (p3s_it h w base s₀ i).f2 < P.quotUniv j := by
    obtain ⟨h0, hq, _⟩ := ctx.item_fields i (hlc ▸ hlt.le)
    exact hlc ▸ ⟨h0, hq⟩
  let slots : Fin (P.tableCap j) → Option (Fin (2 ^ P.idBits j)) := fun sl =>
    if ho : occ sl then some ⟨(p3s_it h w base s₀ ho.choose).f0, (hf _ ho.choose_spec.1).1⟩
    else none
  let payload : Fin (P.tableCap j) → Fin (P.quotUniv j) × Fin P.valBound := fun sl =>
    if ho : occ sl then
      (⟨(p3s_it h w base s₀ ho.choose).f2, (hf _ ho.choose_spec.1).2⟩,
        ⟨(valOf ho.choose).val,
          (valOf ho.choose).isLt.trans_eq (canonicalSchedule_valBound h).symm⟩)
    else (⟨0, P.quotUniv_pos j⟩, ⟨0, P.val_pos⟩)
  refine ⟨⟨⟨slots, fun s₁ s₂ k h₁ h₂ => ?_⟩, payload⟩, fun sl => ?_⟩
  · dsimp only [slots] at h₁ h₂
    by_cases o₁ : occ s₁ <;> by_cases o₂ : occ s₂
    · rw [dite_eq_left o₁] at h₁
      rw [dite_eq_left o₂] at h₂
      obtain ⟨l₁, f₁, c₁⟩ := o₁.choose_spec
      obtain ⟨l₂, f₂, c₂⟩ := o₂.choose_spec
      have he := ctx.inner_inj o₁.choose o₂.choose (h2.trans_eq l₁.symm) (l₁.trans_lt hlt)
        (l₁.trans l₂.symm) (f₁.trans f₂.symm)
        (.inr (congrArg Fin.val (Option.some.inj (h₁.trans h₂.symm))))
      exact Fin.ext (c₁.symm.trans (he ▸ c₂))
    · rw [dite_eq_right o₂] at h₂
      cases h₂
    · rw [dite_eq_right o₁] at h₁
      cases h₁
    · rw [dite_eq_right o₁] at h₁
      cases h₁
  · by_cases ho : occ sl
    · obtain ⟨cl, cf, cs⟩ := ho.choose_spec
      refine .inl ⟨ho.choose, cl, cf, cs, ⟨(hf _ cl).1, ?_⟩, ?_, ?_⟩ <;>
        simp only [slots, payload, dite_eq_left ho]
    · exact .inr ⟨dite_eq_right ho, fun i hl hf' hs => ho ⟨i, hl, hf', hs⟩⟩

private theorem p3s_build_inner_tbl
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    {j : ℕ} (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ j v) {t : Memory.State}
    (hnode : P3InnerNodeInv h w base ℓ₀ len valOf s₀ j v.val len t.mem) :
    let P := canonicalSchedule h
    let qB := P.idBits ℓ₀ / 4
    ∃ tbl : StorageTable (P.idBits j) (P.tableCap j) (P.quotUniv j) P.valBound,
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
        (P.quotUniv j) P.valBound tbl t.mem ∧
      (∀ k : Fin (2 ^ P.idBits j), k ∈ tbl.tableMeta.dom ↔
        ∃ i : Fin len, slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j ∧
          (p3s_it h w base s₀ i).f3 = v.val ∧ (p3s_it h w base s₀ i).f0 = k.val) ∧
      (∀ i : Fin len, slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j →
        (p3s_it h w base s₀ i).f3 = v.val → ∀ hk : (p3s_it h w base s₀ i).f0 < 2 ^ P.idBits j,
          (tbl.query ⟨(p3s_it h w base s₀ i).f0, hk⟩).map (fun qv => (qv.1.val, qv.2.val)) =
            some ((p3s_it h w base s₀ i).f2, (valOf i).val)) := by
  intro P qB
  let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val
  obtain ⟨tbl, hspec⟩ := p3s_mk_inner_tbl ctx h2 hlt v
  have hemp := ctx.inner_empty j h2 hlt v hin
  obtain ⟨_, _, hm_wth, _⟩ := buildNodeInnerEnv_raw_spec ctx.univ_le ctx.val_lt.le
    (canonical_forest_frontier ctx.frontier_le) ctx.desc_rep h2 hlt v
  have h2q := (two_mul_quotUniv_lt_univ h (by omega) hlt.le).trans_le ctx.univ_le
  have hfbo_pay : forestBitOffOf P ≤ ie.payloadBitOff := (Nat.le_add_right _ _).trans
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  obtain ⟨hdone, hfree⟩ := hnode
  have hslot_of (i : Fin len) (hlc : slotCodeLevel qB (p3s_it h w base s₀ i).f1 = j)
      (hf3 : (p3s_it h w base s₀ i).f3 = v.val) (hk : (p3s_it h w base s₀ i).f0 < 2 ^ P.idBits j) :
      let sl : Fin (P.tableCap j) := ⟨_, p3s_inner_sc_lt ctx h2 hlt hlc⟩
      tbl.tableMeta.slots sl = some ⟨(p3s_it h w base s₀ i).f0, hk⟩ ∧
        (tbl.payload sl).1.val = (p3s_it h w base s₀ i).f2 ∧
        (tbl.payload sl).2.val = (valOf i).val := by
    rcases hspec ⟨_, p3s_inner_sc_lt ctx h2 hlt hlc⟩ with
        ⟨i', cl, cf, cs, ⟨_, hs⟩, hq, hv⟩ | ⟨_, hno⟩
    · obtain rfl := ctx.inner_inj i' i (cl ▸ h2) (cl ▸ hlt) (cl.trans hlc.symm)
        (cf.trans hf3.symm) (.inl cs)
      exact ⟨hs, hq, hv⟩
    · exact (hno i hlc hf3 rfl).elim
  refine ⟨tbl, ⟨⟨hemp.cap_le_pow, hemp.id_le_w, hemp.two_cap_le_w, fun sl => ?_⟩,
      Nat.le_pow_clog Nat.one_lt_two _, Nat.le_pow_clog Nat.one_lt_two _,
      Nat.clog_le_of_le_pow (show (canonicalSchedule h).quotUniv j ≤ 2 ^ w by omega),
      Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).trans_le ctx.val_lt.le),
      .inl ((hm_wth.trans (canonical_preForest_ctx h ctx.univ_le).wth_lt_fbo).le.trans hfbo_pay),
      fun sl hs => ?_, fun sl hs => ?_⟩, fun k => ?_, fun i hlc hf3 hk => ?_⟩
  · rcases hspec sl with ⟨i, cl, cf, cs, ⟨_, hse⟩, _, _⟩ | ⟨hn, hno⟩
    · rw [hse]
      exact cs ▸ (hdone i i.isLt cl cf).1
    · rw [hn]
      exact (hfree sl.val sl.isLt fun i _ => hno i).1
  · rcases hspec sl with ⟨i, cl, cf, cs, _, hq, _⟩ | ⟨hn, _⟩
    · obtain ⟨_, dq, _⟩ := hdone i i.isLt cl cf
      exact (cs ▸ dq).trans hq.symm
    · rw [hn] at hs
      cases hs
  · rcases hspec sl with ⟨i, cl, cf, cs, _, _, hv⟩ | ⟨hn, _⟩
    · obtain ⟨_, _, dv⟩ := hdone i i.isLt cl cf
      exact (cs ▸ dv).trans hv.symm
    · rw [hn] at hs
      cases hs
  · rw [StorageTableMeta.mem_dom_iff]
    refine ⟨fun ⟨sl, hsl⟩ => ?_, fun ⟨i, hlc, hf3, hf0⟩ =>
      ⟨⟨_, p3s_inner_sc_lt ctx h2 hlt hlc⟩,
        (hslot_of i hlc hf3 (hf0 ▸ k.isLt)).1.trans (congrArg some (Fin.ext hf0))⟩⟩
    rcases hspec sl with ⟨i, cl, cf, _, ⟨_, hse⟩, _, _⟩ | ⟨hn, _⟩
    · exact ⟨i, cl, cf, congrArg Fin.val (Option.some.inj (hse.symm.trans hsl))⟩
    · rw [hn] at hsl
      cases hsl
  · obtain ⟨hs, hq, hv⟩ := hslot_of i hlc hf3 hk
    rw [StorageTable.query_eq_map_payload,
      (StorageTableMeta.locateSlot_eq_some_iff tbl.tableMeta _ _).mpr hs]
    exact congrArg some (Prod.ext hq hv)

private theorem p3s_leaf_query_eq {U' m X : ℕ} (sch : DynamicMatching.Scheme U' m)
    {S : Finset (Fin U')} (hcard : S.card = m) (sv : Fin m → Fin (Spillover.spillUniv X m))
    (slFn : Fin m → Fin (2 ^ Spillover.memBits X m)) {x : Fin U'} (hmem : x ∈ S) {y : Fin X}
    (hsv : sv ((S.orderIsoOfFin hcard).symm ⟨x, hmem⟩) = (Spillover.encode m y).1)
    (hsl : slFn (DynamicMatching.matching sch S hcard.le ⟨x, hmem⟩) = (Spillover.encode m y).2) :
    Minimap.queryFin sch
      ⟨Minimap.headerEquiv U' m (Spillover.spillUniv X m) (⟨S, hcard⟩, sv), slFn⟩ x = some y := by
  have h0 := fun hm => Minimap.lookupHeader_of_mem (X := X) (le_rfl : m ≤ m) sch
    (Minimap.headerEquiv U' m (Spillover.spillUniv X m) (⟨S, hcard⟩, sv)) (u := x) hm
  dsimp only at h0
  rw [Equiv.symm_apply_apply] at h0
  dsimp only [Minimap.queryFin]
  rw [h0 hmem]
  dsimp only
  rw [hsv, hsl, Prod.mk.eta, Spillover.decode?_encode]

private theorem p3s_build_leaf_enc
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v)
    {t : Memory.State}
    (hsub_t : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
      (leafSubBitsOf (canonicalSchedule h)) w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
        (leafSubBitsOf (canonicalSchedule h)) w s₀.mem)
    (hnode : P3LeafNodeInv h w base ℓ₀ len valOf (leafSet v) s₀ v.val len t.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let qB := P.idBits ℓ₀ / 4
    ∃ enc : Minimap.FixedEncoded (leafU P) (leafN P) (P.quotUniv P.depth * P.valBound),
      SplitLeafRep tl.leafStageEnv tl.sp.memBits (P.quotUniv P.depth) P.valBound
        scheme v.val enc t.mem ∧
      Minimap.activeSet enc = leafSet v ∧
      (∀ i : Fin len, slotCodeLevel qB (p3s_it h w base s₀ i).f1 = P.depth →
        (p3s_it h w base s₀ i).f3 = v.val → ∀ hk : (p3s_it h w base s₀ i).f0 < leafU P,
          (Minimap.queryFin scheme enc ⟨(p3s_it h w base s₀ i).f0, hk⟩).map Fin.val =
            some ((p3s_it h w base s₀ i).f2 * V + (valOf i).val)) := by
  intro P tl qB
  let m := leafN P
  let K := leafSpillRadix P
  let S := leafSet v
  obtain ⟨_, _, hsub0⟩ := ctx.leaf_init v hin
  obtain ⟨hcard, sv, hacc, hdone, _⟩ := hnode
  let hdr : Fin (Minimap.headerUniv (leafU P) m (P.quotUniv P.depth * P.valBound) m) :=
    Minimap.headerEquiv (leafU P) m K (⟨S, hcard⟩, sv)
  let slFn : Fin m → Fin (2 ^ Spillover.memBits (P.quotUniv P.depth * P.valBound) m) := fun b =>
    ⟨readLeafSlotVal tl.mm.streamBase
      (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val + b.val * tl.sp.memBits)
      tl.sp.memBits w t.mem,
      let ⟨_, _, hb⟩ := readLeafSlot_bounds _ _ _ _ _
      hb⟩
  let enc : Minimap.FixedEncoded (leafU P) m (P.quotUniv P.depth * P.valBound) := ⟨hdr, slFn⟩
  have hKp : 0 < K ^ m := Nat.pow_pos ctx.mm_rep.spillRadix_pos
  have hval : hdr.val =
      K ^ m * (Cslib.BitString.subsetEquiv (leafU P) m ⟨S, hcard⟩).val +
        (finFunctionFinEquiv sv).val :=
    (Minimap.val_headerEquiv ⟨S, hcard⟩ sv).trans (Nat.add_comm _ _)
  have hsymm : (Minimap.headerEquiv (leafU P) m
      (Spillover.spillUniv (P.quotUniv P.depth * P.valBound) m)).symm hdr = (⟨S, hcard⟩, sv) :=
    Equiv.symm_apply_apply _ _
  have hact : Minimap.activeSet enc = S := by
    rw [Minimap.activeSet_eq_headerEquiv_symm]
    dsimp only [enc]
    rw [hsymm]
  have hqf (i : Fin len) (hlc : slotCodeLevel qB (p3s_it h w base s₀ i).f1 = P.depth)
      (hf3 : (p3s_it h w base s₀ i).f3 = v.val) (hk : (p3s_it h w base s₀ i).f0 < leafU P) :
      ∃ hq : (p3s_it h w base s₀ i).f2 < P.quotUniv P.depth,
        Minimap.queryFin scheme enc ⟨(p3s_it h w base s₀ i).f0, hk⟩ =
          some (pass3SubPackQV h (p3s_it h w base s₀ i).f2 (valOf i) hq) := by
    obtain ⟨_, hf2, _⟩ := ctx.item_fields i hlc.le
    have hq : (p3s_it h w base s₀ i).f2 < P.quotUniv P.depth := hlc ▸ hf2
    obtain ⟨_, _, hmem, hsc⟩ := p3s_leaf_place ctx hlc hf3
    obtain ⟨hsv, hsl⟩ := hdone i i.isLt hlc hf3 hk hq hmem
    exact ⟨hq, p3s_leaf_query_eq scheme hcard sv slFn hmem hsv (Fin.ext (by
      dsimp only [slFn]
      exact hsc ▸ hsl))⟩
  have hwf : Minimap.WellFormed le_rfl scheme enc :=
    (Minimap.wellFormed_iff_queryFin_isSome le_rfl scheme enc).mpr fun x hx => by
      rw [hact] at hx
      obtain ⟨i, hlc, hf3, hf0⟩ := ctx.leaf_set_eq v hin x hx
      obtain ⟨_, hqi⟩ := hqf i hlc hf3 (hf0 ▸ x.isLt)
      rw [← show (⟨(p3s_it h w base s₀ i).f0, hf0 ▸ x.isLt⟩ : Fin (leafU P)) = x from Fin.ext hf0,
        hqi, Option.isSome_some]
  refine ⟨enc, ⟨hwf, (hsub_t.trans hsub0).trans ?_, hacc.trans ?_, fun _ => rfl⟩, hact,
    fun i hlc hf3 hk => ?_⟩
  · change _ = hdr.val / K ^ m
    rw [hval, Nat.mul_add_div hKp, Nat.div_eq_of_lt (finFunctionFinEquiv sv).isLt, Nat.add_zero]
  · change _ = hdr.val % K ^ m
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (finFunctionFinEquiv sv).isLt]
  · obtain ⟨_, hqi⟩ := hqf i hlc hf3 hk
    rw [hqi]
    dsimp only [Option.map, pass3SubPackQV]
    rw [canonicalSchedule_valBound h]

/-- Paired `Pass3SubPre` and `Memory.FramedTriple` (`cost ≤ 48 + 76 * len`) specification for
`pass3SubGenProg` under `U ≤ 2 ^ w` and strict `V < 2 ^ w`. Treats `opMode = 0` as zero-low-bit
initialization and every `opMode ≠ 0` (including `1`, `2`, `3`, and any `opMode ≥ 4`) as reading
relocated low `valLowBitsOf h` bits from target slots. -/
theorem pass3Sub_spec
    (ctx : Pass3SubCtx h w base ℓ₀ u₁ len opMode c1 u₀ scheme cnts rawVals valOf leafSet s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : Pass3SubArgs :=
      ⟨tl.fe, nodeSubEnvOf tl, workSubtreeItemsOffOf P, ℓ₀, u₁, len, opMode⟩
    Pass3SubPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (pass3SubGenProg arg) (48 + 76 * len)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      fun _ t => Pass3SubPost h w base ℓ₀ u₁ len c1 u₀ scheme cnts rawVals valOf leafSet s₀ t := by
  have hd2 := (canonicalSchedule h).two_le_depth
  obtain ⟨hpre, hft⟩ := pass3Sub_of_rules ctx
    (inv := P3SubInv h w base ℓ₀ u₁ len u₀ cnts rawVals valOf leafSet s₀)
    { init := p3s_inv_zero ctx
      static := fun k _ hinv =>
        let ⟨hd, hm, hit, hsub⟩ :=
          p3s_subFp_keep_static ctx.wf hinv.wf hinv.mod ctx.desc_rep ctx.mm_rep
        ⟨hinv.fr, hinv.wf, hd, hm, hit k.val (k.isLt.trans_le ctx.len_le), hsub⟩
      on_root := p3s_step_root ctx
      on_inner := p3s_step_inner ctx
      on_leaf := p3s_step_leaf ctx
      on_skip := fun k _ hinv (_ : slotCodeLevel ((canonicalSchedule h).idBits ℓ₀ / 4)
          (p3s_it h w base s₀ k).f1 = (canonicalSchedule h).depth + 1) =>
        ⟨hinv.fr, hinv.wf, hinv.mod,
          p3s_keep_pool ctx (by omega) (fun _ _ _ _ => rfl) hinv.pool,
          fun j h2 hlt v hin => p3s_keep_inner_node ctx h2 hlt (.inl (by omega)) rfl
            (fun _ _ _ _ => rfl) (hinv.inner j h2 hlt v hin),
          fun v hin => p3s_keep_leaf_node ctx (.inl (by omega)) rfl
            (fun _ _ _ _ => rfl) (hinv.leaf v hin)⟩ }
  refine ⟨hpre, hft.mono le_rfl fun _ t hinv => ?_⟩
  obtain ⟨hfp, hpp⟩ := p3s_subFp_pots ctx.wf hinv.wf hinv.mod
  obtain ⟨_, _, _, hsub⟩ := p3s_subFp_keep_static ctx.wf hinv.wf hinv.mod ctx.desc_rep ctx.mm_rep
  refine ⟨hinv.fr, hinv.wf, hinv.mod, hfp, hpp, ?_,
    fun j h2 hlt v hin => p3s_build_inner_tbl ctx h2 hlt v hin (hinv.inner j h2 hlt v hin),
    fun v hin => p3s_build_leaf_enc ctx v hin (hsub v) (hinv.leaf v hin)⟩
  obtain ⟨vs, hrep, hsib, hge2, hdone, _⟩ := hinv.pool
  refine ⟨vs, hrep, hsib, hge2, fun hℓ1 =>
    ⟨fun i hlc => hdone i i.isLt hlc, fun sl hsl => ?_, fun sl hsl => ?_,
      fun s₁ h₁ s₂ h₂ hke => ?_⟩⟩
  · obtain ⟨i, hlc, hsc⟩ := ctx.root_cover hℓ1 sl hsl
    obtain ⟨_, dq, _⟩ := hdone i i.isLt hlc
    obtain ⟨_, hf2, _⟩ := ctx.item_fields i (by omega)
    exact (hsc ▸ dq).trans_lt (hlc ▸ hf2)
  · obtain ⟨i, hlc, hsc⟩ := ctx.root_cover hℓ1 sl hsl
    obtain ⟨_, _, dv⟩ := hdone i i.isLt hlc
    exact (hsc ▸ dv).trans_lt (valOf i).isLt
  · obtain ⟨i₁, hl₁, hs₁⟩ := ctx.root_cover hℓ1 s₁ h₁
    obtain ⟨i₂, hl₂, hs₂⟩ := ctx.root_cover hℓ1 s₂ h₂
    have he := ctx.root_inj i₁ i₂ hl₁ hl₂ (.inr
      ((hs₁ ▸ (hdone i₁ i₁.isLt hl₁).1).symm.trans (hke.trans (hs₂ ▸ (hdone i₂ i₂.isLt hl₂).1))))
    exact hs₁.symm.trans (he ▸ hs₂)

end Loop

/-! ## Section 5: Closed Non-Vacuity Witness (`V = 2 < 2 ^ w`, `4 ≤ depth`) -/

section Witness

private theorem p3s_mk_leaf_state {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (sIdx : Fin ((leafU (canonicalSchedule h)).choose (leafN (canonicalSchedule h))))
    (fIt : ℕ → ItemTuple) (hlen : leafN (canonicalSchedule h) ≤
      workMaxSubtreeItems (canonicalSchedule h))
    (hf : ∀ i < leafN (canonicalSchedule h),
      (fIt i).ltPow (descFieldBits (canonicalSchedule h))) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    ∃ s : Memory.State,
      0 + totalSpaceWords h w ≤ s.frontier ∧ Memory.WellFormed w s ∧
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap s.mem ∧
      MinimapTablesRep tl.mm (leafX P) (fun _ => Equiv.refl _) s.mem ∧
      RootPoolRep (2 ^ tl.fe.valBits) (rootPoolEnv tl.fe) (fun _ => 0) (fun _ _ => 0) s.mem ∧
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv 0)
        (leafSpillHdrBitsOf P) w s.mem = 0 ∧
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv 0)
        (leafSubBitsOf P) w s.mem = sIdx.val ∧
      ∀ i < leafN P, readItemTuple (canonicalItemBuf h w 0) s.mem i = fIt i := by
  intro P tl
  let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
  have hctx := canonical_preForest_ctx h hU
  obtain ⟨_, _, hsp_lt⟩ := fits_layoutTotalBits_and_space h hU hV
  let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h w⟩
  have hwf₀ : Memory.WellFormed w s₀ :=
    ⟨hsp_lt.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h hU), fun _ => Nat.two_pow_pos _⟩
  obtain ⟨s₁, hf₁, hwf₁, hmm₁, _⟩ := exists_canonical_minimap_tables (w := w) h hU hwf₀
    (canonical_forest_frontier (h := h) (base := 0) (s := s₀) (Nat.zero_add _).le)
  have hfr₁ : 0 + totalSpaceWords h w ≤ s₁.frontier := (Nat.zero_add _).trans_le hf₁.ge
  obtain ⟨s₂, hf₂, hwf₂, hdesc₂, hp₂⟩ :=
    exists_canonical_desc_table (w := w) h hU hwf₁ (canonical_forest_frontier hfr₁)
  obtain ⟨hsp_w, _, _, _, _⟩ := canonical_leaf_stage_bounds (base := 0) h hU s₂ u₀
  obtain ⟨hs_lo, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := 0) h u₀
  let s₃a : Memory.State := ⟨writeBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv 0)
    (leafSubBitsOf P) w s₂.mem sIdx.val, s₂.frontier⟩
  let s₃ : Memory.State := ⟨writeBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv 0)
    (leafSpillHdrBitsOf P) w s₃a.mem 0, s₂.frontier⟩
  have hwf₃ : Memory.WellFormed w s₃ := (hwf₂.writeBitsAt
    (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w _).writeBitsAt hsp_w 0
  have hfr₃ : 0 + totalSpaceWords h w ≤ s₃.frontier := hfr₁.trans_eq hf₂.symm
  have hbc := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen
  obtain ⟨s₄, hf₄, hwf₄, _, hit₄, hp₄⟩ := exists_filled_item_prefix (w := w)
    (e := canonicalItemBuf h w 0) rfl hctx.fb_le_w rfl hwf₃ (canonical_forest_frontier hfr₃)
    fIt (leafN P) (hbc.trans hctx.bc_le_fbo) hf
  have hv₄ := canonical_rootForestEnvValid (base := 0) h hU hV (hfr₃.trans_eq hf₄.symm)
  obtain ⟨_, s₅, _, _, _, _, hf₅, hwf₅, hpool₅, _, hp₅⟩ := (poolInitDir_framedTriple
    (V := 2 ^ tl.fe.valBits) { hv₄.pool with hV_vb := le_rfl } hwf₄ hv₄.frontier_le).exists_eq
  have hfbo_rp : forestBitOffOf P ≤ rootPoolOff tl.fe := coreStreamCut_mono h (by decide : 23 ≤ 24)
  have hkeep3 (o wd : ℕ) (ho : o + wd ≤ workTmpHdrOffOf P) :
      readBitsAt tl.mm.streamBase o wd w s₅.mem = readBitsAt tl.mm.streamBase o wd w s₃.mem :=
    (hp₅ o wd (.inl ((ho.trans hctx.wth_lt_fbo.le).trans hfbo_rp))).trans
      (hp₄ o wd (ho.trans (hctx.wth_le_arr.trans hctx.arr_le_items)))
  have hkeep2 (o wd : ℕ) (ho : o + wd ≤ sub3BaseOffOf P) :
      readBitsAt tl.mm.streamBase o wd w s₅.mem = readBitsAt tl.mm.streamBase o wd w s₂.mem :=
    (hkeep3 o wd (ho.trans (coreStreamCut_mono h (by decide : 8 ≤ 11)))).trans <|
      (readBitsAt_writeBitsAt_of_disjoint hctx.w_pos
        (.inr ((ho.trans (coreStreamCut_mono h (by decide : 8 ≤ 10))).trans (Nat.le_add_right _ _)))
        _ _).trans (readBitsAt_writeBitsAt_of_disjoint hctx.w_pos (.inr (ho.trans hs_lo)) _ _)
  have hmm_d := (pass3Sub_mm_in_tabs P).2
  have hdesc_s3 : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ sub3BaseOffOf P :=
    hctx.desc_le_wait.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨s₅, (hfr₃.trans_eq hf₄.symm).trans_eq hf₅.symm, hwf₅,
    hdesc₂.congr fun _ _ h2 => hkeep2 _ _ (h2.trans hdesc_s3),
    hmm₁.congr fun _ _ _ h2 =>
      (hkeep2 _ _ ((h2.trans hmm_d).trans ((Nat.le_add_right _ _).trans hdesc_s3))).trans
        (hp₂ _ _ (h2.trans hmm_d)),
    hpool₅, (hkeep3 _ _ hsp_hi).trans (readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _)),
    (hkeep3 _ _ (hs_hi.trans (coreStreamCut_mono h (by decide : 10 ≤ 11)))).trans <|
      (readBitsAt_writeBitsAt_of_disjoint hctx.w_pos (.inr (hs_hi.trans (Nat.le_add_right _ _)))
        _ _).trans (readBitsAt_writeBitsAt_self _ _ _ _ _
          ((Nat.lt_succ_of_lt sIdx.isLt).trans_le (Nat.le_pow_clog Nat.one_lt_two _))),
    fun i hi => (readItemTuple_congr (e := canonicalItemBuf h w 0) fun o wd _ h2 =>
      hp₅ o wd (.inl ?_)).trans (hit₄ i hi)⟩
  have hle := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 6 * descFieldBits P + 1) hi
  have := hctx.bc_le_fbo
  dsimp only [itemDoneBitOff, canonicalItemBuf, P] at h2 hle hbc hfbo_rp
  change o + wd ≤ rootPoolOff tl.fe
  omega

private theorem p3s_mk_leaf_items {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))) :
    let P := canonicalSchedule h
    let qB := P.idBits P.depth / 4
    ∃ (S₀ : Finset (Fin (leafU P))) (hcard : S₀.card = leafN P) (fIt : ℕ → ItemTuple),
      (∀ x : Fin (leafU P), x ∈ S₀ ↔ x.val < leafN P) ∧
      (∀ i < leafN P, (fIt i).ltPow (descFieldBits P)) ∧
      ∀ (i : Fin (leafN P)) (hk : i.val < leafU P) (hm : (⟨i.val, hk⟩ : Fin (leafU P)) ∈ S₀),
        (fIt i.val).f0 = i.val ∧ (fIt i.val).f2 = 0 ∧ (fIt i.val).f3 = 0 ∧ (fIt i.val).f5 = 0 ∧
        slotCodeLevel qB (fIt i.val).f1 = P.depth ∧
        slotCodeSlot qB (fIt i.val).f1 =
          (DynamicMatching.matching scheme S₀ hcard.le ⟨⟨i.val, hk⟩, hm⟩).val := by
  intro P qB
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnl_le : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  let S₀ : Finset (Fin (leafU P)) := Finset.univ.map
    ⟨fun i : Fin (leafN P) => ⟨i.val, i.isLt.trans_le hnl_le⟩,
      fun _ _ he => Fin.ext (Fin.mk.inj he)⟩
  have hcard : S₀.card = leafN P := by rw [Finset.card_map, Finset.card_fin]
  have hmem (x : Fin (leafU P)) : x ∈ S₀ ↔ x.val < leafN P := by
    simp only [S₀, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hx => ⟨⟨x.val, hx⟩, rfl⟩⟩
  let slotOf (i : Fin (leafN P)) : Fin (leafN P) := DynamicMatching.matching scheme S₀ hcard.le
    ⟨⟨i.val, i.isLt.trans_le hnl_le⟩, (hmem _).mpr i.isLt⟩
  let fIt (i : ℕ) : ItemTuple :=
    if hi : i < leafN P then ⟨i, packSlotCode qB P.depth 0 (slotOf ⟨i, hi⟩).val, 0, 0, 0, 0⟩
    else ⟨0, 0, 0, 0, 0, 0⟩
  have hparts := canonical_slotCode_parts_lt_shiftBits h h1d le_rfl
  refine ⟨S₀, hcard, fIt, hmem, fun i hi => ?_, fun i _ _ => ?_⟩
  · simp only [fIt, dite_eq_left hi]
    exact ⟨(hi.trans_le hnl_le).trans_le (Nat.pow_le_pow_right Nat.two_pos
        (canonical_idBits_le_descFieldBits h h1d le_rfl).2),
      canonical_packSlotCode_lt h h1d le_rfl (Nat.lt_of_succ_lt hparts.depth_succ_lt)
        (Nat.two_pow_pos _) ((slotOf ⟨i, hi⟩).isLt.trans hparts.leafN_lt),
      Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  · obtain ⟨hsc, _, hlc⟩ := slotCode_packSlotCode (qB := qB) (ℓ := P.depth) (Nat.two_pow_pos qB)
      ((slotOf i).isLt.trans hparts.leafN_lt)
    simp only [fIt, dite_eq_left i.isLt]
    exact ⟨trivial, trivial, trivial, trivial, hlc, hsc⟩

private theorem p3s_mk_leaf_witness {L : ℕ}
    (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1) (hL : 1 ≤ L) :
    let w := 2 * L
    let P := canonicalSchedule h
    let scheme : DynamicMatching.Scheme (leafU P) (leafN P) := fun _ => Equiv.refl _
    let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
    ∃ (leafSet : Fin (P.numNodes P.depth) → Finset (Fin (leafU P))) (s : Memory.State),
      Pass3SubCtx h w 0 P.depth 0 (leafN P) 0 0 u₀ scheme (fun _ => 0) (fun _ _ => 0)
        (fun _ => ⟨0, by decide⟩) leafSet s := by
  intro w P scheme u₀
  have hV : 2 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left 2 hL))
  have hd2 := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt hd2
  have hnl_le : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  have hlen := (P.nLow_le_nHigh P.depth).trans (nHigh_le_workMax P h1d le_rfl)
  obtain ⟨S₀, hcard₀, fIt, hmem₀, hf_lt, hspec⟩ := p3s_mk_leaf_items h scheme
  obtain ⟨s, hfr, hwf, hdesc, hmm, hpool, hsp0, hsub0, hit⟩ :=
    p3s_mk_leaf_state h le_rfl hV.le
      (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨S₀, hcard₀⟩) fIt hlen hf_lt
  have hs (i : Fin (leafN P)) :=
    hspec i (i.isLt.trans_le hnl_le) ((hmem₀ _).mpr i.isLt)
  have hf0 (i : Fin (leafN P)) : (readItemTuple (canonicalItemBuf h w 0) s.mem i.val).f0 = i.val :=
    (congrArg ItemTuple.f0 (hit i.val i.isLt)).trans (hs i).1
  have hlc (i : Fin (leafN P)) :
      slotCodeLevel (P.idBits P.depth / 4)
        (readItemTuple (canonicalItemBuf h w 0) s.mem i.val).f1 = P.depth := by
    obtain ⟨_, _, _, _, hl, _⟩ := hs i
    rw [hit i.val i.isLt]
    exact hl
  refine ⟨fun _ => S₀, s,
    { univ_le := le_rfl, val_lt := hV, frontier_le := hfr, wf := hwf, lvl0_pos := h1d
      lvl0_le := le_rfl, root_lt := fun _ => by omega, len_le := hlen, desc_rep := hdesc
      mm_rep := hmm, pool_rep := hpool, c1_le := fun _ => Nat.zero_le _
      inner_empty := fun _ _ hlt _ ⟨hle, _⟩ => absurd hlt (Nat.not_lt.mpr hle)
      leaf_init := fun v ⟨_, ha⟩ => by
        rw [P.ancestorAt_refl] at ha
        subst ha
        exact ⟨hcard₀, hsp0, hsub0⟩
      item_place := fun i => by
        obtain ⟨h0, _, h3, _, hl, hsc⟩ := hs i
        dsimp only
        rw [hit i.val i.isLt, h0, h3]
        exact .inr (.inr (.inl ⟨hl, u₀.isLt, i.isLt.trans_le hnl_le, hcard₀,
          (hmem₀ _).mpr i.isLt, ⟨le_rfl, P.ancestorAt_refl u₀⟩, hsc⟩))
      item_fields := fun i _ => by
        obtain ⟨h0, h2, _, h5, hl, _⟩ := hs i
        dsimp only
        rw [hit i.val i.isLt, h0, h2, h5, hl]
        exact ⟨i.isLt.trans_le hnl_le, P.quotUniv_pos _, (Nat.zero_shiftRight _).symm,
          fun _ => Nat.zero_mod _⟩
      item_low := fun _ hop => (hop rfl).elim
      root_inj := fun i _ h1 => absurd ((hlc i).symm.trans h1) (by omega)
      inner_inj := fun i _ _ hlt => absurd ((hlc i).symm.trans_lt hlt) (Nat.lt_irrefl _)
      leaf_id_inj := fun i j _ _ _ he => Fin.ext ((hf0 i).symm.trans (he.trans (hf0 j)))
      leaf_set_eq := fun v ⟨_, ha⟩ x hx => by
        rw [P.ancestorAt_refl] at ha
        subst ha
        have hx' := (hmem₀ x).mp hx
        obtain ⟨_, _, h3, _⟩ := hs ⟨x.val, hx'⟩
        exact ⟨⟨x.val, hx'⟩, hlc _, (congrArg ItemTuple.f3 (hit x.val hx')).trans h3, hf0 _⟩
      root_cover := fun _ => by omega }⟩

private example :
    ∃ (U n w : ℕ) (h : ValidRegime U 2 n n 1 1 1 1)
      (leafSet : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
        Finset (Fin (leafU (canonicalSchedule h)))) (s : Memory.State),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let u₀ : Fin (P.numNodes P.depth) := ⟨0, P.numNodes_pos P.depth⟩
      let scheme : DynamicMatching.Scheme (leafU P) (leafN P) := fun _ => Equiv.refl _
      let arg : Pass3SubArgs :=
        ⟨tl.fe, nodeSubEnvOf tl, workSubtreeItemsOffOf P, P.depth, 0, leafN P, 0⟩
      U = 2 ^ w ∧ 4 ≤ P.depth ∧ Pass3SubPre w arg s ∧
      Memory.FramedTriple w s (pass3SubGenProg arg) (48 + 76 * leafN P)
        (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
        fun _ t => Pass3SubPost h w 0 P.depth 0 (leafN P) 0 u₀ scheme (fun _ => 0)
          (fun _ _ => 0) (fun _ => ⟨0, by decide⟩) leafSet s t := by
  obtain ⟨L, h, hL, hd4⟩ := exists_validRegime_four_le_depth
  obtain ⟨leafSet, s, ctx⟩ := p3s_mk_leaf_witness h hL
  exact ⟨2 ^ (2 * L), 2 ^ L, 2 * L, h, leafSet, s, rfl, hd4, pass3Sub_spec ctx⟩

end Witness

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
