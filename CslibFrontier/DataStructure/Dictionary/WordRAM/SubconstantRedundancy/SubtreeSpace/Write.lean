/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame

/-!
# Subtree-Scoped `TreeStoreRep` and `RootSubtreeRep` Framing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Sections 5.2, 5.5, and 5.6). Extends the single-node and root-forest framing lemmas of
`SubtreeSpace.Base` to full level-1 root-subtree writes (`rootSubtreeWriteFp`) and localized
level-`ℓ₀ ≥ 2` subtree-plus-ancestor-spine writes (`subtreeWriteFp`), preserving sibling
`RootSubtreeRep`s under bounded active-row agreement (`∀ i < tc, row' i = row i`), off-spine
zipper subtrees via `RootSubtreeRep.focus`, `topSeedSpan`, `.hdr`, `.tabs`, and
`RootPoolOverflowEmpty`.

## Main definitions

* `SubtreeSpace.rootSubtreeWriteFp`: non-resizing `CoreRegion` footprint covering
  `nonRepStreamRegions`, `.rootPoolDir`, `rootPoolValSpan h`, all `RootSlot`s of level-1 root `u₁`,
  and all `NodeSlot`s of descendants `(j, v)` in `P.InSubtree 1 u₁` with `2 ≤ j ≤ P.depth`.
* `SubtreeSpace.subtreeWriteFp`: non-resizing `CoreRegion` footprint for `2 ≤ ℓ₀` covering
  `nonRepStreamRegions`, `.rootPoolDir`, `rootPoolValSpan h`, non-`.seed` `RootSlot`s of
  `u₁ = P.ancestorAt _ u₀`, strict-ancestor `.wait`/`.nodeMeta`/`.payload` slots at
  `2 ≤ j ≤ P.depth` with `j < ℓ₀`, and all `NodeSlot`s of descendants in `P.InSubtree ℓ₀ u₀` with
  `2 ≤ j ≤ P.depth`.

## Main results

* `SubtreeSpace.RootNodeRep.congr_row`: transfers `RootNodeRep` across value rows agreeing on
  `[0, tc)`.
* `SubtreeSpace.RootSubtreeRep.of_sibling_write`: preserves a sibling `RootSubtreeRep` (`u ≠ u₁`)
  across `ModifiesStore (rootSubtreeWriteFp h u₁)` given equal active count and bounded row
  agreement on `[0, tc)`.
* `SubtreeSpace.TreeStoreRep.of_rootSubtree_write`, `SubtreeSpace.TreeStoreRep.of_subtree_write`:
  store-level framing of `TreeStoreRep` across `rootSubtreeWriteFp` and `subtreeWriteFp`, exposing
  the prior `(cnts, vals)` and `SharedRootPoolRep` (plus `AncSpineRep` and preserved ancestor
  `.seed`/`.sub3Seed` spans at `2 ≤ ℓ₀`) to the caller's replacement callback and deriving
  `RootPoolOverflowEmpty` on `cnts'` from bounded agreement on `[0, 2 * P.numNodes 1) \ {u₁.val}`.

## Implementation notes

* Every `nodeSpanWith` quantifier is guarded by `2 ≤ j ∧ j ≤ P.depth` so `j = 1` never enters
  `nodeSpanWith` (where its offset would collide with level-2 spans).
* Because `nonRepStreamRegions` contains `CoreRegion.clmul`, both `TreeStoreRep` framing lemmas
  take an explicit post-state `ClmulTabRep` premise, matching `TreeStoreRep.of_node_write` and
  `TreeStoreRep.of_rootForest_write`.
* A closed `private example` at the end instantiates `Ops.exists_validRegime_four_le_depth` at
  `ℓ₀ = 3` (without unfolding `thresholdLogN`) to verify `topSeedSpan`, sibling-root, off-spine,
  and ancestor-seed disjointness alongside `subtreeWriteFp` inclusion in `rootSubtreeWriteFp`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open scoped BigOperators

/-! ## Section 1: Subtree Write Footprints and Row Congruence -/

/-- Non-resizing `CoreRegion` footprint of a full level-1 root-subtree write at `u₁`, covering
`nonRepStreamRegions`, `.rootPoolDir`, `rootPoolValSpan h`, all `RootSlot`s of `u₁`, and all
`NodeSlot`s of in-subtree nodes at `2 ≤ j ≤ depth`. -/
@[expose] def rootSubtreeWriteFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  ⟨fun rg => Set.ofPred fun i =>
    rg ∈ nonRepStreamRegions ∨
    rg = .rootPoolDir ∨
    (rg = .valStore ∧ i ∈ (rootPoolValSpan h).bits) ∨
    (∃ f : RootSlot, (rootSpanWith h .seeds u₁.val f).port = rg ∧
      i ∈ (rootSpanWith h .seeds u₁.val f).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (v : Fin (P.numNodes j)) (f : NodeSlot),
      P.InSubtree 1 u₁ j v ∧ (nodeSpanWith h .seeds j v.val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j v.val f).bits), ∅⟩

/-- Non-resizing `CoreRegion` footprint of a localized subtree write at `(ℓ₀, u₀)` (`2 ≤ ℓ₀`),
covering `nonRepStreamRegions`, `.rootPoolDir`, `rootPoolValSpan h`, non-`.seed` slots of the
owning level-1 root `P.ancestorAt _ u₀`, strict-ancestor `.wait`/`.nodeMeta`/`.payload` slots at
`2 ≤ j ≤ depth` with `j < ℓ₀`, and all `NodeSlot`s of in-subtree nodes at `2 ≤ j ≤ depth`. -/
@[expose] def subtreeWriteFp {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ) (h2 : 2 ≤ ℓ₀)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  let u₁ := P.ancestorAt (Nat.one_le_of_lt h2) u₀
  ⟨fun rg => Set.ofPred fun i =>
    rg ∈ nonRepStreamRegions ∨
    rg = .rootPoolDir ∨
    (rg = .valStore ∧ i ∈ (rootPoolValSpan h).bits) ∨
    (∃ f : RootSlot, f ≠ .seed ∧ (rootSpanWith h .seeds u₁.val f).port = rg ∧
      i ∈ (rootSpanWith h .seeds u₁.val f).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (hlt : j < ℓ₀) (f : NodeSlot),
      (f = .wait ∨ f = .nodeMeta ∨ f = .payload) ∧
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).bits) ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (v : Fin (P.numNodes j)) (f : NodeSlot),
      P.InSubtree ℓ₀ u₀ j v ∧ (nodeSpanWith h .seeds j v.val f).port = rg ∧
      i ∈ (nodeSpanWith h .seeds j v.val f).bits), ∅⟩

/-- Transfer `RootNodeRep` across two abstract shared-pool value rows that agree on every active
dense index `i < tc`. -/
theorem RootNodeRep.congr_row {P : TreeSchedule} {w tc : ℕ} {rn : P.RootNode}
    {v : AddressSpaceStore RootSlot} {row row' : ℕ → ℕ}
    (hr : RootNodeRep P w rn tc v row) (hrow : ∀ i < tc, row' i = row i) :
    RootNodeRep P w rn tc v row' :=
  { hr with
    query_eq := fun k => by
      rw [hr.query_eq k]
      cases hf : (List.range tc).find? (fun idx =>
          (v .keys).readBits (idx * P.idBits 1) (P.idBits 1) == k.val) with
      | none => rfl
      | some idx =>
        have hlt : idx < tc := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        dsimp only [Option.map]
        rw [hrow idx hlt] }

section Framing

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem subtreeWriteFp_sub_rootSubtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ} (h2 : 2 ≤ ℓ₀)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (rg : CoreRegion) :
    (subtreeWriteFp h ℓ₀ h2 u₀).bits rg ⊆
      (rootSubtreeWriteFp h ((canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2) u₀)).bits rg :=
  fun _ hi => by
    let P := canonicalSchedule h
    rcases hi with hnr | hdir | hpv | ⟨f, _, hp, hb⟩ |
        ⟨j, h2j, hjd, hlt, f, _, hp, hb⟩ | ⟨j, h2j, hjd, v, f, ⟨h0j, ha⟩, hp, hb⟩
    · exact Or.inl hnr
    · exact Or.inr (Or.inl hdir)
    · exact Or.inr (Or.inr (Or.inl hpv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hp, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h2j, hjd, P.ancestorAt hlt.le u₀, f,
        ⟨Nat.one_le_of_lt h2j, P.ancestorAt_trans (Nat.one_le_of_lt h2j) hlt.le u₀⟩, hp, hb⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h2j, hjd, v, f,
        ⟨(Nat.one_le_of_lt h2).trans h0j, ?_⟩, hp, hb⟩)))
      rw [← P.ancestorAt_trans (Nat.one_le_of_lt h2) h0j v, ha]

private theorem rootSpan_port_ne_other (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : ℕ) (f : RootSlot) {rg : CoreRegion}
    (hrg : rg = .hdr ∨ rg = .tabs ∨ rg = .rootPoolDir ∨ rg = .valStore) :
    (rootSpanWith h .seeds u f).port ≠ rg := by
  rcases eq_or_ne f .seed with rfl | hf
  · rcases hrg with rfl | rfl | rfl | rfl <;> exact fun hp => by cases hp
  · rw [rootSpan_nonseed_port h u hf]
    rcases hrg with rfl | rfl | rfl | rfl <;> decide

private theorem rootSubtreeWriteFp_hdr_tabs_empty
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) {rg : CoreRegion}
    (hrg : rg = .hdr ∨ rg = .tabs) (i : ℕ) :
    i ∉ (rootSubtreeWriteFp h u₁).bits rg := by
  rintro (hnr | hdir | ⟨hpv, _⟩ | ⟨f, hp, _⟩ | ⟨j, _, _, v, f, _, hp, _⟩)
  · rcases hrg with rfl | rfl <;>
      simp only [nonRepStreamRegions, Set.mem_ofPred_eq] at hnr <;>
      exact absurd hnr (by decide)
  · rcases hrg with rfl | rfl <;> cases hdir
  · rcases hrg with rfl | rfl <;> cases hpv
  · exact rootSpan_port_ne_other h u₁.val f (hrg.imp_right Or.inl) hp
  · exact nodeSpan_port_ne_shared h j v.val f (hrg.imp_right Or.inl) hp

private theorem topSeedSpan_disj_rootSubtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    Disjoint (topSeedSpan (canonicalSchedule h)).bits
      ((rootSubtreeWriteFp h u₁).bits .seeds) := by
  let P := canonicalSchedule h
  have hsd {ℓ u : ℕ} (hℓ : ℓ ≤ P.depth) (hu : u < P.numNodes ℓ) (hne : 0 ≠ ℓ) :
      Disjoint (topSeedSpan P).bits
        (Set.Ico ((∑ k ∈ Finset.range ℓ, levelSeedSliceBits P k) + u * P.nodeHashSeedBits ℓ)
          ((∑ k ∈ Finset.range ℓ, levelSeedSliceBits P k) + u * P.nodeHashSeedBits ℓ +
            P.nodeHashSeedBits ℓ)) := by
    have hd := seed_slot_disj P (Nat.zero_le _) hℓ (P.numNodes_pos 0) hu (Or.inl hne)
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.add_zero] at hd
    exact hd
  refine Set.disjoint_left.mpr fun i hi hiF => ?_
  rcases hiF with hnr | hdir | ⟨hpv, _⟩ | ⟨f, hp, hb⟩ | ⟨j, h2j, hjd, v, f, _, hp, hb⟩
  · simp only [nonRepStreamRegions, Set.mem_ofPred_eq] at hnr
    exact absurd hnr (by decide)
  · cases hdir
  · cases hpv
  · cases f with
    | seed =>
      exact Set.disjoint_left.mp
        (hsd (Nat.one_le_of_lt P.two_le_depth) u₁.isLt (by decide)) hi hb
    | hdr | btree | keys | quots => cases hp
  · cases f with
    | seed => exact Set.disjoint_left.mp (hsd hjd v.isLt (by omega)) hi hb
    | wait => cases hp
    | nodeMeta | sub3Seed | spillHdr | payload =>
      dsimp only [nodeSpanWith] at hp
      split_ifs at hp

private theorem rootSpan_disj_rootSubtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u u₁ : Fin ((canonicalSchedule h).numNodes 1)} (fr : RootSlot) (hne : u ≠ u₁) :
    Disjoint (rootSpanWith h .seeds u.val fr).bits
      ((rootSubtreeWriteFp h u₁).bits (rootSpanWith h .seeds u.val fr).port) :=
  Set.disjoint_left.mpr fun _ hi hiF => by
    rcases hiF with hnr | hdir | ⟨hpv, _⟩ | ⟨f, hp, hb⟩ | ⟨j, h2j, hjd, v, f, _, hp, hb⟩
    · exact rootSpan_port_not_nonRep h u.val fr hnr
    · exact rootSpan_port_ne_other h u.val fr (Or.inr (Or.inr (Or.inl rfl))) hdir
    · exact rootSpan_port_ne_other h u.val fr (Or.inr (Or.inr (Or.inr rfl))) hpv
    · exact Set.disjoint_left.mp (rootSpanWith_disjoint h (Or.inl rfl) u.isLt u₁.isLt
        (fun he => hne (Fin.ext (Prod.mk.inj he).1)) hp.symm) hi hb
    · exact Set.disjoint_left.mp
        (rootSpan_disj_nodeSpan h (Or.inl rfl) u.isLt h2j hjd v.isLt hp.symm) hi hb

private theorem nodeSpan_disj_rootSubtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {m : ℕ}
    (h2m : 2 ≤ m) (hmd : m ≤ (canonicalSchedule h).depth)
    (x : Fin ((canonicalSchedule h).numNodes m)) (fm : NodeSlot)
    (hout : ¬ (canonicalSchedule h).InSubtree 1 u₁ m x) :
    Disjoint (nodeSpanWith h .seeds m x.val fm).bits
      ((rootSubtreeWriteFp h u₁).bits (nodeSpanWith h .seeds m x.val fm).port) :=
  Set.disjoint_left.mpr fun _ hi hiF => by
    rcases hiF with hnr | hdir | ⟨hpv, hbv⟩ | ⟨f, hp, hb⟩ | ⟨j, h2j, hjd, v, f, hin, hp, hb⟩
    · exact nodeSpan_port_not_nonRep h m x.val fm hnr
    · exact nodeSpan_port_ne_shared h m x.val fm (Or.inr (Or.inr (Or.inr rfl))) hdir
    · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h m x.val fm hpv) hbv hi
    · exact Set.disjoint_left.mp
        (rootSpan_disj_nodeSpan h (Or.inl rfl) u₁.isLt h2m hmd x.isLt hp) hb hi
    · refine Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2m hmd h2j hjd
        x.isLt v.isLt (fun he => ?_) hp.symm) hi hb
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact hout ((Fin.ext (Prod.mk.inj he').1 : x = v).symm ▸ hin)

private theorem not_inSubtree_of_sibling_child {P : TreeSchedule}
    {u u₁ : Fin (P.numNodes 1)} (hne : u ≠ u₁) (b : Fin (2 ^ P.branchBits 1))
    {m : ℕ} {x : Fin (P.numNodes m)} (hx : P.InSubtree 2 (P.childNodeEquiv 1 (u, b)) m x) :
    ¬ P.InSubtree 1 u₁ m x := by
  rintro ⟨_, ha₁⟩
  obtain ⟨_, ha₂⟩ := (P.inSubtree_step_iff u x).mpr (Or.inr ⟨b, hx⟩)
  exact hne (ha₂.symm.trans ha₁)

private theorem rootSubtreeLayout_disj_sibling
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {u u₁ : Fin ((canonicalSchedule h).numNodes 1)} (hne : u ≠ u₁)
    (s : RootSubtreeSlot (canonicalSchedule h)) :
    let p := (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).span s
    Disjoint p.bits ((rootSubtreeWriteFp h u₁).bits p.port) := by
  let P := canonicalSchedule h
  cases s with
  | root fr => exact rootSpan_disj_rootSubtreeWriteFp h fr hne
  | child b s =>
    have ps := resolve_spec s P.two_le_depth (P.childNodeEquiv 1 (u, b))
    dsimp only [rootSubtreeLayoutWith, subtreeLayoutWith]
    rcases hr : s.resolve (P.childNodeEquiv 1 (u, b)) with ⟨m, x, fm⟩
    dsimp only [P] at hr ps
    rw [hr] at ps
    obtain ⟨h2m, hmd, hx, hin⟩ := ps
    exact nodeSpan_disj_rootSubtreeWriteFp h h2m hmd ⟨x, hx⟩ fm
      (not_inSubtree_of_sibling_child hne b hin)

/-! ## Section 2: Sibling and Level-1 Root-Subtree Framing -/

/-- Preserve a sibling level-1 `RootSubtreeRep` (`u ≠ u₁`) across any `ModifiesStore` bounded by
`rootSubtreeWriteFp h u₁`, given `tc' = tc` and bounded active-row agreement on `[0, tc)`. -/
theorem RootSubtreeRep.of_sibling_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w tc tc' : ℕ}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState}
    {u u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {r r' : AddressSpaceStore CoreRegion} {row row' : ℕ → ℕ}
    (hne : u ≠ u₁) (hmod : ModifiesStore (rootSubtreeWriteFp h u₁) r r')
    (hcnt : tc' = tc) (hrow : ∀ i < tc, row' i = row i)
    (hr : RootSubtreeRep (canonicalSchedule h) w scheme st u tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r) row) :
    RootSubtreeRep (canonicalSchedule h) w scheme st u tc'
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r') row' := by
  have hget : (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r' =
      (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r :=
    BitLayout.get_eq_of_disjoint _ hmod (fun _ => Set.notMem_empty _)
      (rootSubtreeLayout_disj_sibling h hne)
  rw [hget, hcnt]
  exact ⟨hr.rootNode.congr_row hrow, hr.children⟩

/-- Preserve `TreeStoreRep` across a `ModifiesStore` bounded by `rootSubtreeWriteFp h u₁`, exposing
the prior `(cnts, vals)`, `SharedRootPoolRep`, `RootPoolOverflowEmpty`, and all prior
`RootSubtreeRep`s to `hself`. Sibling roots are framed via `RootSubtreeRep.of_sibling_write`, and
`RootPoolOverflowEmpty` on `cnts'` follows from agreement on `[0, 2 * P.numNodes 1) \ {u₁.val}`. -/
theorem TreeStoreRep.of_rootSubtree_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard : ℕ}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {r r' : AddressSpaceStore CoreRegion}
    (hrep : TreeStoreRep h w scheme st padCard r)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (hmod : ModifiesStore (rootSubtreeWriteFp h u₁) r r')
    (hcl : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w ((r' .clmul).packWords w))
    (htop : st'.topSeed = st.topSeed) (hsc : st'.sentCount = st.sentCount)
    (hroots_ne : ∀ u : Fin ((canonicalSchedule h).numNodes 1), u ≠ u₁ →
      st'.roots u = st.roots u)
    (hinner_ne : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ j v → st'.inner j h2j hltj v = st.inner j h2j hltj v)
    (hleaves_ne : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      ¬ (canonicalSchedule h).InSubtree 1 u₁ (canonicalSchedule h).depth v →
      st'.leaves v = st.leaves v)
    (hself : ∀ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
      SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r) →
      RootPoolOverflowEmpty (canonicalSchedule h) cnts →
      (∀ u : Fin ((canonicalSchedule h).numNodes 1),
        RootSubtreeRep (canonicalSchedule h) w scheme st u (cnts u.val)
          ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).get r) (vals u.val)) →
      ∃ (cnts' : ℕ → ℕ) (vals' : ℕ → ℕ → ℕ),
        SharedRootPoolRep h w cnts' vals' (r' .rootPoolDir) ((rootPoolValSpan h).get r') ∧
        (∀ u < 2 * (canonicalSchedule h).numNodes 1, u ≠ u₁.val →
          cnts' u = cnts u ∧ ∀ i < cnts u, vals' u i = vals u i) ∧
        RootSubtreeRep (canonicalSchedule h) w scheme st' u₁ (cnts' u₁.val)
          ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get r') (vals' u₁.val)) :
    TreeStoreRep h w scheme st' padCard r' := by
  have hh := hmod.toBits_eq (Set.notMem_empty .hdr)
    (rootSubtreeWriteFp_hdr_tabs_empty h u₁ (Or.inl rfl))
  have ht := hmod.toBits_eq (Set.notMem_empty .tabs)
    (rootSubtreeWriteFp_hdr_tabs_empty h u₁ (Or.inr rfl))
  have htop_eq := BitSpan.get_eq_of_disjoint (topSeedSpan (canonicalSchedule h)) hmod
    (Set.notMem_empty _) (topSeedSpan_disj_rootSubtreeWriteFp h u₁)
  obtain ⟨hhdr, htabs⟩ := hdr_tabs_of_toBits hsc hh ht hrep.hdrRep hrep.tabsRep
  obtain ⟨cnts, vals, hpool, hov, hfor⟩ := hrep.forest
  obtain ⟨cnts', vals', hpool', hsib, hnew⟩ := hself cnts vals hpool hov hfor
  have hov' : RootPoolOverflowEmpty (canonicalSchedule h) cnts' := fun u hlo hhi =>
    (hsib u hhi (Nat.ne_of_gt (u₁.isLt.trans_le hlo))).1.trans (hov u hlo hhi)
  refine ⟨hrep.val_le_two_pow, hcl, hhdr, htabs, htop.trans (htop_eq.symm ▸ hrep.topSeedRep),
    cnts', vals', hpool', hov', fun u => ?_⟩
  rcases eq_or_ne u u₁ with rfl | hne
  · exact hnew
  · have hu2 : u.val < 2 * (canonicalSchedule h).numNodes 1 :=
      u.isLt.trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos)
    obtain ⟨hcnt, hrow⟩ := hsib u.val hu2 (fun he => hne (Fin.ext he))
    have hsu := (hfor u).of_sibling_write hne hmod hcnt hrow
    exact ⟨(hroots_ne u hne).symm ▸ hsu.rootNode, fun b => (hsu.children b).congr_state
      (fun j h2j hltj x hx => hinner_ne j h2j hltj x (not_inSubtree_of_sibling_child hne b hx))
      (fun x hx => hleaves_ne x (not_inSubtree_of_sibling_child hne b hx))⟩

/-! ## Section 3: Localized Level-`ℓ₀ ≥ 2` Subtree-and-Spine Framing -/

private theorem rootSeed_disj_subtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ} (h2 : 2 ≤ ℓ₀)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2) u₀
    Disjoint (rootSpanWith h .seeds u₁.val .seed).bits
      ((subtreeWriteFp h ℓ₀ h2 u₀).bits (rootSpanWith h .seeds u₁.val .seed).port) := by
  intro u₁
  refine Set.disjoint_left.mpr fun _ hi hiF => ?_
  rcases hiF with hnr | hdir | ⟨hpv, _⟩ | ⟨f, hfne, hp, hb⟩ |
      ⟨j, h2j, hjd, hlt, f, _, hp, hb⟩ | ⟨j, h2j, hjd, v, f, _, hp, hb⟩
  · exact rootSpan_port_not_nonRep h u₁.val .seed hnr
  · exact rootSpan_port_ne_other h u₁.val .seed (Or.inr (Or.inr (Or.inl rfl))) hdir
  · exact rootSpan_port_ne_other h u₁.val .seed (Or.inr (Or.inr (Or.inr rfl))) hpv
  · exact Set.disjoint_left.mp (rootSpanWith_disjoint h (Or.inl rfl) u₁.isLt u₁.isLt
      (fun he => hfne (Prod.mk.inj he).2.symm) hp.symm) hi hb
  · exact Set.disjoint_left.mp
      (rootSpan_disj_nodeSpan h (Or.inl rfl) u₁.isLt h2j hjd (Fin.isLt _) hp.symm) hi hb
  · exact Set.disjoint_left.mp
      (rootSpan_disj_nodeSpan h (Or.inl rfl) u₁.isLt h2j hjd v.isLt hp.symm) hi hb

private theorem nodeSpan_disj_subtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ m : ℕ} (h2 : 2 ≤ ℓ₀)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (h2m : 2 ≤ m) (hmd : m ≤ (canonicalSchedule h).depth)
    (x : Fin ((canonicalSchedule h).numNodes m)) (fm : NodeSlot)
    (hnot_sub : ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ m x)
    (hnot_anc : ∀ hlt : m < ℓ₀, x = (canonicalSchedule h).ancestorAt hlt.le u₀ →
      ¬ (fm = .wait ∨ fm = .nodeMeta ∨ fm = .payload)) :
    Disjoint (nodeSpanWith h .seeds m x.val fm).bits
      ((subtreeWriteFp h ℓ₀ h2 u₀).bits (nodeSpanWith h .seeds m x.val fm).port) :=
  Set.disjoint_left.mpr fun _ hi hiF => by
    let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2) u₀
    rcases hiF with hnr | hdir | ⟨hpv, hbv⟩ | ⟨f, _, hp, hb⟩ |
        ⟨j, h2j, hjd, hlt, f, hf, hp, hb⟩ | ⟨j, h2j, hjd, v, f, hin, hp, hb⟩
    · exact nodeSpan_port_not_nonRep h m x.val fm hnr
    · exact nodeSpan_port_ne_shared h m x.val fm (Or.inr (Or.inr (Or.inr rfl))) hdir
    · exact Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h m x.val fm hpv) hbv hi
    · exact Set.disjoint_left.mp
        (rootSpan_disj_nodeSpan h (Or.inl rfl) u₁.isLt h2m hmd x.isLt hp) hb hi
    · refine Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2m hmd h2j hjd
        x.isLt (Fin.isLt _) (fun he => ?_) hp.symm) hi hb
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      obtain ⟨hxv, rfl⟩ := Prod.mk.inj he'
      exact hnot_anc hlt (Fin.ext hxv) hf
    · refine Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2m hmd h2j hjd
        x.isLt v.isLt (fun he => ?_) hp.symm) hi hb
      obtain ⟨rfl, he'⟩ := Prod.mk.inj he
      exact hnot_sub ((Fin.ext (Prod.mk.inj he').1 : x = v).symm ▸ hin)

private theorem offSpine_not_sub_not_anc {P : TreeSchedule} {ℓ₀ j m : ℕ}
    (hlt : j < ℓ₀) (u₀ : Fin (P.numNodes ℓ₀)) (hm : j + 1 ≤ m) (x : Fin (P.numNodes m))
    (hne : P.ancestorAt hm x ≠ P.ancestorAt hlt u₀) :
    ¬ P.InSubtree ℓ₀ u₀ m x ∧ ∀ hmlt : m < ℓ₀, x ≠ P.ancestorAt hmlt.le u₀ :=
  ⟨fun ⟨h0m, ha⟩ => hne (by rw [← P.ancestorAt_trans hlt h0m x, ha]),
   fun hmlt hx => hne (by rw [hx, P.ancestorAt_trans hm hmlt.le u₀])⟩

private theorem offSpineLayout_disj_subtreeWriteFp
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (h2 : 2 ≤ ℓ₀) (hℓ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (k : OffSpineSlot (canonicalSchedule h) ℓ₀ u₀) :
    let p := (offSpineLayoutWith h .seeds (Or.inl rfl) ℓ₀ hℓ u₀).span k
    Disjoint p.bits ((subtreeWriteFp h ℓ₀ h2 u₀).bits p.port) := by
  let P := canonicalSchedule h
  have pk := offSpine_resolve_spec hℓ u₀ k
  dsimp only [offSpineLayoutWith, subtreeLayoutWith]
  rcases hr : k.slot.resolve (P.childNodeEquiv k.lvl (P.ancestorAt k.hlt.le u₀, k.branch)) with
    ⟨m, x, fm⟩
  dsimp only [P] at hr pk
  rw [hr] at pk
  obtain ⟨hm, hmd, hx, _, hne, _⟩ := pk
  obtain ⟨hns, hna⟩ := offSpine_not_sub_not_anc k.hlt u₀ hm ⟨x, hx⟩ hne
  exact nodeSpan_disj_subtreeWriteFp h h2 u₀ ((Nat.succ_le_succ k.h1).trans hm) hmd ⟨x, hx⟩ fm
    hns (fun hmlt heq => (hna hmlt heq).elim)

/-- Preserve `TreeStoreRep` across a `ModifiesStore` bounded by `subtreeWriteFp h ℓ₀ h2 u₀`
(`2 ≤ ℓ₀ ≤ depth`). Delegates sibling roots, `topSeedSpan`, `.hdr`, `.tabs`, and
`RootPoolOverflowEmpty` to `TreeStoreRep.of_rootSubtree_write`, frames off-spine subtrees via
`RootSubtreeRep.focus`, and passes the prior `(cnts, vals)`, `SharedRootPoolRep`, `AncSpineRep`,
and preserved ancestor `.seed`/`.sub3Seed` spans into `hself`. -/
theorem TreeStoreRep.of_subtree_write {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w padCard ℓ₀ : ℕ}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {r r' : AddressSpaceStore CoreRegion}
    (hrep : TreeStoreRep h w scheme st padCard r)
    (h2 : 2 ≤ ℓ₀) (hℓ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hmod : ModifiesStore (subtreeWriteFp h ℓ₀ h2 u₀) r r')
    (hcl : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w ((r' .clmul).packWords w))
    (htop : st'.topSeed = st.topSeed) (hsc : st'.sentCount = st.sentCount)
    (hroots_ne : ∀ u : Fin ((canonicalSchedule h).numNodes 1),
      u ≠ (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt h2) u₀ →
      st'.roots u = st.roots u)
    (hinner_ne : ∀ (j : ℕ) (h2j : 2 ≤ j) (hltj : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ j v →
      (∀ hlt : j < ℓ₀, v ≠ (canonicalSchedule h).ancestorAt hlt.le u₀) →
      st'.inner j h2j hltj v = st.inner j h2j hltj v)
    (hleaves_ne : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      ¬ (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
      st'.leaves v = st.leaves v)
    (hself :
      let P := canonicalSchedule h
      let u₁ := P.ancestorAt (Nat.one_le_of_lt h2) u₀
      ∀ (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ),
        SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r) →
        RootPoolOverflowEmpty P cnts →
        (∀ u : Fin (P.numNodes 1),
          RootNodeRep P w (st.roots u) (cnts u.val)
            (fun f => (rootSpanWith h .seeds u.val f).get r) (vals u.val)) →
        AncSpineRep P w st ℓ₀ h2 hℓ u₀ (cnts u₁.val)
          ((ancSpineLayoutWith h .seeds (Or.inl rfl) ℓ₀ h2 hℓ u₀).get r) (vals u₁.val) →
        (rootSpanWith h .seeds u₁.val .seed).get r' =
          (rootSpanWith h .seeds u₁.val .seed).get r →
        (∀ (j : ℕ) (_ : 2 ≤ j) (hlt : j < ℓ₀) (f : NodeSlot),
          (f = .seed ∨ f = .sub3Seed) →
          (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).get r' =
            (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).get r) →
        ∃ (cnts' : ℕ → ℕ) (vals' : ℕ → ℕ → ℕ),
          SharedRootPoolRep h w cnts' vals' (r' .rootPoolDir) ((rootPoolValSpan h).get r') ∧
          (∀ u < 2 * P.numNodes 1, u ≠ u₁.val →
            cnts' u = cnts u ∧ ∀ i < cnts u, vals' u i = vals u i) ∧
          SubtreeRep P w scheme st' ℓ₀ h2 hℓ u₀
            ((subtreeLayoutWith h .seeds (Or.inl rfl) ℓ₀ h2 hℓ u₀).get r') ∧
          AncSpineRep P w st' ℓ₀ h2 hℓ u₀ (cnts' u₁.val)
            ((ancSpineLayoutWith h .seeds (Or.inl rfl) ℓ₀ h2 hℓ u₀).get r') (vals' u₁.val)) :
    TreeStoreRep h w scheme st' padCard r' := by
  let P := canonicalSchedule h
  let u₁ := P.ancestorAt (Nat.one_le_of_lt h2) u₀
  have hout_sub {j : ℕ} {v : Fin (P.numNodes j)} (hno : ¬ P.InSubtree 1 u₁ j v) :
      ¬ P.InSubtree ℓ₀ u₀ j v := fun ⟨h0j, ha⟩ =>
    hno ⟨(Nat.one_le_of_lt h2).trans h0j,
      by rw [← P.ancestorAt_trans (Nat.one_le_of_lt h2) h0j v, ha]⟩
  have hmod_r := hmod.mono (subtreeWriteFp_sub_rootSubtreeWriteFp h h2 u₀) Set.Subset.rfl
  refine hrep.of_rootSubtree_write u₁ hmod_r hcl htop hsc hroots_ne
    (fun j h2j hltj v hno => hinner_ne j h2j hltj v (hout_sub hno) fun hlt hv =>
      hno ⟨Nat.one_le_of_lt h2j, by rw [hv, P.ancestorAt_trans]⟩)
    (fun v hno => hleaves_ne v (hout_sub hno)) fun cnts vals hpool hov hfor => ?_
  obtain ⟨_, hanc, hoff⟩ :=
    (RootSubtreeRep.focus h (Or.inl rfl) h2 hℓ u₀ _ r _).mp (hfor u₁)
  have hrs := BitSpan.get_eq_of_disjoint (rootSpanWith h .seeds u₁.val .seed) hmod
    (Set.notMem_empty _) (rootSeed_disj_subtreeWriteFp h h2 u₀)
  have has : ∀ (j : ℕ) (_ : 2 ≤ j) (hlt : j < ℓ₀) (f : NodeSlot),
      (f = .seed ∨ f = .sub3Seed) →
      (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).get r' =
        (nodeSpanWith h .seeds j (P.ancestorAt hlt.le u₀).val f).get r :=
    fun j h2j hlt f hf => BitSpan.get_eq_of_disjoint _ hmod (Set.notMem_empty _)
      (nodeSpan_disj_subtreeWriteFp h h2 u₀ h2j (hlt.le.trans hℓ) (P.ancestorAt hlt.le u₀) f
        (fun ⟨h0j, _⟩ => Nat.not_lt.mpr h0j hlt) fun _ _ hb => by
          rcases hf with rfl | rfl <;> rcases hb with hc | hc | hc <;> cases hc)
  obtain ⟨cnts', vals', hpool', hsib, hsub', hanc'⟩ :=
    hself cnts vals hpool hov (fun u => (hfor u).rootNode) hanc hrs has
  have hoff_eq := BitLayout.get_eq_of_disjoint
    (offSpineLayoutWith h .seeds (Or.inl rfl) ℓ₀ hℓ u₀) hmod
    (fun _ => Set.notMem_empty _) (offSpineLayout_disj_subtreeWriteFp h h2 hℓ u₀)
  refine ⟨cnts', vals', hpool', hsib,
    (RootSubtreeRep.focus h (Or.inl rfl) h2 hℓ u₀ _ r' _).mpr ⟨hsub', hanc', ?_⟩⟩
  rw [hoff_eq]
  intro j h1 hlt b hne
  have hbr {m : ℕ} {x : Fin (P.numNodes m)}
      (hx : P.InSubtree (j + 1) (P.childNodeEquiv j (P.ancestorAt hlt.le u₀, b)) m x) :=
    offSpine_not_sub_not_anc hlt u₀ hx.1 x fun he => hne <| by
      have hcb := congrArg (P.childBranch j) (hx.2.symm.trans he)
      rwa [P.childBranch_childNodeEquiv] at hcb
  exact (hoff j h1 hlt b hne).congr_state
    (fun m h2m hltm x hx => hinner_ne m h2m hltm x (hbr hx).1 (hbr hx).2)
    (fun x hx => hleaves_ne x (hbr hx).1)

end Framing

/-- Closed witness at `ℓ₀ = 3` (via `Ops.exists_validRegime_four_le_depth`, without unfolding
`thresholdLogN`) checking `subtreeWriteFp` inclusion in `rootSubtreeWriteFp` and disjointness of
`topSeedSpan`, sibling level-1 root layouts, the owning root's `.seed` slot, and every off-spine
slot. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1)
      (h3 : 3 ≤ (canonicalSchedule h).depth),
      let P := canonicalSchedule h
      let u₀ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      let u₁ := P.ancestorAt (Nat.one_le_of_lt (by decide : 2 ≤ 3)) u₀
      (∀ rg, (subtreeWriteFp h 3 (by decide) u₀).bits rg ⊆ (rootSubtreeWriteFp h u₁).bits rg) ∧
      Disjoint (topSeedSpan P).bits ((rootSubtreeWriteFp h u₁).bits .seeds) ∧
      (∀ (u : Fin (P.numNodes 1)), u ≠ u₁ → ∀ s : RootSubtreeSlot P,
        let p := (rootSubtreeLayoutWith h .seeds (Or.inl rfl) u).span s
        Disjoint p.bits ((rootSubtreeWriteFp h u₁).bits p.port)) ∧
      Disjoint (rootSpanWith h .seeds u₁.val .seed).bits
        ((subtreeWriteFp h 3 (by decide) u₀).bits .seeds) ∧
      (∀ k : OffSpineSlot P 3 u₀,
        let p := (offSpineLayoutWith h .seeds (Or.inl rfl) 3 h3 u₀).span k
        Disjoint p.bits ((subtreeWriteFp h 3 (by decide) u₀).bits p.port)) := by
  obtain ⟨L, h, _, hd4⟩ := Ops.exists_validRegime_four_le_depth
  have h3 : 3 ≤ (canonicalSchedule h).depth := Nat.le_of_succ_le hd4
  let u₀ : Fin ((canonicalSchedule h).numNodes 3) := ⟨0, (canonicalSchedule h).numNodes_pos 3⟩
  let u₁ := (canonicalSchedule h).ancestorAt (Nat.one_le_of_lt (by decide : 2 ≤ 3)) u₀
  exact ⟨L, h, h3, subtreeWriteFp_sub_rootSubtreeWriteFp h (by decide) u₀,
    topSeedSpan_disj_rootSubtreeWriteFp h u₁,
    fun _ hne s => rootSubtreeLayout_disj_sibling h hne s,
    rootSeed_disj_subtreeWriteFp h (by decide) u₀,
    offSpineLayout_disj_subtreeWriteFp h (by decide) h3 u₀⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSpace

end
