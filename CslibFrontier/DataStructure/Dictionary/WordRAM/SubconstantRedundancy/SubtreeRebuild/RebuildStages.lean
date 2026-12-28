/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass2Prep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Pass3AncWalk
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Subtree Rebuild Post-Pass-2 Framing and Stage-1 Program

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5 and Section 5.6). Proves the post-Pass-2 framing theorem
`rebuild_post_pass2` lifting `Pass2RelocatePost` onto `coreView` via
`Layout.coreLayout_get_eq_of_le` and `RootPoolRep.of_dir_poolSlot`, and defines the `57`-word
Stage-1 program `rebuildStage1Prog` composing `sortAndPass1AssignProg` with conditional
`rootPoolPreAllocGenProg` at `ℓ₀ = 1, opMode ∈ {0, 1}` while transporting `oldCode` low bits across
slab promotion.

## Main definitions

* `SubtreeRebuild.RebuildPass2Post`: post-Pass-2 `coreView` framing and widened `RootPoolRep`
  summary record.
* `SubtreeRebuild.RebuildStage1Args`, `SubtreeRebuild.encRebuildStage1Args`: `57`-word Stage-1
  argument record and faithful register encoding.
* `SubtreeRebuild.RebuildLeafBuf`, `SubtreeRebuild.rebuildStage1Prog`,
  `SubtreeRebuild.RebuildStage1Pre`, `SubtreeRebuild.rebuildStage1Add`,
  `SubtreeRebuild.rebuildStage1Cost`, `SubtreeRebuild.RebuildStage1Ctx`,
  `SubtreeRebuild.RebuildStage1Post`: shared leaf-coordinate item-buffer invariant, Stage-1
  program, non-exposed safety domain, push count, cost bound, and `base = 0` specification records.

## Main results

* `SubtreeRebuild.rebuild_post_pass2`: lifts `Pass2RelocatePost` onto `coreView`, constructs
  `RootPoolRep (2 ^ fe.valBits)` preserving all active slots of buckets `u ≠ u₁` and, at `2 ≤ ℓ₀`,
  all non-external active slots of `u₁`, and preserves non-external strict-ancestor inner-table
  `(quot, val)` slots and potentials.
* `SubtreeRebuild.realizesBounded_rebuildStage1`, `SubtreeRebuild.rebuildStage1_spec`:
  uniform `RealizesBounded .exact` (`work = 0`) and `base = 0` `Memory.FramedTriple` for Stage 1.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open BitPackedArray Bitstream DfsCoordSpec DfsLevelDesc InnerStorageTable InnerStorageWait Layout
open LeafMinimap LeafSort Ops RootPool RootStorage SubtreeHarvest
open SubtreePrePass SubtreeSample SubtreeSpace UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt mul_trichotomy)
open scoped BigOperators

/-! ## Section 1: Canonical Slot-Code Decoding Classification and Post-Pass-2 Framing -/

section Decode

variable {U V n R p_min q_min p_max q_max : ℕ}

private abbrev RbDescRep (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (mem : ℕ → ℕ) : Prop :=
  LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
    (canonicalTreeLayout h w base).mm.streamBase (canonicalTreeLayout h w base).dfs.descBaseOff
    (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap mem

private abbrev RbDecAt (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₁ u₀ extLen : ℕ) (mem m' : ℕ → ℕ) : Prop :=
  RbDescRep h w base m' ∧ ∀ r < extLen,
    readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀) m' r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀) mem r

private theorem rb_inner_slot_in_span {w base j sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlt : j < (canonicalSchedule h).depth) (u : ℕ)
    (hsl : sl < (canonicalSchedule h).tableCap j) :
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j u
    let p := nodeSpanWith h .seeds j u .payload
    let off := ie.payloadBitOff + sl * (ie.quotBits + ie.valBits) + ie.quotBits
    ie.payloadBitOff ≤ off ∧ off + valLowBitsOf h ≤ ie.payloadBitOff + innerPayloadBits ie ∧
    ∀ t, off ≤ coreStreamCut h 25 + t → coreStreamCut h 25 + t < off + valLowBitsOf h →
      t ∈ p.bits := by
  intro ie p off
  obtain ⟨hoff, hlen⟩ := rebuild_inner_pay_eq (w := w) (base := base) h hlt u
  have hoff' : coreStreamCut h 25 + p.off = ie.payloadBitOff := hoff
  have hlen' : p.len = innerPayloadBits ie := hlen
  have hsp : off + ie.valBits ≤ ie.payloadBitOff + innerPayloadBits ie := inner_slot_pay_le hsl
  have hlv : valLowBitsOf h ≤ ie.valBits := (valLowBitsOf_le h).1
  exact ⟨by omega, by omega, fun t ha hb => show p.off ≤ t ∧ t < p.off + p.len by omega⟩

private theorem rb_leaf_slot_in_span {w base u sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hsl : sl < leafN (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let p := nodeSpanWith h .seeds P.depth u .payload
    let off := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u + sl * tl.sp.memBits
    ∀ t, off ≤ coreStreamCut h 25 + t → coreStreamCut h 25 + t < off + valLowBitsOf h →
      t ∈ p.bits := by
  intro P tl p off t ha hb
  obtain ⟨hoff, hlen⟩ := rebuild_leaf_pay_eq (w := w) (base := base) h u
  have hoff' : coreStreamCut h 25 + p.off =
      leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u := hoff
  have hlen' : p.len = leafN P * tl.sp.memBits := hlen
  have hsm : sl * tl.sp.memBits + tl.sp.memBits ≤ leafN P * tl.sp.memBits :=
    mul_add_le_of_lt hsl
  have hlv : valLowBitsOf h ≤ tl.sp.memBits := (valLowBitsOf_le h).2
  exact show p.off ≤ t ∧ t < p.off + p.len by omega

private theorem rb_decode_cases {w base ℓ₀ u₁ count1 extLen code : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) {mem : ℕ → ℕ}
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val) ℓ₀ count1 extLen mem)
    (hcnt_tc : ℓ₀ = 1 → count1 ≤ (canonicalSchedule h).tableCap 1)
    (hact : CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
      ℓ₀ count1 extLen code) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val
    (∃ s < count1,
      (ℓ₀ = 1 ∨ ∃ r < extLen, (readExtEntry dec mem r).jExt = 1 ∧
        (readExtEntry dec mem r).sExt = s) ∧
      ∀ m', RbDecAt h w base ℓ₀ u₁ u₀.val extLen mem m' →
        decodeSlotOff dec m' code = decodePoolSlotOff (rootPoolEnv tl.fe) u₁ s m') ∨
    (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j < P.depth) (v : Fin (P.numNodes j)) (sl : ℕ),
      P.InSubtree ℓ₀ u₀ j v ∧ sl < P.tableCap j ∧
      let ie := nodeInnerTableEnv h w tl.mm.streamBase j v.val
      ∀ m', RbDecAt h w base ℓ₀ u₁ u₀.val extLen mem m' →
        decodeSlotOff dec m' code =
          ie.payloadBitOff + sl * (ie.quotBits + ie.valBits) + ie.quotBits) ∨
    (∃ (v : Fin (P.numNodes P.depth)) (sl : ℕ),
      P.InSubtree ℓ₀ u₀ P.depth v ∧ sl < leafN P ∧
      ∀ m', RbDecAt h w base ℓ₀ u₁ u₀.val extLen mem m' →
        decodeSlotOff dec m' code =
          leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val + sl * tl.sp.memBits) ∨
    (2 ≤ ℓ₀ ∧ ∃ r < extLen, ∃ (j : ℕ) (_ : 2 ≤ j) (hlt : j < ℓ₀) (sl : ℕ),
      (readExtEntry dec mem r).jExt = j ∧ (readExtEntry dec mem r).sExt = sl ∧
      sl < P.tableCap j ∧
      let ie := nodeInnerTableEnv h w tl.mm.streamBase j (P.ancestorAt hlt.le u₀).val
      ∀ m', RbDecAt h w base ℓ₀ u₁ u₀.val extLen mem m' →
        decodeSlotOff dec m' code =
          ie.payloadBitOff + sl * (ie.quotBits + ie.valBits) + ie.quotBits) := by
  dsimp only
  let P := canonicalSchedule h
  have hp := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  rcases hact with ⟨hℓ1, s, hs, hc⟩ | ⟨j, rel, sl, h2j, h0j, hlt, hrel, hsl, hc⟩ |
      ⟨rel, sl, hrel, hsl, hc⟩ | ⟨h2₀, r, hr, hc⟩
  · subst hℓ1
    have hsq := (hs.trans_le (hcnt_tc rfl)).trans (hp.tableCap_lt 1 le_rfl P.two_le_depth)
    refine Or.inl ⟨s, hs, Or.inl rfl, fun m' _ => ?_⟩
    rw [hc]
    exact harvest_decodeSlotOff_root_eq m' hsq
  · obtain ⟨hv, hin⟩ := inSubtree_of_rel h0j u₀ hrel
    refine Or.inr (Or.inl ⟨j, h2j, hlt, ⟨_, hv⟩, sl, hin, hsl, fun _ ⟨hd', _⟩ => ?_⟩)
    rw [hc]
    exact harvest_decodeSlotOff_inner_eq hd' h2j hlt
      (hrel.trans (hp.subtreeCount_lt j h0j hlt.le)) (hsl.trans (hp.tableCap_lt j h0j hlt))
  · obtain ⟨hv, hin⟩ := inSubtree_of_rel hℓ₀ u₀ hrel
    refine Or.inr (Or.inr (Or.inl ⟨⟨_, hv⟩, sl, hin, hsl, fun m' _ => ?_⟩))
    rw [hc, decodeSlotOff_leaf_eq m' (hrel.trans (hp.subtreeCount_lt P.depth hℓ₀ le_rfl))
      (hsl.trans hp.leafN_lt)]
    dsimp only [leafSlotsBitOff]
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc]
    rfl
  · have hrq := (hr.trans_le hext.len_le_delta).trans hp.extBound_lt
    obtain ⟨hj1, hjlt, hs1, hs2⟩ := hext.entry_valid r hr
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val
    have hjs (m' : ℕ → ℕ) (heq : readExtEntry dec m' r = readExtEntry dec mem r) :
        readExtSlotLvl dec m' r = readExtSlotLvl dec mem r ∧
        readExtSlotIdx dec m' r = readExtSlotIdx dec mem r :=
      ⟨congrArg ExtEntry.jExt heq, congrArg ExtEntry.sExt heq⟩
    by_cases heq1 : readExtSlotLvl dec mem r = 1
    · refine Or.inl ⟨_, hs1 heq1, Or.inr ⟨r, hr, heq1, rfl⟩, fun m' ⟨_, heq⟩ => ?_⟩
      obtain ⟨hje, hse⟩ := hjs m' (heq r hr)
      obtain ⟨hd1, _⟩ := decodeSlotOff_canonical_ext (w := w) (base := base)
        (ℓ₀ := ℓ₀) (rootU1 := u₁) (u₀ := u₀.val) (mem := m') h hrq
      rw [hc, hd1 (hje.trans heq1).le, hse]
    · have h2j : 2 ≤ readExtSlotLvl dec mem r := Nat.lt_of_le_of_ne hj1 (Ne.symm heq1)
      refine Or.inr (Or.inr (Or.inr ⟨h2₀, r, hr, _, h2j, hjlt, _, rfl, rfl, hs2 h2j,
        fun m' ⟨hd', heq⟩ => ?_⟩))
      obtain ⟨hje, hse⟩ := hjs m' (heq r hr)
      obtain ⟨_, hd2⟩ := decodeSlotOff_canonical_ext (w := w) (base := base)
        (ℓ₀ := ℓ₀) (rootU1 := u₁) (u₀ := u₀.val) (mem := m') h hrq
      rw [hc, hd2 (h2j.trans_eq hje.symm) (hje.le.trans (hjlt.le.trans hℓ₀)) hd',
        hje, hse, Nat.shiftRight_eq_div_pow, ← (canonicalSchedule h).ancestorAt_val hjlt.le u₀]
      rfl

private theorem rb_oldCode_low_transport {w base ℓ₀ u₁ count1 extLen code : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hV : V ≤ 2 ^ w)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1)
    {cnts cnts' : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ}
    {F : StoreFootprint CoreRegion} {m m' : ℕ → ℕ}
    (hmod : ModifiesStore F (coreView h w base m) (coreView h w base m'))
    (hval_only : ∀ i ∈ F.bits .valStore, i ∈ (rootPoolValSpan h).bits)
    (hdesc : RbDescRep h w base m) (hdesc' : RbDescRep h w base m')
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val) ℓ₀ count1 extLen m)
    (hext_eq : ∀ r < extLen,
      readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val) m' r =
        readExtEntry (mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val) m r)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts vals m)
    (hrep' : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) cnts' vals' m')
    (hc1 : count1 ≤ cnts u₁) (hc1' : count1 ≤ cnts' u₁)
    (hvu : ∀ s < count1, vals' u₁ s = vals u₁ s)
    (hact : CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
      ℓ₀ count1 extLen code) :
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ u₁ u₀.val
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    readBitsAt sb (decodeSlotOff dec m' code) (valLowBitsOf h) w m' =
      readBitsAt sb (decodeSlotOff dec m code) (valLowBitsOf h) w m := by
  dsimp only
  let fe := (canonicalTreeLayout h w base).fe
  have hlv_w : valLowBitsOf h ≤ w := valLowBitsOf_le_w h hV
  have htc : count1 ≤ (canonicalSchedule h).tableCap 1 :=
    hc1.trans (hrep.root_bounds u₁ (lt_rootPoolEnv_numRoots (fe := fe) hu₁)).1
  have hno (j u : ℕ) : ∀ i ∈ (nodeSpanWith h .seeds j u .payload).bits, i ∉ F.bits .valStore :=
    fun _ hi hF => Set.disjoint_left.mp
      (nodeSpan_disj_rootPoolVal h j u .payload (nodeSpan_payload_port h j u)) (hval_only _ hF) hi
  have hd0 : RbDecAt h w base ℓ₀ u₁ u₀.val extLen m m := ⟨hdesc, fun _ _ => rfl⟩
  have hd1 : RbDecAt h w base ℓ₀ u₁ u₀.val extLen m m' := ⟨hdesc', hext_eq⟩
  rcases rb_decode_cases h h1 hℓ₀ u₀ hext (fun _ => htc) hact with
      ⟨s, hs, _, hoff⟩ | ⟨j, h2j, hlt, v, _, _, hsl, hoff⟩ |
      ⟨v, _, _, hsl, hoff⟩ | ⟨_, _, _, j, h2j, hlt, _, _, _, hsl, hoff⟩
  · rw [hoff m' hd1, hoff m hd0,
      decodePoolSlotOff_lowBits_of_rep hV hrep' hu₁ (hs.trans_le hc1'),
      decodePoolSlotOff_lowBits_of_rep hV hrep hu₁ (hs.trans_le hc1), hvu s hs]
  · obtain ⟨hlo, hhi, _⟩ := rb_inner_slot_in_span (w := w) (base := base) h hlt v.val hsl
    rw [hoff m' hd1, hoff m hd0]
    exact rebuild_inner_low_of_mod h h2j hlt v hmod hlv_w hlo hhi (fun i hi _ _ => hno j _ i hi)
  · rw [hoff m' hd1, hoff m hd0]
    exact rebuild_leaf_low_of_mod h v hsl hmod hlv_w (valLowBitsOf_le h).2 (hno _ _)
  · have hjd := hlt.trans_le hℓ₀
    obtain ⟨hlo, hhi, _⟩ := rb_inner_slot_in_span (w := w) (base := base) h hjd
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val hsl
    rw [hoff m' hd1, hoff m hd0]
    exact rebuild_inner_low_of_mod h h2j hjd _ hmod hlv_w hlo hhi (fun i hi _ _ => hno j _ i hi)

/-- Post-Pass-2 `coreView` summary record produced by `rebuild_post_pass2` at `base = 0`. -/
structure RebuildPass2Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ extLen opMode : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₁ s₂ : Memory.State) : Prop where
  /-- Pass-2 `coreView` frame restricted to `pass2Footprint Set.univ` (empty outside the `6`
  workspace regions and `.valStore`). -/
  mod_p2 : ModifiesStore (pass2Footprint Set.univ)
    (coreView h w 0 s₁.mem) (coreView h w 0 s₂.mem)
  /-- Pass-2 `coreView` frame widened into `rebuildFp`. -/
  mod_reb : ModifiesStore (rebuildFp h ℓ₀ u₀ u₁ opMode)
    (coreView h w 0 s₁.mem) (coreView h w 0 s₂.mem)
  /-- Shared root-pool potential is unchanged for every count vector. -/
  poolPot_eq : ∀ c,
    rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe) c s₂.mem =
      rootPoolPot (rootPoolEnv (canonicalTreeLayout h w 0).fe) c s₁.mem
  /-- Total level-1 forest potential is unchanged. -/
  forestPot_eq : rootForestPot (canonicalTreeLayout h w 0).fe s₂.mem =
    rootForestPot (canonicalTreeLayout h w 0).fe s₁.mem
  /-- Widened `RootPoolRep (2 ^ fe.valBits)` preserving all sibling/overflow active slots and, at
  `2 ≤ ℓ₀`, all non-external active slots of `u₁`, with low bits matching `decodePoolSlotOff`. -/
  pool :
    let fe := (canonicalTreeLayout h w 0).fe
    let pe := rootPoolEnv fe
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    ∃ rawVals : ℕ → ℕ → ℕ,
      RootPoolRep (2 ^ fe.valBits) pe cnts rawVals s₂.mem ∧
      (∀ u < 2 * fe.numRoots, u ≠ u₁ → ∀ i < cnts u, rawVals u i = vals u i) ∧
      (2 ≤ ℓ₀ → ∀ s < cnts u₁,
        (∀ r < extLen, (readExtEntry dec s₁.mem r).jExt = 1 →
          (readExtEntry dec s₁.mem r).sExt ≠ s) →
        rawVals u₁ s = vals u₁ s) ∧
      (∀ s, rawVals u₁ s % 2 ^ valLowBitsOf h =
        readBitsAt fe.streamBase (decodePoolSlotOff pe u₁ s s₁.mem) (valLowBitsOf h) w s₂.mem)
  /-- At `2 ≤ ℓ₀`, every non-external slot of every strict-ancestor inner node preserves its
  quotient and value slices across Pass 2. -/
  anc_inner_keep :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    ∀ (j : ℕ) (_ : 2 ≤ j) (hlt : j < ℓ₀) (sl : Fin (P.tableCap j)),
      let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
        (P.ancestorAt hlt.le u₀).val
      (∀ r < extLen, (readExtEntry dec s₁.mem r).jExt = j →
        (readExtEntry dec s₁.mem r).sExt ≠ sl.val) →
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie)
          ie.quotBits w s₂.mem =
        readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie)
          ie.quotBits w s₁.mem ∧
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
          ie.valBits w s₂.mem =
        readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
          ie.valBits w s₁.mem

private abbrev rbP2ValBits (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ u₀ : ℕ) {len : ℕ} (newCode : Fin len → ℕ) (m₁ : ℕ → ℕ) : Set ℕ :=
  { t | ∃ k : Fin len,
    decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀) m₁ (newCode k) ≤
      (rootPoolEnv (canonicalTreeLayout h w 0).fe).valPoolBitOff + t ∧
    (rootPoolEnv (canonicalTreeLayout h w 0).fe).valPoolBitOff + t <
      decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀) m₁ (newCode k) + valLowBitsOf h }

private structure RbP2Env (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ count1 extLen : ℕ) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth
  hu₁ : u₁ < (canonicalSchedule h).numNodes 1
  hdesc : RbDescRep h w 0 mem
  hext : ExtTabValid (canonicalSchedule h)
    (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) ℓ₀ count1 extLen mem
  hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals mem
  hc1 : count1 ≤ cnts u₁

private theorem rb_pool_slot_in_span {w ℓ₀ u₁ count1 extLen s t : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (env : RbP2Env h w ℓ₀ u₁ count1 extLen u₀ cnts vals mem) (hs : s < count1)
    (hb : coreStreamCut h 25 + t <
      decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w 0).fe) u₁ s mem + valLowBitsOf h) :
    t ∈ (rootPoolValSpan h).bits := by
  let fe := (canonicalTreeLayout h w 0).fe
  let pe := rootPoolEnv fe
  obtain ⟨hplt, _, _⟩ := poolSlotOf_spec env.hrep
    (lt_rootPoolEnv_numRoots (fe := fe) env.hu₁) (hs.trans_le env.hc1)
  have hpm : poolSlotOf pe mem u₁ s * fe.valBits + fe.valBits ≤ fe.poolCap * fe.valBits :=
    mul_add_le_of_lt hplt
  have hlv : valLowBitsOf h ≤ fe.valBits := (valLowBitsOf_le h).1
  have hb' : coreStreamCut h 25 + t <
      coreStreamCut h 25 + poolSlotOf pe mem u₁ s * fe.valBits + valLowBitsOf h := hb
  exact show 0 ≤ t ∧ t < 0 + fe.poolCap * fe.valBits by omega

private theorem rb_p2_target_in_rebuild {w ℓ₀ u₁ count1 extLen opMode code t : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (env : RbP2Env h w ℓ₀ u₁ count1 extLen u₀ cnts vals mem) (h1 : 1 ≤ ℓ₀)
    (hact : CanonicalActiveCode (canonicalSchedule h) ((canonicalSchedule h).idBits ℓ₀ / 4)
      ℓ₀ count1 extLen code)
    (ha : decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) mem code ≤
      coreStreamCut h 25 + t)
    (hb : coreStreamCut h 25 + t <
      decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) mem code + valLowBitsOf h) :
    t ∈ (rebuildFp h ℓ₀ u₀ u₁ opMode).bits .valStore := by
  have htc := env.hc1.trans (env.hrep.root_bounds u₁
    (lt_rootPoolEnv_numRoots (fe := (canonicalTreeLayout h w 0).fe) env.hu₁)).1
  have hd0 : RbDecAt h w 0 ℓ₀ u₁ u₀.val extLen mem mem := ⟨env.hdesc, fun _ _ => rfl⟩
  rcases rb_decode_cases h h1 env.hℓ₀ u₀ env.hext (fun _ => htc) hact with
      ⟨_, hs, _, hoff⟩ | ⟨j, h2j, hlt, v, _, hin, hsl, hoff⟩ |
      ⟨v, _, hin, hsl, hoff⟩ | ⟨h2₀, _, _, j, h2j, hlt, _, _, _, hsl, hoff⟩
  · rw [hoff mem hd0] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rb_pool_slot_in_span env hs hb⟩)))
  · rw [hoff mem hd0] at ha hb
    obtain ⟨_, _, hmem⟩ := rb_inner_slot_in_span (w := w) (base := 0) h hlt v.val hsl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, h2j, hlt.le, v, .payload, hin,
      by decide, nodeSpan_payload_port h j v.val, hmem t ha hb⟩)))))
  · rw [hoff mem hd0] at ha hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, (canonicalSchedule h).two_le_depth,
      le_rfl, v, .payload, hin, by decide, nodeSpan_payload_port h _ v.val,
      rb_leaf_slot_in_span (w := w) (base := 0) h hsl t ha hb⟩)))))
  · rw [hoff mem hd0] at ha hb
    obtain ⟨_, _, hmem⟩ := rb_inner_slot_in_span (w := w) (base := 0) h (hlt.trans_le env.hℓ₀)
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val hsl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2₀, j, h2j, hlt.le.trans env.hℓ₀, hlt,
      .payload, Or.inr (Or.inr rfl), nodeSpan_payload_port h j _, hmem t ha hb⟩)))))

private theorem rb_p2_pool_keep {w ℓ₀ u₁ count1 extLen len u idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {newCode : Fin len → ℕ} {m₁ m₂ : ℕ → ℕ}
    (env : RbP2Env h w ℓ₀ u₁ count1 extLen u₀ cnts vals m₁) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀)
    (hnew : ∀ k : Fin len, CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen (newCode k))
    (hmod : ModifiesStore (pass2Footprint (rbP2ValBits h w ℓ₀ u₁ u₀.val newCode m₁))
      (coreView h w 0 m₁) (coreView h w 0 m₂))
    (hu : u < 2 * (canonicalTreeLayout h w 0).fe.numRoots) (hidx : idx < cnts u)
    (hne : u ≠ u₁ ∨ (2 ≤ ℓ₀ ∧ ∀ r < extLen,
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁ r).jExt = 1 →
      (readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁ r).sExt ≠ idx)) :
    let pe := rootPoolEnv (canonicalTreeLayout h w 0).fe
    readPoolSlot pe m₂ (poolSlotOf pe m₁ u idx) = vals u idx := by
  let fe := (canonicalTreeLayout h w 0).fe
  let pe := rootPoolEnv fe
  let vp := coreStreamCut h 25
  have htc := env.hc1.trans (env.hrep.root_bounds u₁
    (lt_rootPoolEnv_numRoots (fe := fe) env.hu₁)).1
  have hd0 : RbDecAt h w 0 ℓ₀ u₁ u₀.val extLen m₁ m₁ := ⟨env.hdesc, fun _ _ => rfl⟩
  obtain ⟨hp_lt, hrd, hinj⟩ := poolSlotOf_spec env.hrep hu hidx
  refine (rebuild_poolSlot_of_mod h hV hmod hp_lt ?_).trans hrd
  rintro t htv ht1 ht2 ⟨k, ha, hb⟩
  have ha' : decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁ (newCode k) ≤
      vp + t := ha
  have hb' : vp + t < decodeSlotOff (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) m₁ (newCode k) +
      valLowBitsOf h := hb
  have hdis (a b : ℕ) (hm : t ∈ (nodeSpanWith h .seeds a b .payload).bits) : False :=
    Set.disjoint_left.mp (nodeSpan_disj_rootPoolVal h a b .payload (nodeSpan_payload_port h a b))
      htv hm
  rcases rb_decode_cases h h1 env.hℓ₀ u₀ env.hext (fun _ => htc) (hnew k) with
      ⟨s, hs, hsrc, hoff⟩ | ⟨a, _, hlt, v, _, _, hsl', hoff⟩ |
      ⟨v, _, _, hsl', hoff⟩ | ⟨_, _, _, a, _, hlt, _, _, _, hsl', hoff⟩
  · rw [hoff m₁ hd0] at ha' hb'
    have hpn : poolSlotOf pe m₁ u idx ≠ poolSlotOf pe m₁ u₁ s := fun heq => by
      obtain ⟨rfl, rfl⟩ := hinj u₁ s (lt_rootPoolEnv_numRoots (fe := fe) env.hu₁)
        (hs.trans_le env.hc1) heq
      rcases hne with hnu | ⟨h2₀, hnr⟩
      · exact hnu rfl
      · exact hsrc.elim (fun hℓ1 => by omega) fun ⟨r, hr, hj1, hs1⟩ => hnr r hr hj1 hs1
    have hlv : valLowBitsOf h ≤ fe.valBits := (valLowBitsOf_le h).1
    have ht1' : poolSlotOf pe m₁ u idx * fe.valBits ≤ t := ht1
    have ht2' : t < poolSlotOf pe m₁ u idx * fe.valBits + fe.valBits := ht2
    have ha2 : vp + poolSlotOf pe m₁ u₁ s * fe.valBits ≤ vp + t := ha'
    have hb2 : vp + t < vp + poolSlotOf pe m₁ u₁ s * fe.valBits + valLowBitsOf h := hb'
    have htr := mul_trichotomy (poolSlotOf pe m₁ u idx) (poolSlotOf pe m₁ u₁ s) fe.valBits
    omega
  · rw [hoff m₁ hd0] at ha' hb'
    obtain ⟨_, _, hm⟩ := rb_inner_slot_in_span (w := w) (base := 0) h hlt v.val hsl'
    exact hdis a v.val (hm t ha' hb')
  · rw [hoff m₁ hd0] at ha' hb'
    exact hdis _ v.val (rb_leaf_slot_in_span (w := w) (base := 0) h hsl' t ha' hb')
  · rw [hoff m₁ hd0] at ha' hb'
    obtain ⟨_, _, hm⟩ := rb_inner_slot_in_span (w := w) (base := 0) h (hlt.trans_le env.hℓ₀)
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val hsl'
    exact hdis a _ (hm t ha' hb')

private theorem rb_p2_anc_keep {w ℓ₀ u₁ count1 extLen len j : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {newCode : Fin len → ℕ} {m₁ m₂ : ℕ → ℕ}
    (env : RbP2Env h w ℓ₀ u₁ count1 extLen u₀ cnts vals m₁)
    (hU : U ≤ 2 ^ w) (hvw : (canonicalTreeLayout h w 0).fe.valBits ≤ w)
    (hnew : ∀ k : Fin len, CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen (newCode k))
    (hmod : ModifiesStore (pass2Footprint (rbP2ValBits h w ℓ₀ u₁ u₀.val newCode m₁))
      (coreView h w 0 m₁) (coreView h w 0 m₂))
    (h2j : 2 ≤ j) (hlt : j < ℓ₀) (sl : Fin ((canonicalSchedule h).tableCap j)) :
    let ie := nodeInnerTableEnv h w (canonicalTreeLayout h w 0).mm.streamBase j
      ((canonicalSchedule h).ancestorAt hlt.le u₀).val
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    (∀ r < extLen, (readExtEntry dec m₁ r).jExt = j → (readExtEntry dec m₁ r).sExt ≠ sl.val) →
    readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie)
        ie.quotBits w m₂ =
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie)
        ie.quotBits w m₁ ∧
    readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
        ie.valBits w m₂ =
      readBitsAt ie.streamBase (ie.payloadBitOff + sl.val * innerSlotBits ie + ie.quotBits)
        ie.valBits w m₁ := by
  intro ie _ hnr
  let P := canonicalSchedule h
  let uj := P.ancestorAt hlt.le u₀
  have htc := env.hc1.trans (env.hrep.root_bounds u₁
    (lt_rootPoolEnv_numRoots (fe := (canonicalTreeLayout h w 0).fe) env.hu₁)).1
  have hd0 : RbDecAt h w 0 ℓ₀ u₁ u₀.val extLen m₁ m₁ := ⟨env.hdesc, fun _ _ => rfl⟩
  have hqw : ie.quotBits ≤ w := by
    have hq := two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt h2j) (hlt.le.trans env.hℓ₀)
    exact Nat.clog_le_of_le_pow (by omega)
  have hdis : ∀ t ∈ (nodeSpanWith h .seeds j uj.val .payload).bits,
      ie.payloadBitOff + sl.val * (ie.quotBits + ie.valBits) ≤ coreStreamCut h 25 + t →
      coreStreamCut h 25 + t <
        ie.payloadBitOff + sl.val * (ie.quotBits + ie.valBits) + (ie.quotBits + ie.valBits) →
      t ∉ rbP2ValBits h w ℓ₀ u₁ u₀.val newCode m₁ := by
    rintro t htp hlo hhi ⟨k, ha, hb⟩
    have hnd {a : ℕ} (h2a : 2 ≤ a) (had : a ≤ P.depth) (v : Fin (P.numNodes a)) (hne : j ≠ a)
        (hm : t ∈ (nodeSpanWith h .seeds a v.val .payload).bits) : False :=
      Set.disjoint_left.mp (nodeSpanWith_disjoint h (Or.inl rfl) h2j (hlt.le.trans env.hℓ₀) h2a had
        uj.isLt v.isLt (fun he => hne (Prod.mk.inj he).1)
        ((nodeSpan_payload_port h j _).trans (nodeSpan_payload_port h a _).symm)) htp hm
    rcases rb_decode_cases h (by omega) env.hℓ₀ u₀ env.hext (fun _ => htc) (hnew k) with
        ⟨_, hs, _, hoff⟩ | ⟨a, h2a, hlta, v, _, ⟨h0a, _⟩, hsl', hoff⟩ |
        ⟨v, _, _, hsl', hoff⟩ | ⟨_, r, hr, a, h2a, hlta, sE, hje, hse, hsl', hoff⟩
    · rw [hoff m₁ hd0] at hb
      exact Set.disjoint_left.mp
        (nodeSpan_disj_rootPoolVal h j uj.val .payload (nodeSpan_payload_port h j _))
        (rb_pool_slot_in_span env hs hb) htp
    · rw [hoff m₁ hd0] at ha hb
      obtain ⟨_, _, hm⟩ := rb_inner_slot_in_span (w := w) (base := 0) h hlta v.val hsl'
      exact hnd h2a hlta.le v (by omega) (hm t ha hb)
    · rw [hoff m₁ hd0] at ha hb
      exact hnd P.two_le_depth le_rfl v (Nat.ne_of_lt (hlt.trans_le env.hℓ₀))
        (rb_leaf_slot_in_span (w := w) (base := 0) h hsl' t ha hb)
    · rw [hoff m₁ hd0] at ha hb
      by_cases hja : j = a
      · subst hja
        have hsn : sE ≠ sl.val := fun he => hnr r hr hje (hse.trans he)
        have hlv : valLowBitsOf h ≤ ie.valBits := (valLowBitsOf_le h).1
        have ha' : ie.payloadBitOff + sE * (ie.quotBits + ie.valBits) + ie.quotBits ≤
            coreStreamCut h 25 + t := ha
        have hb' : coreStreamCut h 25 + t <
            ie.payloadBitOff + sE * (ie.quotBits + ie.valBits) + ie.quotBits + valLowBitsOf h := hb
        have htr := mul_trichotomy sE sl.val (ie.quotBits + ie.valBits)
        omega
      · obtain ⟨_, _, hm⟩ := rb_inner_slot_in_span (w := w) (base := 0) h (hlta.trans_le env.hℓ₀)
          (P.ancestorAt hlta.le u₀).val hsl'
        exact hnd h2a (hlta.le.trans env.hℓ₀) (P.ancestorAt hlta.le u₀) hja (hm t ha hb)
  have hv_hi : ie.payloadBitOff + sl.val * (ie.quotBits + ie.valBits) + ie.quotBits + ie.valBits ≤
      ie.payloadBitOff + innerPayloadBits ie := inner_slot_pay_le sl.isLt
  exact ⟨rebuild_inner_low_of_mod h h2j (hlt.trans_le env.hℓ₀) uj hmod hqw
      (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans hv_hi)
      (fun t htp ha hb => hdis t htp ha
        (hb.trans_le (Nat.add_le_add_left (Nat.le_add_right _ _) _))),
    rebuild_inner_low_of_mod h h2j (hlt.trans_le env.hℓ₀) uj hmod hvw
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hv_hi
      (fun t htp ha hb => hdis t htp ((Nat.le_add_right _ _).trans ha)
        (hb.trans_eq (Nat.add_assoc _ _ _)))⟩

/-- Lift `Pass2RelocatePost` (at `base = 0`, `opMode ≠ 0`) from `s₁.frontier` to `coreView h w 0`
via `coreLayout_get_eq_of_le`, producing `RebuildPass2Post`. -/
theorem rebuild_post_pass2 {w ℓ₀ u₁ len count1 extLen opMode freshValLow : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hu₁ : u₁ < (canonicalSchedule h).numNodes 1) (hop : opMode ≠ 0)
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {oldCode newCode : Fin len → ℕ}
    {s₁ s₂ : Memory.State} (hfr : totalSpaceWords h w ≤ s₁.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.descBaseOff
      (canonicalTreeLayout h w 0).dfs.descFieldBits w (canonicalSchedule h).cap s₁.mem)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) ℓ₀ count1 extLen s₁.mem)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals s₁.mem)
    (hc1 : count1 ≤ cnts u₁)
    (hnew : ∀ k : Fin len, CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen (newCode k))
    (hp2 : Pass2RelocatePost h w 0 ℓ₀ u₁ u₀.val len freshValLow oldCode newCode s₁ s₂) :
    RebuildPass2Post h w ℓ₀ u₁ extLen opMode u₀ cnts vals s₁ s₂ := by
  let fe := (canonicalTreeLayout h w 0).fe
  let pe := rootPoolEnv fe
  have hvw : fe.valBits ≤ w :=
    Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).le.trans hV)
  have env : RbP2Env h w ℓ₀ u₁ count1 extLen u₀ cnts vals s₁.mem :=
    ⟨hℓ₀, hu₁, hdesc, hext, hrep, hc1⟩
  have hfr0 : 0 + totalSpaceWords h w ≤ s₁.frontier := (Nat.zero_add _).le.trans hfr
  have hmod := hp2.frame
  dsimp only at hmod
  rw [coreLayout_get_eq_of_le h hfr0 s₁.mem, coreLayout_get_eq_of_le h hfr0 s₂.mem] at hmod
  have hmod_u : ModifiesStore (pass2Footprint Set.univ)
      (coreView h w 0 s₁.mem) (coreView h w 0 s₂.mem) :=
    hmod.mono (fun rg _ hi => by cases rg <;> first | exact Set.mem_univ _ | exact hi)
      Set.Subset.rfl
  have hmod_r : ModifiesStore (rebuildFp h ℓ₀ u₀ u₁ opMode)
      (coreView h w 0 s₁.mem) (coreView h w 0 s₂.mem) :=
    hmod.mono (fun rg t ht => by
      cases rg with
      | workRadixArr | workRadixTmp | workRadixCnt => exact Or.inl (by decide)
      | bucketCnt | rootOverflowCnt | rKeys => exact Or.inr (Or.inl ⟨hop, by decide⟩)
      | valStore =>
        obtain ⟨k, ha, hb⟩ := ht
        exact rb_p2_target_in_rebuild env h1 (hnew k) ha hb
      | _ => exact (Set.notMem_empty t ht).elim) Set.Subset.rfl
  obtain ⟨hdir, hpp⟩ := rebuild_dir_of_mod h hU hmod_u (Set.notMem_empty ·)
  have hfp := rootForestPot_congr h hU (le_refl (0 + totalSpaceWords h w))
    (hmod_u.toBits_eq (Set.notMem_empty CoreRegion.rootMeta) (Set.notMem_empty ·))
    (hmod_u.toBits_eq (Set.notMem_empty CoreRegion.rootPoolDir) (Set.notMem_empty ·))
  let rawVals : ℕ → ℕ → ℕ := fun u i => readPoolSlot pe s₂.mem (poolSlotOf pe s₁.mem u i)
  exact ⟨hmod_u, hmod_r, hpp, hfp,
    ⟨rawVals,
      hrep.of_dir_poolSlot hdir (fun _ _ _ _ => readBitsAt_lt _ _ _ _ _) (fun _ _ _ _ => rfl),
      fun _ hu hnu _ hi => rb_p2_pool_keep env hV h1 hnew hmod hu hi (Or.inl hnu),
      fun h2₀ _ hs hnr => rb_p2_pool_keep env hV h1 hnew hmod
        (lt_rootPoolEnv_numRoots (fe := fe) hu₁) hs (Or.inr ⟨h2₀, hnr⟩),
      fun _ => (readBitsAt_low_bits (valLowBitsOf_le h).1 hvw).symm⟩,
    fun _ h2j hlt sl => rb_p2_anc_keep env hU hvw hnew hmod h2j hlt sl⟩

end Decode

/-! ## Section 2: Stage-1 Program (`sortAndPass1Assign` + Optional `rootPoolPreAlloc`) -/

/-- `57`-word runtime input for `rebuildStage1Prog`. -/
structure RebuildStage1Args where
  /-- Pass-1 assignment input (`41` words). -/
  p1 : Pass1AssignInput
  /-- Level-1 root storage forest environment (`14` words). -/
  fe : RootForestEnv
  /-- Owning level-1 root index `u₁ < fe.numRoots`. -/
  rootU1 : ℕ
  /-- Operation mode (`0` pushes `c1` and `1` pushes `1` when `p1.lvl0 = 1`; else no push). -/
  opMode : ℕ
  deriving DecidableEq

/-- Faithful `57`-word register encoding of `RebuildStage1Args`. -/
word_enc_structure encRebuildStage1Args : RebuildStage1Args where
  p1 : encPass1AssignInput, fe : encRootForestEnv, rootU1 : wordWords, opMode : wordWords

instance : WordEncoding RebuildStage1Args := ⟨57, encRebuildStage1Args⟩

/-- Non-exposed parameter-free (`¬ReadsWidth`) Stage-1 rebuild program: runs
`sortAndPass1AssignProg`, then at `lvl0 = 1` appends `c1` zero slots (`opMode = 0`) or `1` zero
slot (`opMode = 1`) to root `rootU1` via `rootPoolPreAllocGenProg`, returning `c1`. -/
def rebuildStage1Prog (a : RebuildStage1Args) : Memory.Prog ℕ := do
  let c1 ← sortAndPass1AssignProg a.p1
  if a.p1.lvl0 = 1 then
    if a.opMode = 0 then do
      rootPoolPreAllocGenProg ⟨a.fe, a.rootU1, c1⟩
      pure c1
    else if a.opMode = 1 then do
      rootPoolPreAllocGenProg ⟨a.fe, a.rootU1, 1⟩
      pure c1
    else pure c1
  else pure c1

/-- Non-exposed safety domain for `rebuildStage1Prog`, discharged by `rebuildStage1_spec`. -/
def RebuildStage1Pre (w : ℕ) (a : RebuildStage1Args) (s : Memory.State) : Prop :=
  let c1 := (Memory.spec 0).clientResult s (sortAndPass1AssignProg a.p1)
  let s₁ := (Memory.spec 0).clientState s (sortAndPass1AssignProg a.p1)
  Fits w 0 ∧ Fits w 1 ∧ SortAndPass1AssignPre w a.p1 s ∧
  (a.p1.lvl0 = 1 → a.opMode = 0 → RootPoolPreAllocPre w ⟨a.fe, a.rootU1, c1⟩ s₁) ∧
  (a.p1.lvl0 = 1 → a.opMode = 1 → RootPoolPreAllocPre w ⟨a.fe, a.rootU1, 1⟩ s₁)

/-- Uniform parameter-free `RealizesBounded .exact` certificate (`work = 0`) for
`rebuildStage1Prog`. -/
theorem realizesBounded_rebuildStage1 :
    RealizesBounded .exact rebuildStage1Prog encode encode
      RebuildStage1Pre (fun _ _ => 0) := by
  realize [realizesBounded_sortAndPass1Assign, realizesBounded_rootPoolPreAlloc]
  all_goals
    obtain ⟨_, _, _, h0, h1⟩ := h
    first | assumption | exact h0 (by omega) (by omega) | exact h1 (by omega) (by omega)

/-- Number of zero-valued root-pool slots appended by `rebuildStage1Prog` (at `ℓ₀ = 1, opMode = 0`,
`len - P.branchFactor 1 * P.nLow 2` equals Pass 1's returned `c1` under `SubtreeLoadReady`,
truncating to `0` in `ℕ` when `len < P.branchFactor 1 * P.nLow 2`). -/
@[expose] def rebuildStage1Add (P : TreeSchedule) (ℓ₀ len opMode : ℕ) : ℕ :=
  if ℓ₀ = 1 then
    if opMode = 0 then len - P.branchFactor 1 * P.nLow 2
    else if opMode = 1 then 1 else 0
  else 0

/-- Worst-case memory-operation cost bound for `rebuildStage1Prog`. -/
@[expose] def rebuildStage1Cost (P : TreeSchedule) (ℓ₀ len opMode : ℕ) : ℕ :=
  rebuildPass1Cost P ℓ₀ len +
    if ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) then
      2 + (46 * P.rootSlabSize + 50) * rebuildStage1Add P ℓ₀ len opMode
    else 0

section Stage1

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Canonical `base = 0` leaf-coordinate item-buffer invariant for `len` items `xk` with source
slot codes `oldCode` and high value bits `valNat (xk k) >>> valLowBitsOf h`. -/
@[expose] def RebuildLeafBuf (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) {len : ℕ} (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv) (oldCode : Fin len → ℕ)
    (valNat : Fin (canonicalSchedule h).paddedUniv → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k : Fin len,
    let P := canonicalSchedule h
    let t := readItemTuple (canonicalItemBuf h w 0) mem k.val
    t.f0 = (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
    t.f2 = (g.quotAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
    t.f3 = (g.nodeAt P.depth le_rfl (xk k)).val ∧
    t.f4 = oldCode k ∧ t.f5 = valNat (xk k) >>> valLowBitsOf h

/-- Bundled `base = 0` preconditions for `rebuildStage1_spec`. -/
structure RebuildStage1Ctx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ len extLen opMode freshValLow : ℕ)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode : Fin len → ℕ) (valOf : Fin (canonicalSchedule h).paddedUniv → Fin V)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₀ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Value universe fits in `2 ^ w`. -/
  v_le : V ≤ 2 ^ w
  /-- Canonical `base = 0` block fits within `s₀.frontier`. -/
  frontier_le : totalSpaceWords h w ≤ s₀.frontier
  /-- Entry memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Owning level-1 root index is in range. -/
  root_lt : u₁ < (canonicalSchedule h).numNodes 1
  /-- Carry-less multiplication table, level descriptors, and primary seeds encode `g`. -/
  ready : SeedsAndDescReady h w 0 g s₀.mem
  /-- Leaf minimap lookup tables encode `scheme`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  /-- Binomial-coefficient lookup table is valid at `chooseTabOffOf P`. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h w 0).mm (canonicalTreeLayout h w 0).mmRep
    (chooseTabOffOf (canonicalSchedule h)) s₀.mem
  /-- Subtree `(ℓ₀, u₀)` satisfies Pass-1 load and ID-injectivity bounds under `g`. -/
  load : SubtreeLoadReady (canonicalSchedule h) g S ℓ₀ hℓ₀ u₀
  /-- Input item keys are pairwise distinct. -/
  xk_inj : Function.Injective xk
  /-- Input item keys cover exactly `g.activeAt S ℓ₀ hℓ₀ u₀`. -/
  xk_img : Finset.univ.image xk = g.activeAt S ℓ₀ hℓ₀ u₀
  /-- Input items are sorted by non-decreasing leaf node index under `g`. -/
  xk_mono : Monotone fun k => (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k)).val
  /-- Item buffer stores leaf coordinates, `oldCode`, and high value bits of `xk`. -/
  buf : RebuildLeafBuf h w g xk oldCode (fun x => (valOf x).val) s₀.mem
  /-- Shared root value pool encodes `(cnts, vals)` with values below `V`. -/
  pool_rep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w 0).fe) cnts vals s₀.mem
  /-- External strict-ancestor slot table is valid for `(cnts u₁, extLen)`. -/
  ext_valid : ExtTabValid (canonicalSchedule h)
    (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) ℓ₀ (cnts u₁) extLen s₀.mem
  /-- Root header agreement and per-root/global pool headroom when Stage 1 pushes. -/
  push_ok : ℓ₀ = 1 → (opMode = 0 ∨ opMode = 1) →
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let k := rebuildStage1Add P ℓ₀ len opMode
    readRootCount fe s₀.mem u₁ = cnts u₁ ∧
    cnts u₁ + k ≤ P.tableCap 1 ∧
    (∑ u ∈ Finset.range (2 * fe.numRoots), cnts u) + k ≤ fe.poolCap
  /-- Source slot-code validity and low-bit value readback whenever `opMode ≠ 0`. -/
  old_ok : opMode ≠ 0 → ∀ k : Fin len,
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits ℓ₀ / 4) ℓ₀ (cnts u₁) extLen (oldCode k)) ∧
    (if oldCode k = 0 then freshValLow
      else readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (decodeSlotOff dec s₀.mem (oldCode k)) (valLowBitsOf h) w s₀.mem) =
      (valOf (xk k)).val % 2 ^ valLowBitsOf h

/-- Postcondition of `rebuildStage1_spec` at `base = 0`, exposing the intermediate post-Pass-1
state `s_p1` and its `SortPass1Post` together with the post-pre-allocation pool, transported
`oldCode` low bits, and amortized potential bounds. -/
structure RebuildStage1Post (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w ℓ₀ u₁ len extLen opMode freshValLow : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (g : (canonicalSchedule h).SeedAssignment)
    (S : Finset (Fin (canonicalSchedule h).paddedUniv))
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (oldCode : Fin len → ℕ) (valOf : Fin (canonicalSchedule h).paddedUniv → Fin V)
    (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (s₀ : Memory.State) (c1 : ℕ) (s₁ : Memory.State) :
    Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s₁.frontier = s₀.frontier
  /-- Exit memory state is `w`-bit well-formed. -/
  wf : Memory.WellFormed w s₁
  /-- `SeedsAndDescReady` for `g` is preserved. -/
  ready : SeedsAndDescReady h w 0 g s₁.mem
  /-- Leaf minimap lookup tables are preserved. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w 0).mm
    (leafX (canonicalSchedule h)) scheme s₁.mem
  /-- `coreView` modification stays inside `rebuildFp`. -/
  mod_reb : ModifiesStore (rebuildFp h ℓ₀ u₀ u₁ opMode)
    (coreView h w 0 s₀.mem) (coreView h w 0 s₁.mem)
  /-- At `2 ≤ ℓ₀`, no push runs so the `coreView` modification stays inside `pass1Footprint`. -/
  mod_ge2 : 2 ≤ ℓ₀ → ModifiesStore (pass1Footprint h ℓ₀ u₀)
    (coreView h w 0 s₀.mem) (coreView h w 0 s₁.mem)
  /-- Every sibling root's `readRootCount` header is unchanged. -/
  count_oth : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots, u ≠ u₁ →
    readRootCount (canonicalTreeLayout h w 0).fe s₁.mem u =
      readRootCount (canonicalTreeLayout h w 0).fe s₀.mem u
  /-- Every root's `readRootInsCount` header is unchanged. -/
  insCount_eq : ∀ u < (canonicalTreeLayout h w 0).fe.numRoots,
    readRootInsCount (canonicalTreeLayout h w 0).fe s₁.mem u =
      readRootInsCount (canonicalTreeLayout h w 0).fe s₀.mem u
  /-- Agreement of `cnts` with `rootCountsOf` transfers to the updated count vector. -/
  counts_match :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let cnts₁ := Function.update cnts u₁ (cnts u₁ + rebuildStage1Add P ℓ₀ len opMode)
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s₀.mem u) →
    ∀ u < 2 * fe.numRoots, cnts₁ u = rootCountsOf fe s₁.mem u
  /-- Every external-slot table entry below `extLen` is unchanged. -/
  ext_eq : ∀ r < extLen,
    readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) s₁.mem r =
      readExtEntry (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) s₀.mem r
  /-- External-slot table remains valid at the post-push root count. -/
  ext_valid : ExtTabValid (canonicalSchedule h)
    (mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val) ℓ₀
    (cnts u₁ + rebuildStage1Add (canonicalSchedule h) ℓ₀ len opMode) extLen s₁.mem
  /-- Intermediate post-Pass-1 state with preserved items, leaf subset indices, and wait lists. -/
  p1 : ∃ s_p1 : Memory.State,
    SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1 ∧
    (∀ i < len, readItemTuple (canonicalItemBuf h w 0) s₁.mem i =
      readItemTuple (canonicalItemBuf h w 0) s_p1.mem i) ∧
    (∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w s₁.mem =
        readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w 0).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w s_p1.mem) ∧
    (∀ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ (canonicalSchedule h).depth)
        (v : Fin ((canonicalSchedule h).numNodes j))
        (wl : WaitingList ((canonicalSchedule h).idBits j) ((canonicalSchedule h).idBits (j - 1))
          ((canonicalSchedule h).waitCap j)),
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s_p1.mem →
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w 0).mm.streamBase j v.val) wl s₁.mem)
  /-- Post-push `RootPoolRep V` preserving sibling buckets and prior active slots of `u₁`. -/
  pool :
    let P := canonicalSchedule h
    let fe := (canonicalTreeLayout h w 0).fe
    let k := rebuildStage1Add P ℓ₀ len opMode
    ∃ vals₁ : ℕ → ℕ → ℕ,
      RootPoolRep V (rootPoolEnv fe) (Function.update cnts u₁ (cnts u₁ + k)) vals₁ s₁.mem ∧
      (∀ u, u ≠ u₁ → ∀ i, vals₁ u i = vals u i) ∧
      (∀ i < cnts u₁, vals₁ u₁ i = vals u₁ i)
  /-- Source slot-code validity and low-bit readback transported across any slab promotion. -/
  old_ok : opMode ≠ 0 → ∀ k : Fin len,
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    let c1' := cnts u₁ + rebuildStage1Add P ℓ₀ len opMode
    (oldCode k = 0 ∨ CanonicalActiveCode P (P.idBits ℓ₀ / 4) ℓ₀ c1' extLen (oldCode k)) ∧
    (if oldCode k = 0 then freshValLow
      else readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
        (decodeSlotOff dec s₁.mem (oldCode k)) (valLowBitsOf h) w s₁.mem) =
      (valOf (xk k)).val % 2 ^ valLowBitsOf h
  /-- Amortized Stage-1 memory cost against `100 * rootPoolPot`. -/
  pool_amort :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let fe := tl.fe
    let pe := rootPoolEnv fe
    let k := rebuildStage1Add P ℓ₀ len opMode
    let arg : RebuildStage1Args :=
      ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) ℓ₀ u₀.val len, fe, u₁, opMode⟩
    memoryCost (rebuildStage1Prog arg) s₀ +
        100 * rootPoolPot pe (Function.update cnts u₁ (cnts u₁ + k)) s₁.mem ≤
      100 * rootPoolPot pe cnts s₀.mem + rebuildPass1Cost P ℓ₀ len +
        if ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) then 2 + 204 * k else 0
  /-- Amortized Stage-1 memory cost against `rootForestPot` when `cnts` matches `rootCountsOf`. -/
  forest_amort :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let fe := tl.fe
    let k := rebuildStage1Add P ℓ₀ len opMode
    let arg : RebuildStage1Args :=
      ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) ℓ₀ u₀.val len, fe, u₁, opMode⟩
    (∀ u < 2 * fe.numRoots, cnts u = rootCountsOf fe s₀.mem u) →
    memoryCost (rebuildStage1Prog arg) s₀ + rootForestPot fe s₁.mem ≤
      rootForestPot fe s₀.mem + rebuildPass1Cost P ℓ₀ len +
        if ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) then 2 + 204 * k else 0

private theorem rb_extValid_mono {P : TreeSchedule} {dec : SlotDecodeCfg}
    {ℓ₀ c c' extLen : ℕ} {m m' : ℕ → ℕ}
    (he : ExtTabValid P dec ℓ₀ c extLen m) (hc : c ≤ c')
    (heq : ∀ r < extLen, readExtEntry dec m' r = readExtEntry dec m r) :
    ExtTabValid P dec ℓ₀ c' extLen m' :=
  ⟨he.len_le_delta, fun r hr => by
      have hj : readExtSlotLvl dec m' r = readExtSlotLvl dec m r :=
        congrArg ExtEntry.jExt (heq r hr)
      have hs : readExtSlotIdx dec m' r = readExtSlotIdx dec m r :=
        congrArg ExtEntry.sExt (heq r hr)
      obtain ⟨a, b, d, e⟩ := he.entry_valid r hr
      rw [hj, hs]
      exact ⟨a, b, fun h1 => (d h1).trans_le hc, e⟩,
    fun r₁ h₁ r₂ h₂ hl hs => he.entry_inj r₁ h₁ r₂ h₂
      ((congrArg ExtEntry.jExt (heq r₁ h₁)).symm.trans
        (hl.trans (congrArg ExtEntry.jExt (heq r₂ h₂))))
      ((congrArg ExtEntry.sExt (heq r₁ h₁)).symm.trans
        (hs.trans (congrArg ExtEntry.sExt (heq r₂ h₂))))⟩

private theorem rb_preAlloc_empty (h : ValidRegime U V n R p_min q_min p_max q_max) (u₁ : ℕ)
    {rg : CoreRegion} (hne : rg ≠ .rootMeta ∧ rg ≠ .rootPoolDir ∧ rg ≠ .valStore) (i : ℕ) :
    i ∉ (rootPoolPreAllocFp h u₁).bits rg := by
  obtain ⟨h1, h2, h3⟩ := hne
  rintro (⟨hp, _⟩ | hd | ⟨hp, _⟩)
  · exact h1 hp.symm
  · exact h2 hd
  · exact h3 hp.symm

private theorem rb_s1_tail_eq (P : TreeSchedule) (fe : RootForestEnv)
    (ℓ₀ u₁ len opMode c1 : ℕ)
    (hc1 : ℓ₀ = 1 → c1 = len - P.branchFactor 1 * P.nLow 2) :
    (if ℓ₀ = 1 then
      if opMode = 0 then rootPoolPreAllocGenProg ⟨fe, u₁, c1⟩ >>= fun _ => pure c1
      else if opMode = 1 then rootPoolPreAllocGenProg ⟨fe, u₁, 1⟩ >>= fun _ => pure c1
      else pure c1
    else pure c1) =
    if ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) then
      rootPoolPreAllocGenProg ⟨fe, u₁, rebuildStage1Add P ℓ₀ len opMode⟩ >>= fun _ => pure c1
    else pure c1 := by
  dsimp only [rebuildStage1Add]
  by_cases h1 : ℓ₀ = 1
  · by_cases h0 : opMode = 0
    · have hy : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) := ⟨h1, Or.inl h0⟩
      rw [ite_eq_left h1, ite_eq_left h0, ite_eq_left hy, ite_eq_left h1, ite_eq_left h0, hc1 h1]
    · by_cases h1' : opMode = 1
      · have hy : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) := ⟨h1, Or.inr h1'⟩
        rw [ite_eq_left h1, ite_eq_right h0, ite_eq_left h1', ite_eq_left hy,
          ite_eq_left h1, ite_eq_right h0, ite_eq_left h1']
      · rw [ite_eq_left h1, ite_eq_right h0, ite_eq_right h1',
          ite_eq_right (fun hc : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) => hc.2.elim h0 h1')]
  · rw [ite_eq_right h1,
      ite_eq_right (fun hc : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) => h1 hc.1)]

section Proofs

variable {w ℓ₀ u₁ len extLen opMode freshValLow : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}
  {h1 : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
  {g : (canonicalSchedule h).SeedAssignment} {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
  {oldCode : Fin len → ℕ} {valOf : Fin (canonicalSchedule h).paddedUniv → Fin V}
  {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s₀ : Memory.State}

private theorem rb_s1_p1_frame {c1 : ℕ} {s_p1 : Memory.State}
    (ctx : RebuildStage1Ctx h w ℓ₀ u₁ len extLen opMode freshValLow h1 hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀)
    (hsp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1) :
    let fe := (canonicalTreeLayout h w 0).fe
    let dec := mkCanonicalSlotDecodeCfg h w 0 ℓ₀ u₁ u₀.val
    ModifiesStore (pass1Footprint h ℓ₀ u₀) (coreView h w 0 s₀.mem) (coreView h w 0 s_p1.mem) ∧
    (∀ r < extLen, readExtEntry dec s_p1.mem r = readExtEntry dec s₀.mem r) ∧
    (∀ u < fe.numRoots,
      readRootCount fe s_p1.mem u = readRootCount fe s₀.mem u ∧
      readRootInsCount fe s_p1.mem u = readRootInsCount fe s₀.mem u) ∧
    RootPoolRep V (rootPoolEnv fe) cnts vals s_p1.mem ∧
    rootPoolPot (rootPoolEnv fe) cnts s_p1.mem = rootPoolPot (rootPoolEnv fe) cnts s₀.mem ∧
    rootForestPot fe s_p1.mem = rootForestPot fe s₀.mem ∧
    (opMode ≠ 0 → ∀ i : Fin len, oldCode i ≠ 0 →
      readBitsAt (canonicalTreeLayout h w 0).mm.streamBase
          (decodeSlotOff dec s_p1.mem (oldCode i)) (valLowBitsOf h) w s_p1.mem =
        (valOf (xk i)).val % 2 ^ valLowBitsOf h) := by
  obtain ⟨_, _, hp1⟩ := hsp.sorted_post
  have hm1 : ModifiesStore (pass1Footprint h ℓ₀ u₀)
      (coreView h w 0 s₀.mem) (coreView h w 0 s_p1.mem) :=
    hp1.frame _ ((Nat.zero_add _).le.trans ctx.frontier_le)
  have he1 (r : ℕ) (hr : r < extLen) :=
    rebuild_ext_of_mod (ℓ₀ := ℓ₀) (u₁ := u₁) (u₀ := u₀.val) h ctx.wf hp1.wf hm1
      (Set.notMem_empty ·) (hr.trans_le (ctx.ext_valid.len_le_cap h1 hℓ₀))
  have hpool1 := rebuild_pool_of_mod h ctx.u_le ctx.v_le hm1 (Set.notMem_empty ·)
    (fun _ _ => Set.notMem_empty _) ctx.pool_rep
  refine ⟨hm1, he1,
    fun _ hu => rebuild_rootHdr_of_mod h ctx.u_le hm1 hu (fun _ _ => Set.notMem_empty _),
    hpool1, (rebuild_dir_of_mod h ctx.u_le hm1 (Set.notMem_empty ·)).2 cnts,
    rootForestPot_congr h ctx.u_le (le_refl (0 + totalSpaceWords h w))
      (hm1.toBits_eq (Set.notMem_empty CoreRegion.rootMeta) (Set.notMem_empty ·))
      (hm1.toBits_eq (Set.notMem_empty CoreRegion.rootPoolDir) (Set.notMem_empty ·)),
    fun hop i h0 => ?_⟩
  obtain ⟨ha, hl⟩ := ctx.old_ok hop i
  rw [ite_eq_right h0] at hl
  exact (rb_oldCode_low_transport h ctx.v_le h1 hℓ₀ u₀ ctx.root_lt hm1
    (fun _ hi => (Set.notMem_empty _ hi).elim) ctx.ready.descRep hp1.ready.descRep
    ctx.ext_valid he1 ctx.pool_rep hpool1 le_rfl le_rfl (fun _ _ => rfl)
    (ha.resolve_left h0)).trans hl

private theorem rb_s1_nopush {c1 : ℕ} {s_p1 : Memory.State}
    (ctx : RebuildStage1Ctx h w ℓ₀ u₁ len extLen opMode freshValLow h1 hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀)
    (hsp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hno : ¬ (ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1)))
    (hmc : memoryCost (rebuildStage1Prog
        ⟨Pass1AssignInput.ofLayout (canonicalTreeLayout h w 0)
          (chooseTabOffOf (canonicalSchedule h)) ℓ₀ u₀.val len,
          (canonicalTreeLayout h w 0).fe, u₁, opMode⟩) s₀ ≤
      rebuildPass1Cost (canonicalSchedule h) ℓ₀ len) :
    RebuildStage1Post h w ℓ₀ u₁ len extLen opMode freshValLow hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀ c1 s_p1 := by
  have hadd : rebuildStage1Add (canonicalSchedule h) ℓ₀ len opMode = 0 := by
    dsimp only [rebuildStage1Add]
    split_ifs <;> first | rfl | exact (hno (by omega)).elim
  obtain ⟨_, _, hp1⟩ := hsp.sorted_post
  obtain ⟨hm1, he1, hhdr, hpool1, hpp, hfp, hold1⟩ := rb_s1_p1_frame ctx hsp
  have hupd : Function.update cnts u₁
      (cnts u₁ + rebuildStage1Add (canonicalSchedule h) ℓ₀ len opMode) = cnts := by
    rw [hadd, Nat.add_zero, Function.update_eq_self]
  refine ⟨hp1.frontier_eq, hp1.wf, hp1.ready,
    rebuild_mm_of_mod h hm1 (Set.notMem_empty ·) ctx.mm_rep,
    hm1.mono (pass1Fp_sub_rebuildFp h u₀ u₁ opMode) Set.Subset.rfl,
    fun _ => hm1, fun u hu _ => (hhdr u hu).1, fun u hu => (hhdr u hu).2,
    fun hcm u hu => (congrFun hupd u).trans
      ((hcm u hu).trans (rootCountsOf_apply_congr fun hlt => (hhdr u hlt).1).symm),
    he1, rb_extValid_mono ctx.ext_valid (Nat.le_add_right _ _) he1,
    ⟨s_p1, hsp, fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ hw => hw⟩,
    ⟨vals, by rwa [hupd], fun _ _ _ => rfl, fun _ _ => rfl⟩,
    fun hop k => ?_, ?_, fun _ => ?_⟩
  · obtain ⟨ha, hl⟩ := ctx.old_ok hop k
    refine ⟨ha.imp_right (fun hc => hc.imp_left fun ⟨a, s, hs, he⟩ =>
        ⟨a, s, hs.trans_le (Nat.le_add_right _ _), he⟩), ?_⟩
    by_cases h0 : oldCode k = 0
    · rw [ite_eq_left h0] at hl ⊢
      exact hl
    · rw [ite_eq_right h0]
      exact hold1 hop k h0
  · dsimp only
    rw [hupd, hpp, ite_eq_right hno, Nat.add_zero]
    exact (Nat.add_le_add_right hmc _).trans_eq (Nat.add_comm _ _)
  · rw [hfp, ite_eq_right hno, Nat.add_zero]
    exact (Nat.add_le_add_right hmc _).trans_eq (Nat.add_comm _ _)

private theorem rb_s1_push_post {c1 : ℕ} {s_p1 s₁ : Memory.State}
    (ctx : RebuildStage1Ctx h w ℓ₀ u₁ len extLen opMode freshValLow h1 hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀)
    (hsp : SortPass1Post h w 0 scheme g S ℓ₀ hℓ₀ u₀ xk oldCode
      (fun k => (valOf (xk k)).val >>> valLowBitsOf h) s₀ c1 s_p1)
    (hyes : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1))
    (hpa : RootPoolPreAllocPost h w 0 u₁ (rebuildStage1Add (canonicalSchedule h) ℓ₀ len opMode)
      cnts vals s_p1 s₁)
    (hmc : memoryCost (rebuildStage1Prog
        ⟨Pass1AssignInput.ofLayout (canonicalTreeLayout h w 0)
          (chooseTabOffOf (canonicalSchedule h)) ℓ₀ u₀.val len,
          (canonicalTreeLayout h w 0).fe, u₁, opMode⟩) s₀ ≤
      rebuildPass1Cost (canonicalSchedule h) ℓ₀ len +
        memoryCost (rootPoolPreAllocGenProg ⟨(canonicalTreeLayout h w 0).fe, u₁,
          rebuildStage1Add (canonicalSchedule h) ℓ₀ len opMode⟩) s_p1) :
    RebuildStage1Post h w ℓ₀ u₁ len extLen opMode freshValLow hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀ c1 s₁ := by
  obtain ⟨_, _, hp1⟩ := hsp.sorted_post
  obtain ⟨hm1, he1, hhdr1, hpool1, hpp1, hfp1, hold1⟩ := rb_s1_p1_frame ctx hsp
  have hlen_wm := (ctx.load.len_le_nHigh ctx.xk_inj ctx.xk_img h1).trans
    (nHigh_le_workMax (canonicalSchedule h) h1 hℓ₀)
  have he2 (r : ℕ) (hr : r < extLen) :=
    rebuild_ext_of_mod (ℓ₀ := ℓ₀) (u₁ := u₁) (u₀ := u₀.val) h hp1.wf hpa.wf hpa.modifies
      (rb_preAlloc_empty h u₁ (by decide)) (hr.trans_le (ctx.ext_valid.len_le_cap h1 hℓ₀))
  have hrdy1 := rebuild_ready_of_mod h ctx.u_le hp1.wf hpa.wf hpa.modifies
    (Set.notMem_empty CoreRegion.clmul) (rb_preAlloc_empty h u₁ (by decide))
    (rb_preAlloc_empty h u₁ (by decide)) (rb_preAlloc_empty h u₁ (by decide)) hp1.ready
  obtain ⟨vals₁, hrep₁, hsib, hvu, _⟩ := hpa.pool_rep
  have hmod_r := (hm1.mono (pass1Fp_sub_rebuildFp h u₀ u₁ opMode) Set.Subset.rfl).trans
    (hpa.modifies.mono (preAllocFp_sub_rebuildFp h u₀ hyes.1
      (hyes.2.elim (fun h0 => by omega) (fun h1' => by omega))) Set.Subset.rfl)
  refine ⟨hpa.frontier_eq.trans hp1.frontier_eq, hpa.wf, hrdy1,
    rebuild_mm_of_mod h hpa.modifies (rb_preAlloc_empty h u₁ (by decide))
      (rebuild_mm_of_mod h hm1 (Set.notMem_empty ·) ctx.mm_rep),
    hmod_r, fun h2 => absurd hyes.1 (by omega),
    fun u hu hnu => (hpa.count_oth u hu hnu).trans (hhdr1 u hu).1,
    fun u hu => (hpa.insCount_eq u hu).trans (hhdr1 u hu).2,
    fun hcm u hu => ?_,
    fun r hr => (he2 r hr).trans (he1 r hr),
    rb_extValid_mono ctx.ext_valid (Nat.le_add_right _ _) (fun r hr => (he2 r hr).trans (he1 r hr)),
    ⟨s_p1, hsp,
      fun _ hi => rebuild_item_of_mod h hp1.wf hpa.wf hpa.modifies
        (rb_preAlloc_empty h u₁ (by decide)) (hi.trans_le hlen_wm),
      fun v => rebuild_leafSub_of_mod h hp1.wf hpa.wf hpa.modifies v fun _ _ =>
        rb_preAlloc_empty h u₁ (by dsimp only [nodeSpanWith]
                                   split_ifs <;> dsimp only <;> decide) _,
      fun _ h2 hjd v _ => pass3Anc_wait_of_mod h2 hjd v hpa.modifies
        (Set.notMem_empty CoreRegion.wait) (fun _ _ => rb_preAlloc_empty h u₁ (by decide) _)⟩,
    ⟨vals₁, hrep₁, hsib, hvu⟩, fun hop i => ?_, ?_, fun hcm => ?_⟩
  · rw [rootCountsOf_update (fe := (canonicalTreeLayout h w 0).fe) (m₀ := s₀.mem) ctx.root_lt
      hpa.count_eq (fun u' hu' hnu => (hpa.count_oth u' hu' hnu).trans (hhdr1 u' hu').1)]
    rcases eq_or_ne u u₁ with rfl | hne
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hne, Function.update_of_ne hne, hcm u hu]
  · obtain ⟨ha, hl⟩ := ctx.old_ok hop i
    refine ⟨ha.imp_right (fun hc => hc.imp_left fun ⟨a, s, hs, he⟩ =>
        ⟨a, s, hs.trans_le (Nat.le_add_right _ _), he⟩), ?_⟩
    by_cases h0 : oldCode i = 0
    · rw [ite_eq_left h0] at hl ⊢
      exact hl
    · rw [ite_eq_right h0]
      exact (rb_oldCode_low_transport h ctx.v_le h1 hℓ₀ u₀ ctx.root_lt hpa.modifies
        (fun _ hi => by rcases hi with ⟨hp, _⟩ | hd | ⟨_, hb⟩ <;>
                        first | cases hp | cases hd | exact hb)
        hp1.ready.descRep hrdy1.descRep (rb_extValid_mono ctx.ext_valid le_rfl he1) he2
        hpool1 hrep₁ le_rfl ((Nat.le_add_right _ _).trans_eq (Function.update_self u₁ _ cnts).symm)
        hvu (ha.resolve_left h0)).trans (hold1 hop i h0)
  · have hpa_a := hpa.pool_amort
    dsimp only at hpa_a ⊢
    rw [ite_eq_left hyes]
    omega
  · have hpa_f := hpa.forest_amort fun u hu =>
      (hcm u hu).trans (rootCountsOf_apply_congr fun hlt => (hhdr1 u hlt).1).symm
    rw [ite_eq_left hyes]
    omega

/-- Paired `RebuildStage1Pre` and `Memory.FramedTriple` specification for `rebuildStage1Prog` at
`base = 0` under `U ≤ 2 ^ w` and `V ≤ 2 ^ w`. -/
theorem rebuildStage1_spec
    (ctx : RebuildStage1Ctx h w ℓ₀ u₁ len extLen opMode freshValLow h1 hℓ₀ u₀ scheme g S xk
      oldCode valOf cnts vals s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let arg : RebuildStage1Args :=
      ⟨Pass1AssignInput.ofLayout tl (chooseTabOffOf P) ℓ₀ u₀.val len, tl.fe, u₁, opMode⟩
    RebuildStage1Pre w arg s₀ ∧
    Memory.FramedTriple w s₀ (rebuildStage1Prog arg) (rebuildStage1Cost P ℓ₀ len opMode)
      (subtreeStepModSet h w 0)
      (RebuildStage1Post h w ℓ₀ u₁ len extLen opMode freshValLow hℓ₀ u₀ scheme g S xk
        oldCode valOf cnts vals s₀) := by
  intro P tl arg
  have hfr0 : 0 + totalSpaceWords h w ≤ s₀.frontier := (Nat.zero_add _).le.trans ctx.frontier_le
  have hfit1 : Fits w 1 := fits_one (Nat.ne_of_gt (basic_widths_of_hU h ctx.u_le).1)
  obtain ⟨hp1_pre, hp1_raw⟩ := sortAndPass1Assign_spec ctx.u_le hfr0 ctx.wf ctx.ready ctx.mm_rep
    ctx.choose_rep h1 hℓ₀ u₀ ctx.load ctx.xk_inj ctx.xk_img ctx.xk_mono ctx.buf
  obtain ⟨_, hmc1, _, _⟩ := framedTriple_iff_realization.mp hp1_raw
  obtain ⟨c1, s_p1, hr1, hs1, hp1_ft, _, hsp⟩ := hp1_raw.exists_eq
  obtain ⟨_, _, hp1⟩ := hsp.sorted_post
  have hS1 : Set.Ico 0 (0 + scratchWords P w) ∪
      Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w) ⊆
      subtreeStepModSet h w 0 :=
    Set.union_subset_union_right _ (forest_ico_subset_stream h)
  have hc1 (hℓ1 : ℓ₀ = 1) : c1 = len - P.branchFactor 1 * P.nLow 2 :=
    Nat.eq_sub_of_add_eq (hp1.rootCnt_card hℓ1)
  have htail0 := rb_s1_tail_eq P tl.fe ℓ₀ u₁ len opMode c1 hc1
  have hcast {p₁ p₂ : Memory.Prog ℕ} {c S Q} (he : p₁ = p₂)
      (ht : FramedTriple w s_p1 p₂ c S Q) : FramedTriple w s_p1 p₁ c S Q := by rwa [he]
  let k := rebuildStage1Add P ℓ₀ len opMode
  have hmc0 : memoryCost (rebuildStage1Prog arg) s₀ ≤ rebuildPass1Cost P ℓ₀ len +
      memoryCost (if ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1) then
        rootPoolPreAllocGenProg ⟨tl.fe, u₁, k⟩ >>= fun _ => pure c1 else pure c1) s_p1 := by
    dsimp only [rebuildStage1Prog, arg]
    rw [memoryCost_bind', hr1, hs1]
    exact Nat.add_le_add hmc1 (congrArg (fun p : Memory.Prog ℕ => memoryCost p s_p1) htail0).le
  by_cases hyes : ℓ₀ = 1 ∧ (opMode = 0 ∨ opMode = 1)
  · obtain ⟨_, _, hhdr1, hpool1, _, _, _⟩ := rb_s1_p1_frame ctx hsp
    obtain ⟨hcnt0, hcap_r, hcap_p⟩ := ctx.push_ok hyes.1 hyes.2
    obtain ⟨hpa_pre, hpa_raw⟩ := rootPoolPreAlloc_spec ctx.u_le ctx.v_le
      (hfr0.trans_eq hp1.frontier_eq.symm) hp1.wf ctx.root_lt hpool1
      ((hhdr1 u₁ ctx.root_lt).1.trans hcnt0) hcap_r hcap_p
    obtain ⟨_, _, _, _, hpa_ft, _, hpa⟩ := hpa_raw.exists_eq
    rw [ite_eq_left hyes, memoryCost_bind', memoryCost_pure, Nat.add_zero] at hmc0
    have hpost := rb_s1_push_post ctx hsp hyes hpa hmc0
    refine ⟨⟨fits_zero w, hfit1, hp1_pre, fun hℓ1 h0 => ?_, fun hℓ1 h1' => ?_⟩, ?_⟩
    · have hk : k = c1 := (ite_eq_left hℓ1).trans ((ite_eq_left h0).trans (hc1 hℓ1).symm)
      dsimp only [arg]
      rwa [hr1, hs1, ← hk]
    · have hk : k = 1 :=
        (ite_eq_left hℓ1).trans
          ((ite_eq_right (fun h0 : opMode = 0 => Nat.zero_ne_one (h0.symm.trans h1'))).trans
            (ite_eq_left h1'))
      dsimp only [arg]
      rwa [hs1, ← hk]
    · dsimp only [rebuildStage1Prog, rebuildStage1Cost, arg]
      rw [ite_eq_left hyes]
      refine (FramedTriple.call_eq (c₂ := 2 + (46 * tl.fe.slabSize + 50) * k + 0)
        hp1_ft hS1 ?_).mono (Nat.add_le_add_left (Nat.add_zero _).le _) (fun _ _ hp => hp)
      refine hcast (htail0.trans (ite_eq_left hyes)) ?_
      exact FramedTriple.call_eq (c₂ := 0) hpa_ft Set.subset_union_right (FramedTriple.pure hpost)
  · rw [ite_eq_right hyes, memoryCost_pure, Nat.add_zero] at hmc0
    have hpost := rb_s1_nopush ctx hsp hyes hmc0
    refine ⟨⟨fits_zero w, hfit1, hp1_pre, fun ha hb => (hyes ⟨ha, Or.inl hb⟩).elim,
      fun ha hb => (hyes ⟨ha, Or.inr hb⟩).elim⟩, ?_⟩
    dsimp only [rebuildStage1Prog, rebuildStage1Cost, arg]
    rw [ite_eq_right hyes]
    refine FramedTriple.call_eq (c₂ := 0) hp1_ft hS1 ?_
    exact hcast (htail0.trans (ite_eq_right hyes)) (FramedTriple.pure hpost)

end Proofs

end Stage1

-- Closed witness: Stage-1 realization certificate, push-count branches, and cost identities.
private example :
    RealizesBounded .exact rebuildStage1Prog encode encode
      RebuildStage1Pre (fun _ _ => 0) ∧
    ∀ (P : TreeSchedule) (len : ℕ),
      rebuildStage1Add P 1 len 0 = len - P.branchFactor 1 * P.nLow 2 ∧
      rebuildStage1Add P 1 len 1 = 1 ∧
      rebuildStage1Add P 1 len 2 = 0 ∧
      rebuildStage1Add P 1 len 3 = 0 ∧
      rebuildStage1Add P 2 len 1 = 0 ∧
      rebuildStage1Cost P 1 len 0 =
        rebuildPass1Cost P 1 len +
          (2 + (46 * P.rootSlabSize + 50) * (len - P.branchFactor 1 * P.nLow 2)) ∧
      rebuildStage1Cost P 2 len 1 = rebuildPass1Cost P 2 len :=
  ⟨realizesBounded_rebuildStage1, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
