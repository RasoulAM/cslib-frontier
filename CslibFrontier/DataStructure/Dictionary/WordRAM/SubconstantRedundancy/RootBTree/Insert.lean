/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Descend
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Bitstream-Backed SWAR B+-Tree Proactive-Splitting Insertion

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.2](https://arxiv.org/html/2310.20536v1#S5)).
Completes `btreeInsert` (`SuccinctWhpSwarBTree`) atop `RootBTree.Base` and `RootBTree.Descend`
as the parameter-free (`¬ReadsWidth`) `Memory.Prog` `btreeInsertGenProg`: runs
`ensureRootSliceGenProg`, `splitRootIfFullGenProg`, `descendSplitLoopProg`, and leaf insertion /
in-place value update (`finishLeafInsertGenProg`), proving `Memory.FramedTriple` (`cost ≤ 2360`,
preserving `BTreeSliceRep`, `frontier`, outside memory, and intra-stream disjoint bits) and
`RealizesBounded .exact`.

## Implementation notes

* `FinishLeafInsertArgs` wraps the leaf-insertion inputs as a flat named `word_enc_structure`
  record, avoiding nested homogeneous `ℕ` tuples and depth-`≥ 2` projections.
* The leaf-insertion helper and end-to-end `128`-bit reset/insert/overwrite/lookup regression
  witness are kept `private` so downstream callers only see `btreeInsertGenProg`,
  `BTreeInsertPre`, `btreeInsertGenProg_framedTriple`, and `realizesBounded_btreeInsertGen`.

## Main definitions

* `RootBTree.btreeInsertGenProg`: parameter-free proactive-splitting B+-tree insertion program.
* `RootBTree.BTreeInsertPre`: Word-RAM validity, slice representation, capacity, and input bounds.

## Main results

* `RootBTree.btreeInsertGenProg_framedTriple`, `RootBTree.realizesBounded_btreeInsertGen`:
  `Memory.FramedTriple` (`cost ≤ 2360`) and uniform `RealizesBounded .exact` certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

private structure FinishLeafInsertArgs where
  env : BTreeSliceEnv
  leafIdx : ℕ
  query : ℕ
  val : ℕ
  deriving DecidableEq

private word_enc_structure encFinishLeafInsertArgs : FinishLeafInsertArgs where
  env : encBTreeSliceEnv, leafIdx : wordWords, query : wordWords, val : wordWords

private instance : WordEncoding FinishLeafInsertArgs := ⟨10, encFinishLeafInsertArgs⟩

private def finishLeafInsertGenProg : FinishLeafInsertArgs → Memory.Prog Unit
  | a => do
    let nd ← readBTreeNodeGenProg (a.env, a.leafIdx)
    let cnt ← pure (nd.metaWord / 2)
    let r ← swarRankScalarProg ((a.env.fpBits, a.env.tMin), ((cnt, a.query), nd.keysWord))
    let hit ← if r < cnt then do
        let kAtR ← laneGetGenProg ((a.env.fpBits + 2, nd.keysWord), r)
        pure (if kAtR = a.query then 1 else 0)
      else pure 0
    if hit = 1 then do
      let newVals ← wordUpdateAtGenProg (((a.env.valLaneBits, r), a.val), nd.valsWord)
      writeBTreeNodeGenProg ((a.env, a.leafIdx), ⟨nd.metaWord, nd.keysWord, newVals⟩)
    else do
      let newKeys ← wordInsertAtGenProg (((a.env.fpBits + 2, r), a.query), nd.keysWord)
      let newVals ← wordInsertAtGenProg (((a.env.valLaneBits, r), a.val), nd.valsWord)
      writeBTreeNodeGenProg ((a.env, a.leafIdx), ⟨1 + 2 * (cnt + 1), newKeys, newVals⟩)

private def FinishLeafInsertPre (w : ℕ) : FinishLeafInsertArgs → Memory.State → Prop
  | a, s =>
    ∃ totalBits nSlice isR cntL loL hiL mf,
      BTreeEnvValid w totalBits nSlice a.env s ∧
      let sl := extractBTreeSlice a.env nSlice s.mem
      sl.alloc ≤ nSlice ∧
      a.query < 2 ^ a.env.fpBits ∧ hiL < 2 ^ a.env.fpBits ∧ a.val < 2 ^ a.env.valLaneBits ∧
      cntL < 2 * a.env.tMin - 1 ∧
      ValidSubtree isR a.env.fpBits a.env.valLaneBits a.env.tMin sl.alloc sl.nodes loL hiL mf
        (.leaf a.leafIdx cntL)

private theorem finishLeafInsert_bounds {w totalBits nSlice : ℕ} {isR : Bool}
    {leafIdx cntL loL hiL q val : ℕ}
    {mf : ℕ → Option ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hal_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq : q < 2 ^ e.fpBits) (hhi : hiL < 2 ^ e.fpBits) (hval : val < 2 ^ e.valLaneBits)
    (hcnt : cntL < 2 * e.tMin - 1)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes loL hiL mf (.leaf leafIdx cntL)) :
    let sl := extractBTreeSlice e nSlice s.mem
    let nd := sl.nodes leafIdx
    let r := swarRank e.fpBits (2 * e.tMin) cntL q nd.keysWord
    leafIdx < nSlice ∧ nd.metaWord = mkNodeMeta true cntL ∧
    nd.keysWord < 2 ^ (cntL * (e.fpBits + 2)) ∧ nd.valsWord < 2 ^ (cntL * e.valLaneBits) ∧
    (∀ j < cntL, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits) ∧ r ≤ cntL ∧
    1 + 2 * (cntL + 1) < 2 ^ e.nodeMetaBits ∧
    (r < cntL → wordUpdateAt e.valLaneBits r val nd.valsWord < 2 ^ btreeValsBits e) ∧
    wordInsertAt (e.fpBits + 2) r q nd.keysWord < 2 ^ btreeKeysBits e ∧
    wordInsertAt e.valLaneBits r val nd.valsWord < 2 ^ btreeValsBits e := by
  obtain ⟨hl_al, hmeta, _, hkw, hvw, hbounds, _, _⟩ := hT
  have hl_ns : leafIdx < nSlice := hl_al.trans_le hal_le
  have ht3 := hv.tMin_ge
  have h4t := hv.four_tMin_le_pow
  have hlanes : ∀ j < cntL, laneGet (e.fpBits + 2) _ j < 2 ^ e.fpBits :=
    fun j hj => (hbounds j hj).2.trans_lt hhi
  set r := swarRank e.fpBits (2 * e.tMin) cntL q
    ((extractBTreeSlice e nSlice s.mem).nodes leafIdx).keysWord
  have hr_le := swarRank_le_cnt e.fpBits (2 * e.tMin) cntL q
    ((extractBTreeSlice e nSlice s.mem).nodes leafIdx).keysWord
  have hq_fp2 : q < 2 ^ (e.fpBits + 2) :=
    hq.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hm_lt : 1 + 2 * (cntL + 1) < 2 ^ e.nodeMetaBits := by omega
  have hvu_lt : r < cntL → wordUpdateAt e.valLaneBits _ val _ < 2 ^ btreeValsBits e := fun hrc =>
    (wordUpdateAt_lt hrc hval hvw).trans_le (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [btreeValsBits]
      stride_omega))
  have hki_lt : wordInsertAt (e.fpBits + 2) _ q _ < 2 ^ btreeKeysBits e :=
    (wordInsertAt_lt hr_le hq_fp2 hkw).trans_le (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [btreeKeysBits]
      stride_omega))
  have hvi_lt : wordInsertAt e.valLaneBits _ val _ < 2 ^ btreeValsBits e :=
    (wordInsertAt_lt hr_le hval hvw).trans_le (Nat.pow_le_pow_right Nat.two_pos (by
      dsimp only [btreeValsBits]
      stride_omega))
  exact ⟨hl_ns, hmeta, hkw, hvw, hlanes, hr_le, hm_lt, hvu_lt, hki_lt, hvi_lt⟩

private theorem realizesBounded_finishLeafInsertGen :
    RealizesBounded .exact finishLeafInsertGenProg encode encode
      FinishLeafInsertPre (fun _ _ => 0) := by
  have hrn := realizesBounded_readBTreeNodeGen
  have hsr := realizesBounded_swarRankScalar
  have hlg := realizesBounded_laneGetGen
  have hwu := realizesBounded_wordUpdateAtGen
  have hwi := realizesBounded_wordInsertAtGen
  have hwn := realizesBounded_writeBTreeNodeGen
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, leafIdx, q, val⟩
    obtain ⟨totalBits, nSlice, isR, cntL, loL, hiL, mf, hv, hal_le, hq, hhi, hval, hcnt, hT⟩ := h
    dsimp only at *
    have hl_ns : leafIdx < nSlice := hT.rootIdx_lt_alloc.trans_le hal_le
    rcases hv.w_eq with rfl
    have h2_fits := hv.two_fits
    have h1_fits : Fits e.w 1 := Nat.one_lt_two.trans h2_fits
    have hfp2_fits : Fits e.w (e.fpBits + 2) := hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self
    first
    | exact (by decide : (2 : ℕ) ≠ 0) | fits
    | (obtain ⟨hl_ns, hmeta, hkw, hvw, hlanes, hr_le, hm_lt, _, _, _⟩ :=
         finishLeafInsert_bounds hv hal_le hq hhi hval hcnt hT
       obtain ⟨_, _, hnd_r, hnd_s, -, -, hnd_res, hnd_st⟩ :=
         (readBTreeNodeGenProg_framedTriple hv hl_ns).exists_eq
       have hnd_eq : extractBTreeNode e s.mem leafIdx =
           (extractBTreeSlice e nSlice s.mem).nodes leafIdx := (ite_eq_left hl_ns : _).symm
       have hmk_div : mkNodeMeta true cntL / 2 = cntL := metaCount_mkNodeMeta true cntL
       simp only [hnd_s, hnd_st, hnd_r, hnd_res, hnd_eq, clientResult_swarRankScalarProg,
         hmeta, hmk_div] at *
       have hfp2_w : e.fpBits + 2 < e.w :=
         (Nat.one_mul _ ▸ Nat.mul_lt_mul_of_pos_right ((by decide : 1 < 6).trans_le
           (Nat.mul_le_mul_left 2 hv.tMin_ge)) (by omega)).trans_le hv.keysBits_le
       have hrk_w := ((Nat.mul_le_mul_right (e.fpBits + 2) (hr_le.trans (by omega))).trans
         hv.keysBits_le).trans_lt Nat.lt_two_pow_self
       have hc1_fits : Fits e.w (cntL + 1) :=
         (by omega : cntL + 1 < 2 * e.tMin).trans hv.two_tMin_lt
       have hm_fits : Fits e.w (1 + 2 * (cntL + 1)) :=
         hm_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le)
       first
       | exact hv.tMin_ge.trans' (by decide)
       | exact (Nat.mul_assoc 2 2 e.tMin).symm ▸ hv.two_keysBits_le
       | exact (by omega : cntL < 2 * e.tMin) | exact hkw | exact hlanes
       | exact hfp2_w | exact hrk_w | fits
       | exact ⟨cntL, hv.valLaneBits_pos, by omega,
           (Nat.mul_le_mul_right e.valLaneBits (by omega)).trans_lt hv.two_valsBits_lt, hval, hvw⟩
       | exact ⟨cntL, hr_le, (Nat.mul_lt_mul_of_pos_right (by omega : cntL + 1 < 2 * e.tMin)
           (by omega)).trans_le hv.keysBits_le, hq.trans (Nat.pow_lt_pow_right Nat.one_lt_two
             (by omega)), hkw⟩
       | exact ⟨cntL, hr_le, (Nat.mul_le_mul_right e.valLaneBits
           (by omega)).trans_lt hv.valsBits_lt, hval, hvw⟩
       | (try rw [clientState_wordUpdateAtGenProg] at *
          try repeat rw [clientState_wordInsertAtGenProg] at *
          try rw [clientState_swarRankScalarProg] at *
          exact ⟨totalBits, nSlice, hv, hl_ns⟩))

private theorem finishLeafInsert_ft {w totalBits nSlice : ℕ} {isR : Bool}
    {leafIdx cntL loL hiL q val : ℕ}
    {mf : ℕ → Option ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hq : q < 2 ^ e.fpBits) (hhi : hiL < 2 ^ e.fpBits) (hval : val < 2 ^ e.valLaneBits)
    (hcnt : cntL < 2 * e.tMin - 1)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes loL hiL mf (.leaf leafIdx cntL)) :
    Memory.FramedTriple w s (finishLeafInsertGenProg ⟨e, leafIdx, q, val⟩) 18
      (e.writeRegion totalBits) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem = finishLeafInsert e.fpBits e.valLaneBits e.tMin
          (extractBTreeSlice e nSlice s.mem) leafIdx q val ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  obtain ⟨hl_ns, hmeta, hkw, hvw, _, hr_le, hm_lt, hvu_lt, hki_lt, hvi_lt⟩ :=
    finishLeafInsert_bounds hv hal_le hq hhi hval hcnt hT
  have hrd := readBTreeNodeGenProg_framedTriple hv hl_ns
  obtain ⟨_, _, hnd_r, hnd_s, -, -, hnd_res, hnd_st⟩ := hrd.exists_eq
  set sl := extractBTreeSlice e nSlice s.mem
  have hnd_eq : extractBTreeNode e s.mem leafIdx = sl.nodes leafIdx := (ite_eq_left hl_ns : _).symm
  have hcnt_eq : metaCount (sl.nodes leafIdx).metaWord = cntL :=
    hmeta ▸ metaCount_mkNodeMeta true cntL
  set r := swarRank e.fpBits (2 * e.tMin) cntL q (sl.nodes leafIdx).keysWord
  have hwr_ins : ∀ hne : ¬ (r < cntL ∧ laneGet (e.fpBits + 2) (sl.nodes leafIdx).keysWord r = q),
      Memory.FramedTriple w s (writeBTreeNodeGenProg ((e, leafIdx), ⟨1 + 2 * (cntL + 1),
        wordInsertAt (e.fpBits + 2) r q (sl.nodes leafIdx).keysWord,
        wordInsertAt e.valLaneBits r val (sl.nodes leafIdx).valsWord⟩)) 12
        (e.writeRegion totalBits) fun _ t =>
          Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ extractBTreeSlice e nSlice t.mem =
            finishLeafInsert e.fpBits e.valLaneBits e.tMin sl leafIdx q val ∧
          (∀ off width,
            (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
            readBitsAt e.streamBase off width w t.mem =
              readBitsAt e.streamBase off width w s.mem) ∧
          (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := fun hne => by
    refine (writeBTreeNodeGenProg_framedTriple hv hwf hl_ns hm_lt hki_lt hvi_lt).mono le_rfl
      fun _ t ⟨hwf', hfr', hsl', hdj', hmem'⟩ => ⟨hwf', hfr', ?_,
        fun _ _ hd => hdj' _ _ (disjoint_slice_imp_disjoint_node hl_ns hd), hmem'⟩
    simp only [finishLeafInsert, hcnt_eq, mkNodeMeta]
    split_ifs with hhit
    · exact absurd (by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hhit)
        hne
    · exact hsl'
  unfold finishLeafInsertGenProg
  refine (hrd.seq (c₂ := 12) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
  rw [hnd_s, hnd_st, hnd_r, hnd_res, hnd_eq, pure_bind, swarRankScalarProg_eq_pure, pure_bind,
    show (sl.nodes leafIdx).metaWord / 2 = cntL from hcnt_eq]
  by_cases hrc : r < cntL
  · rw [ite_eq_left hrc, laneGetGenProg_eq_pure, pure_bind]
    by_cases hkq : laneGet (e.fpBits + 2) (sl.nodes leafIdx).keysWord r = q
    · rw [ite_eq_left hkq, pure_bind]
      dsimp only
      rw [ite_eq_left (rfl : (1 : ℕ) = 1), wordUpdateAtGenProg_eq_pure, pure_bind]
      obtain ⟨hm_b, hk_b, _⟩ := hT.node_bits_lt (by omega : 1 ≤ e.tMin) hv.four_tMin_le_pow leafIdx
        (BTreeTree.rootIdx_mem_nodeSet _)
      refine (writeBTreeNodeGenProg_framedTriple hv hwf hl_ns
        (nd := ⟨(sl.nodes leafIdx).metaWord, (sl.nodes leafIdx).keysWord,
          wordUpdateAt e.valLaneBits r val (sl.nodes leafIdx).valsWord⟩)
        hm_b hk_b (hvu_lt hrc)).mono le_rfl fun _ t ⟨hwf', hfr', hsl', hdj', hmem'⟩ =>
          ⟨hwf', hfr', ?_, fun _ _ hd => hdj' _ _ (disjoint_slice_imp_disjoint_node hl_ns hd),
            hmem'⟩
      simpa only [r, finishLeafInsert, hcnt_eq, hrc, hkq, decide_true, beq_self_eq_true,
        Bool.and_self, ↓reduceIte] using hsl'
    · rw [ite_eq_right hkq, pure_bind]
      dsimp only
      rw [ite_eq_right Nat.zero_ne_one, wordInsertAtGenProg_eq_pure, pure_bind,
        wordInsertAtGenProg_eq_pure, pure_bind]
      exact hwr_ins fun h => hkq h.2
  · rw [ite_eq_right hrc, pure_bind]
    dsimp only
    rw [ite_eq_right Nat.zero_ne_one, wordInsertAtGenProg_eq_pure, pure_bind,
      wordInsertAtGenProg_eq_pure, pure_bind]
    exact hwr_ins fun h => hrc h.1

/-- Parameter-free `O(1)` worst-case proactive-splitting B+-tree insertion (`d = (e, (q, val))`). -/
def btreeInsertGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (q, val)) => do
    ensureRootSliceGenProg e
    splitRootIfFullGenProg e
    let root ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩
    let (leafIdx, _) ← descendSplitLoopProg ((e, (root, q)), hMaxBTree)
    finishLeafInsertGenProg ⟨e, leafIdx, q, val⟩

/-- Precondition for `btreeInsertGenProg` (`d = (e, (q, val))`). -/
@[expose] def BTreeInsertPre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (q, val)), s =>
    ∃ totalBits nSlice mapFn,
      BTreeEnvValid w totalBits nSlice e s ∧
      BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn ∧
      max (extractBTreeSlice e nSlice s.mem).alloc 1 + hMaxBTree + 2 ≤ nSlice ∧
      q < 2 ^ e.fpBits ∧
      val < 2 ^ e.valLaneBits

private theorem height_lt_hMaxBTree_of_validSubtree {fpBits W_val tMin alloc nSlice lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht3 : 3 ≤ tMin) (hal_le : alloc ≤ nSlice) (hns_cap : nSlice < 2 * tMin ^ (hMaxBTree - 1))
    (hT : ValidSubtree true fpBits W_val tMin alloc nodes lo hi mapFn T) :
    T.height < hMaxBTree := by
  by_contra hge
  have h41 : hMaxBTree - 1 ≤ T.height - 1 := by
    rw [hMaxBTree_eq] at hge ⊢
    omega
  have h1 : 1 ≤ T.height := by
    rw [hMaxBTree_eq] at hge
    omega
  have hleaf_ge : 2 * tMin ^ (hMaxBTree - 1) ≤ T.leafCount :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) h41)).trans
      (hT.two_mul_pow_height_sub_one_le_leafCount (by omega) h1)
  have hleaf_le : T.leafCount ≤ alloc :=
    hT.leafCount_le_card_nodeSet.2.trans hT.card_nodeSet_le_alloc
  omega

private structure InsertRootProps (w totalBits nSlice : ℕ) (e : BTreeSliceEnv)
    (s : Memory.State) (mapFn : ℕ → Option ℕ) (t₁ t₂ : Memory.State) (T₀ T₁ : BTreeTree) :
    Prop where
  ha0_pos : 1 ≤ (extractBTreeSlice e nSlice t₁.mem).alloc
  ha0_bd : (extractBTreeSlice e nSlice t₁.mem).alloc + hMaxBTree + 2 ≤ nSlice
  hT0_rt : T₀.rootIdx = (extractBTreeSlice e nSlice t₁.mem).root
  hT0_ht : T₀.height < hMaxBTree
  hT0 : ValidSubtree true e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice t₁.mem).alloc
    (extractBTreeSlice e nSlice t₁.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₀
  hst₁ : (Memory.spec 0).clientState s (ensureRootSliceGenProg e) = t₁
  hens_eq : Memory.FramedTriple w s (ensureRootSliceGenProg e) 22 (e.writeRegion totalBits)
    (fun r t => r = () ∧ t = t₁)
  hfr₁ : t₁.frontier = s.frontier
  hdj₁ : ∀ off width,
    (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
    readBitsAt e.streamBase off width w t₁.mem = readBitsAt e.streamBase off width w s.mem
  hmem₁ : ∀ a, a ∉ e.writeRegion totalBits → t₁.mem a = s.mem a
  hst₂ : (Memory.spec 0).clientState t₁ (splitRootIfFullGenProg e) = t₂
  hsp_eq : Memory.FramedTriple w t₁ (splitRootIfFullGenProg e) 50 (e.writeRegion totalBits)
    (fun r t => r = () ∧ t = t₂)
  hwf₂ : Memory.WellFormed w t₂
  hfr₂ : t₂.frontier = t₁.frontier
  hsl₂ : extractBTreeSlice e nSlice t₂.mem = splitRootIfFull e.fpBits e.valLaneBits e.tMin
    (extractBTreeSlice e nSlice t₁.mem)
  hdj₂ : ∀ off width,
    (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
    readBitsAt e.streamBase off width w t₂.mem = readBitsAt e.streamBase off width w t₁.mem
  hmem₂ : ∀ a, a ∉ e.writeRegion totalBits → t₂.mem a = t₁.mem a
  hv₂ : BTreeEnvValid w totalBits nSlice e t₂
  ha1_le : (extractBTreeSlice e nSlice t₂.mem).alloc + T₁.height ≤ nSlice
  hT1_rt : T₁.rootIdx = (extractBTreeSlice e nSlice t₂.mem).root
  hT1_nf : metaCount ((extractBTreeSlice e nSlice t₂.mem).nodes T₁.rootIdx).metaWord <
    2 * e.tMin - 1
  hT1_ht : T₁.height ≤ hMaxBTree
  hT1 : ValidSubtree true e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice t₂.mem).alloc
    (extractBTreeSlice e nSlice t₂.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₁
  hsl₁ : extractBTreeSlice e nSlice t₁.mem = ensureRootSlice (extractBTreeSlice e nSlice s.mem)
  hrt₁_ns : (extractBTreeSlice e nSlice t₁.mem).root < nSlice
  hv₁ : BTreeEnvValid w totalBits nSlice e t₁

private theorem insert_root_setup {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hal : max (extractBTreeSlice e nSlice s.mem).alloc 1 + hMaxBTree + 2 ≤ nSlice) :
    ∃ t₁ t₂ T₀ T₁, InsertRootProps w totalBits nSlice e s mapFn t₁ t₂ T₀ T₁ := by
  obtain ⟨ha0_pos, ha0_eq, T₀, hT0_rt, hT0_ht, hT0⟩ := ensureRootSlice_rep hrep
  obtain ⟨_, t₁, -, hst₁, hens_eq, -, hwf₁, hfr₁, hsl₁, hdj₁, hmem₁⟩ :=
    (ensureRootSliceGenProg_framedTriple hv hwf).exists_eq
  have hv₁ := hv.of_frontier hfr₁.symm.le
  rw [← hsl₁] at hT0 hT0_rt ha0_eq
  have ha0_bd : (extractBTreeSlice e nSlice t₁.mem).alloc + hMaxBTree + 2 ≤ nSlice := by
    rw [ha0_eq]
    exact hal
  have hrt₁_ns : (extractBTreeSlice e nSlice t₁.mem).root < nSlice :=
    (hT0_rt ▸ hT0.rootIdx_lt_alloc).trans_le (by omega)
  obtain ⟨_, t₂, -, hst₂, hsp_eq, -, hwf₂, hfr₂, hsl₂, hdj₂, hmem₂⟩ :=
    (splitRootIfFullGenProg_framedTriple hv₁ hwf₁ hrt₁_ns (fun _ => by omega)).exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  obtain ⟨_, ha1_le, _, T₁, hT1_rt, hT1_nf, hT1_ht, _, hT1⟩ :=
    splitRootIfFull_spec hv.tMin_ge (hsl₁ ▸ ha0_pos)
      (Nat.lt_of_le_of_lt (by omega) hv.nSlice_lt_pow) hT0_rt hT0
  rw [← hsl₂] at ha1_le hT1_rt hT1_nf hT1
  exact ⟨t₁, t₂, T₀, T₁, ⟨hsl₁ ▸ ha0_pos, ha0_bd, hT0_rt, hT0_ht, hT0, hst₁, hens_eq, hfr₁,
    hdj₁, hmem₁, hst₂, hsp_eq, hwf₂, hfr₂, hsl₂, hdj₂, hmem₂, hv₂, by omega, hT1_rt,
    hT1_rt ▸ hT1_nf, by omega, hT1, hsl₁, hrt₁_ns, hv₁⟩⟩

/-- `Memory.FramedTriple` specification of `btreeInsertGenProg`, updating `mapFn` to
`Function.update mapFn q (some val)` while preserving `BTreeSliceRep` and disjoint bits. -/
theorem btreeInsertGenProg_framedTriple {w totalBits nSlice q val : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hrep : BTreeSliceRep e nSlice (extractBTreeSlice e nSlice s.mem) mapFn)
    (hal : max (extractBTreeSlice e nSlice s.mem).alloc 1 + hMaxBTree + 2 ≤ nSlice)
    (hns_cap : nSlice < 2 * e.tMin ^ (hMaxBTree - 1))
    (hq : q < 2 ^ e.fpBits) (hval : val < 2 ^ e.valLaneBits) :
    Memory.FramedTriple w s (btreeInsertGenProg (e, (q, val))) 2360 (e.writeRegion totalBits)
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        extractBTreeSlice e nSlice t.mem =
          btreeInsert e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q val ∧
        BTreeSliceRep e nSlice (extractBTreeSlice e nSlice t.mem)
          (Function.update mapFn q (some val)) ∧
        (∀ off width,
          (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
          readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
        (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  obtain ⟨t₁, t₂, T₀, T₁, st⟩ := insert_root_setup hv hwf hrep hal
  have hens_eq := st.hens_eq
  have hsp_eq := st.hsp_eq
  have hhd₂ := slice_header_lt_totalBits st.hv₂
  rcases st.hv₂.w_eq with rfl
  have hrdR := readBitsAtGenProg_framedTriple (s := t₂) (totalBits := totalBits)
    (a := ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩) rfl st.hv₂.w_pos
    (by omega : e.sliceBitOff + e.valLaneBits < totalBits) st.hv₂.frontier_le
  rw [show readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w t₂.mem =
    T₁.rootIdx from st.hT1_rt.symm] at hrdR
  have hloop := descendSplitLoopProg_framedTriple (fuel := hMaxBTree) st.hv₂ st.hwf₂ st.ha1_le
    (st.hT1_rt ▸ st.hT1_nf) st.hT1_ht hq st.hT1
  obtain ⟨⟨leafIdx, _⟩, t₃, -, -, hloop_eq, -, hwf₃, hfr₃, hdj₃, hmem₃, hd_eq, _,
    hal3_le, isR', cntL, loL, hiL, hcntL, _, _, hhiL, hT3⟩ := hloop.2.exists_eq
  have hv₃ := st.hv₂.of_frontier hfr₃.symm.le
  obtain ⟨_, t₄, -, -, hfin_eq, -, hwf₄, hfr₄, hsl₄, hdj₄, hmem₄⟩ :=
    (finishLeafInsert_ft hv₃ hwf₃ hal3_le hq hhiL hval hcntL hT3).exists_eq
  unfold btreeInsertGenProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 => repeat' framed_triple_step
  on_goal 2 => rw [hMaxBTree_eq]
  have hsl_ins : extractBTreeSlice e nSlice t₄.mem =
      btreeInsert e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q val := by
    have hd_fst : extractBTreeSlice e nSlice t₃.mem = _ := congrArg Prod.fst hd_eq
    have hd_snd : leafIdx = _ := congrArg Prod.snd hd_eq
    rw [hsl₄, hd_fst, hd_snd, st.hT1_rt, st.hsl₂, st.hsl₁, btreeInsert]
  obtain ⟨ha_ins_pos, ha_ins_le, T', hT'_rt, _, hpot_ins, hT'⟩ :=
    btreeInsert_subtree_spec hv.tMin_ge hv.two_tMin_lt_pow st.ha0_pos
      (Nat.lt_of_le_of_lt st.ha0_bd hv.nSlice_lt_pow) st.hT0_rt st.hT0 st.hT0_ht hq hval
  have heq_ins : btreeInsert e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice t₁.mem) q val =
      btreeInsert e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) q val := by
    simp only [st.hsl₁, btreeInsert, ensureRootSlice_idem]
  rw [heq_ins, ← hsl_ins] at ha_ins_pos ha_ins_le hT'_rt hpot_ins hT'
  have ha0_bd := st.ha0_bd
  have hT'_ht := height_lt_hMaxBTree_of_validSubtree hv.tMin_ge (by omega) hns_cap hT'
  exact ⟨hwf₄, hfr₄.trans (hfr₃.trans (st.hfr₂.trans st.hfr₁)), hsl_ins,
    ⟨by omega, Or.inr ⟨ha_ins_pos, T', hT'_rt, hT'_ht, hT'⟩⟩,
    fun o wi hd =>
      (hdj₄ o wi hd).trans ((hdj₃ o wi hd).trans ((st.hdj₂ o wi hd).trans (st.hdj₁ o wi hd))),
    fun a ha => (hmem₄ a ha).trans ((hmem₃ a ha).trans ((st.hmem₂ a ha).trans (st.hmem₁ a ha)))⟩

/-- Uniform frontier-bounded `RealizesBounded .exact` certificate for `btreeInsertGenProg`. -/
theorem realizesBounded_btreeInsertGen :
    RealizesBounded .exact btreeInsertGenProg encode encode BTreeInsertPre (fun _ _ => 0) := by
  have hens := realizesBounded_ensureRootSliceGen
  have hsp := realizesBounded_splitRootIfFullGen
  have hr := realizesBounded_readBitsAtGen
  have hdl := realizesBounded_descendSplitLoop
  have hfin := realizesBounded_finishLeafInsertGen
  realize
  all_goals
    clear hwords
    rcases d with ⟨e, q, val⟩
    obtain ⟨totalBits, nSlice, mapFn, hv, hrep, hal_bd, hq, hval⟩ := h
    rcases hv.w_eq with rfl
    have hhm_fits : Fits e.w hMaxBTree := hv.hMaxBTree_lt
    have hsl_fits := hv.slice_header_fits.1
    first
    | fits
    | exact ⟨totalBits, nSlice, hv⟩
    | (obtain ⟨t₁, t₂, _, T₁, st⟩ := insert_root_setup hv hmem hrep hal_bd
       have hst₁ := st.hst₁
       have hst₂ := st.hst₂
       rw [hst₁, hst₂] at *
       repeat rw [clientState_readBitsAtGenProg] at *
       repeat rw [clientResult_readBitsAtGenProg] at *
       dsimp only at *
       have ha0_bd := st.ha0_bd
       have hrt2_eq : readBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
           t₂.mem = T₁.rootIdx := st.hT1_rt.symm
       first
       | exact ⟨totalBits, nSlice, st.hv₁, st.hrt₁_ns, fun _ => by omega⟩
       | exact ⟨totalBits, rfl, st.hv₂.w_pos, st.hv₂.valLaneBits_le,
           (by
             have := slice_header_lt_totalBits st.hv₂
             omega : e.sliceBitOff + e.valLaneBits < totalBits), st.hv₂.frontier_le⟩
       | (rw [hrt2_eq]
          exact (descendSplitLoopProg_framedTriple (fuel := hMaxBTree) st.hv₂ st.hwf₂ st.ha1_le
            st.hT1_nf st.hT1_ht hq st.hT1).1)
       | (obtain ⟨_, hloop⟩ := descendSplitLoopProg_framedTriple (fuel := hMaxBTree) st.hv₂
            st.hwf₂ st.ha1_le st.hT1_nf st.hT1_ht hq st.hT1
          obtain ⟨res, t₃, hl_res, hl_st, -, _, _, hfr₃, _, _, _, _, hal3,
            isR', cntL, loL, hiL, hcntL, _, _, hhiL, hT3⟩ := hloop.exists_eq
          rw [hrt2_eq, hl_st, hl_res]
          exact ⟨totalBits, nSlice, isR', cntL, loL, hiL, mapFn, st.hv₂.of_frontier hfr₃.symm.le,
            hal3, hq, hhiL, hval, hcntL, hT3⟩))

private abbrev testEnv : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩

private def testStateInit : Memory.State := { mem := fun _ => 0, frontier := 50 }

private theorem testEnvValid : BTreeEnvValid 128 4000 48 testEnv testStateInit :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide,
    (by decide : 0 + btreeSliceBits testEnv 48 < 2 ^ 12).trans
      (Nat.pow_lt_pow_right (by decide) (by decide)),
    by decide⟩

private theorem testStateInit_wf : Memory.WellFormed 128 testStateInit :=
  ⟨by decide, fun _ => Nat.two_pow_pos 128⟩

private theorem alloc_after_first_insert {sl₀ : BTreeSlice} (ha₀ : sl₀.alloc = 0) :
    (btreeInsert 4 6 3 sl₀ 3 5).alloc ≤ 3 := by
  let sl' : BTreeSlice := ⟨1, 0, Function.update sl₀.nodes 0 ⟨mkNodeMeta true 0, 0, 0⟩⟩
  have hens : ensureRootSlice sl₀ = sl' := by simp only [ensureRootSlice, ha₀, ↓reduceIte, sl']
  have hv0 : ValidSubtree true 4 6 3 sl'.alloc sl'.nodes 0 (2 ^ 4 - 1)
      (fun _ => none) (.leaf 0 0) := by
    simp only [ValidSubtree, sl', Function.update_self]
    exact ⟨Nat.one_pos, trivial, by decide, Nat.two_pow_pos _, Nat.two_pow_pos _,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩⟩
  have hht0 : (BTreeTree.leaf 0 0).height < hMaxBTree := hMaxBTree_eq ▸ by decide
  have hal' : sl'.alloc + hMaxBTree + 2 < 2 ^ 6 :=
    (hMaxBTree_eq ▸ by decide : 1 + hMaxBTree + 2 < 2 ^ 6)
  obtain ⟨-, -, T', -, -, hpot, -⟩ := btreeInsert_subtree_spec (sl := sl') (q := 3) (val := 5)
    (by decide) (by decide) le_rfl hal' rfl hv0 hht0 (by decide) (by decide)
  have heq : btreeInsert 4 6 3 sl₀ 3 5 = btreeInsert 4 6 3 sl' 3 5 := by
    simp only [btreeInsert, hens, show ensureRootSlice sl' = sl' from ite_eq_right Nat.one_ne_zero]
  rw [heq]
  rw [BTreeTree.potential] at hpot
  dsimp only [sl'] at hpot ⊢
  omega

private theorem btree_insert_ne_mem {s₁ s₂ : Memory.State} (hfr₂ : s₂.frontier = s₁.frontier)
    (hlook₁ : Memory.FramedTriple 128 s₁ (btreeLookupGenProg (testEnv, 3)) 262 ∅ fun res t =>
      t = s₁ ∧ res = (if (Function.update (fun _ => none) 3 (some 5) 3).isSome then 1 else 0,
        (Function.update (fun _ => none) 3 (some 5) 3).getD 0))
    (hlook₂ : Memory.FramedTriple 128 s₂ (btreeLookupGenProg (testEnv, 3)) 262 ∅ fun res t =>
      t = s₂ ∧ res = (if (Function.update (Function.update (fun _ => none) 3 (some 5))
          3 (some 9) 3).isSome then 1 else 0,
        (Function.update (Function.update (fun _ => none) 3 (some 5)) 3 (some 9) 3).getD 0)) :
    s₂.mem ≠ s₁.mem := by
  intro hmem
  obtain ⟨_, _, hres₁, -, -, _, hpost₁⟩ := hlook₁.exists_eq
  obtain ⟨_, _, hres₂, -, -, _, hpost₂⟩ := hlook₂.exists_eq
  have hceq := congrArg (fun st => (Memory.spec 0).clientResult st
    (btreeLookupGenProg (testEnv, 3))) (Memory.State.ext hmem hfr₂)
  rw [hres₂, hres₁, hpost₂.2, hpost₁.2] at hceq
  simp only [↓reduceIte, Function.update_self, Option.isSome_some] at hceq
  exact (by decide : (1, 9) ≠ (1, 5)) hceq

private example :
    ∃ (e : BTreeSliceEnv) (sInit s₀ s₁ s₂ : Memory.State),
      BTreeResetPre 128 e sInit ∧
      Memory.FramedTriple 128 sInit (btreeResetGenProg e) 8 (e.writeRegion 4000)
        (fun _ t => t = s₀) ∧
      BTreeInsertPre 128 (e, (3, 5)) s₀ ∧
      Memory.FramedTriple 128 s₀ (btreeInsertGenProg (e, (3, 5))) 2360 (e.writeRegion 4000)
        (fun _ t => t = s₁) ∧
      Memory.FramedTriple 128 s₁ (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 5) ∧ t = s₁) ∧
      BTreeInsertPre 128 (e, (3, 9)) s₁ ∧
      Memory.FramedTriple 128 s₁ (btreeInsertGenProg (e, (3, 9))) 2360 (e.writeRegion 4000)
        (fun _ t => t = s₂) ∧ s₂.mem ≠ s₁.mem ∧
      Memory.FramedTriple 128 s₂ (btreeLookupGenProg (e, 3)) 262 ∅
        (fun r t => r = (1, 9) ∧ t = s₂) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e 48 ≤ off) →
        readBitsAt e.streamBase off width 128 s₂.mem =
          readBitsAt e.streamBase off width 128 s₀.mem) := by
  obtain ⟨_, s₀, _, _, hres, _, hwf₀, hfr₀, ha₀, _, hrep₀, _, _⟩ :=
    (btreeResetGenProg_framedTriple testEnvValid testStateInit_wf).exists_eq
  have hv₀ := testEnvValid.of_frontier hfr₀.symm.le
  have hal₀ : max (extractBTreeSlice testEnv 48 s₀.mem).alloc 1 + hMaxBTree + 2 ≤ 48 := by
    rw [ha₀, hMaxBTree_eq]
    decide
  have hns_cap : 48 < 2 * testEnv.tMin ^ (hMaxBTree - 1) := by
    rw [hMaxBTree_eq]
    exact (by decide : 48 < 2 * 3 ^ 3).trans_le
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by decide)))
  obtain ⟨_, s₁, _, _, hins₁, _, hwf₁, hfr₁, hsl₁, hrep₁, hdj₁, _⟩ :=
    (btreeInsertGenProg_framedTriple (q := 3) (val := 5)
      hv₀ hwf₀ hrep₀ hal₀ hns_cap (by decide) (by decide)).exists_eq
  have hv₁ := hv₀.of_frontier hfr₁.symm.le
  have ha₁_le : (extractBTreeSlice testEnv 48 s₁.mem).alloc ≤ 3 :=
    hsl₁ ▸ alloc_after_first_insert ha₀
  have hal₁ : max (extractBTreeSlice testEnv 48 s₁.mem).alloc 1 + hMaxBTree + 2 ≤ 48 := by
    rw [hMaxBTree_eq]
    omega
  obtain ⟨_, s₂, _, _, hins₂, _, _, hfr₂, _, hrep₂, hdj₂, _⟩ :=
    (btreeInsertGenProg_framedTriple (q := 3) (val := 9)
      hv₁ hwf₁ hrep₁ hal₁ hns_cap (by decide) (by decide)).exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  have hlook₁ := btreeLookupGenProg_framedTriple (q := 3) hv₁ hrep₁ (by decide)
  have hlook₂ := btreeLookupGenProg_framedTriple (q := 3) hv₂ hrep₂ (by decide)
  refine ⟨testEnv, testStateInit, s₀, s₁, s₂, ⟨4000, 48, testEnvValid⟩,
    hres.mono le_rfl fun _ _ h => h.2,
    ⟨4000, 48, _, hv₀, hrep₀, hal₀, by decide, by decide⟩,
    hins₁.mono le_rfl fun _ _ h => h.2,
    hlook₁.mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [↓reduceIte, Function.update_self, Option.isSome_some] using hr, ht⟩,
    ⟨4000, 48, _, hv₁, hrep₁, hal₁, by decide, by decide⟩,
    hins₂.mono le_rfl fun _ _ h => h.2, btree_insert_ne_mem hfr₂ hlook₁ hlook₂,
    hlook₂.mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨by simpa only [↓reduceIte, Function.update_self, Option.isSome_some] using hr, ht⟩,
    fun o wi hd => (hdj₂ o wi hd).trans (hdj₁ o wi hd)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

end
