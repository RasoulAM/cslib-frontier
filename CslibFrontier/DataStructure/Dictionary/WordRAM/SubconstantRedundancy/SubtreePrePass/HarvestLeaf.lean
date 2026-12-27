/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestCommon
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Foundations.Data.BitString.Combination.RankSum
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Unified Subtree Harvest: Leaf Level

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Extends `SubtreePrePass.HarvestCommon` with the `TreeMemRep`-free
leaf-level (`j = P.depth`) Word-RAM harvest program `harvestLeavesGenProg` (52 words), parameterized
by `stageVals : ℕ` (`stageVals = 0` for a read-only scan with word frame `Ops.queryModSet`;
`stageVals ≠ 0` to stage each non-deleted item's low `valLowBitsOf h` value bits into its leaf
spillover slot with word frame `SubtreeSample.subtreeStepModSet`).

## Main definitions

* `SubtreePrePass.harvestLowMaskProg`, `SubtreePrePass.readLeafHdrProg`,
  `SubtreePrePass.ReadLeafHdrPre`: overflow-free `2 ^ lv - 1` mask program and register-only
  leaf-header reader (`6` memory calls) with its non-exposed safety domain.
* `SubtreePrePass.LeafHarvestFrame`: bitstream-slice agreement outside the emitted item-buffer
  window and (when `stageVals ≠ 0`) the subtree's contiguous leaf spillover-slot range.
* `SubtreePrePass.HarvestLeafArgs`, `SubtreePrePass.encHarvestLeafArgs`,
  `SubtreePrePass.harvestLeavesCost`, `SubtreePrePass.harvestLeavesGenProg`,
  `SubtreePrePass.HarvestLeavesPre`, `SubtreePrePass.HarvestLeavesCtx`: 52-word argument, encoding,
  cost bound, non-exposed program, non-exposed safety domain, and bundled context for leaf harvest.

## Main results

* `harvestLowMaskProg_eq_pure`, `realizesBounded_harvestLowMask`, `realizesBounded_readLeafHdr`,
  `readLeafHdr_canonical_spec`, `rootSubtree_leaf_rep`, `leaf_read_unpack_spec`: mask equation,
  register-only leaf-header specs, `SplitLeafRep` extraction from `RootSubtreeRep`, and canonical
  single-ID leaf lookup/read/unpack specification.
* `LeafHarvestFrame.to_coreModifies`, `LeafHarvestFrame.below_items`,
  `leafHarvest_valBits_disjoint`: `CoreRegion` lifting and below-items slice preservation of
  `LeafHarvestFrame`, and disjointness of its `.valStore` slice from `rootPoolValSpan h`, every
  inner-node `.payload` span, and every leaf `.payload` span outside `P.InSubtree ℓ₀ u₀`.
* `realizesBounded_harvestLeaves`, `harvestLeaves_spec`: `RealizesBounded .exact` (`work = 0`) and
  canonical `Memory.FramedTriple` for `harvestLeavesGenProg`.

## Implementation notes

* **Unranking and cost**: active leaf IDs are enumerated in increasing order by
  `P.idBits P.depth`-step binary search on the persistent Pascal table `chooseTab`
  (`Cslib.BitString.subsetEquiv_val_eq_sum`, `Nat.choose_succ_succ`), leaving `Layout` and
  `TreeMemRep` unchanged. `harvestLeavesCost` includes the `2 * P.idBits P.depth` unrank term per
  leaf element (so it is `O((depth + idBits depth) * nFloor ℓ₀)` plus `stepUpEmitCost` per leaf
  element, with `P.idBits 1 ≤ ptrBitsOf P` in `SubtreeHarvest.canonical_idBits_one_le_ptrBits`),
  charged against `(nFloor ℓ₀) ^ 2` post-initialization; `InitTree` (`opMode = 0`) skips
  harvesting.
* **Read-only mode and scoping**: `stageVals = 0` reads live primary-bank seeds (`useAlt = 0`)
  through `SeedsAndDescReady` and scans only subtree `(ℓ₀, u₀)` (not overflow buckets
  `[P.numNodes 1, 2 * P.numNodes 1)`), modifying only `.scratch` and `.items` while still requiring
  the full read frontier `base + totalSpaceWords h w ≤ s₀.frontier`. No `stageVals ≤ 1` premise is
  imposed; `harvestLeaves_spec` uses `chk = (stageVals ≠ 0)`.
* **Mask, header, and staging**: `2 ^ lv - 1` is computed as `hp + (hp - 1)` via
  `Nat.two_pow_pred_add_sub_one` (overflow-free at `lv = 0` and `lv = w`). `readLeafHdrProg`
  reconstructs `(subIdx, header)` in registers (`6` memory calls, no `workTmpHdrOffOf` write) and
  is exported with `harvestLowMaskProg` and `leaf_read_unpack_spec` for read-only pre-pass leaf
  probing. `unpackLeafSpillover_framedTriple` requires strict `V < 2 ^ w`. Because
  `DynamicMatching.matching` is not monotone in sorted rank, the inner loop tracks unvisited
  matched slots against `s₀.mem` (using `readLeafSlot_congr` for `mSp > w`) and proves slot
  disjointness from injectivity of `DynamicMatching.matching` and `Finset.orderEmbOfFin`.
* **Witnesses**: Section 5 pairs an unconditional `w = 16` witness for the private unranker
  (`k = 0`, `k = n' - 1`, `remRank = 0`) and low-bit mask (`lv = 0`, `lv = w`) with a canonical
  `V = 2` witness via `Ops.exists_validRegime_three_le_depth` (yielding `h` and `3 ≤ P.depth`, with
  `LeafNode.card_dom = P.nLow P.depth ≥ 1`), checking `realizesBounded_harvestLeaves` and
  `LeafHarvestFrame.to_coreModifies` unconditionally at `stageVals = 0, 1`, and composing
  `harvestLeaves_spec` with `leafHarvest_valBits_disjoint`,
  `harvestFootprint_preserves_rootSubtree`, `harvestFootprint_preserves_pool`, and
  `harvestFootprint_preserves_pot` conditionally on `HarvestLeavesCtx`.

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
open BitPackedArray Bitstream DfsCoordSpec InnerStorageTable Layout LeafMinimap LeafSpillover Ops
open RootStorage SubtreeHarvest SubtreeRebuild SubtreeSample SubtreeSpace UpdateOps ValPerm
open Cslib.DataStructure.StateTransitionSpec (clientResult_pure clientState_pure)
open Cslib.Tactic.StrideOmega (mul_add_le_of_lt)
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

private abbrev lfRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p
private abbrev lfSt {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

/-! ## Section 1: Combinatorial Unranking via `ChooseTabRep` Binary Search -/

private def unrankTailSum {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n') (k : ℕ) : ℕ :=
  ∑ r : Fin n', if k ≤ r.val then (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val) else 0

private theorem unrankTailSum_step {U' n' k : ℕ} (S : Finset (Fin U')) (hS : S.card = n')
    (hk : k < n') : unrankTailSum S hS k =
      (U' - 1 - (S.orderEmbOfFin hS ⟨k, hk⟩).val).choose (n' - k) +
        unrankTailSum S hS (k + 1) := by
  let kf : Fin n' := ⟨k, hk⟩
  let tm (r : Fin n') := (U' - 1 - (S.orderEmbOfFin hS r).val).choose (n' - r.val)
  change (∑ r, if k ≤ r.val then tm r else 0) = tm kf + ∑ r, if k + 1 ≤ r.val then tm r else 0
  rw [← Finset.add_sum_erase Finset.univ (fun r => if k ≤ r.val then tm r else 0)
      (Finset.mem_univ kf),
    ← Finset.add_sum_erase Finset.univ (fun r => if k + 1 ≤ r.val then tm r else 0)
      (Finset.mem_univ kf),
    ite_eq_left (le_refl k), ite_eq_right (Nat.not_succ_le_self k), Nat.zero_add]
  refine congrArg (tm kf + ·) (Finset.sum_congr rfl fun r hr => ?_)
  have hne : r.val ≠ k := fun he => (Finset.mem_erase.mp hr).1 (Fin.ext he)
  by_cases hlt : k + 1 ≤ r.val
  · rw [ite_eq_left (by omega : k ≤ r.val), ite_eq_left hlt]
  · rw [ite_eq_right (by omega : ¬ k ≤ r.val), ite_eq_right hlt]

private theorem unrankTailSum_lt_choose {U' n' : ℕ} (S : Finset (Fin U')) (hS : S.card = n') :
    ∀ (d k M : ℕ), k + d = n' →
      (∀ hk : k < n', U' - 1 - (S.orderEmbOfFin hS ⟨k, hk⟩).val < M) →
      unrankTailSum S hS k < M.choose d
  | 0, k, M, hkd, _ => by
    have hz : unrankTailSum S hS k = 0 := Finset.sum_eq_zero fun r _ => ite_eq_right (by omega)
    rw [hz, Nat.choose_zero_right]
    exact Nat.zero_lt_one
  | d + 1, k, M, hkd, hM => by
    have hk : k < n' := by omega
    let mk := U' - 1 - (S.orderEmbOfFin hS ⟨k, hk⟩).val
    have htail := unrankTailSum_lt_choose S hS d (k + 1) mk (by omega) fun hk1 => by
      have hsm : (S.orderEmbOfFin hS ⟨k, hk⟩).val < (S.orderEmbOfFin hS ⟨k + 1, hk1⟩).val :=
        (S.orderEmbOfFin hS).strictMono (show (⟨k, hk⟩ : Fin n') < ⟨k + 1, hk1⟩ from
          Nat.lt_succ_self k)
      have hltU := (S.orderEmbOfFin hS ⟨k + 1, hk1⟩).isLt
      omega
    have hstep := unrankTailSum_step S hS hk
    rw [show n' - k = d + 1 by omega] at hstep
    have hpas : (mk + 1).choose (d + 1) = mk.choose d + mk.choose (d + 1) :=
      Nat.choose_succ_succ mk d
    have hle := Nat.choose_le_choose (d + 1) (show mk + 1 ≤ M from hM hk)
    dsimp only [mk] at htail hpas hle
    omega

private structure UnrankChooseArgs where
  (streamBase w chooseOff uLeaf nLeaf subBits idBits remK remRank : ℕ)
  deriving DecidableEq
private word_enc_structure encUnrankChooseArgs : UnrankChooseArgs where
  streamBase : wordWords, w : wordWords, chooseOff : wordWords, uLeaf : wordWords,
  nLeaf : wordWords, subBits : wordWords, idBits : wordWords, remK : wordWords, remRank : wordWords
private instance : WordEncoding UnrankChooseArgs := ⟨9, encUnrankChooseArgs⟩

private def unrankChooseStepProg : (UnrankChooseArgs × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((a, _), (lo, hi)) => do
    let mid := lo + ((hi - lo) >>> 1)
    let c ← readBitsAtGenProg
      ⟨a.streamBase, a.chooseOff + (mid * (a.nLeaf + 1) + a.remK) * a.subBits, a.subBits, a.w⟩
    if a.remRank < c then pure (lo, mid) else pure (mid, hi)

private def UnrankChooseStepPre (w : ℕ) :
    (UnrankChooseArgs × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((a, _), (lo, hi)), s =>
    let mid := lo + ((hi - lo) >>> 1)
    let cIdx := mid * (a.nLeaf + 1) + a.remK
    let cOff := a.chooseOff + cIdx * a.subBits
    0 < w ∧ lo ≤ hi ∧ Fits w mid ∧ Fits w (a.nLeaf + 1) ∧ Fits w cIdx ∧ Fits w cOff ∧
      BitAccessPre w ⟨a.streamBase, cOff, a.subBits, a.w⟩ s

private theorem realizesBounded_unrankChooseStep :
    RealizesBounded .exact unrankChooseStepProg encode encode
      UnrankChooseStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨⟨a, _⟩, ⟨lo, hi⟩⟩
    obtain ⟨hw, hle, hfm, hfn, hfi, hfo, hacc⟩ := h
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    first | exact hle | exact hacc | wram_omega

private def unrankChooseProg (a : UnrankChooseArgs) : Memory.Prog (ℕ × ℕ) := do
  let lh ← forRangeFoldProg unrankChooseStepProg a a.idBits (0, a.uLeaf)
  let cLo ← readBitsAtGenProg
    ⟨a.streamBase, a.chooseOff + (lh.1 * (a.nLeaf + 1) + a.remK) * a.subBits, a.subBits, a.w⟩
  pure (a.uLeaf - 1 - lh.1, a.remRank - cLo)

private def UnrankChoosePre (w : ℕ) (a : UnrankChooseArgs) (s : Memory.State) : Prop :=
  let pL := forRangeFoldProg unrankChooseStepProg a a.idBits (0, a.uLeaf)
  let lo := (lfRes s pL).1
  let cIdx := lo * (a.nLeaf + 1) + a.remK
  let cOff := a.chooseOff + cIdx * a.subBits
  0 < w ∧ forRangeFoldSafe unrankChooseStepProg UnrankChooseStepPre w a a.idBits (0, a.uLeaf) s ∧
  Fits w (a.nLeaf + 1) ∧ Fits w cIdx ∧ Fits w cOff ∧
  BitAccessPre w ⟨a.streamBase, cOff, a.subBits, a.w⟩ (lfSt s pL) ∧
  1 ≤ a.uLeaf ∧ lo ≤ a.uLeaf - 1 ∧
  lfRes (lfSt s pL) (readBitsAtGenProg ⟨a.streamBase, cOff, a.subBits, a.w⟩) ≤ a.remRank

private theorem realizesBounded_unrankChoose :
    RealizesBounded .exact unrankChooseProg encode encode UnrankChoosePre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_unrankChooseStep
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readBitsAtGenProg]
      omega)
  realize [hLoop, realizesBounded_readBitsAtGen]
  all_goals
    obtain ⟨_, hsafe, hfn, hfi, hfo, hacc, hu1, hlo, hcr⟩ := h
    dsimp only [lfRes] at hfi hfo
    first | exact hsafe | exact hacc | exact hu1 | exact hlo | exact hcr | wram_omega

private theorem unrankChoose_entry_pre {w totalBits m : ℕ} {a : UnrankChooseArgs}
    {s : Memory.State} (hw_eq : a.w = w) (hsb_pos : 1 ≤ a.subBits) (hsb_w : a.subBits ≤ w)
    (hbd : a.chooseOff + (a.uLeaf + 1) * (a.nLeaf + 1) * a.subBits ≤ totalBits)
    (hfit : Fits w totalBits) (hfr : a.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hm : m ≤ a.uLeaf) (hrk : a.remK ≤ a.nLeaf) :
    let cIdx := m * (a.nLeaf + 1) + a.remK
    let cOff := a.chooseOff + cIdx * a.subBits
    Fits w m ∧ Fits w (a.nLeaf + 1) ∧ Fits w cIdx ∧ Fits w cOff ∧ cOff < totalBits ∧
      BitAccessPre w ⟨a.streamBase, cOff, a.subBits, a.w⟩ s ∧
      Memory.FramedTriple w s (readBitsAtGenProg ⟨a.streamBase, cOff, a.subBits, a.w⟩) 2 ∅
        (fun r t => r = readBitsAt a.streamBase cOff a.subBits w s.mem ∧ t = s) := by
  intro cIdx cOff
  have h1 := mul_add_le_of_lt (s := a.nLeaf + 1) (by omega : m < a.uLeaf + 1)
  have h2 := mul_add_le_of_lt (s := a.subBits) (by omega : cIdx < (a.uLeaf + 1) * (a.nLeaf + 1))
  have hc : cIdx ≤ cIdx * a.subBits := Nat.le_mul_of_pos_right _ hsb_pos
  have hml : m ≤ m * (a.nLeaf + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hnl : a.nLeaf + 1 ≤ (a.uLeaf + 1) * (a.nLeaf + 1) * a.subBits :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ hsb_pos)
  have hlt : cOff < totalBits := by omega
  exact ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega, hlt,
    ⟨totalBits, hw_eq, by omega, hsb_w, hlt, hfr⟩,
    readBitsAtGenProg_framedTriple (totalBits := totalBits) hw_eq (by omega) hlt hfr⟩

private theorem unrankChoose_spec {w totalBits k : ℕ} {a : UnrankChooseArgs} {s : Memory.State}
    {S : Finset (Fin a.uLeaf)} (hS : S.card = a.nLeaf) (hk : k < a.nLeaf)
    (hw_eq : a.w = w) (hu_eq : a.uLeaf = 2 ^ a.idBits) (hremK : a.remK = a.nLeaf - k)
    (hremR : a.remRank = unrankTailSum S hS k) (hsb_pos : 1 ≤ a.subBits) (hsb_w : a.subBits ≤ w)
    (hbd : a.chooseOff + (a.uLeaf + 1) * (a.nLeaf + 1) * a.subBits ≤ totalBits)
    (hfit : Fits w totalBits) (hfr : a.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hch : ∀ m ≤ a.uLeaf, ∀ j ≤ a.nLeaf, readBitsAt a.streamBase
      (a.chooseOff + (m * (a.nLeaf + 1) + j) * a.subBits) a.subBits w s.mem = m.choose j) :
    UnrankChoosePre w a s ∧ Memory.FramedTriple w s (unrankChooseProg a) (2 * a.idBits + 2) ∅
      fun r t => r = ((S.orderEmbOfFin hS ⟨k, hk⟩).val, unrankTailSum S hS (k + 1)) ∧ t = s := by
  let uk := (S.orderEmbOfFin hS ⟨k, hk⟩).val
  have huk_lt : uk < a.uLeaf := (S.orderEmbOfFin hS ⟨k, hk⟩).isLt
  let mk := a.uLeaf - 1 - uk
  have hw_pos : 0 < w := lt_of_lt_of_le hsb_pos hsb_w
  have hstep : a.remRank = mk.choose a.remK + unrankTailSum S hS (k + 1) := by
    rw [hremR, hremK]
    exact unrankTailSum_step S hS hk
  have hmk_hi : a.remRank < (mk + 1).choose a.remK := by
    rw [hremR, hremK]
    exact unrankTailSum_lt_choose S hS (a.nLeaf - k) k (mk + 1)
      (Nat.add_sub_of_le hk.le) fun _ => Nat.lt_succ_self _
  have h0_le : (0 : ℕ).choose a.remK ≤ a.remRank :=
    (Nat.choose_eq_zero_of_lt (by omega : 0 < a.remK)).trans_le (Nat.zero_le _)
  obtain ⟨hsafe, hloop_ft⟩ := forRangeFoldProg_framed (body := unrankChooseStepProg) (c := 2)
    (S := ∅) (bodySafe := UnrankChooseStepPre) (env := a) (n := a.idBits) (init := (0, a.uLeaf))
    (s := s) (Q := fun lh s' => lh = (mk, mk + 1) ∧ s' = s)
    (fun t lh s' => s' = s ∧ lh.1 ≤ lh.2 ∧ lh.2 ≤ a.uLeaf ∧ lh.2 - lh.1 = 2 ^ (a.idBits - t) ∧
      lh.1.choose a.remK ≤ a.remRank ∧ a.remRank < lh.2.choose a.remK)
    ⟨rfl, Nat.zero_le _, le_rfl, by rw [Nat.sub_zero, Nat.sub_zero, hu_eq], h0_le,
      hmk_hi.trans_le (Nat.choose_le_choose a.remK (by omega))⟩
    (fun t ht ⟨lo, hi⟩ s' ⟨hs', hle, hhi, hdiff, hcl, hcr⟩ _ => by
      subst s'
      dsimp only at hle hhi hdiff hcl hcr
      have hpow : 2 ^ (a.idBits - t) = 2 ^ (a.idBits - (t + 1)) * 2 := by
        rw [← Nat.pow_succ, show (a.idBits - (t + 1)).succ = a.idBits - t by omega]
      have hhalf : (hi - lo) >>> 1 = 2 ^ (a.idBits - (t + 1)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, hdiff, hpow, Nat.mul_div_cancel _ Nat.two_pos]
      obtain ⟨hfm, hfn, hfi, hfo, _, hacc, hrd⟩ := unrankChoose_entry_pre
        (m := lo + ((hi - lo) >>> 1)) hw_eq hsb_pos hsb_w hbd hfit hfr (by omega) (by omega)
      refine ⟨⟨hw_pos, hle, hfm, hfn, hfi, hfo, hacc⟩,
        hrd.call_eq (c₂ := 0) (Set.empty_subset ∅) ?_⟩
      rw [hch (lo + ((hi - lo) >>> 1)) (by omega) a.remK (by omega)]
      refine .ite (fun hc => .pure ?_) (fun hc => .pure ?_)
      · dsimp only
        exact ⟨rfl, by omega, by omega, by omega, hcl, hc⟩
      · dsimp only
        exact ⟨rfl, by omega, hhi, by omega, by omega, hcr⟩)
    (fun lh s' ⟨hs', hle, _, hdiff, hcl, hcr⟩ _ => by
      rw [Nat.sub_self, pow_zero] at hdiff
      have hlo : lh.1 = mk := (Nat.lt_trichotomy lh.1 mk).elim
        (fun h1 => absurd ((Nat.choose_le_choose a.remK (by omega : lh.2 ≤ mk)).trans (by omega))
          (Nat.not_le_of_lt hcr))
        (fun h1 => h1.elim id fun h2 =>
          absurd (hmk_hi.trans_le (Nat.choose_le_choose a.remK h2)) (Nat.not_lt_of_ge hcl))
      exact ⟨Prod.ext hlo (by omega), hs'⟩)
  obtain ⟨_, _, hr_l, hs_l, hloop_eq, _, rfl, rfl⟩ := hloop_ft.exists_eq
  obtain ⟨_, hfn, hfi, hfo, hlt, _, hrd⟩ :=
    unrankChoose_entry_pre (m := mk) hw_eq hsb_pos hsb_w hbd hfit hfr (by omega) (by omega)
  have hcmk := hch mk (by omega) a.remK (by omega)
  refine ⟨⟨hw_pos, hsafe, ?_⟩, ?_⟩
  · dsimp only [lfRes, lfSt]
    rw [hr_l, hs_l, clientResult_readBitsAtGenProg, hw_eq, hcmk]
    exact ⟨hfn, hfi, hfo, ⟨totalBits, rfl, hw_pos, hsb_w, hlt, hfr⟩, by omega, by omega, by omega⟩
  · refine hloop_eq.call_eq (c₂ := 2) (Set.empty_subset _) ?_
    refine hrd.call_eq (c₂ := 0) (Set.empty_subset _) ?_
    rw [hcmk]
    exact .pure ⟨Prod.ext (show a.uLeaf - 1 - mk = uk by omega)
      (show a.remRank - mk.choose a.remK = unrankTailSum S hS (k + 1) by omega), rfl⟩

/-! ## Section 2: Low-Bit Mask, Register-Only Leaf Header, and Optional Staging -/

/-- Compute the `lv`-bit mask `2 ^ lv - 1` without overflow at `lv = 0` or `lv = w`. -/
def harvestLowMaskProg (lv : ℕ) : Memory.Prog ℕ :=
  if lv = 0 then pure 0 else do
    let hp := 1 <<< (lv - 1)
    pure (hp + (hp - 1))

/-- `harvestLowMaskProg lv` reduces to `pure (2 ^ lv - 1)` for every `lv`. -/
theorem harvestLowMaskProg_eq_pure (lv : ℕ) :
    harvestLowMaskProg lv = pure (2 ^ lv - 1) := by
  dsimp only [harvestLowMaskProg]
  by_cases h0 : lv = 0
  · subst h0
    rfl
  · rw [ite_eq_right h0, Nat.two_pow_pred_add_sub_one (Nat.pos_of_ne_zero h0)]

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `harvestLowMaskProg`. -/
theorem realizesBounded_harvestLowMask :
    RealizesBounded .exact harvestLowMaskProg encode encode
      (fun w lv _ => 0 < w ∧ lv ≤ w) (fun _ _ => 0) := by
  realize
  all_goals obtain ⟨hw, hlv⟩ := h
  all_goals first
    | omega
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | fits

/-- Reconstruct `(subIdx, header)` for leaf `u` in registers (`6` memory calls, no writes). -/
def readLeafHdrProg : LeafStageEnv × ℕ → Memory.Prog (ℕ × ℕ)
  | (ls, u) => do
    let subOff ← leafSubBitOffGenProg (ls, u)
    let subIdx ← readBitsAtGenProg ⟨ls.mm.streamBase, subOff, ls.subBits, ls.mm.w⟩
    let spillIdx ← readBitsAtGenProg ⟨ls.mm.streamBase,
      ls.leafSpillHdrBaseOff + u * ls.leafSpillHdrBits, ls.leafSpillHdrBits, ls.mm.w⟩
    let kPowN ← readBitsAtGenProg ⟨ls.mm.streamBase,
      ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits, ls.mm.hdrBits, ls.mm.w⟩
    pure (subIdx, spillIdx + kPowN * subIdx)

/-- Non-exposed safety domain for `readLeafHdrProg`, discharged by `readLeafHdr_canonical_spec`. -/
def ReadLeafHdrPre (w : ℕ) : LeafStageEnv × ℕ → Memory.State → Prop
  | (ls, u), s =>
    let pO := leafSubBitOffGenProg (ls, u)
    let pS := readBitsAtGenProg ⟨ls.mm.streamBase, lfRes s pO, ls.subBits, ls.mm.w⟩
    let s₂ := lfSt (lfSt s pO) pS
    let spOff := ls.leafSpillHdrBaseOff + u * ls.leafSpillHdrBits
    let pP := readBitsAtGenProg ⟨ls.mm.streamBase, spOff, ls.leafSpillHdrBits, ls.mm.w⟩
    let pkOff := ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits
    let pK := readBitsAtGenProg ⟨ls.mm.streamBase, pkOff, ls.mm.hdrBits, ls.mm.w⟩
    LeafSubBitOffPre w (ls, u) s ∧
    BitAccessPre w ⟨ls.mm.streamBase, lfRes s pO, ls.subBits, ls.mm.w⟩ (lfSt s pO) ∧
    Fits w spOff ∧ BitAccessPre w ⟨ls.mm.streamBase, spOff, ls.leafSpillHdrBits, ls.mm.w⟩ s₂ ∧
    Fits w pkOff ∧ BitAccessPre w ⟨ls.mm.streamBase, pkOff, ls.mm.hdrBits, ls.mm.w⟩ (lfSt s₂ pP) ∧
    Fits w (lfRes s₂ pP + lfRes (lfSt s₂ pP) pK * lfRes (lfSt s pO) pS)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `readLeafHdrProg`. -/
theorem realizesBounded_readLeafHdr :
    RealizesBounded .exact readLeafHdrProg encode encode ReadLeafHdrPre (fun _ _ => 0) := by
  realize [realizesBounded_leafSubBitOffGen, realizesBounded_readBitsAtGen]
  all_goals
    rcases d with ⟨ls, u⟩
    obtain ⟨hl, hs, hsp, hp, hpk, hk, hhf⟩ := h
    dsimp only [lfRes, lfSt] at hhf
    first | exact hl | exact hs | exact hp | exact hk | wram_omega

private def maybeStageLowValProg : (ℕ × BitAccess) × (ℕ × ℕ) → Memory.Prog Unit
  | ((sv, a), vm) => if sv = 0 then pure () else stageLowValBitsProg (a, vm)

private theorem realizesBounded_maybeStageLowVal :
    RealizesBounded .exact maybeStageLowValProg encode encode
      (fun w ((sv, a), _) s => sv ≠ 0 → BitAccessPre w a s) (fun _ _ => 0) := by
  realize [realizesBounded_stageLowValBits]
  rcases d with ⟨⟨sv, a⟩, vm⟩
  dsimp only at h ⊢
  exact fun _ => h (by assumption)

section LeafHelpers
variable {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}

private abbrev leafModSet (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base stageVals : ℕ) : Set ℕ :=
  if stageVals = 0 then queryModSet h w base else subtreeStepModSet h w base
private abbrev leafSlotPos (h : ValidRegime U V n R p_min q_min p_max q_max) (u b : ℕ) : ℕ :=
  let P := canonicalSchedule h
  leafSlotsBaseOffOf h + (u * leafN P + b) * Spillover.memBits (leafX P) (leafN P)

/-- Canonical read-only specification (`cost ≤ 6`, frame `∅`) for `readLeafHdrProg`. -/
theorem readLeafHdr_canonical_spec {w base : ℕ} {s : Memory.State}
    {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s.mem)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (enc : Minimap.FixedEncoded (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))
      (leafX (canonicalSchedule h)))
    (hsub_eq : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val)
      (canonicalTreeLayout h w base).leafStageEnv.subBits w s.mem =
      enc.header.val / (canonicalTreeLayout h w base).mm.spillRadix ^
        (canonicalTreeLayout h w base).mm.nLeaf)
    (hsp_eq : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSpillHdrBitOff (canonicalTreeLayout h w base).leafStageEnv u.val)
      (canonicalTreeLayout h w base).leafStageEnv.leafSpillHdrBits w s.mem =
      enc.header.val % (canonicalTreeLayout h w base).mm.spillRadix ^
        (canonicalTreeLayout h w base).mm.nLeaf) :
    let tl := canonicalTreeLayout h w base
    ReadLeafHdrPre w (tl.leafStageEnv, u.val) s ∧
    Memory.FramedTriple w s (readLeafHdrProg (tl.leafStageEnv, u.val)) 6 ∅ fun r t =>
      r = (enc.header.val / tl.mm.spillRadix ^ tl.mm.nLeaf, enc.header.val) ∧ t = s := by
  intro tl
  let ls := tl.leafStageEnv
  have pf := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr
  obtain ⟨hsp_w, hsub_e, hsp_e, htab_e, hl_p⟩ := canonical_leaf_stage_bounds (base := base) h hU s u
  have hsb_w := (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w
  have hsub_lt := (Nat.le_add_right _ _).trans_lt hsub_e
  have hsp_lt := (Nat.le_add_right _ _).trans_lt hsp_e
  have hpk_lt := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_e
  have hpk_eq : readBitsAt tl.mm.streamBase (ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits)
      ls.mm.hdrBits w s.mem = tl.mm.spillRadix ^ tl.mm.nLeaf := hmm.powK_eq tl.mm.nLeaf le_rfl
  have hhdr_eq : readBitsAt tl.mm.streamBase (leafSpillHdrBitOff ls u.val) ls.leafSpillHdrBits w
        s.mem + readBitsAt tl.mm.streamBase (ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits)
        ls.mm.hdrBits w s.mem * readBitsAt tl.mm.streamBase (leafSubBitOff ls u.val) ls.subBits w
        s.mem = enc.header.val := by rw [hsp_eq, hpk_eq, hsub_eq, Nat.mod_add_div]
  have hhdr_fit : Fits w enc.header.val := (enc.header.isLt.trans_le hmm.hdrUniv_le_pow).trans_le
    (Nat.pow_le_pow_right Nat.two_pos hmm.hdrBits_le_w)
  refine ⟨⟨hl_p, ?_⟩, ?_⟩
  · dsimp only [lfRes, lfSt]
    simp only [leafSubBitOffGenProg_eq_pure, clientResult_pure, clientState_pure,
      clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg]
    exact ⟨⟨_, rfl, pf.w_pos, hsb_w, hsub_lt, hfr_f⟩, hsp_lt.trans pf.fit_fbo,
      ⟨_, rfl, pf.w_pos, hsp_w, hsp_lt, hfr_f⟩, hpk_lt.trans pf.fit_fbo,
      ⟨_, rfl, pf.w_pos, hmm.hdrBits_le_w, hpk_lt, hfr_f⟩, lt_of_eq_of_lt hhdr_eq hhdr_fit⟩
  · dsimp only [readLeafHdrProg]
    rw [leafSubBitOffGenProg_eq_pure, pure_bind]
    refine (readBitsAtGenProg_framedTriple (w := w) (a := ⟨ls.mm.streamBase, leafSubBitOff ls u.val,
      ls.subBits, ls.mm.w⟩) rfl pf.w_pos hsub_lt hfr_f).call_eq (c₂ := 4) (Set.empty_subset _) ?_
    refine (readBitsAtGenProg_framedTriple (w := w) (a := ⟨ls.mm.streamBase,
      leafSpillHdrBitOff ls u.val, ls.leafSpillHdrBits, ls.mm.w⟩)
      rfl pf.w_pos hsp_lt hfr_f).call_eq (c₂ := 2) (Set.empty_subset _) ?_
    refine (readBitsAtGenProg_framedTriple (w := w) (a := ⟨ls.mm.streamBase,
      ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits, ls.mm.hdrBits, ls.mm.w⟩)
      rfl pf.w_pos hpk_lt hfr_f).call_eq (c₂ := 0) (Set.empty_subset _) ?_
    exact .pure ⟨Prod.ext hsub_eq hhdr_eq, rfl⟩

private theorem maybeStageLowVal_canonical_spec {w base leafIdx bU stageVals : ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (hleaf : leafIdx < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hbU : bU < leafN (canonicalSchedule h)) (val : ℕ) :
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let sOff := leafSlotPos h leafIdx bU
    let lv := valLowBitsOf h
    (stageVals ≠ 0 → BitAccessPre w ⟨sb, sOff, lv, w⟩ s) ∧
    Memory.FramedTriple w s
      (maybeStageLowValProg ((stageVals, ⟨sb, sOff, lv, w⟩), (val, 2 ^ lv - 1)))
      (if stageVals = 0 then 0 else 4) (leafModSet h w base stageVals)
      (fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        SeedsAndDescReady h w base seeds t.mem ∧
        (stageVals ≠ 0 → readBitsAt sb sOff lv w t.mem = val % 2 ^ lv) ∧
        ∀ o wd, (stageVals = 0 ∨ o + wd ≤ sOff ∨ sOff + lv ≤ o) →
          readBitsAt sb o wd w t.mem = readBitsAt sb o wd w s.mem) := by
  intro sb sOff lv
  dsimp only [maybeStageLowValProg, leafModSet]
  by_cases hsv : stageVals = 0
  · rw [ite_eq_left hsv, ite_eq_left hsv, ite_eq_left hsv]
    exact ⟨fun hn => absurd hsv hn,
      .pure ⟨rfl, hwf, hsd, fun hn => absurd hsv hn, fun _ _ _ => rfl⟩⟩
  · rw [ite_eq_right hsv, ite_eq_right hsv, ite_eq_right hsv]
    obtain ⟨hpre, hft⟩ := stageLowValBits_canonical_spec hV hfr hwf hleaf hbU val
    have r := canonical_region_order h
    have halt : altSeedRegionOffOf (canonicalSchedule h) ≤ sOff :=
      (canonical_harvestItemBounds h w base).alt_le_wth.trans
        (((Nat.le_add_right _ _).trans r.wth_fbo.le).trans
          (r.fbo_pay.trans (r.pay_sl.trans (Nat.le_add_right _ _))))
    exact ⟨fun _ => hpre, hft.weaken Set.subset_union_right fun _ _ hp hmod =>
      ⟨hp.frontier_eq, hp.wf, ready_of_scratch_stream_mod hsd
        ((Nat.le_add_right _ _).trans ((canonical_streamBase_add_eq h).trans_le hfr))
        (hmod.mono Set.subset_union_right)
        (fun o wd hu => hp.outside_eq o wd (Or.inl (hu.trans halt))),
        fun _ => hp.read_eq, fun o wd hd => hp.outside_eq o wd
          (hd.elim (fun h0 => absurd h0 hsv) id)⟩⟩

/-! ## Section 3: `LeafHarvestFrame` and `CoreRegion` Lifting -/

/-- Bitstream-slice agreement outside `[itemSlotBitOff buf e₀, itemSlotBitOff buf e₁)` and, when
`stageVals ≠ 0`, outside the contiguous leaf spillover-slot range of subtree `(ℓ₀, u₀)`. -/
@[expose] def LeafHarvestFrame (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₀ stageVals e₀ e₁ : ℕ) (mem₀ mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let buf := canonicalItemBuf h w base
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀ P.depth * stride
  ∀ off wd, (off + wd ≤ itemSlotBitOff buf e₀ ∨ itemSlotBitOff buf e₁ ≤ off) →
    (stageVals = 0 ∨ off + wd ≤ loL ∨ loL + subtreeCount P ℓ₀ P.depth * stride ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀

/-- Lift `LeafHarvestFrame` and its mode-indexed `Memory.Modifies` bound into
`ModifiesStore (harvestFootprint valBits)` on `coreLayout`. -/
theorem LeafHarvestFrame.to_coreModifies {w fr base ℓ₀ u₀ stageVals e₀ e₁ : ℕ}
    {s₀ s' : Memory.State} (hwin : LeafHarvestFrame h w base ℓ₀ u₀ stageVals e₀ e₁ s₀.mem s'.mem)
    (hmod : Memory.Modifies
      (if stageVals = 0 then queryModSet h w base else subtreeStepModSet h w base) s₀ s')
    (hfr : fr ≤ s₀.frontier) (he₁ : e₁ ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hsub : stageVals ≠ 0 →
      ℓ₀ ≤ (canonicalSchedule h).depth ∧ u₀ < (canonicalSchedule h).numNodes ℓ₀) :
    let P := canonicalSchedule h
    let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
    let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀ P.depth * stride
    let hiL := loL + subtreeCount P ℓ₀ P.depth * stride
    let vp := (rootPoolEnv (canonicalTreeLayout h w base).fe).valPoolBitOff
    ModifiesStore (harvestFootprint (if stageVals = 0 then ∅ else Set.Ico (loL - vp) (hiL - vp)))
      ((coreLayout h w base).get (ofMemStore w fr s₀.mem))
      ((coreLayout h w base).get (ofMemStore w fr s'.mem)) := by
  intro P stride loL hiL vp
  by_cases hsv : stageVals = 0
  · rw [ite_eq_left hsv] at hmod ⊢
    exact ItemWindowFrame.to_coreModifies (fun o wd hd => hwin o wd hd (Or.inl hsv)) hmod hfr he₁
  · rw [ite_eq_right hsv] at hmod ⊢
    obtain ⟨hℓ₀, hu₀⟩ := hsub hsv
    obtain ⟨hvp_p, hp_sl, _⟩ := valStore_subregion_le h
    have hlo_ge : vp ≤ loL := hvp_p.trans (hp_sl.trans (Nat.le_add_right _ _))
    have hmul := Nat.mul_le_mul_right stride
      (subtreeBase_add_count_le P (j := P.depth) hℓ₀ ⟨u₀, hu₀⟩)
    simp only [Nat.add_mul] at hmul
    have hlt_tb : leafSlotsBaseOffOf h + P.numNodes P.depth * stride < layoutTotalBits h :=
      (canonical_prePassWorkOrder h).leafSlots_lt_tb
    refine coreModifies_of_scratch_stream_bits h (harvestFootprint (Set.Ico (loL - vp) (hiL - vp)))
      (fun _ => trivial) hmod hfr fun o _ hout => hwin o 1
        (hout .items (Nat.le_add_right _ _)
          ((canonical_harvestItemBounds h w base).slot_le_bucket he₁) fun _ _ _ => trivial)
        (Or.inr (hout .valStore hlo_ge (by omega : hiL ≤ layoutTotalBits h - 1) fun j h1 h2 => ?_))
    change loL ≤ vp + j at h1
    change vp + j < hiL at h2
    exact ⟨by omega, by omega⟩

/-- The `.valStore` slice of `LeafHarvestFrame.to_coreModifies` is disjoint from `rootPoolValSpan h`
and from every node `(j, v)`'s `.payload` span (`2 ≤ j ≤ depth`) when `stageVals = 0`,
`j < P.depth`, or `¬ P.InSubtree ℓ₀ u₀ j v`. -/
theorem leafHarvest_valBits_disjoint (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w base ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (stageVals : ℕ) :
    let P := canonicalSchedule h
    let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
    let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀.val P.depth * stride
    let hiL := loL + subtreeCount P ℓ₀ P.depth * stride
    let vp := (rootPoolEnv (canonicalTreeLayout h w base).fe).valPoolBitOff
    let valBits : Set ℕ := if stageVals = 0 then ∅ else Set.Ico (loL - vp) (hiL - vp)
    Disjoint (rootPoolValSpan h).bits valBits ∧
      ∀ {seedPort : CoreRegion} (j : ℕ), 2 ≤ j → j ≤ P.depth → ∀ (v : Fin (P.numNodes j)),
        (stageVals = 0 ∨ j < P.depth ∨ ¬ P.InSubtree ℓ₀ u₀ j v) →
          Disjoint (nodeSpanWith h seedPort j v.val .payload).bits valBits := by
  intro P stride loL hiL vp valBits
  dsimp only [valBits]
  by_cases hsv : stageVals = 0
  · rw [ite_eq_left hsv]
    exact ⟨Set.disjoint_empty _, fun _ _ _ _ _ => Set.disjoint_empty _⟩
  · rw [ite_eq_right hsv]
    have hvp : vp + P.rootValPoolCap * Nat.clog 2 P.valBound = payloadBaseOffOf h :=
      rootPoolVal_add_eq h
    have hp_sl := (canonical_region_order h).pay_sl
    refine ⟨Set.disjoint_left.mpr fun x hx1 hx2 => ?_,
      fun j h2j hjd v hok => Set.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
    · simp only [BitSpan.bits, rootPoolValSpan, Set.mem_Ico] at hx1 hx2
      dsimp only [loL, P] at hx2 hvp
      omega
    · simp only [BitSpan.bits, nodeSpanWith, Set.mem_Ico] at hx1 hx2
      by_cases hlt : j < P.depth
      · have hhi := (innerPayload_bounds_canonical h 0 0 j h2j hlt v).2
        rw [ite_eq_left hlt] at hx1
        dsimp only [nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P, loL] at hhi hvp hx1 hx2
        omega
      · obtain rfl : j = P.depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hlt)
        have hnot : ¬ P.InSubtree ℓ₀ u₀ P.depth v :=
          hok.elim (fun h0 => absurd h0 hsv) fun h' => h'.elim (fun h1 => absurd h1 hlt) id
        rw [inSubtree_iff_range] at hnot
        have hℓP : ℓ₀ ≤ P.depth := hℓ₀
        have hsep : v.val * stride + stride ≤ subtreeBase P ℓ₀ u₀.val P.depth * stride ∨
            (subtreeBase P ℓ₀ u₀.val P.depth + subtreeCount P ℓ₀ P.depth) * stride ≤
              v.val * stride :=
          (Nat.lt_or_ge v.val _).imp mul_add_le_of_lt fun _ => Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hsep
        rw [ite_eq_right (Nat.lt_irrefl _)] at hx1
        dsimp only [leafSlotsBaseOffOf, loL, hiL, stride, P] at hvp hx1 hx2 hsep
        omega
end LeafHelpers

/-! ## Section 4: Leaf-Level Harvest (`harvestLeavesGenProg`) -/

/-- `52`-word argument record for `harvestLeavesGenProg` (`LeafStageEnv` [22] + `LeafSpillParams`
[5] + `EmitCoordEnv` [17] + 8 scalars). -/
structure HarvestLeafArgs where
  /-- Leaf-header staging and minimap environment (`tl.leafStageEnv`). -/
  ls : LeafStageEnv
  /-- `5`-word leaf spillover parameters for unpacking two-word slots (`tl.sp`). -/
  sp : LeafSpillParams
  /-- Emitter environment targeting `(ℓ₀, u₀.val)`. -/
  emit : EmitCoordEnv
  /-- Base bit offset of the persistent Pascal table (`chooseTabOffOf P`). -/
  chooseOff : ℕ
  /-- Leaf ID bit width `P.idBits P.depth` (binary-search step count). -/
  idBitsDepth : ℕ
  /-- Slot-code shift width `P.idBits ℓ₀ / 4`. -/
  qB : ℕ
  /-- Operation mode (`2` skips the key matching `(delLeaf, delId)`). -/
  opMode : ℕ
  /-- Leaf node index of the deletion target when `opMode = 2`. -/
  delLeaf : ℕ
  /-- Leaf-level ID of the deletion target when `opMode = 2`. -/
  delId : ℕ
  /-- Staging flag (`0` = read-only scan, nonzero = stage low `valLowBits` into leaf slots). -/
  stageVals : ℕ
  /-- Initial item-buffer write cursor (`acc₀.length`). -/
  emit0 : ℕ
  deriving DecidableEq

/-- Faithful `52`-word register encoding of `HarvestLeafArgs`. -/
word_enc_structure encHarvestLeafArgs : HarvestLeafArgs where
  ls : encLeafStageEnv, sp : encLeafSpillParams, emit : encEmitCoordEnv, chooseOff : wordWords,
  idBitsDepth : wordWords, qB : wordWords, opMode : wordWords, delLeaf : wordWords,
  delId : wordWords, stageVals : wordWords, emit0 : wordWords
instance : WordEncoding HarvestLeafArgs := ⟨52, encHarvestLeafArgs⟩

/-- Memory-operation cost bound for harvesting all leaves of subtree `(ℓ₀, u₀)`, including the
`2 * P.idBits P.depth` per-element `ChooseTabRep` unrank term (`O((depth + idBits depth) *
nFloor ℓ₀)` plus `stepUpEmitCost` per leaf element, charged against `(nFloor ℓ₀) ^ 2`
post-initialization; `InitTree` `opMode = 0` skips it). -/
@[expose] def harvestLeavesCost (P : TreeSchedule) (ℓ₀ stageVals : ℕ) : ℕ :=
  96 + (6 + (2 * P.idBits P.depth + (if stageVals = 0 then 12 else 16) +
    stepUpEmitCost P ℓ₀ P.depth) * leafN P) * subtreeCount P ℓ₀ P.depth

private structure LeafElemEnv where
  args : HarvestLeafArgs
  (maskLv leafIdx relNode hdr : ℕ)
  deriving DecidableEq
private word_enc_structure encLeafElemEnv : LeafElemEnv where
  args : encHarvestLeafArgs, maskLv : wordWords, leafIdx : wordWords, relNode : wordWords,
  hdr : wordWords
private instance : WordEncoding LeafElemEnv := ⟨56, encLeafElemEnv⟩

private def harvestLeafElemStepProg : (LeafElemEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((e, k), (remRank, emitIdx)) => do
    let ur ← unrankChooseProg ⟨e.args.ls.mm.streamBase, e.args.ls.mm.w, e.args.chooseOff,
      e.args.ls.mm.uLeaf, e.args.ls.mm.nLeaf, e.args.ls.subBits, e.args.idBitsDepth,
      e.args.ls.mm.nLeaf - k, remRank⟩
    let isDel ← checkDelMatchProg ⟨e.args.opMode, e.leafIdx, e.args.delLeaf, ur.1, e.args.delId⟩
    if isDel = 1 then pure (ur.2, emitIdx)
    else do
      let lkp ← minimapLookupHeaderGenProg (e.args.ls.mm, (e.hdr, ur.1))
      let sOff := e.args.ls.leafSlotsBaseOff +
        (e.leafIdx * e.args.ls.mm.nLeaf + lkp.slot) * e.args.sp.memBits
      let ml ← readLeafSlotGenProg
        ⟨e.args.ls.mm.streamBase, sOff, e.args.sp.memBits, e.args.ls.mm.w⟩
      let qv ← unpackLeafSpilloverGenProg (e.args.sp, ⟨lkp.spill, ml.1, ml.2⟩)
      maybeStageLowValProg ((e.args.stageVals,
        ⟨e.args.ls.mm.streamBase, sOff, e.args.emit.valLowBits, e.args.ls.mm.w⟩), (qv.2, e.maskLv))
      let e' ← stepUpAndEmitGenProg ⟨e.args.emit, e.args.qB, e.args.ls.depth, e.leafIdx, e.relNode,
        lkp.slot, ur.1, qv.1, qv.2, emitIdx⟩
      pure (ur.2, e')

private def HarvestLeafElemEmitPre (w : ℕ) (e : LeafElemEnv) (idV emitIdx : ℕ)
    (s : Memory.State) : Prop :=
  let pLk := minimapLookupHeaderGenProg (e.args.ls.mm, (e.hdr, idV))
  let lkp := lfRes s pLk
  let lin := e.leafIdx * e.args.ls.mm.nLeaf + lkp.slot
  let sOff := e.args.ls.leafSlotsBaseOff + lin * e.args.sp.memBits
  let pSl := readLeafSlotGenProg ⟨e.args.ls.mm.streamBase, sOff, e.args.sp.memBits, e.args.ls.mm.w⟩
  let ml := lfRes (lfSt s pLk) pSl
  let s₂ := lfSt (lfSt s pLk) pSl
  let pUn := unpackLeafSpilloverGenProg (e.args.sp, ⟨lkp.spill, ml.1, ml.2⟩)
  let qv := lfRes s₂ pUn
  let stA : BitAccess := ⟨e.args.ls.mm.streamBase, sOff, e.args.emit.valLowBits, e.args.ls.mm.w⟩
  let pSt := maybeStageLowValProg ((e.args.stageVals, stA), (qv.2, e.maskLv))
  MinimapLookupHeaderPre w (e.args.ls.mm, (e.hdr, idV)) s ∧ Fits w lin ∧ Fits w sOff ∧
  LeafSlotPre w ⟨e.args.ls.mm.streamBase, sOff, e.args.sp.memBits, e.args.ls.mm.w⟩ (lfSt s pLk) ∧
  UnpackLeafSpilloverPre w (e.args.sp, ⟨lkp.spill, ml.1, ml.2⟩) s₂ ∧
  (e.args.stageVals ≠ 0 → BitAccessPre w stA (lfSt s₂ pUn)) ∧
  StepUpEmitPre w ⟨e.args.emit, e.args.qB, e.args.ls.depth, e.leafIdx, e.relNode, lkp.slot,
    idV, qv.1, qv.2, emitIdx⟩ (lfSt (lfSt s₂ pUn) pSt)

private def HarvestLeafElemStepPre (w : ℕ) : (LeafElemEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((e, k), (remRank, emitIdx)), s =>
    let ua : UnrankChooseArgs := ⟨e.args.ls.mm.streamBase, e.args.ls.mm.w, e.args.chooseOff,
      e.args.ls.mm.uLeaf, e.args.ls.mm.nLeaf, e.args.ls.subBits, e.args.idBitsDepth,
      e.args.ls.mm.nLeaf - k, remRank⟩
    let pU := unrankChooseProg ua
    let pD := checkDelMatchProg
      ⟨e.args.opMode, e.leafIdx, e.args.delLeaf, (lfRes s pU).1, e.args.delId⟩
    2 ≤ w ∧ k ≤ e.args.ls.mm.nLeaf ∧ UnrankChoosePre w ua s ∧
    (lfRes (lfSt s pU) pD ≠ 1 →
      HarvestLeafElemEmitPre w e (lfRes s pU).1 emitIdx (lfSt (lfSt s pU) pD))

private theorem realizesBounded_harvestLeafElemStep :
    RealizesBounded .exact harvestLeafElemStepProg encode encode
      HarvestLeafElemStepPre (fun _ _ => 0) := by
  realize [realizesBounded_unrankChoose, realizesBounded_checkDelMatch,
    realizesBounded_minimapLookupHeaderGen, realizesBounded_readLeafSlotGen,
    realizesBounded_unpackLeafSpilloverGen, realizesBounded_maybeStageLowVal,
    realizesBounded_stepUpAndEmit]
  all_goals
    rcases d with ⟨⟨e, k⟩, ⟨remRank, emitIdx⟩⟩
    obtain ⟨hw2, hkn, hur, hrest⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first
    | exact hw2 | exact hkn | exact hur | wram_omega
    | (obtain ⟨hlk, hfl, hfs, hsl, hun, hst, hem⟩ := hrest (by assumption)
       dsimp only [lfRes, lfSt] at hfl hfs
       first | exact hlk | exact hsl | exact hun | exact hst | exact hem | wram_omega)

private structure LeafNodeEnv where
  args : HarvestLeafArgs
  (maskLv baseU : ℕ)
  deriving DecidableEq
private word_enc_structure encLeafNodeEnv : LeafNodeEnv where
  args : encHarvestLeafArgs, maskLv : wordWords, baseU : wordWords
private instance : WordEncoding LeafNodeEnv := ⟨54, encLeafNodeEnv⟩

private def harvestLeafNodeStepProg : (LeafNodeEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, rel), emitIdx) => do
    let u := e.baseU + rel
    let sh ← readLeafHdrProg (e.args.ls, u)
    let out ← forRangeFoldProg harvestLeafElemStepProg
      ⟨e.args, e.maskLv, u, rel, sh.2⟩ e.args.ls.mm.nLeaf (sh.1, emitIdx)
    pure out.2

private def HarvestLeafNodeStepPre (w : ℕ) : (LeafNodeEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, rel), emitIdx), s =>
    let u := e.baseU + rel
    let pH := readLeafHdrProg (e.args.ls, u)
    Fits w u ∧ ReadLeafHdrPre w (e.args.ls, u) s ∧
    forRangeFoldSafe harvestLeafElemStepProg HarvestLeafElemStepPre w
      ⟨e.args, e.maskLv, u, rel, (lfRes s pH).2⟩ e.args.ls.mm.nLeaf ((lfRes s pH).1, emitIdx)
      (lfSt s pH)

private theorem realizesBounded_harvestLeafNodeStep :
    RealizesBounded .exact harvestLeafNodeStepProg encode encode
      HarvestLeafNodeStepPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_harvestLeafElemStep
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => one_le_memoryCost_bind_left (one_le_memoryCost_bind_right fun _ _ =>
      one_le_memoryCost_bind_left (by
        rw [memoryCost_readBitsAtGenProg]
        omega))
  realize [realizesBounded_readLeafHdr, hLoop]
  all_goals
    rcases d with ⟨⟨e, rel⟩, emitIdx⟩
    obtain ⟨hfit, hh, hsafe⟩ := h
    first | exact hfit | exact hh | exact hsafe

/-- Non-exposed `Memory.Prog` harvesting all non-deleted leaf entries of subtree
`(a.emit.lvl0, a.emit.subRoot)` via `ChooseTabRep` binary search, staging each emitted item's low
`a.emit.valLowBits` bits into its leaf spillover slot iff `a.stageVals ≠ 0`. -/
def harvestLeavesGenProg (a : HarvestLeafArgs) : Memory.Prog ℕ := do
  let rc ← readSubtreeRangeCapProg ⟨a.ls.mm.streamBase, a.emit.de.descBaseOff,
    a.emit.de.descFieldBits, a.ls.mm.w, a.emit.lvl0, a.emit.subRoot, a.ls.depth⟩
  let maskLv ← harvestLowMaskProg a.emit.valLowBits
  forRangeFoldProg harvestLeafNodeStepProg ⟨a, maskLv, rc.baseU⟩ rc.subCnt a.emit0

/-- Non-exposed safety domain for `harvestLeavesGenProg`, discharged by `harvestLeaves_spec`. -/
def HarvestLeavesPre (w : ℕ) (a : HarvestLeafArgs) (s : Memory.State) : Prop :=
  let ra : SubtreeRangeArgs := ⟨a.ls.mm.streamBase, a.emit.de.descBaseOff, a.emit.de.descFieldBits,
    a.ls.mm.w, a.emit.lvl0, a.emit.subRoot, a.ls.depth⟩
  let pR := readSubtreeRangeCapProg ra
  let pM := harvestLowMaskProg a.emit.valLowBits
  ReadSubtreeRangeCapPre w ra s ∧ 0 < w ∧ a.emit.valLowBits ≤ w ∧
  forRangeFoldSafe harvestLeafNodeStepProg HarvestLeafNodeStepPre w
    ⟨a, lfRes (lfSt s pR) pM, (lfRes s pR).baseU⟩ (lfRes s pR).subCnt a.emit0
    (lfSt (lfSt s pR) pM)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `harvestLeavesGenProg`. -/
theorem realizesBounded_harvestLeaves :
    RealizesBounded .exact harvestLeavesGenProg encode encode HarvestLeavesPre (fun _ _ => 0) := by
  have hLoop := realizesBounded_forRangeFoldProg realizesBounded_harvestLeafNodeStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (one_le_memoryCost_bind_right fun _ _ =>
      one_le_memoryCost_bind_left (by
        rw [memoryCost_readBitsAtGenProg]
        omega))
  realize [realizesBounded_readSubtreeRangeCap, realizesBounded_harvestLowMask, hLoop]
  all_goals
    obtain ⟨hr, hw, hlv, hsafe⟩ := h
    first | exact hr | exact hw | exact hlv | exact hsafe

section LeafSpec
variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Bundled canonical preconditions for `harvestLeaves_spec` (strict `V < 2 ^ w`, scoped to
`RootSubtreeRep` on `coreView h w base mem_base`, `MinimapTablesRep`, and `ChooseTabRep`, with no
`TreeMemRep`, `SharedRootPoolRep`, or `stageVals` bound). -/
structure HarvestLeavesCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ tc opMode delLeaf delId : ℕ) (h1₀ : 1 ≤ ℓ₀)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (row mem_base : ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (acc₀ : List (EmittedRec (canonicalSchedule h))) (s₀ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-universe bound required by `unpackLeafSpillover_framedTriple`. -/
  v_lt : V < 2 ^ w
  /-- Full canonical layout lies below `s₀.frontier` (required even when `stageVals = 0`). -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Initial state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Primary-bank (`useAlt = 0`) seeds, descriptors, and `clmul` table are ready in `s₀.mem`. -/
  ready : SeedsAndDescReady h w base seeds s₀.mem
  /-- Initial item-buffer prefix `acc₀` is valid at `(ℓ₀, u₀)`. -/
  prefix_ok : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ s₀.mem acc₀
  /-- Shared leaf minimap lookup tables are valid in `s₀.mem`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  /-- Persistent Pascal binomial table `chooseTab` is valid in `s₀.mem`. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h w base).mm
    (canonicalTreeLayout h w base).mmRep (chooseTabOffOf (canonicalSchedule h)) s₀.mem
  /-- Enclosing level-1 root-subtree representation on `coreView h w base mem_base`. -/
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st
    ((canonicalSchedule h).ancestorAt h1₀ u₀) tc ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
      ((canonicalSchedule h).ancestorAt h1₀ u₀)).get (coreView h w base mem_base)) row
  /-- Metadata and leaf-header slices in `[metaRegionOffOf, workTmpHdrOffOf)` match `mem_base`. -/
  mid_eq : ∀ off wd, metaRegionOffOf (canonicalSchedule h) ≤ off →
    off + wd ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem_base
  /-- Leaf spillover-slot slices in `[leafSlotsBaseOffOf h, layoutTotalBits h)` match `mem_base`. -/
  leaf_eq : ∀ off wd, leafSlotsBaseOffOf h ≤ off → off + wd ≤ layoutTotalBits h →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem_base
  /-- Semantic agreement of every descendant leaf in `P.InSubtree ℓ₀ u₀ P.depth`. -/
  store_sem : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl v (st.leaves v).dom ((st.leaves v).query scheme)
  /-- Deletion-flag characterization scoped to keys active at leaf `v` with `sl x = P.depth`. -/
  del_iff : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v →
    ∀ x ∈ seeds.activeAt S_dom (canonicalSchedule h).depth le_rfl v,
      sl x = (canonicalSchedule h).depth → ((opMode = 2 ∧ v.val = delLeaf ∧
        (seeds.idAt (canonicalSchedule h).depth
          (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl x).val = delId) ↔
        x ∈ delSet)
  /-- Existing prefix plus leaf-level target keys fit in `workMaxSubtreeItems P`. -/
  emit_cap : acc₀.length + ((seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
    (canonicalSchedule h).depth ≤ sl x ∧ sl x < (canonicalSchedule h).depth + 1 ∧
      x ∉ delSet).card ≤ workMaxSubtreeItems (canonicalSchedule h)

private def leafMatchSlot {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (k : Fin (P.nLow P.depth)) : Fin (P.nLow P.depth) :=
  let dec := (Minimap.headerEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
    (Spillover.spillUniv (P.quotUniv P.depth * P.valBound) (P.nLow P.depth))).symm
    ln.toFixedEncoded.header
  DynamicMatching.matching scheme dec.1.val (dec.1.property.le.trans le_rfl)
    ⟨ln.dom.orderEmbOfFin ln.card_dom k,
      Eq.mp (congrArg (ln.dom.orderEmbOfFin ln.card_dom k ∈ ·)
        (Minimap.activeSet_eq_headerEquiv_symm ln.toFixedEncoded))
        (Finset.orderEmbOfFin_mem ln.dom ln.card_dom k)⟩

private theorem leafMatchSlot_inj {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {ln : P.LeafNode} {k₁ k₂ : Fin (P.nLow P.depth)}
    (heq : leafMatchSlot scheme ln k₁ = leafMatchSlot scheme ln k₂) : k₁ = k₂ := by
  dsimp only [leafMatchSlot] at heq
  have hs := (DynamicMatching.matching scheme _ _).injective heq
  exact (ln.dom.orderEmbOfFin ln.card_dom).injective (Subtype.mk.inj hs)

private abbrev lElemC {P : TreeSchedule}
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (ln : P.LeafNode) (qB rel k c : ℕ) : Prop :=
  slotCodeRelNode qB c < rel ∨ (slotCodeRelNode qB c = rel ∧
    ∃ i : Fin (P.nLow P.depth), i.val < k ∧ slotCodeSlot qB c = (leafMatchSlot scheme ln i).val)

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem leafSlotPos_rel_bounds {b0 rel b : ℕ} (hb : b < leafN (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let mSp := Spillover.memBits (leafX P) (leafN P)
    let loL := leafSlotsBaseOffOf h + b0 * (leafN P * mSp)
    loL + rel * (leafN P * mSp) ≤ leafSlotPos h (b0 + rel) b ∧
      leafSlotPos h (b0 + rel) b + mSp ≤ loL + (rel + 1) * (leafN P * mSp) := by
  intro P mSp loL
  have hpe : ((b0 + rel) * leafN P + b) * mSp =
      b0 * (leafN P * mSp) + rel * (leafN P * mSp) + b * mSp := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul]
  have hbm := mul_add_le_of_lt (s := mSp) (show b < leafN P from hb)
  have hrs : (rel + 1) * (leafN P * mSp) = rel * (leafN P * mSp) + leafN P * mSp := by
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [leafSlotPos, loL, mSp, P] at hpe hbm hrs ⊢
  omega

private theorem leafSlotPos_disj_of_ne {u₁ b₁ u₂ b₂ : ℕ}
    (hb₁ : b₁ < leafN (canonicalSchedule h)) (hb₂ : b₂ < leafN (canonicalSchedule h))
    (hne : u₁ ≠ u₂ ∨ b₁ ≠ b₂) :
    let mSp := Spillover.memBits (leafX (canonicalSchedule h)) (leafN (canonicalSchedule h))
    leafSlotPos h u₁ b₁ + mSp ≤ leafSlotPos h u₂ b₂ ∨
      leafSlotPos h u₂ b₂ + mSp ≤ leafSlotPos h u₁ b₁ := by
  intro mSp
  set nL := leafN (canonicalSchedule h)
  have hlin : u₁ * nL + b₁ ≠ u₂ * nL + b₂ :=
    (Nat.lt_trichotomy u₁ u₂).elim
      (fun h1 => by
        have := mul_add_le_of_lt (s := nL) h1
        omega)
      fun h' => h'.elim (fun he => by
          subst he
          exact hne.elim (fun h0 => absurd rfl h0) fun _ => by omega)
        fun h1 => by
          have := mul_add_le_of_lt (s := nL) h1
          omega
  exact (Nat.lt_or_gt_of_ne hlin).imp
    (fun h1 => (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt h1) _))
    (fun h1 => (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (mul_add_le_of_lt h1) _))

private theorem decodeSlotOff_leaf_eq {w base ℓ₀ rootU1 u₀ rel sl : ℕ} (mem : ℕ → ℕ)
    (hrel : rel < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hsl : sl < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4)) :
    let P := canonicalSchedule h
    decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem
        (packSlotCode (P.idBits ℓ₀ / 4) P.depth rel sl) =
      leafSlotPos h (subtreeBase P ℓ₀ u₀ P.depth + rel) sl := by
  intro P
  obtain ⟨hs, hr, hℓ⟩ := slotCode_packSlotCode (ℓ := P.depth) hrel hsl
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  dsimp only [decodeSlotOff, mkCanonicalSlotDecodeCfg]
  rw [hℓ, hr, hs, ite_eq_right (by omega : ¬ P.depth ≤ 1), ite_eq_right (Nat.lt_irrefl P.depth),
    ite_eq_left rfl, Nat.shiftLeft_eq]
  rfl

private abbrev lRangeF (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ u₀ sv cnt e₀ e₁ : ℕ) (m₀ m : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  let buf := canonicalItemBuf h w base
  let st := leafN P * Spillover.memBits (leafX P) (leafN P)
  let loL := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀ P.depth * st
  ∀ o wd, (o + wd ≤ itemSlotBitOff buf e₀ ∨ itemSlotBitOff buf e₁ ≤ o) →
    (sv = 0 ∨ o + wd ≤ loL ∨ loL + cnt * st ≤ o) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀

private theorem lRangeF_below_items {w base ℓ₀ u₀ sv cnt e₀ e₁ o wd : ℕ} {m₀ m : ℕ → ℕ}
    (hfr : lRangeF h w base ℓ₀ u₀ sv cnt e₀ e₁ m₀ m)
    (hhi : o + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀ :=
  let hib := canonical_harvestItemBounds h w base
  let r := canonical_region_order h
  hfr o wd (Or.inl (hhi.trans (Nat.le_add_right _ _))) (Or.inr (Or.inl (hhi.trans
    ((Nat.le_add_right _ _).trans ((hib.slot_le_bucket (Nat.zero_le _)).trans
      (hib.bucket_le_forest.trans (r.fbo_pay.trans (r.pay_sl.trans (Nat.le_add_right _ _)))))))))

/-- `LeafHarvestFrame` preserves every slice ending at or before `workSubtreeItemsOffOf P`. -/
theorem LeafHarvestFrame.below_items {w base ℓ₀ u₀ sv e₀ e₁ o wd : ℕ} {m₀ m : ℕ → ℕ}
    (hf : LeafHarvestFrame h w base ℓ₀ u₀ sv e₀ e₁ m₀ m)
    (hhi : o + wd ≤ workSubtreeItemsOffOf (canonicalSchedule h)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m₀ :=
  lRangeF_below_items (cnt := subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    hf hhi

variable {w base ℓ₀ rootU1 tc opMode delLeaf delId stageVals : ℕ}
  {h1₀ : 1 ≤ ℓ₀} {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {row mem_base : ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
  {S_dom delSet : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {acc₀ : List (EmittedRec (canonicalSchedule h))} {s₀ : Memory.State}

private theorem lRangeF_mm {cnt e₀ e₁ : ℕ} {m₀ m : ℕ → ℕ}
    (hfr : lRangeF h w base ℓ₀ u₀.val stageVals cnt e₀ e₁ m₀ m)
    (hmm : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme m₀) :
    MinimapTablesRep (canonicalTreeLayout h w base).mm (leafX (canonicalSchedule h)) scheme m :=
  let hib := canonical_harvestItemBounds h w base
  hmm.congr fun _ _ _ hu => lRangeF_below_items hfr
    (hu.trans ((canonical_region_order h).lkp_alt.trans (hib.alt_le_wth.trans hib.wth_le_items)))

private theorem leafRec_congr_stage {rel k : ℕ} {ln : (canonicalSchedule h).LeafNode}
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hk : k < (canonicalSchedule h).nLow (canonicalSchedule h).depth)
    {mem mem' : ℕ → ℕ} {r : EmittedRec (canonicalSchedule h)}
    (hok : HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (canonicalSchedule h).depth
      ((canonicalSchedule h).depth + 1) (stageVals ≠ 0) valOf mem r)
    (hcp : lElemC scheme ln ((canonicalSchedule h).idBits ℓ₀ / 4) rel k r.code)
    (hout : ∀ o wd, leafSlotsBaseOffOf h ≤ o →
      let sOff := leafSlotPos h (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val
        (canonicalSchedule h).depth + rel) (leafMatchSlot scheme ln ⟨k, hk⟩).val
      (o + wd ≤ sOff ∨ sOff + valLowBitsOf h ≤ o) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w mem) :
    HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 (canonicalSchedule h).depth
      ((canonicalSchedule h).depth + 1) (stageVals ≠ 0) valOf mem' r := by
  let P := canonicalSchedule h
  have hps := canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀
  refine ⟨hok.val_eq, hok.active, hok.lvl_range, fun hchk => ?_⟩
  rcases hok.active with ⟨_, _, hs, _⟩ | ⟨ℓ, rR, rS, _, h0ℓ, hℓd, hrR, hrS, he⟩ |
      ⟨rR, rS, hrR, hrS, he⟩ | ⟨_, _, hidx, _⟩
  · exact absurd hs (Nat.not_lt_zero _)
  · obtain ⟨_, _, hℓ⟩ := slotCode_packSlotCode (ℓ := ℓ)
      (hrR.trans (hps.subtreeCount_lt ℓ h0ℓ hℓd.le)) (hrS.trans (hps.tableCap_lt ℓ h0ℓ hℓd))
    have hge := hok.lvl_range.1
    rw [he, hℓ] at hge
    omega
  · have hrq := hrR.trans (hps.subtreeCount_lt P.depth hℓ₀ le_rfl)
    have hsq := hrS.trans hps.leafN_lt
    obtain ⟨hs_e, hr_e, _⟩ := slotCode_packSlotCode (ℓ := P.depth) hrq hsq
    dsimp only [lElemC] at hcp
    rw [he, hr_e, hs_e] at hcp
    let bU := leafMatchSlot scheme ln ⟨k, hk⟩
    have hd := leafSlotPos_disj_of_ne (h := h) (u₁ := subtreeBase P ℓ₀ u₀.val P.depth + rR)
      (u₂ := subtreeBase P ℓ₀ u₀.val P.depth + rel) hrS bU.isLt
      (hcp.imp (fun _ => by omega) fun ⟨_, i, hi, hsi⟩ heq =>
        Nat.ne_of_lt hi (congrArg Fin.val (leafMatchSlot_inj (Fin.ext (hsi.symm.trans heq)))))
    have hlv := (valLowBitsOf_le h).2
    rw [he, decodeSlotOff_leaf_eq mem' hrq hsq,
      hout _ _ (Nat.le_add_right _ _) (hd.imp ((Nat.add_le_add_left hlv _).trans ·)
        ((Nat.add_le_add_left hlv _).trans ·))]
    have hlow := hok.low_eq hchk
    rwa [he, decodeSlotOff_leaf_eq mem hrq hsq] at hlow
  · exact absurd hidx (Nat.not_lt_zero _)

private theorem leaf_slot_bounds_fit {u b : ℕ} {t : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w) (hfr_t : base + totalSpaceWords h w ≤ t.frontier)
    (hv : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hb : b < leafN (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let sOff := leafSlotPos h u b
    let mSp := tl.sp.memBits
    Fits w (u * leafN P + b) ∧ Fits w sOff ∧ sOff + mSp < layoutTotalBits h ∧
    P.quotUniv P.depth ≤ 2 ^ w ∧ P.valBound < 2 ^ w ∧
    LeafSlotPre w ⟨tl.mm.streamBase, sOff, mSp, tl.mm.w⟩ t ∧
    Memory.FramedTriple w t (readLeafSlotGenProg ⟨tl.mm.streamBase, sOff, mSp, tl.mm.w⟩) 4 ∅
      (fun r s' => r = readLeafSlot tl.mm.streamBase sOff mSp w t.mem ∧ s' = t) := by
  intro P tl sOff mSp
  have hw11 := harvest_eleven_le_w h hU
  have hfr_st := (canonical_streamBase_add_eq h).trans_le hfr_t
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV.le
  have hlin_lt : u * leafN P + b < P.numNodes P.depth * leafN P := (leafSlot_bounds h hv hb).1
  have hnL : leafN P ≤ P.nFloor P.depth := by
    rw [leafN, TreeSchedule.nLow, ite_eq_right (Nat.ne_of_gt (Nat.one_le_of_lt P.two_le_depth))]
    exact Nat.sub_le _ _
  have hlin_fit : Fits w (u * leafN P + b) :=
    (hlin_lt.trans_le ((Nat.mul_le_mul_left _ hnL).trans
      ((P.numNodes_mul_nFloor_le_cap le_rfl).trans_eq (canonicalSchedule_cap h)))).trans_le
      ((Nat.le_mul_of_pos_left n Nat.two_pos).trans (h.two_mul_n_le_univ.trans hU))
  have hm := mul_add_le_of_lt (s := mSp) hlin_lt
  rw [Nat.mul_assoc] at hm
  have hlt : leafSlotsBaseOffOf h + P.numNodes P.depth * (leafN P * mSp) < layoutTotalBits h :=
    (canonical_prePassWorkOrder h).leafSlots_lt_tb
  have hs_end : sOff + mSp < layoutTotalBits h := by
    change leafSlotsBaseOffOf h + (u * leafN P + b) * mSp + mSp < layoutTotalBits h
    omega
  have hQw : P.quotUniv P.depth ≤ 2 ^ w := ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans
    (two_mul_quotUniv_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl).le).trans hU
  have hVw : P.valBound < 2 ^ w := (canonicalSchedule_valBound h).trans_lt hV
  have hmSp : mSp < 2 * w := memBits_lt_of_lt_two_pow (by omega) (by
    rw [two_mul, Nat.pow_add]
    exact (Nat.mul_le_mul_right _ hQw).trans_lt
      (Nat.mul_lt_mul_of_pos_left hVw (Nat.two_pow_pos w)))
  exact ⟨hlin_fit, ((Nat.le_add_right _ _).trans_lt hs_end).trans hfit_tb, hs_end, hQw, hVw,
    ⟨layoutTotalBits h, rfl, by omega, hmSp.le, hs_end.le,
      fun hw => ((Nat.add_le_add_left hw.le _).trans_lt hs_end).trans hfit_tb, hfr_st⟩,
    readLeafSlotGenProg_framedTriple (w := w) rfl (by omega) hs_end.le hfr_st⟩

/-- Extract `SplitLeafRep` for a descendant leaf `v` from its enclosing `RootSubtreeRep`. -/
theorem rootSubtree_leaf_rep (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v) {mem : ℕ → ℕ}
    (hsub : RootSubtreeRep (canonicalSchedule h) w scheme st
      ((canonicalSchedule h).ancestorAt h1₀ u₀) tc ((rootSubtreeLayoutWith h .seeds (Or.inl rfl)
        ((canonicalSchedule h).ancestorAt h1₀ u₀)).get (coreView h w base mem)) row) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    SplitLeafRep tl.leafStageEnv tl.sp.memBits (P.quotUniv P.depth) P.valBound
      scheme v.val (st.leaves v).toFixedEncoded mem :=
  let P := canonicalSchedule h
  let hlf := ((SubtreeRep.iff_forall_inSubtree h (Or.inl rfl) P.depth P.two_le_depth le_rfl v
    (coreView h w base mem)).mp (rootSubtree_focus_at h1₀ P.two_le_depth le_rfl v hin hsub)).2
    v (P.inSubtree_refl v)
  (splitLeafRep_core_iff h hU hV le_rfl v scheme (st.leaves v).toFixedEncoded mem).mpr
    ⟨hlf.wf, hlf.sub_eq, hlf.spill_eq, hlf.slots_eq⟩

/-- Canonical leaf minimap lookup, two-word spillover-slot read, and unpack for an active leaf ID
`idK` whose matched spillover slot agrees with `mem_base`. -/
theorem leaf_read_unpack_spec {u : ℕ} {t : Memory.State} (hU : U ≤ 2 ^ w) (hV : V < 2 ^ w)
    (hv : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hrep : SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
      (canonicalSchedule h).valBound scheme u (st.leaves ⟨u, hv⟩).toFixedEncoded mem_base)
    (hfr_t : base + totalSpaceWords h w ≤ t.frontier)
    (hmm_t : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme t.mem)
    (idK : Fin (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth))
    (hdom : idK ∈ (st.leaves ⟨u, hv⟩).dom)
    {q : Fin ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)}
    {val : Fin (canonicalSchedule h).valBound}
    (hqx : (st.leaves ⟨u, hv⟩).query scheme idK = some (q, val)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let ln := st.leaves ⟨u, hv⟩
    let dec := (Minimap.headerEquiv (2 ^ P.idBits P.depth) (P.nLow P.depth)
      (Spillover.spillUniv (P.quotUniv P.depth * P.valBound) (P.nLow P.depth))).symm
      ln.toFixedEncoded.header
    let bU := DynamicMatching.matching scheme dec.1.val (dec.1.property.le.trans le_rfl)
      ⟨idK, Eq.mp (congrArg (idK ∈ ·)
        (Minimap.activeSet_eq_headerEquiv_symm ln.toFixedEncoded)) hdom⟩
    let mSp := Spillover.memBits (leafX P) (leafN P)
    let bOff := leafSlotsBaseOffOf h + (u * leafN P + bU.val) * mSp
    (bOff + mSp < layoutTotalBits h → ∀ o wd, bOff ≤ o → o + wd ≤ bOff + mSp →
      readBitsAt tl.mm.streamBase o wd w t.mem = readBitsAt tl.mm.streamBase o wd w mem_base) →
    ∃ lkp : MinimapLookupResult,
      let sOff := leafSlotsBaseOffOf h + (u * leafN P + lkp.slot) * mSp
      let ml := readLeafSlot tl.mm.streamBase sOff tl.sp.memBits w t.mem
      lkp.slot = bU.val ∧
      MinimapLookupHeaderPre w (tl.mm, (ln.toFixedEncoded.header.val, idK.val)) t ∧
      Memory.FramedTriple w t
        (minimapLookupHeaderGenProg (tl.mm, (ln.toFixedEncoded.header.val, idK.val))) 6 ∅
        (fun r s' => r = lkp ∧ s' = t) ∧
      Fits w (u * leafN P + lkp.slot) ∧ Fits w sOff ∧
      LeafSlotPre w ⟨tl.mm.streamBase, sOff, tl.sp.memBits, tl.mm.w⟩ t ∧
      Memory.FramedTriple w t (readLeafSlotGenProg ⟨tl.mm.streamBase, sOff, tl.sp.memBits, tl.mm.w⟩)
        4 ∅ (fun r s' => r = ml ∧ s' = t) ∧
      UnpackLeafSpilloverPre w (tl.sp, ⟨lkp.spill, ml.1, ml.2⟩) t ∧
      Memory.FramedTriple w t (unpackLeafSpilloverGenProg (tl.sp, ⟨lkp.spill, ml.1, ml.2⟩)) 0 ∅
        (fun r s' => r = (q.val, val.val) ∧ s' = t) := by
  intro P tl ln dec bU mSp bOff hslot_eq
  let enc := ln.toFixedEncoded
  let ml := readLeafSlot tl.mm.streamBase bOff tl.sp.memBits w t.mem
  have pf := canonical_preForest_ctx h hU
  have hfr_f := canonical_forest_frontier hfr_t
  have hlkp_fbo : mmLookupEndOff tl.mm ≤ forestBitOffOf P :=
    (canonical_region_order h).lkp_alt.trans (pf.alt_le_l2.trans pf.l2_lt_fbo.le)
  have hmem : idK ∈ dec.1.val :=
    (congrArg (idK ∈ ·) (Minimap.activeSet_eq_headerEquiv_symm enc)).mp hdom
  let kU := dec.2 ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨idK, hmem⟩)
  have hopt : Minimap.lookupHeader scheme enc.header idK = some (kU, bU) :=
    Minimap.lookupHeader_of_mem le_rfl scheme enc.header hmem
  let lkp : MinimapLookupResult :=
    ⟨1, ((dec.1.val.orderIsoOfFin dec.1.property).symm ⟨idK, hmem⟩).val, kU.val, bU.val⟩
  have hpk_n : readBitsAt tl.mm.streamBase (tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits)
      tl.mm.hdrBits w t.mem = Spillover.spillUniv (leafX P) tl.mm.nLeaf ^ tl.mm.nLeaf :=
    (hmm_t.powK_eq _ le_rfl).trans (congrArg (· ^ _) hmm_t.spillRadix_eq)
  obtain ⟨hfl, hfs, hs_end, hQw, hVw, hsl_p, hsl_ft⟩ :=
    leaf_slot_bounds_fit hU hV hfr_t hv bU.isLt
  have hval : ml.1 + ml.2 * 2 ^ w = (enc.slots bU).val := by
    have hml : ml = readLeafSlot tl.mm.streamBase bOff tl.sp.memBits w mem_base :=
      readLeafSlot_congr fun o wd ⟨h1, h2⟩ => hslot_eq hs_end o wd h1 h2
    rw [hml, show bOff = leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u + bU.val * tl.sp.memBits by
      rw [leafSlotsBitOff, Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
      rfl]
    exact hrep.slots_eq bU
  have hwf_u : Spillover.decodeVal (kU, enc.slots bU) < P.quotUniv P.depth * P.valBound :=
    by_contra fun hdv => by
      have his := (Minimap.wellFormed_iff_queryFin_isSome le_rfl scheme enc).mp hrep.wf idK hdom
      simp only [Minimap.queryFin, hopt, Spillover.decode?] at his
      exact Bool.false_ne_true (by rwa [dite_eq_right hdv, Option.isSome_none] at his)
  obtain ⟨hun_p, hun_ft⟩ := unpackLeafSpillover_framedTriple (w := w) (Q := P.quotUniv P.depth)
    (V := P.valBound) (n' := P.nLow P.depth) (sp := tl.sp) (sw := ⟨lkp.spill, ml.1, ml.2⟩) rfl
    (harvest_eleven_le_w h hU) rfl hVw rfl rfl rfl hQw rfl hval
    ((readLeafSlot_bounds tl.mm.streamBase bOff tl.sp.memBits w t.mem).1.trans_le
      (Nat.pow_le_pow_right Nat.two_pos (Nat.min_le_right _ _))) hwf_u
  refine ⟨lkp, rfl, ⟨forestBitOffOf P, rfl, hmm_t.nLeaf_pos, hmm_t.spillRadix_pos,
      hmm_t.hdrBits_le_w, Nat.le_max_left 1 _, hmm_t.subEntryBits_le_w, idK.isLt,
      enc.header.isLt.trans_eq (congrArg (tl.mm.uLeaf.choose tl.mm.nLeaf * ·) hpk_n.symm),
      fun r hr => (Nat.pow_pos hmm_t.spillRadix_pos).trans_eq (hmm_t.powK_eq r hr).symm,
      hmm_t.subTabOff_eq, hlkp_fbo, pf.fit_fbo, hfr_f⟩,
    (minimapLookupHeader_framedTriple (w := w) rfl hlkp_fbo hfr_f hmm_t enc.header idK).mono le_rfl
      fun _ _ ⟨hs', hm⟩ => by
        dsimp only [tl, canonicalTreeLayout, canonicalMinimapEnv, leafU, leafN, leafX] at hm
        rw [hopt] at hm
        exact hm.elim fun _ he => ⟨he, hs'⟩,
    hfl, hfs, hsl_p, hsl_ft, hun_p,
    hun_ft.mono le_rfl fun qv _ ⟨hs', _, _, hq_lt, hv_lt, hmul⟩ => ⟨?_, hs'⟩⟩
  change (Minimap.queryFin scheme enc idK).map finProdFinEquiv.symm = _ at hqx
  simp only [Minimap.queryFin, hopt, Spillover.decode?] at hqx
  rw [dite_eq_left hwf_u, Option.map_some,
    (finProdFinEquiv.symm_apply_eq (y := (⟨qv.1, hq_lt⟩, ⟨qv.2, hv_lt⟩))).mpr (Fin.ext (by
      simpa only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm] using hmul.symm))] at hqx
  obtain ⟨hqe, hve⟩ := Prod.mk.inj (Option.some.inj hqx)
  exact Prod.ext (congrArg Fin.val hqe) (congrArg Fin.val hve)

section LeafAbbrev
variable (ctx : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
  seeds u₀ S_dom delSet sl valOf acc₀ s₀)

private abbrev HarvestLeavesCtx.lArgs
    (_ : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀) (sv : ℕ) : HarvestLeafArgs :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  ⟨tl.leafStageEnv, tl.sp, canonicalEmitCoordEnv h w base ℓ₀ u₀.val, chooseTabOffOf P,
    P.idBits P.depth, P.idBits ℓ₀ / 4, opMode, delLeaf, delId, sv, acc₀.length⟩
private abbrev HarvestLeavesCtx.lRep
    (_ : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) : Prop :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  SplitLeafRep tl.leafStageEnv tl.sp.memBits (P.quotUniv P.depth) P.valBound scheme v.val
    (st.leaves v).toFixedEncoded mem_base
private abbrev HarvestLeavesCtx.lNodeK
    (_ : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀) (rel : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  let P := canonicalSchedule h
  x ∈ seeds.activeAt S_dom ℓ₀ hℓ₀ u₀ ∧ sl x = P.depth ∧ x ∉ delSet ∧
    (seeds.nodeAt P.depth le_rfl x).val < subtreeBase P ℓ₀ u₀.val P.depth + rel
private abbrev HarvestLeavesCtx.lElemK (rel : ℕ)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) (k : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) : Prop :=
  let P := canonicalSchedule h
  ctx.lNodeK rel x ∨ (x ∈ seeds.activeAt S_dom P.depth le_rfl v ∧ sl x = P.depth ∧ x ∉ delSet ∧
    ∃ i < k, ∃ hi : i < P.nLow P.depth,
      (st.leaves v).dom.orderEmbOfFin (st.leaves v).card_dom ⟨i, hi⟩ =
        seeds.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl x)
private abbrev HarvestLeavesCtx.lUnvis
    (_ : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) (k : ℕ)
    (m : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∀ i : Fin (P.nLow P.depth), k ≤ i.val → ∀ o wd,
    leafSlotPos h v.val (leafMatchSlot scheme (st.leaves v) i).val ≤ o →
    o + wd ≤ leafSlotPos h v.val (leafMatchSlot scheme (st.leaves v) i).val +
      Spillover.memBits (leafX P) (leafN P) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w m =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w s₀.mem
private abbrev HarvestLeavesCtx.lWin
    (_ : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀) (rootU1 sv cnt : ℕ)
    (keyP : Fin (canonicalSchedule h).paddedUniv → Prop) (codeP : ℕ → Prop)
    (res : ℕ) (t : Memory.State) : Prop :=
  HarvestRecsInv h w base ℓ₀ hℓ₀ rootU1 0 (canonicalSchedule h).depth
    ((canonicalSchedule h).depth + 1) (sv ≠ 0) seeds u₀ valOf acc₀ keyP codeP t.mem s₀ res t ∧
  lRangeF h w base ℓ₀ u₀.val sv cnt acc₀.length res s₀.mem t.mem
private abbrev HarvestLeavesCtx.lNodeInv (rootU1 sv rel : ℕ) :=
  ctx.lWin rootU1 sv rel (ctx.lNodeK rel)
    (fun c => slotCodeRelNode ((canonicalSchedule h).idBits ℓ₀ / 4) c < rel)
private abbrev HarvestLeavesCtx.lElemInv (rootU1 sv rel : ℕ)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) (k : ℕ) :=
  ctx.lWin rootU1 sv (rel + 1) (ctx.lElemK rel v k)
    (lElemC scheme (st.leaves v) ((canonicalSchedule h).idBits ℓ₀ / 4) rel k)

private theorem lElemK_succ {rel k : ℕ}
    {v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)}
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth v)
    (hk : k < (canonicalSchedule h).nLow (canonicalSchedule h).depth)
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hxa : x ∈ seeds.activeAt S_dom (canonicalSchedule h).depth le_rfl v)
    (hxs : sl x = (canonicalSchedule h).depth)
    (hxid : seeds.idAt (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl x =
      (st.leaves v).dom.orderEmbOfFin (st.leaves v).card_dom ⟨k, hk⟩)
    (y : Fin (canonicalSchedule h).paddedUniv) :
    ctx.lElemK rel v (k + 1) y ↔ (y = x ∧ x ∉ delSet) ∨ ctx.lElemK rel v k y :=
  (ctx.store_sem v hin).slot_key_succ_iff (delSet := delSet) (prev := ctx.lNodeK rel)
    (atSlot := fun i idK => ∃ hi : i < (canonicalSchedule h).nLow (canonicalSchedule h).depth,
      (st.leaves v).dom.orderEmbOfFin (st.leaves v).card_dom ⟨i, hi⟩ = idK) (k := k) hxa hxs
    (fun _ => ⟨fun ⟨_, he⟩ => he.symm.trans hxid.symm, fun he => ⟨hk, hxid.symm.trans he.symm⟩⟩) y

private theorem leafAcc_snoc_stage {rel k e e' : ℕ} {t t₁ t₂ : Memory.State}
    (hv : subtreeBase (canonicalSchedule h) ℓ₀ u₀.val (canonicalSchedule h).depth + rel <
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth ⟨_, hv⟩)
    (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    (hk : k < (canonicalSchedule h).nLow (canonicalSchedule h).depth)
    (he_ge : acc₀.length ≤ e) (he_lt : e < workMaxSubtreeItems (canonicalSchedule h))
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hxa : x ∈ seeds.activeAt S_dom (canonicalSchedule h).depth le_rfl ⟨_, hv⟩)
    (hxs : sl x = (canonicalSchedule h).depth) (hndel : x ∉ delSet)
    (hxid : seeds.idAt (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl x =
      (st.leaves ⟨_, hv⟩).dom.orderEmbOfFin (st.leaves ⟨_, hv⟩).card_dom ⟨k, hk⟩)
    (hfk : ¬ ctx.lElemK rel ⟨_, hv⟩ k x)
    (hI : ctx.lElemInv rootU1 stageVals rel ⟨_, hv⟩ k e t) (hunv : ctx.lUnvis ⟨_, hv⟩ k t.mem)
    (hfr₁ : t₁.frontier = t.frontier)
    (hrd₁ : stageVals ≠ 0 → readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (leafSlotPos h (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val (canonicalSchedule h).depth + rel)
        (leafMatchSlot scheme (st.leaves ⟨_, hv⟩) ⟨k, hk⟩).val)
      (valLowBitsOf h) w t₁.mem = (valOf x).val % 2 ^ valLowBitsOf h)
    (hout₁ : ∀ o wd,
      let sOff := leafSlotPos h (subtreeBase (canonicalSchedule h) ℓ₀ u₀.val
        (canonicalSchedule h).depth + rel) (leafMatchSlot scheme (st.leaves ⟨_, hv⟩) ⟨k, hk⟩).val
      (stageVals = 0 ∨ o + wd ≤ sOff ∨ sOff + valLowBitsOf h ≤ o) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t₁.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o wd w t.mem)
    (hp₂ : EmitCoordItemPost h w base ℓ₀ hℓ₀ seeds u₀ t₁ e x
      (packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) (canonicalSchedule h).depth rel
        (leafMatchSlot scheme (st.leaves ⟨_, hv⟩) ⟨k, hk⟩).val) (valOf x) e' t₂) :
    ctx.lElemInv rootU1 stageVals rel ⟨_, hv⟩ (k + 1) e' t₂ ∧
      ctx.lUnvis ⟨_, hv⟩ (k + 1) t₂.mem := by
  let P := canonicalSchedule h
  let u := subtreeBase P ℓ₀ u₀.val P.depth + rel
  let ln := st.leaves ⟨u, hv⟩
  let bU := leafMatchSlot scheme ln ⟨k, hk⟩
  have hib := canonical_harvestItemBounds h w base
  have r := canonical_region_order h
  have hlv := (valLowBitsOf_le h).2
  have hdone_sl : itemDoneBitOff (canonicalItemBuf h w base) e ≤ leafSlotsBaseOffOf h :=
    (hib.done_le_succ e).trans ((hib.slot_le_bucket he_lt).trans
      (hib.bucket_le_forest.trans (r.fbo_pay.trans r.pay_sl)))
  have hps := canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀
  have hrq := hrel.trans (hps.subtreeCount_lt P.depth hℓ₀ le_rfl)
  have hsq := bU.isLt.trans hps.leafN_lt
  obtain ⟨hs_c, hr_c, hℓ_c⟩ := slotCode_packSlotCode (ℓ := P.depth) hrq hsq
  have hsucc := lElemK_succ ctx (rel := rel) hin hk hxa hxs hxid
  obtain ⟨hs_lo, hs_hi⟩ := leafSlotPos_rel_bounds (h := h)
    (b0 := subtreeBase P ℓ₀ u₀.val P.depth) (rel := rel) bU.isLt
  have hrec : HarvestedRecOk h w base ℓ₀ rootU1 u₀.val 0 P.depth (P.depth + 1) (stageVals ≠ 0)
      valOf t₂.mem ⟨x, packSlotCode (P.idBits ℓ₀ / 4) P.depth rel bU.val, valOf x⟩ :=
    ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rel, bU.val, hrel, bU.isLt, rfl⟩)),
      ⟨hℓ_c.symm.le, hℓ_c.trans_lt (Nat.lt_succ_self _)⟩, fun hsv => by
        rw [decodeSlotOff_leaf_eq t₂.mem hrq hsq]
        exact (hp₂.outside_eq _ _ (Or.inr (hdone_sl.trans (Nat.le_add_right _ _)))).trans
          (hrd₁ hsv)⟩
  have hfr' : lRangeF h w base ℓ₀ u₀.val stageVals (rel + 1) acc₀.length (e + 1) s₀.mem t₂.mem :=
    fun o wd hdi hdl =>
      (hp₂.outside_eq o wd (hdi.imp (·.trans (hib.slot_mono he_ge))
        ((hib.done_le_succ _).trans ·))).trans ((hout₁ o wd (hdl.imp id fun h2 =>
          h2.imp (fun h1 => h1.trans ((Nat.le_add_right _ _).trans hs_lo))
            (fun h1 => ((Nat.add_le_add_left hlv _).trans hs_hi).trans h1))).trans
        (hI.2 o wd (hdi.imp id ((hib.slot_mono (Nat.le_succ _)).trans ·)) hdl))
  refine ⟨⟨hI.1.snoc_stage hfr₁ (fun o wd hu => hout₁ o wd (Or.inr (Or.inl
      (hu.trans ((Nat.le_add_right _ _).trans (hdone_sl.trans (Nat.le_add_right _ _)))))))
    hp₂ hfk (fun hc => by
      dsimp only [lElemC] at hc
      rw [hr_c, hs_c] at hc
      exact hc.elim (Nat.lt_irrefl _) fun ⟨_, i, hi, hsi⟩ =>
        Nat.ne_of_lt hi (congrArg Fin.val (leafMatchSlot_inj (Fin.ext hsi.symm))))
    (fun _ hok hcp => leafRec_congr_stage h1₀ hℓ₀ hk hok hcp fun o wd hl hd =>
      (hp₂.outside_eq o wd (Or.inr (hdone_sl.trans hl))).trans (hout₁ o wd (Or.inr hd)))
    hrec (fun y => ⟨fun h => (hsucc y).mpr (h.imp (fun he => ⟨he, hndel⟩) id),
      fun h => ((hsucc y).mp h).imp And.left id⟩)
    (fun _ hc => hc.imp id fun ⟨he, i, hi, hs⟩ => ⟨he, i, Nat.lt_succ_of_lt hi, hs⟩)
    (Or.inr ⟨hr_c, ⟨k, hk⟩, Nat.lt_succ_self k, hs_c⟩), hp₂.coord.result_eq ▸ hfr'⟩,
    fun i hi o wd h1 h2 => ?_⟩
  have hd := leafSlotPos_disj_of_ne (h := h) (u₁ := u) (u₂ := u)
    (leafMatchSlot scheme ln i).isLt bU.isLt (Or.inr fun heq =>
      absurd (congrArg Fin.val (leafMatchSlot_inj (Fin.ext heq))) (Nat.ne_of_gt hi))
  exact (hp₂.outside_eq o wd (Or.inr (hdone_sl.trans ((Nat.le_add_right _ _).trans h1)))).trans
    ((hout₁ o wd (Or.inr (hd.imp h2.trans
      (fun h3 => ((Nat.add_le_add_left hlv _).trans h3).trans h1)))).trans
      (hunv i (Nat.le_of_succ_le hi) o wd h1 h2))

private theorem harvestLeaf_elem_emit {rel k emitIdx rem' : ℕ} {t : Memory.State}
    (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    (hv : subtreeBase (canonicalSchedule h) ℓ₀ u₀.val (canonicalSchedule h).depth + rel <
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth ⟨_, hv⟩)
    (hrep : ctx.lRep ⟨_, hv⟩) (hk : k < (canonicalSchedule h).nLow (canonicalSchedule h).depth)
    {x : Fin (canonicalSchedule h).paddedUniv}
    (hxa : x ∈ seeds.activeAt S_dom (canonicalSchedule h).depth le_rfl ⟨_, hv⟩)
    (hxs : sl x = (canonicalSchedule h).depth) (hndel : x ∉ delSet)
    (hxid : seeds.idAt (canonicalSchedule h).depth
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl x =
      (st.leaves ⟨_, hv⟩).dom.orderEmbOfFin (st.leaves ⟨_, hv⟩).card_dom ⟨k, hk⟩)
    (hI : ctx.lElemInv rootU1 stageVals rel ⟨_, hv⟩ k emitIdx t)
    (hunv : ctx.lUnvis ⟨_, hv⟩ k t.mem) :
    let P := canonicalSchedule h
    let u := subtreeBase P ℓ₀ u₀.val P.depth + rel
    let ln := st.leaves ⟨u, hv⟩
    let idV := (ln.dom.orderEmbOfFin ln.card_dom ⟨k, hk⟩).val
    let e : LeafElemEnv :=
      ⟨ctx.lArgs stageVals, 2 ^ valLowBitsOf h - 1, u, rel, ln.toFixedEncoded.header.val⟩
    HarvestLeafElemEmitPre w e idV emitIdx t ∧
    Memory.FramedTriple w t (do
      let lkp ← minimapLookupHeaderGenProg (e.args.ls.mm, (e.hdr, idV))
      let sOff := e.args.ls.leafSlotsBaseOff +
        (e.leafIdx * e.args.ls.mm.nLeaf + lkp.slot) * e.args.sp.memBits
      let ml ← readLeafSlotGenProg
        ⟨e.args.ls.mm.streamBase, sOff, e.args.sp.memBits, e.args.ls.mm.w⟩
      let qv ← unpackLeafSpilloverGenProg (e.args.sp, ⟨lkp.spill, ml.1, ml.2⟩)
      maybeStageLowValProg ((e.args.stageVals,
        ⟨e.args.ls.mm.streamBase, sOff, e.args.emit.valLowBits, e.args.ls.mm.w⟩), (qv.2, e.maskLv))
      let e' ← stepUpAndEmitGenProg ⟨e.args.emit, e.args.qB, e.args.ls.depth, e.leafIdx, e.relNode,
        lkp.slot, idV, qv.1, qv.2, emitIdx⟩
      pure (rem', e'))
      (6 + (4 + (0 + ((if stageVals = 0 then 0 else 4) + (stepUpEmitCost P ℓ₀ P.depth + 0)))))
      (leafModSet h w base stageVals)
      (fun out s' => out.1 = rem' ∧ ctx.lElemInv rootU1 stageVals rel ⟨u, hv⟩ (k + 1) out.2 s' ∧
        ctx.lUnvis ⟨u, hv⟩ (k + 1) s'.mem) := by
  intro P u ln idV e
  let tl := canonicalTreeLayout h w base
  let bU := leafMatchSlot scheme ln ⟨k, hk⟩
  have hfr_t := ctx.frontier_le.trans_eq hI.1.frontier_eq.symm
  obtain ⟨lkp, hlkp_s, hlk_p, hlk_ft, hfl, hfs, hsl_p, hsl_ft, hun_p, hun_ft⟩ :=
    leaf_read_unpack_spec ctx.u_le ctx.v_lt hv hrep hfr_t (lRangeF_mm hI.2 ctx.mm_rep)
      (ln.dom.orderEmbOfFin ln.card_dom ⟨k, hk⟩) (Finset.orderEmbOfFin_mem ln.dom ln.card_dom _)
      (hxid ▸ (ctx.store_sem ⟨u, hv⟩ hin).query_eq x hxa hxs)
      fun hs_end o wd h1 h2 => (hunv ⟨k, hk⟩ le_rfl o wd h1 h2).trans
        (ctx.leaf_eq o wd ((Nat.le_add_right _ _).trans h1) (h2.trans hs_end.le))
  obtain ⟨_, _, hr_lk, hs_lk, hlk_eq, _, hrlk, rfl⟩ := hlk_ft.exists_eq
  rw [hrlk] at hr_lk hlk_eq
  obtain ⟨_, _, hr_sl, hs_sl, hsl_eq, _, rfl, rfl⟩ := hsl_ft.exists_eq
  obtain ⟨_, _, hr_un, hs_un, hun_eq, _, rfl, rfl⟩ := hun_ft.exists_eq
  obtain ⟨hst_p, hst_ft⟩ := maybeStageLowVal_canonical_spec (stageVals := stageVals)
    ctx.v_lt.le hfr_t hI.1.wf hI.1.ready hv bU.isLt (valOf x).val
  obtain ⟨⟨⟩, t₁, _, hs_st, hst_eq, _, hfr₁, hwf₁, hsd₁, hrd₁, hout₁⟩ := hst_ft.exists_eq
  obtain ⟨hxS, hnx⟩ := mem_activeAt_iff.mp hxa
  have hnx0 := harvest_nodeAt_of_inSubtree hℓ₀ le_rfl hin hnx
  have hfk : ¬ ctx.lElemK rel ⟨u, hv⟩ k x := fun hm => hm.elim
    (fun ⟨_, _, _, hlt⟩ => Nat.lt_irrefl u (by rwa [hnx] at hlt)) fun ⟨_, _, _, i, hi, hic, hei⟩ =>
      Nat.ne_of_lt hi (congrArg Fin.val ((ln.dom.orderEmbOfFin ln.card_dom).injective
        (hei.trans hxid)))
  have hsub : ∀ y, ctx.lElemK rel ⟨u, hv⟩ k y → y ∈ (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter
      (fun z => P.depth ≤ sl z ∧ sl z < P.depth + 1 ∧ z ∉ delSet) := fun _ hy => hy.elim
    (fun ⟨ha, hs, hd, _⟩ => Finset.mem_filter.mpr ⟨ha, hs.ge, Nat.lt_succ_of_le hs.le, hd⟩)
    fun ⟨hav, hs, hd, _⟩ => let ⟨hS, hn⟩ := mem_activeAt_iff.mp hav
      Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr
        ⟨hS, harvest_nodeAt_of_inSubtree hℓ₀ le_rfl hin hn⟩, hs.ge, Nat.lt_succ_of_le hs.le, hd⟩
  have he_lt := hI.1.res_lt_cap hsub
    (Finset.mem_filter.mpr ⟨mem_activeAt_iff.mpr ⟨hxS, hnx0⟩, hxs.ge,
      Nat.lt_succ_of_le hxs.le, hndel⟩) hfk ctx.emit_cap
  have hps := canonical_slotCode_parts_lt_shiftBits h h1₀ hℓ₀
  obtain ⟨hem_p, hem_ft⟩ := stepUpAndEmit_canonical_spec ctx.u_le (hfr_t.trans_eq hfr₁.symm)
    hwf₁ hsd₁ h1₀ hℓ₀ le_rfl hnx0 (valOf x) (hrel.trans (hps.subtreeCount_lt P.depth hℓ₀ le_rfl))
    (bU.isLt.trans hps.leafN_lt) he_lt
  rw [show (seeds.levelCoordEquiv P.depth (h1₀.trans hℓ₀) le_rfl x).node.val = u from
      congrArg Fin.val ((seeds.levelCoordEquiv_node (h1₀.trans hℓ₀) le_rfl x).trans hnx),
    show (seeds.levelCoordEquiv P.depth (h1₀.trans hℓ₀) le_rfl x).id.val = idV from
      congrArg Fin.val hxid] at hem_p hem_ft
  have hq_sub : queryModSet h w base ⊆ leafModSet h w base stageVals := by
    dsimp only [leafModSet]
    split_ifs <;> first
      | exact subset_rfl | exact Set.union_subset_union_right _ (forest_ico_subset_stream h)
  refine ⟨⟨hlk_p, ?_⟩, ?_⟩
  · dsimp only [e, HarvestLeavesCtx.lArgs, TreeLayout.leafStageEnv, canonicalEmitCoordEnv,
      lfRes, lfSt]
    rw [hr_lk, hs_lk,
      show tl.dl.leafSlotsBaseOff + (u * tl.mm.nLeaf + lkp.slot) * tl.sp.memBits =
        leafSlotPos h u lkp.slot from rfl, hr_sl, hs_sl, hr_un, hs_un, show tl.mm.w = w from rfl]
    refine ⟨hfl, hfs, hsl_p, hun_p, ?_⟩
    rw [show lkp.slot = bU.val from hlkp_s, hs_st]
    exact ⟨hst_p, hem_p⟩
  · dsimp only [e, HarvestLeavesCtx.lArgs, TreeLayout.leafStageEnv, canonicalEmitCoordEnv]
    refine hlk_eq.call_eq (Set.empty_subset _) (hsl_eq.call_eq (Set.empty_subset _)
      (hun_eq.call_eq (Set.empty_subset _) ?_))
    rw [show lkp.slot = bU.val from hlkp_s]
    exact hst_eq.call_eq subset_rfl (hem_ft.call (c₂ := 0) hq_sub fun _ _ hp₂ _ =>
      .pure ⟨rfl, leafAcc_snoc_stage ctx hv hin hrel hk (hI.1.res_le_cap hsub ctx.emit_cap).1
        he_lt hxa hxs hndel hxid hfk hI hunv hfr₁ hrd₁ hout₁ hp₂⟩)

private theorem harvestLeaf_elem_step {rel k remRank emitIdx : ℕ} {t : Memory.State}
    (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    (hv : subtreeBase (canonicalSchedule h) ℓ₀ u₀.val (canonicalSchedule h).depth + rel <
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hin : (canonicalSchedule h).InSubtree ℓ₀ u₀ (canonicalSchedule h).depth ⟨_, hv⟩)
    (hrep : ctx.lRep ⟨_, hv⟩) (hk : k < leafN (canonicalSchedule h))
    (hrem : remRank = unrankTailSum (st.leaves ⟨_, hv⟩).dom (st.leaves ⟨_, hv⟩).card_dom k)
    (hI : ctx.lElemInv rootU1 stageVals rel ⟨_, hv⟩ k emitIdx t)
    (hunv : ctx.lUnvis ⟨_, hv⟩ k t.mem) :
    let P := canonicalSchedule h
    let u := subtreeBase P ℓ₀ u₀.val P.depth + rel
    let ln := st.leaves ⟨u, hv⟩
    let e : LeafElemEnv :=
      ⟨ctx.lArgs stageVals, 2 ^ valLowBitsOf h - 1, u, rel, ln.toFixedEncoded.header.val⟩
    HarvestLeafElemStepPre w ((e, k), (remRank, emitIdx)) t ∧
    Memory.FramedTriple w t (harvestLeafElemStepProg ((e, k), (remRank, emitIdx)))
      (2 * P.idBits P.depth + (if stageVals = 0 then 12 else 16) + stepUpEmitCost P ℓ₀ P.depth)
      (leafModSet h w base stageVals)
      (fun out s' => out.1 = unrankTailSum ln.dom ln.card_dom (k + 1) ∧
        ctx.lElemInv rootU1 stageVals rel ⟨u, hv⟩ (k + 1) out.2 s' ∧
        ctx.lUnvis ⟨u, hv⟩ (k + 1) s'.mem) := by
  intro P u ln e
  let tl := canonicalTreeLayout h w base
  have pf := canonical_preForest_ctx h ctx.u_le
  have hch_t := ctx.choose_rep.congr fun _ _ _ hu =>
    lRangeF_below_items hI.2 (hu.trans (pf.elem_le_arr.trans pf.arr_le_items))
  have hch_fbo := pf.elem_le_arr.trans (pf.arr_le_items.trans ((Nat.le_add_right _ _).trans
    ((canonical_prePassWorkOrder h).items_bucket.trans pf.bc_le_fbo)))
  obtain ⟨hur_p, hur_ft⟩ := unrankChoose_spec (w := w)
    (a := ⟨tl.mm.streamBase, tl.mm.w, chooseTabOffOf P,
    tl.mm.uLeaf, tl.mm.nLeaf, tl.mmRep.subBits, P.idBits P.depth, tl.mm.nLeaf - k, remRank⟩)
    ln.card_dom hk rfl rfl rfl hrem ctx.choose_rep.subBits_pos
    (canonicalMinimapReplaceLayout_valid h ctx.u_le tl.mm.streamBase).subBits_le_w hch_fbo
    pf.fit_fbo (canonical_forest_frontier (ctx.frontier_le.trans_eq hI.1.frontier_eq.symm))
    hch_t.choose_eq
  obtain ⟨_, _, hr_u, hs_u, hur_eq, _, rfl, rfl⟩ := hur_ft.exists_eq
  obtain ⟨x, hxa, hxs, hxid⟩ := (ctx.store_sem ⟨u, hv⟩ hin).exists_of_mem_dom
    (Finset.orderEmbOfFin_mem ln.dom ln.card_dom ⟨k, hk⟩)
  have hdi := ctx.del_iff ⟨u, hv⟩ hin x hxa hxs
  rw [hxid] at hdi
  have hsucc := lElemK_succ ctx (rel := rel) hin hk hxa hxs hxid
  let rem' := unrankTailSum ln.dom ln.card_dom (k + 1)
  obtain ⟨hbp, hbf⟩ := harvest_del_branch
    (dm := ⟨opMode, u, delLeaf, (ln.dom.orderEmbOfFin ln.card_dom ⟨k, hk⟩).val, delId⟩)
    (skip := (rem', emitIdx)) hdi
    (fun hdel => harvestLeaf_elem_emit ctx (rem' := rem') hrel hv hin hrep hk hxa hxs hdel hxid
      hI hunv)
    (fun hdel => ⟨rfl, ⟨hI.1.skip_del hsucc hdel
      (fun _ hc => hc.imp id fun ⟨he, i, hi, hs⟩ => ⟨he, i, Nat.lt_succ_of_lt hi, hs⟩), hI.2⟩,
      fun i hi => hunv i (Nat.le_of_succ_le hi)⟩)
  refine ⟨⟨pf.two_le_w, hk.le, hur_p, ?_⟩,
    .mono (hur_eq.call_eq (Set.empty_subset _) hbf) (by
      dsimp only [P]
      split_ifs <;> omega) fun _ _ h => h⟩
  dsimp only [e, HarvestLeavesCtx.lArgs, TreeLayout.leafStageEnv, lfRes, lfSt]
  rw [hr_u, hs_u, checkDelMatchProg_eq_pure, clientResult_pure, clientState_pure]
  exact hbp

private theorem harvestLeaf_node_step {rel emitIdx : ℕ} {t : Memory.State}
    (hrel : rel < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
    (hI : ctx.lNodeInv rootU1 stageVals rel emitIdx t) :
    let P := canonicalSchedule h
    let env : LeafNodeEnv :=
      ⟨ctx.lArgs stageVals, 2 ^ valLowBitsOf h - 1, subtreeBase P ℓ₀ u₀.val P.depth⟩
    HarvestLeafNodeStepPre w ((env, rel), emitIdx) t ∧
    Memory.FramedTriple w t (harvestLeafNodeStepProg ((env, rel), emitIdx))
      (6 + (2 * P.idBits P.depth + (if stageVals = 0 then 12 else 16) +
        stepUpEmitCost P ℓ₀ P.depth) * leafN P) (leafModSet h w base stageVals)
      (ctx.lNodeInv rootU1 stageVals (rel + 1)) := by
  intro P env
  let tl := canonicalTreeLayout h w base
  obtain ⟨hv, hin⟩ := inSubtree_of_rel hℓ₀ u₀ hrel
  let u := subtreeBase P ℓ₀ u₀.val P.depth + rel
  let v : Fin (P.numNodes P.depth) := ⟨u, hv⟩
  let ln := st.leaves v
  have r := canonical_region_order h
  have hib := canonical_harvestItemBounds h w base
  have hrep := rootSubtree_leaf_rep ctx.u_le ctx.v_lt.le v hin ctx.subtree_rep
  obtain ⟨hs_lo, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h v
  have hsw := hs_hi.trans r.lsh_lt_wth.le
  obtain ⟨hh_p, hh_ft⟩ := readLeafHdr_canonical_spec ctx.u_le
    (ctx.frontier_le.trans_eq hI.1.frontier_eq.symm) (lRangeF_mm hI.2 ctx.mm_rep) v
    ln.toFixedEncoded
    ((lRangeF_below_items hI.2 (hsw.trans hib.wth_le_items)).trans
      ((ctx.mid_eq _ _ (r.m_s3.trans hs_lo) hsw).trans hrep.sub_eq))
    ((lRangeF_below_items hI.2 (hsp_hi.trans hib.wth_le_items)).trans
      ((ctx.mid_eq _ _ (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans (Nat.le_add_right _ _))))
        hsp_hi).trans hrep.spill_eq))
  obtain ⟨_, _, hr_h, hs_h, hh_eq, _, rfl, ht_h⟩ := hh_ft.exists_eq
  rw [ht_h] at hs_h hh_eq
  have hres := (hI.1.res_le_cap (fun _ ⟨ha, hs, hd, _⟩ =>
    Finset.mem_filter.mpr ⟨ha, hs.ge, Nat.lt_succ_of_le hs.le, hd⟩) ctx.emit_cap).2
  have hunv₀ : ctx.lUnvis v 0 t.mem := fun i _ o wd h1 _ =>
    hI.2 o wd (Or.inr ((hib.slot_le_bucket hres).trans (hib.bucket_le_forest.trans
      (r.fbo_pay.trans (r.pay_sl.trans ((Nat.le_add_right _ _).trans h1))))))
      (Or.inr (Or.inr ((leafSlotPos_rel_bounds (leafMatchSlot scheme ln i).isLt).1.trans h1)))
  have hrem₀ : ln.toFixedEncoded.header.val / tl.mm.spillRadix ^ tl.mm.nLeaf =
      unrankTailSum ln.dom ln.card_dom 0 :=
    (leaf_header_div_eq_subset P ln).trans ((Cslib.BitString.subsetEquiv_val_eq_sum _ _).trans
      (Finset.sum_congr rfl fun _ _ => (ite_eq_left (Nat.zero_le _)).symm))
  have hend := (ctx.store_sem v hin).node_key_end_iff (delSet := delSet) (cap := leafN P) hℓ₀ hin
    rfl (atSlot := fun i idK => ∃ hi : i < P.nLow P.depth,
      ln.dom.orderEmbOfFin ln.card_dom ⟨i, hi⟩ = idK) fun idK hd => by
      obtain ⟨i, hi⟩ : idK ∈ Set.range (ln.dom.orderEmbOfFin ln.card_dom) := by
        rwa [Finset.range_orderEmbOfFin]
      exact ⟨i.val, i.isLt, i.isLt, hi⟩
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := harvestLeafElemStepProg)
    (bodySafe := HarvestLeafElemStepPre)
    (env := ⟨ctx.lArgs stageVals, 2 ^ valLowBitsOf h - 1, u, rel, ln.toFixedEncoded.header.val⟩)
    (n := leafN P) (init := (ln.toFixedEncoded.header.val / tl.mm.spillRadix ^ tl.mm.nLeaf,
      emitIdx)) (s := t) (Q := fun out s' => ctx.lNodeInv rootU1 stageVals (rel + 1) out.2 s')
    (fun k out s' => out.1 = unrankTailSum ln.dom ln.card_dom k ∧
      ctx.lElemInv rootU1 stageVals rel v k out.2 s' ∧ ctx.lUnvis v k s'.mem)
    ⟨hrem₀, ⟨hI.1.map_pred (fun _ => ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _, hi, _⟩ =>
        absurd hi (Nat.not_lt_zero _)⟩) (fun _ => Or.inl),
      fun o wd hdi hdl => hI.2 o wd hdi (hdl.imp id fun h2 => h2.imp id
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ rel)) _).trans ·))⟩, hunv₀⟩
    (fun k hk ⟨_, _⟩ _ ⟨hr, hi, hu⟩ _ => harvestLeaf_elem_step ctx hrel hv hin hrep hk hr hi hu)
    (fun _ _ ⟨_, ⟨hi, hf⟩, _⟩ _ => ⟨hi.map_pred hend (fun _ hc => hc.elim Nat.lt_succ_of_lt
      fun ⟨he, _⟩ => he.trans_lt (Nat.lt_succ_self _)), hf⟩)
  refine ⟨⟨hv.trans ((canonical_preForest_ctx h ctx.u_le).numNodes_fit P.depth le_rfl), hh_p, ?_⟩,
    hh_eq.call_eq (Set.empty_subset _) (hloop.call (c₂ := 0) subset_rfl fun out _ hi _ =>
      .pure (a := out.2) hi)⟩
  dsimp only [env, HarvestLeavesCtx.lArgs, lfRes, lfSt]
  rwa [hr_h, hs_h]
end LeafAbbrev

/-- Canonical `TreeMemRep`-free specification for `harvestLeavesGenProg` (`1 ≤ ℓ₀ ≤ depth`, strict
`V < 2 ^ w`, `count1 = 0`, level range `[depth, depth + 1)`, `chk = (stageVals ≠ 0)`). When
`stageVals = 0`, reads live seeds from `useAlt = 0`, scans only the target subtree (not overflow
buckets), and stays inside `Ops.queryModSet`; when `stageVals ≠ 0`, stages each emitted item's low
`valLowBitsOf h` bits into its leaf spillover slot inside `subtreeStepModSet`. -/
theorem harvestLeaves_spec (rootU1 stageVals : ℕ)
    (ctx : HarvestLeavesCtx h w base ℓ₀ tc opMode delLeaf delId h1₀ hℓ₀ scheme st row mem_base
      seeds u₀ S_dom delSet sl valOf acc₀ s₀) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let tgt := (seeds.activeAt S_dom ℓ₀ hℓ₀ u₀).filter fun x =>
      P.depth ≤ sl x ∧ sl x < P.depth + 1 ∧ x ∉ delSet
    let arg : HarvestLeafArgs := ⟨tl.leafStageEnv, tl.sp,
      canonicalEmitCoordEnv h w base ℓ₀ u₀.val, chooseTabOffOf P, P.idBits P.depth,
      P.idBits ℓ₀ / 4, opMode, delLeaf, delId, stageVals, acc₀.length⟩
    HarvestLeavesPre w arg s₀ ∧
    Memory.FramedTriple w s₀ (harvestLeavesGenProg arg) (harvestLeavesCost P ℓ₀ stageVals)
      (if stageVals = 0 then queryModSet h w base else subtreeStepModSet h w base)
      (fun res s' => HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 0 P.depth (P.depth + 1)
        (stageVals ≠ 0) seeds u₀ tgt valOf acc₀ s₀ res s' ∧
        LeafHarvestFrame h w base ℓ₀ u₀.val stageVals acc₀.length res s₀.mem s'.mem) := by
  intro P tl tgt arg
  obtain ⟨hrc_p, hrc_ft⟩ :=
    harvest_readSubtreeRangeCap_canonical ctx.u_le ctx.frontier_le ctx.ready hℓ₀ le_rfl u₀
  obtain ⟨_, _, hr_r, hs_r, hrc_eq, _, rfl, ht_r⟩ := hrc_ft.exists_eq
  rw [ht_r] at hs_r hrc_eq
  obtain ⟨hsafe, hloop⟩ := forRangeFoldProg_framed (body := harvestLeafNodeStepProg)
    (bodySafe := HarvestLeafNodeStepPre)
    (env := ⟨arg, 2 ^ valLowBitsOf h - 1, subtreeBase P ℓ₀ u₀.val P.depth⟩)
    (n := subtreeCount P ℓ₀ P.depth) (init := acc₀.length) (s := s₀)
    (Q := fun res s' => HarvestStagePost h w base ℓ₀ hℓ₀ rootU1 0 P.depth (P.depth + 1)
      (stageVals ≠ 0) seeds u₀ tgt valOf acc₀ s₀ res s' ∧
      LeafHarvestFrame h w base ℓ₀ u₀.val stageVals acc₀.length res s₀.mem s'.mem)
    (ctx.lNodeInv rootU1 stageVals)
    ⟨HarvestRecsInv.empty_init ctx.wf ctx.ready ctx.prefix_ok (fun y ⟨ha, _, _, hn⟩ =>
      absurd hn (Nat.not_lt_of_ge (harvest_nodeAt_range hℓ₀ le_rfl
        (mem_activeAt_iff.mp ha).2).1)), fun _ _ _ _ => rfl⟩
    (fun rel hrel _ _ hi _ => harvestLeaf_node_step ctx hrel hi)
    (fun _ _ ⟨hi, hf⟩ _ => ⟨hi.to_stagePost (fun y => by
      dsimp only [HarvestLeavesCtx.lNodeK, tgt, P]
      rw [Finset.mem_filter]
      exact ⟨fun ⟨ha, hs, hd, _⟩ => ⟨ha, by omega, by omega, hd⟩, fun ⟨ha, h1, h2, hd⟩ =>
        ⟨ha, by omega, hd, (harvest_nodeAt_range hℓ₀ le_rfl (mem_activeAt_iff.mp ha).2).2⟩⟩)
      (fun _ hr => hr), hf⟩)
  refine ⟨⟨hrc_p, (canonical_preForest_ctx h ctx.u_le).w_pos, valLowBitsOf_le_w h ctx.v_lt.le, ?_⟩,
    ?_⟩
  · dsimp only [arg, TreeLayout.leafStageEnv, canonicalEmitCoordEnv, descEnvOf, lfRes, lfSt]
    rwa [show tl.mm.w = w from rfl, show tl.dfs.depth = P.depth from rfl, hr_r, hs_r,
      harvestLowMaskProg_eq_pure, clientResult_pure, clientState_pure]
  · dsimp only [harvestLeavesGenProg, harvestLeavesCost, arg, TreeLayout.leafStageEnv,
      canonicalEmitCoordEnv, descEnvOf]
    refine hrc_eq.call_eq (Set.empty_subset _) ?_
    rwa [harvestLowMaskProg_eq_pure, pure_bind]
end LeafSpec

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

/-- Unconditional `w = 16` witness for `unrankChooseProg` (`U' = 4, n' = 2`: `k = 0`,
`k = n' - 1 = 1`, and `remRank = 0`) and `harvestLowMaskProg` (`lv = 0`, `lv = w = 16`). -/
private example :
    let mem (a : ℕ) := if a = 0 then 4097 else if a = 1 then 8449
      else if a = 2 then 13073 else if a = 3 then 1601 else 0
    let s : Memory.State := ⟨mem, 16⟩
    let mkA (rK rR : ℕ) : UnrankChooseArgs := ⟨0, 16, 0, 4, 2, 4, 2, rK, rR⟩
    (UnrankChoosePre 16 (mkA 2 1) s ∧
      Memory.FramedTriple 16 s (unrankChooseProg (mkA 2 1)) 6 ∅ (fun r t => r = (1, 0) ∧ t = s)) ∧
    (UnrankChoosePre 16 (mkA 1 0) s ∧
      Memory.FramedTriple 16 s (unrankChooseProg (mkA 1 0)) 6 ∅ (fun r t => r = (3, 0) ∧ t = s)) ∧
    (UnrankChoosePre 16 (mkA 2 0) s ∧
      Memory.FramedTriple 16 s (unrankChooseProg (mkA 2 0)) 6 ∅ (fun r t => r = (2, 0) ∧ t = s)) ∧
    harvestLowMaskProg 0 = pure 0 ∧ harvestLowMaskProg 16 = pure (2 ^ 16 - 1) ∧
    (0 < 16 ∧ 0 ≤ 16 ∧ 16 ≤ 16) ∧
    RealizesBounded .exact unrankChooseProg encode encode UnrankChoosePre (fun _ _ => 0) ∧
    RealizesBounded .exact harvestLowMaskProg encode encode
      (fun w lv _ => 0 < w ∧ lv ≤ w) (fun _ _ => 0) := by
  intro mem s mkA
  have hch : ∀ m ≤ 4, ∀ j ≤ 2, readBitsAt 0 (0 + (m * (2 + 1) + j) * 4) 4 16 s.mem = m.choose j :=
    fun m hm j hj => (show ∀ (m : Fin 5) (j : Fin 3),
        readBitsAt 0 (0 + (m.val * 3 + j.val) * 4) 4 16 mem = m.val.choose j.val by
      dsimp only [mem]
      decide) ⟨m, Nat.lt_succ_of_le hm⟩ ⟨j, Nat.lt_succ_of_le hj⟩
  have hrun (a b : Fin 4) (hab : a < b) (k : ℕ) (hk : k < 2) (rR rR' : ℕ)
      (hR : (if k = 0 then (3 - a.val).choose 2 + (3 - b.val).choose 1
        else (3 - b.val).choose 1) = rR)
      (hR' : (if k = 0 then (3 - b.val).choose 1 else 0) = rR') :
      UnrankChoosePre 16 (mkA (2 - k) rR) s ∧ Memory.FramedTriple 16 s
        (unrankChooseProg (mkA (2 - k) rR)) 6 ∅
        (fun r t => r = ((if k = 0 then a else b).val, rR') ∧ t = s) := by
    have hS : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab.ne
    have hemb : (fun r : Fin 2 => if r.val = 0 then a else b) =
        ({a, b} : Finset (Fin 4)).orderEmbOfFin hS :=
      Finset.orderEmbOfFin_unique hS
        (fun r => by
          by_cases h0 : r.val = 0 <;>
            simp only [h0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        (fun x y hxy => by
          have ⟨hx, hy⟩ : x.val < y.val ∧ y.val < 2 := ⟨hxy, y.isLt⟩
          rw [ite_eq_left (by omega : x.val = 0), ite_eq_right (by omega : y.val ≠ 0)]
          exact hab)
    have ht2 : unrankTailSum {a, b} hS 2 = 0 :=
      Finset.sum_eq_zero fun r _ => ite_eq_right (Nat.not_le_of_lt r.isLt)
    have ht1 : unrankTailSum {a, b} hS 1 = (3 - b.val).choose 1 := by
      rw [unrankTailSum_step {a, b} hS (by decide : 1 < 2), ht2, Nat.add_zero,
        ← congrFun hemb ⟨1, by decide⟩]
      rfl
    have ht0 : unrankTailSum {a, b} hS 0 = (3 - a.val).choose 2 + (3 - b.val).choose 1 := by
      rw [unrankTailSum_step {a, b} hS (by decide : 0 < 2), ht1, ← congrFun hemb ⟨0, by decide⟩]
      rfl
    have hts : unrankTailSum {a, b} hS k = rR ∧ unrankTailSum {a, b} hS (k + 1) = rR' := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨ht0.trans hR, ht1.trans hR'⟩
      · exact ⟨ht1.trans hR, ht2.trans hR'⟩
    obtain ⟨hp, hft⟩ := unrankChoose_spec (w := 16) (totalBits := 64) (a := mkA (2 - k) rR) (s := s)
      hS hk rfl rfl rfl hts.1.symm (by decide : 1 ≤ 4) (by decide : 4 ≤ 16)
      (by decide : 0 + (4 + 1) * (2 + 1) * 4 ≤ 64) (by decide : 64 < 2 ^ 16)
      (by decide : 0 + packedWords 64 1 16 ≤ 16) hch
    exact ⟨hp, hft.mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ⟨hr.trans (Prod.ext (congrArg Fin.val (congrFun hemb ⟨k, hk⟩).symm) hts.2), ht⟩⟩
  exact ⟨hrun 1 3 (by decide) 0 (by decide) 1 0 (by decide) (by decide),
    hrun 1 3 (by decide) 1 (by decide) 0 0 (by decide) (by decide),
    hrun 2 3 (by decide) 0 (by decide) 0 0 (by decide) (by decide),
    harvestLowMaskProg_eq_pure 0, harvestLowMaskProg_eq_pure 16, by decide,
    realizesBounded_unrankChoose, realizesBounded_harvestLowMask⟩

/-- Canonical `V = 2` witness via `Ops.exists_validRegime_three_le_depth`, unconditional for
`2 < 2 ^ w`, `realizesBounded_harvestLeaves`, and `LeafHarvestFrame.to_coreModifies` at
`stageVals = 0, 1`, and conditional on `HarvestLeavesCtx` for `harvestLeaves_spec` composed with
`harvestFootprint_preserves_rootSubtree`, `_pool`, and `_pot`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L
      let P := canonicalSchedule h
      let h1d := Nat.one_le_of_lt P.two_le_depth
      let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let sZ : Memory.State := ⟨fun _ => 0, 0 + totalSpaceWords h w⟩
      let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
      let loL := leafSlotsBaseOffOf h + subtreeBase P 1 0 P.depth * stride
      let vp := (rootPoolEnv (canonicalTreeLayout h w 0).fe).valPoolBitOff
      3 ≤ P.depth ∧ 2 < 2 ^ w ∧
      RealizesBounded .exact harvestLeavesGenProg encode encode HarvestLeavesPre (fun _ _ => 0) ∧
      ModifiesStore (harvestFootprint ∅) (coreView h w 0 sZ.mem) (coreView h w 0 sZ.mem) ∧
      ModifiesStore (harvestFootprint
          (Set.Ico (loL - vp) (loL + subtreeCount P 1 P.depth * stride - vp)))
        (coreView h w 0 sZ.mem) (coreView h w 0 sZ.mem) ∧
      ∀ (tc : ℕ) (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
        (st : P.TreeState) (row cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (seeds : P.SeedAssignment)
        (S_dom : Finset (Fin P.paddedUniv)) (sl : Fin P.paddedUniv → ℕ)
        (valOf : Fin P.paddedUniv → Fin P.valBound) (s₀ : Memory.State),
        let tgt := (seeds.activeAt S_dom 1 h1d u₁).filter fun x =>
          P.depth ≤ sl x ∧ sl x < P.depth + 1 ∧ x ∉ (∅ : Finset (Fin P.paddedUniv))
        HarvestLeavesCtx h w 0 1 tc 3 0 0 le_rfl h1d scheme st row s₀.mem seeds u₁ S_dom ∅ sl
          valOf [] s₀ →
        SharedRootPoolRep h w cnts vals (coreView h w 0 s₀.mem .rootPoolDir)
          ((rootPoolValSpan h).get (coreView h w 0 s₀.mem)) →
        (∃ res s',
          HarvestStagePost h w 0 1 h1d 0 0 P.depth (P.depth + 1) (0 ≠ 0) seeds u₁ tgt
            valOf [] s₀ res s' ∧
          RootSubtreeRep P w scheme st u₁ tc
            ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w 0 s'.mem)) row ∧
          SharedRootPoolRep h w cnts vals (coreView h w 0 s'.mem .rootPoolDir)
            ((rootPoolValSpan h).get (coreView h w 0 s'.mem)) ∧
          rootForestPot (canonicalTreeLayout h w 0).fe s'.mem =
            rootForestPot (canonicalTreeLayout h w 0).fe s₀.mem) ∧
        (∃ res s',
          HarvestStagePost h w 0 1 h1d 0 0 P.depth (P.depth + 1) (1 ≠ 0) seeds u₁ tgt
            valOf [] s₀ res s' ∧
          SharedRootPoolRep h w cnts vals (coreView h w 0 s'.mem .rootPoolDir)
            ((rootPoolValSpan h).get (coreView h w 0 s'.mem)) ∧
          rootForestPot (canonicalTreeLayout h w 0).fe s'.mem =
            rootForestPot (canonicalTreeLayout h w 0).fe s₀.mem) := by
  obtain ⟨L, h, hd3⟩ := exists_validRegime_three_le_depth
  let w := 2 * L
  let P := canonicalSchedule h
  let h1d := Nat.one_le_of_lt P.two_le_depth
  let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let sZ : Memory.State := ⟨fun _ => 0, 0 + totalSpaceWords h w⟩
  have hcm (sv : ℕ) := LeafHarvestFrame.to_coreModifies (h := h) (w := w) (base := 0) (ℓ₀ := 1)
    (u₀ := 0) (stageVals := sv) (e₀ := 0) (e₁ := 0) (s₀ := sZ) (s' := sZ)
    (fun _ _ _ _ => rfl) (Memory.Modifies.refl _ sZ) le_rfl (Nat.zero_le _)
    (fun _ => ⟨h1d, u₁.isLt⟩)
  refine ⟨L, h, hd3, lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
      (Nat.pow_le_pow_right Nat.two_pos (canonical_preForest_ctx (w := w) h le_rfl).two_le_w),
    realizesBounded_harvestLeaves, hcm 0, hcm 1,
    fun tc scheme st row cnts vals seeds S_dom sl valOf s₀ ctx hpool => ?_⟩
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let loL := leafSlotsBaseOffOf h + subtreeBase P 1 0 P.depth * stride
  let vp := (rootPoolEnv (canonicalTreeLayout h w 0).fe).valPoolBitOff
  let tgt := (seeds.activeAt S_dom 1 h1d u₁).filter fun x =>
    P.depth ≤ sl x ∧ sl x < P.depth + 1 ∧ x ∉ (∅ : Finset (Fin P.paddedUniv))
  have hgo (sv : ℕ) : ∃ res s',
      HarvestStagePost h w 0 1 h1d 0 0 P.depth (P.depth + 1) (sv ≠ 0) seeds u₁ tgt
        valOf [] s₀ res s' ∧
      ModifiesStore (harvestFootprint (if sv = 0 then ∅
        else Set.Ico (loL - vp) (loL + subtreeCount P 1 P.depth * stride - vp)))
        (coreView h w 0 s₀.mem) (coreView h w 0 s'.mem) := by
    obtain ⟨_, hft⟩ := harvestLeaves_spec 0 sv ctx
    obtain ⟨res, s', _, _, _, hmod, hp, hwin⟩ := hft.exists_eq
    obtain ⟨_, hl, nk, _, hfs, _, _⟩ := hp.emitted
    have hc := congrArg Finset.card hfs
    rw [List.toFinset_card_of_nodup nk, List.length_map] at hc
    exact ⟨res, s', hp, hwin.to_coreModifies hmod ctx.frontier_le
      (hl.trans_le ((Nat.add_le_add_left hc.le _).trans ctx.emit_cap)) (fun _ => ⟨h1d, u₁.isLt⟩)⟩
  obtain ⟨r₀, s₀', hp0, hm0⟩ := hgo 0
  obtain ⟨r₁, s₁', hp1, hm1⟩ := hgo 1
  obtain ⟨hdp0, hds0⟩ := leafHarvest_valBits_disjoint h (w := w) (base := 0) h1d u₁ 0
  obtain ⟨hdp1, _⟩ := leafHarvest_valBits_disjoint h (w := w) (base := 0) h1d u₁ 1
  exact ⟨⟨r₀, s₀', hp0, harvestFootprint_preserves_rootSubtree (Or.inl rfl) hm0
      (fun j h2 hjd v _ => hds0 j h2 hjd v (Or.inl rfl))
      (by simpa only [TreeSchedule.ancestorAt_refl] using ctx.subtree_rep),
    harvestFootprint_preserves_pool hm0 hdp0 hpool,
    harvestFootprint_preserves_pot le_rfl le_rfl hm0⟩,
    ⟨r₁, s₁', hp1, harvestFootprint_preserves_pool hm1 hdp1 hpool,
    harvestFootprint_preserves_pot le_rfl le_rfl hm1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
