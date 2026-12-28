/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Insert
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Space

/-!
# Closed Non-Vacuity Tests for `RootStorage`

Exercises the six `SubconstantRedundancy.RootStorage` modules (`Base`, `Query`, `Init`, `Compact`,
`Insert`, and `Delete`) toward `#5349` ([LiLiangYuZhou2024]) on the shared
`CslibFrontierTests.SubconstantParams.sublinearRegimeOf` fixture (`n = thresholdN 1 1`,
`U = n ^ 2`, `R = 2 ^ (thresholdLogN 1 1 - 2)`, varying only `V`):

* `test_rootStorage_base_fixed_width`: fixed-width `w = 4 * thresholdLogN 1 1` (`V = 1`)
  instantiation of `canonicalRootForestEnv_valid`, `RootForestEnvValid.slice`,
  `RootForestEnvValid.pool`, `rootForestBits_le_allRootTablesBits_add`,
  empty `RootStorageRep`, and zero root counts on zero-initialized memory (using
  `Layout.fits_layoutTotalBits_and_space` for the word-fit bound);
* `test_rootStorage_query_overwrite`: `V = 2` empty-forest `rootQueryGenProg_framedTriple`,
  `rootOverwriteGenProg_framedTriple`, and `RootStorageRep.count_eq_card_dom` via
  the shared zero-state helpers `exists_valid_rootForest_state` and `rootStorageRep_empty_zero`;
* `test_rootStorage_init_clear`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootClearOneGenProg_framedTriple`;
* `test_rootStorage_compact`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootCompactIfFull_framedTriple`;
* `test_rootStorage_insert`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootInsertGenProg_framedTriple`;
* `test_rootStorage_delete`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootDeleteGenProg_framedTriple`;
* `test_rootStorage_overflow_bucket`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `poolPushBack_framedTriple` and `poolReadVal_framedTriple` on every overflow bucket
  `u ∈ [fe.numRoots, 2 * fe.numRoots)`;
* `test_rootStorage_insert_freshness_boundary`, `test_rootStorage_insert_quotUniv_boundary`, and
  `test_rootStorage_overwrite_quotUniv_boundary`: closed positive and negative boundary witnesses
  isolating key freshness (`rootMapOf fe s.mem a.rootIdx a.key = none`) on `RootInsertPre` and the
  canonical quotient bound (`quot < (canonicalSchedule h).quotUniv 1`) on both `RootInsertPre` and
  `RootOverwritePre`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open CslibFrontierTests.SubconstantParams
open Finset

/-- Zero-initialized memory satisfies `RootStorageRep` for the all-empty level-1 root forest of any
`ValidRegime` and any `(w, streamBase, forestBitOff)`. -/
private theorem rootStorageRep_empty_zero {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase forestBitOff : ℕ) :
    RootStorageRep h (canonicalRootForestEnv h w streamBase forestBitOff)
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos) (fun _ => 0) := by
  set fe := canonicalRootForestEnv h w streamBase forestBitOff
  have hmem0 : ∀ b o k w', readBitsAt b o k w' (fun _ => 0) = 0 := fun _ _ _ _ => by
    rw [readBitsAt]
    exact readBitSlice_zero rfl rfl
  have hnot0 : ∀ b o k w' x, ¬ x < readBitsAt b o k w' (fun _ => 0) :=
    fun _ _ _ _ _ hx => Nat.not_lt_zero _ (hmem0 _ _ _ _ ▸ hx)
  have hc0 : rootCountsOf fe (fun _ => 0) = fun _ => 0 :=
    funext fun _ => by simp only [rootCountsOf, readRootCount, hmem0, ite_self]
  have hrm0 : ∀ u k, rootMapOf fe (fun _ => 0) u k = none := fun _ _ => by
    simp only [rootMapOf, rootMapPrefix, readRootCount, hmem0, List.range_zero, List.find?_nil]
  have hK : 0 < 2 * (rootPoolEnv fe).slabSize := by
    dsimp only [rootPoolEnv, fe, canonicalRootForestEnv, TreeSchedule.rootSlabSize]
    exact Nat.mul_pos Nat.two_pos (Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega)))
  have hpool0 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe (fun _ => 0))
      (fun _ _ => 0) (fun _ => 0) := by
    rw [hc0]
    exact ⟨by simp only [sum_const_zero, Nat.zero_le],
      by simp only [readDirField, hmem0, Nat.zero_mul, Nat.add_zero, sum_const_zero],
      fun _ _ => ⟨Nat.zero_le _, by simp only [readDirField, hmem0, Nat.zero_mul, le_refl],
        by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hK,
        fun _ hk => (Nat.not_lt_zero _ hk).elim⟩,
      fun _ _ _ hj => (hnot0 _ _ _ _ _ hj).elim, fun _ hps => (hnot0 _ _ _ _ _ hps).elim,
      fun _ _ _ hord => (Nat.not_lt_zero _ (by
        simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hord)).elim,
      fun _ hpt => (hnot0 _ _ _ _ _ hpt).elim⟩
  exact ⟨fun _ _ => 0,
    ⟨rfl, hpool0, fun _ _ => by simp only [readRootInsCount, hmem0, Nat.zero_le],
      fun _ _ _ hi => (hnot0 _ _ _ _ _ hi).elim, fun _ _ _ hi _ _ => (hnot0 _ _ _ _ _ hi).elim,
      fun _ _ => Or.inl ⟨by simp only [extractBTreeSlice, hmem0], funext (hrm0 _)⟩⟩,
    fun _ _ => by simp only [StorageTable.query_empty, Option.map_none, hrm0]⟩

/-- Every `ValidRegime` admits a word width `w`, bitstream capacity `totalBits`, and
zero-initialized `Memory.WellFormed` state validating `canonicalRootForestEnv h w 0 0`. -/
private theorem exists_valid_rootForest_state {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    ∃ (w totalBits : ℕ) (s : Memory.State),
      s.mem = (fun _ => 0) ∧ Memory.WellFormed w s ∧
      RootForestEnvValid w totalBits V (canonicalRootForestEnv h w 0 0) s := by
  let totalBits := rootForestBits (canonicalRootForestEnv h 0 0 0) + 1
  let c := Nat.clog 2 totalBits
  let w := max (max (Nat.clog 2 U) (Nat.clog 2 V)) (c + 3)
  let s : Memory.State := ⟨fun _ => 0, packedWords totalBits 1 w⟩
  have hfit (x : ℕ) (hx : Nat.clog 2 x ≤ w) : x ≤ 2 ^ w :=
    (Nat.le_pow_clog Nat.one_lt_two x).trans (Nat.pow_le_pow_right Nat.two_pos hx)
  have hv := canonicalRootForestEnv_valid h (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (hfit U ((le_max_left _ _).trans (le_max_left _ _)))
    (hfit V ((le_max_right _ _).trans (le_max_left _ _)))
    ((Nat.zero_add _).trans_lt (Nat.lt_succ_self _))
    (hfit totalBits ((Nat.le_add_right c 3).trans (le_max_right _ _)))
    (Nat.zero_add _).le
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge
  have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits + 1 :=
    (Nat.div_le_div_right (by omega : totalBits * 1 + w - 1 ≤ totalBits + w)).trans
      ((Nat.add_div_right totalBits hw_pos).le.trans
        (Nat.add_le_add_right (Nat.div_le_self _ _) 1))
  have hc : totalBits ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two totalBits
  have hc_pos : 1 ≤ 2 ^ c := Nat.two_pow_pos c
  have h8 : 2 ^ c * 8 ≤ 2 ^ w :=
    Nat.pow_add 2 c 3 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
  have hfr : packedWords totalBits 1 w < 2 ^ w := by
    dsimp only [packedWords]
    omega
  exact ⟨w, totalBits, s, rfl, ⟨hfr, fun _ => Nat.two_pow_pos w⟩, hv⟩

/-- Fixed-width (`w = 4 * thresholdLogN 1 1`, `V = 1`) witness instantiating
`canonicalRootForestEnv_valid`, `RootForestEnvValid.slice`, `RootForestEnvValid.pool`,
`rootForestBits_le_allRootTablesBits_add`, empty `RootStorageRep`, and zero root counts on
zero-initialized memory. -/
theorem test_rootStorage_base_fixed_width :
    let h := sublinearRegimeOf (V := 1) le_rfl
    let w := 4 * thresholdLogN 1 1
    let fe := canonicalRootForestEnv h w 0 0
    ∃ totalBits s,
      RootForestEnvValid w totalBits 1 fe s ∧
      BTreeEnvValid w totalBits fe.nSlice (rootSliceEnv fe 0) s ∧
      RootPoolEnvValid w totalBits 1 (rootPoolEnv fe) ∧
      rootForestBits fe ≤
        (canonicalSchedule h).allRootTablesBits + 52000 * 2 ^ (thresholdLogN 1 1 - 2) ∧
      RootStorageRep h fe
        (fun _ => StorageTable.empty ((canonicalSchedule h).idBits 1)
          ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv_pos 1)
          (canonicalSchedule h).val_pos) (fun _ => 0) ∧
      ∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
        readRootCount fe (fun _ => 0) u₁.val = 0 := by
  intro h w fe
  have hfitU : thresholdN 1 1 ^ 2 ≤ 2 ^ w := by
    rw [thresholdN_eq 1 1, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  obtain ⟨_, hfit_tb, _⟩ := Layout.fits_layoutTotalBits_and_space h hfitU Nat.one_le_two_pow
  have hrf_eq : rootForestBits fe =
      rootForestBits (canonicalRootForestEnv h 0 0
        (Layout.forestBitOffOf (canonicalSchedule h))) := rfl
  have hrf_lt : 0 + rootForestBits fe < Layout.layoutTotalBits h := by
    dsimp only [Layout.layoutTotalBits, Layout.leafSlotsBaseOffOf, Layout.payloadBaseOffOf]
    rw [hrf_eq]
    omega
  let s : Memory.State := ⟨fun _ => 0, packedWords (Layout.layoutTotalBits h) 1 w⟩
  have hv := canonicalRootForestEnv_valid h (totalBits := Layout.layoutTotalBits h)
    (streamBase := 0) (forestBitOff := 0) (s := s) hfitU Nat.one_le_two_pow hrf_lt
    (Nat.le_of_lt hfit_tb) (Nat.zero_add _).le
  exact ⟨Layout.layoutTotalBits h, s, hv, hv.slice hv.numRoots_pos, hv.pool,
    rootForestBits_le_allRootTablesBits_add h, rootStorageRep_empty_zero h w 0 0,
    fun _ => by
      rw [readRootCount, readBitsAt]
      exact readBitSlice_zero rfl rfl⟩

/-- Closed `V = 2` witness exercising `RootStorageRep.count_eq_card_dom`,
`rootQueryGenProg_framedTriple`, and `rootOverwriteGenProg_framedTriple` on an empty forest. -/
theorem test_rootStorage_query_overwrite :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      let tbl : Fin ((canonicalSchedule hreg).numNodes 1) →
          StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
            ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      RootStorageRep hreg fe tbl s.mem ∧
      readRootCount fe s.mem 0 = (tbl u0).tableMeta.dom.card ∧
      Memory.FramedTriple w s (rootQueryGenProg (fe, (u0.val, k0.val))) 270 ∅
        (fun res t => t = s ∧ res = ⟨0, 0, 0⟩) ∧
      Memory.FramedTriple w s
        (rootOverwriteGenProg (fe, ⟨u0.val, k0.val, 0, 0⟩)) 274
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t =>
          Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
          rootForestPot fe t.mem = rootForestPot fe s.mem ∧
          RootStorageRep hreg fe tbl t.mem) := by
  let hreg := sublinearRegimeOf (V := 2) (by decide)
  obtain ⟨w, totalBits, s, hs0, hwf, hv⟩ := exists_valid_rootForest_state hreg
  have hrep : RootStorageRep hreg (canonicalRootForestEnv hreg w 0 0)
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
        (canonicalSchedule hreg).val_pos) s.mem := by
    rw [hs0]
    exact rootStorageRep_empty_zero hreg w 0 0
  let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
    ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
  let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let qv : Fin ((canonicalSchedule hreg).quotUniv 1) × Fin (canonicalSchedule hreg).valBound :=
    (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩,
      ⟨0, (canonicalSchedule_valBound hreg).symm ▸ Nat.two_pos⟩)
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide, hrep,
    hrep.count_eq_card_dom u0,
    (rootQueryGenProg_framedTriple hv hrep u0 k0).mono le_rfl fun _ _ ⟨ht, hres⟩ =>
      ⟨ht, by simpa only [StorageTable.query_empty] using hres⟩,
    (rootOverwriteGenProg_framedTriple hv hwf hrep u0 k0 qv).mono le_rfl
      fun _ _ ⟨hwf', hfr', hpot', hrep', _⟩ => ⟨hwf', hfr', hpot', by
        simpa only [StorageTable.dom_empty, notMem_empty, dite_false,
          Function.update_eq_self] using hrep'⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootClearOneGenProg_framedTriple`. -/
theorem test_rootStorage_init_clear :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      2 ≤ fe.slabSize ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (24 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        Memory.WellFormed w t₁ ∧
        t₁.frontier = s.frontier ∧
        rootForestPot fe t₁.mem = 0 ∧
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootClearOneGenProg (fe, u0.val))
          ((36 * fe.slabSize + 12) * (emptyTbls u0).tableMeta.dom.card + 14)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
          Memory.WellFormed w t₂ ∧
          t₂.frontier = s.frontier ∧
          memoryCost (rootClearOneGenProg (fe, u0.val)) t₁ + rootForestPot fe t₂.mem ≤ 14 ∧
          RootStorageRep hreg fe (Function.update emptyTbls u0 (emptyTbls u0)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  have h2c : 2 ≤ Nat.clog 2 ((canonicalSchedule hreg).cap + 2) :=
    (show 2 ≤ Nat.clog 2 (2 ^ 2) from (Nat.clog_pow 2 2 Nat.one_lt_two).ge).trans
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (canonicalSchedule hreg).two_le_cap 2))
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s,
    (Nat.lt_succ_self 1).trans (Nat.lt_succ_self 2), hv.numRoots_pos,
    (Nat.le_add_left 2 2).trans (Nat.pow_le_pow_left h2c 2),
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ => ⟨hwf1, hfr1, hpot1, hrep1,
        (rootClearOneGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
          ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩).mono le_rfl
          fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
            rw [hpot1, StorageTable.dom_empty, Finset.card_empty] at hpot2
            exact hpot2, hrep2⟩⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootCompactIfFull_framedTriple`. -/
theorem test_rootStorage_compact :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      1 ≤ (canonicalSchedule hreg).tableCap 1 ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (24 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootCompactIfFullGenProg (fe, u0.val))
          (2362 * fe.tableCap1 + 16)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun insCnt₁ t₂ =>
          Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧
          insCnt₁ < 2 * fe.tableCap1 ∧
          memoryCost (rootCompactIfFullGenProg (fe, u0.val)) t₁ +
            2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe t₂.mem u ≤ 4 ∧
          RootStorageRep hreg fe emptyTbls t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide,
    hv.numRoots_pos, (canonical_root_caps_pos hreg).1,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, ⟨vals, hcore1, hq1⟩, _⟩ => ?_⟩
  refine ⟨⟨vals, hcore1, hq1⟩, (rootCompactIfFull_framedTriple (hv.of_frontier hfr1.ge) hwf1
    hcore1 ((canonicalSchedule hreg).numNodes_pos 1)).mono le_rfl
    fun insCnt₁ t₂ ⟨hwf2, hfr2, _, hins_lt, hpot2, hcore2, _, _, hmap2, _, _, _⟩ => ?_⟩
  have hsum1 : (∑ u ∈ range (canonicalRootForestEnv hreg w 0 0).numRoots,
      readRootInsCount (canonicalRootForestEnv hreg w 0 0) t₁.mem u) = 0 := by
    dsimp only [rootForestPot] at hpot1
    exact (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hpot1).2).resolve_left (by decide)
  rw [hsum1, Nat.mul_zero, Nat.zero_add] at hpot2
  refine ⟨hwf2, hfr2.trans hfr1, hins_lt, hpot2, ⟨vals, hcore2, fun u' k' => ?_⟩⟩
  have hm := hq1 u' k'
  rw [StorageTable.query_empty, Option.map_none] at hm
  rw [hmap2 u'.val (hcore1.fe_eq ▸ u'.isLt), Option.map_eq_none_iff.mp hm.symm,
    StorageTable.query_empty, Option.map_none, Option.map_none]

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootInsertGenProg_framedTriple`. -/
theorem test_rootStorage_insert :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      ∃ (_ : 1 < V),
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      1 ≤ (canonicalSchedule hreg).tableCap 1 ∧
      1 ≤ (canonicalSchedule hreg).rootValPoolCap ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      let qv0 : Fin ((canonicalSchedule hreg).quotUniv 1) × Fin (canonicalSchedule hreg).valBound :=
        (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩, ⟨1, by
          have := canonicalSchedule_valBound hreg
          omega⟩)
      Memory.FramedTriple w s (rootInitAllGenProg fe) (24 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        ∃ (hcap_u : (emptyTbls u0).tableMeta.dom.card < (canonicalSchedule hreg).tableCap 1)
          (hk_fr : k0 ∉ (emptyTbls u0).tableMeta.dom),
          Memory.FramedTriple w t₁
            (rootInsertGenProg (fe, ⟨u0.val, k0.val, qv0.1.val, qv0.2.val⟩))
            (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
            (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
            Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧
            memoryCost (rootInsertGenProg (fe, ⟨u0.val, k0.val, qv0.1.val, qv0.2.val⟩)) t₁ +
              rootForestPot fe t₂.mem ≤ 5100 ∧
            RootStorageRep hreg fe (Function.update emptyTbls u0
              ((emptyTbls u0).insert k0 qv0 hcap_u hk_fr)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  obtain ⟨htc_pos, hpool_pos⟩ := canonical_root_caps_pos hreg
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide,
    hv.numRoots_pos, htc_pos, hpool_pos, (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ =>
        have hcard := by
          simpa only [StorageTable.dom_empty, Finset.card_empty] using
            Nat.lt_of_lt_of_le Nat.zero_lt_one htc_pos
        have hfr := by
          simp only [StorageTable.dom_empty, Finset.notMem_empty, not_false_eq_true]
        ⟨hrep1, hcard, hfr,
          (rootInsertGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
            ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩
            (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩,
              ⟨1, (canonicalSchedule_valBound hreg).symm ▸ by decide⟩)
            hcard hfr (by simpa only [StorageTable.dom_empty, Finset.card_empty,
              Finset.sum_const_zero, zero_add] using hpool_pos)).mono le_rfl
            fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
              rw [hpot1, Nat.zero_add] at hpot2
              exact hpot2, hrep2⟩⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootDeleteGenProg_framedTriple`. -/
theorem test_rootStorage_delete :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      let emptyTbls := fun (_ : Fin ((canonicalSchedule hreg).numNodes 1)) =>
        StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (24 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootDeleteGenProg (fe, (u0.val, k0.val)))
          (36 * fe.slabSize + 852)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun res t₂ =>
          Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧ res = ⟨0, 0, 0⟩ ∧
          memoryCost (rootDeleteGenProg (fe, (u0.val, k0.val))) t₁ + rootForestPot fe t₂.mem ≤
            rootForestPot fe t₁.mem + 1044 ∧
          RootStorageRep hreg fe (Function.update emptyTbls u0
            ((emptyTbls u0).delete k0)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide, hv.numRoots_pos,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl fun _ t₁ ⟨hwf1, hfr1, _, hrep1, _⟩ =>
      ⟨hrep1, (rootDeleteGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩).mono le_rfl
        fun res t₂ ⟨hwf2, hfr2, hres, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
          simpa only [StorageTable.query_empty] using hres, hpot2, hrep2⟩⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`poolPushBack_framedTriple` and `poolReadVal_framedTriple` on every overflow bucket
`u ∈ [fe.numRoots, 2 * fe.numRoots)` (including `fe.numRoots` and `2 * fe.numRoots - 1`), while
preserving `rootCountsOf` and leaving `poolCap` unchanged. -/
theorem test_rootStorage_overflow_bucket :
    let hreg := sublinearRegimeOf (V := 3) (by decide)
    ∃ (w totalBits : ℕ) (s : Memory.State),
      let fe := canonicalRootForestEnv hreg w 0 0
      let pe := rootPoolEnv fe
      pe.numRoots = 2 * fe.numRoots ∧
      pe.poolCap = fe.poolCap ∧
      0 < fe.numRoots ∧
      Memory.FramedTriple w s (rootInitAllGenProg fe) (24 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        ∀ u, fe.numRoots ≤ u → u < 2 * fe.numRoots →
          rootCountsOf fe t₁.mem u = 0 ∧
          Memory.FramedTriple w t₁ (poolPushBackGenProg (pe, (u, (0, 2))))
            (46 * fe.slabSize + 46)
            (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
            Memory.WellFormed w t₂ ∧
            t₂.frontier = s.frontier ∧
            rootCountsOf fe t₂.mem = rootCountsOf fe t₁.mem ∧
            Memory.FramedTriple w t₂ (poolReadValGenProg (pe, (u, 0))) 6 ∅
              (fun r t₃ => r = 2 ∧ t₃ = t₂) := by
  intro hreg
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  obtain ⟨htc_pos, hpool_pos⟩ := canonical_root_caps_pos hreg
  refine ⟨w, totalBits, s, rfl, rfl, hv.numRoots_pos,
    (rootInitAllGenProg_framedTriple (h := hreg) hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, _, hrep1, _⟩ u hge hlt => ?_⟩
  have hv1 := hv.of_frontier hfr1.ge
  have ⟨_, hcore1, _⟩ := hrep1
  have hcnt0 : ∀ v : ℕ, rootCountsOf (canonicalRootForestEnv hreg w 0 0) t₁.mem v = 0 :=
    fun v => if hv_lt : v < (canonicalRootForestEnv hreg w 0 0).numRoots then by
        rw [rootCountsOf, ite_eq_left hv_lt, hrep1.count_eq_card_dom ⟨v, hv_lt⟩,
          StorageTable.dom_empty, Finset.card_empty]
      else ite_eq_right hv_lt
  refine ⟨ite_eq_right (Nat.not_lt_of_ge hge),
    (poolPushBack_framedTriple (u₁ := u) (count_b := 0) (val := 2)
      hv1.pool hwf1 hv1.frontier_le (rootPoolPtrBounds_of_valid hv1) hcore1.pool
      hlt (hcnt0 u).symm htc_pos
      (by
        simp only [hcnt0, Finset.sum_const_zero, Nat.zero_add]
        exact hpool_pos)
      (by decide)).mono le_rfl fun _ t₂ ⟨hfr2, hwf2, _, hpool2, hout2⟩ => ?_⟩
  have hv2 := hv1.of_frontier hfr2.ge
  obtain ⟨hcnt_eq, _, _, _⟩ :=
    pool_write_frame hv1.w_eq fun o wd _ hb => hout2 o wd (Or.inl hb)
  exact ⟨hwf2, hfr2.trans hfr1, hcnt_eq,
    (poolReadVal_framedTriple (idx := 0) hv2.pool hv2.frontier_le hpool2 hlt
      (by simpa only [Function.update_self] using Nat.zero_lt_one)).mono le_rfl
      fun _ _ ⟨hr, ht⟩ => ⟨by simpa only [Function.update_self] using hr, ht⟩⟩

/-- Both `tableCap 1` and `rootValPoolCap` are at least `2` in every `ValidRegime`. -/
private theorem two_le_root_caps_of_regime {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 ≤ (canonicalSchedule h).tableCap 1 ∧ 2 ≤ (canonicalSchedule h).rootValPoolCap := by
  let P := canonicalSchedule h
  have h2d := P.two_le_depth
  have h1d : 1 < P.depth := Nat.lt_of_lt_of_le Nat.one_lt_two h2d
  have h256 : 2 ^ 3 ≤ (256 ^ 9) ^ 2 := by
    calc 2 ^ 3 ≤ 256 ^ 1 := by omega
      _ ≤ 256 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (256 ^ 9) ^ 2 := by rw [← Nat.pow_mul]
  have hd (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) : 2 ≤ P.delta ℓ := by
    have hnf : 256 ^ 9 ≤ P.nFloor ℓ :=
      (canonicalSchedule_nFloor_eq h ℓ).symm ▸
        canonical_nFloor_ge_pow_256 h ((canonicalSchedule_depth h).symm ▸ hℓ)
    rw [canonicalSchedule_delta_eq h ℓ, delta, ← canonicalSchedule_nFloor_eq h ℓ,
      Nat.le_nthRoot_iff (by decide : 3 ≠ 0)]
    exact h256.trans (Nat.pow_le_pow_left hnf 2)
  have hd1 := hd 1 h1d.le
  have hd2 := hd 2 h2d
  have htc : 2 ≤ P.tableCap 1 := by
    have hbf_le : P.branchFactor 1 * P.nLow 2 ≤ P.nFloor 1 :=
      (Nat.mul_le_mul_left _ (Nat.sub_le (P.nFloor 2) (P.delta 2))).trans (P.nFloor_step_le 1 h1d)
    have htc_eq : P.tableCap 1 = P.nFloor 1 + P.delta 1 - P.branchFactor 1 * P.nLow 2 := by
      simp only [TreeSchedule.tableCap, ↓reduceIte, P.nHigh_one]
    omega
  have hlow2 : P.nLow 2 + 2 ≤ P.nFloor 2 := by
    have hlt : P.delta 2 < P.nFloor 2 := P.delta_lt_nFloor 2 (by decide) h2d
    have hnl : P.nLow 2 = P.nFloor 2 - P.delta 2 := rfl
    omega
  have hpool : 2 ≤ P.rootValPoolCap := by
    have hmul : P.numNodes 2 * P.nLow 2 + 2 ≤ P.cap :=
      ((Nat.add_le_add_left (Nat.le_mul_of_pos_left 2 (P.numNodes_pos 2)) _).trans_eq
        (Nat.mul_add _ _ _).symm).trans
        ((Nat.mul_le_mul_left _ hlow2).trans (P.numNodes_mul_nFloor_le_cap h2d))
    have hrp : P.rootValPoolCap = P.cap - P.numNodes 2 * P.nLow 2 := rfl
    omega
  exact ⟨htc, hpool⟩

/-- Construct initialized empty (`t₁`) and single-entry (`t₂`, with key `0` in root `0`) valid
`RootStorageRep` states for any `V = 3` `ValidRegime` with capacities `≥ 2`. -/
private theorem init_and_insert_k0_state {U n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U 3 n R p_min q_min p_max q_max)
    (htc2 : 2 ≤ (canonicalSchedule h).tableCap 1)
    (hpool2 : 2 ≤ (canonicalSchedule h).rootValPoolCap) :
    ∃ (w totalBits : ℕ) (t₁ t₂ : Memory.State) (vals₁ vals₂ : ℕ → ℕ → ℕ)
      (tbls₁ tbls₂ :
        Fin ((canonicalSchedule h).numNodes 1) →
          StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
            ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound),
      let fe := canonicalRootForestEnv h w 0 0
      let u0 : Fin ((canonicalSchedule h).numNodes 1) :=
        ⟨0, (canonicalSchedule h).numNodes_pos 1⟩
      Memory.WellFormed w t₁ ∧ RootForestEnvValid w totalBits 3 fe t₁ ∧
      RootForestCoreRep h fe vals₁ t₁.mem ∧ RootStorageRep h fe tbls₁ t₁.mem ∧
      readRootCount fe t₁.mem u0.val = 0 ∧ rootMapOf fe t₁.mem u0.val 0 = none ∧
      (tbls₁ u0).tableMeta.dom = ∅ ∧
      (∑ u : Fin ((canonicalSchedule h).numNodes 1), (tbls₁ u).tableMeta.dom.card) = 0 ∧
      (∑ u ∈ range fe.numRoots, rootCountsOf fe t₁.mem u) + 1 ≤ fe.poolCap ∧
      Memory.WellFormed w t₂ ∧ RootForestEnvValid w totalBits 3 fe t₂ ∧
      RootForestCoreRep h fe vals₂ t₂.mem ∧ RootStorageRep h fe tbls₂ t₂.mem ∧
      readRootCount fe t₂.mem u0.val = 1 ∧ rootMapOf fe t₂.mem u0.val 0 = some 0 ∧
      (tbls₂ u0).tableMeta.dom = {⟨0, Nat.two_pow_pos _⟩} ∧
      (∑ u : Fin ((canonicalSchedule h).numNodes 1), (tbls₂ u).tableMeta.dom.card) = 1 ∧
      (∑ u ∈ range fe.numRoots, rootCountsOf fe t₂.mem u) + 1 ≤ fe.poolCap := by
  obtain ⟨w, totalBits, s₀, _, hwf₀, hv₀⟩ := exists_valid_rootForest_state h
  let fe := canonicalRootForestEnv h w 0 0
  let P := canonicalSchedule h
  let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let k0 : Fin (2 ^ P.idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let qv1 : Fin (P.quotUniv 1) × Fin P.valBound :=
    (⟨0, P.quotUniv_pos 1⟩, ⟨1, (canonicalSchedule_valBound h).symm ▸ by decide⟩)
  let tbls₁ : Fin (P.numNodes 1) →
      StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound :=
    fun _ => StorageTable.empty _ _ (P.quotUniv_pos 1) P.val_pos
  obtain ⟨hwf₁, hfr₁, _, hrep₁, _⟩ := (rootInitAllGenProg_framedTriple hv₀ hwf₀ rfl).post
  set t₁ := (Memory.spec w).clientState s₀ (rootInitAllGenProg fe)
  have hv₁ : RootForestEnvValid w totalBits 3 fe t₁ := hv₀.of_frontier hfr₁.ge
  have hcnt₁ : readRootCount fe t₁.mem u0.val = 0 :=
    (hrep₁.count_eq_card_dom u0).trans (card_eq_zero.mpr (StorageTable.dom_empty _ _))
  have hcap_u1 : (tbls₁ u0).tableMeta.dom.card < P.tableCap 1 :=
    (card_eq_zero.mpr (StorageTable.dom_empty _ _)).symm ▸ Nat.lt_of_lt_of_le Nat.zero_lt_two htc2
  have hk0_fr : k0 ∉ (tbls₁ u0).tableMeta.dom :=
    (StorageTable.dom_empty _ _).symm ▸ notMem_empty _
  have hsum1 : (∑ u : Fin (P.numNodes 1), (tbls₁ u).tableMeta.dom.card) = 0 :=
    sum_eq_zero fun _ _ => card_eq_zero.mpr (StorageTable.dom_empty _ _)
  obtain ⟨hwf₂, hfr₂, _, hrep₂, _⟩ := (rootInsertGenProg_framedTriple hv₁ hwf₁ hrep₁ u0 k0 qv1
    hcap_u1 hk0_fr (hsum1.symm ▸ Nat.le_of_lt hpool2)).post
  set t₂ := (Memory.spec w).clientState t₁ (rootInsertGenProg (fe, ⟨u0.val, 0, 0, 1⟩))
  let tbls₂ := Function.update tbls₁ u0 ((tbls₁ u0).insert k0 qv1 hcap_u1 hk0_fr)
  have hdom2 : (tbls₂ u0).tableMeta.dom = {k0} := by
    simp only [tbls₂, Function.update_self, StorageTable.dom_insert, tbls₁, StorageTable.dom_empty,
      insert_empty_eq]
  have hcnt₂ : readRootCount fe t₂.mem u0.val = 1 :=
    (hrep₂.count_eq_card_dom u0).trans (by rw [hdom2, card_singleton])
  have hsum2 : (∑ u : Fin (P.numNodes 1), (tbls₂ u).tableMeta.dom.card) = 1 := by
    rw [Finset.sum_eq_single u0 (fun u _ hne => by
      simp only [tbls₂, Function.update_of_ne hne, tbls₁, StorageTable.dom_empty, card_empty])
      (fun habs => absurd (mem_univ u0) habs), hdom2, card_singleton]
  obtain ⟨vals₁, hcore₁, hq₁⟩ := hrep₁
  obtain ⟨vals₂, hcore₂, hq₂⟩ := hrep₂
  have hmap₂ : rootMapOf fe t₂.mem u0.val 0 = some 0 := by
    have hqm := hq₂ u0 k0
    simp only [Function.update_self, StorageTable.query_insert] at hqm
    rcases hrm : rootMapOf fe t₂.mem u0.val 0 with _ | idx
    · rw [hrm] at hqm
      cases hqm
    · exact congrArg some (Nat.lt_one_iff.mp
        (hcnt₂ ▸ ((rootMapPrefix_eq_some_iff (hcore₂.key_inj u0.val u0.isLt)).mp hrm).1))
  have hpool_eq (m : ℕ → ℕ) (tbl : Fin (P.numNodes 1) → StorageTable (P.idBits 1) (P.tableCap 1)
      (P.quotUniv 1) P.valBound) (hr : RootStorageRep h fe tbl m) :
      (∑ u ∈ range fe.numRoots, rootCountsOf fe m u) = ∑ u, (tbl u).tableMeta.dom.card := by
    change (∑ u ∈ range (P.numNodes 1), rootCountsOf fe m u) = _
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => by
      rw [rootCountsOf, ite_eq_left (show u.val < fe.numRoots from u.isLt), hr.count_eq_card_dom u]
  exact ⟨w, totalBits, t₁, t₂, vals₁, vals₂, tbls₁, tbls₂, hwf₁, hv₁, hcore₁, ⟨vals₁, hcore₁, hq₁⟩,
    hcnt₁,
    by
      change rootMapOf fe t₁.mem u0.val 0 = none
      simp only [rootMapOf, rootMapPrefix, hcnt₁, List.range_zero, List.find?_nil],
    StorageTable.dom_empty _ _, hsum1,
    ((hpool_eq _ _ ⟨vals₁, hcore₁, hq₁⟩).trans hsum1).symm ▸ Nat.le_of_lt hpool2,
    hwf₂, hv₁.of_frontier hfr₂.ge, hcore₂, ⟨vals₂, hcore₂, hq₂⟩, hcnt₂, hmap₂, hdom2, hsum2,
    ((hpool_eq _ _ ⟨vals₂, hcore₂, hq₂⟩).trans hsum2).symm ▸ hpool2⟩

/-- Arithmetic parameter alignment placing `M = k * D - 1` right below a multiple of
`D = 16 * (36 * bL + 110)` with `3 * 2 ^ (bL + 1) ≤ M < 3 * 2 ^ (bL + 1) + D`. -/
private theorem aligned_boundary_params :
    let L := thresholdLogN 1 6
    let bL := Nat.log 2 L
    let D := 16 * (36 * bL + 110)
    let k := (3 * 2 ^ (bL + 1)) / D + 1
    let M := k * D - 1
    0 < L ∧ 300 ≤ bL ∧ 0 < D ∧ D < 2 ^ (bL - 5) ∧ 1 ≤ k ∧ M + 1 = k * D ∧ M / D = k - 1 ∧
    8 * D ≤ M ∧ 3 * 2 ^ (bL + 1) ≤ M ∧ M < 3 * 2 ^ (bL + 1) + D ∧
    2 * L < M ∧ M + 1 ≤ 7 * L ∧ 27 * bL + 76 < L ∧ 2 ^ M ≤ 2 ^ (M + 1) - 1 ∧
    Nat.log 2 (2 ^ (M + 1) - 1) = M := by
  intro L bL D k M
  let M₀ := 3 * 2 ^ (bL + 1)
  have hlog_add (a b x : ℕ) (hx : 2 ^ a * 2 ^ b ≤ x) : a + b ≤ Nat.log 2 x :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two
      ((Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)).trans_le hx).ne').mpr
      (Nat.pow_add 2 a b ▸ hx)
  have hL_pos : 0 < L := (Nat.mul_pos (Nat.two_pow_pos 250) (Nat.two_pow_pos 50)).trans_le
    (two_pow_300_le_thresholdLogN 1 6)
  have hbL : 300 ≤ bL := hlog_add 250 50 L (two_pow_300_le_thresholdLogN 1 6)
  have h2bL : 2 ^ bL ≤ L := Nat.pow_log_le_self 2 hL_pos.ne'
  have hLbL : L < 2 ^ (bL + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two L
  have hbL_pow : bL + 100 < 2 ^ (bL - 19) := by
    have h1 := Nat.lt_two_pow_self (n := bL - 20)
    have h2 := (by omega : 120 < 2 ^ 7).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (by omega : 7 ≤ bL - 20))
    have h3 : 2 ^ (bL - 19) = 2 * 2 ^ (bL - 20) :=
      (show bL - 19 = (bL - 20) + 1 by omega) ▸ pow_succ' 2 (bL - 20)
    omega
  have hD_pos : 0 < D := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hD_lt : D < 2 ^ (bL - 5) :=
    (show D ≤ 2 ^ 10 * (bL + 100) by omega).trans_lt
      ((Nat.mul_lt_mul_of_pos_left hbL_pow (by omega)).trans_le
        (((show 14 + (bL - 19) = bL - 5 by omega) ▸ Nat.pow_add 2 14 (bL - 19)).symm ▸
          Nat.mul_le_mul_right _ (by omega : 2 ^ 10 ≤ 2 ^ 14)))
  have hM_sub : M + 1 = k * D := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hD_pos)
  have hM_rng : M₀ ≤ M ∧ M < M₀ + D := by
    have hkd : k * D = M₀ / D * D + D := (Nat.add_mul (M₀ / D) 1 D).trans (by rw [Nat.one_mul])
    have := Nat.mul_comm D (M₀ / D) ▸ Nat.div_add_mod M₀ D
    have := Nat.mod_lt M₀ hD_pos
    have := Nat.div_mul_le_self M₀ D
    omega
  have hM_div : M / D = k - 1 := by
    have hk_eq : (k - 1).succ = k := Nat.succ_pred_eq_of_pos (Nat.succ_pos _)
    have hkD : (k - 1) * D + D = k * D := (Nat.succ_mul (k - 1) D).symm.trans (by rw [hk_eq])
    exact le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [hk_eq]; omega)))
      ((Nat.le_div_iff_mul_le hD_pos).mpr (by omega))
  have h8 : 8 * 2 ^ (bL - 5) ≤ 2 ^ (bL + 1) :=
    (show (8 : ℕ) = 2 ^ 3 by decide) ▸
      (Nat.pow_add 2 3 (bL - 5)).symm ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hU_lo : 2 ^ M ≤ 2 ^ (M + 1) - 1 :=
    Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self M))
  have hU_pos : 0 < 2 ^ (M + 1) - 1 := (Nat.two_pow_pos M).trans_le hU_lo
  have hlogU : Nat.log 2 (2 ^ (M + 1) - 1) = M := le_antisymm
    (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hU_pos.ne').mpr
      (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)))
    ((Nat.le_log_iff_pow_le Nat.one_lt_two hU_pos.ne').mpr hU_lo)
  have h2bL1 : 2 ^ (bL + 1) = 2 * 2 ^ bL := pow_succ' 2 bL
  have h27 : 2 ^ 5 * (bL + 100) < 2 ^ bL :=
    (Nat.mul_lt_mul_of_pos_left hbL_pow (by omega)).trans_le
      ((Nat.pow_add 2 5 (bL - 19)).symm ▸ Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hpow_le := Nat.pow_le_pow_right Nat.two_pos (show bL - 5 ≤ bL by omega)
  exact ⟨hL_pos, hbL, hD_pos, hD_lt, Nat.succ_pos _, hM_sub, hM_div, by omega, hM_rng.1,
    hM_rng.2, by omega, by omega, by omega, hU_lo, hlogU⟩

/-- Ninth-power bracket `2 ^ (9 * bL + 23) < M ^ 9 < 2 ^ (9 * bL + 24)` for the aligned exponent
`M ∈ [3 * 2 ^ (bL + 1), 3 * 2 ^ (bL + 1) + D)`. -/
private theorem aligned_boundary_pow9 {bL D M : ℕ} (hbL : 300 ≤ bL) (hD_lt : D < 2 ^ (bL - 5))
    (hM_lo : 3 * 2 ^ (bL + 1) ≤ M) (hM_hi : M < 3 * 2 ^ (bL + 1) + D) :
    2 ^ (9 * bL + 23) < M ^ 9 ∧ M ^ 9 < 2 ^ (9 * bL + 24) := by
  have hM9_lo : 2 ^ (9 * bL + 23) < M ^ 9 := by
    calc 2 ^ (9 * bL + 23) = 2 ^ 14 * (2 ^ (bL + 1)) ^ 9 := by
            rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      _ < 3 ^ 9 * (2 ^ (bL + 1)) ^ 9 :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (Nat.two_pow_pos _))
      _ = (3 * 2 ^ (bL + 1)) ^ 9 := (Nat.mul_pow 3 _ 9).symm
      _ ≤ M ^ 9 := Nat.pow_le_pow_left hM_lo 9
  have hM9_hi : M ^ 9 < 2 ^ (9 * bL + 24) := by
    have h1 : 2 ^ (bL + 1) = 64 * 2 ^ (bL - 5) := by
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (bL - 5) = bL + 1 by omega]
    have hM_le : M ≤ 193 * 2 ^ (bL - 5) := by omega
    have h193 : 193 ^ 9 < 2 ^ 69 := by
      simpa only [← Nat.pow_mul] using
        Nat.pow_lt_pow_left (by omega : 193 ^ 3 < 2 ^ 23) (by decide : 3 ≠ 0)
    calc M ^ 9 ≤ (193 * 2 ^ (bL - 5)) ^ 9 := Nat.pow_le_pow_left hM_le 9
      _ = 193 ^ 9 * (2 ^ (bL - 5)) ^ 9 := Nat.mul_pow 193 _ 9
      _ < 2 ^ 69 * (2 ^ (bL - 5)) ^ 9 :=
            Nat.mul_lt_mul_of_pos_right h193 (Nat.pow_pos (Nat.two_pow_pos _))
      _ = 2 ^ (9 * bL + 24) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  exact ⟨hM9_lo, hM9_hi⟩

/-- Construct the aligned `ValidRegime` and compute its exact level-1 branching and fingerprint
parameters (`S_1 = L - (9 * bL + 24)`, `numNodes 1`, `idBits 1 = 36 * bL + 100`). -/
private theorem aligned_boundary_validRegime :
    let L := thresholdLogN 1 6
    let bL := Nat.log 2 L
    let D := 16 * (36 * bL + 110)
    let k := (3 * 2 ^ (bL + 1)) / D + 1
    let M := k * D - 1
    let U := 2 ^ (M + 1) - 1
    let n := 2 ^ L
    2 ^ (9 * bL + 23) < M ^ 9 → M ^ 9 < 2 ^ (9 * bL + 24) →
    ∃ h : ValidRegime U 3 n n 1 1 6 1,
      cumBranchBits n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 1 =
        L - (9 * bL + 24) ∧
      (canonicalSchedule h).numNodes 1 = 2 ^ (L - (9 * bL + 24)) ∧
      (canonicalSchedule h).idBits 1 = 36 * bL + 100 := by
  intro L bL D k M U n hM9_lo hM9_hi
  obtain ⟨hL_pos, _, _, _, _, _, _, _, _, _, h2L_lt_M, hM1_le_7L, h27_lt_L, hU_lo,
    hlogU⟩ := aligned_boundary_params
  change 27 * bL + 76 < L at h27_lt_L
  change Nat.log 2 U = M at hlogU
  let h : ValidRegime U 3 n n 1 1 6 1 :=
    { p_min_pos := le_rfl, q_min_pos := le_rfl, q_max_pos := le_rfl, val_pos := by decide
      n_ge_threshold := (thresholdN_eq 1 6).le
      univ_lower := by
        dsimp only [n]; rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
        exact (Nat.pow_le_pow_right Nat.two_pos h2L_lt_M.le).trans hU_lo
      univ_upper := by
        dsimp only [n]; rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 7]
        exact (Nat.sub_le _ 1).trans (Nat.pow_le_pow_right Nat.two_pos hM1_le_7L)
      redundancy_pos := Nat.two_pow_pos L, redundancy_le := le_rfl
      redundancy_lower := by
        rw [Nat.log_pow Nat.one_lt_two L]; exact Nat.le_mul_of_pos_right _ hL_pos }
  have hS1_eq : cumBranchBits n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 1 =
      L - (9 * bL + 24) := by
    have h1k : 1 < treeDepth U (redundancyRatio n n) := two_le_treeDepth _ _
    have htgt :
        targetSize n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 1 = M ^ 9 := by
      simp only [targetSize, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, h1k, Nat.iterLog_succ,
        Nat.iterLog_zero, hlogU]
    have hM9_pos : 0 < M ^ 9 := (Nat.two_pow_pos _).trans hM9_lo
    dsimp only [cumBranchBits]
    rw [ite_eq_right (by decide : ¬ (1 : ℕ) = 0), htgt, max_eq_left hM9_pos]
    have hlo : 2 ^ (L - (9 * bL + 24)) ≤ n / M ^ 9 := (Nat.le_div_iff_mul_le hM9_pos).mpr
      ((Nat.mul_le_mul_left _ hM9_hi.le).trans_eq (by
        dsimp only [n]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]))
    have hhi : n / M ^ 9 < 2 ^ (L - (9 * bL + 24) + 1) := (Nat.div_lt_iff_lt_mul hM9_pos).mpr (by
      have hmul := Nat.mul_lt_mul_of_pos_left hM9_lo (Nat.two_pow_pos (L - (9 * bL + 24) + 1))
      rw [← Nat.pow_add, show L - (9 * bL + 24) + 1 + (9 * bL + 23) = L by omega] at hmul
      exact hmul)
    have hne : n / M ^ 9 ≠ 0 := ((Nat.two_pow_pos _).trans_le hlo).ne'
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hne).mpr hhi))
      ((Nat.le_log_iff_pow_le Nat.one_lt_two hne).mpr hlo)
  have h1d : 1 ≤ (canonicalSchedule h).depth :=
    Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  have hnr_eq : (canonicalSchedule h).numNodes 1 = 2 ^ (L - (9 * bL + 24)) := by
    rw [canonicalSchedule_numNodes_eq h h1d, numNodes, hS1_eq]
  have hI1_eq : (canonicalSchedule h).idBits 1 = 36 * bL + 100 := by
    rw [canonicalSchedule_idBits_eq h 1, idBits, nFloor, numNodes, hS1_eq]
    have hdiv : n / 2 ^ (L - (9 * bL + 24)) = 2 ^ (9 * bL + 24) := by
      dsimp only [n]
      rw [Nat.pow_div (by omega) Nat.two_pos, show L - (L - (9 * bL + 24)) = 9 * bL + 24 by omega]
    rw [hdiv, max_eq_left (Nat.two_pow_pos _), ← pow_succ', Nat.clog_pow _ _ Nat.one_lt_two]; omega
  exact ⟨h, hS1_eq, hnr_eq, hI1_eq⟩

/-- Compute the `tMin`, `ptrBits`, and `fpBits` field identities of `canonicalRootForestEnv` for the
aligned boundary regime. -/
private theorem boundary_regime_env_fields {U n L M D k bL : ℕ}
    (h : ValidRegime U 3 n n 1 1 6 1) (hD_pos : 0 < D) (hM_div : M / D = k - 1)
    (hM_ge_8D : 8 * D ≤ M) (hn_eq : n = 2 ^ L) (hL_pos : 0 < L) (h2L_lt_M : 2 * L < M)
    (hD_eq : D = 16 * (36 * bL + 110)) (hU_eq : U = 2 ^ (M + 1) - 1)
    (hlogU : Nat.log 2 U = M) (hI1_eq : (canonicalSchedule h).idBits 1 = 36 * bL + 100) :
    let fe := canonicalRootForestEnv h 0 0 0
    fe.tMin = k - 1 ∧ fe.ptrBits = L + 1 ∧ 16 * (fe.fpBits + 10) = D := by
  have htMin_eq : (canonicalRootForestEnv h 0 0 0).tMin = k - 1 := by
    have hU_ge2 : 2 ≤ U := by
      have := Nat.pow_le_pow_right Nat.two_pos (show 2 ≤ M + 1 by omega)
      omega
    dsimp only [canonicalRootForestEnv, rootBTreeTMin]
    rw [canonicalSchedule_univ h, hI1_eq, max_eq_left hU_ge2, hlogU,
      show 16 * (36 * bL + 100 + 10) = D by omega, hM_div]
    exact max_eq_right (((Nat.le_div_iff_mul_le hD_pos).mpr hM_ge_8D).trans_eq hM_div)
  have hptr_eq : (canonicalRootForestEnv h 0 0 0).ptrBits = L + 1 := by
    dsimp only [canonicalRootForestEnv]
    rw [canonicalSchedule_cap h, hn_eq]
    have h2L := Nat.pow_le_pow_right Nat.two_pos hL_pos
    exact le_antisymm ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by rw [pow_succ']; omega))
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
        (Nat.lt_add_of_pos_right Nat.two_pos)))
  refine ⟨htMin_eq, hptr_eq, ?_⟩
  dsimp only [canonicalRootForestEnv, rootBTreeFpBits]
  rw [hI1_eq]
  omega

/-- Compute the exact `canonicalRootForestEnv` quotient identities for the aligned boundary regime,
showing `quotUniv 1 = 2 ^ e + 1 < 2 ^ quot1Bits`. -/
private theorem boundary_regime_quot_facts {U n L M bL : ℕ}
    (h : ValidRegime U 3 n n 1 1 6 1) (hn_eq : n = 2 ^ L) (hL_pos : 0 < L)
    (h2L_lt_M : 2 * L < M) (h27_lt_L : 27 * bL + 76 < L) (hU_eq : U = 2 ^ (M + 1) - 1)
    (hS1_eq : cumBranchBits n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 1 =
      L - (9 * bL + 24))
    (hnr_eq : (canonicalSchedule h).numNodes 1 = 2 ^ (L - (9 * bL + 24)))
    (hI1_eq : (canonicalSchedule h).idBits 1 = 36 * bL + 100) :
    let P := canonicalSchedule h
    let fe := canonicalRootForestEnv h 0 0 0
    let e := (M + 1) - (L + 27 * bL + 76)
    1 ≤ e ∧ 2 ^ (L + 1) < fe.numRoots * 2 ^ fe.fpBits ∧
    2 ^ (M + 1) = 2 ^ e * (fe.numRoots * 2 ^ fe.fpBits) ∧
    P.quotUniv 1 = 2 ^ e + 1 ∧ P.quotUniv 1 < 2 ^ fe.quot1Bits := by
  let e := (M + 1) - (L + 27 * bL + 76)
  have he_pos : 1 ≤ e := by
    dsimp only [e]
    omega
  have hstep_eq : (canonicalRootForestEnv h 0 0 0).numRoots *
      2 ^ (canonicalRootForestEnv h 0 0 0).fpBits = 2 ^ (L + 27 * bL + 76) := by
    dsimp only [canonicalRootForestEnv, rootBTreeFpBits]
    rw [hnr_eq, hI1_eq, ← Nat.pow_add]
    congr 1
    omega
  have h2M1 : 2 ^ (M + 1) = 2 ^ e * 2 ^ (L + 27 * bL + 76) := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hQ_eq : (canonicalSchedule h).quotUniv 1 = 2 ^ e + 1 := by
    change (canonicalSchedule h).quotOne = 2 ^ e + 1
    rw [canonicalSchedule_quotOne h, quotUnivOne]
    have hbf : branchFactor n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 0 *
        2 ^ idBits n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 1 =
        2 ^ (L + 27 * bL + 76) := by
      dsimp only [branchFactor, branchBits]
      rw [show cumBranchBits n U (redundancyRatio n n) (treeDepth U (redundancyRatio n n)) 0 = 0
        from rfl, Nat.sub_zero, hS1_eq, ← canonicalSchedule_idBits_eq h 1, hI1_eq, ← Nat.pow_add]
      congr 1
      omega
    rw [hbf]
    dsimp only
    have hst_pos : 0 < 2 ^ (L + 27 * bL + 76) := Nat.two_pow_pos _
    have hn_lt : n < 2 ^ (L + 27 * bL + 76) :=
      hn_eq.symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hn_ge2 : 2 ≤ n := hn_eq.symm ▸ Nat.pow_le_pow_right Nat.two_pos hL_pos
    have hU_split : U + n + 2 ^ (L + 27 * bL + 76) - 1 =
        (n + 2 ^ (L + 27 * bL + 76) - 2) + 2 ^ e * 2 ^ (L + 27 * bL + 76) := by
      have := Nat.two_pow_pos (M + 1)
      omega
    rw [hU_split, Nat.add_mul_div_right _ _ hst_pos]
    have hrem : (n + 2 ^ (L + 27 * bL + 76) - 2) / 2 ^ (L + 27 * bL + 76) = 1 :=
      le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hst_pos).mpr (by omega)))
        ((Nat.le_div_iff_mul_le hst_pos).mpr (by omega))
    omega
  have hQ_lt_pow :
      (canonicalSchedule h).quotUniv 1 < 2 ^ (canonicalRootForestEnv h 0 0 0).quot1Bits := by
    dsimp only [canonicalRootForestEnv]
    rw [hQ_eq]
    have h2e := Nat.pow_le_pow_right Nat.two_pos he_pos
    have hlt_pow : 2 ^ e + 1 < 2 ^ (e + 1) := by
      rw [pow_succ']
      omega
    have hclog : Nat.clog 2 (2 ^ e + 1) = e + 1 := le_antisymm
      ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hlt_pow.le)
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (Nat.lt_succ_self _)))
    rwa [hclog]
  exact ⟨he_pos, hstep_eq.symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega),
    hstep_eq.symm ▸ h2M1, hQ_eq, hQ_lt_pow⟩

/-- Any `ValidRegime` `h'` sharing a `canonicalRootForestEnv` with our boundary regime `h` has
`(canonicalSchedule h').quotUniv 1 ≤ (canonicalSchedule h).quotUniv 1`. -/
private theorem quotUniv_le_of_fe_eq {U V n R p1 q1 p2 q2 U' V' n' R' p1' q1' p2' q2' w sb fo
    L M D k e : ℕ} {h : ValidRegime U V n R p1 q1 p2 q2}
    (h' : ValidRegime U' V' n' R' p1' q1' p2' q2')
    (hfe : canonicalRootForestEnv h w sb fo = canonicalRootForestEnv h' w sb fo)
    (hD_pos : 0 < D) (hk_pos : 1 ≤ k) (hM_sub : M + 1 = k * D)
    (htMin : (canonicalRootForestEnv h 0 0 0).tMin = k - 1)
    (hptr : (canonicalRootForestEnv h 0 0 0).ptrBits = L + 1)
    (hD_eq : 16 * ((canonicalRootForestEnv h 0 0 0).fpBits + 10) = D)
    (hn_lt_step : 2 ^ (L + 1) <
      (canonicalRootForestEnv h 0 0 0).numRoots * 2 ^ (canonicalRootForestEnv h 0 0 0).fpBits)
    (h2M1 : 2 ^ (M + 1) =
      2 ^ e * ((canonicalRootForestEnv h 0 0 0).numRoots *
        2 ^ (canonicalRootForestEnv h 0 0 0).fpBits))
    (hQ_eq : (canonicalSchedule h).quotUniv 1 = 2 ^ e + 1) :
    (canonicalSchedule h').quotUniv 1 ≤ (canonicalSchedule h).quotUniv 1 := by
  let P' := canonicalSchedule h'
  let fe := canonicalRootForestEnv h 0 0 0
  have hfp' : P'.idBits 1 = fe.fpBits := (congrArg RootForestEnv.fpBits hfe).symm
  have hnr' : P'.numNodes 1 = fe.numRoots := (congrArg RootForestEnv.numRoots hfe).symm
  have htMin' : rootBTreeTMin P' = k - 1 := (congrArg RootForestEnv.tMin hfe).symm.trans htMin
  have hptr' : Nat.clog 2 (n' + 2) = L + 1 :=
    canonicalSchedule_cap h' ▸ (congrArg RootForestEnv.ptrBits hfe).symm.trans hptr
  have hlogU'_div : Nat.log 2 U' / D ≤ k - 1 := by
    have hle1 : Nat.log 2 U' ≤ Nat.log 2 (max U' 2) := Nat.log_mono_right (le_max_left _ _)
    have hle2 : Nat.log 2 (max U' 2) / D ≤ rootBTreeTMin P' := by
      dsimp only [rootBTreeTMin]
      rw [canonicalSchedule_univ h', hfp', hD_eq]
      exact le_max_right 8 _
    exact (Nat.div_le_div_right hle1).trans (hle2.trans_eq htMin')
  have hU'_lt : U' < 2 ^ (M + 1) := by
    have hlogU'_lt : Nat.log 2 U' < M + 1 := by
      have hlt := (Nat.div_lt_iff_lt_mul hD_pos).mp (Nat.lt_succ_of_le hlogU'_div)
      rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos, ← hM_sub] at hlt
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two U').trans_le
      (Nat.pow_le_pow_right Nat.two_pos hlogU'_lt)
  have hn'_lt : n' < fe.numRoots * 2 ^ fe.fpBits :=
    ((Nat.lt_add_of_pos_right Nat.two_pos).trans_le
      (hptr' ▸ Nat.le_pow_clog Nat.one_lt_two (n' + 2))).trans hn_lt_step
  have h1d' : 1 ≤ P'.depth := Nat.one_le_of_lt P'.two_le_depth
  let r' := redundancyRatio n' R'
  let td' := treeDepth U' r'
  have hstep' : branchFactor n' U' r' td' 0 * 2 ^ idBits n' U' r' td' 1 =
      fe.numRoots * 2 ^ fe.fpBits := by
    dsimp only [branchFactor, branchBits]
    rw [show cumBranchBits n' U' r' td' 0 = 0 from rfl, Nat.sub_zero,
      ← canonicalSchedule_idBits_eq h' 1, hfp']
    have hnn := canonicalSchedule_numNodes_eq h' h1d'
    dsimp only [numNodes] at hnn
    rw [← hnn, hnr']
  have hst_pos : 0 < fe.numRoots * 2 ^ fe.fpBits := (Nat.two_pow_pos _).trans hn_lt_step
  rw [hQ_eq]
  change P'.quotOne ≤ 2 ^ e + 1
  rw [canonicalSchedule_quotOne h', quotUnivOne, hstep']
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hst_pos).mpr ?_)
  rw [show (2 ^ e + 2) * (fe.numRoots * 2 ^ fe.fpBits) =
    2 ^ e * (fe.numRoots * 2 ^ fe.fpBits) + 2 * (fe.numRoots * 2 ^ fe.fpBits) by
      rw [Nat.add_mul]]
  dsimp only [fe] at hn'_lt hst_pos ⊢
  omega

/-- Closed `V = 3` positive and negative boundary witness isolating key freshness
(`rootMapOf fe s.mem a.rootIdx a.key = none`) on `RootInsertPre`: on a populated valid forest state
`t₂` containing key `0` in root `0` (with remaining per-root and pool headroom), inserting fresh
key `1` satisfies `RootInsertPre` via `rootInsertPre_of_rep`, while re-inserting duplicate key `0`
satisfies every other conjunct of `RootInsertPre` yet fails `RootInsertPre`. -/
theorem test_rootStorage_insert_freshness_boundary :
    let h := sublinearRegimeOf (V := 3) (by decide)
    ∃ (w totalBits : ℕ) (t₂ : Memory.State) (vals₂ : ℕ → ℕ → ℕ),
      let fe := canonicalRootForestEnv h w 0 0
      let u0 : Fin ((canonicalSchedule h).numNodes 1) :=
        ⟨0, (canonicalSchedule h).numNodes_pos 1⟩
      Memory.WellFormed w t₂ ∧ RootForestEnvValid w totalBits 3 fe t₂ ∧
      RootForestCoreRep h fe vals₂ t₂.mem ∧
      u0.val < fe.numRoots ∧ 0 < 2 ^ fe.fpBits ∧ 0 < (canonicalSchedule h).quotUniv 1 ∧
      readRootCount fe t₂.mem u0.val < fe.tableCap1 ∧
      (∑ u ∈ range fe.numRoots, rootCountsOf fe t₂.mem u) + 1 ≤ fe.poolCap ∧
      rootMapOf fe t₂.mem u0.val 0 = some 0 ∧
      RootInsertPre w (fe, ⟨u0.val, 1, 0, 2⟩) t₂ ∧
      ¬ RootInsertPre w (fe, ⟨u0.val, 0, 0, 2⟩) t₂ := by
  intro h
  obtain ⟨htc2, hpool2⟩ := two_le_root_caps_of_regime h
  obtain ⟨w, totalBits, _, t₂, _, vals₂, _, tbls₂, _, _, _, _, _, _, _, _, _,
    hwf₂, hv₂, hcore₂, hrep₂, hcnt₂, hmap₂, hdom2, hsum2, hpool_le2⟩ :=
    init_and_insert_k0_state h htc2 hpool2
  let P := canonicalSchedule h
  let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  have h1_lt_fp : 1 < 2 ^ P.idBits 1 := by
    have hfp_pos : 1 ≤ P.idBits 1 := hv₂.fpBits_pos
    exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right Nat.two_pos hfp_pos)
  let k1 : Fin (2 ^ P.idBits 1) := ⟨1, h1_lt_fp⟩
  let qv2 : Fin (P.quotUniv 1) × Fin P.valBound :=
    (⟨0, P.quotUniv_pos 1⟩, ⟨2, (canonicalSchedule_valBound h).symm ▸ by decide⟩)
  have hcap_u2 : (tbls₂ u0).tableMeta.dom.card < P.tableCap 1 := by
    rw [hdom2, card_singleton]; exact htc2
  have hk1_fresh : k1 ∉ (tbls₂ u0).tableMeta.dom := by
    rw [hdom2, mem_singleton]; intro heq
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  have hpos : RootInsertPre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 1, 0, 2⟩) t₂ :=
    rootInsertPre_of_rep hv₂ hrep₂ u0 k1 qv2 hcap_u2 hk1_fresh (by rw [hsum2]; exact hpool2)
  have hneg : ¬ RootInsertPre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 0, 0, 2⟩) t₂ := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnone, _, _⟩
    rw [hmap₂] at hnone
    cases hnone
  exact ⟨w, totalBits, t₂, vals₂, hwf₂, hv₂, hcore₂, u0.isLt, Nat.two_pow_pos _, P.quotUniv_pos 1,
    by change readRootCount _ _ _ < P.tableCap 1; rw [hcnt₂]; exact htc2,
    hpool_le2, hmap₂, hpos, hneg⟩

/-- Closed `V = 3` positive and negative boundary witness isolating the canonical quotient bound
`a.quot < (canonicalSchedule h).quotUniv 1` on `RootInsertPre`: on an initialized empty forest `t₁`
where `Q_1 = (canonicalSchedule h).quotUniv 1 < 2 ^ fe.quot1Bits`, `Q_1 - 1` satisfies
`RootInsertPre` via `rootInsertPre_of_rep`, while `Q_1` satisfies every other conjunct (including
key freshness and `Q_1 < 2 ^ fe.quot1Bits`) yet fails `RootInsertPre`. -/
theorem test_rootStorage_insert_quotUniv_boundary :
    ∃ (U n w totalBits : ℕ) (h : ValidRegime U 3 n n 1 1 6 1) (t₁ : Memory.State)
      (vals₁ : ℕ → ℕ → ℕ),
      let P := canonicalSchedule h
      let fe := canonicalRootForestEnv h w 0 0
      let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let Q₁ : ℕ := P.quotUniv 1
      1 ≤ Q₁ ∧ Q₁ < 2 ^ fe.quot1Bits ∧
      Memory.WellFormed w t₁ ∧ RootForestEnvValid w totalBits 3 fe t₁ ∧
      RootForestCoreRep h fe vals₁ t₁.mem ∧
      u0.val < fe.numRoots ∧ 0 < 2 ^ fe.fpBits ∧
      rootMapOf fe t₁.mem u0.val 0 = none ∧
      readRootCount fe t₁.mem u0.val < fe.tableCap1 ∧
      (∑ u ∈ range fe.numRoots, rootCountsOf fe t₁.mem u) + 1 ≤ fe.poolCap ∧
      RootInsertPre w (fe, ⟨u0.val, 0, Q₁ - 1, 1⟩) t₁ ∧
      ¬ RootInsertPre w (fe, ⟨u0.val, 0, Q₁, 1⟩) t₁ := by
  obtain ⟨hL_pos, hbL, hD_pos, hD_lt, hk_pos, hM_sub, hM_div, hM_ge_8D, hM_lo, hM_hi, h2L_lt_M, _,
    h27_lt_L, _, hlogU⟩ := aligned_boundary_params
  obtain ⟨hM9_lo, hM9_hi⟩ := aligned_boundary_pow9 hbL hD_lt hM_lo hM_hi
  obtain ⟨h, hS1_eq, hnr_eq, hI1_eq⟩ := aligned_boundary_validRegime hM9_lo hM9_hi
  obtain ⟨htMin, hptr, hD_fe⟩ :=
    boundary_regime_env_fields h hD_pos hM_div hM_ge_8D rfl hL_pos h2L_lt_M rfl rfl hlogU hI1_eq
  obtain ⟨_, hn_lt_step, h2M1, hQ_eq, hQ_lt_pow⟩ :=
    boundary_regime_quot_facts h rfl hL_pos h2L_lt_M h27_lt_L rfl hS1_eq hnr_eq hI1_eq
  obtain ⟨htc2, hpool2⟩ := two_le_root_caps_of_regime h
  obtain ⟨w, totalBits, t₁, _, vals₁, _, tbls₁, _, hwf₁, hv₁, hcore₁, hrep₁, hcnt₁, hmap₁, hdom1,
    hsum1, hpool_le1, _, _, _, _, _, _, _, _, _⟩ := init_and_insert_k0_state h htc2 hpool2
  let P := canonicalSchedule h
  let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  let k0 : Fin (2 ^ P.idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let qvMax : Fin (P.quotUniv 1) × Fin P.valBound :=
    (⟨P.quotUniv 1 - 1, Nat.sub_lt (P.quotUniv_pos 1) Nat.zero_lt_one⟩,
      ⟨1, (canonicalSchedule_valBound h).symm ▸ by decide⟩)
  have hcap_u1 : (tbls₁ u0).tableMeta.dom.card < P.tableCap 1 := by
    rw [hdom1, card_empty]; exact Nat.lt_of_lt_of_le Nat.zero_lt_two htc2
  have hk0_fresh : k0 ∉ (tbls₁ u0).tableMeta.dom := by rw [hdom1]; exact notMem_empty _
  have hpos :
      RootInsertPre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 0, P.quotUniv 1 - 1, 1⟩) t₁ :=
    rootInsertPre_of_rep hv₁ hrep₁ u0 k0 qvMax hcap_u1 hk0_fresh
      (by rw [hsum1]; exact Nat.le_of_lt hpool2)
  have hneg :
      ¬ RootInsertPre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 0, P.quotUniv 1, 1⟩) t₁ := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, h', _, hcore', _, _, hq', _, _, _, _⟩
    exact Nat.not_lt_of_ge (quotUniv_le_of_fe_eq h' hcore'.fe_eq hD_pos hk_pos hM_sub htMin hptr
      hD_fe hn_lt_step h2M1 hQ_eq) hq'
  exact ⟨_, _, w, totalBits, h, t₁, vals₁, P.quotUniv_pos 1, hQ_lt_pow, hwf₁, hv₁, hcore₁,
    u0.isLt, Nat.two_pow_pos _, hmap₁,
    by
      change readRootCount _ _ _ < P.tableCap 1
      rw [hcnt₁]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_two htc2,
    hpool_le1, hpos, hneg⟩

/-- Closed `V = 3` positive and negative boundary witness isolating the canonical quotient bound
`args.quot < (canonicalSchedule h).quotUniv 1` on `RootOverwritePre`: on a populated forest `t₂`
containing key `0` in root `0` where `Q_1 = (canonicalSchedule h).quotUniv 1 < 2 ^ fe.quot1Bits`,
`Q_1 - 1` satisfies `RootOverwritePre`, while `Q_1` satisfies every other conjunct (including
`Q_1 < 2 ^ fe.quot1Bits`) yet fails `RootOverwritePre`. -/
theorem test_rootStorage_overwrite_quotUniv_boundary :
    ∃ (U n w totalBits : ℕ) (h : ValidRegime U 3 n n 1 1 6 1) (t₂ : Memory.State)
      (vals₂ : ℕ → ℕ → ℕ),
      let P := canonicalSchedule h
      let fe := canonicalRootForestEnv h w 0 0
      let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let Q₁ : ℕ := P.quotUniv 1
      1 ≤ Q₁ ∧ Q₁ < 2 ^ fe.quot1Bits ∧
      Memory.WellFormed w t₂ ∧ RootForestEnvValid w totalBits 3 fe t₂ ∧
      RootForestCoreRep h fe vals₂ t₂.mem ∧
      u0.val < fe.numRoots ∧ 0 < 2 ^ fe.fpBits ∧ rootMapOf fe t₂.mem u0.val 0 = some 0 ∧
      RootOverwritePre w (fe, ⟨u0.val, 0, Q₁ - 1, 2⟩) t₂ ∧
      ¬ RootOverwritePre w (fe, ⟨u0.val, 0, Q₁, 2⟩) t₂ := by
  obtain ⟨hL_pos, hbL, hD_pos, hD_lt, hk_pos, hM_sub, hM_div, hM_ge_8D, hM_lo, hM_hi, h2L_lt_M, _,
    h27_lt_L, _, hlogU⟩ := aligned_boundary_params
  obtain ⟨hM9_lo, hM9_hi⟩ := aligned_boundary_pow9 hbL hD_lt hM_lo hM_hi
  obtain ⟨h, hS1_eq, hnr_eq, hI1_eq⟩ := aligned_boundary_validRegime hM9_lo hM9_hi
  obtain ⟨htMin, hptr, hD_fe⟩ :=
    boundary_regime_env_fields h hD_pos hM_div hM_ge_8D rfl hL_pos h2L_lt_M rfl rfl hlogU hI1_eq
  obtain ⟨_, hn_lt_step, h2M1, hQ_eq, hQ_lt_pow⟩ :=
    boundary_regime_quot_facts h rfl hL_pos h2L_lt_M h27_lt_L rfl hS1_eq hnr_eq hI1_eq
  obtain ⟨htc2, hpool2⟩ := two_le_root_caps_of_regime h
  obtain ⟨w, totalBits, _, t₂, _, vals₂, _, _, _, _, _, _, _, _, _, _, _,
    hwf₂, hv₂, hcore₂, _, _, hmap₂, _, _, _⟩ := init_and_insert_k0_state h htc2 hpool2
  let P := canonicalSchedule h
  let u0 : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
  have hpos : RootOverwritePre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 0, P.quotUniv 1 - 1, 2⟩)
      t₂ :=
    ⟨_, 3, _, _, 1, 1, 6, 1, totalBits, vals₂, h, hv₂, hcore₂, u0.isLt, Nat.two_pow_pos _,
      Nat.sub_lt (P.quotUniv_pos 1) Nat.zero_lt_one, Nat.lt_succ_self 2⟩
  have hneg : ¬ RootOverwritePre w (canonicalRootForestEnv h w 0 0, ⟨u0.val, 0, P.quotUniv 1, 2⟩)
      t₂ := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, h', _, hcore', _, _, hq', _⟩
    exact Nat.not_lt_of_ge (quotUniv_le_of_fe_eq h' hcore'.fe_eq hD_pos hk_pos hM_sub htMin hptr
      hD_fe hn_lt_step h2M1 hQ_eq) hq'
  exact ⟨_, _, w, totalBits, h, t₂, vals₂, P.quotUniv_pos 1, hQ_lt_pow, hwf₂, hv₂, hcore₂,
    u0.isLt, Nat.two_pow_pos _, hmap₂, hpos, hneg⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRootStorage

end
