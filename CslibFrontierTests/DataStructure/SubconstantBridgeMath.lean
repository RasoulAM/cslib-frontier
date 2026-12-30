/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeBuild
import Mathlib.Tactic.Positivity

/-!
# Concrete Instantiation Tests for `SubconstantRedundancy.BridgeMath`

Exercises `CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.BridgeMath` via plain
`public import` on `canonP := canonicalSchedule sublinearRegime`:
1. `PrimId 1` invariance across two provably distinct `SeedAssignment`s (`s1 ≠ flippedSeed s1`) and
   `liftPrimOne` round-trips.
2. `BridgeSeed` mass `≥ 1 / 2`, `curBridgeSet` bounds/transitions/sdiff for distinct `Ao ≠ An`, and
   empty `PrefixBalanced`.
3. Relaxed level-`1` good-seed existence at `#S = canonP.nLow 1 - 2 * canonP.delta 1`, bridge scale
   and pool parameter bounds, and `2 * N₁`-bucket conservation with nonzero overflow `ov`.
4. `buildTreeFromSeeds` recovery (`leafDom`, `storeLvl`), out-of-range `waitEntriesOf ... 1 0 = []`,
   and scheme-independent transitions for `rawOverwrite`, `normalInsertFresh`,
   `deleteAndGetQuotient`, and `normalDeleteMem`.
-/

public section

namespace CslibFrontierTests.DataStructure.SubconstantBridgeMath

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open CslibFrontierTests.SubconstantParams
open Finset
open scoped BigOperators ENNReal

abbrev canonP : TreeSchedule := canonicalSchedule sublinearRegime

theorem one_lt_depth : 1 < canonP.depth :=
  Nat.lt_of_lt_of_le (by decide) canonP.two_le_depth

theorem one_le_depth : 1 ≤ canonP.depth := one_lt_depth.le

theorem paddedUniv_pos_test : 0 < canonP.paddedUniv := by
  have hle : canonP.cap ≤ canonP.paddedUniv := by
    calc canonP.cap
        = #(canonP.paddedDom canonP.initPaddedDict) := by
          rw [canonP.paddedDom_initPaddedDict, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      _ ≤ Fintype.card (Fin canonP.paddedUniv) := Finset.card_le_univ _
      _ = canonP.paddedUniv := Fintype.card_fin _
  have := canonP.two_le_cap
  omega

private theorem nHigh_one_le_card_primOne :
    canonP.nHigh 1 ≤ Fintype.card (canonP.PrimId 1) := by
  have hle := canonP.nHigh_le_two_pow_idBits 1 le_rfl one_le_depth
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hle.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by
    dsimp only [TreeSchedule.idCompRightUniv]
    rw [ite_eq_left le_rfl]
    have := canonP.quotOne_pos
    omega)))

@[expose] def root0 : Fin (canonP.numNodes 0) := ⟨0, canonP.numNodes_pos 0⟩

@[expose] def node10 : Fin (canonP.numNodes 1) :=
  ⟨0, canonP.numNodes_pos 1⟩

@[expose] def sampleKey0 : Fin canonP.paddedUniv := ⟨0, paddedUniv_pos_test⟩

@[expose] def samplePrim0 : canonP.PrimId 1 :=
  (⟨0, Nat.two_pow_pos _⟩, ⟨0, by
    dsimp only [TreeSchedule.idCompRightUniv]
    rw [ite_eq_left le_rfl]
    exact canonP.quotOne_pos⟩)

private theorem childRouterChars_pos : 0 < FeistelPerm.childRouterChars canonP.epsInv := by
  rw [FeistelPerm.childRouterChars_eq]
  omega

private theorem doubleTab_rep_chars_pos :
    0 < 2 * FeistelPerm.childRouterRep canonP.epsInv canonP.alphaInv *
      FeistelPerm.childRouterChars canonP.epsInv := by
  rw [FeistelPerm.childRouterRep_eq, FeistelPerm.childRouterChars_eq]
  positivity

private def flippedSeed (s : canonP.SeedAssignment) : canonP.SeedAssignment where
  seed ℓ hℓ u :=
    if h0 : ℓ = 0 then
      h0 ▸
        match (s.seed 0 (Nat.zero_le _) root0 : canonP.NodeSeed 0) with
        | .top r =>
          let r' : canonP.RouterSeed 0 :=
            match r with
            | .doubleTab hdt (tab, pos) =>
              .doubleTab hdt
                (fun c j x =>
                  if c = ⟨0, childRouterChars_pos⟩ ∧ j = ⟨0, doubleTab_rep_chars_pos⟩ ∧
                      x = 0 then
                    if tab c j x = ⟨0, Nat.two_pow_pos _⟩ then
                      ⟨1, Nat.one_lt_two_pow (by
                        rw [FeistelPerm.childRouterCharBits_eq]
                        omega)⟩
                    else ⟨0, Nat.two_pow_pos _⟩
                  else tab c j x, pos)
            | .trinomial hdt coeffs =>
              .trinomial hdt fun i =>
                if i = ⟨0, by
                  rw [FeistelPerm.childRouterHalfInd_eq]
                  omega⟩ then
                  if coeffs i = ⟨0, Nat.two_pow_pos _⟩ then
                    ⟨1, Nat.one_lt_two_pow (by
                      have := le_trinomialDeg (canonP.routerRightUniv 0) (canonP.branchBits 0)
                      have := canonP.branchBits_pos 0 (Nat.zero_lt_two.trans_le canonP.two_le_depth)
                      omega)⟩
                  else ⟨0, Nat.two_pow_pos _⟩
                else coeffs i
          TreeSchedule.NodeSeed.top r'
    else s.seed ℓ hℓ u

private theorem seed_ne_flippedSeed (s : canonP.SeedAssignment) : s ≠ flippedSeed s := by
  intro heq
  have hroot : s.seed 0 (Nat.zero_le _) root0 = (flippedSeed s).seed 0 (Nat.zero_le _) root0 :=
    congrArg (fun a : canonP.SeedAssignment => a.seed 0 (Nat.zero_le _) root0) heq
  cases hcur : (s.seed 0 (Nat.zero_le _) root0 : canonP.NodeSeed 0) with
  | top r =>
    dsimp only [flippedSeed] at hroot
    rw [dite_eq_left rfl, hcur] at hroot
    cases r with
    | doubleTab hdt pair =>
      rcases pair with ⟨tab, pos⟩
      simp only [TreeSchedule.NodeSeed.top.injEq, TreeSchedule.RouterSeed.doubleTab.injEq,
        Prod.mk.injEq] at hroot
      have htab := congrFun (congrFun (congrFun hroot.1 ⟨0, childRouterChars_pos⟩)
        ⟨0, doubleTab_rep_chars_pos⟩) 0
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩] at htab
      split_ifs at htab with hzero
      · exact absurd (congrArg Fin.val (hzero.symm.trans htab)) (by decide)
      · exact hzero (Fin.ext (congrArg Fin.val htab))
    | trinomial hdt coeffs =>
      simp only [TreeSchedule.NodeSeed.top.injEq, TreeSchedule.RouterSeed.trinomial.injEq] at hroot
      have hco := congrFun hroot ⟨0, by
        rw [FeistelPerm.childRouterHalfInd_eq]
        omega⟩
      simp only [↓reduceIte] at hco
      split_ifs at hco with hzero
      · exact absurd (congrArg Fin.val (hzero.symm.trans hco)) (by decide)
      · exact hzero (Fin.ext (congrArg Fin.val hco))

private theorem delta_one_pos : 1 ≤ canonP.delta 1 := by
  have hL : 2560000 ≤ Nat.log 2 testN :=
    (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans sublinearRegime.poly_le_log
  have hs1 : 2560000 ≤ Nat.log 2 testU := hL.trans sublinearRegime.log_univ_bounds.1
  have hp : 1 ≤ Nat.log 2 testU ^ 6 := Nat.one_le_pow 6 _ (by omega)
  exact hp.trans (canonical_log_univ_pow_six_le_delta_one sublinearRegime)

theorem nonempty_seed : Nonempty canonP.SeedAssignment := by
  have hm := canonP.matchesExternal_initPaddedDict
  obtain ⟨s, _⟩ := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    ⟨by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl]
      exact hm.card_lo,
    by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_left rfl]
      exact hm.card_hi⟩
  exact ⟨s⟩

/-! ## Group 1: `PrimId 1` Seed Independence and `liftPrimOne` -/

theorem prim1_seed_independence_and_lift_test :
    ∃ s1 s2 : canonP.SeedAssignment, s1 ≠ s2 ∧
      (s1.primCoordAt 1 one_le_depth sampleKey0).2 = prim1OfPaddedKey canonP sampleKey0 ∧
      (s2.primCoordAt 1 one_le_depth sampleKey0).2 = prim1OfPaddedKey canonP sampleKey0 ∧
      s1.primCoordAt 1 one_le_depth (liftPrimOne s1 node10 samplePrim0) = (node10, samplePrim0) ∧
      liftPrimOne s1 (s1.nodeAt 1 one_le_depth sampleKey0) (prim1OfPaddedKey canonP sampleKey0) =
        sampleKey0 ∧
      s1.primSetAt (({samplePrim0} : Finset _).map (liftPrimOne s1 node10)) 1 one_le_depth node10 =
        {samplePrim0} :=
  let s1 := nonempty_seed.some
  ⟨s1, flippedSeed s1, seed_ne_flippedSeed s1,
    primCoordAt_one_snd_eq s1 one_le_depth sampleKey0,
    primCoordAt_one_snd_eq (flippedSeed s1) one_le_depth sampleKey0,
    primCoordAt_one_liftPrimOne s1 one_le_depth node10 samplePrim0,
    liftPrimOne_prim1OfPaddedKey s1 one_le_depth rfl,
    primSetAt_one_map_liftPrimOne s1 one_le_depth node10 {samplePrim0}⟩

/-! ## Group 2: `BridgeSeed` Mass, Nonemptiness, and `curBridgeSet` Invariants -/

theorem empty_prefixBalanced_and_goodBridgeSeed (θ : BridgeSeed canonP (bridgeStepBits canonP)) :
    PrefixBalanced canonP (bridgeStepBits canonP) θ ∅ ∧
      IsGoodBridgeSeed canonP (bridgeStepBits canonP) θ (fun _ => ∅) (fun _ => ∅) := by
  have hemp : PrefixBalanced canonP (bridgeStepBits canonP) θ ∅ := fun _ => by
    dsimp only
    simp only [Finset.filter_empty, Finset.card_empty, Nat.zero_mul, Nat.zero_le, and_self]
  exact ⟨hemp, fun _ => ⟨hemp, hemp⟩⟩

private theorem exists_distinct_subsets_nLow_one :
    ∃ A B : Finset (canonP.PrimId 1),
      A ≠ B ∧
      canonP.nLow 1 ≤ #A ∧ #A ≤ canonP.nHigh 1 ∧
      canonP.nLow 1 ≤ #B ∧ #B ≤ canonP.nHigh 1 := by
  have hlt_card : canonP.nLow 1 < Fintype.card (canonP.PrimId 1) := by
    have h1lt : 1 < canonP.depth := one_lt_depth
    have hd1_pos : 1 ≤ canonP.delta 1 := delta_one_pos
    have hnl_lt : canonP.nLow 1 < canonP.nHigh 1 := by
      dsimp only [TreeSchedule.nLow, TreeSchedule.nHigh]
      rw [ite_eq_right (by decide : 1 ≠ 0), ite_eq_right (by decide : 1 ≠ 0)]
      have := canonP.delta_lt_nFloor 1 le_rfl one_le_depth
      omega
    exact hnl_lt.trans_le nHigh_one_le_card_primOne
  obtain ⟨A, _, hcardA⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (canonP.PrimId 1))) hlt_card.le
  have hA_pos : 0 < #A := by
    have := canonP.nLow_pos one_le_depth
    omega
  obtain ⟨x_in, hx_in⟩ := Finset.card_pos.mp hA_pos
  have hAc_pos : 0 < #(Finset.univ \ A) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  obtain ⟨x_out, hx_out_mem⟩ := Finset.card_pos.mp hAc_pos
  have hx_out : x_out ∉ A := (Finset.mem_sdiff.mp hx_out_mem).2
  let B := Insert.insert x_out (A.erase x_in)
  have hcardB : #B = #A := by
    have hnot : x_out ∉ A.erase x_in := fun h => hx_out (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hx_in]
    omega
  have hne : A ≠ B := by
    intro h
    exact hx_out (h ▸ Finset.mem_insert_self _ _)
  exact ⟨A, B, hne, hcardA.symm ▸ le_rfl, hcardA.symm ▸ canonP.nLow_le_nHigh 1,
    (hcardB.trans hcardA).symm ▸ le_rfl, (hcardB.trans hcardA).symm ▸ canonP.nLow_le_nHigh 1⟩

open scoped Classical in
theorem bridgeSeed_and_curBridgeSet_test :
    ∃ (Ao An : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1))
      (θ : BridgeSeed canonP (bridgeStepBits canonP)),
      Ao node10 ≠ An node10 ∧
      (∀ u, canonP.nLow 1 ≤ #(Ao u) ∧ #(Ao u) ≤ canonP.nHigh 1) ∧
      (∀ u, canonP.nLow 1 ≤ #(An u) ∧ #(An u) ≤ canonP.nHigh 1) ∧
      (1 : ℝ≥0∞) / 2 ≤
        (PMF.uniformOfFintype (BridgeSeed canonP (bridgeStepBits canonP))).toOuterMeasure
          (goodBridgeSeeds canonP (bridgeStepBits canonP) Ao An : Set _) ∧
      θ ∈ goodBridgeSeeds canonP (bridgeStepBits canonP) Ao An ∧
      curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 0 = Ao node10 ∧
      curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10
          (2 ^ bridgeStepBits canonP) = An node10 ∧
      curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 2 =
        (curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 1 \
            roundSlice canonP (bridgeStepBits canonP) θ (Ao node10) 1) ∪
          roundSlice canonP (bridgeStepBits canonP) θ (An node10) 1 ∧
      canonP.nLow 1 ≤
        #(curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 1) +
          2 * (canonP.delta 1 / 4) ∧
      #(curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 1) ≤
        canonP.nHigh 1 + 2 * (canonP.delta 1 / 4) ∧
      #(roundSlice canonP (bridgeStepBits canonP) θ (Ao node10) 1) < 3 * (canonP.delta 1 / 4) ∧
      canonP.nLow 1 - 3 * (canonP.delta 1 / 4) ≤
        #(curBridgeSet canonP (bridgeStepBits canonP) θ Ao An node10 1 \
          roundSlice canonP (bridgeStepBits canonP) θ (Ao node10) 1) := by
  obtain ⟨A, B, hneAB, hloA, hhiA, hloB, hhiB⟩ := exists_distinct_subsets_nLow_one
  let Ao : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1) := fun _ => A
  let An : Fin (canonP.numNodes 1) → Finset (canonP.PrimId 1) := fun _ => B
  have ho : ∀ u, #(Ao u) ≤ canonP.nHigh 1 := fun _ => hhiA
  have hn : ∀ u, #(An u) ≤ canonP.nHigh 1 := fun _ => hhiB
  have hmass := uniform_goodBridgeSeeds_ge_half (canonical_bridgeReady sublinearRegime) Ao An ho hn
  have hne_good : (goodBridgeSeeds canonP (bridgeStepBits canonP) Ao An).Nonempty := by
    by_contra hmt
    simp [Finset.not_nonempty_iff_eq_empty.mp hmt] at hmass
  obtain ⟨θ, hθ⟩ := hne_good
  have hg : IsGoodBridgeSeed canonP (bridgeStepBits canonP) θ Ao An := (Finset.mem_filter.mp hθ).2
  have ht1 : 1 ≤ 2 ^ bridgeStepBits canonP := Nat.one_le_two_pow
  have hr1 : 1 < 2 ^ bridgeStepBits canonP := by
    have := (canonical_two_pow_bridgeStepBits_bounds sublinearRegime).1
    have hL : 2560000 ≤ Nat.log 2 testN :=
      (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans sublinearRegime.poly_le_log
    have hs1 : 2560000 ≤ Nat.log 2 testU := hL.trans sublinearRegime.log_univ_bounds.1
    have hp : 1 ≤ Nat.log 2 testU ^ 3 := Nat.one_le_pow 3 _ (by omega)
    nlinarith
  have hbds := card_curBridgeSet_bounds node10 (hg node10).1 (hg node10).2
    ⟨hloA, hhiA⟩ ⟨hloB, hhiB⟩ ht1
  refine ⟨Ao, An, θ, hneAB, fun _ => ⟨hloA, hhiA⟩, fun _ => ⟨hloB, hhiB⟩, hmass, hθ,
    curBridgeSet_zero (bridgeStepBits canonP) θ Ao An node10,
    curBridgeSet_end (bridgeStepBits canonP) θ Ao An node10,
    curBridgeSet_succ_eq (bridgeStepBits canonP) θ Ao An node10 1,
    hbds.1, hbds.2,
    card_roundSlice_lt_delta (hg node10).1
      (hhiA.trans_lt (canonical_nHigh_one_lt_quarter_delta_mul_steps sublinearRegime)) hr1,
    card_curBridgeSet_sdiff_dep_ge ((canonP.nLow_le_nHigh 1).trans
      (canonical_nHigh_one_lt_quarter_delta_mul_steps sublinearRegime).le)
      node10 (hg node10).1 (hg node10).2 hloA hloB hr1⟩

/-! ## Group 3: Relaxed Level-1 Concentration, Pool Params, and `2 * N₁` Conservation -/

open scoped Classical in
theorem reduced_lvl1_and_pool_conservation_test :
    ∃ (S : Finset (canonP.PrimId 1)) (g : canonP.NodeSeed 1),
      #S = canonP.nLow 1 - 2 * canonP.delta 1 ∧
      canonP.IsGoodNodeSeed 1 g S ∧
      canonP.branchFactor 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 ∧
      2 * canonP.delta 1 ≤ canonP.tableCap 1 ∧
      64 ≤ canonP.rootSlabSize ∧
      ∃ (tL ov : Fin (canonP.numNodes 1) → ℕ),
        (∀ v, canonP.branchFactor 1 * canonP.nLow 2 ≤ tL v) ∧
        (∑ v, (tL v + ov v)) ≤ canonP.cap ∧
        canonP.branchFactor 1 * canonP.nLow 2 < tL node10 ∧
        ov node10 ≠ 0 ∧
        (∑ v, ((tL v - canonP.branchFactor 1 * canonP.nLow 2) + ov v)) ≤ canonP.rootValPoolCap := by
  have hle : canonP.nLow 1 - 2 * canonP.delta 1 ≤ Fintype.card (canonP.PrimId 1) :=
    (Nat.sub_le _ _).trans ((canonP.nLow_le_nHigh 1).trans nHigh_one_le_card_primOne)
  obtain ⟨S, _, hcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (canonP.PrimId 1))) hle
  have hlo : canonP.nLow 1 - 2 * canonP.delta 1 ≤ #S := hcard.symm ▸ le_rfl
  have hhi : #S ≤ canonP.nHigh 1 :=
    hcard.symm ▸ (Nat.sub_le _ _).trans (canonP.nLow_le_nHigh 1)
  have h2mul := card_le_two_mul_card_isGoodNodeSeed_lvl1_reduced sublinearRegime S hlo hhi
  have hpos : 0 < #{g : canonP.NodeSeed 1 | canonP.IsGoodNodeSeed 1 g S} := by
    have hcard_pos : 0 < Fintype.card ((canonicalSchedule sublinearRegime).NodeSeed 1) :=
      Fintype.card_pos
    change 0 < #{g : (canonicalSchedule sublinearRegime).NodeSeed 1 |
      (canonicalSchedule sublinearRegime).IsGoodNodeSeed 1 g S}
    omega
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  have hpool := canonical_bridge_pool_params sublinearRegime
  have hslab := canonical_rootSlabSize_ge_64 sublinearRegime
  have hd1_pos : 0 < canonP.delta 1 := delta_one_pos
  let tL : Fin (canonP.numNodes 1) → ℕ :=
    fun v => canonP.branchFactor 1 * canonP.nLow 2 + if v = node10 then canonP.delta 1 else 0
  let ov : Fin (canonP.numNodes 1) → ℕ := fun v => if v = node10 then canonP.delta 1 else 0
  have htL_lo : ∀ v, canonP.branchFactor 1 * canonP.nLow 2 ≤ tL v := fun _ => Nat.le_add_right _ _
  have hsum_le : ∑ v, (tL v + ov v) ≤ canonP.cap := by
    have hsplit : ∑ v, (tL v + ov v) = canonP.numNodes 2 * canonP.nLow 2 + 2 * canonP.delta 1 := by
      rw [Finset.sum_add_distrib]
      have ht : ∑ v : Fin (canonP.numNodes 1), tL v =
          canonP.numNodes 2 * canonP.nLow 2 + canonP.delta 1 := by
        dsimp only [tL]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, canonP.numNodes_succ 1, Nat.mul_assoc]
        simp
      have ho : ∑ v : Fin (canonP.numNodes 1), ov v = canonP.delta 1 := by
        dsimp only [ov]
        simp
      rw [ht, ho]
      omega
    have hroot : canonP.numNodes 1 * canonP.nLow 1 ≤ canonP.cap := by
      have hsub : canonP.nLow 1 ≤ canonP.nFloor 1 := Nat.sub_le _ _
      calc canonP.numNodes 1 * canonP.nLow 1 ≤ canonP.numNodes 1 * canonP.nFloor 1 :=
            Nat.mul_le_mul_left _ hsub
        _ ≤ canonP.nFloor 0 := by
            rw [canonP.numNodes_succ 0, canonP.numNodes_zero, one_mul]
            exact canonP.nFloor_step_le 0 (Nat.zero_lt_two.trans_le canonP.two_le_depth)
        _ = canonP.cap := canonP.nFloor_zero
    have h11 : canonP.numNodes 2 * canonP.nLow 2 + 2 * canonP.delta 1 ≤
        canonP.numNodes 1 * canonP.nLow 1 := by
      have hp1 : canonP.branchFactor 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 :=
        hpool.1
      have hmul := Nat.mul_le_mul_left (canonP.numNodes 1) hp1
      rw [Nat.mul_add, ← Nat.mul_assoc, ← canonP.numNodes_succ 1] at hmul
      dsimp only [Nat.reduceAdd] at hmul
      have hle2 : 2 * canonP.delta 1 ≤ canonP.numNodes 1 * (2 * canonP.delta 1) :=
        Nat.le_mul_of_pos_left _ (canonP.numNodes_pos 1)
      omega
    rw [hsplit]
    exact h11.trans hroot
  have htL_gt : canonP.branchFactor 1 * canonP.nLow 2 < tL node10 := by
    dsimp only [tL]
    simp [hd1_pos]
  have hov0 : ov node10 ≠ 0 := by
    dsimp only [ov]
    simp [hd1_pos.ne']
  refine ⟨S, g, hcard, (Finset.mem_filter.mp hg).2, hpool.1, hpool.2, hslab,
    tL, ov, htL_lo, hsum_le, htL_gt, hov0,
    bridge_two_bucket_pool_conservation tL ov htL_lo hsum_le⟩

/-! ## Group 4: `buildTreeFromSeeds` and `WaitEntries` Transitions -/

private theorem exists_erasable_key (seeds : canonP.SeedAssignment)
    (S : Finset (Fin canonP.paddedUniv)) (hcard : #S = canonP.cap)
    (hgood : seeds.AllGoodSeeds S) :
    ∃ x ∈ S, seeds.AllGoodSeeds (S.erase x) := by
  have hsum0 := TreeSchedule.TreeState.activeAt_filter_card_eq_sum_children seeds S
    (Nat.zero_lt_of_lt one_lt_depth) root0 (fun _ => True)
  simp only [Finset.filter_true, seeds.activeAt_zero, hcard] at hsum0
  have hex_b : ∃ b : Fin (2 ^ canonP.branchBits 0),
      canonP.nLow 1 < #(seeds.activeAt S 1 one_le_depth (canonP.childNodeEquiv 0 (root0, b))) := by
    by_contra hno
    push Not at hno
    have hsum_le : canonP.cap ≤ 2 ^ canonP.branchBits 0 * canonP.nLow 1 := by
      calc canonP.cap = ∑ b : Fin (2 ^ canonP.branchBits 0),
            #(seeds.activeAt S 1 one_le_depth (canonP.childNodeEquiv 0 (root0, b))) := hsum0
        _ ≤ ∑ _b : Fin (2 ^ canonP.branchBits 0), canonP.nLow 1 :=
            Finset.sum_le_sum fun b _ => hno b
        _ = 2 ^ canonP.branchBits 0 * canonP.nLow 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hbf : 2 ^ canonP.branchBits 0 * canonP.nFloor 1 ≤ canonP.cap :=
      canonP.nFloor_zero ▸ canonP.nFloor_step_le 0 (Nat.zero_lt_of_lt one_lt_depth)
    have hnl1 : canonP.nLow 1 = canonP.nFloor 1 - canonP.delta 1 := by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_right (by decide : 1 ≠ 0)]
    have hpos1 : 1 ≤ 2 ^ canonP.branchBits 0 * canonP.delta 1 :=
      Nat.mul_pos (Nat.two_pow_pos _) delta_one_pos
    have hde :
        2 ^ canonP.branchBits 0 * canonP.delta 1 ≤ 2 ^ canonP.branchBits 0 * canonP.nFloor 1 :=
      Nat.mul_le_mul_left _ (canonP.delta_lt_nFloor 1 le_rfl one_le_depth).le
    rw [hnl1, Nat.mul_sub] at hsum_le
    have hcontra := hbf.trans hsum_le
    omega
  obtain ⟨b, hb⟩ := hex_b
  let u1 := canonP.childNodeEquiv 0 (root0, b)
  let sl := TreeSchedule.canonicalStoreLvl seeds S hgood
  have hvsl := TreeSchedule.validStoreLvl_canonicalStoreLvl seeds S hgood
  have hpart1 : #((seeds.activeAt S 1 one_le_depth u1).filter fun x => sl x = 1) +
      2 ^ canonP.branchBits 1 * canonP.nLow 2 = #(seeds.activeAt S 1 one_le_depth u1) :=
    hvsl.card_filter_eq_one_add u1
  have hpool1 : 2 ^ canonP.branchBits 1 * canonP.nLow 2 + 2 * canonP.delta 1 ≤ canonP.nLow 1 :=
    (canonical_bridge_pool_params sublinearRegime).1
  have hpos_r : 0 < #((seeds.activeAt S 1 one_le_depth u1).filter fun x => sl x = 1) := by
    have hu1_gt : canonP.nLow 1 < #(seeds.activeAt S 1 one_le_depth u1) := hb
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_r
  obtain ⟨hx_a, hx_sl⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxS, hxu⟩ := TreeSchedule.SeedAssignment.mem_activeAt_iff.mp hx_a
  refine ⟨x, hxS, (seeds.allGoodSeeds_erase_iff hgood hxS).mpr ⟨?_, fun ℓ h1 hℓ => ?_⟩⟩
  · dsimp only [TreeSchedule.nLow]
    rw [ite_eq_left rfl, Finset.card_erase_of_mem hxS, hcard]
  · rcases eq_or_lt_of_le h1 with rfl | h2
    · rw [hxu]
      exact hb
    · have hpart : #((seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)).filter fun y => sl y < ℓ) +
          canonP.nLow ℓ = #(seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)) :=
        hvsl.card_filter_lt_add_nLow h2 hℓ (seeds.nodeAt ℓ hℓ x)
      have hx_f : x ∈ (seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)).filter fun y => sl y < ℓ :=
        Finset.mem_filter.mpr ⟨TreeSchedule.SeedAssignment.mem_activeAt_iff.mpr ⟨hxS, rfl⟩,
          by omega⟩
      have := Finset.card_pos.mpr ⟨x, hx_f⟩
      omega

theorem waitEntries_buildTreeFromSeeds_test
    (scheme : DynamicMatching.Scheme
      (2 ^ canonP.idBits canonP.depth) (canonP.nLow canonP.depth)) :
    ∃ (st st_del : canonP.TreeState) (d_del : canonP.PaddedDict)
      (x0 : Fin canonP.paddedUniv) (u_d : Fin (canonP.numNodes canonP.depth))
      (v0 : Fin canonP.valBound),
      x0 ∈ canonP.paddedDom canonP.initPaddedDict ∧
      canonP.paddedDom d_del = (canonP.paddedDom canonP.initPaddedDict).erase x0 ∧
      x0 ∉ canonP.paddedDom d_del ∧
      u_d = st.seeds.nodeAt canonP.depth le_rfl x0 ∧
      waitEntriesOf canonP st 1 0 = [] ∧
      (st.leaves u_d).dom =
        leafDomOfWaitEntries canonP st.seeds (waitEntriesOf canonP st)
          (canonP.paddedDom canonP.initPaddedDict) u_d ∧
      (∃ sl : Fin canonP.paddedUniv → ℕ,
        st.WellFormedPadded scheme canonP.initPaddedDict sl ∧
        sl x0 = storeLvlOfWaitEntries canonP st.seeds (waitEntriesOf canonP st) x0) ∧
      waitEntriesOf canonP (st.rawOverwrite scheme x0 v0) = waitEntriesOf canonP st ∧
      waitEntriesOf canonP (st.normalDeleteMem scheme x0) =
        stepWaitDeleteAt canonP (waitEntriesOf canonP st) canonP.depth
          (st.seeds.nodeAt canonP.depth le_rfl x0).val
          (st.seeds.idAt canonP.depth one_le_depth le_rfl x0).val ∧
      ∃ (sl_del : Fin canonP.paddedUniv → ℕ)
        (hwf_del : st_del.WellFormedPadded scheme d_del sl_del)
        (hx_fresh : x0 ∉ canonP.paddedDom d_del)
        (hg' : st_del.seeds.AllGoodSeeds (Insert.insert x0 (canonP.paddedDom d_del))),
        waitEntriesOf canonP (st_del.normalInsertFresh hwf_del x0 v0 hx_fresh hg') =
          stepWaitNormalInsert canonP st_del.seeds (waitEntriesOf canonP st_del) x0 := by
  let S0 := canonP.paddedDom canonP.initPaddedDict
  have hm := canonP.matchesExternal_initPaddedDict
  have hex := TreeSchedule.exists_allGoodSeeds sublinearConcentrationReady
    ⟨by
      dsimp only [TreeSchedule.nLow]
      rw [ite_eq_left rfl]
      exact hm.card_lo,
    by
      dsimp only [TreeSchedule.nHigh]
      rw [ite_eq_left rfl]
      exact hm.card_hi⟩
  obtain ⟨seeds, hgood⟩ := hex
  have hcard0 : #S0 = canonP.cap := by
    rw [show S0 = canonP.paddedDom canonP.initPaddedDict from rfl, canonP.paddedDom_initPaddedDict,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x0, hx0, hgood_del⟩ := exists_erasable_key seeds S0 hcard0 hgood
  let d_del : canonP.PaddedDict := Function.update canonP.initPaddedDict x0 none
  have hdom_del : canonP.paddedDom d_del = S0.erase x0 := canonP.paddedDom_update_none ..
  have hgood_d_del : seeds.AllGoodSeeds (canonP.paddedDom d_del) := hdom_del ▸ hgood_del
  let st := canonP.buildTreeFromSeeds scheme canonP.initPaddedDict canonP.cap seeds hgood
  have hwf := canonP.wellFormedPadded_buildTreeFromSeeds scheme canonP.initPaddedDict
    canonP.cap seeds hgood
  let st_del := canonP.buildTreeFromSeeds scheme d_del (canonP.cap - 1) seeds hgood_d_del
  have hwf_del := canonP.wellFormedPadded_buildTreeFromSeeds scheme d_del (canonP.cap - 1)
    seeds hgood_d_del
  let u_d := st.seeds.nodeAt canonP.depth le_rfl x0
  let v0 : Fin canonP.valBound := ⟨0, canonP.val_pos⟩
  have hx_fresh : x0 ∉ canonP.paddedDom d_del := by
    rw [hdom_del]
    exact Finset.notMem_erase _ _
  have hwe_one : waitEntriesOf canonP st 1 0 = [] := by
    dsimp only [waitEntriesOf]
    rw [dite_eq_right (by omega)]
  have hg' : st_del.seeds.AllGoodSeeds (Insert.insert x0 (canonP.paddedDom d_del)) := by
    rw [canonP.seeds_buildTreeFromSeeds, hdom_del, Finset.insert_erase hx0]
    exact hgood
  exact ⟨st, st_del, d_del, x0, u_d, v0, hx0, hdom_del, hx_fresh, rfl, hwe_one,
    leafDom_eq_of_wellFormedPadded hwf u_d,
    ⟨_, hwf, storeLvl_eq_of_waitEntries hwf hx0⟩,
    waitEntriesOf_rawOverwrite st x0 v0,
    waitEntriesOf_normalDeleteMem hwf hx0,
    _, hwf_del, hx_fresh, hg',
    waitEntriesOf_normalInsertFresh hwf_del x0 v0 hx_fresh hg'⟩

theorem stepWaitDeleteAt_base_eq :
    stepWaitDeleteAt canonP (fun _ _ => [(7, 1)]) 0 0 0 0 0 = [(7, 1)] := rfl

/-- Non-canonical `BridgeReady` witness at `tBits = Nat.log 2 canonP.cap ≠ bridgeStepBits canonP`.
-/
theorem noncanonical_bridgeReady_witness :
    let tBits := Nat.log 2 canonP.cap
    tBits ≠ bridgeStepBits canonP ∧ BridgeReady canonP tBits := by
  have hlt : bridgeStepBits canonP < Nat.log 2 canonP.cap :=
    (canonical_bridgeStepBits_lt_log sublinearRegime).trans_eq
      (congrArg (Nat.log 2) (canonicalSchedule_cap sublinearRegime).symm)
  exact ⟨hlt.ne', ⟨le_rfl, (canonical_bridgeReady sublinearRegime).var_le_quarter_sq⟩⟩

end CslibFrontierTests.DataStructure.SubconstantBridgeMath
