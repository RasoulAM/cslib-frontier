/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Harvest
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.HarvestLeaf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Shared Framing, Read-Only Root-Subtree Harvest, and Cost Bounds

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Provides the `CoreRegion.bridgeSeed`
extractor and parameter-validity certificate, `CoreRegion` framing helpers preserving
`Layout.TreeMemRep` across `CoreRegion.altSeeds` and workspace writes, the `TreeMemRep`-free
read-only level-`1` subtree harvester `harvestRootSubtreeGenProg`, seed-independent level-`1`
rerouting and trigger-key contracts, the prefix-balance checker `checkPrefBalProg`, and the
`≤ n * n` memory-cost bounds re-exported by `GlobalRehash.Scan`.

## Main definitions

* `extractBridgeSeed`, `altTopSeedOf`, `bridgeSeedOf`, `BridgeTriScalars`, `encBridgeTriScalars`,
  `BridgeTriScalars.toParams`, `canonicalBridgeTriScalars`, `canonicalBridgeTriParams`:
  bridge-seed and `base = 0` alternate-top-seed extraction, plus `5`-word / `10`-word trinomial
  parameter bundles for `CoreRegion.bridgeSeed`.
* `scanFootprint`: non-resizing `CoreRegion` footprint over `.scratch`, `.items`, and one counter
  region (`CoreRegion.bucketCnt` or `CoreRegion.rootPref`).
* `HarvestSubtreeEnv`, `encHarvestSubtreeEnv`, `canonicalHarvestSubtreeEnv`,
  `harvestRootSubtreeCost`, `harvestRootSubtreeGenProg`, `HarvestSubtreePre`, `HarvestSubtreeCtx`:
  `59`-word read-only (`opMode = 3`, `stageVals = 0`) level-`1` subtree harvester.
* `PaddedKeyEnc`, `GlobalRehashTrigger`, `GlobalSampleCtx`, `keepKey`, `prefBalIneq`,
  `PrefBalArgs`, `encPrefBalArgs`, `checkPrefBalProg`, `PrefBalPre`, `CheckPrefEnv`,
  `encCheckPrefEnv`, `checkPrefLoopProg`, `CheckPrefLoopPre`: overflow-free padded-key encoding,
  insert/delete trigger contract, filter predicate, `6`-word prefix-balance checker, and `8`-word
  counter-array prefix-balance loop.
* `bridgeEvalCost`, `scanItemCost`, `scanRootCost`, `scanFilteredCost`, `stage1CheckCost`,
  `stage2CheckCost`: worst-case memory-operation budgets for the filtered scan and both checkers.

## Main results

* `sampleBridgeSeed_law`, `canonical_bridgeTriParamsValid`, `canonical_bridgeTri_deg_and_scratch`:
  exact uniform `BridgeSeed` sampling law, canonical `TrinomialParamsValid` over
  `forestBitOffOf P`, and degree / scratch-window containment for bridge-router calls.
* `treeMemRep_of_coreModifies`, `coreModifies_of_region_slice`, `coreModifies_of_scratch`,
  `altSeedBaseOffOf_zero`, `altSeedBaseOffOf_zero_end_le`,
  `extractAltTop_eq_of_coreModifies`, `extractBridgeSeed_eq_of_coreModifies`,
  `canonical_cntRegion_valid`: `coreView` framing, alternate level-`0` seed-slot bounds, and
  counter-region validity.
* `memoryCost_harvestRootSubtree_pos`, `realizesBounded_harvestRootSubtree`,
  `harvestRootSubtree_spec`: `TreeMemRep`-free read-only level-`1` harvest specification and
  `RealizesBounded .exact` (`work = 0`) certificate.
* `val_prim1ToRouterRight_eq`, `val_prim1ToRouterRight_of_key`, `val_nodeAt_one_eq`,
  `reroute_nodeAt_one_eq`, `card_primSetAt_one_eq`, `paddedSplitZero_of_keyEnc`,
  `realizesBounded_checkPrefBal`, `checkPrefBal_framedTriple`, `realizesBounded_checkPrefLoop`,
  `checkPrefLoop_spec`, `fits_of_le_n`,
  `fits_node_one`, `evalBridgeRound_spec`, `routerZero_spec`, `readItemPrimPair_of_coreModifies`:
  overflow-free level-`1` rerouting, level-`1` `primSetAt` cardinality, sentinel-safe splitting,
  prefix-balance and counter-array loop specs, word-fit helpers, and shared bridge-round,
  level-`0` router, and harvested-item read specs.
* `const_mul_log_pow_le`, `prefBal_mul_le_cap`, `bridgeSeedBits_le_cap`, `topSeedBits_le_cap`,
  `scanFilteredCost_le`, `stage1CheckCost_le_sq`, `stage2CheckCost_le_sq`: word-fit,
  polylogarithmic, seed-width, filtered-scan, and `≤ n * n` memory-cost bounds across
  `ValidRegime`.

## Implementation notes

* `harvestRootSubtreeGenProg` chains `harvestRootGenProg`, `harvestInnerGenProg`, and
  `harvestLeavesGenProg` at `opMode = 3` and `stageVals = 0`, keeping `wpOff` populated because
  `harvestInnerGenProg` unconditionally reads the path-descriptor slot. Because `stageVals = 0`
  does not stage leaf low `valLowBitsOf h` bits (`chk = False`), downstream Stage 3 migration
  recovers each departing key's full value via a `TreeMemRep`-free level-`1` delete probe rather
  than full-tree `query` (since overflow buckets in `[N₁, 2 * N₁)` may be non-empty).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open BitPackedArray Bitstream BitstreamSample ClmulTabProg DfsCoordSpec DfsLevelDesc
open Layout LeafMinimap LeafSpillover Ops RootStorage RouterEvalProg SeedSampleBase
open SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace TrinomialEvalProg
open TreeSchedule.SeedAssignment (mem_activeAt_iff)
open scoped BigOperators

/-! ## Section 1: Bridge-Seed Extraction and Canonical Trinomial Parameters -/

/-- Extract a `BridgeSeed P (bridgeStepBits P)` from `[off, off + bridgeSeedBitsOf P)` in `sb` using
the `clmulChunkBits n_clmul`-derived effective limb decomposition. -/
@[expose] def extractBridgeSeed (P : TreeSchedule) (sb off n_clmul w : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed P (bridgeStepBits P) :=
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  extractTrinomialSeed sb off (effChunkBits n_clmul t) (effHalfLimbs n_clmul t)
    (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)) t w
    (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t) mem

/-- Sampling `bridgeSeedBitsOf P` bits via `sampleBitsLoop` induces the exact uniform distribution
`PMF.uniformOfFintype (BridgeSeed P (bridgeStepBits P))` under `extractBridgeSeed`. -/
theorem sampleBridgeSeed_law (P : TreeSchedule) {n_clmul w off : ℕ}
    {env : SampleBitEnv} {s₀ : Memory.State}
    (hw_eq : env.w = w) (hoc_eq : env.oneConst = 1)
    (hc : effChunkBits n_clmul (trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)) ≤ w) :
    (((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env (bridgeSeedBitsOf P) off) s₀).map
      fun p => extractBridgeSeed P env.streamBase off n_clmul w p.2.mem) =
      PMF.uniformOfFintype (BridgeSeed P (bridgeStepBits P)) := by
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  let k := 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0)
  exact sampleBits_equiv_law (bits := k * (2 * 3 ^ t)) (off := off)
    (extract := extractBridgeSeed P env.streamBase off n_clmul w)
    (trinomialBitsEquiv k t) hw_eq ((effChunkBits_pos n_clmul t).trans_le hc) hoc_eq
    fun mem => extractTrinomialSeed_eq_trinomialBitsEquiv hc
      (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t) mem

/-- Five-word bridge-router trinomial scalar bundle complementing `SharedEvalScalars`. -/
structure BridgeTriScalars where
  /-- Starting bit offset of the bridge seed inside the unified bitstream. -/
  seedBitOff : ℕ
  /-- Effective trinomial limb width `effChunkBits P.cap t`. -/
  cEff : ℕ
  /-- Effective half-field limb count `effHalfLimbs P.cap t`. -/
  halfLimbs : ℕ
  /-- Polynomial degree bound `2 * childRouterHalfInd (P.nHigh 0)`. -/
  kDeg : ℕ
  /-- Output round-index bit width `bridgeStepBits P`. -/
  sOut : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `BridgeTriScalars`. -/
word_enc_structure encBridgeTriScalars : BridgeTriScalars where
  seedBitOff : wordWords, cEff : wordWords, halfLimbs : wordWords,
  kDeg : wordWords, sOut : wordWords

instance : WordEncoding BridgeTriScalars := ⟨5, encBridgeTriScalars⟩

/-- Assemble `TrinomialEvalParams` from `SharedEvalScalars` and `BridgeTriScalars`. Kept reducible
so `realize` unfolds the record directly to live registers. -/
abbrev BridgeTriScalars.toParams (br : BridgeTriScalars) (sc : SharedEvalScalars) :
    TrinomialEvalParams :=
  { w := sc.w, streamBase := sc.streamBase, seedBitOff := br.seedBitOff,
    clmulBase := sc.clmulBase, bTri := sc.bTri, scratchBase := sc.scratchBase,
    cEff := br.cEff, halfLimbs := br.halfLimbs, kDeg := br.kDeg, sOut := br.sOut }

/-- Canonical `BridgeTriScalars` for `CoreRegion.bridgeSeed` of schedule `P`. -/
@[expose] def canonicalBridgeTriScalars (P : TreeSchedule) : BridgeTriScalars :=
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  { seedBitOff := workBridgeSeedOffOf P, cEff := effChunkBits P.cap t,
    halfLimbs := effHalfLimbs P.cap t, kDeg := 2 * FeistelPerm.childRouterHalfInd (P.nHigh 0),
    sOut := bridgeStepBits P }

section RegimeArith

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Canonical `TrinomialEvalParams` for evaluating `bridgeRound` from `CoreRegion.bridgeSeed`. -/
@[expose] def canonicalBridgeTriParams
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : TrinomialEvalParams :=
  (canonicalBridgeTriScalars (canonicalSchedule h)).toParams
    (canonicalTreeLayout h w base).dfs.sc

private theorem grNumNodesOneEq (P : TreeSchedule) : P.numNodes 1 = 2 ^ P.branchBits 0 := by
  rw [P.numNodes_succ 0, P.numNodes_zero, one_mul, TreeSchedule.branchFactor]

private theorem grExpLeClogPad (P : TreeSchedule) {s : ℕ} (hs : 2 ^ s ≤ P.paddedUniv) :
    s ≤ Nat.clog 2 (max P.paddedUniv 2) :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((hs.trans (le_max_left _ 2)).trans (Nat.le_pow_clog Nat.one_lt_two _))

section WithH
variable (h : ValidRegime U V n R p_min q_min p_max q_max)

include h in
private theorem grLogPowLe {D : ℕ} (hD1 : 1 ≤ D) (hD : D ≤ 50) : (Nat.log 2 n) ^ D ≤ n := by
  have hsq : 4 * D ^ 2 ≤ 4 * 50 ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hD 2)
  have ⟨hL, hn⟩ := And.intro (log_n_ge_2560000 h) h.two_le_n
  exact (Nat.pow_le_two_pow (b := Nat.log 2 n) hD1 (by omega)).trans
    (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))

include h in
private theorem grLogLtW {w : ℕ} (hU : U ≤ 2 ^ w) : Nat.log 2 n < w := by
  have ⟨hn, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  exact (Nat.log_lt_iff_lt_pow Nat.one_lt_two (show n ≠ 0 by omega)).mpr (by omega)

private theorem grUnivLePad : U ≤ (canonicalSchedule h).paddedUniv := by
  have hu := (canonicalSchedule h).univ_add_cap_le_paddedUniv
  rw [canonicalSchedule_univ h] at hu
  omega

private theorem grClogPadLe :
    1 ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ∧
      Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ≤ (Nat.log 2 n) ^ 2 := by
  have ⟨hp, hL4⟩ := And.intro (h.mul_param_le_log (c := 2) (by decide)) h.four_le_log
  have hexp : 2 * (p_max + 2) * Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 :=
    (Nat.mul_le_mul_right _ (by omega : 2 * (p_max + 2) ≤ Nat.log 2 n)).trans_eq
      (Nat.pow_two _).symm
  have h2 : 2 ≤ 2 ^ (Nat.log 2 n) ^ 2 :=
    Nat.le_self_pow (Nat.ne_of_gt (Nat.one_le_pow 2 _ (by omega))) 2
  exact ⟨(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega), Nat.clog_le_of_le_pow
    (max_le ((paddedUniv_le_two_pow_mul_log h).trans (Nat.pow_le_pow_right Nat.two_pos hexp)) h2)⟩

private theorem grLogLeClogPad :
    Nat.log 2 n ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) := by
  have ⟨hn, h2n, hup⟩ := And.intro h.two_le_n (And.intro h.two_mul_n_le_univ (grUnivLePad h))
  exact grExpLeClogPad (canonicalSchedule h) ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))

private theorem grTriDegLe {T s : ℕ} (hT : T ≤ (canonicalSchedule h).paddedUniv)
    (hs : s ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2)) :
    trinomialDeg T s ≤ 3 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ∧
      trinomialDeg T s ≤ 3 * (Nat.log 2 n) ^ 2 := by
  obtain ⟨hC1, hCL⟩ := grClogPadLe h
  have h1 : trinomialDeg T s ≤ 3 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    (trinomialDeg_le_three_mul T s).trans <| Nat.mul_le_mul_left 3 <|
      max_le (Nat.clog_mono_right 2 (max_le_max_right 2 hT)) (max_le hs hC1)
  exact ⟨h1, h1.trans (Nat.mul_le_mul_left 3 hCL)⟩

private theorem grTriScratchLe {w t : ℕ}
    (hdeg : 2 * 3 ^ t ≤ 3 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2)) :
    packedWords (6 * effHalfLimbs (canonicalSchedule h).cap t)
      (effChunkBits (canonicalSchedule h).cap t) w ≤ scratchWords (canonicalSchedule h) w := by
  have hmul : 6 * effHalfLimbs (canonicalSchedule h).cap t *
      effChunkBits (canonicalSchedule h).cap t = 3 * (2 * 3 ^ t) := by
    rw [Nat.mul_assoc, effHalfLimbs_mul_effChunkBits]
    omega
  dsimp only [scratchWords, packedWords]
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2

private theorem grBridgeDegLe :
    let P := canonicalSchedule h
    trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P) ≤
        3 * Nat.clog 2 (max P.paddedUniv 2) ∧
      trinomialDeg (P.routerRightUniv 0) (bridgeStepBits P) ≤ 3 * (Nat.log 2 n) ^ 2 :=
  grTriDegLe h (routerRightUniv_le_paddedUniv (canonicalSchedule h) (Nat.zero_le _))
    ((canonical_bridgeStepBits_lt_log h).le.trans (grLogLeClogPad h))

private theorem grKDegZeroLe :
    2 * FeistelPerm.childRouterHalfInd ((canonicalSchedule h).nHigh 0) ≤ 8 * Nat.log 2 n := by
  have ⟨hk, hL⟩ :=
    And.intro (canonicalSchedule_childRouterHalfInd_nHigh_zero_le h) (log_n_ge_2560000 h)
  omega

include h in
private theorem grNineLogSqLtU : 9 * (Nat.log 2 n) ^ 2 < U := by
  have ⟨hL, hn, h2n⟩ := And.intro (log_n_ge_2560000 h) (And.intro h.two_le_n h.two_mul_n_le_univ)
  have h9 : 9 * (Nat.log 2 n) ^ 2 ≤ n :=
    ((Nat.mul_le_mul_right _ (by omega : 9 ≤ Nat.log 2 n)).trans_eq (pow_succ' _ 2).symm).trans
      (grLogPowLe h (by decide : 1 ≤ 3) (by decide))
  omega

private theorem grTwoPowBranchZeroLe : 2 ^ (canonicalSchedule h).branchBits 0 ≤ n :=
  (grNumNodesOneEq _).symm.trans_le
    (canonical_numNodes_le_n h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth))

/-- The canonical bridge-router field degree fits strictly below `U`, and its trinomial scratch
window lies inside `CoreRegion.scratch`. -/
theorem canonical_bridgeTri_deg_and_scratch (w base : ℕ) :
    let P := canonicalSchedule h
    let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
    2 * 3 ^ t < U ∧
      triScratchSet w (canonicalBridgeTriParams h w base) ⊆
        Set.Ico base (base + scratchWords P w) := by
  intro P t
  obtain ⟨hdegC, hdegL⟩ := grBridgeDegLe h
  change 2 * 3 ^ t ≤ 3 * (Nat.log 2 n) ^ 2 at hdegL
  have h9U := grNineLogSqLtU h
  exact ⟨by omega, fun _ ⟨ha, hb⟩ =>
    ⟨ha, hb.trans_le (Nat.add_le_add_left (grTriScratchLe h hdegC) base)⟩⟩

end WithH

/-- Canonical `TrinomialParamsValid` certificate for `canonicalBridgeTriParams h w base` scoped to
the pre-forest bitstream prefix `forestBitOffOf (canonicalSchedule h)`. -/
theorem canonical_bridgeTriParamsValid {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State} (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hfit : Fits w ((canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) :
    TrinomialParamsValid w (forestBitOffOf (canonicalSchedule h))
      (trinomialStep ((canonicalSchedule h).routerRightUniv 0)
        (bridgeStepBits (canonicalSchedule h)))
      (canonicalBridgeTriParams h w base) s := by
  let P := canonicalSchedule h
  let t := trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)
  have ⟨hLw, h9U⟩ := And.intro (grLogLtW h hU) (grNineLogSqLtU h)
  have hk_le := grKDegZeroLe h
  obtain ⟨hdegC, hdegL⟩ := grBridgeDegLe h
  change 2 * 3 ^ t ≤ 3 * (Nat.log 2 n) ^ 2 at hdegL
  have hL0_le : effHalfLimbs P.cap t ≤ 3 ^ t :=
    (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq (effHalfLimbs_mul_effChunkBits _ _)
  have hL_sq : Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 := Nat.le_self_pow (by decide) _
  have hscr_cl : base + packedWords (6 * effHalfLimbs P.cap t) (effChunkBits P.cap t) w ≤
      base + scratchWords P w := Nat.add_le_add_left (grTriScratchLe h hdegC) base
  have hscr_sb : base + packedWords (6 * effHalfLimbs P.cap t) (effChunkBits P.cap t) w ≤
      (canonicalTreeLayout h w base).mm.streamBase := hscr_cl.trans (Nat.le_add_right _ _)
  exact
    { w_eq := rfl, w_pos := by omega, cEff_pos := effChunkBits_pos _ _,
      cEff_le_bTri := effChunkBits_le_clmulChunkBits _ _,
      two_bTri_lt_w := canonical_two_mul_clmulChunkBits_lt_w h hU,
      halfLimbs_pos := effHalfLimbs_pos _ _,
      halfLimbs_mul_cEff := effHalfLimbs_mul_effChunkBits _ _,
      fits_six_halfLimbs := show 6 * effHalfLimbs P.cap t < 2 ^ w by omega,
      fits_kDeg :=
        show 2 * FeistelPerm.childRouterHalfInd ((canonicalSchedule h).nHigh 0) < 2 ^ w by omega,
      sOut_lt_w := (canonical_bridgeStepBits_lt_log h).trans hLw,
      seed_end_le := coreStreamCut_mono h (by decide : 20 ≤ 23),
      fits_totalBits := (canonical_preForest_ctx h hU).fit_fbo,
      stream_le_frontier := hfr, fits_stream_end := hfit,
      clmul_le_frontier := (Nat.le_add_right _ _).trans hfr,
      fits_clmul_end := (Nat.le_add_right _ _).trans_lt hfit,
      scratch_le_frontier := (hscr_sb.trans (Nat.le_add_right _ _)).trans hfr,
      fits_scratch_end := (hscr_sb.trans (Nat.le_add_right _ _)).trans_lt hfit,
      stream_disjoint_scratch := Or.inr hscr_sb, clmul_disjoint_scratch := Or.inr hscr_cl }

/-! ## Section 2: `CoreRegion` Footprints and Framing -/

/-- Non-resizing `CoreRegion` footprint covering `.scratch`, `.items`, and `cntReg`. -/
@[expose] def scanFootprint (cntReg : CoreRegion) : StoreFootprint CoreRegion where
  bits rg := Set.ofPred fun _ => rg = .scratch ∨ rg = .items ∨ rg = cntReg
  resize := ∅

/-- Preserve `Layout.TreeMemRep` and `rootForestPot` across any non-resizing `coreView` transition
confined to `nonRepStreamRegions` (including `CoreRegion.altSeeds`) that leaves `.clmul` untouched.
-/
theorem treeMemRep_of_coreModifies {w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {F : StoreFootprint CoreRegion}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep : TreeMemRep h w base scheme st padCard mem)
    (hmod : ModifiesStore F (coreView h w base mem) (coreView h w base mem'))
    (hres : ∀ rg, rg ∉ F.resize) (hcl : ∀ i, i ∉ F.bits .clmul)
    (hF : ∀ rg i, i ∈ F.bits rg → rg ∈ nonRepStreamRegions) :
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem := by
  have hsr := (treeMemRep_iff_treeStoreRep h hU le_rfl scheme st mem).mp hrep
  have hcl_pw : (coreView h w base mem' .clmul).packWords w =
      (coreView h w base mem .clmul).packWords w := by
    funext a
    dsimp only [Cslib.WordRAM.AddressSpace.packWords, Cslib.WordRAM.AddressSpace.readBits]
    rw [hmod.toBits_eq (hres .clmul) hcl]
  have hcl' : ClmulTabRep 0 (clmulChunkBits (canonicalSchedule h).cap) w
      ((coreView h w base mem' .clmul).packWords w) := hcl_pw.symm ▸ hsr.clmulRep
  have hport (rg : CoreRegion) (hrg : rg = .rootMeta ∨ rg = .rootPoolDir) :=
    hmod.toBits_eq (hres rg) fun i hi => by
      have hm := hF rg i hi
      rcases hrg with rfl | rfl <;>
        (simp only [nonRepStreamRegions, Set.mem_ofPred_eq] at hm
         exact absurd hm (by decide))
  refine ⟨(treeMemRep_iff_treeStoreRep h hU le_rfl scheme st mem').mpr ?_,
    rootForestPot_congr h hU le_rfl (hport .rootMeta (Or.inl rfl))
      (hport .rootPoolDir (Or.inr rfl))⟩
  exact hsr.of_node_write (S := ∅) le_rfl (canonicalSchedule h).two_le_depth
    ⟨0, (canonicalSchedule h).numNodes_pos 2⟩ hmod hres (fun rg i hi => Or.inl (hF rg i hi))
    hcl' rfl rfl rfl (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ h0 hk => by
      dsimp only at h0 hk ⊢
      rwa [funext fun f => hk f (Set.notMem_empty f)])
    (fun _ h0 hk => by
      dsimp only at h0 hk ⊢
      rwa [funext fun f => hk f (Set.notMem_empty f)])

/-- Lift a `queryModSet` transition preserving every single bit outside `[a, b)` inside a single
`CoreRegion` `r` into `ModifiesStore G` on `coreView`. -/
theorem coreModifies_of_region_slice {w base a b : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    (r : CoreRegion) {s s' : Memory.State}
    (hscr : ∀ j, j ∈ G.bits .scratch)
    (hmod : Memory.Modifies (queryModSet h w base) s s')
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hlo : coreStreamCut h r.toFin.val ≤ a)
    (hhi : b ≤ coreStreamCut h (r.toFin.val + 1))
    (hin : ∀ j, a ≤ coreStreamCut h r.toFin.val + j →
      coreStreamCut h r.toFin.val + j < b → j ∈ G.bits r)
    (hbits : ∀ o, (o + 1 ≤ a ∨ b ≤ o) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o 1 w s.mem) :
    ModifiesStore G (coreView h w base s.mem) (coreView h w base s'.mem) :=
  (coreModifies_of_scratch_stream_bits h G hscr hmod hfr
    fun o _ hout => hbits o (hout r hlo hhi hin)).mono
    (fun _ => subset_rfl) (Set.empty_subset _)

/-- Lift a `CoreRegion.scratch`-only `Memory.Modifies` transition into `ModifiesStore G` on
`coreView` whenever `G` allows all `.scratch` bits. -/
theorem coreModifies_of_scratch {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    {s s' : Memory.State} (hscr : ∀ j, j ∈ G.bits .scratch)
    (hmod : Memory.Modifies (Set.Ico base (base + scratchWords (canonicalSchedule h) w)) s s')
    (hfr : base + totalSpaceWords h w ≤ s.frontier) :
    ModifiesStore G (coreView h w base s.mem) (coreView h w base s'.mem) := by
  have hfr_fbo : base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier :=
    canonical_forest_frontier hfr
  refine (coreModifies_of_scratch_stream_bits (tot := forestBitOffOf (canonicalSchedule h))
    h G hscr (hmod.mono Set.subset_union_left) hfr fun o ho _ => ?_).mono
    (fun _ => subset_rfl) (Set.empty_subset _)
  have hw : 0 < w := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho)
  have hdiv : o / w < packedWords (forestBitOffOf (canonicalSchedule h)) 1 w :=
    (Nat.div_lt_iff_lt_mul hw).mpr ho
  have hlt := Nat.mod_lt o hw
  have hweq := hmod.2
    (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w + o / w)
    (by omega) (fun ⟨_, h2⟩ =>
      Nat.not_lt_of_ge ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) h2)
  dsimp only [readBitsAt, readBitSlice]
  simp only [Nat.min_eq_left (by omega : 1 ≤ w - o % w), Nat.sub_self, Nat.pow_zero,
    Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero, hweq]

/-- The alternate level-`0` seed starts at `altSeedRegionOffOf P`. -/
theorem altSeedBaseOffOf_zero (P : TreeSchedule) :
    altSeedBaseOffOf P 0 = altSeedRegionOffOf P := by
  simp only [altSeedBaseOffOf, Finset.range_zero, Finset.sum_empty, Nat.add_zero]

/-- The alternate level-`0` seed slot fits below `waitRegionOffOf P`. -/
theorem altSeedBaseOffOf_zero_end_le (P : TreeSchedule) :
    altSeedBaseOffOf P 0 + P.nodeHashSeedBits 0 ≤ waitRegionOffOf P := by
  simpa only [Nat.zero_mul, Nat.add_zero] using
    (seedBaseOffOf_add_nodeHashSeedBits_le P (Nat.zero_le _) (P.numNodes_pos 0)).2

/-- Preserve the alternate level-`0` node seed across any `coreView` transition that leaves
`CoreRegion.altSeeds` untouched. -/
theorem extractAltTop_eq_of_coreModifies {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hmod : ModifiesStore F (coreView h w base mem) (coreView h w base mem'))
    (hout : ∀ i, i ∉ F.bits .altSeeds) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap w mem' =
      extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap w mem :=
  extractNodeSeed_canonical_congr h hU fun _ hlo hhi =>
    readBitsAt_eq_of_coreView h .altSeeds hmod (canonical_preForest_ctx h hU).w_pos
      ((altSeedBaseOffOf_zero (canonicalSchedule h)).symm.trans_le hlo)
      (hhi.trans_le (altSeedBaseOffOf_zero_end_le (canonicalSchedule h))) (fun _ _ => hout _)

/-- Preserve the canonical bridge seed across any `coreView` transition that leaves
`CoreRegion.bridgeSeed` untouched. -/
theorem extractBridgeSeed_eq_of_coreModifies {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hmod : ModifiesStore F (coreView h w base mem) (coreView h w base mem'))
    (hout : ∀ i, i ∉ F.bits .bridgeSeed) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap w mem' =
      extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap w mem :=
  extractTrinomialSeed_congr_reads (hdeg := two_mul_effHalfLimbs_mul_effChunkBits _ _)
    fun _ hlo hhi =>
      readBitsAt_eq_of_coreView h .bridgeSeed hmod
        ((effChunkBits_le_clmulChunkBits (canonicalSchedule h).cap _).trans
          (Ops.canonical_seed_widths_le_w h hU).1) hlo hhi
        (fun _ _ => hout _)

/-- Both `CoreRegion.bucketCnt` and `CoreRegion.rootPref` hold `P.numNodes 1` packed
`ptrBitsOf P`-bit counters inside their `coreStreamCut` span and yield a valid `BucketCntEnv`
within `forestBitOffOf P`. -/
theorem canonical_cntRegion_valid {w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    {cntReg : CoreRegion} (hreg : cntReg = .bucketCnt ∨ cntReg = .rootPref) :
    let P := canonicalSchedule h
    let off := coreStreamCut h cntReg.toFin.val
    off + P.numNodes 1 * ptrBitsOf P ≤ coreStreamCut h (cntReg.toFin.val + 1) ∧
    BucketCntValid w (forestBitOffOf P)
      { w := w, streamBase := (canonicalTreeLayout h w base).mm.streamBase,
        cntBitOff := off, cntBits := ptrBitsOf P, numBuckets := P.numNodes 1 } s := by
  intro P off
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  have hhi : off + P.numNodes 1 * ptrBitsOf P ≤ coreStreamCut h (cntReg.toFin.val + 1) := by
    rcases hreg with rfl | rfl
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
  have hfbo : coreStreamCut h (cntReg.toFin.val + 1) ≤ forestBitOffOf P := by
    rcases hreg with rfl | rfl
    · exact coreStreamCut_mono h (by decide : 18 ≤ 23)
    · exact coreStreamCut_mono h (by decide : 19 ≤ 23)
  exact ⟨hhi, rfl, hpb1, hpbw, (canonical_preForest_ctx h hU).fit_fbo,
    hhi.trans hfbo, canonical_forest_frontier hfr⟩

end RegimeArith

/-! ## Section 3: Read-Only Level-`1` Root-Subtree Harvest -/

/-- `59`-word runtime environment for `harvestRootSubtreeGenProg` (`RootForestEnv` [14] +
`LeafStageEnv` [22] + `LeafSpillParams` [5] + `DescLookupEnv` [9] + `ItemBufEnv` [5] + 4 scalars).
-/
structure HarvestSubtreeEnv where
  /-- Level-`1` root-forest environment (`tl.fe`). -/
  fe : RootForestEnv
  /-- Leaf-header staging and minimap environment (`tl.leafStageEnv`). -/
  ls : LeafStageEnv
  /-- Leaf spillover unpacking parameters (`tl.sp`). -/
  sp : LeafSpillParams
  /-- Level-descriptor and seed-evaluation environment (`descEnvOf tl`). -/
  de : DescLookupEnv
  /-- Packed subtree item-buffer environment (`canonicalItemBuf h w base`). -/
  buf : ItemBufEnv
  /-- Base bit offset of the inner-node payload region (`payloadBaseOffOf h`). -/
  payloadBaseOff : ℕ
  /-- Path-descriptor stack offset (`workPathOffOf P`), still read by `harvestInnerGenProg` at
  `opMode = 3`. -/
  wpOff : ℕ
  /-- Base bit offset of the persistent Pascal table (`chooseTabOffOf P`). -/
  chooseOff : ℕ
  /-- Low-value bit width (`valLowBitsOf h`). -/
  valLowBits : ℕ
  deriving DecidableEq

/-- Faithful `59`-word register encoding of `HarvestSubtreeEnv`. -/
word_enc_structure encHarvestSubtreeEnv : HarvestSubtreeEnv where
  fe : encRootForestEnv, ls : encLeafStageEnv, sp : encLeafSpillParams,
  de : encDescLookupEnv, buf : encItemBufEnv, payloadBaseOff : wordWords,
  wpOff : wordWords, chooseOff : wordWords, valLowBits : wordWords

instance : WordEncoding HarvestSubtreeEnv := ⟨59, encHarvestSubtreeEnv⟩

/-- Canonical `HarvestSubtreeEnv` for `canonicalTreeLayout h w base`. -/
@[expose] def canonicalHarvestSubtreeEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : HarvestSubtreeEnv :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  { fe := tl.fe, ls := tl.leafStageEnv, sp := tl.sp, de := descEnvOf tl,
    buf := canonicalItemBuf h w base, payloadBaseOff := payloadBaseOffOf h,
    wpOff := workPathOffOf P, chooseOff := chooseTabOffOf P, valLowBits := valLowBitsOf h }

/-- Memory-operation cost bound for read-only harvesting of a level-`1` subtree whose root table
holds `tc` active dense slots. -/
@[expose] def harvestRootSubtreeCost (P : TreeSchedule) (tc : ℕ) : ℕ :=
  48 + harvestRootCost P tc + harvestInnerCost P 1 + harvestLeavesCost P 1 0

private abbrev grHvLoc (hv : HarvestSubtreeEnv) : LevelDescLoc :=
  { streamBase := hv.de.sc.streamBase, descBaseOff := hv.de.descBaseOff,
    fieldBits := hv.de.descFieldBits, wordBits := hv.de.sc.w, level := hv.ls.depth }

private abbrev grHvEmit (hv : HarvestSubtreeEnv) (u1 : ℕ) : EmitCoordEnv :=
  ⟨hv.de, hv.buf, 1, u1, hv.valLowBits⟩

private abbrev grHvIp (hv : HarvestSubtreeEnv) : InnerEnvParams :=
  { streamBase := hv.ls.mm.streamBase, w := hv.ls.mm.w, descBaseOff := hv.de.descBaseOff,
    descFieldBits := hv.de.descFieldBits, payloadBaseOff := hv.payloadBaseOff,
    valBits := hv.fe.valBits }

private abbrev grHvS3 (hv : HarvestSubtreeEnv) : Sub3Params :=
  ⟨hv.ls.sub3BaseOff, hv.ls.sub3TotalBits, hv.ls.cumBranchBits3⟩

/-- Non-exposed read-only (`opMode = 3`, `stageVals = 0`) `Memory.Prog` harvesting every active key
of level-`1` subtree `u1` into `hv.buf` starting at slot `0`, returning the emitted count. -/
def harvestRootSubtreeGenProg : HarvestSubtreeEnv × ℕ → Memory.Prog ℕ
  | (hv, u1) => do
    let dD ← readLevelDescGenProg (grHvLoc hv)
    let qB := hv.fe.fpBits >>> 2
    let emit := grHvEmit hv u1
    let e1 ← harvestRootGenProg ⟨hv.fe, emit, qB, 3, 0, 0⟩
    let e2 ← harvestInnerGenProg ⟨grHvIp hv, grHvS3 hv, emit, hv.ls.depth, hv.wpOff, qB, 3, e1⟩
    harvestLeavesGenProg ⟨hv.ls, hv.sp, emit, hv.chooseOff, dD.idBits, qB, 3, 0, 0, 0, e2⟩

/-- Non-exposed safety domain for `harvestRootSubtreeGenProg`, discharged by
`harvestRootSubtree_spec`. -/
def HarvestSubtreePre (w : ℕ) : HarvestSubtreeEnv × ℕ → Memory.State → Prop
  | (hv, u1), s =>
    let pD := readLevelDescGenProg (grHvLoc hv)
    let s0 := (Memory.spec 0).clientState s pD
    let qB := hv.fe.fpBits >>> 2
    let emit := grHvEmit hv u1
    let pR := harvestRootGenProg ⟨hv.fe, emit, qB, 3, 0, 0⟩
    let s1 := (Memory.spec 0).clientState s0 pR
    let pI := harvestInnerGenProg
      ⟨grHvIp hv, grHvS3 hv, emit, hv.ls.depth, hv.wpOff, qB, 3,
        (Memory.spec 0).clientResult s0 pR⟩
    2 ≤ w ∧ LevelDescAccessPre w (grHvLoc hv) s ∧
    HarvestRootPre w ⟨hv.fe, emit, qB, 3, 0, 0⟩ s0 ∧
    HarvestInnerPre w
      ⟨grHvIp hv, grHvS3 hv, emit, hv.ls.depth, hv.wpOff, qB, 3,
        (Memory.spec 0).clientResult s0 pR⟩ s1 ∧
    HarvestLeavesPre w ⟨hv.ls, hv.sp, emit, hv.chooseOff,
      ((Memory.spec 0).clientResult s pD).idBits, qB,
      3, 0, 0, 0, (Memory.spec 0).clientResult s1 pI⟩ ((Memory.spec 0).clientState s1 pI)

/-- `harvestRootSubtreeGenProg` always issues at least one memory operation (from its opening
`readLevelDescGenProg` call). -/
theorem memoryCost_harvestRootSubtree_pos (a : HarvestSubtreeEnv × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (harvestRootSubtreeGenProg a) s := by
  rcases a with ⟨hv, u1⟩
  refine one_le_memoryCost_bind_left ?_
  obtain ⟨_, hc, _⟩ := readLevelDesc_state_and_cost (grHvLoc hv) s
  omega

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `harvestRootSubtreeGenProg`. -/
theorem realizesBounded_harvestRootSubtree :
    RealizesBounded .exact harvestRootSubtreeGenProg encode encode
      HarvestSubtreePre (fun _ _ => 0) := by
  realize [realizesBounded_readLevelDescGen, realizesBounded_harvestRoot,
    realizesBounded_harvestInner, realizesBounded_harvestLeaves]
  all_goals
    rcases d with ⟨hv, u1⟩
    obtain ⟨hw2, hd, hr, hi, hl⟩ := h
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw2
    first | exact hd | exact hr | exact hi | exact hl | wram_omega [h4]

section HarvestSubtreeSpec

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Bundled `TreeMemRep`-free canonical preconditions for `harvestRootSubtree_spec`, scoped to a
single level-`1` `RootSubtreeRep` and `SharedRootPoolRep` (arbitrary `cnts` on
`[0, 2 * P.numNodes 1)`, no lower bound on `tc`). -/
structure HarvestSubtreeCtx (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base tc : ℕ)
    (scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth))
    (st : (canonicalSchedule h).TreeState) (cnts : ℕ → ℕ) (vals : ℕ → ℕ → ℕ) (row : ℕ → ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (S_dom : Finset (Fin (canonicalSchedule h).paddedUniv))
    (sl : Fin (canonicalSchedule h).paddedUniv → ℕ)
    (valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound)
    (s₀ : Memory.State) : Prop where
  /-- Key universe fits in `2 ^ w`. -/
  u_le : U ≤ 2 ^ w
  /-- Strict value-universe bound required by `HarvestLeavesCtx.v_lt`. -/
  v_lt : V < 2 ^ w
  /-- Full canonical layout lies below `s₀.frontier`. -/
  frontier_le : base + totalSpaceWords h w ≤ s₀.frontier
  /-- Initial state is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s₀
  /-- Primary-bank seeds, descriptors, and `clmul` table are ready in `s₀.mem`. -/
  ready : SeedsAndDescReady h w base seeds s₀.mem
  /-- Shared leaf minimap lookup tables are valid in `s₀.mem`. -/
  mm_rep : MinimapTablesRep (canonicalTreeLayout h w base).mm
    (leafX (canonicalSchedule h)) scheme s₀.mem
  /-- Persistent Pascal binomial table `chooseTab` is valid in `s₀.mem`. -/
  choose_rep : ChooseTabRep (canonicalTreeLayout h w base).mm
    (canonicalTreeLayout h w base).mmRep (chooseTabOffOf (canonicalSchedule h)) s₀.mem
  /-- Level-`1` root-subtree representation of `u₁` on `coreView h w base s₀.mem`. -/
  subtree_rep : RootSubtreeRep (canonicalSchedule h) w scheme st u₁ tc
    ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) u₁).get (coreView h w base s₀.mem)) row
  /-- Shared doubled root value pool representation on `coreView h w base s₀.mem`. -/
  pool_rep : SharedRootPoolRep h w cnts vals
    (coreView h w base s₀.mem .rootPoolDir) ((rootPoolValSpan h).get (coreView h w base s₀.mem))
  /-- Active dense count `tc` fits in pool bucket `cnts u₁.val`. -/
  tc_le_cnt : tc ≤ cnts u₁.val
  /-- Pool bucket `u₁.val` agrees with `row` on `[0, tc)`. -/
  row_eq : ∀ i < tc, vals u₁.val i = row i
  /-- Semantic agreement of root table `st.roots u₁`. -/
  root_sem : NodeStoreSem seeds S_dom sl valOf le_rfl
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁
    (st.roots u₁).table.tableMeta.dom (st.roots u₁).table.query
  /-- Semantic agreement of every descendant inner table in `P.InSubtree 1 u₁`. -/
  inner_sem : ∀ (j : ℕ) (h2j : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)), (canonicalSchedule h).InSubtree 1 u₁ j v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt h2j) hlt.le v
      (st.inner j h2j hlt v).table.tableMeta.dom (st.inner j h2j hlt v).table.query
  /-- Semantic agreement of every descendant leaf in `P.InSubtree 1 u₁ P.depth`. -/
  leaf_sem : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
    (canonicalSchedule h).InSubtree 1 u₁ (canonicalSchedule h).depth v →
    NodeStoreSem seeds S_dom sl valOf (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      le_rfl v (st.leaves v).dom ((st.leaves v).query scheme)
  /-- Every active key in subtree `u₁` is stored at a level in `[1, P.depth]`. -/
  sl_bounds : ∀ x ∈ seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁,
    1 ≤ sl x ∧ sl x ≤ (canonicalSchedule h).depth
  /-- Active keys in subtree `u₁` fit inside `workMaxSubtreeItems P`. -/
  emit_cap :
    (seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁).card ≤
    workMaxSubtreeItems (canonicalSchedule h)

private abbrev grBand {P : TreeSchedule} (A : Finset (Fin P.paddedUniv))
    (sl : Fin P.paddedUniv → ℕ) (lo hi : ℕ) : Finset (Fin P.paddedUniv) :=
  A.filter fun x => lo ≤ sl x ∧ sl x < hi ∧ x ∉ (∅ : Finset (Fin P.paddedUniv))

private theorem grBand_disj {P : TreeSchedule} (A : Finset (Fin P.paddedUniv))
    (sl : Fin P.paddedUniv → ℕ) (lo mid hi : ℕ) :
    Disjoint (grBand A sl lo mid) (grBand A sl mid hi) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => by
    obtain ⟨_, _, hm1, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hm2, _, _⟩ := Finset.mem_filter.mp h2
    omega

private theorem grBand_union {P : TreeSchedule} (A : Finset (Fin P.paddedUniv))
    (sl : Fin P.paddedUniv → ℕ) {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    grBand A sl lo mid ∪ grBand A sl mid hi = grBand A sl lo hi := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, not_false_eq_true, and_true]
  exact ⟨fun hx => hx.elim (fun ⟨ha, a, b⟩ => ⟨ha, a, by omega⟩)
      (fun ⟨ha, a, b⟩ => ⟨ha, by omega, b⟩),
    fun ⟨ha, a, b⟩ => if hlt : sl x < mid then Or.inl ⟨ha, a, hlt⟩
      else Or.inr ⟨ha, by omega, b⟩⟩

private theorem grBand_cap {P : TreeSchedule} {A : Finset (Fin P.paddedUniv)}
    {sl : Fin P.paddedUniv → ℕ} {lo mid hi cap : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (hcap : A.card ≤ cap) :
    (grBand A sl lo mid).card + (grBand A sl mid hi).card ≤ cap := by
  rw [← Finset.card_union_of_disjoint (grBand_disj A sl lo mid hi), grBand_union A sl h1 h2]
  exact (Finset.card_filter_le _ _).trans hcap

private theorem grWinTrans {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w base e₀ e₁ e₂ : ℕ} {m₀ m₁ m₂ : ℕ → ℕ} (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂)
    (hw1 : ItemWindowFrame h w base e₀ e₁ m₀ m₁)
    (hw2 : ItemWindowFrame h w base e₁ e₂ m₁ m₂) :
    ItemWindowFrame h w base e₀ e₂ m₀ m₂ := fun o wd hd =>
  let hib := canonical_harvestItemBounds h w base
  (hw2 o wd (hd.imp (·.trans (hib.slot_mono h01)) id)).trans
    (hw1 o wd (hd.imp id ((hib.slot_mono h12).trans ·)))

private theorem grMergeRecs {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w base u₁ tc c2 lo mid hi : ℕ} {chk1 chk2 : Prop} {m1 m2 : ℕ → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {tgt1 tgt2 : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {r1 r2 : List (EmittedRec (canonicalSchedule h))}
    (hc2 : c2 ≤ tc) (h1 : lo ≤ mid) (h2 : mid ≤ hi) (hdisj : Disjoint tgt1 tgt2)
    (hnk1 : (r1.map (·.key)).Nodup) (hnc1 : (r1.map (·.code)).Nodup)
    (htf1 : (r1.map (·.key)).toFinset = tgt1)
    (hok1 : ∀ r ∈ r1, HarvestedRecOk h w base 1 u₁ u₁ tc lo mid chk1 valOf m1 r)
    (hnk2 : (r2.map (·.key)).Nodup) (hnc2 : (r2.map (·.code)).Nodup)
    (htf2 : (r2.map (·.key)).toFinset = tgt2)
    (hok2 : ∀ r ∈ r2, HarvestedRecOk h w base 1 u₁ u₁ c2 mid hi chk2 valOf m2 r) :
    ((r1 ++ r2).map (·.key)).Nodup ∧ ((r1 ++ r2).map (·.code)).Nodup ∧
    ((r1 ++ r2).map (·.key)).toFinset = tgt1 ∪ tgt2 ∧
    ∀ r ∈ r1 ++ r2, HarvestedRecOk h w base 1 u₁ u₁ tc lo hi False valOf m2 r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append]
    exact List.nodup_append.mpr ⟨hnk1, hnk2, fun a ha b hb hab =>
      Finset.disjoint_left.mp hdisj (htf1 ▸ List.mem_toFinset.mpr ha)
        (htf2 ▸ List.mem_toFinset.mpr (hab.symm ▸ hb))⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hnc1, hnc2, fun a ha b hb hab => ?_⟩
    obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hb
    have hl1 := (hok1 x1 hx1).lvl_range.2
    have hl2 := (hok2 x2 hx2).lvl_range.1
    rw [hab] at hl1
    omega
  · ext x
    simp only [List.map_append, List.mem_toFinset, List.mem_append, Finset.mem_union,
      ← htf1, ← htf2]
  · intro r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · have ho := hok1 r hr1
      exact ⟨ho.val_eq, ho.active, ⟨ho.lvl_range.1, ho.lvl_range.2.trans_le h2⟩, False.elim⟩
    · have ho := hok2 r hr2
      exact ⟨ho.val_eq, ho.mono_active hc2 0, ⟨h1.trans ho.lvl_range.1, ho.lvl_range.2⟩,
        False.elim⟩

variable {h : ValidRegime U V n R p_min q_min p_max q_max} {w base tc : ℕ}
  {scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
  {st : (canonicalSchedule h).TreeState} {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {row : ℕ → ℕ}
  {seeds : (canonicalSchedule h).SeedAssignment} {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
  {S_dom : Finset (Fin (canonicalSchedule h).paddedUniv)}
  {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
  {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
  {s₀ : Memory.State}

private theorem grSubtreeAnc
    (ctx : HarvestSubtreeCtx h w base tc scheme st cnts vals row seeds u₁ S_dom sl valOf s₀) :
    let P := canonicalSchedule h
    RootSubtreeRep P w scheme st (P.ancestorAt le_rfl u₁) tc
      ((rootSubtreeLayoutWith h .seeds (Or.inl rfl) (P.ancestorAt le_rfl u₁)).get
        (coreView h w base s₀.mem)) row := by
  dsimp only
  rw [(canonicalSchedule h).ancestorAt_refl u₁]
  exact ctx.subtree_rep

private theorem grHarvestLeafStep {s₂ : Memory.State}
    {r12 : List (EmittedRec (canonicalSchedule h))}
    (ctx : HarvestSubtreeCtx h w base tc scheme st cnts vals row seeds u₁ S_dom sl valOf s₀)
    (hfr2 : s₂.frontier = s₀.frontier) (hwf2 : Memory.WellFormed w s₂)
    (hrdy2 : SeedsAndDescReady h w base seeds s₂.mem)
    (hpx12 : EmitPrefixOk h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      seeds u₁ s₂.mem r12)
    (hnk12 : (r12.map (·.key)).Nodup) (hnc12 : (r12.map (·.code)).Nodup)
    (htf12 : (r12.map (·.key)).toFinset =
      grBand (seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
        sl 1 (canonicalSchedule h).depth)
    (hok12 : ∀ r ∈ r12, HarvestedRecOk h w base 1 u₁.val u₁.val tc 1
      (canonicalSchedule h).depth False valOf s₂.mem r)
    (hw12 : ItemWindowFrame h w base 0 r12.length s₀.mem s₂.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let aL : HarvestLeafArgs :=
      ⟨tl.leafStageEnv, tl.sp, canonicalEmitCoordEnv h w base 1 u₁.val, chooseTabOffOf P,
        P.idBits P.depth, P.idBits 1 / 4, 3, 0, 0, 0, r12.length⟩
    HarvestLeavesPre w aL s₂ ∧
    Memory.FramedTriple w s₂ (harvestLeavesGenProg aL) (harvestLeavesCost P 1 0)
      (queryModSet h w base)
      (fun len s' => HarvestStagePost h w base 1 h1d u₁.val tc 1 (P.depth + 1) False seeds u₁
        (seeds.activeAt S_dom 1 h1d u₁) valOf [] s₀ len s' ∧
        ItemWindowFrame h w base 0 len s₀.mem s'.mem) := by
  intro P tl h1d aL
  let A := seeds.activeAt S_dom 1 h1d u₁
  have hib := canonical_harvestItemBounds h w base
  have ro := canonical_region_order h
  have hpf := canonical_preForest_ctx h ctx.u_le
  have hl12 : r12.length = (grBand A sl 1 P.depth).card := prePass_len_eq_card_of_nodup hnk12 htf12
  have hcap13 : (grBand A sl 1 P.depth).card + (grBand A sl P.depth (P.depth + 1)).card ≤
      workMaxSubtreeItems P := grBand_cap (sl := sl) h1d (Nat.le_succ P.depth) ctx.emit_cap
  have hlo0 : workTmpHdrOffOf P ≤ itemSlotBitOff (canonicalItemBuf h w base) 0 :=
    hib.wth_le_items.trans (Nat.le_add_right _ _)
  have hhi2 := (hib.slot_le_bucket (by omega : r12.length ≤ workMaxSubtreeItems P)).trans
    (hib.bucket_le_forest.trans (ro.fbo_pay.trans ro.pay_sl))
  obtain ⟨hl_p, hl_ft⟩ := harvestLeaves_spec (opMode := 3) (delLeaf := 0) (delId := 0)
    (delSet := ∅) u₁.val 0
    { u_le := ctx.u_le, v_lt := ctx.v_lt, frontier_le := ctx.frontier_le.trans_eq hfr2.symm,
      wf := hwf2, ready := hrdy2, prefix_ok := hpx12,
      mm_rep := ctx.mm_rep.congr fun o wd _ hu =>
        hw12 o wd (Or.inl (hu.trans (ro.lkp_alt.trans (hib.alt_le_wth.trans hlo0)))),
      choose_rep := ctx.choose_rep.congr fun o wd _ hu =>
        hw12 o wd (Or.inl (hu.trans (hpf.elem_le_arr.trans
          (hpf.arr_le_items.trans (Nat.le_add_right _ _))))),
      subtree_rep := grSubtreeAnc ctx,
      mid_eq := fun o wd _ hu => hw12 o wd (Or.inl (hu.trans hlo0)),
      leaf_eq := fun o wd hl _ => hw12 o wd (Or.inr (hhi2.trans hl)),
      store_sem := ctx.leaf_sem,
      del_iff := fun _ _ _ _ _ =>
        ⟨fun ⟨hm, _⟩ => by omega, fun hx => absurd hx (Finset.notMem_empty _)⟩,
      emit_cap := show r12.length + (grBand A sl P.depth (P.depth + 1)).card ≤
        workMaxSubtreeItems P by omega }
  rw [ite_eq_left rfl] at hl_ft
  refine ⟨hl_p, hl_ft.mono le_rfl fun len s' ⟨hp3, hw3⟩ => ?_⟩
  obtain ⟨r3, he3, hnk3, hnc3, htf3, hpx3, hok3⟩ := hp3.emitted
  obtain ⟨hnk, hnc, htf, hok⟩ := grMergeRecs (Nat.zero_le tc) h1d (Nat.le_succ P.depth)
    (grBand_disj A sl 1 P.depth (P.depth + 1)) hnk12 hnc12 htf12 hok12 hnk3 hnc3 htf3 hok3
  have hfull : grBand A sl 1 P.depth ∪ grBand A sl P.depth (P.depth + 1) = A := by
    rw [grBand_union A sl h1d (Nat.le_succ P.depth)]
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, not_false_eq_true, and_true]
    exact ⟨And.left, fun hx =>
      ⟨hx, (ctx.sl_bounds x hx).1, Nat.lt_succ_of_le (ctx.sl_bounds x hx).2⟩⟩
  exact ⟨⟨hp3.frontier_eq.trans hfr2, hp3.wf, hp3.ready, r12 ++ r3,
      by simp only [List.length_nil, Nat.zero_add, List.length_append, he3],
      hnk, hnc, htf.trans hfull, by simpa only [List.nil_append] using hpx3, hok⟩,
    grWinTrans (Nat.zero_le _) (by omega) hw12 fun o wd hd => hw3 o wd hd (Or.inl rfl)⟩

private theorem grHarvestTail {s₁ : Memory.State} {e₁ : ℕ}
    (ctx : HarvestSubtreeCtx h w base tc scheme st cnts vals row seeds u₁ S_dom sl valOf s₀)
    (hp1 : HarvestStagePost h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      u₁.val tc 1 2 True seeds u₁
      (grBand (seeds.activeAt S_dom 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁)
        sl 1 2) valOf [] s₀ e₁ s₁)
    (hw1 : ItemWindowFrame h w base 0 e₁ s₀.mem s₁.mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let emit := canonicalEmitCoordEnv h w base 1 u₁.val
    let aI : HarvestInnerArgs :=
      ⟨innerParamsOf tl, sub3ParamsOf tl, emit, P.depth, workPathOffOf P, P.idBits 1 / 4, 3, e₁⟩
    let aL (e : ℕ) : HarvestLeafArgs :=
      ⟨tl.leafStageEnv, tl.sp, emit, chooseTabOffOf P, P.idBits P.depth, P.idBits 1 / 4,
        3, 0, 0, 0, e⟩
    let pI := harvestInnerGenProg aI
    (HarvestInnerPre w aI s₁ ∧
      HarvestLeavesPre w (aL ((Memory.spec 0).clientResult s₁ pI))
        ((Memory.spec 0).clientState s₁ pI)) ∧
    Memory.FramedTriple w s₁ (pI >>= fun e₂ => harvestLeavesGenProg (aL e₂))
      (harvestInnerCost P 1 + harvestLeavesCost P 1 0) (queryModSet h w base)
      (fun len s' => HarvestStagePost h w base 1 h1d u₁.val tc 1 (P.depth + 1) False seeds u₁
        (seeds.activeAt S_dom 1 h1d u₁) valOf [] s₀ len s' ∧
        ItemWindowFrame h w base 0 len s₀.mem s'.mem) := by
  intro P tl h1d emit aI aL pI
  let A := seeds.activeAt S_dom 1 h1d u₁
  have hib := canonical_harvestItemBounds h w base
  have ro := canonical_region_order h
  obtain ⟨r1, he1, hnk1, hnc1, htf1, hpx1, hok1⟩ := hp1.emitted
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at he1 hpx1
  subst he1
  have hl1 : r1.length = (grBand A sl 1 2).card := prePass_len_eq_card_of_nodup hnk1 htf1
  have hcap12 : (grBand A sl 1 2).card + (grBand A sl 2 P.depth).card ≤ workMaxSubtreeItems P :=
    grBand_cap (sl := sl) (by decide : 1 ≤ 2) P.two_le_depth ctx.emit_cap
  have hlo0 : workTmpHdrOffOf P ≤ itemSlotBitOff (canonicalItemBuf h w base) 0 :=
    hib.wth_le_items.trans (Nat.le_add_right _ _)
  have hhi1 := (hib.slot_le_bucket (by omega : r1.length ≤ workMaxSubtreeItems P)).trans
    (hib.bucket_le_forest.trans ro.fbo_pay)
  obtain ⟨hi_p, hi_ft⟩ := harvestInner_spec (opMode := 3) (delSet := ∅) u₁.val
    { u_le := ctx.u_le, v_le := ctx.v_lt.le,
      frontier_le := ctx.frontier_le.trans_eq hp1.frontier_eq.symm,
      wf := hp1.wf, ready := hp1.ready, prefix_ok := hpx1, subtree_rep := grSubtreeAnc ctx,
      mid_eq := fun o wd _ hu => hw1 o wd (Or.inl (hu.trans hlo0)),
      pay_eq := fun o wd hl _ => hw1 o wd (Or.inr (hhi1.trans hl)),
      store_sem := ctx.inner_sem,
      del_iff := fun _ _ _ _ _ _ _ _ =>
        ⟨fun ⟨hm, _⟩ => by omega, fun hx => absurd hx (Finset.notMem_empty _)⟩,
      emit_cap := show r1.length + (grBand A sl 2 P.depth).card ≤ workMaxSubtreeItems P by omega }
  obtain ⟨e₂, s₂, hr_i, hs_i, hi_eq, _, hp2, hw2⟩ := hi_ft.exists_eq
  obtain ⟨r2, he2, hnk2, hnc2, htf2, hpx2, hok2⟩ := hp2.emitted
  have he2' : e₂ = (r1 ++ r2).length := by rw [he2, List.length_append]
  have hw12 : ItemWindowFrame h w base 0 (r1 ++ r2).length s₀.mem s₂.mem :=
    grWinTrans (Nat.zero_le _) (by omega) hw1 fun o wd hd => hw2 o wd (by rwa [he2'])
  obtain ⟨hnk12, hnc12, htf12, hok12⟩ := grMergeRecs (Nat.zero_le tc) (by decide : 1 ≤ 2)
    P.two_le_depth (grBand_disj A sl 1 2 P.depth) hnk1 hnc1 htf1 hok1 hnk2 hnc2 htf2 hok2
  rw [grBand_union A sl (by decide : 1 ≤ 2) P.two_le_depth] at htf12
  obtain ⟨hl_p, hl_ft⟩ := grHarvestLeafStep ctx (hp2.frontier_eq.trans hp1.frontier_eq)
    hp2.wf hp2.ready hpx2 hnk12 hnc12 htf12 hok12 hw12
  refine ⟨⟨hi_p, ?_⟩, hi_eq.call_eq subset_rfl ?_⟩
  · dsimp only [pI, aI, aL, emit, tl, P]
    rw [hr_i, hs_i, he2']
    exact hl_p
  · rw [he2']
    exact hl_ft

/-- Canonical `TreeMemRep`-free read-only specification for `harvestRootSubtreeGenProg`
(`opMode = 3`, `stageVals = 0`, `count1 = tc`, level range `[1, P.depth + 1)`, `chk = False`, frame
`Ops.queryModSet`). -/
theorem harvestRootSubtree_spec
    (ctx : HarvestSubtreeCtx h w base tc scheme st cnts vals row seeds u₁ S_dom sl valOf s₀) :
    let P := canonicalSchedule h
    let h1d := Nat.one_le_of_lt P.two_le_depth
    let hv := canonicalHarvestSubtreeEnv h w base
    HarvestSubtreePre w (hv, u₁.val) s₀ ∧
    Memory.FramedTriple w s₀ (harvestRootSubtreeGenProg (hv, u₁.val))
      (harvestRootSubtreeCost P tc) (queryModSet h w base)
      (fun len s' => HarvestStagePost h w base 1 h1d u₁.val tc 1 (P.depth + 1) False seeds u₁
        (seeds.activeAt S_dom 1 h1d u₁) valOf [] s₀ len s' ∧
        ItemWindowFrame h w base 0 len s₀.mem s'.mem) := by
  intro P h1d hv
  let tl := canonicalTreeLayout h w base
  have hpf := canonical_preForest_ctx h ctx.u_le
  have hfr_fbo := canonical_forest_frontier ctx.frontier_le
  have hd_pre : LevelDescAccessPre w (grHvLoc hv) s₀ :=
    ⟨forestBitOffOf P, rfl, hpf.fb_pos, hpf.fb_le_w, hpf.desc_le_fbo,
      hpf.desc_le_fbo.trans_lt hpf.fit_fbo, hfr_fbo⟩
  have hd_ft := readLevelDesc_framedTriple (w := w) (loc := grHvLoc hv) rfl hpf.fb_pos
    hpf.desc_le_fbo hpf.w_pos hfr_fbo
  obtain ⟨hs_d, _, hr_d⟩ := readLevelDesc_state_and_cost (grHvLoc hv) s₀
  have hd_id : (readLevelDescPure (grHvLoc hv) s₀.mem).idBits = P.idBits P.depth := by
    have hrow : readLevelDescPure (grHvLoc hv) s₀.mem =
        mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap P.depth :=
      ctx.ready.descRep P.depth le_rfl
    rw [hrow]
    dsimp only [mkCanonicalLevelDesc]
    exact ite_eq_left h1d
  have hqB : hv.fe.fpBits >>> 2 = P.idBits 1 / 4 := Nat.shiftRight_eq_div_pow (P.idBits 1) 2
  obtain ⟨hr_p, hr_ft⟩ := harvestRoot_spec (opMode := 3) (delId1 := 0) (delSet := ∅) (acc₀ := [])
    { u_le := ctx.u_le, v_le := ctx.v_lt.le, frontier_le := ctx.frontier_le,
      wf := ctx.wf, ready := ctx.ready,
      prefix_ok := EmitPrefixOk.nil,
      root_rep := ctx.subtree_rep.rootNode, pool_rep := ctx.pool_rep,
      tc_le_cnt := ctx.tc_le_cnt, row_eq := ctx.row_eq, store_sem := ctx.root_sem,
      del_iff := fun _ _ _ =>
        ⟨fun ⟨hm, _⟩ => by omega, fun hx => absurd hx (Finset.notMem_empty _)⟩,
      emit_cap := by simpa only [List.length_nil, Nat.zero_add] using
        (Finset.card_filter_le _ _).trans ctx.emit_cap }
  obtain ⟨e₁, s₁, hr_r, hs_r, hr_eq, _, hp1, hw1⟩ := hr_ft.exists_eq
  simp only [List.length_nil] at hr_r hs_r
  obtain ⟨⟨hi_p, hl_p⟩, htail⟩ := grHarvestTail ctx hp1 hw1
  let aR : HarvestRootArgs :=
    ⟨tl.fe, canonicalEmitCoordEnv h w base 1 u₁.val, P.idBits 1 / 4, 3, 0, 0⟩
  have haR : (⟨hv.fe, grHvEmit hv u₁.val, hv.fe.fpBits >>> 2, 3, 0, 0⟩ : HarvestRootArgs) = aR := by
    rw [hqB]
    rfl
  refine ⟨?_, ?_⟩
  · dsimp only [HarvestSubtreePre]
    rw [hs_d, hr_d, haR, hqB, hd_id]
    dsimp only [aR, tl, P]
    rw [hr_r, hs_r]
    exact ⟨hpf.two_le_w, hd_pre, hr_p, hi_p, hl_p⟩
  · dsimp only [harvestRootSubtreeGenProg]
    refine (hd_ft.call_eq
      (c₂ := harvestRootCost P tc + (harvestInnerCost P 1 + harvestLeavesCost P 1 0))
      (Set.empty_subset _) ?_).mono (by
      dsimp only [harvestRootSubtreeCost]
      omega) fun _ _ hx => hx
    rw [haR, hqB, hd_id]
    exact hr_eq.call_eq subset_rfl htail

end HarvestSubtreeSpec

/-! ## Section 4: Level-`1` Rerouting, Trigger Contracts, and Prefix-Balance Check -/

/-- Exact register packing of `prim1ToRouterRight P p` from the first two `ItemTuple` fields. -/
theorem val_prim1ToRouterRight_eq (P : TreeSchedule) (p : P.PrimId 1) :
    (prim1ToRouterRight P p).val = primXL p + (primXR p <<< P.idBits 1) := by
  change ((FeistelPerm.mixedDomainEquiv (P.idBits 1) (P.idCompRightUniv 1)).symm p).val =
    p.1.val + (p.2.val <<< P.idBits 1)
  rw [FeistelPerm.val_mixedDomainEquiv_symm, Nat.shiftLeft_eq, Nat.mul_comm]

/-- `prim1ToRouterRight` of `prim1OfPaddedKey P x` equals `x.val / 2 ^ P.branchBits 0`. -/
theorem val_prim1ToRouterRight_of_key (P : TreeSchedule) (x : Fin P.paddedUniv) :
    (prim1ToRouterRight P (prim1OfPaddedKey P x)).val = x.val / 2 ^ P.branchBits 0 := by
  rcases hp : P.paddedToPrimZeroEquiv x with ⟨u₀, lo, hi⟩
  dsimp only [prim1OfPaddedKey]
  rw [hp]
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact (P.paddedToPrimZeroEquiv_snd x hp).2

/-- Level-`1` routed node index as `(x.val % 2 ^ branchBits 0) ^^^ h_{s₀}(z)`. -/
theorem val_nodeAt_one_eq (P : TreeSchedule) (seeds : P.SeedAssignment)
    (h1d : 1 ≤ P.depth) (x : Fin P.paddedUniv) :
    (seeds.nodeAt 1 h1d x).val =
      (x.val % 2 ^ P.branchBits 0) ^^^
        (P.routerRound 0
          (P.routerSeedOfNodeSeed (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth)
            (seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩))
          (prim1ToRouterRight P (prim1OfPaddedKey P x))).val := by
  rcases hp : P.paddedToPrimZeroEquiv x with ⟨u₀, lo, hi⟩
  obtain ⟨hlo, _⟩ := P.paddedToPrimZeroEquiv_snd x hp
  have hu0 : u₀ = ⟨0, P.numNodes_pos 0⟩ := Subsingleton.elim _ _
  dsimp only [TreeSchedule.SeedAssignment.nodeAt, prim1OfPaddedKey]
  rw [seeds.primCoordAt_one h1d x, hp]
  dsimp only
  rw [seeds.primZeroToOneEquiv_fst, P.val_childNodeEquiv, FeistelPerm.val_feistelHead,
    Equiv.apply_symm_apply]
  dsimp only
  rw [hu0, hlo]
  simp only [Nat.zero_shiftLeft, Nat.zero_add]

/-- Overflow-free level-`1` rerouting identity: `v_new = (u₁ ^^^ h_{s₀}(z)) ^^^ h_{s₁}(z)` without
forming `x` or `U + n`. -/
theorem reroute_nodeAt_one_eq (P : TreeSchedule) (s₀ s₁ : P.SeedAssignment)
    (h1d : 1 ≤ P.depth) (x : Fin P.paddedUniv) :
    let h0d := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
    let r0 := P.routerSeedOfNodeSeed h0d (s₀.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
    let r1 := P.routerSeedOfNodeSeed h0d (s₁.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩)
    let z := prim1ToRouterRight P (prim1OfPaddedKey P x)
    ((s₀.nodeAt 1 h1d x).val ^^^ (P.routerRound 0 r0 z).val) ^^^ (P.routerRound 0 r1 z).val =
      (s₁.nodeAt 1 h1d x).val := by
  dsimp only
  rw [val_nodeAt_one_eq P s₀ h1d x, val_nodeAt_one_eq P s₁ h1d x,
    Nat.xor_assoc (x.val % 2 ^ P.branchBits 0), Nat.xor_self, Nat.xor_zero]

/-- Overflow-free `(tag, idx)` encoding of a real key (`tag = 0`, `idx < U`) or sentinel key
(`tag = 1`, `idx < n`, `x = U + idx`) in `Fin P.paddedUniv`. -/
@[expose] def PaddedKeyEnc (U n tag idx : ℕ) {P : TreeSchedule} (x : Fin P.paddedUniv) : Prop :=
  (tag = 0 ∧ idx < U ∧ x.val = idx) ∨ (tag = 1 ∧ idx < n ∧ x.val = U + idx)

/-- Single-key global-rehash trigger producing `S'` from `S_old`: insert (`opMode = 1`) or delete
(`opMode = 2`). -/
@[expose] def GlobalRehashTrigger (P : TreeSchedule) (opMode : ℕ)
    (S_old S' : Finset (Fin P.paddedUniv)) (x : Fin P.paddedUniv) : Prop :=
  (opMode = 1 ∧ x ∉ S_old ∧ S' = insert x S_old ∧ S'.card ≤ P.nHigh 0) ∨
  (opMode = 2 ∧ x ∈ S_old ∧ S' = S_old.erase x ∧ P.nLow 0 ≤ S'.card)

/-- Bundled problem and invariant context for global-rehash Stage 1 and Stage 2 sampling. -/
structure GlobalSampleCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) where
  /-- Machine word width. -/
  w : ℕ
  /-- Leaf dynamic-matching permutation scheme. -/
  scheme : DynamicMatching.Scheme (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
    ((canonicalSchedule h).nLow (canonicalSchedule h).depth)
  /-- Pre-rehash abstract tree state. -/
  st : (canonicalSchedule h).TreeState
  /-- Pre-rehash sentinel-padded dictionary (`S_old = P.paddedDom d`). -/
  d : (canonicalSchedule h).PaddedDict
  /-- Pre-rehash per-key storage-level assignment. -/
  storeLvl : Fin (canonicalSchedule h).paddedUniv → ℕ
  /-- One-bit header pad-cardinality flag (`padCard ≤ 1`, not `#S_old`). -/
  padCard : ℕ
  /-- Trigger operation mode (`1` = insert, `2` = delete). -/
  opMode : ℕ
  /-- Trigger key tag (`0` = real, `1` = sentinel). -/
  tag : ℕ
  /-- Trigger key index (`< U` when `tag = 0`, `< n` when `tag = 1`). -/
  idx : ℕ
  /-- Triggering padded key in `Fin P.paddedUniv`. -/
  x : Fin (canonicalSchedule h).paddedUniv
  /-- Post-trigger padded key set. -/
  S' : Finset (Fin (canonicalSchedule h).paddedUniv)
  /-- Strict key-universe fit matching `paddedSplitZeroGenProg` and `routeKeyToCoordOne_spec`. -/
  u_fit : Fits w U
  /-- Strict value-universe word fit matching `HarvestLeavesCtx.v_lt` and `LeafSpillParams`. -/
  v_fit : Fits w V
  /-- Pre-rehash padded-tree invariant. -/
  wf_pad : st.WellFormedPadded scheme d storeLvl
  /-- Overflow-free encoding of `x` as `(tag, idx)`. -/
  key_enc : PaddedKeyEnc U n tag idx x
  /-- Insert or delete trigger relating `P.paddedDom d` and `S'` (`opMode ∈ {1, 2}`). -/
  trigger : GlobalRehashTrigger (canonicalSchedule h) opMode
    ((canonicalSchedule h).paddedDom d) S' x

/-- Discharge `PaddedSplitZeroPre` and evaluate `paddedSplitZero` for any `PaddedKeyEnc` under
`Fits w U` (including sentinels in `[U, U + n)` when `¬ Fits w (U + n)`). -/
theorem paddedSplitZero_of_keyEnc {U V n R p_min q_min p_max q_max w tag idx : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : Fits w U)
    {x : Fin (canonicalSchedule h).paddedUniv} (hkey : PaddedKeyEnc U n tag idx x)
    (s : Memory.State) :
    let P := canonicalSchedule h
    PaddedSplitZeroPre w ((U, P.branchBits 0), (tag, idx)) s ∧
    paddedSplitZero U (P.branchBits 0) tag idx =
      (x.val % 2 ^ P.branchBits 0, x.val / 2 ^ P.branchBits 0) := by
  intro P
  have hU : U < 2 ^ w := hfitU
  have ⟨h2n, hB0⟩ : 2 * n ≤ U ∧ 2 ^ P.branchBits 0 ≤ n :=
    ⟨h.two_mul_n_le_univ, grTwoPowBranchZeroLe h⟩
  have h2B : 2 * 2 ^ P.branchBits 0 ≤ 2 ^ w := by omega
  have hR0 : 2 * P.routerRightUniv 0 < U := two_mul_routerRightUniv_zero_lt_univ h
  have hdiv : x.val / 2 ^ P.branchBits 0 < 2 ^ w := by
    rw [← val_prim1ToRouterRight_of_key P x]
    have hlt := (prim1ToRouterRight P (prim1OfPaddedKey P x)).isLt
    omega
  rcases hkey with ⟨rfl, hidx, hx⟩ | ⟨rfl, hidx, hx⟩
  · exact ⟨⟨hfitU, hidx.trans hU, h2B, fun hn => absurd rfl hn⟩,
      by rw [paddedSplitZero_real_eq, hx]⟩
  · exact ⟨⟨hfitU, show idx < 2 ^ w by omega, h2B, fun _ => by rwa [← hx]⟩,
      by rw [paddedSplitZero_sentinel_eq, hx]⟩

/-- Filter predicate of `scanFilteredProg`: keep all keys when `t1 = 0`, otherwise keep keys with
`bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P x) < t1`. -/
abbrev keepKey (P : TreeSchedule) (θ : BridgeSeed P (bridgeStepBits P)) (t1 : ℕ)
    (x : Fin P.paddedUniv) : Prop :=
  t1 = 0 ∨ (bridgeRound P (bridgeStepBits P) θ (prim1OfPaddedKey P x)).val < t1

/-- Two-sided prefix-balance inequality from `PrefixBalanced` at prefix length `t1`. -/
abbrev prefBalIneq (tot pf q tBr t1 : ℕ) : Prop :=
  tot * t1 ≤ (pf + q) * tBr ∧ pf * tBr ≤ tot * t1 + q * tBr

/-- Six-word argument record for `checkPrefBalProg`. -/
structure PrefBalArgs where
  /-- Total root-bucket cardinality `#A`. -/
  tot : ℕ
  /-- Filtered prefix cardinality `pf`. -/
  pf : ℕ
  /-- Slack parameter `P.delta 1 / 4`. -/
  q : ℕ
  /-- Total bridge-round count `2 ^ bridgeStepBits P`. -/
  tBr : ℕ
  /-- Prefix cutoff (`0` skips the check and preserves `ok`). -/
  t1 : ℕ
  /-- Running boolean-flag accumulator (`0` or `1`). -/
  ok : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `PrefBalArgs`. -/
word_enc_structure encPrefBalArgs : PrefBalArgs where
  tot : wordWords, pf : wordWords, q : wordWords,
  tBr : wordWords, t1 : wordWords, ok : wordWords

instance : WordEncoding PrefBalArgs := ⟨6, encPrefBalArgs⟩

/-- Non-exposed pure `Memory.Prog` returning `a.ok` when `a.t1 = 0` or `prefBalIneq` holds, and `0`
otherwise (`cost = 0`). -/
def checkPrefBalProg (a : PrefBalArgs) : Memory.Prog ℕ :=
  if a.t1 = 0 then pure a.ok
  else
    let lhs := a.tot * a.t1
    let rhs1 := (a.pf + a.q) * a.tBr
    let pfT := a.pf * a.tBr
    let rhs2 := lhs + a.q * a.tBr
    if lhs ≤ rhs1 ∧ pfT ≤ rhs2 then pure a.ok else pure 0

/-- Safety domain for `checkPrefBalProg`. -/
@[expose] def PrefBalPre (w : ℕ) (a : PrefBalArgs) (_ : Memory.State) : Prop :=
  a.t1 ≠ 0 → a.pf ≤ a.tot ∧ a.t1 ≤ a.tBr ∧ 1 ≤ a.tBr ∧ Fits w ((a.tot + a.q) * a.tBr)

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `checkPrefBalProg`. -/
theorem realizesBounded_checkPrefBal :
    RealizesBounded .exact checkPrefBalProg encode encode PrefBalPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hpf, ht1, htpos, hfit⟩ := h (by assumption)
    have h1 : d.pf + d.q ≤ (d.tot + d.q) * d.tBr :=
      (Nat.add_le_add_right hpf d.q).trans (Nat.le_mul_of_pos_right _ htpos)
    have h2 : (d.pf + d.q) * d.tBr ≤ (d.tot + d.q) * d.tBr :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hpf d.q)
    have h3 : d.pf * d.tBr ≤ (d.tot + d.q) * d.tBr :=
      Nat.mul_le_mul_right _ (hpf.trans (Nat.le_add_right _ _))
    have h4 : d.tot * d.t1 + d.q * d.tBr ≤ (d.tot + d.q) * d.tBr :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht1) _).trans_eq (Nat.add_mul _ _ _).symm
    wram_omega [hfit, h1, h2, h3, h4]

/-- Read-only `Memory.FramedTriple` specification (`cost = 0`) for `checkPrefBalProg`. -/
theorem checkPrefBal_framedTriple {w : ℕ} (a : PrefBalArgs) (s : Memory.State) :
    Memory.FramedTriple w s (checkPrefBalProg a) 0 ∅ fun r t =>
      r = (if a.t1 = 0 ∨ prefBalIneq a.tot a.pf a.q a.tBr a.t1 then a.ok else 0) ∧ t = s := by
  dsimp only [checkPrefBalProg, prefBalIneq]
  by_cases ht : a.t1 = 0
  · simp only [ht, true_or, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · by_cases hb : a.tot * a.t1 ≤ (a.pf + a.q) * a.tBr ∧
        a.pf * a.tBr ≤ a.tot * a.t1 + a.q * a.tBr
    · simp only [ht, hb, false_or, and_self, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
    · simp only [ht, hb, false_or, ↓reduceIte]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ## Section 5: Memory-Cost and Word-Fit Bounds -/

/-- Worst-case memory-operation cost of one `bridgeRound` trinomial evaluation. -/
@[expose] def bridgeEvalCost (P : TreeSchedule) : ℕ :=
  trinomialEvalCost
    (effHalfLimbs P.cap (trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)))
    (2 * FeistelPerm.childRouterHalfInd (P.nHigh 0))

/-- Worst-case memory-operation cost of scanning one harvested item in `scanFilteredProg`. -/
@[expose] def scanItemCost (P : TreeSchedule) : ℕ :=
  4 + bridgeEvalCost P + 2 * routerRoundCostBound P 0 P.cap + 6

/-- Worst-case memory-operation cost of harvesting and scanning one level-`1` subtree. -/
@[expose] def scanRootCost (P : TreeSchedule) : ℕ :=
  harvestRootSubtreeCost P (P.tableCap 1) + scanItemCost P * P.nHigh 1

/-- Worst-case memory-operation cost of one `scanFilteredProg` call. -/
@[expose] def scanFilteredCost (P : TreeSchedule) : ℕ :=
  96 + 4 * P.numNodes 1 + scanRootCost P * P.numNodes 1 +
    bridgeEvalCost P + routerRoundCostBound P 0 P.cap + 6

/-- Worst-case memory-operation cost of one Stage 1 candidate-`s₀'` check. -/
@[expose] def stage1CheckCost (P : TreeSchedule) : ℕ :=
  scanFilteredCost P + 2 * P.numNodes 1

/-- Worst-case memory-operation cost of one Stage 2 candidate-`θ` check across all
`2 ^ bridgeStepBits P` rounds. -/
@[expose] def stage2CheckCost (P : TreeSchedule) : ℕ :=
  scanFilteredCost P + (scanFilteredCost P + 4 * P.numNodes 1) * 2 ^ bridgeStepBits P

section SharedScanHelpers

/-- Cardinality of `g.primSetAt S 1 h1d u` equals cardinality of `g.activeAt S 1 h1d u` without
requiring `AllGoodSeeds`. -/
theorem card_primSetAt_one_eq {P : TreeSchedule} (g : P.SeedAssignment)
    (S : Finset (Fin P.paddedUniv)) (h1d : 1 ≤ P.depth) (u : Fin (P.numNodes 1)) :
    (g.primSetAt S 1 h1d u).card = (g.activeAt S 1 h1d u).card := by
  have hf := card_primSetAt_one_filter_eq g S h1d u (fun _ => True)
  rw [Finset.filter_true] at hf
  refine hf.trans (congrArg Finset.card (Finset.ext fun y => ?_))
  simp only [Finset.mem_filter, and_true, mem_activeAt_iff]

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Alternate-bank level-`0` hash seed extracted from core memory at `base = 0`. -/
abbrev altTopSeedOf (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).NodeSeed 0 :=
  let P := canonicalSchedule h
  extractNodeSeed P 0 (canonicalTreeLayout h w 0).mm.streamBase (altSeedBaseOffOf P 0) P.cap w mem

/-- Bridge-router seed extracted from `CoreRegion.bridgeSeed` at `base = 0`. -/
abbrev bridgeSeedOf (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed (canonicalSchedule h) (bridgeStepBits (canonicalSchedule h)) :=
  let P := canonicalSchedule h
  extractBridgeSeed P (canonicalTreeLayout h w 0).mm.streamBase
    (workBridgeSeedOffOf P) P.cap w mem

/-- Every value `val ≤ n` fits in `w` bits under `ValidRegime` and `U ≤ 2 ^ w`. -/
theorem fits_of_le_n (h : ValidRegime U V n R p_min q_min p_max q_max)
    {w val : ℕ} (hU : U ≤ 2 ^ w) (hval : val ≤ n) : Fits w val := by
  have ⟨h2n, hn⟩ := And.intro h.two_mul_n_le_univ h.two_le_n
  exact show val < 2 ^ w by omega

/-- Every level-`1` root index fits in `w` bits under `ValidRegime` and `U ≤ 2 ^ w`. -/
theorem fits_node_one {h : ValidRegime U V n R p_min q_min p_max q_max} {w : ℕ}
    (hU : U ≤ 2 ^ w) (u : Fin ((canonicalSchedule h).numNodes 1)) : Fits w u.val :=
  fits_of_le_n h hU (u.isLt.le.trans
    (canonical_numNodes_le_n h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)))

/-- Safety precondition and scratch-only `Memory.FramedTriple` for evaluating `bridgeRound` at
`canonicalBridgeTriParams h w base`. -/
theorem evalBridgeRound_spec {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w base : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (htab : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (p : (canonicalSchedule h).PrimId 1) :
    let P := canonicalSchedule h
    let tp := canonicalBridgeTriParams h w base
    let zf := prim1ToRouterRight P p
    let θ := extractBridgeSeed P (canonicalTreeLayout h w base).mm.streamBase
      (workBridgeSeedOffOf P) P.cap w s.mem
    EvalTrinomialPre w (tp, zf.val) s ∧
    Memory.FramedTriple w s (evalTrinomialGenProg (tp, zf.val)) (bridgeEvalCost P)
      (Set.Ico base (base + scratchWords P w)) fun rv t =>
        rv = (bridgeRound P (bridgeStepBits P) θ p).val ∧
        t.frontier = s.frontier ∧ Memory.WellFormed w t := by
  intro P tp zf θ
  have hfr_fbo := canonical_forest_frontier hfr
  have hvp := canonical_bridgeTriParamsValid h hU hfr_fbo (hfr_fbo.trans_lt hwf.frontier_fits)
  obtain ⟨hdegU, hsub⟩ := canonical_bridgeTri_deg_and_scratch h w base
  have hR0 : 2 * P.routerRightUniv 0 < U := two_mul_routerRightUniv_zero_lt_univ h
  have hz_lt : zf.val < P.routerRightUniv 0 := zf.isLt
  have hz_fit : Fits w zf.val := show zf.val < 2 ^ w by omega
  have hz_deg := hz_lt.trans_le (le_two_pow_trinomialDeg _ (bridgeStepBits P))
  have hfd : Fits w (2 * 3 ^ trinomialStep (P.routerRightUniv 0) (bridgeStepBits P)) :=
    hdegU.trans_le hU
  exact ⟨⟨forestBitOffOf P, _, hvp, htab, hz_fit, hz_deg, hfd⟩,
    (evalTrinomialGenProg_framedTriple hvp hwf htab hz_fit hz_deg hfd).frame_mono hsub⟩

/-- Safety precondition and scratch-only `Memory.FramedTriple` for one canonical level-`0`
`routerRoundGenProg` evaluation at any pre-forest seed bit offset `off`. -/
theorem routerZero_spec {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w base off : ℕ} {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (htab : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (hbd : off + (canonicalSchedule h).routerSeedBits 0 ≤ forestBitOffOf (canonicalSchedule h))
    (z : Fin ((canonicalSchedule h).routerRightUniv 0)) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let rp := mkRouterEvalParams P 0 w sb off
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base P.cap
    RouterRoundPre w (rp, z.val) s ∧
    Memory.FramedTriple w s (routerRoundGenProg (rp, z.val)) (routerRoundCostBound P 0 P.cap)
      (Set.Ico base (base + scratchWords P w)) fun r t =>
        r = (P.routerRound 0 (extractRouterSeed P 0 sb off P.cap w s.mem) z).val ∧
        Fits w r ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t := by
  intro P sb rp
  have ⟨hR0, hz_lt⟩ : 2 * P.routerRightUniv 0 < U ∧ z.val < P.routerRightUniv 0 :=
    ⟨two_mul_routerRightUniv_zero_lt_univ h, z.isLt⟩
  have hB : 2 ^ P.branchBits 0 = P.numNodes 1 := (grNumNodesOneEq P).symm
  have hrdy := canonical_seedEvalReady_forest h hU hfr htab
  have h0d : 0 < P.depth := Nat.zero_lt_two.trans_le P.two_le_depth
  obtain ⟨hp, hft⟩ := routerRoundProg_spec hrdy hwf h0d hbd z (show z.val < 2 ^ w by omega)
  exact ⟨hp, (hft.frame_mono (routerScratch_sub_Ico (off := off) hrdy h0d)).mono le_rfl
    fun r _ ⟨hr, hfr', hwf', _⟩ =>
      ⟨hr, fits_node_one hU ⟨r, (hr.trans_lt (Fin.isLt _)).trans_eq hB⟩, hfr', hwf'⟩⟩

/-- Read back the `(primXL, primXR)` pair of harvested level-`1` item `k` across any `coreView`
modification leaving `CoreRegion.items` untouched. -/
theorem readItemPrimPair_of_coreModifies {h : ValidRegime U V n R p_min q_min p_max q_max}
    {w base k : ℕ} {F : StoreFootprint CoreRegion} {mH mt : ℕ → ℕ}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    {recs : List (EmittedRec (canonicalSchedule h))}
    (hfb_le : descFieldBits (canonicalSchedule h) ≤ w)
    (hpx : EmitPrefixOk h w base 1 (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      seeds u₁ mH recs)
    (hcap : recs.length ≤ workMaxSubtreeItems (canonicalSchedule h)) (hk : k < recs.length)
    (hmodt : ModifiesStore F (coreView h w base mH) (coreView h w base mt))
    (hout : ∀ j, j ∉ F.bits .items) :
    let P := canonicalSchedule h
    let sb := (canonicalTreeLayout h w base).mm.streamBase
    let b := workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1)
    let p := prim1OfPaddedKey P (recs[k]'hk).key
    b + 2 * descFieldBits P ≤ forestBitOffOf P ∧
    readBitsAt sb b (descFieldBits P) w mt = primXL p ∧
    readBitsAt sb (b + descFieldBits P) (descFieldBits P) w mt = primXR p := by
  intro P sb b p
  have hib := canonical_harvestItemBounds h w base
  have hbd_it : b + 2 * descFieldBits P ≤ workBucketCntOffOf P := by
    have h1 := hib.done_le_succ k
    have h2 := hib.slot_le_bucket (show k + 1 ≤ workMaxSubtreeItems (canonicalSchedule h) by omega)
    dsimp only [itemDoneBitOff, itemSlotBitOff, canonicalItemBuf, b, P] at h1 h2 ⊢
    omega
  have hpc := primCoordAt_one_snd_eq seeds (Nat.one_le_of_lt P.two_le_depth) (recs[k]'hk).key
  exact ⟨hbd_it.trans hib.bucket_le_forest,
    (readBitsAt_eq_of_coreView h .items hmodt hfb_le (Nat.le_add_right _ _)
      (show b + descFieldBits P ≤ workBucketCntOffOf P by omega) (fun _ _ => hout _)).trans
      ((congrArg ItemTuple.f0 (hpx k hk).tuple_eq).trans (congrArg primXL hpc)),
    (readBitsAt_eq_of_coreView h .items hmodt hfb_le
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show b + descFieldBits P + descFieldBits P ≤ workBucketCntOffOf P by omega)
      (fun _ _ => hout _)).trans
      ((congrArg ItemTuple.f1 (hpx k hk).tuple_eq).trans (congrArg primXR hpc))⟩

end SharedScanHelpers

section CostBounds

variable {U V n R p_min q_min p_max q_max : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)

include h in
/-- Every product `c * (Nat.log 2 n) ^ D` with `c ≤ 2560000` and `D ≤ 49` is at most `n` across
`ValidRegime`. -/
theorem const_mul_log_pow_le {c D : ℕ} (hc : c ≤ 2560000) (hD : D ≤ 49) :
    c * (Nat.log 2 n) ^ D ≤ n :=
  ((Nat.mul_le_mul_right _ (hc.trans (log_n_ge_2560000 h))).trans_eq (pow_succ' _ D).symm).trans
    (grLogPowLe h (Nat.succ_pos D) (Nat.succ_le_succ hD))

/-- Every `checkPrefBalProg` product `(nHigh 1 + delta 1 / 4) * 2 ^ bridgeStepBits P` is at most
`n` across `ValidRegime`, so it fits in a single `w`-bit word whenever `U ≤ 2 ^ w`. -/
theorem prefBal_mul_le_cap :
    let P := canonicalSchedule h
    (P.nHigh 1 + P.delta 1 / 4) * 2 ^ bridgeStepBits P ≤ n := by
  intro P
  have hnf1 : P.nFloor 1 < 2 * (Nat.log 2 U) ^ 9 := (canonical_nFloor_one_bounds h).2
  have hd1 : 2 * P.delta 1 ≤ P.nFloor 1 :=
    canonicalSchedule_two_mul_delta_le_nFloor h (Nat.one_le_of_lt P.two_le_depth)
  have hsum : P.nHigh 1 + P.delta 1 / 4 ≤ 4 * (Nat.log 2 U) ^ 9 := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right Nat.one_ne_zero]
    omega
  have hT : 2 ^ bridgeStepBits P ≤ 2048 * (Nat.log 2 U) ^ 3 :=
    (canonical_two_pow_bridgeStepBits_bounds h).2
  calc (P.nHigh 1 + P.delta 1 / 4) * 2 ^ bridgeStepBits P
      ≤ (4 * (Nat.log 2 U) ^ 9) * (2048 * (Nat.log 2 U) ^ 3) := Nat.mul_le_mul hsum hT
    _ = 8192 * (Nat.log 2 U) ^ 12 := by ring
    _ ≤ 8192 * ((Nat.log 2 n) ^ 2) ^ 12 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.log_univ_le_sq_log 12)
    _ = 8192 * (Nat.log 2 n) ^ 24 := by ring
    _ ≤ n := const_mul_log_pow_le h (by decide) (by decide)

/-- The bridge-seed bit width `bridgeSeedBitsOf P` is at most `n` across `ValidRegime`. -/
theorem bridgeSeedBits_le_cap : bridgeSeedBitsOf (canonicalSchedule h) ≤ n :=
  ((Nat.mul_le_mul (grKDegZeroLe h) (grBridgeDegLe h).2).trans_eq
    (show 8 * Nat.log 2 n * (3 * (Nat.log 2 n) ^ 2) = 24 * (Nat.log 2 n) ^ 3 by ring)).trans
    (const_mul_log_pow_le h (by decide) (by decide))

/-- The level-`0` node-seed bit width `nodeHashSeedBits 0` is at most `n` across `ValidRegime`. -/
theorem topSeedBits_le_cap : (canonicalSchedule h).nodeHashSeedBits 0 ≤ n :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((routerSeedBits_sq_le_nFloor h
      (Nat.zero_lt_two.trans_le (canonicalSchedule h).two_le_depth)).trans_eq
      ((canonicalSchedule h).nFloor_zero.trans (canonicalSchedule_cap h)))

private theorem grTriCostLe {L L₀ k : ℕ} (hL : 2560000 ≤ L)
    (hL0 : 2 * L₀ ≤ 3 * L ^ 2) (hk : k ≤ 8 * L) :
    trinomialEvalCost L₀ k ≤ L ^ 6 := by
  have hLp : 0 < L := by omega
  have ⟨h04, h24, h25⟩ := And.intro (Nat.one_le_pow 4 L hLp)
    (And.intro (Nat.pow_le_pow_right hLp (by decide : 2 ≤ 4))
      (Nat.pow_le_pow_right hLp (by decide : 2 ≤ 5)))
  have hsq : (2 * L₀) ^ 2 ≤ 9 * L ^ 4 := (Nat.pow_le_pow_left hL0 2).trans_eq (by ring)
  have hstep : 2 + 30 * (2 * L₀) + 14 * (2 * L₀) ^ 2 ≤ 218 * L ^ 4 := by omega
  have hmk : (2 + 30 * (2 * L₀) + 14 * (2 * L₀) ^ 2) * k ≤ 1744 * L ^ 5 :=
    (Nat.mul_le_mul hstep hk).trans_eq (by ring)
  have htot : trinomialEvalCost L₀ k ≤ 1762 * L ^ 5 := by
    dsimp only [trinomialEvalCost]
    omega
  exact htot.trans ((Nat.mul_le_mul_right _ (by omega : 1762 ≤ L)).trans_eq (by ring))

private theorem grTwoHalfLimbsLe {T s : ℕ} (hT : T ≤ (canonicalSchedule h).paddedUniv)
    (hs : s ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2)) :
    2 * effHalfLimbs (canonicalSchedule h).cap (trinomialStep T s) ≤ 3 * (Nat.log 2 n) ^ 2 := by
  have hle : effHalfLimbs (canonicalSchedule h).cap (trinomialStep T s) ≤
      3 ^ trinomialStep T s :=
    (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq
      (effHalfLimbs_mul_effChunkBits _ _)
  exact (Nat.mul_le_mul_left 2 hle).trans (grTriDegLe h hT hs).2

include h in
private theorem grTwoNLePow : 2 * n ≤ 2 ^ (Nat.log 2 n + 2) := by
  have hn := h.two_le_n
  have hlt : n < 2 ^ (Nat.log 2 n + 1) :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (show n ≠ 0 by omega)).mp (Nat.lt_succ_self _)
  rw [show Nat.log 2 n + 2 = (Nat.log 2 n + 1) + 1 from rfl, Nat.pow_succ]
  omega

private theorem grIdCostLe {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    idCompressorCostBound (canonicalSchedule h) ℓ (canonicalSchedule h).cap ≤
      (Nat.log 2 n) ^ 6 := by
  let P := canonicalSchedule h
  have hup : U ≤ P.paddedUniv := grUnivLePad h
  have hidℓ : 2 * 2 ^ P.idBits ℓ < U := two_mul_two_pow_idBits_lt_univ h h1 hℓ
  have hL := log_n_ge_2560000 h
  exact grTriCostLe hL (grTwoHalfLimbsLe h (idCompRightUniv_le_paddedUniv P h1 hℓ)
    (grExpLeClogPad P (show 2 ^ P.idBits ℓ ≤ P.paddedUniv by omega)))
    (show 2 ≤ 8 * Nat.log 2 n by omega)

private theorem grRouterCostLe {ℓ : ℕ} (hℓ : ℓ < (canonicalSchedule h).depth) :
    routerRoundCostBound (canonicalSchedule h) ℓ (canonicalSchedule h).cap ≤
      (Nat.log 2 n) ^ 6 := by
  let P := canonicalSchedule h
  change routerRoundCostBound P ℓ P.cap ≤ (Nat.log 2 n) ^ 6
  dsimp only [routerRoundCostBound]
  split_ifs with hdt
  · set M := max q_min 1 + p_max + 4
    have ⟨hM5, hM2⟩ : 5 ≤ M ∧ M ≤ M ^ 2 := ⟨by omega, Nat.le_self_pow (by decide) M⟩
    have hc : FeistelPerm.childRouterChars P.epsInv ≤ 6 * M := by
      dsimp only [P]
      rw [FeistelPerm.childRouterChars_eq, canonicalSchedule_epsInv, routerEpsInv_eq]
      omega
    have ha : max P.alphaInv 1 ≤ M := by
      dsimp only [P]
      rw [canonicalSchedule_alphaInv, routerAlphaInv_eq]
      omega
    have hq : FeistelPerm.childRouterRep P.epsInv P.alphaInv ≤ 7 * M ^ 2 := by
      have hca : FeistelPerm.childRouterChars P.epsInv * max P.alphaInv 1 ≤ 6 * M ^ 2 :=
        (Nat.mul_le_mul hc ha).trans_eq (by ring)
      rw [FeistelPerm.childRouterRep_eq]
      omega
    have h2 : 2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
        FeistelPerm.childRouterChars P.epsInv ≤ 84 * M ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq) hc).trans_eq (by ring)
    exact ((Nat.mul_le_mul (show 2 * FeistelPerm.childRouterChars P.epsInv + 2 ≤ 13 * M by omega)
        h2).trans_eq (show 13 * M * (84 * M ^ 3) = 1092 * M ^ 4 by ring)).trans
      (((Nat.mul_le_mul_right _ (by decide : 1092 ≤ 2560000)).trans h.poly_le_log).trans
        (Nat.le_self_pow (by decide) _))
  · have ⟨hL, hup, h2n⟩ : 2560000 ≤ Nat.log 2 n ∧ U ≤ P.paddedUniv ∧ 2 * n ≤ U :=
      ⟨log_n_ge_2560000 h, grUnivLePad h, h.two_mul_n_le_univ⟩
    have hB_le : 2 ^ P.branchBits ℓ ≤ n :=
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans_eq (P.numNodes_succ ℓ).symm).trans
        (canonical_numNodes_le_n h hℓ)
    have hnf : P.nFloor ℓ ≤ n := (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans
      ((P.numNodes_mul_nFloor_le_cap hℓ.le).trans_eq (canonicalSchedule_cap h))
    have hnh : P.nHigh ℓ ≤ 2 * n :=
      (P.nHigh_le_two_mul_nFloor hℓ.le).trans (Nat.mul_le_mul_left 2 hnf)
    have hcl : Nat.clog 2 (max (P.nHigh ℓ) 2) ≤ Nat.log 2 n + 2 :=
      Nat.clog_le_of_le_pow (max_le (hnh.trans (grTwoNLePow h)) (Nat.le_self_pow (by omega) 2))
    have hk : 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) ≤ 8 * Nat.log 2 n := by
      rw [FeistelPerm.childRouterHalfInd_eq]
      omega
    exact grTriCostLe hL (grTwoHalfLimbsLe h (routerRightUniv_le_paddedUniv P hℓ.le)
      (grExpLeClogPad P (show 2 ^ P.branchBits ℓ ≤ P.paddedUniv by omega))) hk

private theorem grStepUpCostLe {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    stepUpEmitCost (canonicalSchedule h) 1 j ≤ 5 * (Nat.log 2 n) ^ 7 := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have hL : 2560000 ≤ L := log_n_ge_2560000 h
  have hL6 : L ≤ L ^ 6 := Nat.le_self_pow (by decide) L
  have h67 : L ^ 6 ≤ L ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hj' : j ≤ P.depth := hj
  have hdL : P.depth ≤ L :=
    (canonicalSchedule_depth h).trans_le
      (h.treeDepth_le_redundancyRatio.trans h.redundancyRatio_le_log)
  have hsum : (∑ k ∈ Finset.range (j - 1),
      (96 + (idCompressorCostBound P (j - k) P.cap +
        routerRoundCostBound P (j - k - 1) P.cap))) ≤ (j - 1) * (3 * L ^ 6) := by
    refine (Finset.sum_le_sum (g := fun _ => 3 * L ^ 6) fun k hk => ?_).trans_eq ?_
    · have hkj := Finset.mem_range.mp hk
      have hi : idCompressorCostBound P (j - k) P.cap ≤ L ^ 6 :=
        grIdCostLe h (by omega) (by omega)
      have hr : routerRoundCostBound P (j - k - 1) P.cap ≤ L ^ 6 :=
        grRouterCostLe h (by omega)
      omega
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum' : (j - 1) * (3 * L ^ 6) ≤ 3 * L ^ 7 :=
    (Nat.mul_le_mul_right _ (by omega : j - 1 ≤ L)).trans_eq (by ring)
  have hi1 : idCompressorCostBound P 1 P.cap ≤ L ^ 6 := grIdCostLe h le_rfl (h1.trans hj)
  change stepUpEmitCost P 1 j ≤ 5 * L ^ 7
  dsimp only [stepUpEmitCost]
  omega

private theorem grSubtreeMulN1 (P : TreeSchedule) {j : ℕ} (h1j : 1 ≤ j) :
    subtreeCount P 1 j * P.numNodes 1 = P.numNodes j := by
  dsimp only [subtreeCount, cumBranchFrom, TreeSchedule.numNodes]
  rw [← Nat.pow_add, Nat.sub_add_cancel (P.cumBranchBits_mono h1j)]

private theorem grNHighOneMulN1 :
    (canonicalSchedule h).nHigh 1 * (canonicalSchedule h).numNodes 1 ≤ 2 * n := by
  let P := canonicalSchedule h
  have h1d := Nat.one_le_of_lt P.two_le_depth
  have hnh : P.nHigh 1 ≤ 2 * P.nFloor 1 := P.nHigh_le_two_mul_nFloor h1d
  have hm : P.numNodes 1 * P.nFloor 1 ≤ n :=
    (P.numNodes_mul_nFloor_le_cap h1d).trans_eq (canonicalSchedule_cap h)
  calc P.nHigh 1 * P.numNodes 1
      ≤ (2 * P.nFloor 1) * P.numNodes 1 := Nat.mul_le_mul_right _ hnh
    _ = 2 * (P.numNodes 1 * P.nFloor 1) := by ring
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 hm

private theorem grHarvestInnerSumLe :
    harvestInnerCost (canonicalSchedule h) 1 * (canonicalSchedule h).numNodes 1 ≤
      154 * (n * (Nat.log 2 n) ^ 7) := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have hL : 2560000 ≤ L := log_n_ge_2560000 h
  have hL7 : L ≤ L ^ 7 := Nat.le_self_pow (by decide) L
  have hdL : P.depth ≤ L :=
    (canonicalSchedule_depth h).trans_le
      (h.treeDepth_le_redundancyRatio.trans h.redundancyRatio_le_log)
  have hN1 : P.numNodes 1 ≤ n := canonical_numNodes_le_n h (Nat.one_le_of_lt P.two_le_depth)
  have hslots : (∑ j ∈ Finset.Ico 2 P.depth, P.numNodes j * P.tableCap j) ≤ n := by
    have ht := P.total_value_slots_eq_cap
    have hc : P.cap = n := canonicalSchedule_cap h
    omega
  have hterm : ∀ j ∈ Finset.Ico 2 P.depth,
      (100 + (48 + (6 + stepUpEmitCost P 1 j) * P.tableCap j) * subtreeCount P 1 j) *
        P.numNodes 1 ≤ 148 * n + 6 * L ^ 7 * (P.numNodes j * P.tableCap j) := by
    intro j hj
    obtain ⟨h2j, hjd⟩ := Finset.mem_Ico.mp hj
    have hsc := grSubtreeMulN1 P (by omega : 1 ≤ j)
    have hNj : P.numNodes j ≤ n := canonical_numNodes_le_n h hjd.le
    have hsu : stepUpEmitCost P 1 j ≤ 5 * L ^ 7 := grStepUpCostLe h (by omega) hjd.le
    have hexp : (100 + (48 + (6 + stepUpEmitCost P 1 j) * P.tableCap j) * subtreeCount P 1 j) *
        P.numNodes 1 = 100 * P.numNodes 1 + 48 * P.numNodes j +
          (6 + stepUpEmitCost P 1 j) * (P.numNodes j * P.tableCap j) := by
      rw [← hsc]
      ring
    have hm := Nat.mul_le_mul_right (P.numNodes j * P.tableCap j)
      (by omega : 6 + stepUpEmitCost P 1 j ≤ 6 * L ^ 7)
    omega
  have hsum : harvestInnerCost P 1 * P.numNodes 1 ≤
      (P.depth - 2) * (148 * n) + 6 * L ^ 7 *
        (∑ j ∈ Finset.Ico 2 P.depth, P.numNodes j * P.tableCap j) := by
    dsimp only [harvestInnerCost]
    rw [show max 2 1 = 2 from rfl, Finset.sum_mul]
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, ← Finset.mul_sum]
  have ha : (P.depth - 2) * (148 * n) ≤ 148 * (n * L ^ 7) :=
    (Nat.mul_le_mul_right _ (by omega : P.depth - 2 ≤ L ^ 7)).trans_eq (by ring)
  have hb : 6 * L ^ 7 * (∑ j ∈ Finset.Ico 2 P.depth, P.numNodes j * P.tableCap j) ≤
      6 * (n * L ^ 7) := (Nat.mul_le_mul_left _ hslots).trans_eq (by ring)
  change harvestInnerCost P 1 * P.numNodes 1 ≤ 154 * (n * L ^ 7)
  omega

private theorem grHarvestSumLe :
    harvestRootSubtreeCost (canonicalSchedule h) ((canonicalSchedule h).tableCap 1) *
      (canonicalSchedule h).numNodes 1 ≤ 316 * (n * (Nat.log 2 n) ^ 7) := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have h1d := Nat.one_le_of_lt P.two_le_depth
  have hL : 2560000 ≤ L := log_n_ge_2560000 h
  have ⟨hL7, h67, h27⟩ : L ≤ L ^ 7 ∧ L ^ 6 ≤ L ^ 7 ∧ L ^ 2 ≤ L ^ 7 :=
    ⟨Nat.le_self_pow (by decide) L, Nat.pow_le_pow_right (by omega) (by decide),
      Nat.pow_le_pow_right (by omega) (by decide)⟩
  have hn_le : n ≤ n * L ^ 7 := Nat.le_mul_of_pos_right n (by omega)
  have hN1 : P.numNodes 1 ≤ n := canonical_numNodes_le_n h h1d
  have hNd : P.numNodes P.depth ≤ n := canonical_numNodes_le_n h le_rfl
  have htc1 : P.tableCap 1 * P.numNodes 1 ≤ 2 * n :=
    (Nat.mul_le_mul_right _ (by
      dsimp only [TreeSchedule.tableCap]
      rw [ite_eq_left rfl]
      exact Nat.sub_le _ _)).trans (grNHighOneMulN1 h)
  have hi1 : idCompressorCostBound P 1 P.cap ≤ L ^ 6 := grIdCostLe h le_rfl h1d
  have hrt : harvestRootCost P (P.tableCap 1) * P.numNodes 1 ≤ 6 * (n * L ^ 7) := by
    have hm : (130 + idCompressorCostBound P 1 P.cap) * (P.tableCap 1 * P.numNodes 1) ≤
        4 * (n * L ^ 7) := (Nat.mul_le_mul
      (show 130 + idCompressorCostBound P 1 P.cap ≤ 2 * L ^ 7 by omega) htc1).trans_eq (by ring)
    dsimp only [harvestRootCost]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hidD : P.idBits P.depth ≤ 8 * L := canonical_idBits_le_mul_log h le_rfl
  have h17 : 17 * L ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ (by omega : 17 ≤ L)).trans_eq (Nat.pow_two L).symm
  have hsuD : stepUpEmitCost P 1 P.depth ≤ 5 * L ^ 7 := grStepUpCostLe h h1d le_rfl
  have hlf_sl : P.numNodes P.depth * leafN P ≤ n := by
    have ⟨ht, hc⟩ : _ ∧ P.cap = n := ⟨P.total_value_slots_eq_cap, canonicalSchedule_cap h⟩
    dsimp only [leafN]
    omega
  have hlf : harvestLeavesCost P 1 0 * P.numNodes 1 ≤ 108 * (n * L ^ 7) := by
    have hexp : harvestLeavesCost P 1 0 * P.numNodes 1 =
        96 * P.numNodes 1 + 6 * P.numNodes P.depth +
          (2 * P.idBits P.depth + 12 + stepUpEmitCost P 1 P.depth) *
            (P.numNodes P.depth * leafN P) := by
      dsimp only [harvestLeavesCost]
      rw [ite_eq_left rfl, ← grSubtreeMulN1 P h1d]
      ring
    have hm : (2 * P.idBits P.depth + 12 + stepUpEmitCost P 1 P.depth) *
        (P.numNodes P.depth * leafN P) ≤ 6 * (n * L ^ 7) := (Nat.mul_le_mul
      (show 2 * P.idBits P.depth + 12 + stepUpEmitCost P 1 P.depth ≤ 6 * L ^ 7 by omega)
      hlf_sl).trans_eq (by ring)
    omega
  have hinn : harvestInnerCost P 1 * P.numNodes 1 ≤ 154 * (n * L ^ 7) := grHarvestInnerSumLe h
  change harvestRootSubtreeCost P (P.tableCap 1) * P.numNodes 1 ≤ 316 * (n * L ^ 7)
  dsimp only [harvestRootSubtreeCost]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- One filtered full-forest scan takes at most `400 * (n * (Nat.log 2 n) ^ 7)` memory operations
across `ValidRegime`. -/
theorem scanFilteredCost_le :
    scanFilteredCost (canonicalSchedule h) ≤ 400 * (n * (Nat.log 2 n) ^ 7) := by
  let P := canonicalSchedule h
  set L := Nat.log 2 n
  have ⟨hL, hn⟩ : 2560000 ≤ L ∧ 2 ≤ n := ⟨log_n_ge_2560000 h, h.two_le_n⟩
  have ⟨hL7, h67⟩ : L ≤ L ^ 7 ∧ L ^ 6 ≤ L ^ 7 :=
    ⟨Nat.le_self_pow (by decide) L, Nat.pow_le_pow_right (by omega) (by decide)⟩
  have ⟨hn_le, hL7_le⟩ := And.intro (Nat.le_mul_of_pos_right n (by omega : 0 < L ^ 7))
    (Nat.le_mul_of_pos_left (L ^ 7) (by omega : 0 < n))
  have hN1 : P.numNodes 1 ≤ n := canonical_numNodes_le_n h (Nat.one_le_of_lt P.two_le_depth)
  have hbr : bridgeEvalCost P ≤ L ^ 6 :=
    grTriCostLe hL (grTwoHalfLimbsLe h (routerRightUniv_le_paddedUniv P (Nat.zero_le _))
      ((canonical_bridgeStepBits_lt_log h).le.trans (grLogLeClogPad h))) (grKDegZeroLe h)
  have hr0 : routerRoundCostBound P 0 P.cap ≤ L ^ 6 :=
    grRouterCostLe h (Nat.zero_lt_two.trans_le P.two_le_depth)
  have hit : scanItemCost P ≤ 4 * L ^ 7 := by
    dsimp only [scanItemCost]
    omega
  have hit_sum : scanItemCost P * P.nHigh 1 * P.numNodes 1 ≤ 8 * (n * L ^ 7) := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hit (grNHighOneMulN1 h)).trans_eq (by ring)
  have hhv : harvestRootSubtreeCost P (P.tableCap 1) * P.numNodes 1 ≤ 316 * (n * L ^ 7) :=
    grHarvestSumLe h
  change scanFilteredCost P ≤ 400 * (n * L ^ 7)
  dsimp only [scanFilteredCost, scanRootCost]
  rw [Nat.add_mul]
  omega

/-- One Stage 2 candidate-`θ` check across all `2 ^ bridgeStepBits P` rounds takes at most `n * n`
memory operations across `ValidRegime`. -/
theorem stage2CheckCost_le_sq : stage2CheckCost (canonicalSchedule h) ≤ n * n := by
  set L := Nat.log 2 n
  have hL : 2560000 ≤ L := log_n_ge_2560000 h
  have hsc : scanFilteredCost (canonicalSchedule h) ≤ 400 * (n * L ^ 7) := scanFilteredCost_le h
  have hN1 : (canonicalSchedule h).numNodes 1 ≤ n * L ^ 7 :=
    (canonical_numNodes_le_n h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)).trans
      (Nat.le_mul_of_pos_right n (Nat.one_le_pow 7 L (by omega)))
  have hT : 2 ^ bridgeStepBits (canonicalSchedule h) ≤ 2048 * L ^ 6 :=
    (canonical_two_pow_bridgeStepBits_bounds h).2.trans
      ((Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left h.log_univ_le_sq_log 3)).trans_eq
        (show 2048 * (L ^ 2) ^ 3 = 2048 * L ^ 6 by ring))
  have hloop : (scanFilteredCost (canonicalSchedule h) + 4 * (canonicalSchedule h).numNodes 1) *
      2 ^ bridgeStepBits (canonicalSchedule h) ≤ 827392 * (n * L ^ 13) :=
    (Nat.mul_le_mul (show scanFilteredCost (canonicalSchedule h) +
      4 * (canonicalSchedule h).numNodes 1 ≤ 404 * (n * L ^ 7) by omega) hT).trans_eq (by ring)
  have h713 : n * L ^ 7 ≤ n * L ^ 13 :=
    Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by omega) (by decide))
  have h1 : stage2CheckCost (canonicalSchedule h) ≤ 827792 * (n * L ^ 13) := by
    dsimp only [stage2CheckCost]
    omega
  exact (h1.trans ((Nat.mul_le_mul_right _ (by omega : 827792 ≤ L)).trans_eq
      (show L * (n * L ^ 13) = n * L ^ 14 by ring))).trans
    (Nat.mul_le_mul_left n (grLogPowLe h (by decide : 1 ≤ 14) (by decide)))

/-- One Stage 1 candidate-`s₀'` check takes at most `n * n` memory operations. -/
theorem stage1CheckCost_le_sq : stage1CheckCost (canonicalSchedule h) ≤ n * n := by
  refine le_trans ?_ (stage2CheckCost_le_sq h)
  dsimp only [stage1CheckCost, stage2CheckCost]
  have h1 := Nat.le_mul_of_pos_right
    (scanFilteredCost (canonicalSchedule h) + 4 * (canonicalSchedule h).numNodes 1)
    (Nat.two_pow_pos (bridgeStepBits (canonicalSchedule h)))
  omega

end CostBounds

/-- Eight-word environment for comparing total and prefix counter arrays via `checkPrefLoopProg`. -/
structure CheckPrefEnv where
  /-- Machine word width in bits. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the total-count array (`CoreRegion.bucketCnt`). -/
  bucketCntOff : ℕ
  /-- Starting bit offset of the prefix-count array (`CoreRegion.rootPref`). -/
  rootPrefOff : ℕ
  /-- Bit width of each counter slot (`ptrBitsOf P`). -/
  ptrBits : ℕ
  /-- Additive slack `P.delta 1 / 4`. -/
  q : ℕ
  /-- Total bridge-round count `2 ^ bridgeStepBits P`. -/
  tBr : ℕ
  /-- Exclusive round threshold `t1`. -/
  t1 : ℕ
  deriving DecidableEq

/-- Faithful `8`-word register encoding of `CheckPrefEnv`. -/
word_enc_structure encCheckPrefEnv : CheckPrefEnv where
  w : wordWords, streamBase : wordWords, bucketCntOff : wordWords, rootPrefOff : wordWords,
  ptrBits : wordWords, q : wordWords, tBr : wordWords, t1 : wordWords

instance : WordEncoding CheckPrefEnv := ⟨8, encCheckPrefEnv⟩

private def grCheckPrefStepProg : (CheckPrefEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, v), ok) => do
    let tot ← readBitsAtGenProg ⟨e.streamBase, e.bucketCntOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let pf ← readBitsAtGenProg ⟨e.streamBase, e.rootPrefOff + v * e.ptrBits, e.ptrBits, e.w⟩
    checkPrefBalProg ⟨tot, pf, e.q, e.tBr, e.t1, ok⟩

private def GrCheckPrefStepPre (w : ℕ) : (CheckPrefEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, v), ok), s =>
    let aB : BitAccess := ⟨e.streamBase, e.bucketCntOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let aR : BitAccess := ⟨e.streamBase, e.rootPrefOff + v * e.ptrBits, e.ptrBits, e.w⟩
    let s1 := (Memory.spec 0).clientState s (readBitsAtGenProg aB)
    Fits w (e.bucketCntOff + v * e.ptrBits) ∧ Fits w (e.rootPrefOff + v * e.ptrBits) ∧
    BitAccessPre w aB s ∧ BitAccessPre w aR s1 ∧
    PrefBalPre w ⟨(Memory.spec 0).clientResult s (readBitsAtGenProg aB),
      (Memory.spec 0).clientResult s1 (readBitsAtGenProg aR),
      e.q, e.tBr, e.t1, ok⟩ ((Memory.spec 0).clientState s1 (readBitsAtGenProg aR))

private theorem realizesBounded_grCheckPrefStep :
    RealizesBounded .exact grCheckPrefStepProg encode encode GrCheckPrefStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_checkPrefBal]
  all_goals
    rcases d with ⟨⟨e, v⟩, ok⟩
    obtain ⟨hfb, hfr, haB, haR, hpb⟩ := h
    first | exact haB | exact haR | exact hpb | wram_omega [hfb, hfr]

/-- Read-only loop folding `checkPrefBalProg` across `numRoots` paired counter slots in
`bucketCntOff` and `rootPrefOff`, starting from accumulator `ok0`. -/
def checkPrefLoopProg : (CheckPrefEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((e, numRoots), ok0) => forRangeFoldProg grCheckPrefStepProg e numRoots ok0

/-- Safety domain for `checkPrefLoopProg`. -/
def CheckPrefLoopPre (w : ℕ) : (CheckPrefEnv × ℕ) × ℕ → Memory.State → Prop :=
  fun ((e, numRoots), ok0) s =>
    forRangeFoldSafe grCheckPrefStepProg GrCheckPrefStepPre w e numRoots ok0 s

/-- Uniform `RealizesBounded .exact` certificate (`work = 0`) for `checkPrefLoopProg`. -/
theorem realizesBounded_checkPrefLoop :
    RealizesBounded .exact checkPrefLoopProg encode encode CheckPrefLoopPre (fun _ _ => 0) :=
  realizesBounded_forRangeFoldProg realizesBounded_grCheckPrefStep
    fun ⟨⟨_, _⟩, _⟩ _ => one_le_memoryCost_bind_left (by
      rw [memoryCost_readBitsAtGenProg]
      omega)

/-- Read-only `Memory.FramedTriple` specification (`cost = 4 * P.numNodes 1`) and safety certificate
for `checkPrefLoopProg` comparing totals in `CoreRegion.bucketCnt` against prefix counts in
`CoreRegion.rootPref` at a nonzero round threshold `t1`. -/
theorem checkPrefLoop_spec {U V n R p_min q_min p_max q_max w base t1 ok0 : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    {tot pf : Fin ((canonicalSchedule h).numNodes 1) → ℕ}
    (hU : U ≤ 2 ^ w) (ht1_pos : t1 ≠ 0)
    (ht1 : t1 ≤ 2 ^ bridgeStepBits (canonicalSchedule h))
    (hfr : base + totalSpaceWords h w ≤ s.frontier) (hok0 : ok0 = 0 ∨ ok0 = 1)
    (hpf_le : ∀ u, pf u ≤ tot u)
    (htot_le : ∀ u, tot u ≤ (canonicalSchedule h).nHigh 1)
    (htot : ∀ u, readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workBucketCntOffOf (canonicalSchedule h) + u.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w s.mem = tot u)
    (hpf : ∀ u, readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workRootPrefOffOf (canonicalSchedule h) + u.val * ptrBitsOf (canonicalSchedule h))
      (ptrBitsOf (canonicalSchedule h)) w s.mem = pf u) :
    let P := canonicalSchedule h
    let pe : CheckPrefEnv :=
      ⟨w, (canonicalTreeLayout h w base).mm.streamBase, workBucketCntOffOf P,
        workRootPrefOffOf P, ptrBitsOf P, P.delta 1 / 4, 2 ^ bridgeStepBits P, t1⟩
    CheckPrefLoopPre w ((pe, P.numNodes 1), ok0) s ∧
    Memory.FramedTriple w s (checkPrefLoopProg ((pe, P.numNodes 1), ok0))
      (4 * P.numNodes 1) ∅ fun ok' t =>
        t = s ∧ (ok' = 0 ∨ ok' = 1) ∧
        (ok' = 1 ↔ ok0 = 1 ∧ ∀ u : Fin (P.numNodes 1),
          prefBalIneq (tot u) (pf u) (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1) := by
  intro P pe
  let bal (u : Fin (P.numNodes 1)) : Prop :=
    prefBalIneq (tot u) (pf u) (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1
  have ⟨hn2, h2n⟩ := And.intro h.two_le_n h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  obtain ⟨_, hcvB⟩ := canonical_cntRegion_valid h hU hfr (Or.inl rfl)
  obtain ⟨_, hcvR⟩ := canonical_cntRegion_valid h hU hfr (Or.inr rfl)
  dsimp only [CheckPrefLoopPre, checkPrefLoopProg]
  refine forRangeFoldProg_framed
    (fun k ok t => t = s ∧ (ok = 0 ∨ ok = 1) ∧
      (ok = 1 ↔ ok0 = 1 ∧ ∀ u : Fin (P.numNodes 1), u.val < k → bal u))
    ⟨rfl, hok0, ⟨fun h1 => ⟨h1, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, And.left⟩⟩
    (fun k hk ok t ⟨ht, h01, hiff⟩ _ => ?_)
    (fun ok t ⟨ht, h01, hiff⟩ _ => ⟨ht, h01, hiff.trans
      ⟨fun ⟨h1, ha⟩ => ⟨h1, fun u => ha u u.isLt⟩, fun ⟨h1, ha⟩ => ⟨h1, fun u _ => ha u⟩⟩⟩)
  subst t
  let u : Fin (P.numNodes 1) := ⟨k, hk⟩
  obtain ⟨_, hw, hpbw, hposB, hfr_fbo, hfcB, _⟩ := hcvB.step_bounds hk
  obtain ⟨_, _, _, hposR, _, hfcR, _⟩ := hcvR.step_bounds hk
  have htu : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workBucketCntOffOf P + k * ptrBitsOf P) (ptrBitsOf P) w s.mem = tot u := htot u
  have hpu : readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (workRootPrefOffOf P + k * ptrBitsOf P) (ptrBitsOf P) w s.mem = pf u := hpf u
  have hpb : PrefBalPre w ⟨tot u, pf u, P.delta 1 / 4, 2 ^ bridgeStepBits P, t1, ok⟩ s := fun _ =>
    ⟨hpf_le u, ht1, Nat.one_le_two_pow,
      ((Nat.mul_le_mul_right _ (Nat.add_le_add_right (htot_le u) _)).trans
        (prefBal_mul_le_cap h)).trans_lt hn_lt⟩
  refine ⟨?_, ?_⟩
  · dsimp only [pe, GrCheckPrefStepPre]
    rw [clientState_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, clientResult_readBitsAtGenProg]
    dsimp only
    rw [htu, hpu]
    exact ⟨hfcB, hfcR, ⟨forestBitOffOf P, rfl, hw, hpbw, hposB, hfr_fbo⟩,
      ⟨forestBitOffOf P, rfl, hw, hpbw, hposR, hfr_fbo⟩, hpb⟩
  · dsimp only [pe, grCheckPrefStepProg]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hw _ _ _ hposB hfr_fbo
      (readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw _ _ _ hposR hfr_fbo ?_)
    rw [htu, hpu]
    refine (checkPrefBal_framedTriple _ s).mono le_rfl fun r t' ⟨hr, ht'⟩ => ?_
    subst r t'
    simp only [ht1_pos, false_or]
    by_cases hb : prefBalIneq (tot u) (pf u) (P.delta 1 / 4) (2 ^ bridgeStepBits P) t1
    · rw [ite_eq_left hb]
      exact ⟨trivial, h01, hiff.trans ⟨fun ⟨h1, ha⟩ => ⟨h1, fun v hv =>
          (Nat.lt_succ_iff_lt_or_eq.mp hv).elim (ha v) fun he =>
            Eq.mpr (congrArg bal (show v = u from Fin.ext he)) hb⟩,
        fun ⟨h1, ha⟩ => ⟨h1, fun v hv => ha v (Nat.lt_succ_of_lt hv)⟩⟩⟩
    · rw [ite_eq_right hb]
      exact ⟨trivial, Or.inl rfl, ⟨fun h0 => absurd h0 Nat.zero_ne_one,
        fun ⟨_, ha⟩ => (hb (ha u (Nat.lt_succ_self k))).elim⟩⟩

/-- Unconditional `4 ≤ depth` witness (from `Ops.exists_validRegime_four_le_depth` at
`w = 2 * L + 1`) exercising `Fits w U`, `Fits w V`, sentinel `PaddedSplitZeroPre`, and both
quadratic cost bounds with non-empty inner levels `3 ≤ ℓ < depth`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L + 1
      let P := canonicalSchedule h
      4 ≤ P.depth ∧ Fits w (2 ^ (2 * L)) ∧ Fits w 2 ∧
      PaddedSplitZeroPre w ((2 ^ (2 * L), P.branchBits 0), (1, 0)) ⟨fun _ => 0, 0⟩ ∧
      stage1CheckCost P ≤ 2 ^ L * 2 ^ L ∧ stage2CheckCost P ≤ 2 ^ L * 2 ^ L := by
  obtain ⟨L, h, hL1, hd4⟩ := Ops.exists_validRegime_four_le_depth
  let w := 2 * L + 1
  have hU : Fits w (2 ^ (2 * L)) :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (Nat.lt_succ_self _)
  have hV : Fits w 2 := show 2 ^ 1 < 2 ^ w from
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (by omega)
  have hn := h.two_le_n
  have hx_lt : 2 ^ (2 * L) + 0 < (canonicalSchedule h).paddedUniv := by
    have hp := (canonicalSchedule h).univ_add_cap_le_paddedUniv
    rw [canonicalSchedule_univ h, canonicalSchedule_cap h] at hp
    omega
  exact ⟨L, h, hd4, hU, hV,
    (paddedSplitZero_of_keyEnc h hU (x := ⟨2 ^ (2 * L) + 0, hx_lt⟩)
      (Or.inr ⟨rfl, by omega, rfl⟩) _).1,
    stage1CheckCost_le_sq h, stage2CheckCost_le_sq h⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
