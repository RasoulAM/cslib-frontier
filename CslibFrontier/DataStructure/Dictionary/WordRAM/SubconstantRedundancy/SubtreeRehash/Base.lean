/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass.Exec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.Ports
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.OpenPath
import Mathlib.Tactic.Ring

/-!
# Subtree Rehash Seed Law, Cost Bounds, Footprints, and Transport (`SubtreeRehash.Base`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the shared probability distribution, capacity-independent
per-edge hash-evaluation bound, component cost bounds, `CoreRegion` write footprints, and
invariant-transport lemmas supporting subtree-rehash composition on `coreSig`:

1. **Subtree-seed distribution (`§1`)**: packages `SubtreeSample.subtreeSeedDensity` as the
   non-exposed `PMF` `subtreeSeedPMF` for every `lvl0 : ℕ` (with interface lemma
   `subtreeSeedPMF_apply`), matching `foldStepPMF` of `subtreeRowStepLaw` for
   `lvl0 ≤ P.depth + 1` and collapsing to `PMF.pure seeds₀` when `P.depth + 1 < lvl0`.
2. **Hash-evaluation and component cost bounds (`§2`)**: defines the computable,
   `(q_min, p_max)`-only constant `maxLevelStepCost`, proves `maxEdgeCost P ≤ maxLevelStepCost
   q_min p_max` (covering every edge `0 ≤ j < P.depth`, including `j = 0`), establishes
   `(P.depth + 1) ^ 2 ≤ P.nFloor ℓ₀`, and bounds subtree-sampling, pre-pass, and rebuild costs
   (`rebuildLvl1InitCost_le`, `rebuildLvl1OpCost_le`, `rebuildGe2AmortCost_le`) in terms of
   `maxLevelStepCost q_min p_max + 1` and `P.nFloor ℓ₀`.
3. **Footprints (`§3`)**: defines the non-resizing `27`-region footprints `sampleFp` (for
   `SubtreeBitFrame` at `useAlt = 0`) and `rehashLvl1Fp` (keeping `hdr`, `tabs`, `altSeeds`,
   `tmpHdr`, `rootPref`, `bridgeSeed`, and `rootOverflowSlots` empty in every mode, plus `path`,
   `rootOverflowCnt`, and `rKeys` at `op = 0`, and `rootPoolDir` when `2 < op`), proves
   disjointness from `topSeedSpan`, lifts `SubtreeBitFrame` to `ModifiesStore`, and proves
   inclusions into `rehashLvl1Fp`, `rootSubtreeWriteFp`, and `preRebuildFp`.
4. **Invariant transport (`§4`)**: converts `EmitPrefixOk` into `SampleSubtreeCorePre`, derives
   `SubtreeLoadReady` (with root-level ID injectivity) and `AllGoodSeeds` from sampled seed
   goodness, and transports `SharedRootPoolRep`, root-header counts and potentials (including
   `rootForestPot`), `DrainedExtPrefix`, `AncWaitAt`, and `decodeSlotOff` low value bits across
   `sampleFp`, `ModifiesStore`, and `SubtreeBitFrame` (reusing `SubtreeRebuild.RebuildFrame` for
   static tables, `SeedsAndDescReady`, root headers, root-pool directory/potential, and
   `ValPerm.validActiveSlotCode_and_decode_congr` for slot-offset congruence).

## Main definitions

* `SubtreeRehash.subtreeSeedPMF`: non-exposed `PMF P.SeedAssignment` with pointwise mass
  `subtreeSeedDensity P hcr S lvl0 u₀ seeds₀` (interface lemma `subtreeSeedPMF_apply`).
* `SubtreeRehash.maxLevelStepCost`: computable, non-exposed `(q_min, p_max)`-only upper bound on a
  single router round plus ID-compressor evaluation across `ValidRegime`.
* `SubtreeRehash.sampleFp`, `SubtreeRehash.rehashLvl1Fp`: non-resizing `CoreRegion` footprints for
  primary-bank subtree seed sampling and level-`1` subtree rehashing.

## Main results

* `subtreeSeedPMF_apply`: pointwise probability mass of `subtreeSeedPMF`.
* `maxEdgeCost_le_maxLevelStepCost`: bounds `maxEdgeCost (canonicalSchedule h)` (covering all
  `0 ≤ j < depth`, including `j = 0`) by `maxLevelStepCost q_min p_max`.
* `depth_succ_sq_le_nFloor`, `rootSlabSize_le_nFloor_one`: canonical schedule bounds absorbing
  `(depth + 1) ^ 2` into `nFloor` and `rootSlabSize` into `nFloor 1`.
* `sampleSubtreeCost_le`, `prePassLvl1Cost_le`, `prePassGe2Cost_le`, `rebuildLvl1InitCost_le`,
  `rebuildLvl1OpCost_le`, `rebuildGe2AmortCost_le`: linear-in-`depth * nFloor ℓ₀` sampling and
  level-`1` `opMode = 0` (`rebuildLvl1InitCost_le`) bounds, and quadratic-in-`nFloor ℓ₀`
  pre-pass and rebuild bounds (with no extra `depth + 1` factor; `prePassGe2Cost_le` and
  `rebuildGe2AmortCost_le` cover all `ℓ₀ ≤ depth`, and `rebuildLvl1OpCost_le` covers all `op`).
* `subtreeBitFrame_to_coreModifies`, `sampleFp_subset_rehashLvl1Fp`,
  `prePassFp_subset_rehashLvl1Fp`, `rebuildFp_subset_rehashLvl1Fp`,
  `rehashLvl1Fp_subset_rootSubtreeWriteFp`, `prePassFp_subset_preRebuildFp`,
  `sampleFp_subset_preRebuildFp`: `SubtreeBitFrame` lifting and inclusions into `rehashLvl1Fp`,
  `rootSubtreeWriteFp`, and `preRebuildFp`.
* `sampleCorePre_of_emitPrefix`, `subtreeLoadReady_of_seed_good`, `allGoodSeeds_of_subtree_sample`,
  `sharedRootPoolRep_of_coreModifies`, `rootMeta_and_pot_of_coreModifies`,
  `drainedExtPrefix_of_sampleFp`, `ancWaitAt_of_sampleFp`,
  `decodeSlotOff_lowBits_of_subtreeBitFrame`: invariant-transport lemmas between pre-pass, subtree
  seed sampling, and subtree rebuild.

## Implementation notes

* Outside `P.validPrimBounds`, `subtreeSeedPMF` inherits `subtreeSeedDensity`'s fallback to
  `pure default` inside `P.queryGoodOrArb`; for `P.depth + 1 < lvl0`, it equals `PMF.pure seeds₀`.
* Section 5 contains closed `private example` witnesses at `thresholdLogN 1 2` (without unfolding
  `thresholdLogN`), at `4 ≤ depth` via `exists_canonical_desc_witness`, and for
  `CodeExecDist.seq_potential` and `codeExecPeak_fixed_eq` on `coreSig`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

open Cslib.Probability (trinomialDeg_le_three_mul trinomialStep)
open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace (CodeExecDist CodeExecPeak codeExecPeak_fixed_eq)
open Cslib.DataStructure Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Bitstream ClmulTabProg DeleteOps DfsCoordSpec DfsLevelDesc Layout
open Ops PathCheck RootPool RootStorage SeedSampleBase SubtreeHarvest
open SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open scoped ENNReal

/-! ## Section 1: Subtree-Seed Probability Mass Function -/

private theorem hasSum_subtreeSeedDensity {P : TreeSchedule} (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) {lvl0 : ℕ} (u₀ : Fin (P.numNodes lvl0))
    (seeds₀ : P.SeedAssignment) :
    HasSum (subtreeSeedDensity P hcr S lvl0 u₀ seeds₀) 1 := by
  by_cases hle : lvl0 ≤ P.depth + 1
  · let p := foldStepPMF (subtreeRowStepLaw P hcr S lvl0 u₀) lvl0 (P.depth + 1 - lvl0) seeds₀
    have heq : subtreeSeedDensity P hcr S lvl0 u₀ seeds₀ = (p : P.SeedAssignment → ℝ≥0∞) := by
      funext g
      have hf := foldStepPMF_subtreeRowStepLaw_eq hcr S u₀ seeds₀ (P.depth + 1 - lvl0) (by omega) g
      rw [Nat.add_sub_cancel' hle] at hf
      exact hf.symm
    rw [heq]
    exact PMF.hasSum_coe_one p
  · have heq : subtreeSeedDensity P hcr S lvl0 u₀ seeds₀ =
        (PMF.pure seeds₀ : P.SeedAssignment → ℝ≥0∞) := by
      funext g
      rw [← partialSubtreeDensity_base P hcr S lvl0 u₀ seeds₀ g]
      dsimp only [subtreeSeedDensity, partialSubtreeDensity]
      rw [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hle), Finset.Ico_self, Finset.prod_empty]
      split
      · next h1 =>
        split
        · rfl
        · next h2 => exact (h2 fun j hj v _ => h1 j hj v fun ⟨_, h0j, _⟩ => by omega).elim
      · next h1 =>
        split
        · next h2 => exact (h1 fun j hj v _ => h2 j hj v fun ⟨_, h0j, _⟩ => by omega).elim
        · rfl
    rw [heq]
    exact PMF.hasSum_coe_one (PMF.pure seeds₀)

/-- Joint `PMF` of resampling every node seed in `P.InSubtree lvl0 u₀` across levels
`lvl0 .. P.depth` from `P.goodSeedLaw hcr` while freezing all other node seeds to `seeds₀`.
For `P.depth + 1 < lvl0`, no node lies in the subtree and the law equals `PMF.pure seeds₀`.
Outside `P.validPrimBounds`, `P.queryGoodOrArb` falls back to `pure default`. -/
noncomputable def subtreeSeedPMF (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (seeds₀ : P.SeedAssignment) : PMF P.SeedAssignment :=
  ⟨subtreeSeedDensity P hcr S lvl0 u₀ seeds₀, hasSum_subtreeSeedDensity hcr S u₀ seeds₀⟩

/-- Pointwise probability mass of `subtreeSeedPMF`. -/
@[simp] theorem subtreeSeedPMF_apply (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S : Finset (Fin P.paddedUniv)) (lvl0 : ℕ) (u₀ : Fin (P.numNodes lvl0))
    (seeds₀ g : P.SeedAssignment) :
    subtreeSeedPMF P hcr S lvl0 u₀ seeds₀ g = subtreeSeedDensity P hcr S lvl0 u₀ seeds₀ g := by rfl

/-! ## Section 2: Hash-Evaluation and Component Cost Bounds -/

private def maxIdCompCost (p_max : ℕ) : ℕ :=
  trinomialEvalCost (54 * (p_max + 2)) 2

private def maxRouterCost (q_min p_max : ℕ) : ℕ :=
  let ε := routerEpsInv p_max
  let α := routerAlphaInv q_min
  let c := FeistelPerm.childRouterChars ε
  max ((2 * c + 2) * (2 * FeistelPerm.childRouterRep ε α * c))
    (trinomialEvalCost (54 * (p_max + 2)) (smallRouterMaxDegree ε α))

/-- Computable, capacity-independent upper bound (depending solely on `q_min` and `p_max`) on a
single child-router round plus a single ID-compressor evaluation on `canonicalSchedule h`. -/
def maxLevelStepCost (q_min p_max : ℕ) : ℕ :=
  maxRouterCost q_min p_max + maxIdCompCost p_max

private theorem trinomialEvalCost_mono {L₁ L₂ k₁ k₂ : ℕ} (hL : L₁ ≤ L₂) (hk : k₁ ≤ k₂) :
    trinomialEvalCost L₁ k₁ ≤ trinomialEvalCost L₂ k₂ := by
  dsimp only [trinomialEvalCost]
  have h2 : 2 * L₁ ≤ 2 * L₂ := Nat.mul_le_mul_left 2 hL
  exact Nat.add_le_add (Nat.mul_le_mul_left 6 h2)
    (Nat.mul_le_mul
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 30 h2) 2)
        (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left h2 2))) hk)

private theorem mul_sq_le_pow_nine {c s : ℕ} (hs : 256 ≤ s) (hc : c ≤ 256 ^ 2) :
    c * s ^ 2 ≤ s ^ 9 :=
  calc c * s ^ 2 ≤ s ^ 2 * s ^ 2 :=
        Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hs 2))
    _ = s ^ 4 := by ring
    _ ≤ s ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem pass1EdgeCost_le_maxEdgeCost (P : TreeSchedule) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ P.depth) :
    pass1EdgeCost P j ≤ maxEdgeCost P := by
  have he := edgeCost_le_maxEdgeCost P (show j - 1 < P.depth by omega)
  rw [Nat.sub_add_cancel h1] at he
  dsimp only [pass1EdgeCost]
  omega

section Costs

variable {U V n R p_min q_min p_max q_max : ℕ}

private theorem effHalfLimbs_trinomialStep_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {T s : ℕ}
    (hT : T ≤ (canonicalSchedule h).paddedUniv) (hs : s ≤ 8 * Nat.log 2 n) :
    effHalfLimbs (canonicalSchedule h).cap (trinomialStep T s) ≤ 54 * (p_max + 2) := by
  rw [canonicalSchedule_cap h]
  set L := Nat.log 2 n
  set t := trinomialStep T s
  have hL4 : 4 ≤ L := h.four_le_log
  have hn2 : 2 ≤ n := h.two_le_n
  by_cases ht : t ≤ clmulChunkExp n
  · dsimp only [effHalfLimbs, effLimbExp]
    rw [Nat.min_eq_right ht, Nat.sub_self, Nat.pow_zero]
    omega
  · have hce : clmulChunkExp n ≤ t := Nat.le_of_not_ge ht
    have hK_pos : 1 ≤ 2 * (p_max + 2) * L :=
      Nat.mul_pos (by omega) (by omega)
    have hclog : Nat.clog 2 (max T 2) ≤ 2 * (p_max + 2) * L :=
      Nat.clog_le_of_le_pow (max_le (hT.trans (paddedUniv_le_two_pow_mul_log h))
        (Nat.le_self_pow (by omega) 2))
    have h24 : 2 * (p_max + 2) * L ≤ 4 * (p_max + 2) * L :=
      Nat.mul_le_mul_right L (by omega)
    have h84 : 8 * L ≤ 4 * (p_max + 2) * L :=
      Nat.mul_le_mul_right L (by omega)
    have hmax : max (Nat.clog 2 (max T 2)) (max s 1) ≤ 4 * (p_max + 2) * L :=
      max_le (hclog.trans h24) (max_le (hs.trans h84) (by omega))
    have hdeg : 2 * 3 ^ t ≤ 3 * (4 * (p_max + 2) * L) :=
      (trinomialDeg_le_three_mul T s).trans (Nat.mul_le_mul_left 3 hmax)
    have h12 : 3 * (4 * (p_max + 2) * L) = 2 * (6 * (p_max + 2) * L) := by ring
    have h3t : 3 ^ t ≤ 6 * (p_max + 2) * L := by omega
    have hdiv_lt : L / 3 < clmulChunkBits n * 3 := by
      have hm : max 1 (Nat.log 2 (max n 2) / 3) = L / 3 := by
        rw [max_eq_left hn2, show Nat.log 2 n = L from rfl, max_eq_right (by omega)]
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (max 1 (Nat.log 2 (max n 2) / 3))
      change max 1 (Nat.log 2 (max n 2) / 3) < 3 ^ (clmulChunkExp n + 1) at hlt
      rw [hm, Nat.pow_succ] at hlt
      exact hlt
    have hL9 : L ≤ 9 * clmulChunkBits n := by omega
    have heff : effChunkBits n t = clmulChunkBits n := by
      dsimp only [effChunkBits, effLimbExp, clmulChunkBits]
      rw [Nat.min_eq_left hce]
    refine Nat.le_of_mul_le_mul_right ?_ (clmulChunkBits_pos n)
    calc effHalfLimbs n t * clmulChunkBits n
        = 3 ^ t := by rw [← heff, effHalfLimbs_mul_effChunkBits]
      _ ≤ 6 * (p_max + 2) * L := h3t
      _ ≤ 6 * (p_max + 2) * (9 * clmulChunkBits n) := Nat.mul_le_mul_left _ hL9
      _ = 54 * (p_max + 2) * clmulChunkBits n := by ring

private theorem idCompressorCostBound_le_maxIdCompCost
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ : ℕ}
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    idCompressorCostBound (canonicalSchedule h) ℓ (canonicalSchedule h).cap ≤
      maxIdCompCost p_max := by
  have hid : (canonicalSchedule h).idCompRightUniv ℓ ≤ (canonicalSchedule h).paddedUniv := by
    by_cases h0 : ℓ = 0
    · subst h0
      have h1 := idCompRightUniv_le_paddedUniv (canonicalSchedule h) le_rfl
        (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
      dsimp only [TreeSchedule.idCompRightUniv] at h1 ⊢
      rw [ite_eq_left (Nat.zero_le 1)]
      rwa [ite_eq_left le_rfl] at h1
    · exact idCompRightUniv_le_paddedUniv (canonicalSchedule h) (Nat.pos_of_ne_zero h0) hℓ
  exact trinomialEvalCost_mono
    (effHalfLimbs_trinomialStep_le h hid (canonical_idBits_le_mul_log h hℓ)) le_rfl

private theorem routerRoundCostBound_le_maxRouterCost
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ : ℕ}
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    routerRoundCostBound (canonicalSchedule h) ℓ (canonicalSchedule h).cap ≤
      maxRouterCost q_min p_max := by
  dsimp only [routerRoundCostBound, maxRouterCost]
  by_cases hdt : (canonicalSchedule h).usesDoubleTabRouter ℓ
  · rw [ite_eq_left hdt, canonicalSchedule_epsInv h, canonicalSchedule_alphaInv h]
    exact le_max_left _ _
  · rw [ite_eq_right hdt]
    refine (trinomialEvalCost_mono ?_ ?_).trans (le_max_right _ _)
    · have hbb := canonical_branchBits_le_log h hℓ
      exact effHalfLimbs_trinomialStep_le h
        (routerRightUniv_le_paddedUniv (canonicalSchedule h) hℓ.le) (by omega)
    · have hd := (canonicalSchedule h).smallRouterDegree_le
        (canonicalSchedule_concentrationReady h) hℓ hdt
      rwa [canonicalSchedule_epsInv h, canonicalSchedule_alphaInv h] at hd

/-- Across `ValidRegime`, `maxEdgeCost (canonicalSchedule h)` is bounded by the
`(q_min, p_max)`-only constant `maxLevelStepCost q_min p_max`. Combined with
`edgeCost_le_maxEdgeCost`, this bounds `routerRoundCostBound P j P.cap +
idCompressorCostBound P (j + 1) P.cap` for every `0 ≤ j < P.depth`, including the root edge
`j = 0`. -/
theorem maxEdgeCost_le_maxLevelStepCost
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    maxEdgeCost (canonicalSchedule h) ≤ maxLevelStepCost q_min p_max := by
  dsimp only [maxEdgeCost, maxLevelStepCost]
  refine Finset.sup_le fun j hj => ?_
  have hjd : j < (canonicalSchedule h).depth := Finset.mem_range.mp hj
  exact Nat.add_le_add (routerRoundCostBound_le_maxRouterCost h hjd)
    (idCompressorCostBound_le_maxIdCompCost h hjd)

private theorem levelScale_pow_le_nFloor
    (h : ValidRegime U V n R p_min q_min p_max q_max) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    let r := redundancyRatio n R
    let k := treeDepth U r
    256 ≤ levelScale U r k j ∧ (levelScale U r k j) ^ 9 ≤ (canonicalSchedule h).nFloor j := by
  intro r k
  have hjk : j ≤ k := hj.trans_eq (canonicalSchedule_depth h)
  obtain ⟨hr256, -, -⟩ := h.redundancyRatio_bounds
  change 256 ≤ r at hr256
  have hrs : r ≤ levelScale U r k j :=
    r_le_levelScale h1 h.four_mul_redundancyRatio_le_log_univ
  obtain ⟨hpos, hle⟩ := canonical_target_bounds h
  have hnf := (targetSize_le_nFloor_and_lt (hpos j hjk) (hle j hjk)).1
  rw [targetSize_eq_levelScale_pow h1, ← canonicalSchedule_nFloor_eq h j] at hnf
  exact ⟨hr256.trans hrs, hnf⟩

private theorem log_univ_pow_le_nFloor_one
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    256 ≤ Nat.log 2 U ∧ (Nat.log 2 U) ^ 9 ≤ (canonicalSchedule h).nFloor 1 := by
  have h1lt : 1 < (canonicalSchedule h).depth :=
    Nat.lt_of_lt_of_le Nat.one_lt_two (canonicalSchedule h).two_le_depth
  obtain ⟨hs256, hs9⟩ := levelScale_pow_le_nFloor h le_rfl h1lt.le
  have h1k : 1 < treeDepth U (redundancyRatio n R) := (canonicalSchedule_depth h) ▸ h1lt
  have hs1 : levelScale U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 =
      Nat.log 2 U := by
    dsimp only [levelScale]
    exact ite_eq_left h1k
  rw [hs1] at hs256 hs9
  exact ⟨hs256, hs9⟩

/-- Across `ValidRegime`, `(depth + 1) ^ 2 ≤ nFloor ℓ₀` at every level `ℓ₀ : ℕ`. -/
theorem depth_succ_sq_le_nFloor
    (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ) :
    ((canonicalSchedule h).depth + 1) ^ 2 ≤ (canonicalSchedule h).nFloor ℓ₀ := by
  let r := redundancyRatio n R
  let k := treeDepth U r
  have hd_eq : (canonicalSchedule h).depth = k := canonicalSchedule_depth h
  obtain ⟨hs256, hs9⟩ : 256 ≤ levelScale U r k (canonicalSchedule h).depth ∧
      (levelScale U r k (canonicalSchedule h).depth) ^ 9 ≤
        (canonicalSchedule h).nFloor (canonicalSchedule h).depth :=
    levelScale_pow_le_nFloor h (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) le_rfl
  have hs_eq : levelScale U r k (canonicalSchedule h).depth = r := by
    dsimp only [levelScale]
    rw [hd_eq, ite_eq_right (Nat.lt_irrefl k)]
  rw [hs_eq] at hs256 hs9
  have hdk : k ≤ r := h.treeDepth_le_redundancyRatio
  have h4 : (k + 1) ^ 2 ≤ 4 * r ^ 2 :=
    (Nat.pow_le_pow_left (show k + 1 ≤ 2 * r by omega) 2).trans_eq (by ring)
  have hk2 : 2 ≤ k := hd_eq ▸ (canonicalSchedule h).two_le_depth
  have ht_eq (m : ℕ) (hm : k ≤ m) :
      cumBranchBits n U r k m = Nat.log 2 (n / max (r ^ 9) 1) := by
    dsimp only [cumBranchBits, targetSize]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hnf_le : (canonicalSchedule h).nFloor (canonicalSchedule h).depth ≤
      (canonicalSchedule h).nFloor ℓ₀ := by
    by_cases hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth
    · exact (canonicalSchedule h).nFloor_antitone hℓ₀ le_rfl
    · rw [canonicalSchedule_nFloor_eq, canonicalSchedule_nFloor_eq]
      dsimp only [nFloor, numNodes]
      dsimp only [r, k] at ht_eq hd_eq
      rw [ht_eq ℓ₀ (by omega), ht_eq (canonicalSchedule h).depth hd_eq.ge]
  rw [show (canonicalSchedule h).depth + 1 = k + 1 by rw [hd_eq]]
  exact h4.trans ((mul_sq_le_pow_nine hs256 (by decide)).trans (hs9.trans hnf_le))

private theorem two_pow_shiftBits_le_four_mul_nFloor
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4) ≤ 4 * (canonicalSchedule h).nFloor ℓ₀ := by
  have hpos : 1 ≤ (canonicalSchedule h).nFloor ℓ₀ := (canonicalSchedule h).nFloor_pos ℓ₀ hℓ₀
  rw [canonicalSchedule_idBits_eq h ℓ₀]
  dsimp only [idBits]
  rw [← canonicalSchedule_nFloor_eq h ℓ₀, Nat.mul_div_cancel_left _ (by decide), max_eq_left hpos]
  exact (Nat.pow_clog_le_mul Nat.one_lt_two (by omega)).trans_eq (by ring)

/-- The canonical root-pool slab size is at most `nFloor 1` across `ValidRegime`. -/
theorem rootSlabSize_le_nFloor_one
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalSchedule h).rootSlabSize ≤ (canonicalSchedule h).nFloor 1 := by
  obtain ⟨hs256, hs9⟩ := log_univ_pow_le_nFloor_one h
  have hclog : Nat.clog 2 (n + 2) ≤ 3 * Nat.log 2 U :=
    (Nat.clog_two_add_two_le_three_mul_log_two h.two_le_n).trans
      (Nat.mul_le_mul_left 3 h.log_univ_bounds.1)
  dsimp only [TreeSchedule.rootSlabSize]
  rw [canonicalSchedule_cap h]
  have h9 : (Nat.clog 2 (n + 2)) ^ 2 ≤ 9 * (Nat.log 2 U) ^ 2 :=
    (Nat.pow_le_pow_left hclog 2).trans_eq (by ring)
  exact h9.trans ((mul_sq_le_pow_nine hs256 (by decide)).trans hs9)

private theorem idBits_depth_le_sixteen_mul_nFloor
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits (canonicalSchedule h).depth ≤
      16 * (canonicalSchedule h).nFloor ℓ₀ := by
  have h1d : 1 ≤ (canonicalSchedule h).depth :=
    Nat.one_le_of_lt (canonicalSchedule h).two_le_depth
  have hm : max 1 ℓ₀ ≤ (canonicalSchedule h).depth := max_le h1d hℓ₀
  have hanti := idBits_anti_of_le (canonicalSchedule h) (le_max_left 1 ℓ₀) hm le_rfl
  have hmul4 : (canonicalSchedule h).idBits (max 1 ℓ₀) =
      4 * ((canonicalSchedule h).idBits (max 1 ℓ₀) / 4) := by
    rw [canonicalSchedule_idBits_eq h (max 1 ℓ₀)]
    dsimp only [idBits]
    rw [Nat.mul_div_cancel_left _ (by decide)]
  have hlt : (canonicalSchedule h).idBits (max 1 ℓ₀) / 4 <
      2 ^ ((canonicalSchedule h).idBits (max 1 ℓ₀) / 4) := Nat.lt_two_pow_self
  have h2q := two_pow_shiftBits_le_four_mul_nFloor h hm
  have hnf := (canonicalSchedule h).nFloor_antitone (le_max_right 1 ℓ₀) hm
  omega

private theorem nodeHashSeedBits_le_two_mul_nFloor
    (h : ValidRegime U V n R p_min q_min p_max q_max) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).nodeHashSeedBits j ≤ 2 * (canonicalSchedule h).nFloor j := by
  dsimp only [TreeSchedule.nodeHashSeedBits]
  rw [ite_eq_right (show j ≠ 0 by omega), two_mul]
  refine Nat.add_le_add ?_ ?_
  · split_ifs with hlt
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (routerSeedBits_sq_le_nFloor h hlt)
    · exact Nat.zero_le _
  · rcases eq_or_lt_of_le h1 with hj1 | h2
    · subst hj1
      obtain ⟨hs256, hs9⟩ := log_univ_pow_le_nFloor_one h
      have hLU : Nat.log 2 n ≤ Nat.log 2 U := h.log_univ_bounds.1
      have hp := h.mul_param_le_log (by decide : 2 ≤ 2560000)
      have hsq1 : 1 ≤ (Nat.log 2 U) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have hexp : 2 * (p_max + 2) * Nat.log 2 n ≤ (Nat.log 2 U) ^ 2 :=
        (Nat.mul_le_mul (show 2 * (p_max + 2) ≤ Nat.log 2 U by omega) hLU).trans_eq (sq _).symm
      have hclog : Nat.clog 2 (max ((canonicalSchedule h).idCompRightUniv 1) 2) ≤
          (Nat.log 2 U) ^ 2 :=
        Nat.clog_le_of_le_pow (max_le
          (((idCompRightUniv_le_paddedUniv (canonicalSchedule h) le_rfl hj).trans
            (paddedUniv_le_two_pow_mul_log h)).trans (Nat.pow_le_pow_right Nat.two_pos hexp))
          (Nat.le_self_pow (by omega) 2))
      have hid1 : (canonicalSchedule h).idBits 1 ≤ (Nat.log 2 U) ^ 2 :=
        (canonical_idBits_le_mul_log h hj).trans
          ((Nat.mul_le_mul (show 8 ≤ Nat.log 2 U by omega) hLU).trans_eq (sq _).symm)
      exact (FeistelPerm.idCompressorSeedBits_le _ _).trans ((Nat.mul_le_mul_left 6
        (max_le hclog (max_le hid1 hsq1))).trans ((mul_sq_le_pow_nine hs256 (by decide)).trans hs9))
    · obtain ⟨hs256, hs9⟩ := levelScale_pow_le_nFloor h h1 hj
      obtain ⟨hr256, -, -⟩ := h.redundancyRatio_bounds
      obtain ⟨hpos, hle⟩ := canonical_target_bounds h
      have hjk : j ≤ treeDepth U (redundancyRatio n R) := (canonicalSchedule_depth h) ▸ hj
      let s := levelScale U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) j
      have hpred : (canonicalSchedule h).idBits (j - 1) ≤ 148 * s :=
        (canonicalSchedule_idBits_eq h (j - 1)).trans_le (idBits_pred_le_mul_levelScale hr256 h2 hjk
          (hpos (j - 1) (by omega)) (hle (j - 1) (by omega)))
      have h1s : 1 ≤ s := Nat.le_trans (by decide) hs256
      have hs_sq : s ≤ s ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) s
      have h888 : 6 * max ((canonicalSchedule h).idBits (j - 1)) 1 ≤ 888 * s ^ 2 := by omega
      exact ((canonicalSchedule h).idCompressorSeedBits_le_of_two_le h2 hj).trans
        (h888.trans ((mul_sq_le_pow_nine hs256 (by decide)).trans hs9))

private theorem subtreeNodeCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ (canonicalSchedule h).depth) :
    subtreeNodeCost (canonicalSchedule h) j ≤
      3 * (maxLevelStepCost q_min p_max + 1) * (canonicalSchedule h).nFloor j := by
  let P := canonicalSchedule h
  have hrt : (if j < P.depth then routerRoundCostBound P j P.cap else 0) ≤
      maxRouterCost q_min p_max := by
    split_ifs with hlt
    · exact routerRoundCostBound_le_maxRouterCost h hlt
    · exact Nat.zero_le _
  have hstep : idCompressorCostBound P j P.cap +
      (if j < P.depth then routerRoundCostBound P j P.cap else 0) + 1 ≤
      maxLevelStepCost q_min p_max + 1 :=
    Nat.add_le_add_right ((Nat.add_le_add
      (idCompressorCostBound_le_maxIdCompCost h hj) hrt).trans_eq (Nat.add_comm _ _)) 1
  dsimp only [subtreeNodeCost]
  calc P.nodeHashSeedBits j + P.nFloor j * (idCompressorCostBound P j P.cap +
          (if j < P.depth then routerRoundCostBound P j P.cap else 0) + 1)
      ≤ 2 * P.nFloor j + P.nFloor j * (maxLevelStepCost q_min p_max + 1) :=
        Nat.add_le_add (nodeHashSeedBits_le_two_mul_nFloor h h1 hj) (Nat.mul_le_mul_left _ hstep)
    _ = (maxLevelStepCost q_min p_max + 3) * P.nFloor j := by ring
    _ ≤ 3 * (maxLevelStepCost q_min p_max + 1) * P.nFloor j := Nat.mul_le_mul_right _ (by omega)

/-- Total subtree-sampling cost sum across levels `ℓ₀ .. depth` (`1 ≤ ℓ₀`; empty and equal to `0`
when `depth < ℓ₀`) is at most `3 * (maxLevelStepCost q_min p_max + 1) * depth * nFloor ℓ₀`. -/
theorem sampleSubtreeCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ} (h1 : 1 ≤ ℓ₀) :
    let P := canonicalSchedule h
    (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * subtreeNodeCost P j) ≤
      3 * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor ℓ₀ := by
  intro P
  set K := maxLevelStepCost q_min p_max + 1
  have hcard : (Finset.Icc ℓ₀ P.depth).card ≤ P.depth := by
    rw [Nat.card_Icc]
    omega
  refine le_trans (Finset.sum_le_card_nsmul _ _ (3 * K * P.nFloor ℓ₀) fun j hj => ?_)
    ((Nat.mul_le_mul_right _ hcard).trans_eq (by ring))
  obtain ⟨h0j, hjd⟩ := Finset.mem_Icc.mp hj
  calc subtreeCount P ℓ₀ j * subtreeNodeCost P j
      ≤ subtreeCount P ℓ₀ j * (3 * K * P.nFloor j) :=
        Nat.mul_le_mul_left _ (subtreeNodeCost_le h (h1.trans h0j) hjd)
    _ = 3 * K * (subtreeCount P ℓ₀ j * P.nFloor j) := by ring
    _ ≤ 3 * K * P.nFloor ℓ₀ :=
        Nat.mul_le_mul_left _ (subtreeCount_mul_nFloor_le P h0j hjd)

private theorem stepUpEmitCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ j : ℕ}
    (h0j : ℓ₀ ≤ j) (hjd : j ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    stepUpEmitCost P ℓ₀ j ≤ 120 * ((maxLevelStepCost q_min p_max + 1) * (P.depth + 1)) := by
  intro P
  set M := maxLevelStepCost q_min p_max
  set K := M + 1
  have hM : maxEdgeCost P ≤ M := maxEdgeCost_le_maxLevelStepCost h
  have hjd' : j ≤ P.depth := hjd
  have hcard : (Finset.range (j - ℓ₀)).card ≤ P.depth := by
    rw [Finset.card_range]
    omega
  have hsum : (∑ k ∈ Finset.range (j - ℓ₀),
      (96 + (idCompressorCostBound P (j - k) P.cap +
        routerRoundCostBound P (j - k - 1) P.cap))) ≤ P.depth * (120 * K) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (120 * K) fun k hk => ?_)
      (Nat.mul_le_mul_right _ hcard)
    have hlt : k < j - ℓ₀ := Finset.mem_range.mp hk
    have he := edgeCost_le_maxEdgeCost P (show j - k - 1 < P.depth by omega)
    rw [show j - k - 1 + 1 = j - k by omega] at he
    dsimp only [K]
    omega
  have hic : idCompressorCostBound P ℓ₀ P.cap ≤ M :=
    (idCompressorCostBound_le_maxIdCompCost h (h0j.trans hjd)).trans (Nat.le_add_left _ _)
  have htail : 120 + idCompressorCostBound P ℓ₀ P.cap ≤ 120 * K := by
    dsimp only [K]
    omega
  dsimp only [stepUpEmitCost]
  calc _ ≤ P.depth * (120 * K) + 120 * K := Nat.add_le_add hsum htail
    _ = 120 * (K * (P.depth + 1)) := by ring

private theorem harvestInnerCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    harvestInnerCost P ℓ₀ ≤ 274 * ((maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) := by
  intro P
  set K := maxLevelStepCost q_min p_max + 1
  let D := P.depth + 1
  set nf := P.nFloor ℓ₀
  have hD2 : D ^ 2 ≤ nf := depth_succ_sq_le_nFloor h ℓ₀
  have hKD_pos : 1 ≤ K * D := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hnf_pos : 1 ≤ nf := P.nFloor_pos ℓ₀ hℓ₀
  have hnf_le : nf ≤ K * D * nf := Nat.le_mul_of_pos_left nf hKD_pos
  have hcard : (Finset.Ico (max 2 ℓ₀) P.depth).card ≤ D := by
    rw [Nat.card_Ico]
    dsimp only [D]
    omega
  have hsum : harvestInnerCost P ℓ₀ ≤ D * (274 * (K * D * nf)) := by
    dsimp only [harvestInnerCost]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (274 * (K * D * nf)) fun j hj => ?_)
      (Nat.mul_le_mul_right _ hcard)
    obtain ⟨hmj, hjd⟩ := Finset.mem_Ico.mp hj
    have h2j : 2 ≤ j := (le_max_left _ _).trans hmj
    have h0j : ℓ₀ ≤ j := (le_max_right _ _).trans hmj
    have htc : P.tableCap j ≤ P.nFloor j :=
      (P.tableCap_le_nLow h2j hjd.le).trans (P.nLow_le (Nat.one_le_of_lt h2j) hjd.le).1
    have hsc_nf : subtreeCount P ℓ₀ j * P.nFloor j ≤ nf :=
      subtreeCount_mul_nFloor_le P h0j hjd.le
    have hsc : subtreeCount P ℓ₀ j ≤ nf :=
      (Nat.le_mul_of_pos_right _ (P.nFloor_pos j hjd.le)).trans hsc_nf
    have hst : 6 + stepUpEmitCost P ℓ₀ j ≤ 126 * (K * D) := by
      have hs : stepUpEmitCost P ℓ₀ j ≤ 120 * (K * D) := stepUpEmitCost_le h h0j hjd.le
      omega
    have hbody : (6 + stepUpEmitCost P ℓ₀ j) * P.tableCap j * subtreeCount P ℓ₀ j ≤
        126 * (K * D * nf) :=
      calc (6 + stepUpEmitCost P ℓ₀ j) * P.tableCap j * subtreeCount P ℓ₀ j
          ≤ 126 * (K * D) * P.nFloor j * subtreeCount P ℓ₀ j :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hst htc)
        _ = 126 * (K * D) * (subtreeCount P ℓ₀ j * P.nFloor j) := by ring
        _ ≤ 126 * (K * D) * nf := Nat.mul_le_mul_left _ hsc_nf
        _ = 126 * (K * D * nf) := by ring
    rw [Nat.add_mul 48]
    omega
  calc harvestInnerCost P ℓ₀ ≤ D * (274 * (K * D * nf)) := hsum
    _ = 274 * (K * (D ^ 2 * nf)) := by ring
    _ ≤ 274 * (K * (nf * nf)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right nf hD2))
    _ = 274 * (K * nf ^ 2) := by ring

private theorem harvestLeavesCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    harvestLeavesCost P ℓ₀ 1 ≤ 270 * ((maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2) := by
  intro P
  set K := maxLevelStepCost q_min p_max + 1
  let D := P.depth + 1
  set nf := P.nFloor ℓ₀
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hD_nf : D ≤ nf :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (depth_succ_sq_le_nFloor h ℓ₀)
  have hnf_pos : 1 ≤ nf := P.nFloor_pos ℓ₀ hℓ₀
  have hnf_K : nf ≤ K * nf := Nat.le_mul_of_pos_left nf (Nat.succ_pos _)
  have hKD_K : K * D ≤ K * nf := Nat.mul_le_mul_left K hD_nf
  have hnf_sq : nf ≤ K * nf ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) nf).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hlN : leafN P ≤ P.nFloor P.depth := (P.nLow_le (Nat.one_le_of_lt hd2) le_rfl).1
  have hsc_nf : subtreeCount P ℓ₀ P.depth * P.nFloor P.depth ≤ nf :=
    subtreeCount_mul_nFloor_le P hℓ₀ le_rfl
  have hsc : subtreeCount P ℓ₀ P.depth ≤ nf :=
    (Nat.le_mul_of_pos_right _ (P.nFloor_pos P.depth le_rfl)).trans hsc_nf
  have hid : P.idBits P.depth ≤ 16 * nf := idBits_depth_le_sixteen_mul_nFloor h hℓ₀
  have hst : stepUpEmitCost P ℓ₀ P.depth ≤ 120 * (K * D) := stepUpEmitCost_le h hℓ₀ le_rfl
  have hitem : 2 * P.idBits P.depth + 16 + stepUpEmitCost P ℓ₀ P.depth ≤ 168 * (K * nf) := by
    omega
  have hbody : (2 * P.idBits P.depth + 16 + stepUpEmitCost P ℓ₀ P.depth) * leafN P *
      subtreeCount P ℓ₀ P.depth ≤ 168 * (K * nf ^ 2) :=
    calc _ ≤ 168 * (K * nf) * P.nFloor P.depth * subtreeCount P ℓ₀ P.depth :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hitem hlN)
      _ = 168 * (K * nf) * (subtreeCount P ℓ₀ P.depth * P.nFloor P.depth) := by ring
      _ ≤ 168 * (K * nf) * nf := Nat.mul_le_mul_left _ hsc_nf
      _ = 168 * (K * nf ^ 2) := by ring
  dsimp only [harvestLeavesCost]
  rw [ite_eq_right Nat.one_ne_zero, Nat.add_mul 6]
  omega

/-- Level-`1` pre-pass `Store.cost` bound (including the `93` configuration reads) is at most
`1565 * (maxLevelStepCost q_min p_max + 1) * nFloor 1 ^ 2` whenever `tc ≤ 2 * nFloor 1`. -/
theorem prePassLvl1Cost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) (op : ℕ) {tc : ℕ}
    (htc : tc ≤ 2 * (canonicalSchedule h).nFloor 1) :
    let P := canonicalSchedule h
    93 + prePassLvl1Cost P op tc ≤
      1565 * (maxLevelStepCost q_min p_max + 1) * P.nFloor 1 ^ 2 := by
  intro P
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  set M := maxLevelStepCost q_min p_max
  set K := M + 1
  let D := P.depth + 1
  set nf := P.nFloor 1
  have hM : maxEdgeCost P ≤ M := maxEdgeCost_le_maxLevelStepCost h
  have hD_nf : D ≤ nf :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (depth_succ_sq_le_nFloor h 1)
  have hK_KD : K ≤ K * D := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have hD_KD : D ≤ K * D := Nat.le_mul_of_pos_left D (Nat.succ_pos _)
  have hKD_Knf : K * D ≤ K * nf := Nat.mul_le_mul_left K hD_nf
  have hKnf_U : K * nf ≤ K * nf ^ 2 :=
    Nat.mul_le_mul_left K (Nat.le_self_pow (by decide : 2 ≠ 0) nf)
  have hrt : P.depth * (maxEdgeCost P + 104) ≤ 104 * (K * D) :=
    (Nat.mul_le_mul (show P.depth ≤ D from Nat.le_succ _)
      (show maxEdgeCost P + 104 ≤ 104 * K by omega)).trans_eq (by ring)
  have hic : idCompressorCostBound P 1 P.cap ≤ M :=
    (idCompressorCostBound_le_maxIdCompCost h h1d).trans (Nat.le_add_left _ _)
  have hhr : harvestRootCost P tc ≤ 2 + 260 * (K * nf) := by
    dsimp only [harvestRootCost]
    exact Nat.add_le_add_left
      ((Nat.mul_le_mul (show 130 + idCompressorCostBound P 1 P.cap ≤ 130 * K by omega)
        (show tc ≤ 2 * nf from htc)).trans_eq (by ring)) 2
  have hin : harvestInnerCost P 1 ≤ 274 * (K * nf ^ 2) := harvestInnerCost_le h h1d
  have hlf : harvestLeavesCost P 1 1 ≤ 270 * (K * nf ^ 2) := harvestLeavesCost_le h h1d
  have hraw : 93 + prePassLvl1Cost P op tc ≤ 1565 * (K * nf ^ 2) := by
    dsimp only [prePassLvl1Cost]
    have h1 : (if op = 3 then 0 else P.depth * (maxEdgeCost P + 104)) ≤ 104 * (K * D) := by
      split_ifs <;> omega
    have h2 : (if op = 2 then 284 + 58 * (P.depth - 2) else 0) ≤ 284 + 58 * D := by
      split_ifs <;> omega
    have h3 : (if op = 1 then 120 + idCompressorCostBound P 1 P.cap else 0) ≤ 120 * K := by
      split_ifs <;> omega
    omega
  exact hraw.trans_eq (by ring)

/-- Amortized pre-pass `Store.cost` bound (`prePassGe2Cost P ℓ₀ op 1044 200`, `ℓ₀ ≤ depth`,
including the `93` configuration reads) is at most
`4082 * (maxLevelStepCost q_min p_max + 1) * nFloor ℓ₀ ^ 2`. -/
theorem prePassGe2Cost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ} (op : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    93 + prePassGe2Cost P ℓ₀ op 1044 200 ≤
      4082 * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2 := by
  intro P
  set M := maxLevelStepCost q_min p_max
  set K := M + 1
  let D := P.depth + 1
  set nf := P.nFloor ℓ₀
  have hM : maxEdgeCost P ≤ M := maxEdgeCost_le_maxLevelStepCost h
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hℓd : ℓ₀ ≤ P.depth := hℓ₀
  have hD_nf : D ≤ nf :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans (depth_succ_sq_le_nFloor h ℓ₀)
  have hK_KD : K ≤ K * D := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have hD_KD : D ≤ K * D := Nat.le_mul_of_pos_left D (Nat.succ_pos _)
  have hKD_U : K * D ≤ K * nf ^ 2 :=
    Nat.mul_le_mul_left K (hD_nf.trans (Nat.le_self_pow (by decide : 2 ≠ 0) nf))
  have hrt : P.depth * (maxEdgeCost P + 104) ≤ 104 * (K * D) :=
    (Nat.mul_le_mul (show P.depth ≤ D from Nat.le_succ _)
      (show maxEdgeCost P + 104 ≤ 104 * K by omega)).trans_eq (by ring)
  have hdl : (ℓ₀ - 1 - 1) * (maxEdgeCost P + 606) ≤ 606 * (K * D) :=
    (Nat.mul_le_mul (show ℓ₀ - 1 - 1 ≤ D by omega)
      (show maxEdgeCost P + 606 ≤ 606 * K by omega)).trans_eq (by ring)
  have hdp : deletePrefixAtCost P ℓ₀ 1044 ≤ 2170 * (K * nf ^ 2) := by
    dsimp only [deletePrefixAtCost, deleteFromCost]
    rw [ite_eq_right (show ℓ₀ - 1 ≠ P.depth by omega)]
    omega
  have hic : idCompressorCostBound P ℓ₀ P.cap ≤ M :=
    (idCompressorCostBound_le_maxIdCompCost h hℓ₀).trans (Nat.le_add_left _ _)
  have hsd : drainStepDownCost P 1 ℓ₀ ≤ 96 * (K * D) := by
    have hcard : (Finset.Ico 1 ℓ₀).card ≤ D := by
      rw [Nat.card_Ico]
      omega
    dsimp only [drainStepDownCost]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (96 * K) fun j hj => ?_)
      ((Nat.mul_le_mul_right _ hcard).trans_eq (by ring))
    have he := edgeCost_le_maxEdgeCost P ((Finset.mem_Ico.mp hj).2.trans_le hℓ₀)
    omega
  have hdr_step : drainWaitRootStepCost P ℓ₀ ≤ 691 * (K * D) := by
    dsimp only [drainWaitRootStepCost]
    omega
  have hdr : drainWaitRootStepCost P ℓ₀ * P.waitCap ℓ₀ ≤ 691 * (K * nf ^ 2) :=
    (Nat.mul_le_mul (hdr_step.trans (Nat.mul_le_mul_left 691 (Nat.mul_le_mul_left K hD_nf)))
      (show P.waitCap ℓ₀ ≤ nf from canonicalSchedule_two_mul_delta_le_nFloor h hℓ₀)).trans_eq
      (by ring)
  have hin : harvestInnerCost P ℓ₀ ≤ 274 * (K * nf ^ 2) := harvestInnerCost_le h hℓ₀
  have hlf : harvestLeavesCost P ℓ₀ 1 ≤ 270 * (K * nf ^ 2) := harvestLeavesCost_le h hℓ₀
  have hraw : 93 + prePassGe2Cost P ℓ₀ op 1044 200 ≤ 4082 * (K * nf ^ 2) := by
    dsimp only [prePassGe2Cost]
    have hp1 : (if op = 2 then deletePrefixAtCost P ℓ₀ 1044 else
        P.depth * (maxEdgeCost P + 104)) ≤ 2170 * (K * nf ^ 2) := by split_ifs <;> omega
    have hp2 : (if op = 3 then 0 else 120 + idCompressorCostBound P ℓ₀ P.cap) ≤ 120 * K := by
      split_ifs <;> omega
    have hp3 : (if op = 1 then 200 + 16 else 0) ≤ 216 := by split_ifs <;> omega
    omega
  exact hraw.trans_eq (by ring)

private theorem rebuildBaseCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ len : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hlen : len ≤ 2 * (canonicalSchedule h).nFloor ℓ₀) :
    let P := canonicalSchedule h
    let D' := if ℓ₀ = 0 then P.depth + 1 else P.depth
    rebuildBaseCost P ℓ₀ len ≤
      3114 * (maxLevelStepCost q_min p_max + 1) * D' * P.nFloor ℓ₀ := by
  intro P D'
  let M := maxEdgeCost P
  set nf := P.nFloor ℓ₀
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnf_pos : 1 ≤ nf := P.nFloor_pos ℓ₀ hℓ₀
  have hd_le : P.depth ≤ D' := by
    dsimp only [D']
    split_ifs <;> omega
  have hsc (j : ℕ) (h0j : ℓ₀ ≤ j) (hjd : j ≤ P.depth) : subtreeCount P ℓ₀ j ≤ nf :=
    (Nat.le_mul_of_pos_right _ (P.nFloor_pos j hjd)).trans (subtreeCount_mul_nFloor_le P h0j hjd)
  have hS : (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j) ≤ D' * nf := by
    have hc : (Finset.Icc ℓ₀ P.depth).card ≤ D' := by
      rw [Nat.card_Icc]
      dsimp only [D']
      split_ifs <;> omega
    exact le_trans (Finset.sum_le_card_nsmul _ _ nf fun j hj =>
      subtreeCount_mul_nFloor_le P (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      (Nat.mul_le_mul_right _ hc)
  have hE : (∑ j ∈ Finset.Icc (max 2 ℓ₀) P.depth, pass1EdgeCost P j) ≤ D' * M := by
    have hc : (Finset.Icc (max 2 ℓ₀) P.depth).card ≤ D' := by
      rw [Nat.card_Icc]
      omega
    refine le_trans (Finset.sum_le_card_nsmul _ _ M fun j hj => ?_) (Nat.mul_le_mul_right _ hc)
    obtain ⟨hmj, hjd⟩ := Finset.mem_Icc.mp hj
    exact pass1EdgeCost_le_maxEdgeCost P (by omega) hjd
  have hI : pass3InitSubCost P ℓ₀ ≤ 202 * (D' * nf) := by
    have hc : (Finset.Ico (max 2 ℓ₀) P.depth).card ≤ P.depth - 1 := by
      rw [Nat.card_Ico]
      omega
    have hsum : (∑ j ∈ Finset.Ico (max 2 ℓ₀) P.depth, (96 + 106 * subtreeCount P ℓ₀ j)) ≤
        (P.depth - 1) * (202 * nf) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ (202 * nf) fun j hj => ?_)
        (Nat.mul_le_mul_right _ hc)
      obtain ⟨hmj, hjd⟩ := Finset.mem_Ico.mp hj
      have hs := hsc j ((le_max_right _ _).trans hmj) hjd.le
      omega
    have hsd := hsc P.depth hℓ₀ le_rfl
    dsimp only [pass3InitSubCost]
    have hp : 96 + 58 * subtreeCount P ℓ₀ P.depth +
        ∑ j ∈ Finset.Ico (max 2 ℓ₀) P.depth, (96 + 106 * subtreeCount P ℓ₀ j) ≤
        202 * (P.depth * nf) :=
      calc 96 + 58 * subtreeCount P ℓ₀ P.depth + _
          ≤ 202 * nf + (P.depth - 1) * (202 * nf) := Nat.add_le_add (by omega) hsum
        _ = (P.depth - 1 + 1) * (202 * nf) := by ring
        _ = 202 * (P.depth * nf) := by
            rw [Nat.sub_add_cancel h1d]
            ring
    exact hp.trans (Nat.mul_le_mul_left 202 (Nat.mul_le_mul_right nf hd_le))
  have hM_le : M ≤ maxLevelStepCost q_min p_max := maxEdgeCost_le_maxLevelStepCost h
  dsimp only [rebuildBaseCost, rebuildPass1Cost]
  calc _ ≤ 2912 * (D' * nf) + 2 * nf * (D' * M) + 202 * (D' * nf) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hS) (Nat.mul_le_mul hlen hE)) hI
    _ = (3114 + 2 * M) * (D' * nf) := by ring
    _ ≤ 3114 * (maxLevelStepCost q_min p_max + 1) * (D' * nf) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 3114 * (maxLevelStepCost q_min p_max + 1) * D' * nf := by ring

private theorem pass3AncWalkCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    pass3AncWalkCost P ℓ₀ ≤ 258 * (maxLevelStepCost q_min p_max + 1) * P.depth := by
  intro P
  have hM_le : maxEdgeCost P ≤ maxLevelStepCost q_min p_max := maxEdgeCost_le_maxLevelStepCost h
  have hℓd : ℓ₀ ≤ P.depth := hℓ₀
  have hc : (Finset.Ico 2 ℓ₀).card ≤ P.depth := by
    rw [Nat.card_Ico]
    omega
  dsimp only [pass3AncWalkCost]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (258 * (maxLevelStepCost q_min p_max + 1))
    fun j hj => ?_) ((Nat.mul_le_mul_right _ hc).trans_eq (by ring))
  obtain ⟨h2j, hjlt⟩ := Finset.mem_Ico.mp hj
  have he := pass1EdgeCost_le_maxEdgeCost P (Nat.one_le_of_lt h2j) (hjlt.le.trans hℓ₀)
  omega

/-- Level-`1` initialization (`opMode = 0`) amortized rebuild costs (against both
`100 * rootPoolPot` and `rootForestPot`) are at most
`8335 * (maxLevelStepCost q_min p_max + 1) * depth * nFloor 1` whenever `len ≤ 2 * nFloor 1`. -/
theorem rebuildLvl1InitCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {len : ℕ}
    (hlen : len ≤ 2 * (canonicalSchedule h).nFloor 1) :
    let P := canonicalSchedule h
    rebuildLvl1PoolAmortCost P len 0 ≤
        8335 * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1 ∧
      rebuildLvl1ForestAmortCost P len 0 ≤
        8335 * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor 1 := by
  intro P
  set K := maxLevelStepCost q_min p_max + 1
  set nf := P.nFloor 1
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt hd2
  have hnf_pos : 1 ≤ nf := P.nFloor_pos 1 h1d
  have hlen' : len ≤ 2 * nf := hlen
  have hB : rebuildBaseCost P 1 len ≤ 3114 * (K * P.depth * nf) := by
    have hb : rebuildBaseCost P 1 len ≤
        3114 * K * (if 1 = 0 then P.depth + 1 else P.depth) * nf :=
      rebuildBaseCost_le h h1d hlen
    rw [ite_eq_right Nat.one_ne_zero] at hb
    exact hb.trans_eq (by ring)
  have h2nf : 2 * nf ≤ K * P.depth * nf :=
    Nat.mul_le_mul_right nf (hd2.trans (Nat.le_mul_of_pos_left P.depth (Nat.succ_pos _)))
  have hU_eq : 8335 * K * P.depth * nf = 8335 * (K * P.depth * nf) := by ring
  rw [hU_eq]
  have hp : rebuildLvl1PoolAmortCost P len 0 =
      rebuildBaseCost P 1 len + 158 + 76 * len +
        2566 * (len - P.branchFactor 1 * P.nLow 2) := rfl
  dsimp only [rebuildLvl1ForestAmortCost]
  rw [hp]
  exact ⟨by omega, by omega⟩

/-- Level-`1` deterministic rebuild cost bounds for any `op : ℕ`: `rebuildLvl1Cost` is at most
`10415 * (maxLevelStepCost q_min p_max + 1) * nFloor 1 ^ 2`, and both amortized rebuild costs are
at most `15523 * (maxLevelStepCost q_min p_max + 1) * nFloor 1 ^ 2`, whenever
`len ≤ 2 * nFloor 1`. -/
theorem rebuildLvl1OpCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) (op : ℕ) {len : ℕ}
    (hlen : len ≤ 2 * (canonicalSchedule h).nFloor 1) :
    let P := canonicalSchedule h
    let K := maxLevelStepCost q_min p_max + 1
    rebuildLvl1Cost P len op ≤ 10415 * K * P.nFloor 1 ^ 2 ∧
      rebuildLvl1PoolAmortCost P len op ≤ 15523 * K * P.nFloor 1 ^ 2 ∧
      rebuildLvl1ForestAmortCost P len op ≤ 15523 * K * P.nFloor 1 ^ 2 := by
  intro P K
  set nf := P.nFloor 1
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnf_pos : 1 ≤ nf := P.nFloor_pos 1 h1d
  have hlen' : len ≤ 2 * nf := hlen
  have hd_nf : P.depth ≤ nf := (Nat.le_succ _).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (depth_succ_sq_le_nFloor h 1))
  let B := rebuildBaseCost P 1 len
  let Q := 2 ^ (P.idBits 1 / 4)
  let c1 := len - P.branchFactor 1 * P.nLow 2
  have hB : B ≤ 3114 * (K * nf ^ 2) := by
    have hb : B ≤ 3114 * K * (if 1 = 0 then P.depth + 1 else P.depth) * nf :=
      rebuildBaseCost_le h h1d hlen
    rw [ite_eq_right Nat.one_ne_zero] at hb
    exact hb.trans ((Nat.mul_le_mul_right nf (Nat.mul_le_mul_left _ hd_nf)).trans_eq (by ring))
  have hnf_U : nf ≤ K * nf ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) nf).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hKs : P.rootSlabSize ≤ nf := rootSlabSize_le_nFloor_one h
  have hq : Q ≤ 4 * nf := two_pow_shiftBits_le_four_mul_nFloor h h1d
  have hc1 : c1 ≤ len := Nat.sub_le _ _
  have hstep (w e : ℕ) (hw : w ≤ B + 287 + 46 * P.rootSlabSize) (he : e ≤ 441) :
      w + 80 * Q + 962 * len + 2362 * c1 ≤ 10415 * (K * nf ^ 2) ∧
      B + e + 80 * Q + 962 * len + 2362 * c1 ≤ 15523 * (K * nf ^ 2) ∧
      (B + e + 80 * Q + 962 * len + 2362 * c1) + 2500 * c1 ≤ 15523 * (K * nf ^ 2) :=
    ⟨by omega, by omega, by omega⟩
  rw [Nat.mul_assoc 10415, Nat.mul_assoc 15523]
  rcases op with _ | _ | _ | _
  · have hk : P.rootSlabSize * c1 ≤ 2 * (K * nf ^ 2) :=
      ((Nat.mul_le_mul hKs (hc1.trans hlen')).trans_eq
        (show nf * (2 * nf) = 2 * nf ^ 2 by ring)).trans
        (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left (nf ^ 2) (Nat.succ_pos _)))
    have h46 : (46 * P.rootSlabSize + 2412) * c1 =
        46 * (P.rootSlabSize * c1) + 2412 * c1 := by ring
    change B + 158 + 76 * len + (46 * P.rootSlabSize + 2412) * c1 ≤ 10415 * (K * nf ^ 2) ∧
      B + 158 + 76 * len + 2566 * c1 ≤ 15523 * (K * nf ^ 2) ∧
      B + 158 + 76 * len + 2566 * c1 + 2500 * c1 ≤ 15523 * (K * nf ^ 2)
    rw [h46]
    exact ⟨by omega, by omega, by omega⟩
  · exact hstep (B + 287 + 46 * P.rootSlabSize) 441 le_rfl le_rfl
  · exact hstep (B + 243 + 36 * P.rootSlabSize) 435 (by omega) (by decide)
  · exact hstep (B + 235) 235 (by omega) (by decide)

/-- Amortized rebuild cost `rebuildGe2ForestAmortCost P ℓ₀ len extLen` (`ℓ₀ ≤ depth`,
`len ≤ 2 * nFloor ℓ₀`, `extLen ≤ 2 * nFloor ℓ₀`) is at most
`16531 * (maxLevelStepCost q_min p_max + 1) * nFloor ℓ₀ ^ 2`. -/
theorem rebuildGe2AmortCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ len extLen : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hlen : len ≤ 2 * (canonicalSchedule h).nFloor ℓ₀)
    (hext : extLen ≤ 2 * (canonicalSchedule h).nFloor ℓ₀) :
    let P := canonicalSchedule h
    rebuildGe2ForestAmortCost P ℓ₀ len extLen ≤
      16531 * (maxLevelStepCost q_min p_max + 1) * P.nFloor ℓ₀ ^ 2 := by
  intro P
  set K := maxLevelStepCost q_min p_max + 1
  set nf := P.nFloor ℓ₀
  have hnf_pos : 1 ≤ nf := P.nFloor_pos ℓ₀ hℓ₀
  have hlen' : len ≤ 2 * nf := hlen
  have hd1_nf : P.depth + 1 ≤ nf :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (depth_succ_sq_le_nFloor h ℓ₀)
  have hd_nf : P.depth ≤ nf := (Nat.le_succ _).trans hd1_nf
  have hB : rebuildBaseCost P ℓ₀ len ≤ 3114 * (K * nf ^ 2) :=
    (rebuildBaseCost_le h hℓ₀ hlen).trans
      ((Nat.mul_le_mul_right nf (Nat.mul_le_mul_left _
        (show (if ℓ₀ = 0 then P.depth + 1 else P.depth) ≤ nf by
          split_ifs <;> omega))).trans_eq (by ring))
  have hnf_U : nf ≤ K * nf ^ 2 :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) nf).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hq : 2 ^ (P.idBits ℓ₀ / 4) ≤ 4 * nf := two_pow_shiftBits_le_four_mul_nFloor h hℓ₀
  have hwk : pass3AncWalkCost P ℓ₀ ≤ 258 * (K * nf) :=
    (pass3AncWalkCost_le h hℓ₀).trans ((Nat.mul_le_mul_left _ hd_nf).trans_eq (by ring))
  have hKnf_pos : 1 ≤ K * nf := Nat.mul_pos (Nat.succ_pos _) hnf_pos
  have hext_term : (5176 + pass3AncWalkCost P ℓ₀) * extLen ≤ 10868 * (K * nf ^ 2) :=
    (Nat.mul_le_mul (show 5176 + pass3AncWalkCost P ℓ₀ ≤ 5434 * (K * nf) by omega)
      (show extLen ≤ 2 * nf from hext)).trans_eq (by ring)
  rw [Nat.mul_assoc 16531]
  dsimp only [rebuildGe2ForestAmortCost]
  omega

end Costs

/-! ## Section 3: `CoreRegion` Footprints and `SubtreeBitFrame` Lifting -/

section Footprints

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Non-resizing `CoreRegion` footprint of primary-bank (`useAlt = 0`) subtree seed sampling at
`(ℓ₀, u₀)` (`1 ≤ ℓ₀`): `Set.univ` on the `8` regions `scratch`, `clmul`, `guard`,
`workRadixArr`, `workRadixTmp`, `workRadixCnt`, `items`, and `bucketCnt`; in-subtree positive-level
`.seed` spans on `seeds`; and `∅` on all remaining `18` regions. (At `ℓ₀ = 0`, the level-`0` seed
span is intentionally excluded; `subtreeBitFrame_to_coreModifies` requires `1 ≤ ℓ₀`.) -/
@[expose] def sampleFp (h : ValidRegime U V n R p_min q_min p_max q_max) (ℓ₀ : ℕ)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) : StoreFootprint CoreRegion where
  bits
    | .scratch | .clmul | .guard | .workRadixArr | .workRadixTmp | .workRadixCnt
    | .items | .bucketCnt => Set.univ
    | .seeds => Set.ofPred fun b =>
        (∃ v : Fin ((canonicalSchedule h).numNodes 1),
          (canonicalSchedule h).InSubtree ℓ₀ u₀ 1 v ∧
          b ∈ (rootSpanWith h .seeds v.val .seed).bits) ∨
        (∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ (canonicalSchedule h).depth)
          (v : Fin ((canonicalSchedule h).numNodes j)),
          (canonicalSchedule h).InSubtree ℓ₀ u₀ j v ∧
          b ∈ (nodeSpanWith h .seeds j v.val .seed).bits)
    | _ => ∅
  resize := ∅

/-- Non-resizing `CoreRegion` footprint of a level-`1` subtree rehash at root `u₁` in mode `op`.
Out of `27` regions, keeps `hdr`, `tabs`, `altSeeds` (including level `0`), `tmpHdr`, `rootPref`,
`bridgeSeed`, and `rootOverflowSlots` empty for every `op`; additionally keeps `path`,
`rootOverflowCnt`, and `rKeys` empty at `op = 0`, and `rootPoolDir` empty when `2 < op` (in
particular at `op = 3`). Marks `bucketCnt`, `clmul`, and `guard` as `Set.univ` in every mode
(matching `sampleFp`; callers carry `ClmulTabRep` explicitly). -/
@[expose] def rehashLvl1Fp (h : ValidRegime U V n R p_min q_min p_max q_max) (op : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) : StoreFootprint CoreRegion :=
  let P := canonicalSchedule h
  let nodeBits (r : CoreRegion) : Set ℕ := Set.ofPred fun b =>
    ∃ (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ P.depth) (v : Fin (P.numNodes j)) (f : NodeSlot),
      P.InSubtree 1 u₁ j v ∧ (nodeSpanWith h .seeds j v.val f).port = r ∧
      b ∈ (nodeSpanWith h .seeds j v.val f).bits
  { bits := fun
      | .scratch | .clmul | .guard | .workRadixArr | .workRadixTmp | .workRadixCnt
      | .items | .bucketCnt => Set.univ
      | .path | .rootOverflowCnt | .rKeys => if op = 0 then ∅ else Set.univ
      | .rootPoolDir => if op ≤ 2 then Set.univ else ∅
      | .seeds => (sampleFp h 1 u₁).bits .seeds
      | .rootMeta => Set.ofPred fun b =>
          ∃ f : RootSlot, (rootSpanWith h .seeds u₁.val f).port = .rootMeta ∧
            b ∈ (rootSpanWith h .seeds u₁.val f).bits
      | .valStore => (rootPoolValSpan h).bits ∪ nodeBits .valStore
      | .wait => nodeBits .wait
      | .innerMeta => nodeBits .innerMeta
      | .sub3 => nodeBits .sub3
      | .leafSub2 => nodeBits .leafSub2
      | .leafSpill => nodeBits .leafSpill
      | _ => ∅
    resize := ∅ }

variable {h : ValidRegime U V n R p_min q_min p_max q_max}

/-- The level-`0` top-router seed span `topSeedSpan` is disjoint from `sampleFp`'s `.seeds` slice
(and hence definitionally from `(rehashLvl1Fp h op u₁).bits .seeds`). -/
private theorem sampleFp_disjoint_topSeedSpan {ℓ₀ : ℕ}
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) :
    Disjoint (topSeedSpan (canonicalSchedule h)).bits ((sampleFp h ℓ₀ u₀).bits .seeds) := by
  let P := canonicalSchedule h
  refine Set.disjoint_left.mpr fun b hb1 hb2 => ?_
  have hb0 : b ∈ Set.Ico
      ((∑ k ∈ Finset.range 0, levelSeedSliceBits P k) + 0 * P.nodeHashSeedBits 0)
      ((∑ k ∈ Finset.range 0, levelSeedSliceBits P k) + 0 * P.nodeHashSeedBits 0 +
        P.nodeHashSeedBits 0) := by
    simpa only [topSeedSpan, BitSpan.bits, Finset.range_zero, Finset.sum_empty, Nat.zero_mul,
      Nat.zero_add] using hb1
  have hsd {j u : ℕ} (hj : j ≤ P.depth) (hu : u < P.numNodes j) (hne : 0 ≠ j) :=
    Set.disjoint_left.mp
      (seed_slot_disj P (Nat.zero_le _) hj (P.numNodes_pos 0) hu (Or.inl hne)) hb0
  rcases Set.mem_ofPred_eq.mp hb2 with ⟨v, -, hbv⟩ | ⟨j, h2j, hjd, v, -, hbv⟩
  · exact hsd (Nat.one_le_of_lt P.two_le_depth) v.isLt (by decide) hbv
  · exact hsd hjd v.isLt (by omega) hbv

/-- Lift a primary-bank (`useAlt = 0`) `SubtreeBitFrame` at `1 ≤ ℓ₀` into `ModifiesStore` for
`sampleFp h ℓ₀ u₀` on `coreView h w base` (no word-boundedness premise required). -/
theorem subtreeBitFrame_to_coreModifies {w base ℓ₀ : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {mem mem' : ℕ → ℕ}
    (h1 : 1 ≤ ℓ₀) (hbf : SubtreeBitFrame h w base ℓ₀ u₀ 0 mem mem') :
    ModifiesStore (sampleFp h ℓ₀ u₀) (coreView h w base mem) (coreView h w base mem') := by
  let P := canonicalSchedule h
  refine coreModifies_of_readBitsAt h (sampleFp h ℓ₀ u₀) ?_ ?_
  · intro r j hr
    cases r with
    | scratch | clmul | guard => exact Set.mem_univ j
    | _ => exact absurd hr (by decide)
  · intro r j _ _ hj hout
    refine hbf (coreStreamCut h r.toFin.val + j)
      (hj.trans_le (coreStreamCut_le_layoutTotalBits h _)) ?_ ?_
    · by_cases hlt13 : r.toFin.val < 13
      · exact Or.inl (hj.trans_le (coreStreamCut_mono h (show r.toFin.val + 1 ≤ 13 by omega)))
      · by_cases hge18 : 18 ≤ r.toFin.val
        · exact Or.inr ((coreStreamCut_mono h hge18).trans (Nat.le_add_right _ _))
        · exfalso
          cases r with
          | workRadixArr | workRadixTmp | workRadixCnt | items | bucketCnt =>
            exact hout (Set.mem_univ j)
          | _ => exact absurd (And.intro hlt13 hge18) (by decide)
    · intro m hmd v hin
      obtain ⟨hslo, hshi⟩ := seedNodeBitOff_bounds P 0 hmd v.val v.isLt
      rw [ite_eq_left rfl] at hslo hshi
      by_cases hlt4 : r.toFin.val < 4
      · exact Or.inl ((hj.trans_le
          (coreStreamCut_mono h (show r.toFin.val + 1 ≤ 4 by omega))).trans_le hslo)
      · by_cases hge5 : 5 ≤ r.toFin.val
        · exact Or.inr (hshi.trans ((coreStreamCut_mono h hge5).trans (Nat.le_add_right _ _)))
        · have hrs : r = .seeds := CoreRegion.toFin_injective (Fin.ext (show r.toFin.val = 4 by
            omega))
          subst hrs
          by_contra hnot
          refine hout (Set.mem_ofPred_eq.mpr ?_)
          have h1m : 1 ≤ m := h1.trans hin.1
          have hsn : seedNodeBitOff P 0 m v.val =
              seedRegionOffOf P + (∑ i ∈ Finset.range m, levelSeedSliceBits P i) +
                v.val * P.nodeHashSeedBits m := by
            simp only [seedNodeBitOff, seedLevelBaseOff, seedBaseOffOf, ↓reduceIte]
          have hcut : coreStreamCut h CoreRegion.seeds.toFin.val = seedRegionOffOf P := rfl
          rw [hsn, hcut] at hnot
          rcases eq_or_lt_of_le h1m with hm1 | h2m
          · subst hm1
            refine Or.inl ⟨v, hin, ?_⟩
            dsimp only [P] at hnot
            simp only [rootSpanWith, BitSpan.bits, Set.mem_Ico]
            omega
          · refine Or.inr ⟨m, h2m, hmd, v, hin, ?_⟩
            dsimp only [P] at hnot
            simp only [nodeSpanWith, BitSpan.bits, Set.mem_Ico]
            omega

private theorem prePassLeafValBits_mem_payload {ℓ₀ b : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (hb : b ∈ prePassLeafValBits h ℓ₀ u₀.val) :
    let P := canonicalSchedule h
    ∃ v : Fin (P.numNodes P.depth), P.InSubtree ℓ₀ u₀ P.depth v ∧
      (nodeSpanWith h .seeds P.depth v.val .payload).port = .valStore ∧
      b ∈ (nodeSpanWith h .seeds P.depth v.val .payload).bits := by
  intro P
  let stride := leafN P * Spillover.memBits (leafX P) (leafN P)
  let vp := (rootPoolEnv (canonicalTreeLayout h 0 0).fe).valPoolBitOff
  let pv := P.rootValPoolCap * Nat.clog 2 P.valBound
  let baseL := pv + cumPayloadQuotBitsOf P P.depth +
    cumPayloadSlotsOf P P.depth * Nat.clog 2 P.valBound
  let lo := leafSlotsBaseOffOf h + subtreeBase P ℓ₀ u₀.val P.depth * stride
  have hvp_eq : vp + pv = payloadBaseOffOf h := rootPoolVal_add_eq h
  have hls_eq : leafSlotsBaseOffOf h = payloadBaseOffOf h + cumPayloadQuotBitsOf P P.depth +
      cumPayloadSlotsOf P P.depth * Nat.clog 2 P.valBound := rfl
  have hlo_eq : lo = vp + baseL + subtreeBase P ℓ₀ u₀.val P.depth * stride := by
    dsimp only [lo, baseL]
    omega
  obtain ⟨hlo, hhi⟩ : lo - vp ≤ b ∧ b < lo + subtreeCount P ℓ₀ P.depth * stride - vp :=
    Set.mem_Ico.mp hb
  let off := b + vp - lo
  have hoff_eq : off + lo = b + vp := Nat.sub_add_cancel (by omega)
  have hoff_lt : off < subtreeCount P ℓ₀ P.depth * stride := by omega
  rcases Nat.eq_zero_or_pos stride with h0 | hs_pos
  · rw [h0, Nat.mul_zero] at hoff_lt
    exact (Nat.not_lt_zero _ hoff_lt).elim
  · let rel := off / stride
    have hdm : stride * rel + off % stride = off := Nat.div_add_mod off stride
    have hmod_lt : off % stride < stride := Nat.mod_lt off hs_pos
    have hrel : rel < subtreeCount P ℓ₀ P.depth :=
      Nat.div_lt_of_lt_mul (hoff_lt.trans_eq (Nat.mul_comm _ _))
    obtain ⟨hv, hin⟩ := inSubtree_of_rel hℓ₀ u₀ hrel
    have hmul_eq : (subtreeBase P ℓ₀ u₀.val P.depth + rel) * stride =
        subtreeBase P ℓ₀ u₀.val P.depth * stride + stride * rel := by ring
    refine ⟨⟨subtreeBase P ℓ₀ u₀.val P.depth + rel, hv⟩, hin, nodeSpan_payload_port h P.depth _, ?_⟩
    simp only [nodeSpanWith, P, BitSpan.bits, ite_eq_right (Nat.lt_irrefl _), Set.mem_Ico]
    change baseL + (subtreeBase P ℓ₀ u₀.val P.depth + rel) * stride ≤ b ∧
      b < baseL + (subtreeBase P ℓ₀ u₀.val P.depth + rel) * stride + stride
    omega

/-- `sampleFp h 1 u₁` is contained in `rehashLvl1Fp h op u₁` in every mode `op`. -/
theorem sampleFp_subset_rehashLvl1Fp (op : ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (rg : CoreRegion) : (sampleFp h 1 u₁).bits rg ⊆ (rehashLvl1Fp h op u₁).bits rg := by
  cases rg with
  | scratch | clmul | guard | workRadixArr | workRadixTmp | workRadixCnt | items | bucketCnt
  | seeds => exact Set.Subset.rfl
  | _ => exact Set.empty_subset _

/-- Level-`1` `prePassFp h 1 op u₁` is contained in `rehashLvl1Fp h op u₁` for every `op ≠ 0`. -/
theorem prePassFp_subset_rehashLvl1Fp {op : ℕ} (hop : op ≠ 0)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (rg : CoreRegion) :
    (prePassFp h 1 op u₁).bits rg ⊆ (rehashLvl1Fp h op u₁).bits rg := by
  cases rg with
  | scratch | items => exact Set.Subset.rfl
  | path =>
    dsimp only [rehashLvl1Fp]
    intro _ _
    rw [ite_eq_right hop]
    exact Set.mem_univ _
  | wait | rootOverflowSlots | rootPoolDir =>
    dsimp only [prePassFp]
    rw [ite_eq_right (by omega)]
    exact Set.empty_subset _
  | valStore =>
    dsimp only [prePassFp, rehashLvl1Fp]
    rw [ite_eq_right (by omega), Set.empty_union]
    intro b hb
    obtain ⟨v, hin, hport, hbv⟩ := prePassLeafValBits_mem_payload
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u₁ hb
    exact Or.inr (Set.mem_ofPred_eq.mpr
      ⟨(canonicalSchedule h).depth, (canonicalSchedule h).two_le_depth, le_rfl, v, .payload,
        hin, hport, hbv⟩)
  | _ => exact Set.empty_subset _

/-- Level-`1` `rebuildFp h 1 u₁ u₁.val op` is contained in `rehashLvl1Fp h op u₁` in every mode
`op`. -/
theorem rebuildFp_subset_rehashLvl1Fp (op : ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (rg : CoreRegion) : (rebuildFp h 1 u₁ u₁.val op).bits rg ⊆ (rehashLvl1Fp h op u₁).bits rg := by
  intro b hb
  rcases Set.mem_ofPred_eq.mp hb with hw | ⟨hop, hw⟩ | ⟨-, hop, rfl⟩ | ⟨rfl, hpv⟩ |
      ⟨f, hf, hp, hbf⟩ | ⟨j, h2j, hjd, v, f, hin, hf, hp, hbf⟩ | ⟨h2, -⟩
  · rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact Set.mem_univ b
  · rcases hw with rfl | rfl | rfl
    · exact Set.mem_univ b
    all_goals
      dsimp only [rehashLvl1Fp]
      rw [ite_eq_right hop]
      exact Set.mem_univ b
  · dsimp only [rehashLvl1Fp]
    rw [ite_eq_left hop]
    exact Set.mem_univ b
  · exact Or.inl hpv
  · have hrg : rg = .rootMeta := hp.symm.trans (rootSpan_nonseed_port h u₁.val hf)
    subst hrg
    exact Set.mem_ofPred_eq.mpr ⟨f, hp, hbf⟩
  · have h6 : rg = .valStore ∨ rg = .wait ∨ rg = .innerMeta ∨ rg = .sub3 ∨
        rg = .leafSub2 ∨ rg = .leafSpill := by
      rw [← hp]
      cases f with
      | seed => exact (hf rfl).elim
      | wait => exact Or.inr (Or.inl rfl)
      | nodeMeta | sub3Seed | spillHdr | payload =>
        dsimp only [nodeSpanWith]
        split_ifs <;> dsimp only <;> decide
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Set.mem_ofPred_eq.mpr ⟨j, h2j, hjd, v, f, hin, hp, hbf⟩)
    all_goals exact Set.mem_ofPred_eq.mpr ⟨j, h2j, hjd, v, f, hin, hp, hbf⟩
  · omega

/-- `rehashLvl1Fp h op u₁` is contained in `rootSubtreeWriteFp h u₁` in every mode `op`. -/
theorem rehashLvl1Fp_subset_rootSubtreeWriteFp (op : ℕ)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (rg : CoreRegion) :
    (rehashLvl1Fp h op u₁).bits rg ⊆ (rootSubtreeWriteFp h u₁).bits rg := by
  intro b hb
  refine Set.mem_ofPred_eq.mpr ?_
  cases rg with
  | scratch | clmul | guard | path | workRadixArr | workRadixTmp | workRadixCnt
  | items | bucketCnt | rootOverflowCnt | rKeys =>
    refine Or.inl ?_
    simp only [nonRepStreamRegions, Set.mem_ofPred_eq]
    decide
  | rootPoolDir => exact Or.inr (Or.inl rfl)
  | seeds =>
    rcases Set.mem_ofPred_eq.mp hb with ⟨v, ⟨_, ha⟩, hbv⟩ | ⟨j, h2j, hjd, v, hin, hbv⟩
    · rw [(canonicalSchedule h).ancestorAt_refl v] at ha
      subst ha
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨.seed, rfl, hbv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h2j, hjd, v, .seed, hin, rfl, hbv⟩)))
  | rootMeta => exact Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_ofPred_eq.mp hb))))
  | valStore =>
    exact hb.elim (fun hpv => Or.inr (Or.inr (Or.inl ⟨rfl, hpv⟩)))
      (fun hn => Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_ofPred_eq.mp hn)))))
  | wait | innerMeta | sub3 | leafSub2 | leafSpill =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_ofPred_eq.mp hb))))
  | _ => exact (Set.notMem_empty b hb).elim

/-- `prePassFp h ℓ₀ op u₀` (`ℓ₀ ≤ depth`) is contained in `preRebuildFp h ℓ₀ u₀ u₁`. -/
theorem prePassFp_subset_preRebuildFp {ℓ₀ op u₁ : ℕ}
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (rg : CoreRegion) : (prePassFp h ℓ₀ op u₀).bits rg ⊆ (preRebuildFp h ℓ₀ u₀ u₁).bits rg := by
  intro b hb
  refine Set.mem_ofPred_eq.mpr ?_
  cases rg with
  | scratch | path | items | rootOverflowSlots =>
    refine Or.inl ?_
    simp only [nonRepStreamRegions, Set.mem_ofPred_eq]
    decide
  | wait =>
    dsimp only [prePassFp] at hb
    split_ifs at hb with h2
    · obtain ⟨m, h2m, hm, hbm⟩ := Set.mem_ofPred_eq.mp hb
      rcases lt_or_eq_of_le hm with hlt | hmeq
      · exact Or.inr (Or.inr (Or.inl ⟨h2, Or.inr (Or.inr
          ⟨m, h2m, hm.trans hℓ₀, hlt, rfl, hbm⟩)⟩))
      · subst m
        rw [(canonicalSchedule h).ancestorAt_refl u₀] at hbm
        exact Or.inr (Or.inr (Or.inr ⟨ℓ₀, h2m, hℓ₀, u₀, .wait,
          (canonicalSchedule h).inSubtree_refl u₀, rfl, hbm⟩))
    · exact (Set.notMem_empty b hb).elim
  | rootPoolDir =>
    dsimp only [prePassFp] at hb
    split_ifs at hb with h2
    · exact Or.inr (Or.inr (Or.inl ⟨h2.1, Or.inl rfl⟩))
    · exact (Set.notMem_empty b hb).elim
  | valStore =>
    dsimp only [prePassFp] at hb
    rcases hb with hpv | hlf
    · split_ifs at hpv with h2
      · exact Or.inr (Or.inr (Or.inl ⟨h2.1, Or.inr (Or.inl ⟨rfl, hpv⟩)⟩))
      · exact (Set.notMem_empty b hpv).elim
    · obtain ⟨v, hin, hport, hbv⟩ := prePassLeafValBits_mem_payload hℓ₀ u₀ hlf
      exact Or.inr (Or.inr (Or.inr ⟨(canonicalSchedule h).depth,
        (canonicalSchedule h).two_le_depth, le_rfl, v, .payload, hin, hport, hbv⟩))
  | _ => exact (Set.notMem_empty b hb).elim

/-- `sampleFp h ℓ₀ u₀` (`1 ≤ ℓ₀`) is contained in `preRebuildFp h ℓ₀ u₀ u₁` whenever
`ℓ₀ = 1 → u₀.val = u₁`. -/
theorem sampleFp_subset_preRebuildFp {ℓ₀ u₁ : ℕ}
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)) (h1 : 1 ≤ ℓ₀) (hu₁ : ℓ₀ = 1 → u₀.val = u₁)
    (rg : CoreRegion) : (sampleFp h ℓ₀ u₀).bits rg ⊆ (preRebuildFp h ℓ₀ u₀ u₁).bits rg := by
  intro b hb
  refine Set.mem_ofPred_eq.mpr ?_
  cases rg with
  | scratch | clmul | guard | workRadixArr | workRadixTmp | workRadixCnt | items | bucketCnt =>
    refine Or.inl ?_
    simp only [nonRepStreamRegions, Set.mem_ofPred_eq]
    decide
  | seeds =>
    rcases Set.mem_ofPred_eq.mp hb with ⟨v, ⟨hℓ1, ha⟩, hbv⟩ | ⟨j, h2j, hjd, v, hin, hbv⟩
    · have heq : ℓ₀ = 1 := Nat.le_antisymm hℓ1 h1
      subst heq
      rw [(canonicalSchedule h).ancestorAt_refl v] at ha
      rw [ha, hu₁ rfl] at hbv
      exact Or.inr (Or.inl ⟨rfl, rfl, hbv⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨j, h2j, hjd, v, .seed, hin, rfl, hbv⟩))
  | _ => exact (Set.notMem_empty b hb).elim

end Footprints

/-! ## Section 4: Invariant Transport Across Pre-Pass, Sampling, and Rebuild -/

section PureTransport

/-- Derive `SubtreeLoadReady` and root-level ID injectivity on `P.InSubtree ℓ₀ u₀` from sampled
in-subtree seed goodness, off-subtree seed agreement, and positive strict-ancestor goodness. -/
theorem subtreeLoadReady_of_seed_good {P : TreeSchedule} {seeds₀ g : P.SeedAssignment}
    {S : Finset (Fin P.paddedUniv)} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hlvl1 : ℓ₀ = 1 → (seeds₀.activeAt S ℓ₀ hℓ₀ u₀).card ≤ P.nHigh 1)
    (hanc : ∀ (i : ℕ), 1 ≤ i → ∀ (hi : i < ℓ₀),
      P.IsGoodNodeSeed i (seeds₀.seed i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀))
        (seeds₀.primSetAt S i (hi.le.trans hℓ₀) (P.ancestorAt hi.le u₀)))
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g.seed j hj v = seeds₀.seed j hj v)
    (hgood : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j v → P.IsGoodNodeSeed j (g.seed j hj v) (g.primSetAt S j hj v)) :
    SubtreeLoadReady P g S ℓ₀ hℓ₀ u₀ ∧
      ∀ h1 : 1 ≤ ℓ₀, Set.InjOn (g.idAt ℓ₀ h1 hℓ₀) (g.activeAt S ℓ₀ hℓ₀ u₀) := by
  have hinv (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)) (hv : P.InSubtree ℓ₀ u₀ j v) :=
    g.ancestorsGood_invariants_pos S j hj v
      (TreeSchedule.SeedAssignment.ancestorsGood_of_subtree_and_base_ge hj hv
        (fun i hi w => hoff i _ w fun ⟨h0i, _⟩ => Nat.not_le_of_lt hi h0i)
        (fun i _ w hw => hgood i _ w hw) hanc)
  refine ⟨{
    lvl1_le_high := fun h1 => by
      rw [TreeSchedule.SeedAssignment.activeAt_congr_ancestors (s₁ := g) (s₂ := seeds₀) S hℓ₀ u₀
        (fun i hi => hoff i (hi.le.trans hℓ₀) _ fun ⟨h0i, _⟩ => Nat.not_le_of_lt hi h0i)]
      exact hlvl1 h1
    node_bounds := fun j h2 hj v hv => by
      obtain ⟨-, hbds, -⟩ := hinv j hj v hv
      exact hbds h2
    id_inj := fun j h2 hj v hv => by
      obtain ⟨-, -, hinj⟩ := hinv j hj v hv
      exact hinj (hgood j hj v hv) (Nat.one_le_of_lt h2)
  }, fun h1 => ?_⟩
  obtain ⟨-, -, hinj⟩ := hinv ℓ₀ hℓ₀ u₀ (P.inSubtree_refl u₀)
  exact hinj (hgood ℓ₀ hℓ₀ u₀ (P.inSubtree_refl u₀)) h1

/-- Assemble `g.AllGoodSeeds S'` after resampling `P.InSubtree ℓ₀ u₀` when `S'` agrees with `S`
outside `(ℓ₀, u₀)` and all strict ancestors of `u₀` remain good on `S'`. -/
theorem allGoodSeeds_of_subtree_sample {P : TreeSchedule} {seeds₀ g : P.SeedAssignment}
    {S S' : Finset (Fin P.paddedUniv)} {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ ≤ P.depth) (u₀ : Fin (P.numNodes ℓ₀))
    (hpre : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (seeds₀.seed j hj v) (seeds₀.primSetAt S j hj v))
    (hpost : P.nLow 0 ≤ S'.card ∧ S'.card ≤ P.nHigh 0)
    (hdiff : ∀ y, (y ∈ S' ↔ y ∈ S) ∨ seeds₀.nodeAt ℓ₀ hℓ₀ y = u₀)
    (hbelow : ∀ (j : ℕ) (hj : j < ℓ₀),
      P.IsGoodNodeSeed j (seeds₀.seed j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀))
        (seeds₀.primSetAt S' j (hj.le.trans hℓ₀) (P.ancestorAt hj.le u₀)))
    (hoff : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      ¬ P.InSubtree ℓ₀ u₀ j v → g.seed j hj v = seeds₀.seed j hj v)
    (hgood : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.InSubtree ℓ₀ u₀ j v → P.IsGoodNodeSeed j (g.seed j hj v) (g.primSetAt S' j hj v)) :
    g.AllGoodSeeds S' := by
  refine ⟨hpost, fun j hj v => ?_⟩
  by_cases hin : P.InSubtree ℓ₀ u₀ j v
  · exact hgood j hj v hin
  · rw [hoff j hj v hin, TreeSchedule.SeedAssignment.primSetAt_congr_ancestors
      (s₁ := g) (s₂ := seeds₀) S' hj v (fun i hi =>
        hoff i (hi.le.trans hj) _ (P.not_inSubtree_ancestor_of_not_inSubtree hi.le hin))]
    exact isGoodNodeSeed_off_subtree hpre hℓ₀ u₀ hdiff hbelow hj v hin

end PureTransport

section MemTransport

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

private theorem read_of_coreModifies_empty {w base off k : ℕ}
    {F : StoreFootprint CoreRegion} {mem mem' : ℕ → ℕ} (r : CoreRegion)
    (hfit : ∀ a, Fits w (mem a)) (hfit' : ∀ a, Fits w (mem' a))
    (hmod : ModifiesStore F (coreView h w base mem) (coreView h w base mem'))
    (hemp : F.bits r = ∅)
    (hlo : coreStreamCut h r.toFin.val ≤ off)
    (hhi : off + k ≤ coreStreamCut h (r.toFin.val + 1)) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w mem' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off k w mem :=
  pass3Sub_read_fits (s := ⟨mem, 0⟩) (s' := ⟨mem', 0⟩) h r
    ⟨Nat.two_pow_pos w, hfit⟩ ⟨Nat.two_pow_pos w, hfit'⟩ hmod hlo hhi
    fun _ _ hm => Set.notMem_empty _ (hemp ▸ hm)

/-- Build `SampleSubtreeCorePre` (`base = 0`, `useAlt = 0`, `modSet = Set.univ`) from an emitted
pre-pass record list satisfying `EmitPrefixOk`, with payload tags `(code, val >>> valLowBitsOf h)`.
-/
theorem sampleCorePre_of_emitPrefix {w ℓ₀ : ℕ}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    {seeds : (canonicalSchedule h).SeedAssignment} {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {S : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {items : List (EmittedRec (canonicalSchedule h))} {mem : ℕ → ℕ}
    (hsd : SeedsAndDescReady h w 0 seeds mem)
    (hlvl1 : ℓ₀ = 1 →
      (canonicalSchedule h).nLow 1 - 2 * (canonicalSchedule h).delta 1 ≤ items.length ∧
        items.length ≤ (canonicalSchedule h).nHigh 1)
    (hanc : ∀ (i : ℕ), 1 ≤ i → ∀ (hi : i < ℓ₀),
      (canonicalSchedule h).IsGoodNodeSeed i
        (seeds.seed i (hi.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hi.le u₀))
        (seeds.primSetAt S i (hi.le.trans hℓ₀) ((canonicalSchedule h).ancestorAt hi.le u₀)))
    (hnodup : (items.map (·.key)).Nodup)
    (htoFinset : (items.map (·.key)).toFinset = seeds.activeAt S ℓ₀ hℓ₀ u₀)
    (hemit : EmitPrefixOk h w 0 ℓ₀ hℓ₀ seeds u₀ mem items) :
    SampleSubtreeCorePre (h := h)
      { w := w, base := 0, lvl0 := ℓ₀, len := items.length, useAlt := 0, u₀ := u₀, S := S
        origKey := fun k => (items[k.val]'k.isLt).key
        origTags := fun k =>
          ((items[k.val]'k.isLt).code, (items[k.val]'k.isLt).val.val >>> valLowBitsOf h)
        modSet := Set.univ } mem where
  base_eq := rfl
  u_le := hU
  v_le := hV
  lvl0_pos := h1
  lvl0_le := hℓ₀
  lvl1_bounds := hlvl1
  origKey_inj := by
    intro i j hij
    have hlt (k : Fin items.length) : k.val < (items.map (·.key)).length := by
      simpa only [List.length_map] using k.isLt
    exact Fin.ext ((hnodup.getElem_inj_iff (hi := hlt i) (hj := hlt j)).mp
      (by simpa only [List.getElem_map] using hij))
  clmul := hsd.clmulRep
  desc := hsd.descRep
  mod_sub := Set.subset_univ _
  anc_good := by
    intro i h1i hi
    dsimp only [SubtreeLoopCtx.seeds]
    rw [hsd.seeds_eq]
    exact hanc i h1i hi
  img_eq := by
    dsimp only [SubtreeLoopCtx.seeds]
    rw [hsd.seeds_eq, ← htoFinset]
    refine Finset.ext fun x => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨items[k.val]'k.isLt, List.mem_iff_getElem.mpr ⟨k.val, k.isLt, rfl⟩, hk⟩
    · rintro ⟨r, hr, hrx⟩
      obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hr
      exact ⟨⟨i, hi⟩, (congrArg EmittedRec.key hir).trans hrx⟩
  tup_eq := by
    intro k
    have hem := hemit k.val k.isLt
    dsimp only [SubtreeLoopCtx.seeds, Equiv.refl_apply]
    rw [hsd.seeds_eq, hem.tuple_eq]
    exact ⟨rfl, rfl, fun h1lt => dite_eq_left h1lt, congrArg Fin.val hem.node_eq.symm, rfl⟩

/-- Any `CoreRegion` modification leaving `.rootPoolDir` and `.valStore` unresized, `.rootPoolDir`
untouched, and `rootPoolValSpan h` disjoint from `F.bits .valStore` preserves `SharedRootPoolRep`
for arbitrary `2 * numNodes 1`-bucket counts `cnts`. -/
theorem sharedRootPoolRep_of_coreModifies {w : ℕ} {F : StoreFootprint CoreRegion}
    {cnts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {r r' : AddressSpaceStore CoreRegion}
    (hmod : ModifiesStore F r r')
    (hres_d : .rootPoolDir ∉ F.resize) (hres_v : .valStore ∉ F.resize)
    (hdir : ∀ i, i ∉ F.bits .rootPoolDir)
    (hval : Disjoint (rootPoolValSpan h).bits (F.bits .valStore))
    (hpool : SharedRootPoolRep h w cnts vals (r .rootPoolDir) ((rootPoolValSpan h).get r)) :
    SharedRootPoolRep h w cnts vals (r' .rootPoolDir) ((rootPoolValSpan h).get r') := by
  dsimp only [SharedRootPoolRep] at hpool ⊢
  rwa [hmod.toBits_eq (t := .rootPoolDir) hres_d hdir,
    BitSpan.get_eq_of_disjoint (rootPoolValSpan h) hmod hres_v hval]

/-- Any `coreView` modification leaving `rootMeta` and `rootPoolDir` empty preserves
`rootCountsOf`, per-root counts and insertion counters, `rootPoolPot` for every count vector
`counts`, and `rootForestPot` (no word-boundedness premise required). -/
theorem rootMeta_and_pot_of_coreModifies {w base : ℕ} {F : StoreFootprint CoreRegion}
    {mem mem' : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hmod : ModifiesStore F (coreView h w base mem) (coreView h w base mem'))
    (hmeta : F.bits .rootMeta = ∅) (hdir : F.bits .rootPoolDir = ∅) :
    let fe := (canonicalTreeLayout h w base).fe
    rootCountsOf fe mem' = rootCountsOf fe mem ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u) ∧
    (∀ counts, rootPoolPot (rootPoolEnv fe) counts mem' =
      rootPoolPot (rootPoolEnv fe) counts mem) ∧
    rootForestPot fe mem' = rootForestPot fe mem := by
  intro fe
  have hhdr (u : ℕ) (hu : u < fe.numRoots) :=
    rebuild_rootHdr_of_mod h hU hmod hu (fun _ _ hm => Set.notMem_empty _ (hmeta ▸ hm))
  have hrc : rootCountsOf fe mem' = rootCountsOf fe mem :=
    funext fun u => rootCountsOf_apply_congr fun hu => (hhdr u hu).1
  have hpp := (rebuild_dir_of_mod h hU hmod
    (fun _ hm => Set.notMem_empty _ (hdir ▸ hm))).2
  exact ⟨hrc, hhdr, hpp, congrArg₂ (fun a b => 100 * a + 2500 * b)
    ((hpp (rootCountsOf fe mem')).trans
      (congrArg (fun c => rootPoolPot (rootPoolEnv fe) c mem) hrc))
    (Finset.sum_congr rfl fun u hu => (hhdr u (Finset.mem_range.mp hu)).2)⟩

/-- `sampleFp` preserves `DrainedExtPrefix` whenever `ys.length ≤ workMaxSubtreeItems P`. -/
theorem drainedExtPrefix_of_sampleFp {w base ℓ₀ : ℕ}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {st_base : (canonicalSchedule h).TreeState}
    {vals_pre : ℕ → ℕ → ℕ} {mem_base mem mem' : ℕ → ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {valOf : Fin (canonicalSchedule h).paddedUniv → Fin (canonicalSchedule h).valBound}
    {ys : List (Fin (canonicalSchedule h).paddedUniv)}
    (hfit : ∀ a, Fits w (mem a)) (hfit' : ∀ a, Fits w (mem' a))
    (hmod : ModifiesStore (sampleFp h ℓ₀ u₀) (coreView h w base mem) (coreView h w base mem'))
    (hys : ys.length ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hdr : DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem u₀ sl valOf ys) :
    DrainedExtPrefix h w base ℓ₀ hℓ₀ st_base vals_pre mem_base mem' u₀ sl valOf ys :=
  hdr.congr fun _ _ hlo hhi =>
    read_of_coreModifies_empty .rootOverflowSlots hfit hfit' hmod rfl hlo
      (hhi.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hys) _).trans
        (canonical_extTab_end_le_workRKeys h)))

/-- `sampleFp` preserves `AncWaitAt` at every strict ancestor `2 ≤ m < ℓ₀`. -/
theorem ancWaitAt_of_sampleFp {w base ℓ₀ m : ℕ}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth} {seeds : (canonicalSchedule h).SeedAssignment}
    {S_dom D : Finset (Fin (canonicalSchedule h).paddedUniv)}
    {sl : Fin (canonicalSchedule h).paddedUniv → ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {h2m : 2 ≤ m} {hm_lt : m < ℓ₀}
    {mem_in mem mem' : ℕ → ℕ}
    (hfit : ∀ a, Fits w (mem a)) (hfit' : ∀ a, Fits w (mem' a))
    (hmod : ModifiesStore (sampleFp h ℓ₀ u₀) (coreView h w base mem) (coreView h w base mem'))
    (ha : AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem) :
    AncWaitAt h w base ℓ₀ hℓ₀ seeds S_dom sl u₀ m h2m hm_lt D mem_in mem' := by
  obtain ⟨hwl, hwh⟩ := waitSlice_bounds_canonical (canonicalSchedule h) w
    (canonicalTreeLayout h w base).mm.streamBase m h2m (hm_lt.le.trans hℓ₀)
    ((canonicalSchedule h).ancestorAt hm_lt.le u₀)
  exact ha.congr fun _ _ hlo hhi =>
    read_of_coreModifies_empty .wait hfit hfit' hmod rfl (hwl.trans hlo) (hhi.trans hwh)

/-- A primary-bank (`useAlt = 0`) `SubtreeBitFrame` preserves the low `valLowBitsOf h` bits read at
`decodeSlotOff` for every `CanonicalActiveCode` (`1 ≤ ℓ₀ ≤ depth`, no word-boundedness premise
required). -/
theorem decodeSlotOff_lowBits_of_subtreeBitFrame {w base ℓ₀ rootU1 count1 extLen code : ℕ}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1) (hcnt1 : count1 ≤ counts rootU1)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val) ℓ₀ count1 extLen mem)
    (hbf : SubtreeBitFrame h w base ℓ₀ u₀ 0 mem mem')
    (hcode : CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen code) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val) mem' code)
        (valLowBitsOf h) w mem' =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        (decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val) mem code)
        (valLowBitsOf h) w mem := by
  let fb := descFieldBits (canonicalSchedule h)
  have hmod := subtreeBitFrame_to_coreModifies h1 hbf
  have hfbw : fb ≤ w := (canonical_descFieldBits_bounds h hU).2
  have hslot {r : CoreRegion} {b0 m c k : ℕ} (hemp : (sampleFp h ℓ₀ u₀).bits r = ∅)
      (hk : k < m * c) (hlo : coreStreamCut h r.toFin.val ≤ b0)
      (hhi : b0 + m * (c * fb) ≤ coreStreamCut h (r.toFin.val + 1)) :
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase (b0 + k * fb) fb w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase (b0 + k * fb) fb w mem := by
    have hstep : k * fb + fb ≤ m * (c * fb) :=
      (Nat.succ_mul k fb).symm.trans_le
        ((Nat.mul_le_mul_right fb hk).trans_eq (Nat.mul_assoc m c fb))
    exact readBitsAt_eq_of_coreView h r hmod hfbw (hlo.trans (Nat.le_add_right _ _)) (by omega)
      (fun _ _ hm => Set.notMem_empty _ (hemp ▸ hm))
  obtain ⟨hsch, hds⟩ := desc_in_tabs (canonicalSchedule h)
  obtain ⟨hv, hflo, hfhi⟩ := validActiveSlotCode_and_bounds_of_canonical h hU hV hdesc hpool h1 hℓ₀
    hru u₀.isLt hcnt1 hext hcode
  have hdec := (validActiveSlotCode_and_decode_congr
    (dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀.val)
    (fun _ hk => hslot (r := .tabs) rfl hk hsch hds)
    (fun _ hk => hslot (r := .rootOverflowSlots) rfl hk le_rfl
      (canonical_extTab_end_le_workRKeys h))
    (rebuild_dir_of_mod h hU hmod (fun _ => Set.notMem_empty _)).1
    (lt_rootPoolEnv_numRoots (fe := (canonicalTreeLayout h w base).fe) hru) hv).2
  rw [hdec]
  have h18 : workRootPrefOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h) :=
    coreStreamCut_mono h (by decide : 18 ≤ 23)
  have h5 : altSeedRegionOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h) :=
    coreStreamCut_mono h (by decide : 5 ≤ 23)
  refine readBitsAt_congr_single_bits (valLowBitsOf_le_w h hV) fun j hj =>
    hbf _ (by omega) (Or.inr (by omega)) fun m hmd v _ => Or.inr ?_
  have hshi := (seedNodeBitOff_bounds (canonicalSchedule h) 0 hmd v.val v.isLt).2
  rw [ite_eq_left rfl] at hshi
  omega

end MemTransport

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

private example :
    let L := thresholdLogN 1 2
    let w := 2 * L + 1
    let U := 2 ^ w - 1
    let n := 2 ^ L
    Fits w U ∧ ¬ Fits w (U + n) ∧
    ∀ V, 1 ≤ V → ∃ h : ValidRegime U V n n 1 1 2 1,
      let P := canonicalSchedule h
      let hcr := canonicalSchedule_concentrationReady h
      let u₁ : Fin (P.numNodes 1) := ⟨0, P.numNodes_pos 1⟩
      let s₀ := extractAllSeeds P 0 0 P.cap w (fun _ => 0)
      (∑' g, subtreeSeedPMF P hcr ∅ 1 u₁ s₀ g) = 1 ∧
      (∑' g, subtreeSeedPMF P hcr ∅ (P.depth + 2) ⟨0, P.numNodes_pos _⟩ s₀ g) = 1 ∧
      routerRoundCostBound P 0 P.cap ≤ maxLevelStepCost 1 2 ∧
      (P.depth + 1) ^ 2 ≤ P.nFloor 1 ∧
      P.rootSlabSize ≤ P.nFloor 1 ∧
      93 + prePassLvl1Cost P 1 0 ≤ 1565 * (maxLevelStepCost 1 2 + 1) * P.nFloor 1 ^ 2 ∧
      (rehashLvl1Fp h 0 u₁).bits .path = ∅ ∧
      (rehashLvl1Fp h 1 u₁).bits .altSeeds = ∅ ∧
      (rehashLvl1Fp h 1 u₁).bits .bridgeSeed = ∅ ∧
      (rehashLvl1Fp h 1 u₁).bits .rootPref = ∅ ∧
      (rehashLvl1Fp h 1 u₁).bits .rootOverflowSlots = ∅ ∧
      (rehashLvl1Fp h 3 u₁).bits .rootPoolDir = ∅ ∧
      Disjoint (topSeedSpan P).bits ((rehashLvl1Fp h 0 u₁).bits .seeds) := by
  intro L w U n
  have h4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 2
  have hlt : 2 ^ (2 * L) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
  have hn1 : 1 ≤ n := Nat.two_pow_pos L
  refine ⟨Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos,
    Nat.not_lt_of_ge (by omega), fun V hV => ?_⟩
  have hreg : ValidRegime U V n n 1 1 2 1 :=
    ⟨le_rfl, le_rfl, le_rfl, hV, (thresholdN_eq 1 2).le,
      by
        dsimp only [n]
        rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L (1 + 1)]
        change 2 ^ (2 * L) ≤ U
        omega,
      by
        dsimp only [n]
        rw [pow_one, ← Nat.pow_mul]
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)),
      hn1, le_rfl,
      by
        dsimp only [n]
        rw [Nat.log_pow Nat.one_lt_two]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule hreg
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have hr0 : routerRoundCostBound P 0 P.cap ≤ maxLevelStepCost 1 2 :=
    ((Nat.le_add_right _ _).trans (edgeCost_le_maxEdgeCost P h0d)).trans
      (maxEdgeCost_le_maxLevelStepCost hreg)
  refine ⟨hreg, PMF.tsum_coe _, PMF.tsum_coe _, hr0, depth_succ_sq_le_nFloor hreg 1,
    rootSlabSize_le_nFloor_one hreg, prePassLvl1Cost_le hreg 1 (Nat.zero_le _),
    ?_, rfl, rfl, rfl, rfl, ?_,
    sampleFp_disjoint_topSeedSpan ⟨0, P.numNodes_pos 1⟩⟩
  · dsimp only [rehashLvl1Fp]
    rw [ite_eq_left rfl]
  · dsimp only [rehashLvl1Fp]
    rw [ite_eq_right (by omega)]

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1),
      let w := 2 * L + 1
      let P := canonicalSchedule h
      let u₃ : Fin (P.numNodes 3) := ⟨0, P.numNodes_pos 3⟩
      Fits w (2 ^ (2 * L)) ∧
      (∑ j ∈ Finset.Icc 3 P.depth, subtreeCount P 3 j * subtreeNodeCost P j) ≤
        3 * (maxLevelStepCost 1 1 + 1) * P.depth * P.nFloor 3 ∧
      93 + prePassGe2Cost P 3 2 1044 200 ≤
        4082 * (maxLevelStepCost 1 1 + 1) * P.nFloor 3 ^ 2 ∧
      rebuildGe2ForestAmortCost P 3 0 0 ≤
        16531 * (maxLevelStepCost 1 1 + 1) * P.nFloor 3 ^ 2 ∧
      ModifiesStore (sampleFp h 3 u₃) (coreView h w 0 (fun _ => 0))
        (coreView h w 0 (fun _ => 0)) := by
  obtain ⟨L, h, _, hd4, -, -, -, -, -⟩ := exists_canonical_desc_witness
  have h3d : 3 ≤ (canonicalSchedule h).depth := by omega
  exact ⟨L, h, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _),
    sampleSubtreeCost_le h (by decide),
    prePassGe2Cost_le h 2 h3d,
    rebuildGe2AmortCost_le h h3d (Nat.zero_le _) (Nat.zero_le _),
    subtreeBitFrame_to_coreModifies (by decide) (fun _ _ _ _ => rfl)⟩

private example :
    let x : Cslib.WordRAM.AddressSpace.Data CorePort 0 :=
      ⟨Fin.elim0, fun _ => Cslib.WordRAM.AddressSpace.ofMem 1 0 (fun _ => 0)⟩
    let pk : CorePort → ℕ := fun t => (x.addressSpaces t).frontier
    ∃ (μ : PMF (Cslib.WordRAM.AddressSpace.Data CorePort 0)) (T : ℝ≥0∞),
      CodeExecDist (σ := coreSig) (B := .exact) 1 (.seq .skip .skip) x pk T μ ∧
      T + ∑' z, μ z * ((1 : ℕ) : ℝ≥0∞) ≤ ((3 : ℕ) : ℝ≥0∞) + 0 := by
  intro x pk
  obtain ⟨y, _, hy, -, hpk, heq⟩ := codeExecPeak_fixed_eq (σ := coreSig) (B := .exact)
    (fun t => by cases t <;> exact ⟨rfl, rfl⟩)
    (CodeExecPeak.skip (w := 1) (x := x) (post := fun z _ => z = x) rfl)
  subst y
  have hd : CodeExecDist (σ := coreSig) (B := .exact) 1 .skip x pk (0 : ℕ) (PMF.pure x) :=
    .of_codeExecPeak (heq.mono (fun _ _ ⟨hz, hp⟩ =>
      ⟨hz, fun t => ((congrFun hp t).trans (hpk t)).le⟩) le_rfl)
  obtain ⟨hseq, hpot⟩ := CodeExecDist.seq_potential (c₂ := .skip)
    (μ₂ := fun _ => PMF.pure x) (T₂ := fun _ => ((0 : ℕ) : ℝ≥0∞))
    (Φ₁ := fun _ => ((3 : ℕ) : ℝ≥0∞)) (Φ₂ := fun _ => ((1 : ℕ) : ℝ≥0∞))
    (R₁ := ((3 : ℕ) : ℝ≥0∞)) (B₂ := 0)
    hd (fun u hu => by
      rw [(PMF.mem_support_pure_iff x u).mp hu]
      exact hd)
    (by simp only [Nat.cast_zero, zero_add, Cslib.Probability.PMF.tsum_pure_mul, le_rfl])
    (fun _ _ => by
      simp only [Nat.cast_zero, zero_add, add_zero, Cslib.Probability.PMF.tsum_pure_mul]
      exact Nat.cast_le.mpr (by decide : 1 ≤ 3))
  exact ⟨_, _, hseq, hpot⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash

end
