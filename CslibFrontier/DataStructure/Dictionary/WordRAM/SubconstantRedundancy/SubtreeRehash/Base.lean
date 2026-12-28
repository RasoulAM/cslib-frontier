/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PathCheck.InsertWalk
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.RebuildFrame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecBranch
import CslibFrontier.Computability.WordRAM.AddressSpace.CodeMacro.Structured
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ExecLoop
import Mathlib.Tactic.Ring

/-!
# Subtree Rehash Seed Law, Cost Bounds, Footprints, and Transport (`SubtreeRehash.Base`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the shared probability distribution, capacity-independent
per-edge hash-evaluation bound, sampling and level-`1` initialization rebuild cost bounds,
`CoreRegion` write footprints, and invariant-transport lemmas supporting subtree-rehash
composition on `coreSig`:

1. **Subtree-seed distribution (`§1`)**: packages `SubtreeSample.subtreeSeedDensity` as the
   non-exposed `PMF` `subtreeSeedPMF` for every `lvl0 : ℕ` (with interface lemma
   `subtreeSeedPMF_apply`), matching `foldStepPMF` of `subtreeRowStepLaw` for
   `lvl0 ≤ P.depth + 1` and collapsing to `PMF.pure seeds₀` when `P.depth + 1 < lvl0`.
2. **Hash-evaluation and component cost bounds (`§2`)**: defines the computable,
   `(q_min, p_max)`-only constant `maxLevelStepCost`, proves `maxEdgeCost P ≤ maxLevelStepCost
   q_min p_max` (covering every edge `0 ≤ j < P.depth`, including `j = 0`), and bounds
   subtree-sampling (`sampleSubtreeCost_le`) and level-`1` `opMode = 0` rebuild
   (`rebuildLvl1InitCost_le`) costs in terms of `maxLevelStepCost q_min p_max + 1`, `P.depth`,
   and `P.nFloor ℓ₀`.
3. **Footprints (`§3`)**: defines the non-resizing `27`-region footprints `sampleFp` (for
   `SubtreeBitFrame` at `useAlt = 0`) and `rehashLvl1Fp` (keeping `hdr`, `tabs`, `altSeeds`,
   `tmpHdr`, `rootPref`, `bridgeSeed`, and `rootOverflowSlots` empty in every mode, plus `path`,
   `rootOverflowCnt`, and `rKeys` at `op = 0`, and `rootPoolDir` when `2 < op`), proves
   disjointness from `topSeedSpan`, lifts `SubtreeBitFrame` to `ModifiesStore`, and proves
   inclusions into `rehashLvl1Fp` and `rootSubtreeWriteFp`.
4. **Invariant transport (`§4`)**: derives `SubtreeLoadReady` (with root-level ID injectivity)
   from sampled seed goodness, and transports `SharedRootPoolRep` and root-header counts and
   potentials (including `rootForestPot`) across `ModifiesStore` (reusing
   `SubtreeRebuild.RebuildFrame` for root headers and root-pool directory/potential).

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
* `sampleSubtreeCost_le`, `rebuildLvl1InitCost_le`: linear-in-`depth * nFloor ℓ₀` sampling and
  level-`1` `opMode = 0` rebuild bounds.
* `subtreeBitFrame_to_coreModifies`, `sampleFp_subset_rehashLvl1Fp`,
  `rebuildFp_subset_rehashLvl1Fp`, `rehashLvl1Fp_subset_rootSubtreeWriteFp`: `SubtreeBitFrame`
  lifting and inclusions into `rehashLvl1Fp` and `rootSubtreeWriteFp`.
* `subtreeLoadReady_of_seed_good`, `sharedRootPoolRep_of_coreModifies`,
  `rootMeta_and_pot_of_coreModifies`: invariant-transport lemmas between subtree seed sampling and
  subtree rebuild.

## Implementation notes

* Outside `P.validPrimBounds`, `subtreeSeedPMF` inherits `subtreeSeedDensity`'s fallback to
  `pure default` inside `P.queryGoodOrArb`; for `P.depth + 1 < lvl0`, it equals `PMF.pure seeds₀`.
* Section 5 contains closed `private example` witnesses at `thresholdLogN 1 2` (without unfolding
  `thresholdLogN`) and for `CodeExecDist.seq_potential` and `codeExecPeak_fixed_eq` on `coreSig`.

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
open ClmulTabProg DfsCoordSpec Layout
open Ops PathCheck RootPool RootStorage
open SubtreeRebuild SubtreeSample SubtreeSpace TrinomialEvalProg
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
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    idCompressorCostBound (canonicalSchedule h) ℓ (canonicalSchedule h).cap ≤
      maxIdCompCost p_max :=
  trinomialEvalCost_mono
    (effHalfLimbs_trinomialStep_le h (idCompRightUniv_le_paddedUniv (canonicalSchedule h) h1 hℓ)
      (canonical_idBits_le_mul_log h hℓ)) le_rfl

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
    (idCompressorCostBound_le_maxIdCompCost h (Nat.succ_pos j) hjd)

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
      (idCompressorCostBound_le_maxIdCompCost h h1 hj) hrt).trans_eq (Nat.add_comm _ _)) 1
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

private theorem rebuildBaseCost_le
    (h : ValidRegime U V n R p_min q_min p_max q_max) {ℓ₀ len : ℕ}
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hlen : len ≤ 2 * (canonicalSchedule h).nFloor ℓ₀) :
    let P := canonicalSchedule h
    rebuildBaseCost P ℓ₀ len ≤
      3114 * (maxLevelStepCost q_min p_max + 1) * P.depth * P.nFloor ℓ₀ := by
  intro P
  let M := maxEdgeCost P
  set nf := P.nFloor ℓ₀
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnf_pos : 1 ≤ nf := P.nFloor_pos ℓ₀ hℓ₀
  have hsc (j : ℕ) (h0j : ℓ₀ ≤ j) (hjd : j ≤ P.depth) : subtreeCount P ℓ₀ j ≤ nf :=
    (Nat.le_mul_of_pos_right _ (P.nFloor_pos j hjd)).trans (subtreeCount_mul_nFloor_le P h0j hjd)
  have hS : (∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j) ≤ P.depth * nf := by
    have hc : (Finset.Icc ℓ₀ P.depth).card ≤ P.depth := by
      rw [Nat.card_Icc]
      omega
    exact le_trans (Finset.sum_le_card_nsmul _ _ nf fun j hj =>
      subtreeCount_mul_nFloor_le P (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      (Nat.mul_le_mul_right _ hc)
  have hE : (∑ j ∈ Finset.Icc (max 2 ℓ₀) P.depth, pass1EdgeCost P j) ≤ P.depth * M := by
    have hc : (Finset.Icc (max 2 ℓ₀) P.depth).card ≤ P.depth := by
      rw [Nat.card_Icc]
      omega
    refine le_trans (Finset.sum_le_card_nsmul _ _ M fun j hj => ?_) (Nat.mul_le_mul_right _ hc)
    obtain ⟨hmj, hjd⟩ := Finset.mem_Icc.mp hj
    exact pass1EdgeCost_le_maxEdgeCost P (by omega) hjd
  have hI : pass3InitSubCost P ℓ₀ ≤ 202 * (P.depth * nf) := by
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
    calc 96 + 58 * subtreeCount P ℓ₀ P.depth + _
        ≤ 202 * nf + (P.depth - 1) * (202 * nf) := Nat.add_le_add (by omega) hsum
      _ = (P.depth - 1 + 1) * (202 * nf) := by ring
      _ = 202 * (P.depth * nf) := by
          rw [Nat.sub_add_cancel h1d]
          ring
  have hM_le : M ≤ maxLevelStepCost q_min p_max := maxEdgeCost_le_maxLevelStepCost h
  dsimp only [rebuildBaseCost, rebuildPass1Cost]
  calc _ ≤ 2912 * (P.depth * nf) + 2 * nf * (P.depth * M) + 202 * (P.depth * nf) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hS) (Nat.mul_le_mul hlen hE)) hI
    _ = (3114 + 2 * M) * (P.depth * nf) := by ring
    _ ≤ 3114 * (maxLevelStepCost q_min p_max + 1) * (P.depth * nf) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 3114 * (maxLevelStepCost q_min p_max + 1) * P.depth * nf := by ring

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
  have hB : rebuildBaseCost P 1 len ≤ 3114 * (K * P.depth * nf) :=
    (rebuildBaseCost_le h le_rfl h1d hlen).trans_eq (by ring)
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

/-- `sampleFp h 1 u₁` is contained in `rehashLvl1Fp h op u₁` in every mode `op`. -/
theorem sampleFp_subset_rehashLvl1Fp (op : ℕ) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (rg : CoreRegion) : (sampleFp h 1 u₁).bits rg ⊆ (rehashLvl1Fp h op u₁).bits rg := by
  cases rg with
  | scratch | clmul | guard | workRadixArr | workRadixTmp | workRadixCnt | items | bucketCnt
  | seeds => exact Set.Subset.rfl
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

end Footprints

/-! ## Section 4: Invariant Transport Across Sampling and Rebuild -/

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

end PureTransport

section MemTransport

variable {U V n R p_min q_min p_max q_max : ℕ}
  {h : ValidRegime U V n R p_min q_min p_max q_max}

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
  refine ⟨hreg, PMF.tsum_coe _, PMF.tsum_coe _, hr0,
    ?_, rfl, rfl, rfl, rfl, ?_,
    sampleFp_disjoint_topSeedSpan ⟨0, P.numNodes_pos 1⟩⟩
  · dsimp only [rehashLvl1Fp]
    rw [ite_eq_left rfl]
  · dsimp only [rehashLvl1Fp]
    rw [ite_eq_right (by omega)]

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
