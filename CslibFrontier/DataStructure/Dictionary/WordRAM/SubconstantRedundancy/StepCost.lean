/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Canonical
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
import Mathlib.Tactic.Ring

/-!
# Per-Edge and Capacity-Independent Level Step Cost Bounds (`StepCost`)

Original formalization infrastructure ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5). Extracts the pure schedule edge-cost peak and the capacity-independent
`(q_min, p_max)` upper bound without pulling in layout sizing, `Ops.Ready`, or
rehash/walk modules:

1. **`PathCheck` edge-cost peak**: `PathCheck.maxEdgeCost P` and `PathCheck.edgeCost_le_maxEdgeCost`
   bounding `routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap` across
   `0 ≤ j < P.depth`.
2. **`SubtreeRehash` capacity-independent step bound**: defines the computable, non-exposed
   `(q_min, p_max)`-only bound `SubtreeRehash.maxLevelStepCost q_min p_max`, proves the
   schedule-general edge-cost bound `SubtreeRehash.maxEdgeCost_le_maxLevelStepCost_of`, and exposes
   `SubtreeRehash.idCompressorCostBound_le_maxLevelStepCost_of` for `ℓ ≤ P.depth`.

## Main definitions

* `PathCheck.maxEdgeCost`: peak single-edge `routerRoundCostBound + idCompressorCostBound` across
  `0 ≤ j < P.depth`.
* `SubtreeRehash.maxLevelStepCost`: computable, non-exposed `(q_min, p_max)`-only upper bound on a
  single router round plus ID-compressor evaluation.

## Main results

* `PathCheck.edgeCost_le_maxEdgeCost`: per-edge bound against `PathCheck.maxEdgeCost P`.
* `SubtreeRehash.maxEdgeCost_le_maxLevelStepCost_of`: schedule-general bound
  `PathCheck.maxEdgeCost P ≤ maxLevelStepCost q_min p_max`.
* `SubtreeRehash.idCompressorCostBound_le_maxLevelStepCost_of`: per-level ID-compressor cost bound
  `idCompressorCostBound P ℓ P.cap ≤ maxLevelStepCost q_min p_max` for `ℓ ≤ P.depth`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.Probability (trinomialDeg_le_three_mul trinomialStep)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open ClmulTabProg DfsCoordSpec TrinomialEvalProg

namespace PathCheck

/-- Peak single-edge routing plus ID-compression memory-cost bound across `0 ≤ j < P.depth`. -/
@[expose] def maxEdgeCost (P : TreeSchedule) : ℕ :=
  (Finset.range P.depth).sup fun j =>
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap

/-- Every edge `j < P.depth` has routing plus ID-compression cost at most `maxEdgeCost P`. -/
theorem edgeCost_le_maxEdgeCost (P : TreeSchedule) {j : ℕ} (hj : j < P.depth) :
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap ≤ maxEdgeCost P :=
  Finset.le_sup (f := fun j =>
    routerRoundCostBound P j P.cap + idCompressorCostBound P (j + 1) P.cap)
    (Finset.mem_range.mpr hj)

end PathCheck

namespace SubtreeRehash

private def maxIdCompCost (p_max : ℕ) : ℕ :=
  trinomialEvalCost (54 * (p_max + 2)) 2

private def maxRouterCost (q_min p_max : ℕ) : ℕ :=
  let ε := routerEpsInv p_max
  let α := routerAlphaInv q_min
  let c := FeistelPerm.childRouterChars ε
  max ((2 * c + 2) * (2 * FeistelPerm.childRouterRep ε α * c))
    (trinomialEvalCost (54 * (p_max + 2)) (smallRouterMaxDegree ε α))

/-- Computable, capacity-independent memory-cost upper bound (depending solely on `q_min` and
`p_max`) on a single child-router round plus a single ID-compressor evaluation. -/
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

private theorem effHalfLimbs_trinomialStep_le_of
    {P : TreeSchedule} {p_max T s : ℕ}
    (hpad : P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap))
    (hT : T ≤ P.paddedUniv) (hs : s ≤ 4 * (p_max + 2) * Nat.log 2 P.cap) :
    effHalfLimbs P.cap (trinomialStep T s) ≤ 54 * (p_max + 2) := by
  set L := Nat.log 2 P.cap
  set t := trinomialStep T s
  have hn2 : 2 ≤ P.cap := P.two_le_cap
  have hL1 : 1 ≤ L :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by simpa only [pow_one] using hn2)
  by_cases ht : t ≤ clmulChunkExp P.cap
  · dsimp only [effHalfLimbs, effLimbExp]
    rw [Nat.min_eq_right ht, Nat.sub_self, Nat.pow_zero]
    omega
  · have hce : clmulChunkExp P.cap ≤ t := Nat.le_of_not_ge ht
    have hK_pos : 1 ≤ 2 * (p_max + 2) * L :=
      Nat.mul_pos (by omega) hL1
    have hclog : Nat.clog 2 (max T 2) ≤ 2 * (p_max + 2) * L :=
      Nat.clog_le_of_le_pow (max_le (hT.trans hpad)
        (Nat.le_self_pow (by omega) 2))
    have h24 : 2 * (p_max + 2) * L ≤ 4 * (p_max + 2) * L :=
      Nat.mul_le_mul_right L (by omega)
    have hmax : max (Nat.clog 2 (max T 2)) (max s 1) ≤ 4 * (p_max + 2) * L :=
      max_le (hclog.trans h24) (max_le hs (by omega))
    have h3t_le : 2 * 3 ^ t ≤ 3 * (4 * (p_max + 2) * L) :=
      (trinomialDeg_le_three_mul T s).trans (Nat.mul_le_mul_left 3 hmax)
    have h12 : 3 * (4 * (p_max + 2) * L) = 2 * (6 * (p_max + 2) * L) := by ring
    have h3t : 3 ^ t ≤ 6 * (p_max + 2) * L := by omega
    have hdiv_lt : L / 3 < clmulChunkBits P.cap * 3 := by
      have hlt :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 3) (max 1 (Nat.log 2 (max P.cap 2) / 3))
      change max 1 (Nat.log 2 (max P.cap 2) / 3) < 3 ^ (clmulChunkExp P.cap + 1) at hlt
      rw [max_eq_left hn2, show Nat.log 2 P.cap = L from rfl, Nat.pow_succ] at hlt
      exact (le_max_right 1 (L / 3)).trans_lt hlt
    have hL9 : L ≤ 9 * clmulChunkBits P.cap := by omega
    have heff : effChunkBits P.cap t = clmulChunkBits P.cap := by
      dsimp only [effChunkBits, effLimbExp, clmulChunkBits]
      rw [Nat.min_eq_left hce]
    refine Nat.le_of_mul_le_mul_right ?_ (clmulChunkBits_pos P.cap)
    calc effHalfLimbs P.cap t * clmulChunkBits P.cap
        = 3 ^ t := by rw [← heff, effHalfLimbs_mul_effChunkBits]
      _ ≤ 6 * (p_max + 2) * L := h3t
      _ ≤ 6 * (p_max + 2) * (9 * clmulChunkBits P.cap) := Nat.mul_le_mul_left _ hL9
      _ = 54 * (p_max + 2) * clmulChunkBits P.cap := by ring

private theorem idCompressorCostBound_le_maxIdCompCost_of
    {P : TreeSchedule} {p_max ℓ : ℕ}
    (hpad : P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap))
    (hℓ : ℓ ≤ P.depth) (hidB : P.idBits ℓ ≤ 4 * (p_max + 2) * Nat.log 2 P.cap) :
    idCompressorCostBound P ℓ P.cap ≤ maxIdCompCost p_max :=
  trinomialEvalCost_mono
    (effHalfLimbs_trinomialStep_le_of hpad (P.idCompRightUniv_le_paddedUniv hℓ) hidB) le_rfl

private theorem routerRoundCostBound_le_maxRouterCost_of
    {P : TreeSchedule} {q_min p_max ℓ : ℕ}
    (hcr : P.ConcentrationReady)
    (hpad : P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap))
    (heps : P.epsInv = routerEpsInv p_max)
    (halpha : P.alphaInv = routerAlphaInv q_min)
    (hℓ : ℓ < P.depth) :
    routerRoundCostBound P ℓ P.cap ≤ maxRouterCost q_min p_max := by
  dsimp only [routerRoundCostBound, maxRouterCost]
  by_cases hdt : P.usesDoubleTabRouter ℓ
  · rw [ite_eq_left hdt, heps, halpha]
    exact le_max_left _ _
  · rw [ite_eq_right hdt]
    refine (trinomialEvalCost_mono ?_ ?_).trans (le_max_right _ _)
    · have hB : 2 ^ P.branchBits ℓ ≤ P.numNodes (ℓ + 1) := by
        rw [P.numNodes_succ ℓ]
        exact Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)
      have hn2 : 2 ≤ P.cap := P.two_le_cap
      have hbb : P.branchBits ℓ ≤ Nat.log 2 P.cap :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (hB.trans (P.numNodes_le_cap hℓ))
      exact effHalfLimbs_trinomialStep_le_of hpad (P.routerRightUniv_le_paddedUniv hℓ.le)
        (hbb.trans (Nat.le_mul_of_pos_left _ (by omega)))
    · have hd := P.smallRouterDegree_le hcr hℓ hdt
      rwa [heps, halpha] at hd

/-- For any `ConcentrationReady` schedule `P` with padded universe at most
`2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap)` and canonical router parameters `routerEpsInv p_max` and
`routerAlphaInv q_min`, `PathCheck.maxEdgeCost P` is bounded by `maxLevelStepCost q_min p_max`. -/
theorem maxEdgeCost_le_maxLevelStepCost_of
    {P : TreeSchedule} {q_min p_max : ℕ}
    (hcr : P.ConcentrationReady)
    (hpad : P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap))
    (heps : P.epsInv = routerEpsInv p_max)
    (halpha : P.alphaInv = routerAlphaInv q_min) :
    PathCheck.maxEdgeCost P ≤ maxLevelStepCost q_min p_max := by
  dsimp only [PathCheck.maxEdgeCost, maxLevelStepCost]
  refine Finset.sup_le fun j hj => ?_
  have hjd : j < P.depth := Finset.mem_range.mp hj
  have hpow : 2 ^ P.idBits (j + 1) ≤ P.paddedUniv :=
    (Nat.le_mul_of_pos_left _ (P.numNodes_pos (j + 1))).trans
      ((Nat.le_mul_of_pos_right _ (P.quotUniv_pos (j + 1))).trans_eq
        (P.numNodes_mul_idUniv_mul_quotUniv (Nat.succ_pos j) hjd))
  have hid : P.idBits (j + 1) ≤ 4 * (p_max + 2) * Nat.log 2 P.cap :=
    ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (hpow.trans hpad)).trans
      (Nat.mul_le_mul_right _ (by omega))
  exact Nat.add_le_add
    (routerRoundCostBound_le_maxRouterCost_of hcr hpad heps halpha hjd)
    (idCompressorCostBound_le_maxIdCompCost_of hpad hjd hid)

/-- For any `P : TreeSchedule` with `P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap)` and
`P.idBits ℓ ≤ 4 * (p_max + 2) * Nat.log 2 P.cap` at `ℓ ≤ P.depth` (including `ℓ = 0`, where
`TreeSchedule` does not constrain `idBits 0`), `idCompressorCostBound P ℓ P.cap` is bounded by
`maxLevelStepCost q_min p_max`. -/
theorem idCompressorCostBound_le_maxLevelStepCost_of
    {P : TreeSchedule} {q_min p_max ℓ : ℕ}
    (hpad : P.paddedUniv ≤ 2 ^ (2 * (p_max + 2) * Nat.log 2 P.cap))
    (hℓ : ℓ ≤ P.depth) (hidB : P.idBits ℓ ≤ 4 * (p_max + 2) * Nat.log 2 P.cap) :
    idCompressorCostBound P ℓ P.cap ≤ maxLevelStepCost q_min p_max :=
  (idCompressorCostBound_le_maxIdCompCost_of hpad hℓ hidB).trans (Nat.le_add_left _ _)

end SubtreeRehash

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
