/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BinaryTreeCover
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Probability.Gaussian.InnerProductTail
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram
import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-tree mechanisms for thresholds, range queries, and continual counting

The dyadic binary-tree mechanism releases prefix sums (equivalently, threshold queries / empirical
CDFs), interval range queries, and continual-observation running counts over a discrete ordered
domain `Fin (2 ^ h)` (or any finite domain `Fin d` embedded via `d ≤ 2 ^ h`) by adding independent
noise to every node of the complete binary tree of height `h`.

Each leaf `u : Fin (2 ^ h)` belongs to exactly `h + 1` nodes of `CompleteBinaryTree.Node h`—one
per level `0 ≤ l ≤ h`, with block index `u / 2 ^ l` (`Node.coversLeaf_iff_eq_ancestor` in
`CslibFrontier.Foundations.Combinatorics.BinaryTreeCover`). Conversely, every prefix
`{u : Fin (2 ^ h) | u < m}` (`m ≤ 2 ^ h`) partitions into at most `max 1 h` (and at most `h` when
`0 < h` or `m < 2 ^ h`) disjoint dyadic blocks determined by the `1`-bits of `m`
(`Node.inPrefix`, `sum_dyadicNodeSum_inPrefix`, `Node.card_inPrefix_le`).

Consequently, across the vector of all dyadic node sums `dyadicNodeSum`:
* Under add/remove `HistogramAdjacent` (and event-level `HammingAdjacent` on binary streams
  `Fin (2 ^ h) → Bool`), both the `ℓ₁` sensitivity and the squared `ℓ₂` sensitivity are at most
  `h + 1` (`sum_abs_dyadicNodeSum_le_of_histogramAdjacent`,
  `sum_sq_dyadicNodeSum_le_of_histogramAdjacent`).
* Under row-replacement `HammingAdjacent` on fixed-size datasets `ι → Fin (2 ^ h)`, the root node
  sum is identically `|ι|` (sensitivity `0`), so both the `ℓ₁` sensitivity and the squared `ℓ₂`
  sensitivity are at most `2 * h` (`sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent`,
  `sum_sq_dyadicNodeSum_rowCount_le_of_hammingAdjacent`).

Pairing this decomposition with independent `discreteLaplace` or `discreteGaussian` node noise
(`binaryTreeNoise`) yields:
1. **Pure `(ε, 0)`-DP binary-tree mechanism** (`discreteLaplaceBinaryTreeHistogram`,
   `discreteLaplaceBinaryTreeThresholds`, `discreteLaplaceContinualCount`): `(ε, 0)`-DP under
   `HistogramAdjacent` and event-level stream `HammingAdjacent` (all `h : ℕ`), and under
   row-replacement `HammingAdjacent` (`0 < h`), with non-asymptotic Bernstein accuracy bounds
   (`piFintype_discreteLaplace_abs_sum_gt_le`). For `0 < h`, `ε > 0`, `β > 0`, and
   `L = log (2 * 2 ^ h / β)`, all `2 ^ h` normalized threshold queries on a nonempty dataset of
   size `n = |ι|` are answered simultaneously within `(2 * h / (ε * n)) * (√(8 * h * L) + 4 * L)`
   (`O(h * (h + log (1 / β)) / (ε * n))`) except with probability at most `β`, and all `(2 ^ h)²`
   range queries simultaneously within twice that error without an extra union-bound factor.
2. **`ρ`-zCDP discrete-Gaussian binary-tree mechanism** (`discreteGaussianBinaryTreeHistogram`,
   `discreteGaussianBinaryTreeThresholds`, `discreteGaussianContinualCount`): `ρ`-zCDP (reusing
   `zeroConcentratedDP_piFintype_discreteGaussian_isotropic`), sub-Gaussian pointwise and
   simultaneous accuracy bounds (`O(h * √(log (2 ^ h / β)) / (√ρ * n))` for batch thresholds,
   `O(√(max 1 h * (h + 1) * log (2 / β) / ρ))` pointwise and
   `O(√(max 1 h * (h + 1) * log (2 ^ h / β) / ρ))` simultaneously for continual counting), plus
   calibrated approximate `(ε, δ)`-DP (`0 < δ ≤ 1`) via
   `ZeroConcentratedDP.differentiallyPrivate_of_zcdpBudgetOfApproxDP`.
3. **Domain embedding `Fin d` (`d ≤ 2 ^ h`):** restricting threshold and range queries to `Fin d`
   via `Fin.castLE hd` sharpens the union-bound factor from `2 ^ h` to `d`.

## Scope and literature attribution

This module is a self-contained discrete-`PMF` formalization (`original := true`, `sources := []`
in the results registry). Continual counting (`discreteLaplaceContinualCount`,
`discreteGaussianContinualCount`) is modeled as a batch, non-adaptive release of all `2 ^ h`
running counts from the noisy tree; online causality and adaptively chosen streams are not
formalized. The classical binary-tree mechanism for continual counting and range queries is
historically attributed to Dwork–Naor–Pitassi–Rothblum (STOC 2010) and Chan–Shi–Song (ICALP 2010
/ TISSEC 2011; neither original paper PDF was inspected locally). In Salil Vadhan's *The Complexity
of Differential Privacy* (August 9, 2016 manuscript, §7.2, Theorem 7.2, printed p. 59 / PDF p. 60),
pure-DP threshold release on universe `[2 ^ d]` (where Vadhan's `d` is the bit-length,
corresponding to our tree height `h`, not our embedded domain size `d ≤ 2 ^ h`) is stated as a
`poly(n, d)`-time algorithm outputting a synthetic dataset with error
`max {O(d) / (ε n), Õ(1 / (ε n))}` (linear in bit-length). By contrast, this module models ideal
infinite-support `PMF` laws without a runtime or finite-coin sampling model, releases noisy
threshold/range answer vectors rather than synthetic datasets, and proves the explicit binary-tree
simultaneous error rates `O(h² / (ε n))` for pure `(ε, 0)`-DP and `O(h^{3/2} / (√ρ * n))` for
`ρ`-zCDP; Vadhan's Theorem 7.2 remains open.

## Main definitions

* `Cslib.Privacy.dyadicNodeSum`, `Cslib.Privacy.binaryTreeNoise`, `Cslib.Privacy.evalPrefix`,
  `Cslib.Privacy.evalThreshold`, `Cslib.Privacy.rangeOfThresholds`,
  `Cslib.Privacy.thresholdCountingQuery`, `Cslib.Privacy.rangeCountingQuery`,
  `Cslib.Privacy.streamHistogram`, `Cslib.Privacy.streamPrefixCount`.
* `Cslib.Privacy.discreteLaplaceBinaryTreeHistogram`,
  `Cslib.Privacy.discreteLaplaceBinaryTreeThresholds`,
  `Cslib.Privacy.discreteLaplaceContinualCount`: pure `(ε, 0)`-DP binary-tree mechanisms.
* `Cslib.Privacy.discreteGaussianBinaryTreeHistogram`,
  `Cslib.Privacy.discreteGaussianBinaryTreeThresholds`,
  `Cslib.Privacy.discreteGaussianContinualCount`: `ρ`-zCDP discrete-Gaussian binary-tree mechanisms.

## Main results

* `Cslib.Privacy.sum_dyadicNodeSum_inPrefix`: exact prefix-sum reconstruction from the dyadic
  prefix cover (`CompleteBinaryTree.Node.inPrefix`).
* `Cslib.Privacy.sum_abs_dyadicNodeSum_le_of_histogramAdjacent`,
  `Cslib.Privacy.sum_sq_dyadicNodeSum_le_of_histogramAdjacent`,
  `Cslib.Privacy.sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent`,
  `Cslib.Privacy.sum_sq_dyadicNodeSum_rowCount_le_of_hammingAdjacent`: `ℓ₁` and `ℓ₂²` tree
  sensitivity upper bounds.
* `Cslib.Privacy.differentiallyPrivate_discreteLaplaceBinaryTreeHistogram`,
  `Cslib.Privacy.differentiallyPrivate_discreteLaplaceBinaryTreeThresholds`,
  `Cslib.Privacy.differentiallyPrivate_discreteLaplaceContinualCount`,
  `Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_accuracy`,
  `Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_range_accuracy`,
  `Cslib.Privacy.discreteLaplaceBinaryTreeThresholds_range_accuracy_fin`,
  `Cslib.Privacy.discreteLaplaceContinualCount_pointwise_accuracy`,
  `Cslib.Privacy.discreteLaplaceContinualCount_accuracy`: pure `(ε, 0)`-DP privacy and accuracy.
* `Cslib.Privacy.zeroConcentratedDP_discreteGaussianBinaryTreeHistogram`,
  `Cslib.Privacy.zeroConcentratedDP_discreteGaussianBinaryTreeThresholds`,
  `Cslib.Privacy.differentiallyPrivate_discreteGaussianBinaryTreeThresholds_approx`,
  `Cslib.Privacy.zeroConcentratedDP_discreteGaussianContinualCount`,
  `Cslib.Privacy.discreteGaussianBinaryTreeThresholds_accuracy`,
  `Cslib.Privacy.discreteGaussianBinaryTreeThresholds_range_accuracy`,
  `Cslib.Privacy.discreteGaussianBinaryTreeThresholds_range_accuracy_fin`,
  `Cslib.Privacy.discreteGaussianContinualCount_pointwise_accuracy`,
  `Cslib.Privacy.discreteGaussianContinualCount_accuracy`: `ρ`-zCDP privacy, `(ε, δ)`-DP
  conversion, and sub-Gaussian accuracy.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section DyadicTree

/-- The exact dyadic node sum of a leaf signal `f : Fin (2 ^ h) → ℤ`. -/
@[expose] def dyadicNodeSum {h : ℕ} (f : Fin (2 ^ h) → ℤ) (v : CompleteBinaryTree.Node h) : ℤ :=
  ∑ u : Fin (2 ^ h) with v.CoversLeaf u, f u

/-- Exact integer prefix sum `∑_{u < m} f u` on `Fin (2 ^ h)`. -/
@[expose] def truePrefix {h : ℕ} (f : Fin (2 ^ h) → ℤ) (m : ℕ) : ℤ :=
  ∑ u : Fin (2 ^ h) with u.val < m, f u

/-- Exact inclusive integer threshold sum `∑_{u ≤ t} f u` on `Fin (2 ^ h)`. -/
@[expose] def trueThreshold {h : ℕ} (f : Fin (2 ^ h) → ℤ) (t : Fin (2 ^ h)) : ℤ :=
  ∑ u : Fin (2 ^ h) with u ≤ t, f u

/-- `trueThreshold f t` equals `truePrefix f (t.val + 1)`. -/
theorem trueThreshold_eq_truePrefix {h : ℕ} (f : Fin (2 ^ h) → ℤ) (t : Fin (2 ^ h)) :
    trueThreshold f t = truePrefix f (t.val + 1) := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]

/-- **Exact prefix reconstruction:** for every `f : Fin (2 ^ h) → ℤ` and `m ≤ 2 ^ h`, summing
`dyadicNodeSum f v` over the dyadic prefix nodes `v.inPrefix m` recovers `truePrefix f m`
exactly. -/
theorem sum_dyadicNodeSum_inPrefix {h m : ℕ} (hm : m ≤ 2 ^ h) (f : Fin (2 ^ h) → ℤ) :
    ∑ v : CompleteBinaryTree.Node h with v.inPrefix m, dyadicNodeSum f v = truePrefix f m := by
  have hrewrite :
      ∑ v : CompleteBinaryTree.Node h with v.inPrefix m, dyadicNodeSum f v =
        ∑ v : CompleteBinaryTree.Node h, ∑ u : Fin (2 ^ h),
          if v.inPrefix m ∧ v.CoversLeaf u then f u else 0 := by
    simp only [dyadicNodeSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hp : v.inPrefix m
    · simp [hp]
    · simp [hp]
  rw [hrewrite, Finset.sum_comm, truePrefix, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.val < m
  · obtain ⟨v₀, ⟨hv₀p, hv₀c⟩, huniq⟩ :=
      CompleteBinaryTree.Node.existsUnique_inPrefix_coversLeaf hm hu
    rw [ite_eq_left hu, Finset.sum_eq_single v₀]
    · simp [hv₀p, hv₀c]
    · intro v _ hvne
      have hnot : ¬ (v.inPrefix m ∧ v.CoversLeaf u) := fun h => hvne (huniq v h)
      simp [hnot]
    · simp
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnot : ¬ (v.inPrefix m ∧ v.CoversLeaf u) := fun ⟨hp, hc⟩ =>
      hu (CompleteBinaryTree.Node.lt_of_inPrefix_of_coversLeaf hp hc)
    simp [hnot]

/-- Linearity of `dyadicNodeSum` under subtraction. -/
theorem dyadicNodeSum_sub {h : ℕ} (f₁ f₂ : Fin (2 ^ h) → ℤ) (v : CompleteBinaryTree.Node h) :
    dyadicNodeSum f₁ v - dyadicNodeSum f₂ v = dyadicNodeSum (fun u => f₁ u - f₂ u) v := by
  simp [dyadicNodeSum, Finset.sum_sub_distrib]

private theorem sum_level_coversLeaf_ite {h : ℕ} (l : Fin (h + 1)) (u : Fin (2 ^ h)) (c : ℝ) :
    ∑ i : Fin (2 ^ (h - l.val)),
        (if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf u then c else 0) =
      c := by
  let idx : Fin (2 ^ (h - l.val)) := ⟨(CompleteBinaryTree.Node.ancestor u l).index,
    (CompleteBinaryTree.Node.ancestor u l).index_lt⟩
  have hsingle :=
    Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin (2 ^ (h - l.val)))))
      (f := fun i =>
        if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf u then c else 0)
      idx (Finset.mem_univ _) fun i _ hne => by
        have hnot : ¬ ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf u :=
          fun hc => hne (Fin.ext hc.symm)
        simp [hnot]
  rw [hsingle]
  simp [CompleteBinaryTree.Node.CoversLeaf, CompleteBinaryTree.Node.equivSigma,
    CompleteBinaryTree.Node.ancestor, idx]

/-- **Tree `ℓ₁` sensitivity:** summing `|dyadicNodeSum g v|` over all dyadic nodes is at most
`(h + 1)` times the leaf `ℓ₁` norm `∑ u, |g u|`. -/
theorem sum_abs_dyadicNodeSum_le {h : ℕ} (g : Fin (2 ^ h) → ℤ) :
    ∑ v : CompleteBinaryTree.Node h, |(dyadicNodeSum g v : ℝ)| ≤
      ((h : ℝ) + 1) * ∑ u : Fin (2 ^ h), |(g u : ℝ)| := by
  have hsum_eq : ∑ v : CompleteBinaryTree.Node h, |(dyadicNodeSum g v : ℝ)| =
      ∑ l : Fin (h + 1), ∑ i : Fin (2 ^ (h - l.val)),
        |(dyadicNodeSum g ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩) : ℝ)| := by
    rw [Fintype.sum_equiv (CompleteBinaryTree.Node.equivSigma h)
      (fun v => |(dyadicNodeSum g v : ℝ)|)
      (fun p => |(dyadicNodeSum g ((CompleteBinaryTree.Node.equivSigma h).symm p) : ℝ)|)
      (fun v => by simp), Fintype.sum_sigma]
  rw [hsum_eq]
  have hlevel (l : Fin (h + 1)) :
      ∑ i : Fin (2 ^ (h - l.val)),
          |(dyadicNodeSum g ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩) : ℝ)| ≤
        ∑ u : Fin (2 ^ h), |(g u : ℝ)| := by
    calc ∑ i : Fin (2 ^ (h - l.val)),
            |(dyadicNodeSum g ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩) : ℝ)|
        ≤ ∑ i : Fin (2 ^ (h - l.val)),
            ∑ u : Fin (2 ^ h) with
              ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf u, |(g u : ℝ)| :=
          Finset.sum_le_sum fun i _ => by
            simpa only [dyadicNodeSum, Int.cast_sum] using
              Finset.abs_sum_le_sum_abs (fun u : Fin (2 ^ h) => (g u : ℝ)) _
      _ = ∑ u : Fin (2 ^ h), |(g u : ℝ)| := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => sum_level_coversLeaf_ite l u |(g u : ℝ)|
  calc ∑ l : Fin (h + 1), ∑ i : Fin (2 ^ (h - l.val)),
          |(dyadicNodeSum g ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩) : ℝ)|
      ≤ ∑ _l : Fin (h + 1), ∑ u : Fin (2 ^ h), |(g u : ℝ)| :=
        Finset.sum_le_sum fun l _ => hlevel l
    _ = ((h : ℝ) + 1) * ∑ u : Fin (2 ^ h), |(g u : ℝ)| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rfl

/-- **Add/remove `ℓ₁` tree sensitivity:** for `HistogramAdjacent h₁ h₂`, the `ℓ₁` change across
all dyadic node counts is at most `h + 1`. -/
theorem sum_abs_dyadicNodeSum_le_of_histogramAdjacent {h : ℕ}
    {h₁ h₂ : Histogram (Fin (2 ^ h))} (hadj : HistogramAdjacent h₁ h₂) :
    ∑ v : CompleteBinaryTree.Node h,
        |((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
          (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ))| ≤ (h : ℝ) + 1 := by
  have hsub (v : CompleteBinaryTree.Node h) :
      ((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) - (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ)) =
        (dyadicNodeSum (fun u => (h₁ u : ℤ) - (h₂ u : ℤ)) v : ℝ) := by
    rw [← Int.cast_sub, dyadicNodeSum_sub]
  simp_rw [hsub]
  refine (sum_abs_dyadicNodeSum_le _).trans ?_
  have hl1 : ∑ u : Fin (2 ^ h), |(((h₁ u : ℤ) - (h₂ u : ℤ) : ℤ) : ℝ)| ≤ 1 := by
    have hcast := sum_abs_sub_histogram_eq h₁ h₂
    have hadjR : (histogramL1Dist h₁ h₂ : ℝ) ≤ 1 := by exact_mod_cast hadj
    simpa only [Int.cast_sub, Int.cast_natCast] using hcast.le.trans hadjR
  nlinarith [hl1]

/-- **Add/remove squared `ℓ₂` tree sensitivity:** for `HistogramAdjacent h₁ h₂`, the squared `ℓ₂`
change across all dyadic node counts is at most `h + 1`. -/
theorem sum_sq_dyadicNodeSum_le_of_histogramAdjacent {h : ℕ}
    {h₁ h₂ : Histogram (Fin (2 ^ h))} (hadj : HistogramAdjacent h₁ h₂) :
    ∑ v : CompleteBinaryTree.Node h,
        ((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
          (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ)) ^ 2 ≤ (h : ℝ) + 1 := by
  have hle1 (v : CompleteBinaryTree.Node h) :
      |((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
        (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ))| ≤ 1 := by
    have hsub : ((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
        (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ)) =
        ∑ u : Fin (2 ^ h) with v.CoversLeaf u, ((h₁ u : ℝ) - (h₂ u : ℝ)) := by
      simp only [dyadicNodeSum, Int.cast_sum, Int.cast_natCast, ← Finset.sum_sub_distrib]
    rw [hsub]
    calc |∑ u : Fin (2 ^ h) with v.CoversLeaf u, ((h₁ u : ℝ) - (h₂ u : ℝ))|
        ≤ ∑ u : Fin (2 ^ h) with v.CoversLeaf u, |(h₁ u : ℝ) - (h₂ u : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin (2 ^ h), |(h₁ u : ℝ) - (h₂ u : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ = (histogramL1Dist h₁ h₂ : ℝ) := by
          simpa only [Int.cast_sub, Int.cast_natCast] using sum_abs_sub_histogram_eq h₁ h₂
      _ ≤ 1 := by exact_mod_cast hadj
  calc ∑ v : CompleteBinaryTree.Node h,
          ((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ)) ^ 2
      ≤ ∑ v : CompleteBinaryTree.Node h,
          |((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ))| :=
        Finset.sum_le_sum fun v _ => by
          have hv := hle1 v
          nlinarith [sq_abs ((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ)), abs_nonneg ((dyadicNodeSum
              (fun u => (h₁ u : ℤ)) v : ℝ) - (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ))]
    _ ≤ (h : ℝ) + 1 := sum_abs_dyadicNodeSum_le_of_histogramAdjacent hadj

/-- On `rowCount x`, `dyadicNodeSum` counts the rows `i` whose value `x i` lies in `v`. -/
theorem dyadicNodeSum_rowCount {ι : Type*} [Fintype ι] {h : ℕ} (x : ι → Fin (2 ^ h))
    (v : CompleteBinaryTree.Node h) :
    dyadicNodeSum (fun u => (rowCount x u : ℤ)) v =
      ∑ i : ι, if v.CoversLeaf (x i) then (1 : ℤ) else 0 := by
  rw [sum_apply_eq_sum_rowCount (fun u => if v.CoversLeaf u then (1 : ℤ) else 0) x]
  simp [dyadicNodeSum, Finset.sum_filter]

private theorem dyadicNodeSum_rowCount_sub_eq {ι : Type*} [Fintype ι] {h : ℕ}
    {x y : ι → Fin (2 ^ h)} (hadj : HammingAdjacent x y) {i₀ : ι} (hi₀ : x i₀ ≠ y i₀)
    (v : CompleteBinaryTree.Node h) :
    dyadicNodeSum (fun u => (rowCount x u : ℤ)) v -
        dyadicNodeSum (fun u => (rowCount y u : ℤ)) v =
      (if v.CoversLeaf (x i₀) then (1 : ℤ) else 0) -
        (if v.CoversLeaf (y i₀) then (1 : ℤ) else 0) := by
  rw [dyadicNodeSum_rowCount, dyadicNodeSum_rowCount, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀]
  · intro j _ hj
    rw [hadj.eq_of_ne hi₀ hj, sub_self]
  · simp

private theorem sum_abs_dyadicNodeSum_rowCount_level_le {h : ℕ} (a b : Fin (2 ^ h))
    (l : Fin (h + 1)) :
    ∑ i : Fin (2 ^ (h - l.val)),
        |((if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf a
            then (1 : ℝ) else 0) -
          (if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf b
            then (1 : ℝ) else 0))| ≤
      if l.val = h then 0 else 2 := by
  split_ifs with htop
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    have hroot : (CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩ =
        CompleteBinaryTree.Node.root h := CompleteBinaryTree.Node.eq_root_of_level_eq htop
    rw [hroot, ite_eq_left (CompleteBinaryTree.Node.root_coversLeaf a),
      ite_eq_left (CompleteBinaryTree.Node.root_coversLeaf b), sub_self, abs_zero]
  · have htri : ∑ i : Fin (2 ^ (h - l.val)),
        |((if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf a
            then (1 : ℝ) else 0) -
          (if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf b
            then (1 : ℝ) else 0))| ≤
        (∑ i : Fin (2 ^ (h - l.val)),
            if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf a
              then (1 : ℝ) else 0) +
        (∑ i : Fin (2 ^ (h - l.val)),
            if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf b
              then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> norm_num
    linarith [htri, sum_level_coversLeaf_ite l a 1, sum_level_coversLeaf_ite l b 1]

/-- **Row-replacement `ℓ₁` tree sensitivity:** for `HammingAdjacent x y` on `ι → Fin (2 ^ h)`,
the root count is unchanged, so the `ℓ₁` change across all dyadic node counts is at most `2 * h`. -/
theorem sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent {ι : Type*} [Fintype ι] {h : ℕ}
    {x y : ι → Fin (2 ^ h)} (hadj : HammingAdjacent x y) :
    ∑ v : CompleteBinaryTree.Node h,
        |((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
          (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ))| ≤ 2 * (h : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hterm (v : CompleteBinaryTree.Node h) :
      ((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
        (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ)) =
      (if v.CoversLeaf (x i₀) then (1 : ℝ) else 0) -
        (if v.CoversLeaf (y i₀) then (1 : ℝ) else 0) := by
    have h := congrArg (Int.cast (R := ℝ)) (dyadicNodeSum_rowCount_sub_eq hadj hi₀ v)
    simp only [Int.cast_sub] at h
    rw [h]
    by_cases hx : v.CoversLeaf (x i₀) <;> by_cases hy : v.CoversLeaf (y i₀) <;> simp [hx, hy]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (CompleteBinaryTree.Node.equivSigma h)
    (fun v => |((if v.CoversLeaf (x i₀) then (1 : ℝ) else 0) -
      (if v.CoversLeaf (y i₀) then (1 : ℝ) else 0))|)
    (fun p => |((if ((CompleteBinaryTree.Node.equivSigma h).symm p).CoversLeaf (x i₀)
        then (1 : ℝ) else 0) -
      (if ((CompleteBinaryTree.Node.equivSigma h).symm p).CoversLeaf (y i₀)
        then (1 : ℝ) else 0))|)
    (fun v => by simp), Fintype.sum_sigma]
  calc ∑ l : Fin (h + 1), ∑ i : Fin (2 ^ (h - l.val)),
          |((if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf (x i₀)
              then (1 : ℝ) else 0) -
            (if ((CompleteBinaryTree.Node.equivSigma h).symm ⟨l, i⟩).CoversLeaf (y i₀)
              then (1 : ℝ) else 0))|
      ≤ ∑ l : Fin (h + 1), (if l.val = h then (0 : ℝ) else 2) :=
        Finset.sum_le_sum fun l _ => sum_abs_dyadicNodeSum_rowCount_level_le (x i₀) (y i₀) l
    _ = 2 * (h : ℝ) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, ↓reduceIte, add_zero]
        have hlt (l : Fin h) : (if (l.castSucc : Fin (h + 1)).val = h then (0 : ℝ) else 2) = 2 :=
          ite_eq_right (Nat.ne_of_lt l.isLt)
        simp only [hlt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Row-replacement squared `ℓ₂` tree sensitivity:** for `HammingAdjacent x y` on
`ι → Fin (2 ^ h)`, each node changes by at most `±1` and the root is unchanged, so the squared `ℓ₂`
change across all dyadic node counts is at most `2 * h`. -/
theorem sum_sq_dyadicNodeSum_rowCount_le_of_hammingAdjacent {ι : Type*} [Fintype ι] {h : ℕ}
    {x y : ι → Fin (2 ^ h)} (hadj : HammingAdjacent x y) :
    ∑ v : CompleteBinaryTree.Node h,
        ((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
          (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ)) ^ 2 ≤ 2 * (h : ℝ) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hle1 (v : CompleteBinaryTree.Node h) :
      |((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
        (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ))| ≤ 1 := by
    have h := congrArg (Int.cast (R := ℝ)) (dyadicNodeSum_rowCount_sub_eq hadj hi₀ v)
    simp only [Int.cast_sub] at h
    rw [h]
    by_cases hx : v.CoversLeaf (x i₀) <;> by_cases hy : v.CoversLeaf (y i₀) <;> simp [hx, hy]
  calc ∑ v : CompleteBinaryTree.Node h,
          ((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ)) ^ 2
      ≤ ∑ v : CompleteBinaryTree.Node h,
          |((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ))| :=
        Finset.sum_le_sum fun v _ => by
          have hv := hle1 v
          nlinarith [sq_abs ((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ)),
            abs_nonneg ((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ))]
    _ ≤ 2 * (h : ℝ) := sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent hadj

end DyadicTree

section QueriesAndTreeMechanism

/-- Independent nodewise noise added to all dyadic node sums of `f : Fin (2 ^ h) → ℤ`. -/
noncomputable def binaryTreeNoise {h : ℕ} (noise : PMF ℤ) (f : Fin (2 ^ h) → ℤ) :
    PMF (CompleteBinaryTree.Node h → ℤ) :=
  (Probability.PMF.piFintype fun _ : CompleteBinaryTree.Node h => noise).map
    fun z v => dyadicNodeSum f v + z v

/-- Defining pushforward equation for `binaryTreeNoise`. -/
theorem binaryTreeNoise_eq_map {h : ℕ} (noise : PMF ℤ) (f : Fin (2 ^ h) → ℤ) :
    binaryTreeNoise noise f =
      (Probability.PMF.piFintype fun _ : CompleteBinaryTree.Node h => noise).map
        fun z v => dyadicNodeSum f v + z v := by
  rfl

/-- Pointwise mass formula for `binaryTreeNoise`: product of shifted nodewise noise masses. -/
theorem binaryTreeNoise_apply {h : ℕ} (noise : PMF ℤ) (f : Fin (2 ^ h) → ℤ)
    (T : CompleteBinaryTree.Node h → ℤ) :
    binaryTreeNoise noise f T =
      ∏ v : CompleteBinaryTree.Node h, noise (T v - dyadicNodeSum f v) := by
  rw [binaryTreeNoise,
    Probability.PMF.map_apply_eq_of_unique _ (a₀ := fun v => T v - dyadicNodeSum f v)
      (funext fun v => add_sub_cancel _ _)
      (fun z _ hz => funext fun v => by
        have hv : dyadicNodeSum f v + z v = T v := congrFun hz v
        omega),
    Probability.PMF.piFintype_apply]

/-- Prefix sum decoded from a noisy tree `T : CompleteBinaryTree.Node h → ℤ` for prefix length
`m`. -/
@[expose] def evalPrefix {h : ℕ} (T : CompleteBinaryTree.Node h → ℤ) (m : ℕ) : ℤ :=
  ∑ v : CompleteBinaryTree.Node h with v.inPrefix m, T v

/-- The decoded empty prefix sum (`m = 0`) is identically `0`. -/
@[simp] theorem evalPrefix_zero {h : ℕ} (T : CompleteBinaryTree.Node h → ℤ) :
    evalPrefix T 0 = 0 := by
  simp [evalPrefix]

/-- Inclusive threshold sum `≤ t` decoded from a noisy tree `T : CompleteBinaryTree.Node h → ℤ`. -/
@[expose] def evalThreshold {h : ℕ} (T : CompleteBinaryTree.Node h → ℤ) (t : Fin (2 ^ h)) : ℤ :=
  evalPrefix T (t.val + 1)

/-- Normalized empirical threshold counting query (CDF) `(1 / |ι|) ∑ i, 𝟙[x i ≤ t]` on `Fin d`. -/
@[expose] noncomputable def thresholdCountingQuery {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → Fin d) (t : Fin d) : ℝ :=
  (∑ i : ι, if x i ≤ t then (1 : ℝ) else 0) / Fintype.card ι

/-- Normalized empirical interval range counting query `(1 / |ι|) ∑ i, 𝟙[a ≤ x i ≤ b]` on
`Fin d`. -/
@[expose] noncomputable def rangeCountingQuery {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → Fin d) (a b : Fin d) : ℝ :=
  (∑ i : ι, if a ≤ x i ∧ x i ≤ b then (1 : ℝ) else 0) / Fintype.card ι

/-- Decode interval range queries `[a, b]` from a threshold-query answer vector `ans : Fin d → ℝ`
via `ans b - ans (a - 1)` when `0 < a ≤ b`, `ans b` when `0 = a ≤ b`, and `0` when `b < a`. -/
@[expose] def rangeOfThresholds {d : ℕ} (ans : Fin d → ℝ) (a b : Fin d) : ℝ :=
  if a ≤ b then
    if ha : 0 < a.val then ans b - ans ⟨a.val - 1, by omega⟩ else ans b
  else 0

/-- Exact threshold counting queries determine exact range counting queries via
`rangeOfThresholds`. -/
theorem rangeOfThresholds_thresholdCountingQuery {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → Fin d) (a b : Fin d) :
    rangeOfThresholds (thresholdCountingQuery x) a b = rangeCountingQuery x a b := by
  simp only [rangeOfThresholds, thresholdCountingQuery, rangeCountingQuery]
  split_ifs with hab ha
  · rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : x i ≤ ⟨a.val - 1, by omega⟩ ↔ ¬ a ≤ x i := by
      simp only [Fin.le_def]
      omega
    by_cases h1 : x i ≤ b <;> by_cases h2 : a ≤ x i
    · have hnot : ¬ x i ≤ ⟨a.val - 1, by omega⟩ := fun hc => (hlt.mp hc) h2
      simp [h1, h2, hnot]
    · have hle' : x i ≤ ⟨a.val - 1, by omega⟩ := hlt.mpr h2
      simp [h1, h2, hle']
    · have hnot : ¬ x i ≤ ⟨a.val - 1, by omega⟩ := fun hc => (hlt.mp hc) h2
      simp [h1, h2, hnot]
    · exact absurd (le_trans (le_of_not_ge h2) hab) h1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 : a ≤ x i := by
      simp only [Fin.le_def]
      omega
    simp [ha0]
  · symm
    have hzero : ∀ i : ι, ¬ (a ≤ x i ∧ x i ≤ b) := fun i ⟨h1, h2⟩ => hab (le_trans h1 h2)
    simp [hzero]

/-- On `rowCount x`, `trueThreshold` equals the unnormalized threshold count
`∑ i, 𝟙[x i ≤ t]`. -/
theorem trueThreshold_rowCount {ι : Type*} [Fintype ι] {h : ℕ} (x : ι → Fin (2 ^ h))
    (t : Fin (2 ^ h)) :
    (trueThreshold (fun u => (rowCount x u : ℤ)) t : ℝ) =
      ∑ i : ι, if x i ≤ t then (1 : ℝ) else 0 := by
  rw [sum_apply_eq_sum_rowCount (fun u => if u ≤ t then (1 : ℝ) else 0) x]
  simp [trueThreshold, Finset.sum_filter]

/-- Embedding a `Fin d₁`-valued dataset into `Fin d₂` (`d₁ ≤ d₂`) preserves threshold counting
queries. -/
@[simp] theorem thresholdCountingQuery_castLE {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x : ι → Fin d₁) (t : Fin d₁) :
    thresholdCountingQuery (fun i => Fin.castLE hd (x i)) (Fin.castLE hd t) =
      thresholdCountingQuery x t := by
  rfl

/-- For any `a b : Fin d`, the range-query error at `[a, b]` is bounded by the sum of at most two
threshold errors (or `0` when `b < a`). -/
theorem abs_rangeOfThresholds_sub_le {d : ℕ} (ans truth : Fin d → ℝ) (a b : Fin d) :
    |rangeOfThresholds ans a b - rangeOfThresholds truth a b| ≤
      if a ≤ b then
        if ha : 0 < a.val then
          |ans b - truth b| + |ans ⟨a.val - 1, by omega⟩ - truth ⟨a.val - 1, by omega⟩|
        else |ans b - truth b|
      else 0 := by
  simp only [rangeOfThresholds]
  split_ifs with hle ha
  · rw [show (ans b - ans ⟨a.val - 1, by omega⟩) - (truth b - truth ⟨a.val - 1, by omega⟩) =
      (ans b - truth b) - (ans ⟨a.val - 1, by omega⟩ - truth ⟨a.val - 1, by omega⟩) by ring]
    exact abs_sub _ _
  · exact le_rfl
  · simp

private theorem exists_threshold_lt_of_exists_range_lt {d : ℕ} {ans truth : Fin d → ℝ} {r : ℝ}
    (h : ∃ a b : Fin d, 2 * r < |rangeOfThresholds ans a b - rangeOfThresholds truth a b|) :
    ∃ t : Fin d, r < |ans t - truth t| := by
  obtain ⟨a, b, hab⟩ := h
  have hbd := hab.trans_le (abs_rangeOfThresholds_sub_le ans truth a b)
  split_ifs at hbd with hle ha
  · by_cases hb : r < |ans b - truth b|
    · exact ⟨b, hb⟩
    · exact ⟨⟨a.val - 1, by omega⟩, by linarith⟩
  · exact ⟨b, by linarith [abs_nonneg (ans b - truth b)]⟩
  · exact ⟨b, by linarith [abs_nonneg (ans b - truth b)]⟩

private theorem exists_threshold_le_of_exists_range_le {d : ℕ} {ans truth : Fin d → ℝ} {r : ℝ}
    (h : ∃ a b : Fin d, 2 * r ≤ |rangeOfThresholds ans a b - rangeOfThresholds truth a b|) :
    ∃ t : Fin d, r ≤ |ans t - truth t| := by
  obtain ⟨a, b, hab⟩ := h
  have hbd := hab.trans (abs_rangeOfThresholds_sub_le ans truth a b)
  split_ifs at hbd with hle ha
  · by_cases hb : r ≤ |ans b - truth b|
    · exact ⟨b, hb⟩
    · exact ⟨⟨a.val - 1, by omega⟩, by linarith⟩
  · exact ⟨b, by linarith [abs_nonneg (ans b - truth b)]⟩
  · exact ⟨b, by linarith [abs_nonneg (ans b - truth b)]⟩

/-- Indicator histogram of a binary event stream `s : Fin (2 ^ h) → Bool` for continual counting. -/
@[expose] def streamHistogram {h : ℕ} (s : Fin (2 ^ h) → Bool) : Histogram (Fin (2 ^ h)) :=
  fun t => if s t then 1 else 0

/-- Event-level adjacency (`HammingAdjacent`) on binary streams maps to add/remove
`HistogramAdjacent` on `streamHistogram`. -/
theorem histogramAdjacent_streamHistogram {h : ℕ} {s₁ s₂ : Fin (2 ^ h) → Bool}
    (hadj : HammingAdjacent s₁ s₂) :
    HistogramAdjacent (streamHistogram s₁) (streamHistogram s₂) := by
  by_cases heq : s₁ = s₂
  · subst heq
    exact HistogramAdjacent.refl _
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp heq
  rw [HistogramAdjacent, histogramL1Dist, Finset.sum_eq_single t₀]
  · simp only [streamHistogram]
    cases s₁ t₀ <;> cases s₂ t₀ <;> decide
  · intro t _ hne
    simp only [streamHistogram, hadj.eq_of_ne ht₀ hne, Nat.dist_self]
  · simp

/-- Exact cumulative count of `true` events up to and including step `t` in a binary stream `s`. -/
@[expose] def streamPrefixCount {h : ℕ} (s : Fin (2 ^ h) → Bool) (t : Fin (2 ^ h)) : ℤ :=
  ∑ u : Fin (2 ^ h) with u ≤ t, if s u then (1 : ℤ) else 0

/-- `trueThreshold` on `streamHistogram s` agrees with `streamPrefixCount s`. -/
theorem trueThreshold_streamHistogram {h : ℕ} (s : Fin (2 ^ h) → Bool) (t : Fin (2 ^ h)) :
    trueThreshold (fun u => (streamHistogram s u : ℤ)) t = streamPrefixCount s t := by
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [streamHistogram]

private theorem evalPrefix_add_sub_truePrefix {h m : ℕ} (hm : m ≤ 2 ^ h) (f : Fin (2 ^ h) → ℤ)
    (z : CompleteBinaryTree.Node h → ℤ) :
    ((evalPrefix (fun v => dyadicNodeSum f v + z v) m : ℝ) - (truePrefix f m : ℝ)) =
      ∑ v : CompleteBinaryTree.Node h, (if v.inPrefix m then (1 : ℝ) else 0) * (z v : ℝ) := by
  rw [← sum_dyadicNodeSum_inPrefix hm f]
  simp only [evalPrefix, Int.cast_sum, Int.cast_add, Finset.sum_add_distrib, add_sub_cancel_left,
    Finset.sum_filter, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hp : v.inPrefix m <;> simp [hp]

private theorem sum_inPrefix_indicator_sq_le {h m : ℕ} (hm : m ≤ 2 ^ h) :
    ∑ v : CompleteBinaryTree.Node h, (if v.inPrefix m then (1 : ℝ) else 0) ^ 2 ≤
      ((max 1 h : ℕ) : ℝ) := by
  have hterm (v : CompleteBinaryTree.Node h) :
      (if v.inPrefix m then (1 : ℝ) else 0) ^ 2 = if v.inPrefix m then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  simp only [hterm, Finset.sum_boole]
  exact_mod_cast CompleteBinaryTree.Node.card_inPrefix_le hm

private theorem abs_div_sub_thresholdCountingQuery_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {d h : ℕ} (hd : d ≤ 2 ^ h) (x : ι → Fin d) (t : Fin d) (T : CompleteBinaryTree.Node h → ℤ) :
    |(evalThreshold T (Fin.castLE hd t) : ℝ) / Fintype.card ι - thresholdCountingQuery x t| =
      |(evalPrefix T ((Fin.castLE hd t).val + 1) : ℝ) -
        (truePrefix (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
          ((Fin.castLE hd t).val + 1) : ℝ)| / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq : thresholdCountingQuery x t =
      (truePrefix (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
        ((Fin.castLE hd t).val + 1) : ℝ) / Fintype.card ι := by
    rw [← thresholdCountingQuery_castLE hd x t, thresholdCountingQuery,
      ← trueThreshold_rowCount (fun i => Fin.castLE hd (x i)), trueThreshold_eq_truePrefix]
  rw [hq, evalThreshold, ← sub_div, abs_div, abs_of_pos hn]

private theorem continualCount_pointwise_preimage {h : ℕ} (s : Fin (2 ^ h) → Bool)
    (t : Fin (2 ^ h)) (P : ℝ → Prop) :
    evalThreshold ⁻¹' {c : Fin (2 ^ h) → ℤ | P |(c t : ℝ) - (streamPrefixCount s t : ℝ)|} =
      {T | P |(evalPrefix T (t.val + 1) : ℝ) -
        (truePrefix (fun u => (streamHistogram s u : ℤ)) (t.val + 1) : ℝ)|} := by
  ext T
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, evalThreshold,
    ← trueThreshold_streamHistogram, trueThreshold_eq_truePrefix]

private theorem binaryTreeNoise_thresholds_accuracy_fin {ι : Type*} [Fintype ι] [Nonempty ι]
    {d h : ℕ} (hd : d ≤ 2 ^ h) (noise : PMF ℤ) {r β : ℝ} (rel : ℝ → ℝ → Prop)
    (hscale : ∀ b : ℝ, rel (r / Fintype.card ι) (b / Fintype.card ι) ↔ rel r b)
    (x : ι → Fin d)
    (hprefix : 0 < d → β ≤ 2 * (d : ℝ) → ∀ t : Fin d,
      (binaryTreeNoise noise fun u =>
          (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ)).toOuterMeasure
          {T | rel r |(evalPrefix T ((Fin.castLE hd t).val + 1) : ℝ) -
            (truePrefix (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
              ((Fin.castLE hd t).val + 1) : ℝ)|} ≤
        ENNReal.ofReal (β / d)) :
    ((binaryTreeNoise noise fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ)).map
        fun T t => (evalThreshold T t : ℝ) / Fintype.card ι).toOuterMeasure
        {a | ∃ t : Fin d,
          rel (r / Fintype.card ι) |a (Fin.castLE hd t) - thresholdCountingQuery x t|} ≤
      ENNReal.ofReal β := by
  rw [PMF.toOuterMeasure_map_apply]
  refine toOuterMeasure_exists_le_of_card _ _ fun hdpos hbig t => ?_
  simp only [Fintype.card_fin] at hdpos hbig ⊢
  have hpre :
      {T : CompleteBinaryTree.Node h → ℤ |
          rel (r / Fintype.card ι)
            |(evalThreshold T (Fin.castLE hd t) : ℝ) / Fintype.card ι -
              thresholdCountingQuery x t|} =
        {T | rel r |(evalPrefix T ((Fin.castLE hd t).val + 1) : ℝ) -
          (truePrefix (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
            ((Fin.castLE hd t).val + 1) : ℝ)|} := by
    ext T
    simp only [Set.mem_ofPred_eq, abs_div_sub_thresholdCountingQuery_eq hd x t T, hscale]
  change (binaryTreeNoise _ _).toOuterMeasure
    {T : CompleteBinaryTree.Node h → ℤ |
      rel (r / Fintype.card ι)
        |(evalThreshold T (Fin.castLE hd t) : ℝ) / Fintype.card ι -
          thresholdCountingQuery x t|} ≤ _
  rw [hpre]
  exact hprefix hdpos hbig t

end QueriesAndTreeMechanism

section PureDPBinaryTree

/-- Pointwise likelihood-ratio bound for `binaryTreeNoise (discreteLaplace t ht)` in terms of the
`ℓ₁` change across all dyadic node sums. -/
theorem binaryTreeNoise_discreteLaplace_apply_le {h : ℕ} (t : ℝ) (ht : 0 < t)
    (f₁ f₂ : Fin (2 ^ h) → ℤ) (T : CompleteBinaryTree.Node h → ℤ) :
    binaryTreeNoise (discreteLaplace t ht) f₁ T ≤
      ENNReal.ofReal (Real.exp
        ((∑ v : CompleteBinaryTree.Node h, |((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)|) /
          t)) *
        binaryTreeNoise (discreteLaplace t ht) f₂ T := by
  rw [binaryTreeNoise_apply, binaryTreeNoise_apply]
  have hnode (v : CompleteBinaryTree.Node h) :
      discreteLaplace t ht (T v - dyadicNodeSum f₁ v) ≤
        ENNReal.ofReal (Real.exp (|((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)| / t)) *
          discreteLaplace t ht (T v - dyadicNodeSum f₂ v) := by
    have hshift : T v - dyadicNodeSum f₁ v + (dyadicNodeSum f₁ v - dyadicNodeSum f₂ v) =
        T v - dyadicNodeSum f₂ v := by ring
    have hd : |(((dyadicNodeSum f₁ v - dyadicNodeSum f₂ v : ℤ) : ℝ))| ≤
        |((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)| := by
      simp
    simpa only [hshift] using
      discreteLaplace_apply_le t ht (T v - dyadicNodeSum f₁ v)
        (dyadicNodeSum f₁ v - dyadicNodeSum f₂ v) hd
  calc ∏ v : CompleteBinaryTree.Node h, discreteLaplace t ht (T v - dyadicNodeSum f₁ v)
      ≤ ∏ v : CompleteBinaryTree.Node h,
          (ENNReal.ofReal (Real.exp (|((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)| / t)) *
            discreteLaplace t ht (T v - dyadicNodeSum f₂ v)) :=
        Finset.prod_le_prod fun v _ => hnode v
    _ = (∏ v : CompleteBinaryTree.Node h,
          ENNReal.ofReal (Real.exp (|((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)| / t))) *
          ∏ v : CompleteBinaryTree.Node h, discreteLaplace t ht (T v - dyadicNodeSum f₂ v) :=
        Finset.prod_mul_distrib
    _ = ENNReal.ofReal (Real.exp
          ((∑ v : CompleteBinaryTree.Node h, |((dyadicNodeSum f₁ v : ℝ) - dyadicNodeSum f₂ v)|) /
            t)) *
          ∏ v : CompleteBinaryTree.Node h, discreteLaplace t ht (T v - dyadicNodeSum f₂ v) := by
        congr 1
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.sum_div]

/-- **Bernstein prefix-error tail for `binaryTreeNoise (discreteLaplace t ht)`:** for every
`m ≤ 2 ^ h` and `L ≥ 0`, the decoded prefix sum error exceeds `t * (√(8 * max 1 h * L) + 4 * L)`
with probability at most `2 * exp (-L)`. -/
theorem binaryTreeNoise_discreteLaplace_prefix_error_le {h m : ℕ} (hm : m ≤ 2 ^ h)
    (t : ℝ) (ht : 0 < t) {L : ℝ} (hL : 0 ≤ L) (f : Fin (2 ^ h) → ℤ) :
    (binaryTreeNoise (discreteLaplace t ht) f).toOuterMeasure
        {T | t * (Real.sqrt (8 * (max 1 h : ℕ) * L) + 4 * L) <
          |(evalPrefix T m : ℝ) - (truePrefix f m : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-L)) := by
  rw [binaryTreeNoise_eq_map, PMF.toOuterMeasure_map_apply]
  let w : CompleteBinaryTree.Node h → ℝ := fun v => if v.inPrefix m then 1 else 0
  have hpre :
      (fun z : CompleteBinaryTree.Node h → ℤ => fun v => dyadicNodeSum f v + z v) ⁻¹'
          {T | t * (Real.sqrt (8 * (max 1 h : ℕ) * L) + 4 * L) <
            |(evalPrefix T m : ℝ) - (truePrefix f m : ℝ)|} =
        {z : CompleteBinaryTree.Node h → ℤ | t * (Real.sqrt (8 * (max 1 h : ℕ) * L) + 4 * L) <
          |∑ v : CompleteBinaryTree.Node h, w v * (z v : ℝ)|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, evalPrefix_add_sub_truePrefix hm f z, w]
  rw [hpre]
  have hw : ∀ v : CompleteBinaryTree.Node h, |w v| ≤ 1 := fun v => by
    simp only [w]
    split_ifs <;> norm_num
  exact piFintype_discreteLaplace_abs_sum_gt_le t ht w hw (sum_inPrefix_indicator_sq_le hm) hL

/-- **Pure `(ε, 0)`-DP discrete-Laplace binary-tree histogram mechanism** under add/remove
`HistogramAdjacent` on `Fin (2 ^ h)`: adds independent `discreteLaplace ((h + 1) / ε)` noise to
every dyadic node. -/
noncomputable def discreteLaplaceBinaryTreeHistogram (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (H : Histogram (Fin (2 ^ h))) : PMF (CompleteBinaryTree.Node h → ℤ) :=
  binaryTreeNoise (discreteLaplace (((h : ℝ) + 1) / ε) (by positivity)) fun u => (H u : ℤ)

/-- Defining equation for `discreteLaplaceBinaryTreeHistogram`. -/
theorem discreteLaplaceBinaryTreeHistogram_eq (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (H : Histogram (Fin (2 ^ h))) :
    discreteLaplaceBinaryTreeHistogram h ε hε H =
      binaryTreeNoise (discreteLaplace (((h : ℝ) + 1) / ε) (by positivity)) fun u => (H u : ℤ) := by
  rfl

/-- **Pure `(ε, 0)`-DP of `discreteLaplaceBinaryTreeHistogram`** under add/remove
`HistogramAdjacent` for every height `h : ℕ` and `ε > 0`. -/
theorem differentiallyPrivate_discreteLaplaceBinaryTreeHistogram (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HistogramAdjacent (discreteLaplaceBinaryTreeHistogram h ε hε) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun h₁ h₂ hadj T => ?_
  refine (binaryTreeNoise_discreteLaplace_apply_le (((h : ℝ) + 1) / ε) (by positivity)
    (fun u => (h₁ u : ℤ)) (fun u => (h₂ u : ℤ)) T).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
  have hsens := sum_abs_dyadicNodeSum_le_of_histogramAdjacent hadj
  have hden : 0 < ((h : ℝ) + 1) / ε := by positivity
  rw [div_le_iff₀ hden]
  calc ∑ v : CompleteBinaryTree.Node h,
          |((dyadicNodeSum (fun u => (h₁ u : ℤ)) v : ℝ) -
            (dyadicNodeSum (fun u => (h₂ u : ℤ)) v : ℝ))|
      ≤ (h : ℝ) + 1 := hsens
    _ = ε * (((h : ℝ) + 1) / ε) := by field_simp [hε.ne']

/-- **Simultaneous accuracy of `discreteLaplaceBinaryTreeHistogram` on `Fin d` (`d ≤ 2 ^ h`):**
for `ε > 0`, `β > 0`, and `L = log (2 * d / β)`, all `d` threshold sums are answered simultaneously
within `((h + 1) / ε) * (√(8 * max 1 h * L) + 4 * L)` except with probability at most `β`. -/
theorem discreteLaplaceBinaryTreeHistogram_accuracy_fin {d h : ℕ} (hd : d ≤ 2 ^ h)
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (H : Histogram (Fin (2 ^ h))) :
    (discreteLaplaceBinaryTreeHistogram h ε hε H).toOuterMeasure
        {T | ∃ t : Fin d,
          (((h : ℝ) + 1) / ε) *
              (Real.sqrt (8 * (max 1 h : ℕ) * Real.log (2 * d / β)) +
                4 * Real.log (2 * d / β)) <
            |(evalThreshold T (Fin.castLE hd t) : ℝ) -
              (trueThreshold (fun u => (H u : ℤ)) (Fin.castLE hd t) : ℝ)|} ≤
      ENNReal.ofReal β := by
  refine toOuterMeasure_exists_le_of_card _ _ fun hdpos hbig t => ?_
  simp only [Fintype.card_fin] at hdpos hbig ⊢
  have hL : 0 ≤ Real.log (2 * (d : ℝ) / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  have hmt : (Fin.castLE hd t).val + 1 ≤ 2 ^ h := by
    simp only [Fin.val_castLE]
    omega
  have htail := binaryTreeNoise_discreteLaplace_prefix_error_le hmt (((h : ℝ) + 1) / ε)
    (by positivity) hL (fun u => (H u : ℤ))
  simp only [evalThreshold, trueThreshold_eq_truePrefix]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hexp : 2 * Real.exp (-Real.log (2 * (d : ℝ) / β)) = β / d := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  exact hexp.le

/-- **Pure `(ε, 0)`-DP event-level continual binary counting** over `T = 2 ^ h` time steps (batch,
non-adaptive release of all `2 ^ h` running counts without a formal online causality predicate):
runs `discreteLaplaceBinaryTreeHistogram h ε hε` on `streamHistogram s` and decodes all cumulative
counts `evalThreshold T t`. -/
noncomputable def discreteLaplaceContinualCount (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (s : Fin (2 ^ h) → Bool) : PMF (Fin (2 ^ h) → ℤ) :=
  (discreteLaplaceBinaryTreeHistogram h ε hε (streamHistogram s)).map evalThreshold

/-- Specification equation for `discreteLaplaceContinualCount`. -/
theorem discreteLaplaceContinualCount_eq_map (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (s : Fin (2 ^ h) → Bool) :
    discreteLaplaceContinualCount h ε hε s =
      (discreteLaplaceBinaryTreeHistogram h ε hε (streamHistogram s)).map evalThreshold := by
  rfl

/-- **Event-level pure `(ε, 0)`-DP of `discreteLaplaceContinualCount`** under `HammingAdjacent`
for every height `h : ℕ` and `ε > 0`. -/
theorem differentiallyPrivate_discreteLaplaceContinualCount (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (discreteLaplaceContinualCount h ε hε) ε 0 :=
  ((differentiallyPrivate_discreteLaplaceBinaryTreeHistogram h hε).comp streamHistogram
    fun _ _ hadj => histogramAdjacent_streamHistogram hadj).map evalThreshold

/-- **Pointwise accuracy of `discreteLaplaceContinualCount`:** at any fixed step `t : Fin (2 ^ h)`,
for `ε > 0` and `β > 0`, the additive error exceeds
`((h + 1) / ε) * (√(8 * max 1 h * log (2 / β)) + 4 * log (2 / β))` with probability at most `β`. -/
theorem discreteLaplaceContinualCount_pointwise_accuracy (h : ℕ) {ε β : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (s : Fin (2 ^ h) → Bool) (t : Fin (2 ^ h)) :
    (discreteLaplaceContinualCount h ε hε s).toOuterMeasure
        {c | (((h : ℝ) + 1) / ε) *
              (Real.sqrt (8 * (max 1 h : ℕ) * Real.log (2 / β)) + 4 * Real.log (2 / β)) <
            |(c t : ℝ) - (streamPrefixCount s t : ℝ)|} ≤
      ENNReal.ofReal β := by
  by_cases hbig : 2 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans
      (ENNReal.one_le_ofReal.mpr (by linarith))
  push Not at hbig
  have hL : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  rw [discreteLaplaceContinualCount, PMF.toOuterMeasure_map_apply,
    continualCount_pointwise_preimage s t
      ((((h : ℝ) + 1) / ε) * (Real.sqrt (8 * (max 1 h : ℕ) * Real.log (2 / β)) +
        4 * Real.log (2 / β)) < ·)]
  have hmt : t.val + 1 ≤ 2 ^ h := Nat.succ_le_of_lt t.isLt
  have htail := binaryTreeNoise_discreteLaplace_prefix_error_le hmt (((h : ℝ) + 1) / ε)
    (by positivity) hL (fun u => (streamHistogram s u : ℤ))
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  exact le_rfl

/-- **Simultaneous accuracy of `discreteLaplaceContinualCount`:** across all `T = 2 ^ h` time steps
simultaneously, for `ε > 0` and `β > 0`, the maximum error exceeds
`((h + 1) / ε) * (√(8 * max 1 h * L) + 4 * L)` (`L = log (2 * 2 ^ h / β)`) with probability at
most `β`. -/
theorem discreteLaplaceContinualCount_accuracy (h : ℕ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (s : Fin (2 ^ h) → Bool) :
    (discreteLaplaceContinualCount h ε hε s).toOuterMeasure
        {c | ∃ t : Fin (2 ^ h),
          (((h : ℝ) + 1) / ε) *
              (Real.sqrt (8 * (max 1 h : ℕ) * Real.log (2 * (2 ^ h : ℕ) / β)) +
                4 * Real.log (2 * (2 ^ h : ℕ) / β)) <
            |(c t : ℝ) - (streamPrefixCount s t : ℝ)|} ≤
      ENNReal.ofReal β := by
  rw [discreteLaplaceContinualCount, PMF.toOuterMeasure_map_apply]
  have h := discreteLaplaceBinaryTreeHistogram_accuracy_fin (d := 2 ^ h) le_rfl hε hβ
    (streamHistogram s)
  simpa only [Fin.castLE_rfl, id_eq, trueThreshold_streamHistogram, Set.preimage_ofPred_eq] using h

/-- **Pure `(ε, 0)`-DP binary-tree threshold / CDF mechanism** for row-replacement datasets
`x : ι → Fin (2 ^ h)` (`0 < h`): adds independent `discreteLaplace (2 * h / ε)` noise to every
dyadic node sum of `rowCount x`, decodes all thresholds `evalThreshold`, and divides by `|ι|`. -/
noncomputable def discreteLaplaceBinaryTreeThresholds {ι : Type*} [Fintype ι] {h : ℕ}
    (hh : 0 < h) (ε : ℝ) (hε : 0 < ε) (x : ι → Fin (2 ^ h)) : PMF (Fin (2 ^ h) → ℝ) :=
  (binaryTreeNoise (discreteLaplace (2 * (h : ℝ) / ε) (by positivity))
    fun u => (rowCount x u : ℤ)).map fun T t => (evalThreshold T t : ℝ) / Fintype.card ι

/-- Specification equation for `discreteLaplaceBinaryTreeThresholds`. -/
theorem discreteLaplaceBinaryTreeThresholds_eq_map {ι : Type*} [Fintype ι] {h : ℕ}
    (hh : 0 < h) (ε : ℝ) (hε : 0 < ε) (x : ι → Fin (2 ^ h)) :
    discreteLaplaceBinaryTreeThresholds hh ε hε x =
      (binaryTreeNoise (discreteLaplace (2 * (h : ℝ) / ε) (by positivity))
        fun u => (rowCount x u : ℤ)).map fun T t => (evalThreshold T t : ℝ) / Fintype.card ι := by
  rfl

/-- **Pure `(ε, 0)`-DP of `discreteLaplaceBinaryTreeThresholds`** under `HammingAdjacent` for
every `0 < h` and `ε > 0`. -/
theorem differentiallyPrivate_discreteLaplaceBinaryTreeThresholds {ι : Type*} [Fintype ι]
    {h : ℕ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (discreteLaplaceBinaryTreeThresholds (ι := ι) hh ε hε) ε 0 := by
  have htree : DifferentiallyPrivate HammingAdjacent
      (fun x : ι → Fin (2 ^ h) =>
        binaryTreeNoise (discreteLaplace (2 * (h : ℝ) / ε) (by positivity))
          fun u => (rowCount x u : ℤ)) ε 0 := by
    refine DifferentiallyPrivate.of_apply_le fun x y hadj T => ?_
    refine (binaryTreeNoise_discreteLaplace_apply_le (2 * (h : ℝ) / ε) (by positivity)
      (fun u => (rowCount x u : ℤ)) (fun u => (rowCount y u : ℤ)) T).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
    have hsens := sum_abs_dyadicNodeSum_rowCount_le_of_hammingAdjacent hadj
    have hden : 0 < 2 * (h : ℝ) / ε := by positivity
    rw [div_le_iff₀ hden]
    calc ∑ v : CompleteBinaryTree.Node h,
            |((dyadicNodeSum (fun u => (rowCount x u : ℤ)) v : ℝ) -
              (dyadicNodeSum (fun u => (rowCount y u : ℤ)) v : ℝ))|
        ≤ 2 * (h : ℝ) := hsens
      _ = ε * (2 * (h : ℝ) / ε) := by field_simp [hε.ne']
  exact htree.map _

/-- **Simultaneous threshold accuracy of `discreteLaplaceBinaryTreeThresholds` on `Fin d`
(`d ≤ 2 ^ h`):** on a nonempty dataset `x : ι → Fin d` embedded into `Fin (2 ^ h)` (`0 < h`),
with `L = log (2 * d / β)`, all `d` threshold counting queries are answered simultaneously within
`(2 * h / (ε * |ι|)) * (√(8 * h * L) + 4 * L)` except with probability at most `β`. -/
theorem discreteLaplaceBinaryTreeThresholds_accuracy_fin {ι : Type*} [Fintype ι] [Nonempty ι]
    {d h : ℕ} (hh : 0 < h) (hd : d ≤ 2 ^ h) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x : ι → Fin d) :
    (discreteLaplaceBinaryTreeThresholds hh ε hε fun i => Fin.castLE hd (x i)).toOuterMeasure
        {a | ∃ t : Fin d,
          (2 * (h : ℝ) / (ε * Fintype.card ι)) *
              (Real.sqrt (8 * (h : ℝ) * Real.log (2 * d / β)) + 4 * Real.log (2 * d / β)) <
            |a (Fin.castLE hd t) - thresholdCountingQuery x t|} ≤
      ENNReal.ofReal β := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set r := (2 * (h : ℝ) / ε) *
      (Real.sqrt (8 * (h : ℝ) * Real.log (2 * d / β)) + 4 * Real.log (2 * d / β))
  have hr_eq : (2 * (h : ℝ) / (ε * Fintype.card ι)) *
      (Real.sqrt (8 * (h : ℝ) * Real.log (2 * d / β)) + 4 * Real.log (2 * d / β)) =
      r / Fintype.card ι := by
    simp only [r]
    ring
  rw [discreteLaplaceBinaryTreeThresholds, hr_eq]
  refine binaryTreeNoise_thresholds_accuracy_fin hd _ (· < ·)
    (fun _ => div_lt_div_iff_of_pos_right hn) x fun hdpos hbig t => ?_
  have hL : 0 ≤ Real.log (2 * (d : ℝ) / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  have hmt : (Fin.castLE hd t).val + 1 ≤ 2 ^ h := by
    simp only [Fin.val_castLE]
    omega
  have hmax : ((max 1 h : ℕ) : ℝ) = (h : ℝ) := by rw [Nat.max_eq_right hh]
  have htail := binaryTreeNoise_discreteLaplace_prefix_error_le hmt (2 * (h : ℝ) / ε)
    (by positivity) hL (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
  rw [hmax] at htail
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  exact le_rfl

/-- **Simultaneous threshold accuracy of `discreteLaplaceBinaryTreeThresholds` on `Fin (2 ^ h)`:**
all `2 ^ h` threshold counting queries are answered simultaneously within
`(2 * h / (ε * |ι|)) * (√(8 * h * L) + 4 * L)` (`L = log (2 * 2 ^ h / β)`) except with probability
at most `β`. -/
theorem discreteLaplaceBinaryTreeThresholds_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : ℕ} (hh : 0 < h) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (x : ι → Fin (2 ^ h)) :
    (discreteLaplaceBinaryTreeThresholds hh ε hε x).toOuterMeasure
        {a | ∃ t : Fin (2 ^ h),
          (2 * (h : ℝ) / (ε * Fintype.card ι)) *
              (Real.sqrt (8 * (h : ℝ) * Real.log (2 * (2 ^ h : ℕ) / β)) +
                4 * Real.log (2 * (2 ^ h : ℕ) / β)) <
            |a t - thresholdCountingQuery x t|} ≤
      ENNReal.ofReal β := by
  simpa only [Fin.castLE_rfl, id_eq] using
    discreteLaplaceBinaryTreeThresholds_accuracy_fin hh (d := 2 ^ h) le_rfl hε hβ x

/-- **Simultaneous range-query accuracy of `discreteLaplaceBinaryTreeThresholds` on `Fin d`
(`d ≤ 2 ^ h`):** decoding interval range queries `[a, b]` on `Fin d` via `rangeOfThresholds`
answers all `d²` range queries simultaneously within `2×` the simultaneous threshold error
(`log (2 * d / β)` union-bound factor) except with probability at most `β`. -/
theorem discreteLaplaceBinaryTreeThresholds_range_accuracy_fin {ι : Type*} [Fintype ι] [Nonempty ι]
    {d h : ℕ} (hh : 0 < h) (hd : d ≤ 2 ^ h) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x : ι → Fin d) :
    (discreteLaplaceBinaryTreeThresholds hh ε hε fun i => Fin.castLE hd (x i)).toOuterMeasure
        {ans | ∃ a b : Fin d,
          2 * ((2 * (h : ℝ) / (ε * Fintype.card ι)) *
              (Real.sqrt (8 * (h : ℝ) * Real.log (2 * d / β)) + 4 * Real.log (2 * d / β))) <
            |rangeOfThresholds (fun t : Fin d => ans (Fin.castLE hd t)) a b -
              rangeCountingQuery x a b|} ≤
      ENNReal.ofReal β := by
  refine ((discreteLaplaceBinaryTreeThresholds hh ε hε fun i =>
    Fin.castLE hd (x i)).toOuterMeasure.mono fun ans hans => ?_).trans
    (discreteLaplaceBinaryTreeThresholds_accuracy_fin hh hd hε hβ x)
  simp only [Set.mem_ofPred_eq, ← rangeOfThresholds_thresholdCountingQuery] at hans ⊢
  exact exists_threshold_lt_of_exists_range_lt hans

/-- **Simultaneous range-query accuracy of `discreteLaplaceBinaryTreeThresholds`:** decoding
interval range queries `[a, b]` via `rangeOfThresholds` answers all `(2 ^ h)²` range queries
simultaneously within `2×` the simultaneous threshold error except with probability at most `β`. -/
theorem discreteLaplaceBinaryTreeThresholds_range_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : ℕ} (hh : 0 < h) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (x : ι → Fin (2 ^ h)) :
    (discreteLaplaceBinaryTreeThresholds hh ε hε x).toOuterMeasure
        {ans | ∃ a b : Fin (2 ^ h),
          2 * ((2 * (h : ℝ) / (ε * Fintype.card ι)) *
              (Real.sqrt (8 * (h : ℝ) * Real.log (2 * (2 ^ h : ℕ) / β)) +
                4 * Real.log (2 * (2 ^ h : ℕ) / β))) <
            |rangeOfThresholds ans a b - rangeCountingQuery x a b|} ≤
      ENNReal.ofReal β := by
  simpa only [Fin.castLE_rfl, id_eq] using
    discreteLaplaceBinaryTreeThresholds_range_accuracy_fin hh (d := 2 ^ h) le_rfl hε hβ x

end PureDPBinaryTree

section ZCDPBinaryTree

/-- **Sub-Gaussian prefix-error tail for `binaryTreeNoise (discreteGaussian σ hσ 0)`:** for every
`m ≤ 2 ^ h`, `σ > 0`, and `r ≥ 0`, the decoded prefix sum error is at least `r` with probability
at most `2 * exp (-r² / (2 * σ² * max 1 h))`. -/
theorem binaryTreeNoise_discreteGaussian_prefix_error_le {h m : ℕ} (hm : m ≤ 2 ^ h)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) (f : Fin (2 ^ h) → ℤ) :
    (binaryTreeNoise (discreteGaussian σ hσ 0) f).toOuterMeasure
        {T | r ≤ |(evalPrefix T m : ℝ) - (truePrefix f m : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-r ^ 2 / (2 * σ ^ 2 * (max 1 h : ℕ)))) := by
  rw [binaryTreeNoise_eq_map, PMF.toOuterMeasure_map_apply]
  let w : CompleteBinaryTree.Node h → ℝ := fun v => if v.inPrefix m then 1 else 0
  have hpre :
      (fun z : CompleteBinaryTree.Node h → ℤ => fun v => dyadicNodeSum f v + z v) ⁻¹'
          {T | r ≤ |(evalPrefix T m : ℝ) - (truePrefix f m : ℝ)|} =
        {z : CompleteBinaryTree.Node h → ℤ |
          r ≤ |∑ v : CompleteBinaryTree.Node h, w v * (z v : ℝ)|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, evalPrefix_add_sub_truePrefix hm f z, w]
  rw [hpre]
  rcases (Finset.sum_nonneg fun v _ => sq_nonneg (w v)).eq_or_lt with h0 | hpos
  · rcases hr.eq_or_lt with rfl | hrpos
    · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
      simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
      exact ENNReal.one_le_ofReal.mpr (by norm_num)
    · have hzero : ∀ v : CompleteBinaryTree.Node h, w v = 0 := fun v => sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h0.symm v (Finset.mem_univ v))
      have hempty :
          {z : CompleteBinaryTree.Node h → ℤ |
            r ≤ |∑ v : CompleteBinaryTree.Node h, w v * (z v : ℝ)|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => by
          change r ≤ |∑ v : CompleteBinaryTree.Node h, w v * (z v : ℝ)| at hz
          simp only [hzero, zero_mul, Finset.sum_const_zero, abs_zero] at hz
          linarith
      rw [hempty, MeasureTheory.measure_empty]
      exact zero_le
  · simp_rw [discreteGaussian_eq_discreteGaussianInt]
    have htail := Cslib.ForMathlib.ZLattice.piFintype_discreteGaussianInt_abs_sum_mul_ge_le
      (σ * Real.sqrt (2 * Real.pi)) (by positivity) w hr
    refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
    have hV : ∑ v : CompleteBinaryTree.Node h, w v ^ 2 ≤ ((max 1 h : ℕ) : ℝ) :=
      sum_inPrefix_indicator_sq_le hm
    have hwidth : (σ * Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi * σ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hwidth]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp1 : -Real.pi * r ^ 2 / (2 * Real.pi * σ ^ 2 * ∑ v, w v ^ 2) =
        -r ^ 2 / (2 * σ ^ 2 * ∑ v, w v ^ 2) := by
      field_simp [hpi]
    rw [hexp1]
    have hden1 : 0 < 2 * σ ^ 2 * ∑ v : CompleteBinaryTree.Node h, w v ^ 2 := by positivity
    have hden_le : 2 * σ ^ 2 * ∑ v : CompleteBinaryTree.Node h, w v ^ 2 ≤
        2 * σ ^ 2 * ((max 1 h : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) hden1 hden_le

/-- **`ρ`-zCDP discrete-Gaussian binary-tree histogram mechanism** under add/remove
`HistogramAdjacent` on `Fin (2 ^ h)`: adds independent `N_ℤ(0, (h + 1) / (2 ρ))` noise to every
dyadic node. -/
noncomputable def discreteGaussianBinaryTreeHistogram (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (H : Histogram (Fin (2 ^ h))) : PMF (CompleteBinaryTree.Node h → ℤ) :=
  binaryTreeNoise (discreteGaussian (Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) (by positivity) 0)
    fun u => (H u : ℤ)

/-- Defining equation for `discreteGaussianBinaryTreeHistogram`. -/
theorem discreteGaussianBinaryTreeHistogram_eq (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (H : Histogram (Fin (2 ^ h))) :
    discreteGaussianBinaryTreeHistogram h ρ hρ H =
      binaryTreeNoise (discreteGaussian (Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) (by positivity) 0)
        fun u => (H u : ℤ) := by
  rfl

/-- **`ρ`-zCDP of `discreteGaussianBinaryTreeHistogram`** under add/remove `HistogramAdjacent` for
every height `h : ℕ` and `ρ > 0`. -/
theorem zeroConcentratedDP_discreteGaussianBinaryTreeHistogram (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ZeroConcentratedDP HistogramAdjacent (discreteGaussianBinaryTreeHistogram h ρ hρ) ρ := by
  have hσ : 0 < Real.sqrt (((h : ℝ) + 1) / (2 * ρ)) := by positivity
  have hiso := zeroConcentratedDP_piFintype_discreteGaussian_isotropic
    (Adj := HistogramAdjacent)
    (q := fun H : Histogram (Fin (2 ^ h)) => dyadicNodeSum fun u => (H u : ℤ))
    (σ := Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) (Δ := Real.sqrt ((h : ℝ) + 1)) hσ
    fun h₁ h₂ hadj => by
      rw [Real.sq_sqrt (by positivity)]
      exact sum_sq_dyadicNodeSum_le_of_histogramAdjacent hadj
  have hρ_eq : (Real.sqrt ((h : ℝ) + 1)) ^ 2 / (2 * (Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) ^ 2) =
      ρ := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hh1 : (h : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hh1, hρ.ne']
  rw [hρ_eq] at hiso
  exact hiso

/-- **Simultaneous accuracy of `discreteGaussianBinaryTreeHistogram` on `Fin d` (`d ≤ 2 ^ h`):**
for `ρ > 0` and `β > 0`, all `d` threshold sums are answered simultaneously within
`√(max 1 h * (h + 1) * log (2 * d / β) / ρ)` except with probability at most `β`. -/
theorem discreteGaussianBinaryTreeHistogram_accuracy_fin {d h : ℕ} (hd : d ≤ 2 ^ h)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (H : Histogram (Fin (2 ^ h))) :
    (discreteGaussianBinaryTreeHistogram h ρ hρ H).toOuterMeasure
        {T | ∃ t : Fin d,
          Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 * d / β) / ρ) ≤
            |(evalThreshold T (Fin.castLE hd t) : ℝ) -
              (trueThreshold (fun u => (H u : ℤ)) (Fin.castLE hd t) : ℝ)|} ≤
      ENNReal.ofReal β := by
  refine toOuterMeasure_exists_le_of_card _ _ fun hdpos hbig t => ?_
  simp only [Fintype.card_fin] at hdpos hbig ⊢
  have hL : 0 ≤ Real.log (2 * (d : ℝ) / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  have hmt : (Fin.castLE hd t).val + 1 ≤ 2 ^ h := by
    simp only [Fin.val_castLE]
    omega
  have htail := binaryTreeNoise_discreteGaussian_prefix_error_le hmt
    (σ := Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) (by positivity)
    (r := Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 * d / β) / ρ)) (by positivity)
    (fun u => (H u : ℤ))
  simp only [evalThreshold, trueThreshold_eq_truePrefix]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm_pos : (0 : ℝ) < (max 1 h : ℕ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 h)
  have hrad :
      -(Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 * d / β) / ρ)) ^ 2 /
          (2 * (Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) ^ 2 * (max 1 h : ℕ)) =
        -Real.log (2 * (d : ℝ) / β) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hh1 : (h : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hh1, hρ.ne', hm_pos.ne']
  rw [hrad, Real.exp_neg, Real.exp_log (by positivity)]
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  field_simp
  exact le_rfl

/-- **`ρ`-zCDP event-level continual binary counting** over `T = 2 ^ h` time steps (batch,
non-adaptive release of all `2 ^ h` running counts without a formal online causality predicate):
runs `discreteGaussianBinaryTreeHistogram h ρ hρ` on `streamHistogram s` and decodes all cumulative
counts `evalThreshold T t`. -/
noncomputable def discreteGaussianContinualCount (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (s : Fin (2 ^ h) → Bool) : PMF (Fin (2 ^ h) → ℤ) :=
  (discreteGaussianBinaryTreeHistogram h ρ hρ (streamHistogram s)).map evalThreshold

/-- Specification equation for `discreteGaussianContinualCount`. -/
theorem discreteGaussianContinualCount_eq_map (h : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (s : Fin (2 ^ h) → Bool) :
    discreteGaussianContinualCount h ρ hρ s =
      (discreteGaussianBinaryTreeHistogram h ρ hρ (streamHistogram s)).map evalThreshold := by
  rfl

/-- **Event-level `ρ`-zCDP of `discreteGaussianContinualCount`** under `HammingAdjacent` for every
height `h : ℕ` and `ρ > 0`. -/
theorem zeroConcentratedDP_discreteGaussianContinualCount (h : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ZeroConcentratedDP HammingAdjacent (discreteGaussianContinualCount h ρ hρ) ρ :=
  ((zeroConcentratedDP_discreteGaussianBinaryTreeHistogram h hρ).comp streamHistogram
    fun _ _ hadj => histogramAdjacent_streamHistogram hadj).map evalThreshold

/-- **Pointwise accuracy of `discreteGaussianContinualCount`:** at any fixed step `t : Fin (2 ^ h)`,
for `ρ > 0` and `β > 0`, the additive error is at least
`√(max 1 h * (h + 1) * log (2 / β) / ρ)` with probability at most `β`. -/
theorem discreteGaussianContinualCount_pointwise_accuracy (h : ℕ) {ρ β : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) (s : Fin (2 ^ h) → Bool) (t : Fin (2 ^ h)) :
    (discreteGaussianContinualCount h ρ hρ s).toOuterMeasure
        {c | Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 / β) / ρ) ≤
            |(c t : ℝ) - (streamPrefixCount s t : ℝ)|} ≤
      ENNReal.ofReal β := by
  by_cases hbig : 2 < β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans
      (ENNReal.one_le_ofReal.mpr (by linarith))
  push Not at hbig
  have hL : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  rw [discreteGaussianContinualCount, PMF.toOuterMeasure_map_apply,
    continualCount_pointwise_preimage s t
      (Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 / β) / ρ) ≤ ·)]
  have hmt : t.val + 1 ≤ 2 ^ h := Nat.succ_le_of_lt t.isLt
  have htail := binaryTreeNoise_discreteGaussian_prefix_error_le hmt
    (σ := Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) (by positivity)
    (r := Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 / β) / ρ)) (by positivity)
    (fun u => (streamHistogram s u : ℤ))
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm_pos : (0 : ℝ) < (max 1 h : ℕ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 h)
  have hrad :
      -(Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 / β) / ρ)) ^ 2 /
          (2 * (Real.sqrt (((h : ℝ) + 1) / (2 * ρ))) ^ 2 * (max 1 h : ℕ)) =
        -Real.log (2 / β) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hh1 : (h : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hh1, hρ.ne', hm_pos.ne']
  rw [hrad, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  exact le_rfl

/-- **Simultaneous accuracy of `discreteGaussianContinualCount`:** across all `T = 2 ^ h` time steps
simultaneously, for `ρ > 0` and `β > 0`, the maximum error is at least
`√(max 1 h * (h + 1) * log (2 * 2 ^ h / β) / ρ)` with probability at most `β`. -/
theorem discreteGaussianContinualCount_accuracy (h : ℕ) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (s : Fin (2 ^ h) → Bool) :
    (discreteGaussianContinualCount h ρ hρ s).toOuterMeasure
        {c | ∃ t : Fin (2 ^ h),
          Real.sqrt ((max 1 h : ℕ) * ((h : ℝ) + 1) * Real.log (2 * (2 ^ h : ℕ) / β) / ρ) ≤
            |(c t : ℝ) - (streamPrefixCount s t : ℝ)|} ≤
      ENNReal.ofReal β := by
  rw [discreteGaussianContinualCount, PMF.toOuterMeasure_map_apply]
  have h := discreteGaussianBinaryTreeHistogram_accuracy_fin (d := 2 ^ h) le_rfl hρ hβ
    (streamHistogram s)
  simpa only [Fin.castLE_rfl, id_eq, trueThreshold_streamHistogram, Set.preimage_ofPred_eq] using h

/-- **`ρ`-zCDP discrete-Gaussian binary-tree threshold / CDF mechanism** for row-replacement
datasets `x : ι → Fin (2 ^ h)` (`0 < h`): adds independent `N_ℤ(0, h / ρ)` noise to every dyadic
node sum of `rowCount x`, decodes all thresholds `evalThreshold`, and divides by `|ι|`. -/
noncomputable def discreteGaussianBinaryTreeThresholds {ι : Type*} [Fintype ι] {h : ℕ}
    (hh : 0 < h) (ρ : ℝ) (hρ : 0 < ρ) (x : ι → Fin (2 ^ h)) : PMF (Fin (2 ^ h) → ℝ) :=
  (binaryTreeNoise (discreteGaussian (Real.sqrt ((h : ℝ) / ρ)) (by positivity) 0)
    fun u => (rowCount x u : ℤ)).map fun T t => (evalThreshold T t : ℝ) / Fintype.card ι

/-- Specification equation for `discreteGaussianBinaryTreeThresholds`. -/
theorem discreteGaussianBinaryTreeThresholds_eq_map {ι : Type*} [Fintype ι] {h : ℕ}
    (hh : 0 < h) (ρ : ℝ) (hρ : 0 < ρ) (x : ι → Fin (2 ^ h)) :
    discreteGaussianBinaryTreeThresholds hh ρ hρ x =
      (binaryTreeNoise (discreteGaussian (Real.sqrt ((h : ℝ) / ρ)) (by positivity) 0)
        fun u => (rowCount x u : ℤ)).map fun T t => (evalThreshold T t : ℝ) / Fintype.card ι := by
  rfl

/-- **`ρ`-zCDP of `discreteGaussianBinaryTreeThresholds`** under `HammingAdjacent` for every
`0 < h` and `ρ > 0`. -/
theorem zeroConcentratedDP_discreteGaussianBinaryTreeThresholds {ι : Type*} [Fintype ι]
    {h : ℕ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ) :
    ZeroConcentratedDP HammingAdjacent
      (discreteGaussianBinaryTreeThresholds (ι := ι) hh ρ hρ) ρ := by
  have hσ : 0 < Real.sqrt ((h : ℝ) / ρ) := by positivity
  have htree := zeroConcentratedDP_piFintype_discreteGaussian_isotropic
    (Adj := HammingAdjacent)
    (q := fun x : ι → Fin (2 ^ h) => dyadicNodeSum fun u => (rowCount x u : ℤ))
    (σ := Real.sqrt ((h : ℝ) / ρ)) (Δ := Real.sqrt (2 * (h : ℝ))) hσ
    fun x y hadj => by
      rw [Real.sq_sqrt (by positivity)]
      exact sum_sq_dyadicNodeSum_rowCount_le_of_hammingAdjacent hadj
  have hρ_eq : (Real.sqrt (2 * (h : ℝ))) ^ 2 / (2 * (Real.sqrt ((h : ℝ) / ρ)) ^ 2) = ρ := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    field_simp [hhR, hρ.ne']
  rw [hρ_eq] at htree
  exact htree.map _

/-- **Calibrated `(ε, δ)`-DP corollary for `discreteGaussianBinaryTreeThresholds`** via
`zcdpBudgetOfApproxDP`: for `0 < ε` and `0 < δ ≤ 1`, running with
`ρ = zcdpBudgetOfApproxDP ε δ` yields `(ε, ofReal δ)`-DP under `HammingAdjacent`. -/
theorem differentiallyPrivate_discreteGaussianBinaryTreeThresholds_approx {ι : Type*} [Fintype ι]
    {h : ℕ} (hh : 0 < h) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    DifferentiallyPrivate HammingAdjacent
      (discreteGaussianBinaryTreeThresholds (ι := ι) hh
        (zcdpBudgetOfApproxDP ε δ) (zcdpBudgetOfApproxDP_pos hε hδ0 hδ1))
      ε (ENNReal.ofReal δ) :=
  (zeroConcentratedDP_discreteGaussianBinaryTreeThresholds hh
    (zcdpBudgetOfApproxDP_pos hε hδ0 hδ1)).differentiallyPrivate_of_zcdpBudgetOfApproxDP
      hε.le hδ0

/-- **Simultaneous threshold accuracy of `discreteGaussianBinaryTreeThresholds` on `Fin d`
(`d ≤ 2 ^ h`):** on a nonempty dataset `x : ι → Fin d` embedded into `Fin (2 ^ h)` (`0 < h`),
all `d` threshold counting queries are answered simultaneously within
`h * √(2 * log (2 * d / β)) / (√ρ * |ι|)` except with probability at most `β`. -/
theorem discreteGaussianBinaryTreeThresholds_accuracy_fin {ι : Type*} [Fintype ι] [Nonempty ι]
    {d h : ℕ} (hh : 0 < h) (hd : d ≤ 2 ^ h) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (x : ι → Fin d) :
    (discreteGaussianBinaryTreeThresholds hh ρ hρ fun i => Fin.castLE hd (x i)).toOuterMeasure
        {a | ∃ t : Fin d,
          (h : ℝ) * Real.sqrt (2 * Real.log (2 * d / β)) / (Real.sqrt ρ * Fintype.card ι) ≤
            |a (Fin.castLE hd t) - thresholdCountingQuery x t|} ≤
      ENNReal.ofReal β := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set r := (h : ℝ) * Real.sqrt (2 * Real.log (2 * (d : ℝ) / β)) / Real.sqrt ρ
  have hr_eq : (h : ℝ) * Real.sqrt (2 * Real.log (2 * d / β)) / (Real.sqrt ρ * Fintype.card ι) =
      r / Fintype.card ι := by
    simp only [r, div_div]
  rw [discreteGaussianBinaryTreeThresholds, hr_eq]
  refine binaryTreeNoise_thresholds_accuracy_fin hd _ (· ≤ ·)
    (fun _ => div_le_div_iff_of_pos_right hn) x fun hdpos hbig t => ?_
  have hL : 0 ≤ Real.log (2 * (d : ℝ) / β) := Real.log_nonneg ((one_le_div hβ).mpr hbig)
  have hmt : (Fin.castLE hd t).val + 1 ≤ 2 ^ h := by
    simp only [Fin.val_castLE]
    omega
  have htail := binaryTreeNoise_discreteGaussian_prefix_error_le hmt
    (σ := Real.sqrt ((h : ℝ) / ρ)) (by positivity) (r := r) (by positivity)
    (fun u => (rowCount (fun i => Fin.castLE hd (x i)) u : ℤ))
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have hhR : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hmax : ((max 1 h : ℕ) : ℝ) = (h : ℝ) := by rw [Nat.max_eq_right hh]
  have hrad : -r ^ 2 / (2 * (Real.sqrt ((h : ℝ) / ρ)) ^ 2 * (max 1 h : ℕ)) =
      -Real.log (2 * (d : ℝ) / β) := by
    simp only [r, hmax, div_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (2 * (d : ℝ) / β)),
      Real.sq_sqrt hρ.le, Real.sq_sqrt (by positivity : 0 ≤ (h : ℝ) / ρ)]
    field_simp [hhR, hρ.ne']
  rw [hrad, Real.exp_neg, Real.exp_log (by positivity)]
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  field_simp
  exact le_rfl

/-- **Simultaneous threshold accuracy of `discreteGaussianBinaryTreeThresholds` on `Fin (2 ^ h)`:**
all `2 ^ h` threshold counting queries are answered simultaneously within
`h * √(2 * log (2 * 2 ^ h / β)) / (√ρ * |ι|)` except with probability at most `β`. -/
theorem discreteGaussianBinaryTreeThresholds_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : ℕ} (hh : 0 < h) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (x : ι → Fin (2 ^ h)) :
    (discreteGaussianBinaryTreeThresholds hh ρ hρ x).toOuterMeasure
        {a | ∃ t : Fin (2 ^ h),
          (h : ℝ) * Real.sqrt (2 * Real.log (2 * (2 ^ h : ℕ) / β)) /
              (Real.sqrt ρ * Fintype.card ι) ≤
            |a t - thresholdCountingQuery x t|} ≤
      ENNReal.ofReal β := by
  simpa only [Fin.castLE_rfl, id_eq] using
    discreteGaussianBinaryTreeThresholds_accuracy_fin hh (d := 2 ^ h) le_rfl hρ hβ x

/-- **Simultaneous range-query accuracy of `discreteGaussianBinaryTreeThresholds` on `Fin d`
(`d ≤ 2 ^ h`):** decoding interval range queries `[a, b]` on `Fin d` via `rangeOfThresholds`
answers all `d²` range queries simultaneously within `2 * h * √(2 * log (2 * d / β)) / (√ρ * |ι|)`
except with probability at most `β`. -/
theorem discreteGaussianBinaryTreeThresholds_range_accuracy_fin {ι : Type*} [Fintype ι]
    [Nonempty ι] {d h : ℕ} (hh : 0 < h) (hd : d ≤ 2 ^ h) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (x : ι → Fin d) :
    (discreteGaussianBinaryTreeThresholds hh ρ hρ fun i => Fin.castLE hd (x i)).toOuterMeasure
        {ans | ∃ a b : Fin d,
          2 * ((h : ℝ) * Real.sqrt (2 * Real.log (2 * d / β)) /
              (Real.sqrt ρ * Fintype.card ι)) ≤
            |rangeOfThresholds (fun t : Fin d => ans (Fin.castLE hd t)) a b -
              rangeCountingQuery x a b|} ≤
      ENNReal.ofReal β := by
  refine ((discreteGaussianBinaryTreeThresholds hh ρ hρ fun i =>
    Fin.castLE hd (x i)).toOuterMeasure.mono fun ans hans => ?_).trans
    (discreteGaussianBinaryTreeThresholds_accuracy_fin hh hd hρ hβ x)
  simp only [Set.mem_ofPred_eq, ← rangeOfThresholds_thresholdCountingQuery] at hans ⊢
  exact exists_threshold_le_of_exists_range_le hans

/-- **Simultaneous range-query accuracy of `discreteGaussianBinaryTreeThresholds`:** decoding
interval range queries `[a, b]` via `rangeOfThresholds` answers all `(2 ^ h)²` range queries
simultaneously within `2 * h * √(2 * log (2 * 2 ^ h / β)) / (√ρ * |ι|)` except with probability at
most `β`. -/
theorem discreteGaussianBinaryTreeThresholds_range_accuracy {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : ℕ} (hh : 0 < h) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (x : ι → Fin (2 ^ h)) :
    (discreteGaussianBinaryTreeThresholds hh ρ hρ x).toOuterMeasure
        {ans | ∃ a b : Fin (2 ^ h),
          2 * ((h : ℝ) * Real.sqrt (2 * Real.log (2 * (2 ^ h : ℕ) / β)) /
              (Real.sqrt ρ * Fintype.card ι)) ≤
            |rangeOfThresholds ans a b - rangeCountingQuery x a b|} ≤
      ENNReal.ofReal β := by
  simpa only [Fin.castLE_rfl, id_eq] using
    discreteGaussianBinaryTreeThresholds_range_accuracy_fin hh (d := 2 ^ h) le_rfl hρ hβ x

end ZCDPBinaryTree

section Witnesses

/-- Combinatorial non-vacuity witness at `h = 3` (`Fin (2 ^ 3)`): dyadic prefix reconstruction for
`m = 6` and `m = 7`, node-count bounds for `m = 6` and `m = 8`, and all three branches of
`rangeOfThresholds` (`[2, 6] = 25`, `[0, 3] = 10`, and empty `[5, 2] = 0`). -/
private example :
    let f : Fin (2 ^ 3) → ℤ := fun i => (i.val : ℤ) + 1
    let th : Fin (2 ^ 3) → ℝ := fun t => (trueThreshold f t : ℝ)
    (∑ v : CompleteBinaryTree.Node 3 with v.inPrefix 6, dyadicNodeSum f v) = truePrefix f 6 ∧
    (∑ v : CompleteBinaryTree.Node 3 with v.inPrefix 7, dyadicNodeSum f v) = truePrefix f 7 ∧
    (Finset.univ.filter fun v : CompleteBinaryTree.Node 3 => v.inPrefix 6).card ≤ 3 ∧
    (Finset.univ.filter fun v : CompleteBinaryTree.Node 3 => v.inPrefix (2 ^ 3)).card = 1 ∧
    rangeOfThresholds th ⟨2, by omega⟩ ⟨6, by omega⟩ = 25 ∧
    rangeOfThresholds th ⟨0, by omega⟩ ⟨3, by omega⟩ = 10 ∧
    rangeOfThresholds th ⟨5, by omega⟩ ⟨2, by omega⟩ = 0 := by
  intro f th
  refine ⟨sum_dyadicNodeSum_inPrefix (by norm_num) f,
    sum_dyadicNodeSum_inPrefix (by norm_num) f,
    CompleteBinaryTree.Node.card_inPrefix_le_of_lt (by norm_num),
    CompleteBinaryTree.Node.card_inPrefix_two_pow 3, ?_, ?_, ?_⟩
  · simp only [rangeOfThresholds, th, trueThreshold, Fin.le_def, f]
    have h1 : (∑ x : Fin (2 ^ 3) with x.val ≤ 6, ((x.val : ℤ) + 1)) = 28 := by decide
    have h2 : (∑ x : Fin (2 ^ 3) with x.val ≤ 1, ((x.val : ℤ) + 1)) = 3 := by decide
    have hsub : ((∑ x : Fin (2 ^ 3) with x.val ≤ 6, ((x.val : ℤ) + 1) : ℤ) : ℝ) -
        ((∑ x : Fin (2 ^ 3) with x.val ≤ 1, ((x.val : ℤ) + 1) : ℤ) : ℝ) = 25 := by
      rw [h1, h2]
      norm_num
    simpa using hsub
  · simp only [rangeOfThresholds, th, trueThreshold, Fin.le_def, f]
    have h3 : (∑ x : Fin (2 ^ 3) with x.val ≤ 3, ((x.val : ℤ) + 1)) = 10 := by decide
    have hval : ((∑ x : Fin (2 ^ 3) with x.val ≤ 3, ((x.val : ℤ) + 1) : ℤ) : ℝ) = 10 := by
      rw [h3]
      norm_num
    simpa using hval
  · simp [rangeOfThresholds, Fin.le_def]

/-- Concrete non-vacuity witness for pure `(1, 0)`-DP binary-tree release (`h = 2`, `ε = 1`,
`β = 1 / 2`): histogram privacy and embedded `Fin 3` / `Fin 0` accuracy, plus threshold privacy
and simultaneous range error at most `1 / 2` on `n = 1000` records. -/
private example (H : Histogram (Fin (2 ^ 2))) (x : Fin 1000 → Fin (2 ^ 2)) :
    DifferentiallyPrivate HistogramAdjacent
      (discreteLaplaceBinaryTreeHistogram 2 1 zero_lt_one) 1 0 ∧
    (discreteLaplaceBinaryTreeHistogram 2 1 zero_lt_one H).toOuterMeasure
        {T | ∃ t : Fin 3, 72 < |(evalThreshold T (Fin.castLE (by norm_num) t) : ℝ) -
          (trueThreshold (fun u => (H u : ℤ)) (Fin.castLE (by norm_num) t) : ℝ)|} ≤
      ENNReal.ofReal (1 / 2) ∧
    (discreteLaplaceBinaryTreeHistogram 2 1 zero_lt_one H).toOuterMeasure
        {T | ∃ t : Fin 0, (0 : ℝ) < |(evalThreshold T (Fin.castLE (by norm_num) t) : ℝ) -
          (trueThreshold (fun u => (H u : ℤ)) (Fin.castLE (by norm_num) t) : ℝ)|} ≤
      ENNReal.ofReal (1 / 2) ∧
    DifferentiallyPrivate HammingAdjacent
      (discreteLaplaceBinaryTreeThresholds (ι := Fin 1000) (h := 2) (by norm_num) 1 zero_lt_one)
      1 0 ∧
    (discreteLaplaceBinaryTreeThresholds (ι := Fin 1000) (h := 2)
      (by norm_num) 1 zero_lt_one x).toOuterMeasure
        {ans | ∃ a b : Fin (2 ^ 2),
          (1 / 2 : ℝ) < |rangeOfThresholds ans a b - rangeCountingQuery x a b|} ≤
      ENNReal.ofReal (1 / 2) := by
  refine ⟨differentiallyPrivate_discreteLaplaceBinaryTreeHistogram 2 zero_lt_one, ?_, ?_,
    differentiallyPrivate_discreteLaplaceBinaryTreeThresholds (by norm_num) zero_lt_one, ?_⟩
  · have hlog3 : Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ)) ≤ 4 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have hsqrt3 : Real.sqrt (8 * (max 1 2 : ℕ) * Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ))) ≤ 8 := by
      rw [Real.sqrt_le_iff]
      norm_num
      nlinarith
    have herr3 : (((2 : ℕ) : ℝ) + 1) / 1 *
        (Real.sqrt (8 * (max 1 2 : ℕ) * Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ))) +
          4 * Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ))) ≤ 72 := by
      have hc : (((2 : ℕ) : ℝ) + 1) / 1 = 3 := by norm_num
      rw [hc]
      nlinarith
    refine ((discreteLaplaceBinaryTreeHistogram 2 1 zero_lt_one H).toOuterMeasure.mono ?_).trans
      (discreteLaplaceBinaryTreeHistogram_accuracy_fin (d := 3) (by norm_num) zero_lt_one
        (by norm_num) H)
    rintro T ⟨t, ht⟩
    exact ⟨t, herr3.trans_lt ht⟩
  · refine ((discreteLaplaceBinaryTreeHistogram 2 1 zero_lt_one H).toOuterMeasure.mono ?_).trans
      (discreteLaplaceBinaryTreeHistogram_accuracy_fin (d := 0) (by norm_num) zero_lt_one
        (by norm_num) H)
    rintro T ⟨t, _⟩
    exact Fin.elim0 t
  · have hlog : Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ)) ≤ 4 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have hsqrt : Real.sqrt (8 * (2 : ℝ) * Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ))) ≤ 8 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith⟩
    have herr : 2 * ((2 * (2 : ℝ) / (1 * Fintype.card (Fin 1000))) *
        (Real.sqrt (8 * (2 : ℝ) * Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ))) +
          4 * Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ)))) ≤ 1 / 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      nlinarith
    refine ((discreteLaplaceBinaryTreeThresholds (by norm_num) 1 zero_lt_one x).toOuterMeasure.mono
      ?_).trans
      (discreteLaplaceBinaryTreeThresholds_range_accuracy (by norm_num) zero_lt_one (by norm_num) x)
    rintro ans ⟨a, b, hab⟩
    exact ⟨a, b, herr.trans_lt hab⟩

/-- Concrete non-vacuity witness for `(1 / 2)`-zCDP discrete-Gaussian binary-tree release (`h = 2`,
`n = 100`, `ρ = 1 / 2`, `β = 1 / 2`): histogram zCDP and embedded `Fin 3` accuracy, threshold zCDP,
calibrated `(1, 1 / 4)`-DP conversion, and simultaneous range error strictly below `1 / 2`. -/
private example (H : Histogram (Fin (2 ^ 2))) (x : Fin 100 → Fin (2 ^ 2)) :
    ZeroConcentratedDP HistogramAdjacent
      (discreteGaussianBinaryTreeHistogram 2 (1 / 2) (by norm_num)) (1 / 2) ∧
    (discreteGaussianBinaryTreeHistogram 2 (1 / 2) (by norm_num) H).toOuterMeasure
        {T | ∃ t : Fin 3, 7 ≤ |(evalThreshold T (Fin.castLE (by norm_num) t) : ℝ) -
          (trueThreshold (fun u => (H u : ℤ)) (Fin.castLE (by norm_num) t) : ℝ)|} ≤
      ENNReal.ofReal (1 / 2) ∧
    ZeroConcentratedDP HammingAdjacent
      (discreteGaussianBinaryTreeThresholds (ι := Fin 100) (h := 2) (by norm_num) (1 / 2)
        (by norm_num)) (1 / 2) ∧
    DifferentiallyPrivate HammingAdjacent
      (discreteGaussianBinaryTreeThresholds (ι := Fin 100) (h := 2) (by norm_num)
        (zcdpBudgetOfApproxDP 1 (1 / 4))
        (zcdpBudgetOfApproxDP_pos zero_lt_one (by norm_num) (by norm_num)))
      1 (ENNReal.ofReal (1 / 4)) ∧
    (discreteGaussianBinaryTreeThresholds (ι := Fin 100) (h := 2) (by norm_num) (1 / 2)
      (by norm_num) x).toOuterMeasure
        {ans | ∃ a b : Fin (2 ^ 2),
          (1 / 2 : ℝ) ≤ |rangeOfThresholds ans a b - rangeCountingQuery x a b|} ≤
      ENNReal.ofReal (1 / 2) := by
  refine ⟨zeroConcentratedDP_discreteGaussianBinaryTreeHistogram 2 (by norm_num), ?_,
    zeroConcentratedDP_discreteGaussianBinaryTreeThresholds (by norm_num) (by norm_num),
    differentiallyPrivate_discreteGaussianBinaryTreeThresholds_approx (by norm_num) zero_lt_one
      (by norm_num) (by norm_num), ?_⟩
  · have hlog3 : Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ)) ≤ 4 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have herr3 : Real.sqrt ((max 1 2 : ℕ) * (((2 : ℕ) : ℝ) + 1) *
        Real.log (2 * (3 : ℕ) / (1 / 2 : ℝ)) / (1 / 2)) ≤ 7 := by
      rw [Real.sqrt_le_iff]
      norm_num at hlog3 ⊢
      linarith
    refine ((discreteGaussianBinaryTreeHistogram 2 (1 / 2) (by norm_num) H).toOuterMeasure.mono
      ?_).trans
      (discreteGaussianBinaryTreeHistogram_accuracy_fin (d := 3) (by norm_num) (by norm_num)
        (by norm_num) H)
    rintro T ⟨t, ht⟩
    exact ⟨t, herr3.trans ht⟩
  · have hlog : Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ)) ≤ 4 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have hsqrt_num : Real.sqrt (2 * Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ))) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith⟩
    have hsqrt_den : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have herr : 2 * ((2 : ℝ) * Real.sqrt (2 * Real.log (2 * (2 ^ 2 : ℕ) / (1 / 2 : ℝ))) /
        (Real.sqrt (1 / 2) * Fintype.card (Fin 100))) ≤ 1 / 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have hden_pos : (0 : ℝ) < Real.sqrt (1 / 2) * 100 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith
    refine ((discreteGaussianBinaryTreeThresholds (by norm_num) (1 / 2) (by norm_num)
      x).toOuterMeasure.mono ?_).trans
      (discreteGaussianBinaryTreeThresholds_range_accuracy (by norm_num) (by norm_num)
        (by norm_num) x)
    rintro ans ⟨a, b, hab⟩
    exact ⟨a, b, herr.trans hab⟩

/-- Concrete non-vacuity and boundary witness for event-level continual binary counting: the `h = 0`
(`T = 1`) boundary under pure `(1, 0)`-DP and `(1 / 2)`-zCDP, plus nontrivial sublinear (`< T`)
simultaneous error at `h = 10` (`T = 1024`: error `≤ 870` for pure DP and `< 52` for zCDP). -/
private example (s0 : Fin (2 ^ 0) → Bool) (s10 : Fin (2 ^ 10) → Bool) :
    DifferentiallyPrivate HammingAdjacent (discreteLaplaceContinualCount 0 1 zero_lt_one) 1 0 ∧
    ZeroConcentratedDP HammingAdjacent
      (discreteGaussianContinualCount 0 (1 / 2) (by norm_num)) (1 / 2) ∧
    (discreteGaussianContinualCount 0 (1 / 2) (by norm_num) s0).toOuterMeasure
      {c | 2 ≤ |(c 0 : ℝ) - (streamPrefixCount s0 0 : ℝ)|} ≤ ENNReal.ofReal (1 / 2) ∧
    (discreteLaplaceContinualCount 10 1 zero_lt_one s10).toOuterMeasure
      {c | ∃ t : Fin (2 ^ 10), 870 < |(c t : ℝ) - (streamPrefixCount s10 t : ℝ)|} ≤
        ENNReal.ofReal (1 / 2) ∧
    (discreteGaussianContinualCount 10 (1 / 2) (by norm_num) s10).toOuterMeasure
      {c | ∃ t : Fin (2 ^ 10), 52 ≤ |(c t : ℝ) - (streamPrefixCount s10 t : ℝ)|} ≤
        ENNReal.ofReal (1 / 2) := by
  refine ⟨differentiallyPrivate_discreteLaplaceContinualCount 0 zero_lt_one,
    zeroConcentratedDP_discreteGaussianContinualCount 0 (by norm_num), ?_, ?_, ?_⟩
  · have hlog0 : Real.log (2 / (1 / 2 : ℝ)) ≤ 2 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have herr0 :
        Real.sqrt ((max 1 0 : ℕ) * (((0 : ℕ) : ℝ) + 1) * Real.log (2 / (1 / 2 : ℝ)) / (1 / 2)) ≤
          2 := by
      rw [Real.sqrt_le_iff]
      norm_num
      linarith
    refine ((discreteGaussianContinualCount 0 (1 / 2) (by norm_num) s0).toOuterMeasure.mono
      ?_).trans
      (discreteGaussianContinualCount_pointwise_accuracy 0 (by norm_num) (by norm_num) s0 0)
    intro c hc
    exact herr0.trans hc
  · have hlog10 : Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ)) ≤ 12 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have hsqrt10 : Real.sqrt (8 * (max 1 10 : ℕ) *
        Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ))) ≤ 31 := by
      rw [Real.sqrt_le_iff]
      norm_num at hlog10 ⊢
      nlinarith
    have herr10 : (((10 : ℕ) : ℝ) + 1) / 1 *
        (Real.sqrt (8 * (max 1 10 : ℕ) * Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ))) +
          4 * Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ))) ≤ 870 := by
      have hc : (((10 : ℕ) : ℝ) + 1) / 1 = 11 := by norm_num
      rw [hc]
      nlinarith
    refine ((discreteLaplaceContinualCount 10 1 zero_lt_one s10).toOuterMeasure.mono ?_).trans
      (discreteLaplaceContinualCount_accuracy 10 zero_lt_one (by norm_num) s10)
    rintro c ⟨t, ht⟩
    exact ⟨t, herr10.trans_lt ht⟩
  · have hlog10 : Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ)) ≤ 12 :=
      Real.log_le_of_le_two_pow (by norm_num) (by norm_num)
    have herr10 : Real.sqrt ((max 1 10 : ℕ) * (((10 : ℕ) : ℝ) + 1) *
        Real.log (2 * (2 ^ 10 : ℕ) / (1 / 2 : ℝ)) / (1 / 2)) ≤ 52 := by
      rw [Real.sqrt_le_iff]
      norm_num at hlog10 ⊢
      linarith
    refine ((discreteGaussianContinualCount 10 (1 / 2) (by norm_num) s10).toOuterMeasure.mono
      ?_).trans
      (discreteGaussianContinualCount_accuracy 10 (by norm_num) (by norm_num) s10)
    rintro c ⟨t, ht⟩
    exact ⟨t, herr10.trans ht⟩

end Witnesses

end Cslib.Privacy
