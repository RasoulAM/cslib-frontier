/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Fin.BalancedBlocks
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplaceHistogram
public import CslibFrontier.Privacy.DifferentialPrivacy.StabilityHistogram

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.Finset.TopSelection
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentially private point functions with synthetic data and top-`k` truncated histograms

This module formalizes the information-theoretic and synthetic-dataset core of privately releasing
all point functions `Q_pt(X)` over a finite universe `X` via sparse histograms and deterministic
rounding to a small synthetic dataset `z : Fin m → X`, inspired by
[Vadhan2016, §7.1, Theorem 7.1, printed p. 59 / PDF p. 60] (attributed there to Balcer–Vadhan [2],
July 2016).

The construction combines three modular building blocks:

1. **Top-`k` sparse histogram truncation (`topKSet`, `topKTruncate`, `topKLaplacePointQueries`):**
   Given a noisy fractional histogram `a : X → ℝ`, `topKSet k a` selects `min k |X|` indices with
   largest values via `List.selectLargest` (`card_topKSet`, `le_of_notMem_topKSet_of_mem`), and
   `topKTruncate k a` preserves entries in `topKSet k a` and zeros all remaining bins
   (`card_support_topKTruncate_le`). Because any sub-probability vector `p : X → ℝ` (`0 ≤ p u`,
   `∑ u, p u ≤ 1`) can have at most `k` entries above `1 / (k + 1)` up to noise shift, zeroing out
   entries outside `topKSet k a` incurs uniform `ℓ∞` error at most `1 / (k + 1) + 2 η` whenever
   `‖a - p‖∞ ≤ η` (`abs_topKTruncate_sub_le`). Post-processing `discreteLaplacePointQueries` by
   `topKTruncate k` preserves pure `(ε, 0)`-DP under `HammingAdjacent`
   (`differentiallyPrivate_topKLaplacePointQueries`) and achieves simultaneous error
   `1 / (k + 1) + 4 log (2 |X| / β) / (ε n)` (`topKLaplacePointQueries_accuracy`).
2. **Deterministic rounding to a finite synthetic dataset (`datasetOfHistogram`, `roundToHistogram`,
   `roundToSynthetic`):** Given any estimate `a : X → ℝ` with `‖a - p‖∞ ≤ η` relative to a
   probability distribution `p` (`0 ≤ p u`, `∑ u, p u = 1`), shifting down to
   `b y = max (a y - η) 0` guarantees `0 ≤ b y ≤ p y` and `∑ y, b y ≤ 1`, so integer floor counts
   `c y = ⌊m · b y⌋₊` satisfy `∑ y, c y ≤ m`. Distributing the remaining `m - ∑ y, c y` copies
   evenly across `X` via `Cslib.ForMathlib.Fin.balancedBlockSize` yields an exact-size `m`-row
   synthetic dataset `z : Fin m → X` (`rowCount_roundToSynthetic`) whose empirical point-query
   frequencies approximate `p` uniformly within `2 η + 2 / m`
   (`abs_queryAvg_pointQuery_roundToSynthetic_sub_le`).
3. **Combined synthetic-dataset point-functions mechanism (`pointFunctionsSynthetic`):** Selecting
   deterministically from public parameters `(n, |X|, ε, δ, β)` among the top-`k` rounded
   discrete-Laplace synthetic mechanism (`topKLaplaceSynthetic`), the rounded stability-based
   synthetic mechanism (`stabilitySynthetic`), and a `1`-row constant synthetic dataset yields a
   single `(ε, δ)`-DP synthetic-dataset mechanism (`differentiallyPrivate_pointFunctionsSynthetic`)
   of size `m = pointFunctionsSyntheticSize n |X| ε δ β ≤ 8 / α + 1`
   (`pointFunctionsSyntheticSize_le`) achieving simultaneous point-query error at most
   `min { 8 · laplacePointError, 4 · stabilityPointError, 1 }` (`pointFunctionsSynthetic_accuracy`).
   In the parameter regime `0 < δ ≤ min (1 / n) (1 / 2)`, `0 < ε ≤ log (2 / δ)`, and
   `max δ (1 / |X|) ≤ β`, this specializes to the explicit bound
   `min { 48 · log |X| / (ε n), 56 · log (1 / δ) / (ε n), 1 }`
   (`pointFunctionsSynthetic_vadhan_accuracy`).

## Scope and computational-complexity disclosure

This module is an independent discrete-`PMF` formalization (`original := true`, `sources := []` in
the results registry). It does **not** model `poly(n, log |X|)` computational running time or
finite-coin sampling of the top `⌈1 / α⌉` order statistics of `|X| - m` i.i.d. discrete Laplace
random variables (which are modeled via ideal `PMF` laws over `X → ℤ` in
`DiscreteLaplaceHistogram` and `StabilityHistogram`). Consequently, the polynomial-time
computational-efficiency claim of [Vadhan2016, §7.1, Theorem 7.1] remains open.

## Main definitions

* `Cslib.Privacy.pointQuery`: indicator point function `u ↦ if u = y then 1 else 0`.
* `Cslib.Privacy.topKSet`, `Cslib.Privacy.topKTruncate`: canonical top-`k` index set and sparse
  histogram truncation.
* `Cslib.Privacy.datasetOfHistogram`: canonical `m`-row dataset realizing a weight-`m` histogram.
* `Cslib.Privacy.roundToHistogram`, `Cslib.Privacy.roundToSynthetic`: deterministic rounding of a
  noisy fractional frequency vector to an `m`-row synthetic dataset.
* `Cslib.Privacy.topKLaplacePointQueries`, `Cslib.Privacy.topKLaplaceSynthetic`: pure `(ε, 0)`-DP
  top-`k` truncated discrete-Laplace point-query and synthetic-dataset mechanisms.
* `Cslib.Privacy.stabilitySynthetic`: approximate `(ε, δ)`-DP stability-based synthetic-dataset
  mechanism.
* `Cslib.Privacy.laplacePointError`, `Cslib.Privacy.stabilityPointError`,
  `Cslib.Privacy.pointFunctionsSyntheticSize`, `Cslib.Privacy.pointFunctionsSynthetic`: combined
  synthetic-dataset point-functions mechanism and its `O(1 / α)` size function.

## Main results

* `Cslib.Privacy.card_topKSet`, `Cslib.Privacy.le_of_notMem_topKSet_of_mem`,
  `Cslib.Privacy.card_support_topKTruncate_le`, `Cslib.Privacy.abs_topKTruncate_sub_le`:
  cardinality, dominance, sparsity, and `ℓ∞` error of top-`k` truncation.
* `Cslib.Privacy.rowCount_datasetOfHistogram`, `Cslib.Privacy.histogramWeight_roundToHistogram`,
  `Cslib.Privacy.abs_queryAvg_pointQuery_roundToSynthetic_sub_le`: exact histogram realization and
  synthetic-dataset rounding error `2 η + 2 / m`.
* `Cslib.Privacy.differentiallyPrivate_topKLaplacePointQueries`,
  `Cslib.Privacy.topKLaplacePointQueries_accuracy`,
  `Cslib.Privacy.differentiallyPrivate_topKLaplaceSynthetic`,
  `Cslib.Privacy.topKLaplaceSynthetic_accuracy`: pure `(ε, 0)`-DP top-`k` Laplace mechanisms.
* `Cslib.Privacy.differentiallyPrivate_stabilitySynthetic`,
  `Cslib.Privacy.stabilitySynthetic_accuracy`: approximate `(ε, δ)`-DP stability synthetic
  mechanism.
* `Cslib.Privacy.pointFunctionsSyntheticSize_pos`, `Cslib.Privacy.pointFunctionsSyntheticSize_le`,
  `Cslib.Privacy.differentiallyPrivate_pointFunctionsSynthetic`,
  `Cslib.Privacy.pointFunctionsSynthetic_accuracy`,
  `Cslib.Privacy.pointFunctionsSynthetic_vadhan_accuracy`: combined `(ε, δ)`-DP, `O(1 / α)` size,
  and `O(min { log |X| / (ε n), log (1 / δ) / (ε n), 1 })` simultaneous point-query accuracy.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §7.1 Theorem 7.1 (section on
  printed pp. 58–59 / PDF pp. 59–60, Theorem 7.1 on printed p. 59 / PDF p. 60 of the August 9, 2016
  tutorial manuscript), as background inspiration; Balcer–Vadhan [2] was not inspected directly.
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

section PointQueries

/-- Point-function counting query `q_y(u) = 1_{u = y}` in `Q_pt(X)`. -/
@[expose] def pointQuery {X : Type*} [DecidableEq X] (y u : X) : ℝ :=
  if u = y then 1 else 0

/-- Empirical average of a point query equals the normalized `rowCount`. -/
theorem queryAvg_pointQuery {ι X : Type*} [Fintype ι] [DecidableEq X] (x : ι → X) (y : X) :
    queryAvg (pointQuery y) x = (rowCount x y : ℝ) / Fintype.card ι := by
  simp only [queryAvg, pointQuery, rowCount_apply, Finset.sum_boole, div_eq_inv_mul]

/-- Point-query empirical averages are nonnegative. -/
theorem queryAvg_pointQuery_nonneg {ι X : Type*} [Fintype ι] [DecidableEq X] (x : ι → X) (y : X) :
    0 ≤ queryAvg (pointQuery y) x := by
  rw [queryAvg_pointQuery]
  positivity

/-- Point-query empirical averages are at most `1`. -/
theorem queryAvg_pointQuery_le_one {ι X : Type*} [Fintype ι] [DecidableEq X]
    (x : ι → X) (y : X) : queryAvg (pointQuery y) x ≤ 1 := by
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [queryAvg_pointQuery]
  · rw [queryAvg_pointQuery, rowCount_apply]
    refine (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_
    exact_mod_cast (Finset.card_filter_le Finset.univ fun i => x i = y).trans_eq Finset.card_univ

/-- Point-query empirical averages on a nonempty dataset sum to `1` over the universe. -/
theorem sum_queryAvg_pointQuery {ι X : Type*} [Fintype ι] [Nonempty ι] [Fintype X] [DecidableEq X]
    (x : ι → X) : ∑ y : X, queryAvg (pointQuery y) x = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [queryAvg_pointQuery]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  change (histogramWeight (rowCount x) : ℝ) / Fintype.card ι = 1
  rw [histogramWeight_rowCount, div_self hn]

end PointQueries

section TopKTruncate

variable {X : Type*} [Fintype X]

open Classical in
/-- Canonical set of `min k |X|` indices with the largest values of `a : X → ℝ`, chosen via
`List.selectLargest`. -/
noncomputable def topKSet (k : ℕ) (a : X → ℝ) : Finset X :=
  List.selectLargest a k (Finset.univ : Finset X).toList

open Classical in
/-- Top-`k` sparse truncation of `a : X → ℝ`: preserves entries in `topKSet k a` and zeros all
remaining coordinates. -/
noncomputable def topKTruncate (k : ℕ) (a : X → ℝ) : X → ℝ :=
  fun y => if y ∈ topKSet k a then a y else 0

/-- Specification equation for `topKTruncate` on entries in `topKSet k a`. -/
theorem topKTruncate_of_mem {k : ℕ} {a : X → ℝ} {y : X} (hy : y ∈ topKSet k a) :
    topKTruncate k a y = a y := by
  simp [topKTruncate, hy]

/-- Specification equation for `topKTruncate` on entries outside `topKSet k a`. -/
theorem topKTruncate_of_notMem {k : ℕ} {a : X → ℝ} {y : X} (hy : y ∉ topKSet k a) :
    topKTruncate k a y = 0 := by
  simp [topKTruncate, hy]

/-- Exact cardinality of `topKSet k a`: `min k |X|`. -/
theorem card_topKSet (k : ℕ) (a : X → ℝ) :
    (topKSet k a).card = min k (Fintype.card X) := by
  classical
  rw [topKSet, List.card_selectLargest a k (Finset.univ : Finset X).nodup_toList,
    Finset.length_toList, Finset.card_univ]

/-- Dominance property of `topKSet k a`: every omitted entry has value at most every selected
entry. -/
theorem le_of_notMem_topKSet_of_mem {k : ℕ} {a : X → ℝ} {y u : X}
    (hy : y ∉ topKSet k a) (hu : u ∈ topKSet k a) : a y ≤ a u := by
  classical
  exact List.weight_le_of_notMem_selectLargest a k (Finset.univ : Finset X).toList
    (Finset.mem_toList.mpr (Finset.mem_univ y)) hy hu

/-- `topKTruncate k a` has at most `k` nonzero entries. -/
theorem card_support_topKTruncate_le (k : ℕ) (a : X → ℝ) :
    (Finset.univ.filter fun y : X => topKTruncate k a y ≠ 0).card ≤ k := by
  classical
  have hsub : (Finset.univ.filter fun y : X => topKTruncate k a y ≠ 0) ⊆ topKSet k a := by
    intro y hy
    have hne : topKTruncate k a y ≠ 0 := (Finset.mem_filter.mp hy).2
    by_contra hnot
    exact hne (topKTruncate_of_notMem hnot)
  exact (Finset.card_le_card hsub).trans ((card_topKSet k a).le.trans (min_le_left _ _))

/-- Truncating to `k = 0` yields the identically zero function. -/
@[simp] theorem topKTruncate_zero (a : X → ℝ) : topKTruncate 0 a = 0 := by
  funext y
  refine topKTruncate_of_notMem ?_
  have hempty : topKSet 0 a = ∅ := Finset.card_eq_zero.mp (by rw [card_topKSet, Nat.zero_min])
  simp [hempty]

/-- **Accuracy of top-`k` sparse truncation:** for any sub-probability vector `p : X → ℝ`
(`0 ≤ p u`, `∑ u, p u ≤ 1`) and any approximation `a : X → ℝ` with uniform error `|a u - p u| ≤ η`,
zeroing all coordinates outside `topKSet k a` satisfies
`|topKTruncate k a y - p y| ≤ 1 / (k + 1) + 2 η` for every `y : X`. -/
theorem abs_topKTruncate_sub_le {p a : X → ℝ} {η : ℝ} (hp0 : ∀ u, 0 ≤ p u)
    (hpsum : ∑ u : X, p u ≤ 1) (ha : ∀ u, |a u - p u| ≤ η) (k : ℕ) (y : X) :
    |topKTruncate k a y - p y| ≤ 1 / ((k : ℝ) + 1) + 2 * η := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (ha y)
  by_cases hy : y ∈ topKSet k a
  · rw [topKTruncate_of_mem hy]
    have hinv : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith [ha y]
  · rw [topKTruncate_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg (hp0 y)]
    set S : Finset X := topKSet k a
    have hk_lt : k < Fintype.card X := by
      by_contra hle
      have huniv : S = Finset.univ :=
        Finset.eq_univ_of_card _ ((card_topKSet k a).trans (min_eq_right (not_lt.mp hle)))
      exact hy (huniv ▸ Finset.mem_univ y)
    have hcardS : S.card = k := (card_topKSet k a).trans (min_eq_left hk_lt.le)
    have hsum_ins : p y + ∑ u ∈ S, p u ≤ 1 := by
      rw [← Finset.sum_insert hy]
      exact (Finset.sum_le_univ_sum_of_nonneg hp0).trans hpsum
    have hge_each : ∀ u ∈ S, p y - 2 * η ≤ p u := fun u hu => by
      have hay_le : a y ≤ a u := le_of_notMem_topKSet_of_mem hy hu
      linarith [(abs_le.mp (ha y)).1, (abs_le.mp (ha u)).2]
    have hsum_ge : (k : ℝ) * (p y - 2 * η) ≤ ∑ u ∈ S, p u := by
      calc (k : ℝ) * (p y - 2 * η)
          = ∑ _u ∈ S, (p y - 2 * η) := by rw [Finset.sum_const, hcardS, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S, p u := Finset.sum_le_sum hge_each
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv : p y ≤ (1 + 2 * (k : ℝ) * η) / ((k : ℝ) + 1) :=
      (le_div_iff₀ hk1_pos).mpr (by nlinarith)
    have hfrac : 2 * (k : ℝ) * η / ((k : ℝ) + 1) ≤ 2 * η := by
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    rw [add_div] at hdiv
    linarith

end TopKTruncate

section SyntheticRounding

variable {X : Type*} [Fintype X]

private noncomputable def histogramList (h : Histogram X) : List X :=
  (List.finRange (Fintype.card X)).flatMap fun i =>
    List.replicate (h ((Fintype.equivFin X).symm i)) ((Fintype.equivFin X).symm i)

private theorem length_histogramList (h : Histogram X) :
    (histogramList h).length = histogramWeight h := by
  unfold histogramList histogramWeight
  rw [List.length_flatMap]
  simp only [List.length_replicate, ← Fin.sum_univ_def]
  exact Fintype.sum_equiv (Fintype.equivFin X).symm _ _ fun _ => rfl

private theorem count_histogramList [DecidableEq X] (h : Histogram X) (y : X) :
    (histogramList h).count y = h y := by
  unfold histogramList
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single (Fintype.equivFin X y)]
  · simp
  · intro i _ hi
    have hne : (Fintype.equivFin X).symm i ≠ y := fun heq =>
      hi ((Fintype.equivFin X).symm_apply_eq.mp heq)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Canonical `m`-row dataset `Fin m → X` realizing a histogram `h : Histogram X` of total weight
`histogramWeight h = m`. -/
noncomputable def datasetOfHistogram (h : Histogram X) {m : ℕ} (hw : histogramWeight h = m) :
    Fin m → X :=
  fun k => (histogramList h).get (k.cast ((length_histogramList h).trans hw).symm)

/-- `datasetOfHistogram h hw` has exact `rowCount` equal to `h`. -/
theorem rowCount_datasetOfHistogram [DecidableEq X] (h : Histogram X) {m : ℕ}
    (hw : histogramWeight h = m) :
    rowCount (datasetOfHistogram h hw) = h := by
  funext y
  rw [rowCount_apply, ← count_histogramList h y]
  set L := histogramList h
  have hlen : L.length = m := (length_histogramList h).trans hw
  have hcard : (Finset.univ.filter fun k : Fin m => datasetOfHistogram h hw k = y).card =
      (Finset.univ.filter fun i : Fin L.length => L.get i = y).card := by
    refine Finset.card_bij (fun k _ => k.cast hlen.symm) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ heq
      exact Fin.cast_injective hlen.symm heq
    · intro i hi
      refine ⟨i.cast hlen, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  rw [hcard, List.count_eq_countP]
  have hof : L = List.ofFn L.get := (List.ofFn_get L).symm
  conv_rhs => rw [hof]
  rw [List.countP_ofFn]
  simp only [beq_iff_eq]

/-- Point-query empirical average on `datasetOfHistogram h hw` equals `h y / m`. -/
theorem queryAvg_pointQuery_datasetOfHistogram [DecidableEq X] (h : Histogram X) {m : ℕ}
    (hw : histogramWeight h = m) (y : X) :
    queryAvg (pointQuery y) (datasetOfHistogram h hw) = (h y : ℝ) / m := by
  rw [queryAvg_pointQuery, rowCount_datasetOfHistogram, Fintype.card_fin]

/-- Deterministic rounding of a noisy fractional frequency vector `a : X → ℝ` with shift tolerance
`η` into a histogram over `X` (of total weight `m` whenever `X` is nonempty): floors
`m * max (a y - η) 0` and spreads any residual mass evenly across `X` via
`Cslib.ForMathlib.Fin.balancedBlockSize` (falling back to a balanced weight-`m` histogram if the
floor sum exceeds `m`). -/
@[expose] noncomputable def roundToHistogram (m : ℕ) (η : ℝ) (a : X → ℝ) : Histogram X :=
  let c : Histogram X := fun y => ⌊(m : ℝ) * max (a y - η) 0⌋₊
  if histogramWeight c ≤ m then
    fun y => c y +
      Cslib.ForMathlib.Fin.balancedBlockSize (m - histogramWeight c) (Fintype.card X)
        (Fintype.equivFin X y)
  else
    fun y => Cslib.ForMathlib.Fin.balancedBlockSize m (Fintype.card X) (Fintype.equivFin X y)

/-- On a nonempty finite universe `X`, `roundToHistogram m η a` has total weight `m` for every
`η` and `a`. -/
theorem histogramWeight_roundToHistogram [Nonempty X] (m : ℕ) (η : ℝ) (a : X → ℝ) :
    histogramWeight (roundToHistogram m η a) = m := by
  have hsum_bal (r : ℕ) :
      ∑ y : X, Cslib.ForMathlib.Fin.balancedBlockSize r (Fintype.card X)
        (Fintype.equivFin X y) = r := by
    rw [Fintype.sum_equiv (Fintype.equivFin X) _
      (Cslib.ForMathlib.Fin.balancedBlockSize r (Fintype.card X)) fun _ => rfl]
    exact Cslib.ForMathlib.Fin.sum_balancedBlockSize r Fintype.card_pos
  unfold roundToHistogram
  dsimp only
  split_ifs with hle
  · unfold histogramWeight
    rw [Finset.sum_add_distrib, hsum_bal]
    change histogramWeight _ + (m - histogramWeight _) = m
    omega
  · exact hsum_bal m

/-- Deterministic post-processing converting a noisy fractional frequency vector `a : X → ℝ` into
an `m`-row synthetic dataset `Fin m → X`. -/
noncomputable def roundToSynthetic [Nonempty X] (m : ℕ) (η : ℝ) (a : X → ℝ) : Fin m → X :=
  datasetOfHistogram (roundToHistogram m η a) (histogramWeight_roundToHistogram m η a)

/-- `roundToSynthetic m η a` has exact histogram `roundToHistogram m η a`. -/
theorem rowCount_roundToSynthetic [Nonempty X] [DecidableEq X] (m : ℕ) (η : ℝ) (a : X → ℝ) :
    rowCount (roundToSynthetic m η a) = roundToHistogram m η a :=
  rowCount_datasetOfHistogram _ _

/-- **Synthetic-dataset rounding error:** if `p : X → ℝ` is a probability distribution on finite
nonempty `X` (`0 ≤ p u`, `∑ u, p u = 1`) and `a : X → ℝ` approximates `p` uniformly within `η`
(`|a u - p u| ≤ η`), then for every `m > 0`, `roundToSynthetic m η a : Fin m → X` approximates all
point queries `p y` simultaneously within `2 η + 2 / m`. -/
theorem abs_queryAvg_pointQuery_roundToSynthetic_sub_le [Nonempty X] [DecidableEq X]
    {m : ℕ} (hm : 0 < m) {η : ℝ} {p a : X → ℝ} (hp0 : ∀ u, 0 ≤ p u)
    (hpsum : ∑ u : X, p u = 1) (ha : ∀ u, |a u - p u| ≤ η) (y : X) :
    |queryAvg (pointQuery y) (roundToSynthetic m η a) - p y| ≤ 2 * η + 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  set b : X → ℝ := fun u => max (a u - η) 0
  set c : Histogram X := fun u => ⌊(m : ℝ) * b u⌋₊
  have hc_le : ∀ u, (c u : ℝ) / m ≤ p u := fun u =>
    ((div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hm_pos.le (le_max_right _ _)))
      hm_pos.le).trans_eq (mul_div_cancel_left₀ _ hm_pos.ne')).trans
      (max_le (by linarith [(abs_le.mp (ha u)).2]) (hp0 u))
  have hc_ge : ∀ u, p u - (2 * η + 1 / (m : ℝ)) ≤ (c u : ℝ) / m := fun u => by
    have hb_ge : p u - 2 * η ≤ b u := le_max_of_le_left (by linarith [(abs_le.mp (ha u)).1])
    have hdiv : b u - 1 / (m : ℝ) < (c u : ℝ) / m := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm_pos]
      linarith [Nat.lt_floor_add_one ((m : ℝ) * b u)]
    linarith
  have hS_le : histogramWeight c ≤ m := by
    refine Nat.cast_le.mp ((div_le_one hm_pos).mp ?_)
    rw [histogramWeight, Nat.cast_sum, Finset.sum_div, ← hpsum]
    exact Finset.sum_le_sum fun u _ => hc_le u
  set r : ℕ := m - histogramWeight c
  set bal : ℕ := Cslib.ForMathlib.Fin.balancedBlockSize r (Fintype.card X) (Fintype.equivFin X y)
  have hr_div : (r : ℝ) / m ≤ (Fintype.card X : ℝ) * (2 * η + 1 / (m : ℝ)) := by
    have hr_eq : (r : ℝ) / m = ∑ u : X, (p u - (c u : ℝ) / m) := by
      rw [Finset.sum_sub_distrib, hpsum, ← Finset.sum_div, ← Nat.cast_sum]
      change ((m - histogramWeight c : ℕ) : ℝ) / m = 1 - (histogramWeight c : ℝ) / m
      rw [Nat.cast_sub hS_le, sub_div, div_self hm_pos.ne']
    rw [hr_eq]
    exact (Finset.sum_le_sum (g := fun _ : X => 2 * η + 1 / (m : ℝ)) fun u _ =>
      by linarith [hc_ge u]).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hextra_le : (bal : ℝ) / m ≤ 2 * η + 2 / (m : ℝ) := by
    have hnat : bal ≤ r / Fintype.card X + 1 :=
      Cslib.ForMathlib.Fin.balancedBlockSize_le_div_add_one r (Fintype.card X) _
    have hdiv_le : ((r / Fintype.card X : ℕ) : ℝ) ≤ (r : ℝ) / Fintype.card X :=
      (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self r (Fintype.card X))
    have hquot : ((r / Fintype.card X : ℕ) : ℝ) / m ≤ 2 * η + 1 / (m : ℝ) :=
      ((div_le_div_of_nonneg_right hdiv_le hm_pos.le).trans_eq (div_right_comm _ _ _)).trans
        ((div_le_div_of_nonneg_right hr_div hd_pos.le).trans_eq (mul_div_cancel_left₀ _ hd_pos.ne'))
    have hstep : (bal : ℝ) / m ≤ ((r / Fintype.card X : ℕ) : ℝ) / m + 1 / (m : ℝ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hnat) hm_pos.le).trans_eq (add_div _ _ _)
    linarith [show (2 : ℝ) / m = 1 / m + 1 / m by ring]
  rw [roundToSynthetic, queryAvg_pointQuery_datasetOfHistogram]
  have hval : (roundToHistogram m η a y : ℝ) / m = (c y : ℝ) / m + (bal : ℝ) / m := by
    simp only [roundToHistogram, hS_le, ↓reduceIte, Nat.cast_add, add_div, c, b, r, bal]
  rw [hval, abs_sub_le_iff]
  have hbal0 : (0 : ℝ) ≤ (bal : ℝ) / m := by positivity
  have h2m : (1 : ℝ) / m ≤ 2 / m := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
  exact ⟨by linarith [hc_le y, hextra_le], by linarith [hc_ge y]⟩

end SyntheticRounding

section SparseAndSyntheticMechanisms

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- **Top-`k` truncated discrete-Laplace point-query mechanism:** post-processes
`discreteLaplacePointQueries ε hε` by `topKTruncate k`, zeroing all entries outside the `k`
largest noisy fractional counts. -/
noncomputable def topKLaplacePointQueries (k : ℕ) (ε : ℝ) (hε : 0 < ε) (x : ι → X) :
    PMF (X → ℝ) :=
  (discreteLaplacePointQueries ε hε x).map (topKTruncate k)

/-- Specification equation for `topKLaplacePointQueries`. -/
theorem topKLaplacePointQueries_eq_map (k : ℕ) (ε : ℝ) (hε : 0 < ε) (x : ι → X) :
    topKLaplacePointQueries k ε hε x =
      (discreteLaplacePointQueries ε hε x).map (topKTruncate k) := by
  rfl

/-- **Pure `(ε, 0)`-DP of `topKLaplacePointQueries`:** follows from closure of differential
privacy under post-processing (`topKTruncate k`). -/
theorem differentiallyPrivate_topKLaplacePointQueries (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (topKLaplacePointQueries (ι := ι) (X := X) k ε hε) ε 0 :=
  (differentiallyPrivate_discreteLaplacePointQueries hε).map _

/-- Every output in the support of `topKLaplacePointQueries k ε hε x` has at most `k` nonzero
entries. -/
theorem topKLaplacePointQueries_support_card_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x : ι → X)
    {a : X → ℝ} (ha : a ∈ (topKLaplacePointQueries k ε hε x).support) :
    (Finset.univ.filter fun y : X => a y ≠ 0).card ≤ k := by
  classical
  rw [topKLaplacePointQueries_eq_map, PMF.mem_support_map_iff] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact card_support_topKTruncate_le k b

/-- **Simultaneous `ℓ∞` accuracy of `topKLaplacePointQueries`:** on any nonempty dataset `x : ι → X`
of size `n = |ι|`, for every `k : ℕ`, `ε > 0`, and `β > 0`, all point queries are answered
simultaneously within `1 / (k + 1) + 4 log (2 |X| / β) / (ε n)` except with probability at most
`β`. -/
theorem topKLaplacePointQueries_accuracy [Nonempty ι] (k : ℕ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (x : ι → X) :
    (topKLaplacePointQueries k ε hε x).toOuterMeasure
        {a | ∃ y : X, 1 / ((k : ℝ) + 1) +
            4 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) <
          |a y - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  rw [topKLaplacePointQueries_eq_map, PMF.toOuterMeasure_map_apply]
  refine ((discreteLaplacePointQueries ε hε x).toOuterMeasure.mono fun b hb => ?_).trans
    (discreteLaplacePointQueries_accuracy hε hβ x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hb ⊢
  by_contra hgood
  push Not at hgood
  obtain ⟨y, hy⟩ := hb
  have hbound := abs_topKTruncate_sub_le (p := fun u => queryAvg (pointQuery u) x)
    (queryAvg_pointQuery_nonneg x) (sum_queryAvg_pointQuery x).le
    (fun u => by simpa only [queryAvg_pointQuery] using hgood u) k y
  have hmul : 2 * (2 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι)) =
      4 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) := by ring
  linarith

/-- **Pure `(ε, 0)`-DP top-`k` discrete-Laplace synthetic-dataset mechanism:** post-processes
`topKLaplacePointQueries k ε hε` via `roundToSynthetic m η`. -/
noncomputable def topKLaplaceSynthetic [Nonempty X] (k m : ℕ) (η ε : ℝ) (hε : 0 < ε)
    (x : ι → X) : PMF (Fin m → X) :=
  (topKLaplacePointQueries k ε hε x).map (roundToSynthetic m η)

/-- Specification equation for `topKLaplaceSynthetic`. -/
theorem topKLaplaceSynthetic_eq_map [Nonempty X] (k m : ℕ) (η ε : ℝ) (hε : 0 < ε) (x : ι → X) :
    topKLaplaceSynthetic k m η ε hε x =
      (topKLaplacePointQueries k ε hε x).map (roundToSynthetic m η) := by
  rfl

/-- **Pure `(ε, 0)`-DP of `topKLaplaceSynthetic`** under `HammingAdjacent`. -/
theorem differentiallyPrivate_topKLaplaceSynthetic [Nonempty X] (k m : ℕ) (η : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent
      (topKLaplaceSynthetic (ι := ι) (X := X) k m η ε hε) ε 0 :=
  (differentiallyPrivate_topKLaplacePointQueries k hε).map _

/-- **Simultaneous point-query accuracy of `topKLaplaceSynthetic`:** for every `k : ℕ`, `m > 0`,
`ε > 0`, `β > 0`, and `η` at least `1 / (k + 1) + 4 log (2 |X| / β) / (ε n)`, the rounded `m`-row
synthetic dataset approximates all point queries within `2 η + 2 / m` except with probability at
most `β`. -/
theorem topKLaplaceSynthetic_accuracy [Nonempty ι] [Nonempty X] (k : ℕ) {m : ℕ} (hm : 0 < m)
    {η ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hη : 1 / ((k : ℝ) + 1) +
      4 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) ≤ η)
    (x : ι → X) :
    (topKLaplaceSynthetic k m η ε hε x).toOuterMeasure
        {z | ∃ y : X, 2 * η + 2 / (m : ℝ) <
          |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  rw [topKLaplaceSynthetic_eq_map, PMF.toOuterMeasure_map_apply]
  refine ((topKLaplacePointQueries k ε hε x).toOuterMeasure.mono fun a ha => ?_).trans
    (topKLaplacePointQueries_accuracy k hε hβ x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ha ⊢
  by_contra hgood
  push Not at hgood
  obtain ⟨y, hy⟩ := ha
  have hbound := abs_queryAvg_pointQuery_roundToSynthetic_sub_le hm
    (queryAvg_pointQuery_nonneg x) (sum_queryAvg_pointQuery x)
    (fun u => (hgood u).trans hη) y
  linarith

/-- **Approximate `(ε, δ)`-DP stability-based synthetic-dataset mechanism:** post-processes
`stabilityPointQueries ε δ hε` via `roundToSynthetic m η`. -/
noncomputable def stabilitySynthetic [Nonempty X] (m : ℕ) (η ε δ : ℝ) (hε : 0 < ε)
    (x : ι → X) : PMF (Fin m → X) :=
  (stabilityPointQueries ε δ hε x).map (roundToSynthetic m η)

/-- Specification equation for `stabilitySynthetic`. -/
theorem stabilitySynthetic_eq_map [Nonempty X] (m : ℕ) (η ε δ : ℝ) (hε : 0 < ε) (x : ι → X) :
    stabilitySynthetic m η ε δ hε x =
      (stabilityPointQueries ε δ hε x).map (roundToSynthetic m η) := by
  rfl

/-- **Approximate `(ε, δ)`-DP of `stabilitySynthetic`** under `HammingAdjacent`. -/
theorem differentiallyPrivate_stabilitySynthetic [Nonempty X] (m : ℕ) (η : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent
      (stabilitySynthetic (ι := ι) (X := X) m η ε δ hε) ε (ENNReal.ofReal δ) :=
  (differentiallyPrivate_stabilityPointQueries hε hδ0).map _

/-- **Universe-independent point-query accuracy of `stabilitySynthetic`:** for every `m > 0`,
`ε > 0`, `0 < δ ≤ 2`, `β > 0`, and `η` at least the `stabilityPointQueries` error bound, the
rounded `m`-row synthetic dataset approximates all point queries within `2 η + 2 / m` except with
probability at most `β`. -/
theorem stabilitySynthetic_accuracy [Nonempty ι] [Nonempty X] {m : ℕ} (hm : 0 < m)
    {η ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (hβ : 0 < β)
    (hη : (1 + (2 / ε) * Real.log (2 / δ) +
      (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / β)) / (Fintype.card ι : ℝ) ≤ η)
    (x : ι → X) :
    (stabilitySynthetic m η ε δ hε x).toOuterMeasure
        {z | ∃ y : X, 2 * η + 2 / (m : ℝ) <
          |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  rw [stabilitySynthetic_eq_map, PMF.toOuterMeasure_map_apply]
  refine ((stabilityPointQueries ε δ hε x).toOuterMeasure.mono fun a ha => ?_).trans
    (stabilityPointQueries_accuracy hε hδ0 hδ2 hβ x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ha ⊢
  by_contra hgood
  push Not at hgood
  obtain ⟨y, hy⟩ := ha
  have hbound := abs_queryAvg_pointQuery_roundToSynthetic_sub_le hm
    (queryAvg_pointQuery_nonneg x) (sum_queryAvg_pointQuery x)
    (fun u => by simpa only [queryAvg_pointQuery] using (hgood u).trans hη) y
  linarith

end SparseAndSyntheticMechanisms

section CombinedPointFunctionsSynthetic

/-- Raw point-query `ℓ∞` error bound of `discreteLaplacePointQueries`:
`2 log (2 |X| / β) / (ε n)`. -/
@[expose] noncomputable def laplacePointError (n cardX : ℕ) (ε β : ℝ) : ℝ :=
  2 * Real.log (2 * (cardX : ℝ) / β) / (ε * (n : ℝ))

/-- Raw point-query `ℓ∞` error bound of `stabilityPointQueries`:
`(1 + (2 / ε) log (2 / δ) + (2 / ε) log (2 n / β)) / n`. -/
@[expose] noncomputable def stabilityPointError (n : ℕ) (ε δ β : ℝ) : ℝ :=
  (1 + (2 / ε) * Real.log (2 / δ) + (2 / ε) * Real.log (2 * (n : ℝ) / β)) / (n : ℝ)

/-- Synthetic dataset size chosen by `pointFunctionsSynthetic` from public parameters
`(n, |X|, ε, δ, β)`: `1` in the trivial `O(1)` regime, `max 1 ⌈1 / η_L⌉₊` in the top-`k`
discrete-Laplace regime, and `max 1 ⌈1 / η_S⌉₊` in the stability-histogram regime. -/
@[expose] noncomputable def pointFunctionsSyntheticSize (n cardX : ℕ) (ε δ β : ℝ) : ℕ :=
  let ηL := laplacePointError n cardX ε β
  let ηS := stabilityPointError n ε δ β
  if 1 ≤ 8 * ηL ∧ 1 ≤ 4 * ηS then
    1
  else if 8 * ηL ≤ 4 * ηS then
    max 1 ⌈1 / ηL⌉₊
  else
    max 1 ⌈1 / ηS⌉₊

/-- `pointFunctionsSyntheticSize` is always at least `1`. -/
theorem pointFunctionsSyntheticSize_pos (n cardX : ℕ) (ε δ β : ℝ) :
    0 < pointFunctionsSyntheticSize n cardX ε δ β := by
  unfold pointFunctionsSyntheticSize
  dsimp only
  split_ifs <;> omega

/-- **`O(1 / α)` synthetic-dataset size bound:** whenever `0 < ηL` and `0 < ηS`, the synthetic
dataset size `pointFunctionsSyntheticSize n cardX ε δ β` is at most `8 / α + 1`, where
`α = min (8 * ηL) (min (4 * ηS) 1)`. -/
theorem pointFunctionsSyntheticSize_le {n cardX : ℕ} {ε δ β : ℝ}
    (hL : 0 < laplacePointError n cardX ε β) (hS : 0 < stabilityPointError n ε δ β) :
    (pointFunctionsSyntheticSize n cardX ε δ β : ℝ) ≤
      8 / min (8 * laplacePointError n cardX ε β)
        (min (4 * stabilityPointError n ε δ β) 1) + 1 := by
  set ηL := laplacePointError n cardX ε β
  set ηS := stabilityPointError n ε δ β
  set α := min (8 * ηL) (min (4 * ηS) 1)
  have hceil_bound : ∀ {u : ℝ}, 0 < u → u ≤ 1 →
      ((max 1 ⌈1 / u⌉₊ : ℕ) : ℝ) ≤ 1 / u + 1 := fun {u} hu0 hu1 => by
    have h1u : (1 : ℝ) ≤ 1 / u := (one_le_div hu0).mpr hu1
    have hceil_ge : 1 ≤ ⌈1 / u⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have := Nat.le_ceil (1 / u)
      rw [h0, Nat.cast_zero] at this
      linarith
    rw [max_eq_right hceil_ge]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  unfold pointFunctionsSyntheticSize
  dsimp only
  split_ifs with h1 h2
  · have hα : α = 1 := by
      dsimp only [α]
      rw [show min (4 * ηS) 1 = 1 from min_eq_right h1.2, min_eq_right h1.1]
    rw [hα]
    norm_num
  · have hL1 : 8 * ηL < 1 := lt_of_not_ge fun hge => h1 ⟨hge, hge.trans h2⟩
    have hα : α = 8 * ηL := min_eq_left (le_min h2 hL1.le)
    rw [hα, show (8 : ℝ) / (8 * ηL) = 1 / ηL by field_simp]
    exact hceil_bound hL (by linarith)
  · push Not at h2
    have hS1 : 4 * ηS < 1 := lt_of_not_ge fun hge => h1 ⟨hge.trans h2.le, hge⟩
    have hα : α = 4 * ηS := by
      dsimp only [α]
      rw [show min (4 * ηS) 1 = 4 * ηS from min_eq_left hS1.le, min_eq_right h2.le]
    have hle := hceil_bound hS (by linarith)
    have h2x : (8 : ℝ) / (4 * ηS) = 2 * (1 / ηS) := by
      field_simp
      ring
    rw [hα, h2x]
    linarith [show (0 : ℝ) < 1 / ηS by positivity]

private theorem queryAvg_comp_finCast {X : Type*} {m m' : ℕ} (h : m' = m) (f : X → ℝ)
    (z : Fin m → X) : queryAvg f (z ∘ Fin.cast h) = queryAvg f z := by
  subst h
  rfl

variable {ι X : Type*} [Fintype ι] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **Combined differentially private synthetic-dataset mechanism for point functions `Q_pt(X)`**
(information-theoretic / synthetic-dataset core inspired by [Vadhan2016, §7.1, Theorem 7.1]; does
not model `poly(n, log |X|)` runtime or finite-coin sampling).

Deterministically selects from public parameters `(n, |X|, ε, δ, β)` among:
1. a constant `1`-row synthetic dataset when the trivial `O(1)` regime dominates,
2. `topKLaplaceSynthetic` (`(ε, 0)`-DP) when the top-`k` discrete-Laplace bound is smaller, or
3. `stabilitySynthetic` (`(ε, δ)`-DP) when the stability-histogram bound is smaller. -/
noncomputable def pointFunctionsSynthetic (ε δ β : ℝ) (hε : 0 < ε) (x : ι → X) :
    PMF (Fin (pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β) → X) :=
  let ηL := laplacePointError (Fintype.card ι) (Fintype.card X) ε β
  let ηS := stabilityPointError (Fintype.card ι) ε δ β
  if h1 : 1 ≤ 8 * ηL ∧ 1 ≤ 4 * ηS then
    PMF.pure (fun _ => Classical.arbitrary X)
  else if h2 : 8 * ηL ≤ 4 * ηS then
    have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
        max 1 ⌈1 / ηL⌉₊ := by
      simp [pointFunctionsSyntheticSize, ηL, ηS, h1, h2]
    (topKLaplaceSynthetic ⌈1 / ηL⌉₊ (max 1 ⌈1 / ηL⌉₊) (3 * ηL) ε hε x).map (· ∘ Fin.cast hsz)
  else
    have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
        max 1 ⌈1 / ηS⌉₊ := by
      simp [pointFunctionsSyntheticSize, ηL, ηS, h1, h2]
    (stabilitySynthetic (max 1 ⌈1 / ηS⌉₊) ηS ε δ hε x).map (· ∘ Fin.cast hsz)

/-- Specification equation for `pointFunctionsSynthetic` in the trivial `O(1)` branch. -/
theorem pointFunctionsSynthetic_eq_trivial {ε δ β : ℝ} (hε : 0 < ε)
    (h1 : 1 ≤ 8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β ∧
      1 ≤ 4 * stabilityPointError (Fintype.card ι) ε δ β)
    (x : ι → X) :
    pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε x =
      PMF.pure (fun _ => Classical.arbitrary X) := by
  simp [pointFunctionsSynthetic, h1]

/-- Specification equation for `pointFunctionsSynthetic` in the top-`k` discrete-Laplace branch. -/
theorem pointFunctionsSynthetic_eq_topKLaplace {ε δ β : ℝ} (hε : 0 < ε)
    (h1 : ¬ (1 ≤ 8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β ∧
      1 ≤ 4 * stabilityPointError (Fintype.card ι) ε δ β))
    (h2 : 8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β ≤
      4 * stabilityPointError (Fintype.card ι) ε δ β)
    (x : ι → X) :
    let ηL := laplacePointError (Fintype.card ι) (Fintype.card X) ε β
    have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
        max 1 ⌈1 / ηL⌉₊ := by
      simp [pointFunctionsSyntheticSize, ηL, h1, h2]
    pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε x =
      (topKLaplaceSynthetic ⌈1 / ηL⌉₊ (max 1 ⌈1 / ηL⌉₊) (3 * ηL) ε hε x).map
        (· ∘ Fin.cast hsz) := by
  simp [pointFunctionsSynthetic, h1, h2]

/-- Specification equation for `pointFunctionsSynthetic` in the stability-histogram branch. -/
theorem pointFunctionsSynthetic_eq_stability {ε δ β : ℝ} (hε : 0 < ε)
    (h1 : ¬ (1 ≤ 8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β ∧
      1 ≤ 4 * stabilityPointError (Fintype.card ι) ε δ β))
    (h2 : ¬ (8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β ≤
      4 * stabilityPointError (Fintype.card ι) ε δ β))
    (x : ι → X) :
    let ηS := stabilityPointError (Fintype.card ι) ε δ β
    have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
        max 1 ⌈1 / ηS⌉₊ := by
      simp [pointFunctionsSyntheticSize, ηS, h1, h2]
    pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε x =
      (stabilitySynthetic (max 1 ⌈1 / ηS⌉₊) ηS ε δ hε x).map (· ∘ Fin.cast hsz) := by
  simp [pointFunctionsSynthetic, h1, h2]

/-- **Approximate `(ε, δ)`-differential privacy of `pointFunctionsSynthetic`** under
`HammingAdjacent` for all `ε > 0` and `δ > 0`. -/
theorem differentiallyPrivate_pointFunctionsSynthetic {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    DifferentiallyPrivate HammingAdjacent
      (pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε) ε (ENNReal.ofReal δ) := by
  set ηL := laplacePointError (Fintype.card ι) (Fintype.card X) ε β
  set ηS := stabilityPointError (Fintype.card ι) ε δ β
  by_cases h1 : 1 ≤ 8 * ηL ∧ 1 ≤ 4 * ηS
  · have hfn : pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε =
        fun _ => PMF.pure (fun _ => Classical.arbitrary X) :=
      funext fun x => pointFunctionsSynthetic_eq_trivial hε h1 x
    rw [hfn]
    intro x y _ S
    have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
    exact (le_mul_of_one_le_left zero_le hone).trans le_self_add
  · by_cases h2 : 8 * ηL ≤ 4 * ηS
    · have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
          max 1 ⌈1 / ηL⌉₊ := by
        simp [pointFunctionsSyntheticSize, ηL, ηS, h1, h2]
      have hfn : pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε =
          fun x => (topKLaplaceSynthetic ⌈1 / ηL⌉₊ (max 1 ⌈1 / ηL⌉₊) (3 * ηL) ε hε x).map
            (· ∘ Fin.cast hsz) :=
        funext fun x => pointFunctionsSynthetic_eq_topKLaplace hε h1 h2 x
      rw [hfn]
      exact ((differentiallyPrivate_topKLaplaceSynthetic _ _ _ hε).map _).mono le_rfl zero_le
    · have hsz : pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β =
          max 1 ⌈1 / ηS⌉₊ := by
        simp [pointFunctionsSyntheticSize, ηL, ηS, h1, h2]
      have hfn : pointFunctionsSynthetic (ι := ι) (X := X) ε δ β hε =
          fun x => (stabilitySynthetic (max 1 ⌈1 / ηS⌉₊) ηS ε δ hε x).map
            (· ∘ Fin.cast hsz) :=
        funext fun x => pointFunctionsSynthetic_eq_stability hε h1 h2 x
      rw [hfn]
      exact (differentiallyPrivate_stabilitySynthetic _ _ hε hδ0).map _

omit [DecidableEq X] in
private theorem one_le_beta_of_laplacePointError_nonpos [Nonempty ι] {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (hL : laplacePointError (Fintype.card ι) (Fintype.card X) ε β ≤ 0) :
    (1 : ℝ) ≤ β := by
  have hden : 0 < ε * (Fintype.card ι : ℝ) :=
    mul_pos hε (Nat.cast_pos.mpr Fintype.card_pos)
  have hnum : 2 * Real.log (2 * (Fintype.card X : ℝ) / β) ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hden).mp hL
  have hle1 : 2 * (Fintype.card X : ℝ) / β ≤ 1 :=
    (Real.log_nonpos_iff (by positivity)).mp (by linarith)
  have h2X : 2 * (Fintype.card X : ℝ) ≤ β := (div_le_one hβ).mp hle1
  cast_linarith [Fintype.card_pos (α := X)]

omit [Fintype X] [Nonempty X] [DecidableEq X] in
private theorem one_le_beta_of_stabilityPointError_nonpos [Nonempty ι] {ε δ β : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (hβ : 0 < β)
    (hS : stabilityPointError (Fintype.card ι) ε δ β ≤ 0) : (1 : ℝ) ≤ β := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnum : 1 + (2 / ε) * Real.log (2 / δ) +
      (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / β) ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hn_pos).mp hS
  have hlogδ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have h2ε : 0 < 2 / ε := by positivity
  have hlogβ : Real.log (2 * (Fintype.card ι : ℝ) / β) ≤ 0 := by
    nlinarith [mul_nonneg h2ε.le hlogδ]
  have hle1 : 2 * (Fintype.card ι : ℝ) / β ≤ 1 :=
    (Real.log_nonpos_iff (by positivity)).mp hlogβ
  have h2n : 2 * (Fintype.card ι : ℝ) ≤ β := (div_le_one hβ).mp hle1
  cast_linarith [Fintype.card_pos (α := ι)]

/-- **Simultaneous point-query accuracy of `pointFunctionsSynthetic`:** on any nonempty dataset
`x : ι → X`, for all `ε > 0`, `0 < δ ≤ 2`, and `β > 0`, `pointFunctionsSynthetic ε δ β hε x`
answers all point queries in `Q_pt(X)` simultaneously within
`min (8 * laplacePointError n |X| ε β) (min (4 * stabilityPointError n ε δ β) 1)` except with
probability at most `β`. -/
theorem pointFunctionsSynthetic_accuracy [Nonempty ι] {ε δ β : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ2 : δ ≤ 2) (hβ : 0 < β) (x : ι → X) :
    (pointFunctionsSynthetic ε δ β hε x).toOuterMeasure
        {z | ∃ y : X,
          min (8 * laplacePointError (Fintype.card ι) (Fintype.card X) ε β)
            (min (4 * stabilityPointError (Fintype.card ι) ε δ β) 1) <
          |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  set ηL := laplacePointError (Fintype.card ι) (Fintype.card X) ε β
  set ηS := stabilityPointError (Fintype.card ι) ε δ β
  set α := min (8 * ηL) (min (4 * ηS) 1)
  have h2inv : ∀ {u : ℝ}, 0 < u → 2 / ((max 1 ⌈1 / u⌉₊ : ℕ) : ℝ) ≤ 2 * u := fun {u} hu => by
    have hc : 1 / u ≤ ((max 1 ⌈1 / u⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hu).mp hc])
  by_cases h1 : 1 ≤ 8 * ηL ∧ 1 ≤ 4 * ηS
  · rw [pointFunctionsSynthetic_eq_trivial hε h1 x]
    have hα : α = 1 := by simp only [α, min_eq_right h1.2, min_eq_right h1.1]
    have hempty :
        {z : Fin (pointFunctionsSyntheticSize (Fintype.card ι) (Fintype.card X) ε δ β) → X |
          ∃ y : X, α < |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨y, hy⟩ => by
        have hle : |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x| ≤ 1 :=
          abs_sub_le_iff.mpr
            ⟨by linarith [queryAvg_pointQuery_le_one z y, queryAvg_pointQuery_nonneg x y],
             by linarith [queryAvg_pointQuery_le_one x y, queryAvg_pointQuery_nonneg z y]⟩
        linarith [hα ▸ hy]
    simp [hempty]
  · by_cases h2 : 8 * ηL ≤ 4 * ηS
    · by_cases hLpos : 0 < ηL
      · rw [pointFunctionsSynthetic_eq_topKLaplace hε h1 h2 x, PMF.toOuterMeasure_map_apply]
        have hinv_k : 1 / ((⌈1 / ηL⌉₊ : ℝ) + 1) ≤ ηL :=
          (div_le_iff₀ (by positivity)).mpr
            (by linarith [(div_le_iff₀ hLpos).mp (Nat.le_ceil (1 / ηL))])
        have hη : 1 / ((⌈1 / ηL⌉₊ : ℝ) + 1) +
            4 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) ≤ 3 * ηL := by
          have h2L : 4 * Real.log (2 * Fintype.card X / β) / (ε * Fintype.card ι) = 2 * ηL := by
            unfold ηL laplacePointError
            ring
          linarith
        refine ((topKLaplaceSynthetic _ _ _ _ hε x).toOuterMeasure.mono fun z hz => ?_).trans
          (topKLaplaceSynthetic_accuracy ⌈1 / ηL⌉₊ (by omega) hε hβ hη x)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, queryAvg_comp_finCast] at hz ⊢
        obtain ⟨y, hy⟩ := hz
        have hα_eq : α = 8 * ηL := min_eq_left
          (le_min h2 (lt_of_not_ge fun hge => h1 ⟨hge, hge.trans h2⟩).le)
        exact ⟨y, lt_of_le_of_lt (by linarith [h2inv hLpos] : 2 * (3 * ηL) +
          2 / ((max 1 ⌈1 / ηL⌉₊ : ℕ) : ℝ) ≤ α) hy⟩
      · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr
          (one_le_beta_of_laplacePointError_nonpos hε hβ (not_lt.mp hLpos)))
    · by_cases hSpos : 0 < ηS
      · rw [pointFunctionsSynthetic_eq_stability hε h1 h2 x, PMF.toOuterMeasure_map_apply]
        refine ((stabilitySynthetic _ _ _ _ hε x).toOuterMeasure.mono fun z hz => ?_).trans
          (stabilitySynthetic_accuracy (by omega) hε hδ0 hδ2 hβ le_rfl x)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, queryAvg_comp_finCast] at hz ⊢
        obtain ⟨y, hy⟩ := hz
        push Not at h2
        have hS1 : 4 * ηS < 1 := lt_of_not_ge fun hge => h1 ⟨hge.trans h2.le, hge⟩
        have hα_eq : α = 4 * ηS := by simp only [α, min_eq_left hS1.le, min_eq_right h2.le]
        exact ⟨y, lt_of_le_of_lt (by linarith [h2inv hSpos] : 2 * ηS +
          2 / ((max 1 ⌈1 / ηS⌉₊ : ℕ) : ℝ) ≤ α) hy⟩
      · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr
          (one_le_beta_of_stabilityPointError_nonpos hε hδ0 hδ2 hβ (not_lt.mp hSpos)))

/-- **Vadhan §7.1 Theorem 7.1 accuracy specialization (non-asymptotic information-theoretic
bound):** for every nonempty finite dataset `x : ι → X`, nonempty finite universe `X`,
`0 < δ ≤ min (1 / |ι|) (1 / 2)`, `0 < ε ≤ log (2 / δ)`, and failure probability
`β ≥ max δ (1 / |X|)`, `pointFunctionsSynthetic ε δ β hε x` answers all point queries in
`Q_pt(X)` simultaneously within
`min (48 * log |X| / (ε * |ι|)) (min (56 * log (1 / δ) / (ε * |ι|)) 1)` except with probability
at most `β`. (Does not assert `poly(n, log |X|)` runtime; see module docstring.) -/
theorem pointFunctionsSynthetic_vadhan_accuracy [Nonempty ι] {ε δ β : ℝ} (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδn : δ ≤ 1 / (Fintype.card ι : ℝ)) (hδhalf : δ ≤ 1 / 2)
    (hε_le : ε ≤ Real.log (2 / δ)) (hβδ : δ ≤ β) (hβX : 1 / (Fintype.card X : ℝ) ≤ β)
    (x : ι → X) :
    (pointFunctionsSynthetic ε δ β hε x).toOuterMeasure
        {z | ∃ y : X,
          min (48 * Real.log (Fintype.card X) / (ε * Fintype.card ι))
            (min (56 * Real.log (1 / δ) / (ε * Fintype.card ι)) 1) <
          |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  have hβ0 : 0 < β := hδ0.trans_le hβδ
  have hX_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hX1 : Fintype.card X = 1
  · have h1β : (1 : ℝ) ≤ β := by simpa only [hX1, Nat.cast_one, div_one] using hβX
    exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr h1β)
  have hX2 : (2 : ℝ) ≤ Fintype.card X := by
    have : 2 ≤ Fintype.card X := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hX1)
    exact_mod_cast this
  refine ((pointFunctionsSynthetic ε δ β hε x).toOuterMeasure.mono fun z hz => ?_).trans
    (pointFunctionsSynthetic_accuracy hε hδ0 (by linarith) hβ0 x)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨y, hy⟩ := hz
  refine ⟨y, lt_of_le_of_lt (min_le_min ?_ (min_le_min ?_ le_rfl)) hy⟩
  · have hinv : 1 / β ≤ Fintype.card X :=
      (div_le_iff₀ hβ0).mpr (by linarith [(div_le_iff₀ hX_pos).mp hβX])
    have harg : 2 * (Fintype.card X : ℝ) / β ≤ (Fintype.card X : ℝ) ^ 3 := by
      calc 2 * (Fintype.card X : ℝ) / β = 2 * (Fintype.card X : ℝ) * (1 / β) := by ring
        _ ≤ 2 * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) := by gcongr
        _ ≤ (Fintype.card X : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) := by nlinarith
        _ = (Fintype.card X : ℝ) ^ 3 := by ring
    have hlog : Real.log (2 * (Fintype.card X : ℝ) / β) ≤ 3 * Real.log (Fintype.card X) := by
      calc Real.log (2 * (Fintype.card X : ℝ) / β)
          ≤ Real.log ((Fintype.card X : ℝ) ^ 3) := Real.log_le_log (by positivity) harg
        _ = 3 * Real.log (Fintype.card X) := by
          rw [Real.log_pow]
          norm_num
    unfold laplacePointError
    calc 8 * (2 * Real.log (2 * (Fintype.card X : ℝ) / β) / (ε * Fintype.card ι))
        ≤ 8 * (2 * (3 * Real.log (Fintype.card X)) / (ε * Fintype.card ι)) := by gcongr
      _ = 48 * Real.log (Fintype.card X) / (ε * Fintype.card ι) := by ring
  · have hstab := stabilityPointQueries_error_le_vadhan hε hδ0 hδn hε_le hβδ
    have hlog2 : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
      have h2le : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      have harg : 2 / δ ≤ (1 / δ) ^ 2 := by
        calc 2 / δ = 2 * (1 / δ) := by ring
          _ ≤ (1 / δ) * (1 / δ) := by gcongr
          _ = (1 / δ) ^ 2 := by ring
      calc Real.log (2 / δ)
          ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log (by positivity) harg
        _ = 2 * Real.log (1 / δ) := by
          rw [Real.log_pow]
          norm_num
    unfold stabilityPointError
    calc 4 * ((1 + (2 / ε) * Real.log (2 / δ) +
            (2 / ε) * Real.log (2 * (Fintype.card ι : ℝ) / β)) / Fintype.card ι)
        ≤ 4 * (7 * Real.log (2 / δ) / (ε * Fintype.card ι)) := by gcongr
      _ = 28 * Real.log (2 / δ) / (ε * Fintype.card ι) := by ring
      _ ≤ 28 * (2 * Real.log (1 / δ)) / (ε * Fintype.card ι) := by gcongr
      _ = 56 * Real.log (1 / δ) / (ε * Fintype.card ι) := by ring

end CombinedPointFunctionsSynthetic

/-! ### Non-vacuous parameter witnesses -/

/-- Non-vacuous witness for `topKTruncate` and `roundToSynthetic`: concretely verifies
`card_topKSet`, `abs_topKTruncate_sub_le`, and
`abs_queryAvg_pointQuery_roundToSynthetic_sub_le` on `Fin 4` with strict error `< 1`. -/
private example :
    let p : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 4, 0]
    let a : Fin 4 → ℝ := ![11 / 20, 1 / 5, 1 / 5, 1 / 20]
    (topKSet (X := Fin 4) 2 a).card = 2 ∧
    (∀ y : Fin 4, |topKTruncate 2 a y - p y| ≤ 1 / 3 + 1 / 10) ∧
    (∀ y : Fin 4, |queryAvg (pointQuery y) (roundToSynthetic 10 (1 / 20) a) - p y| ≤ 3 / 10) := by
  intro p a
  have hp0 : ∀ u : Fin 4, 0 ≤ p u := by
    intro u
    fin_cases u <;> norm_num [p]
  have hpsum : ∑ u : Fin 4, p u = 1 := by
    norm_num [p, Fin.sum_univ_four]
  have ha : ∀ u : Fin 4, |a u - p u| ≤ 1 / 20 := by
    intro u
    fin_cases u <;> norm_num [a, p]
  refine ⟨?_, fun y => ?_, fun y => ?_⟩
  · rw [card_topKSet, Fintype.card_fin]
    norm_num
  · have h := abs_topKTruncate_sub_le hp0 hpsum.le ha 2 y
    norm_num at h ⊢
    linarith
  · have h := abs_queryAvg_pointQuery_roundToSynthetic_sub_le (m := 10) (by norm_num) hp0 hpsum ha y
    norm_num at h ⊢
    linarith

/-- Non-vacuous witness exercising the active `< 1` error regime of the `log |X|` branch of
`pointFunctionsSynthetic_vadhan_accuracy` and `pointFunctionsSyntheticSize_le` (`|X| = 2`,
`n = 1000`, `ε = 1`, `δ = 10⁻⁹`, `β = 1 / 2`): `(1, 10⁻⁹)`-DP, simultaneous point-query error
`< 1 / 2 < 1`, and the `O(1 / α)` synthetic dataset size bound hold while the `log (1 / δ)` branch
exceeds `1`. -/
private example :
    let ε : ℝ := 1
    let δ : ℝ := 1 / 10 ^ 9
    let β : ℝ := 1 / 2
    let err := min (48 * Real.log (Fintype.card (Fin 2)) / (ε * Fintype.card (Fin 1000)))
      (min (56 * Real.log (1 / δ) / (ε * Fintype.card (Fin 1000))) 1)
    DifferentiallyPrivate HammingAdjacent
      (pointFunctionsSynthetic (ι := Fin 1000) (X := Fin 2) ε δ β zero_lt_one)
      ε (ENNReal.ofReal δ) ∧
    (pointFunctionsSyntheticSize 1000 2 ε δ β : ℝ) ≤
      8 / min (8 * laplacePointError 1000 2 ε β)
        (min (4 * stabilityPointError 1000 ε δ β) 1) + 1 ∧
    err < 1 / 2 ∧
    1 < 56 * Real.log (1 / δ) / (ε * Fintype.card (Fin 1000)) ∧
    ∀ x : Fin 1000 → Fin 2,
      (pointFunctionsSynthetic ε δ β zero_lt_one x).toOuterMeasure
        {z | ∃ y : Fin 2, err < |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  intro ε δ β err
  have he1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog10_ge : (2 : ℝ) ≤ Real.log 10 := by
    have he2 : Real.exp 2 < 10 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    exact (Real.log_exp 2 ▸ Real.log_lt_log (Real.exp_pos 2) he2).le
  have hlogδ_ge : (18 : ℝ) ≤ Real.log (1 / δ) := by
    rw [show (1 : ℝ) / δ = (10 : ℝ) ^ 9 by norm_num [δ], Real.log_pow]
    push_cast
    linarith
  have hlog2δ_ge : (1 : ℝ) ≤ Real.log (2 / δ) := by
    linarith [Real.log_le_log (by positivity) (show (1 / δ : ℝ) ≤ 2 / δ by norm_num [δ])]
  have hLpos : 0 < laplacePointError 1000 2 ε β := by
    unfold laplacePointError
    have hlog8 : 0 < Real.log (2 * (2 : ℝ) / β) := Real.log_pos (by norm_num [β])
    have : 0 < ε * (1000 : ℝ) := by norm_num [ε]
    positivity
  have hSpos : 0 < stabilityPointError 1000 ε δ β := by
    unfold stabilityPointError
    have h1 : 0 < Real.log (2 * (1000 : ℝ) / β) := Real.log_pos (by norm_num [β])
    have h2 : 0 < Real.log (2 / δ) := by linarith
    have : 0 < 2 / ε := by norm_num [ε]
    positivity
  refine ⟨differentiallyPrivate_pointFunctionsSynthetic zero_lt_one (by positivity),
    pointFunctionsSyntheticSize_le hLpos hSpos, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    simp only [Fintype.card_fin, ε]
    norm_num
    linarith [Real.log_two_lt_one]
  · simp only [Fintype.card_fin, ε]
    norm_num
    linarith
  · intro x
    have hδn : δ ≤ 1 / (Fintype.card (Fin 1000) : ℝ) := by
      simp only [Fintype.card_fin, δ]
      norm_num
    exact pointFunctionsSynthetic_vadhan_accuracy zero_lt_one (by positivity) hδn
      (by norm_num [δ]) hlog2δ_ge (by norm_num [δ, β]) (by simp [β]) x

/-- Non-vacuous witness exercising the active `< 1` error regime of the `log (1 / δ)` branch of
`pointFunctionsSynthetic_vadhan_accuracy` (`|X| = 2 ^ 220`, `n = 10000`, `ε = 1`, `δ = 10⁻⁴`,
`β = 1 / 10`): `(1, 10⁻⁴)`-DP and simultaneous point-query error `< 1 / 10 < 1` hold while the
`log |X|` branch is strictly larger (`> 1 / 2`). -/
private example :
    let ε : ℝ := 1
    let δ : ℝ := 1 / 10000
    let β : ℝ := 1 / 10
    let err := min (48 * Real.log (Fintype.card (Fin 220 → Bool)) / (ε * Fintype.card (Fin 10000)))
      (min (56 * Real.log (1 / δ) / (ε * Fintype.card (Fin 10000))) 1)
    DifferentiallyPrivate HammingAdjacent
      (pointFunctionsSynthetic (ι := Fin 10000) (X := Fin 220 → Bool) ε δ β zero_lt_one)
      ε (ENNReal.ofReal δ) ∧
    err < 1 / 10 ∧
    1 / 2 < 48 * Real.log (Fintype.card (Fin 220 → Bool)) / (ε * Fintype.card (Fin 10000)) ∧
    ∀ x : Fin 10000 → (Fin 220 → Bool),
      (pointFunctionsSynthetic ε δ β zero_lt_one x).toOuterMeasure
        {z | ∃ y : Fin 220 → Bool,
          err < |queryAvg (pointQuery y) z - queryAvg (pointQuery y) x|} ≤
      ENNReal.ofReal β := by
  intro ε δ β err
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogδ_le : Real.log (1 / δ) ≤ 14 :=
    Real.log_le_of_le_two_pow (by positivity) (by norm_num [δ])
  have hlog2δ_ge : (1 : ℝ) ≤ Real.log (2 / δ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num [δ]))
  have hcardX : (Fintype.card (Fin 220 → Bool) : ℝ) = (2 : ℝ) ^ 220 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
  have hβX : 1 / (Fintype.card (Fin 220 → Bool) : ℝ) ≤ β := by
    rw [hcardX, div_le_iff₀ (by positivity)]
    have h2 : (10 : ℝ) ≤ (2 : ℝ) ^ 220 :=
      (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ 4).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    simp only [β]
    linarith
  refine ⟨differentiallyPrivate_pointFunctionsSynthetic zero_lt_one (by positivity), ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) ?_
    simp only [Fintype.card_fin, ε]
    norm_num
    linarith
  · rw [hcardX, Real.log_pow]
    simp only [Fintype.card_fin, ε]
    norm_num
    linarith
  · intro x
    exact pointFunctionsSynthetic_vadhan_accuracy zero_lt_one (by positivity)
      (by simp [δ]) (by norm_num [δ]) hlog2δ_ge (by norm_num [δ, β]) hβX x

end Cslib.Privacy
