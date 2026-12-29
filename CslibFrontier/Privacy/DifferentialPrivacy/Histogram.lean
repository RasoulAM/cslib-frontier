/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Packing
public import CslibFrontier.Privacy.DifferentialPrivacy.SmallUniverse
public import Mathlib.Data.Nat.Dist

/-!
# Add/remove histogram adjacency and lower bounds

Dwork and Roth represent datasets over a finite universe `X` as histograms `h : Histogram X`
(`X → ℕ`) compared by `ℓ₁` distance (`histogramL1Dist`) [DworkRoth2014, §2.3]. Two histograms are
adjacent (`HistogramAdjacent`) when `histogramL1Dist h₁ h₂ ≤ 1`, capturing addition or removal of
one record. Replacing one record changes two entries and therefore has `ℓ₁` distance `2`.
As everywhere in the library, mechanisms have discrete output laws (`PMF`).

This module supplies the add/remove histogram interface and lifts the packing and small-universe
lower bounds of `CslibFrontier.Privacy.DifferentialPrivacy.Packing` and
`CslibFrontier.Privacy.DifferentialPrivacy.SmallUniverse` to `HistogramAdjacent`:

* **Group privacy (`[DworkRoth2014]`, §2.3, Theorem 2.2 and footnote):** an `(ε, 0)`-private
  mechanism for `HistogramAdjacent` is `(k ε, 0)`-private at `ℓ₁` distance at most `k`
  (`DifferentiallyPrivate.histogramL1Dist_le_of_pure`), and the library's `(ε, δ)` sum refinement
  (`DifferentiallyPrivate.histogramL1Dist_le`) implies the footnote bound `k exp ((k - 1) ε) δ`
  (`DifferentiallyPrivate.histogramL1Dist_le'`).
* **Transfer to Hamming adjacency (`DifferentiallyPrivate.comp_rowCount`):** mapping a `n`-row
  tuple `x : ι → X` to its histogram `rowCount x` maps `HammingAdjacent` pairs to histograms at
  `ℓ₁` distance at most `2`, turning `(ε, δ)`-privacy for `HistogramAdjacent` into
  `(2 ε, (1 + exp ε) · δ)`-privacy for `HammingAdjacent` (and `(2 ε, 0)` for `δ = 0`).
* **Packing and one-way marginals (`[DworkRoth2014]`, Lemma 8.4 and Theorem 8.7):**
  `DifferentiallyPrivate.log_two_mul_le_of_histogramL1Dist_le` and
  `DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram`.
* **McShane `ℓ₁`-Lipschitz extension and De's small-universe lower bound (`[DworkRoth2014]`,
  Theorem 8.8):** any permutation-invariant `1`-Hamming-Lipschitz query on `ι → X` is
  `(1 / 2)`-Lipschitz in `histogramL1Dist (rowCount ·)` via optimal row matching
  (`exists_perm_hammingDist_eq_countExcess`), so McShane extension extends it to all of
  `Histogram X` with sensitivity at most `1 / 2 ≤ 1` (`exists_histogram_lipschitz_extension`),
  replacing `[DworkRoth2014]` Claim 8.9. Combining this with
  `exists_symmetric_query_forall_exists_half_lt` gives
  `exists_histogram_query_forall_exists_half_lt` for `ε ∈ (0, 1 / 36]` and noise bound
  `min (k, |X|) / (2048 ε)` on a histogram of weight `n`.

## Main definitions

* `Cslib.Privacy.Histogram`: histograms `X → ℕ` over a universe `X`.
* `Cslib.Privacy.histogramWeight`: total number of records `∑ a, h a`.
* `Cslib.Privacy.histogramL1Dist`: `ℓ₁` distance `∑ a, Nat.dist (h₁ a) (h₂ a)`.
* `Cslib.Privacy.HistogramAdjacent`: add/remove adjacency `histogramL1Dist h₁ h₂ ≤ 1`.
* `Cslib.Privacy.histogramMarginals`, `Cslib.Privacy.accurateHistogramMarginals`: one-way
  marginals of a histogram over `{0, 1}^κ` and `ℓ∞`-accuracy within `< n / 2`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le`,
  `Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le_of_pure`,
  `Cslib.Privacy.DifferentiallyPrivate.histogramL1Dist_le'`: `ℓ₁` group privacy.
* `Cslib.Privacy.DifferentiallyPrivate.comp_rowCount`,
  `Cslib.Privacy.DifferentiallyPrivate.comp_rowCount_of_pure`: transfer from add/remove histogram
  adjacency to row-replacement Hamming adjacency.
* `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_histogramL1Dist_le`: [DworkRoth2014,
  Lemma 8.4] for histograms.
* `Cslib.Privacy.DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram`:
  [DworkRoth2014, Theorem 8.7] for histograms.
* `Cslib.Privacy.exists_histogram_lipschitz_extension`: McShane `ℓ₁`-Lipschitz extension from
  symmetric Hamming-Lipschitz queries.
* `Cslib.Privacy.exists_histogram_query_forall_exists_half_lt`: De's small-universe lower bound in
  add/remove histogram adjacency [DworkRoth2014, Theorem 8.8].

## References

* [DworkRoth2014]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

open Finset

section Basic

/-- A histogram over a universe `X`, giving the multiplicity in `ℕ` of each item [DworkRoth2014,
§2.3]. -/
abbrev Histogram (X : Type*) := X → ℕ

variable {X : Type*} [Fintype X]

/-- The total number of records in a histogram (`‖h‖₁`). -/
@[expose] def histogramWeight (h : Histogram X) : ℕ :=
  ∑ a, h a

/-- The `ℓ₁` distance between two histograms: `∑ a, |h₁ a - h₂ a|`. -/
@[expose] def histogramL1Dist (h₁ h₂ : Histogram X) : ℕ :=
  ∑ a, Nat.dist (h₁ a) (h₂ a)

/-- Add/remove adjacency on histograms: `h₁` and `h₂` differ by adding or removing at most one
record (`‖h₁ - h₂‖₁ ≤ 1`) [DworkRoth2014, §2.3 and Definition 2.4]. -/
@[expose] def HistogramAdjacent (h₁ h₂ : Histogram X) : Prop :=
  histogramL1Dist h₁ h₂ ≤ 1

@[simp]
theorem histogramL1Dist_self (h : Histogram X) : histogramL1Dist h h = 0 := by
  simp [histogramL1Dist]

theorem histogramL1Dist_comm (h₁ h₂ : Histogram X) :
    histogramL1Dist h₁ h₂ = histogramL1Dist h₂ h₁ := by
  simp only [histogramL1Dist, Nat.dist_comm]

theorem histogramL1Dist_eq_zero_iff {h₁ h₂ : Histogram X} :
    histogramL1Dist h₁ h₂ = 0 ↔ h₁ = h₂ := by
  refine ⟨fun h => funext fun a => ?_, fun h => h ▸ histogramL1Dist_self h₁⟩
  have hzero : Nat.dist (h₁ a) (h₂ a) = 0 :=
    Finset.sum_eq_zero_iff.mp h a (Finset.mem_univ a)
  exact Nat.eq_of_dist_eq_zero hzero

theorem histogramL1Dist_triangle (h₁ h₂ h₃ : Histogram X) :
    histogramL1Dist h₁ h₃ ≤ histogramL1Dist h₁ h₂ + histogramL1Dist h₂ h₃ := by
  simp only [histogramL1Dist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Nat.dist.triangle_inequality (h₁ a) (h₂ a) (h₃ a)

@[refl]
theorem HistogramAdjacent.refl (h : Histogram X) : HistogramAdjacent h h := by
  simp [HistogramAdjacent]

theorem HistogramAdjacent.symm {h₁ h₂ : Histogram X} (h : HistogramAdjacent h₁ h₂) :
    HistogramAdjacent h₂ h₁ := by
  rwa [HistogramAdjacent, histogramL1Dist_comm]

/-- A pair of histograms at `ℓ₁` distance at most `k + 1` passes through a histogram at distance
at most `k` from the first and adjacent to the second. -/
theorem exists_histogramL1Dist_le_and_histogramAdjacent {k : ℕ}
    {h₁ h₂ : Histogram X} (h : histogramL1Dist h₁ h₂ ≤ k + 1) :
    ∃ h', histogramL1Dist h₁ h' ≤ k ∧ HistogramAdjacent h' h₂ := by
  classical
  by_cases h12 : h₁ = h₂
  · exact ⟨h₁, by simp [h12], h12 ▸ HistogramAdjacent.refl h₁⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h12
  let h' : Histogram X := Function.update h₂ a (if h₁ a < h₂ a then h₂ a - 1 else h₂ a + 1)
  have hstep :
      Nat.dist (h' a) (h₂ a) = 1 ∧ Nat.dist (h₁ a) (h' a) + 1 = Nat.dist (h₁ a) (h₂ a) := by
    simp only [h', Function.update_self]
    unfold Nat.dist
    split_ifs <;> omega
  have hother : ∀ b ∈ Finset.univ.erase a,
      Nat.dist (h' b) (h₂ b) = 0 ∧ Nat.dist (h₁ b) (h' b) = Nat.dist (h₁ b) (h₂ b) := fun b hb => by
    have hba := (Finset.mem_erase.mp hb).1
    simp only [h', Function.update_of_ne hba, Nat.dist_self, and_self]
  refine ⟨h', ?_, ?_⟩
  · have hsum : histogramL1Dist h₁ h' + 1 = histogramL1Dist h₁ h₂ := by
      rw [histogramL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        histogramL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hsum_er : ∑ b ∈ Finset.univ.erase a, Nat.dist (h₁ b) (h' b) =
          ∑ b ∈ Finset.univ.erase a, Nat.dist (h₁ b) (h₂ b) :=
        Finset.sum_congr rfl fun b hb => (hother b hb).2
      omega
    omega
  · rw [HistogramAdjacent, histogramL1Dist, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      hstep.1, Finset.sum_eq_zero fun b hb => (hother b hb).1, add_zero]

/-- Two histograms of equal total weight satisfy
`histogramL1Dist h₁ h₂ = 2 * ∑ a, (h₁ a - h₂ a)`. -/
theorem histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq {h₁ h₂ : Histogram X}
    (hw : histogramWeight h₁ = histogramWeight h₂) :
    histogramL1Dist h₁ h₂ = 2 * ∑ a, (h₁ a - h₂ a) := by
  have heq : ∑ a, (h₁ a - h₂ a) = ∑ a, (h₂ a - h₁ a) := by
    have hz : ((∑ a, (h₁ a - h₂ a) : ℕ) : ℤ) - (∑ a, (h₂ a - h₁ a) : ℕ) =
        (histogramWeight h₁ : ℤ) - histogramWeight h₂ := by
      simp only [histogramWeight, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by omega
    rw [hw, sub_self] at hz
    omega
  simp only [histogramL1Dist, Nat.dist, Finset.sum_add_distrib, ← heq, two_mul]

/-- Real-cast `ℓ₁` distance between two histograms:
`∑ a, |(h₁ a : ℝ) - (h₂ a : ℝ)| = (histogramL1Dist h₁ h₂ : ℝ)`. -/
theorem sum_abs_sub_histogram_eq (h₁ h₂ : Histogram X) :
    ∑ a : X, |(h₁ a : ℝ) - (h₂ a : ℝ)| = (histogramL1Dist h₁ h₂ : ℝ) := by
  simp only [histogramL1Dist, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hnat : ((h₁ a : ℤ) - (h₂ a : ℤ)).natAbs = Nat.dist (h₁ a) (h₂ a) := by
    unfold Nat.dist
    omega
  rw [← hnat, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

end Basic

section GroupPrivacy

variable {R : Type*} {X : Type*} [Fintype X] {M : Histogram X → PMF R} {ε : ℝ} {δ : ℝ≥0∞}

/-- Group privacy in `ℓ₁` distance: an `(ε, δ)`-private mechanism for `HistogramAdjacent` is
`(k ε, ∑ i < k, exp (i ε) · δ)`-private for histograms at `ℓ₁` distance at most `k` (the
library's `(ε, δ)` geometric-sum refinement of [DworkRoth2014, Theorem 2.2]). -/
theorem DifferentiallyPrivate.histogramL1Dist_le (h : DifferentiallyPrivate HistogramAdjacent M ε δ)
    (k : ℕ) :
    DifferentiallyPrivate (fun h₁ h₂ => histogramL1Dist h₁ h₂ ≤ k) M (k * ε)
      (∑ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (i * ε)) * δ) :=
  h.dist_le (fun _ _ h12 => histogramL1Dist_eq_zero_iff.mp h12)
    (fun _ _ _ h12 => exists_histogramL1Dist_le_and_histogramAdjacent h12) k

/-- Group privacy in `ℓ₁` distance for pure privacy [DworkRoth2014, Theorem 2.2]. -/
theorem DifferentiallyPrivate.histogramL1Dist_le_of_pure
    (h : DifferentiallyPrivate HistogramAdjacent M ε 0) (k : ℕ) :
    DifferentiallyPrivate (fun h₁ h₂ => histogramL1Dist h₁ h₂ ≤ k) M (k * ε) 0 :=
  h.dist_le_of_pure (fun _ _ h12 => histogramL1Dist_eq_zero_iff.mp h12)
    (fun _ _ _ h12 => exists_histogramL1Dist_le_and_histogramAdjacent h12) k

/-- Group privacy in `ℓ₁` distance with additive term `k exp ((k - 1) ε) δ`, for `0 ≤ ε`
[DworkRoth2014, Theorem 2.2 footnote]. -/
theorem DifferentiallyPrivate.histogramL1Dist_le'
    (h : DifferentiallyPrivate HistogramAdjacent M ε δ) (hε : 0 ≤ ε) (k : ℕ) :
    DifferentiallyPrivate (fun h₁ h₂ => histogramL1Dist h₁ h₂ ≤ k) M (k * ε)
      (k * ENNReal.ofReal (Real.exp ((k - 1 : ℕ) * ε)) * δ) :=
  h.dist_le' (fun _ _ h12 => histogramL1Dist_eq_zero_iff.mp h12)
    (fun _ _ _ h12 => exists_histogramL1Dist_le_and_histogramAdjacent h12) hε k

end GroupPrivacy

section RowCountTransfer

/-- Under `HammingAdjacent`, two datasets that differ at row `i` have identical `rowCount` on
every item `a` other than `x i` and `y i`. -/
theorem rowCount_eq_of_ne_of_hammingAdjacent {ι X : Type*} [Fintype ι] [DecidableEq X]
    {x y : ι → X} (hxy : HammingAdjacent x y) {i : ι} (hi : x i ≠ y i) {a : X}
    (ha1 : a ≠ x i) (ha2 : a ≠ y i) : rowCount x a = rowCount y a := by
  simp only [rowCount_apply]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases eq_or_ne j i with rfl | hji
  · exact ⟨fun h => absurd h.symm ha1, fun h => absurd h.symm ha2⟩
  · rw [hxy.eq_of_ne hi hji]

/-- Under `HammingAdjacent`, each bin count `rowCount x a` changes by at most `1`. -/
theorem natDist_rowCount_le_one_of_hammingAdjacent {ι X : Type*} [Fintype ι] [DecidableEq X]
    {x y : ι → X} (hxy : HammingAdjacent x y) (a : X) :
    Nat.dist (rowCount x a) (rowCount y a) ≤ 1 := by
  classical
  by_cases heq : x = y
  · subst heq; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hcard (z : ι → X) : rowCount z a =
      (if z i = a then 1 else 0) + (Finset.univ.erase i |>.filter (fun j => z j = a)).card := by
    rw [rowCount_apply]
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.filter_insert]
    split_ifs with hz
    · rw [Finset.card_insert_of_notMem (by simp), add_comm]
    · simp
  have herase : (Finset.univ.erase i |>.filter (fun j => x j = a)) =
      (Finset.univ.erase i |>.filter (fun j => y j = a)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨hji, hx⟩ => ⟨hji, hxy.eq_of_ne hi hji ▸ hx⟩,
      fun ⟨hji, hy⟩ => ⟨hji, (hxy.eq_of_ne hi hji).symm ▸ hy⟩⟩
  rw [hcard x, hcard y, herase]
  simp only [Nat.dist]
  split_ifs <;> omega

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The total weight of the histogram of `x : ι → X` equals the number of rows `|ι|`. -/
theorem histogramWeight_rowCount (x : ι → X) :
    histogramWeight (rowCount x) = Fintype.card ι := by
  simp only [histogramWeight, rowCount_apply, ← Finset.card_univ (α := ι)]
  exact (Finset.card_eq_sum_card_fiberwise (f := x) fun _ _ => Finset.mem_univ _).symm

/-- Grouping a row-wise sum `∑ i, f (x i)` by item multiplicities `rowCount x y`. -/
theorem sum_apply_eq_sum_rowCount {R : Type*} [Semiring R] (f : X → R) (x : ι → X) :
    ∑ i : ι, f (x i) = ∑ y : X, (rowCount x y : R) * f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset X)) (g := x)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, rowCount_apply]

/-- For datasets of equal length `|ι|`, `ℓ₁` distance between histograms is twice the excess. -/
theorem histogramL1Dist_rowCount_eq_two_mul_countExcess (x y : ι → X) :
    histogramL1Dist (rowCount x) (rowCount y) = 2 * countExcess x y := by
  rw [countExcess_apply]
  exact histogramL1Dist_eq_two_mul_sum_sub_of_weight_eq
    ((histogramWeight_rowCount x).trans (histogramWeight_rowCount y).symm)

/-- Replacing rows changes the histogram by at most twice the Hamming distance in `ℓ₁`. -/
theorem histogramL1Dist_rowCount_le_two_mul_hammingDist (x y : ι → X) :
    histogramL1Dist (rowCount x) (rowCount y) ≤ 2 * hammingDist x y := by
  rw [histogramL1Dist_rowCount_eq_two_mul_countExcess]
  exact Nat.mul_le_mul_left 2 (countExcess_le_hammingDist x y)

/-- **Adjacency transfer.** An `(ε, δ)`-private mechanism for add/remove histogram adjacency is
`(2 ε, (1 + exp ε) δ)`-private for row-replacement Hamming adjacency on `rowCount`. -/
theorem DifferentiallyPrivate.comp_rowCount {R : Type*} {M : Histogram X → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate HistogramAdjacent M ε δ) :
    DifferentiallyPrivate HammingAdjacent (fun x : ι → X => M (rowCount x)) (2 * ε)
      ((1 + ENNReal.ofReal (Real.exp ε)) * δ) := by
  have h2 := (h.histogramL1Dist_le 2).comp (rowCount (ι := ι) (X := X)) fun x y hxy =>
    (histogramL1Dist_rowCount_le_two_mul_hammingDist x y).trans
      (Nat.mul_le_mul_left 2 (hammingAdjacent_iff_hammingDist_le_one.mp hxy))
  convert h2 using 1
  · rfl
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, Nat.cast_one]
    ring

/-- **Adjacency transfer for pure privacy.** An `(ε, 0)`-private mechanism for add/remove
histogram adjacency is `(2 ε, 0)`-private for row-replacement Hamming adjacency on `rowCount`. -/
theorem DifferentiallyPrivate.comp_rowCount_of_pure {R : Type*} {M : Histogram X → PMF R} {ε : ℝ}
    (h : DifferentiallyPrivate HistogramAdjacent M ε 0) :
    DifferentiallyPrivate HammingAdjacent (fun x : ι → X => M (rowCount x)) (2 * ε) 0 := by
  simpa using h.comp_rowCount (ι := ι)

end RowCountTransfer

section PackingMarginals

variable {R X : Type*} [Fintype X]

/-- **[DworkRoth2014, Lemma 8.4], histogram form.** If `M` is `(ε, 0)`-private for add/remove
histogram adjacency and `2 ^ s` histograms at pairwise `ℓ₁` distance at most `Δ` have pairwise
disjoint events `B j` with `Pr[M (h j) ∈ B j] ≥ 1 / 2`, then `ln 2 · (s - 1) ≤ Δ ε`. -/
theorem DifferentiallyPrivate.log_two_mul_le_of_histogramL1Dist_le
    {M : Histogram X → PMF R} {ε : ℝ} (hM : DifferentiallyPrivate HistogramAdjacent M ε 0)
    (s : ℕ) (h : Fin (2 ^ s) → Histogram X) {Δ : ℕ}
    (hdist : ∀ i j, histogramL1Dist (h i) (h j) ≤ Δ)
    {B : Fin (2 ^ s) → Set R} (hB : Pairwise (Function.onFun Disjoint B))
    (hp : ∀ j, 2⁻¹ ≤ (M (h j)).toOuterMeasure (B j)) :
    Real.log 2 * (s - 1) ≤ Δ * ε := by
  have hle := (hM.histogramL1Dist_le_of_pure Δ).card_mul_le Finset.univ (h 0) h
    (fun j _ => hdist j 0) (fun i _ j _ hij => hB hij) (fun j _ => hp j)
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_zero, add_zero] at hle
  linarith [sub_one_mul_log_two_le_of_two_pow_mul_inv_two_le_ofReal_exp hle]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The `j`-th one-way marginal of a histogram over bit vectors `{0, 1} ^ κ`: the number of
rows whose `j`-th bit is true [DworkRoth2014, Theorem 8.7]. -/
@[expose] def histogramMarginals (h : Histogram (κ → Bool)) (j : κ) : ℝ :=
  ∑ w with w j = true, (h w : ℝ)

/-- Answers within `ℓ∞` error strictly less than `n / 2` of the one-way marginals of `h`. -/
@[expose] def accurateHistogramMarginals (n : ℕ) (h : Histogram (κ → Bool)) : Set (κ → ℝ) :=
  {a | ∀ j, |a j - histogramMarginals h j| < n / 2}

theorem histogramMarginals_rowCount {ι : Type*} [Fintype ι] (x : ι → κ → Bool) (j : κ) :
    histogramMarginals (rowCount x) j = oneWayMarginals x j := by
  have hcard : ∑ w with w j = true, rowCount x w = #{i | x i j = true} := by
    simp only [rowCount_apply]
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun i => x i j = true)
      (t := Finset.univ.filter fun w : κ → Bool => w j = true) (f := x)
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    refine (Finset.sum_congr rfl fun w hw => congrArg Finset.card ?_).trans hfib.symm
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨fun h => ⟨h ▸ hw, h⟩, fun h => h.2⟩
  simp only [histogramMarginals, oneWayMarginals_apply, ← Nat.cast_sum]
  exact congrArg Nat.cast hcard

/-- **One-way marginals need `Ω(k / ε)` rows, add/remove histogram form [DworkRoth2014,
Theorem 8.7].** If an `(ε, 0)`-private mechanism for `HistogramAdjacent` on `{0, 1} ^ κ` answers
every histogram of weight `n` within `ℓ∞` error `< n / 2` with probability at least `1 / 2`, then
`(k - 1) ln 2 ≤ 2 n ε`. -/
theorem DifferentiallyPrivate.log_two_mul_le_of_oneWayMarginals_histogram
    {M : Histogram (κ → Bool) → PMF (κ → ℝ)} {ε : ℝ}
    (hM : DifferentiallyPrivate HistogramAdjacent M ε 0) (n : ℕ)
    (hp : ∀ h : Histogram (κ → Bool), histogramWeight h = n →
      2⁻¹ ≤ (M h).toOuterMeasure (accurateHistogramMarginals n h)) :
    (Fintype.card κ - 1) * Real.log 2 ≤ 2 * n * ε := by
  have h := (hM.comp_rowCount_of_pure (ι := Fin n)).log_two_mul_le_of_oneWayMarginals fun x => by
    have heq : accurateMarginals x = accurateHistogramMarginals n (rowCount x) := by
      ext a
      simp only [mem_accurateMarginals, accurateHistogramMarginals, histogramMarginals_rowCount,
        Fintype.card_fin, Set.mem_ofPred_eq]
    rw [heq]
    exact hp (rowCount x) (by simpa only [Fintype.card_fin] using histogramWeight_rowCount x)
  rw [Fintype.card_fin] at h
  linarith

end PackingMarginals

section McShaneAndDe

variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- **Optimal row matching.** Any two datasets `x, y : ι → X` can be aligned by a permutation `σ`
of the rows of `y` so that `hammingDist x (y ∘ σ) = countExcess x y` (= `1 / 2` the `ℓ₁` distance
between their histograms). -/
theorem exists_perm_hammingDist_eq_countExcess [DecidableEq X] (x y : ι → X) :
    ∃ σ : Equiv.Perm ι, hammingDist x (y ∘ σ) = countExcess x y := by
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨σ, -, hmin⟩ := (Finset.univ : Finset (Equiv.Perm ι)).exists_min_image
    (fun σ => hammingDist x (y ∘ σ)) Finset.univ_nonempty
  refine ⟨σ, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    set z := y ∘ σ
    have heq : countExcess x y = ∑ a, (rowCount x a - rowCount z a) := by
      rw [← countExcess_comp_equiv_right x y σ, countExcess_apply]
    have hhd : hammingDist x z = ∑ a, #{i | x i ≠ z i ∧ x i = a} := by
      rw [hammingDist, Finset.card_eq_sum_card_fiberwise (f := x) fun _ _ => Finset.mem_univ _]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.filter_filter]
    obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt
      (by omega : ∑ a, (rowCount x a - rowCount z a) < ∑ a, #{i | x i ≠ z i ∧ x i = a})
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => x i = a)
      fun i => z i = a
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun i => z i = a)
      fun i => x i = a
    simp only [Finset.filter_filter, ← ne_eq] at h1 h2
    rw [← rowCount_apply] at h1 h2
    have hc : #{i | z i = a ∧ x i = a} = #{i | x i = a ∧ z i = a} :=
      congrArg Finset.card (Finset.filter_congr fun _ _ => and_comm)
    have hc1 : #{i | x i = a ∧ z i ≠ a} = #{i | x i ≠ z i ∧ x i = a} :=
      congrArg Finset.card (Finset.filter_congr fun _ _ =>
        ⟨fun ⟨h1, h2⟩ => ⟨fun h => h2 (h1 ▸ h.symm), h1⟩,
         fun ⟨h1, h2⟩ => ⟨h2, fun h => h1 (h2.trans h.symm)⟩⟩)
    have hc2 : #{i | z i = a ∧ x i ≠ a} = #{i | x i ≠ a ∧ z i = a} :=
      congrArg Finset.card (Finset.filter_congr fun _ _ => and_comm)
    rw [hc, hc2] at h2
    rw [hc1] at h1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #{i | x i ≠ z i ∧ x i = a})
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #{i | x i ≠ a ∧ z i = a})
    have hi' : x i ≠ z i ∧ x i = a := (Finset.mem_filter.mp hi).2
    have hj' : x j ≠ a ∧ z j = a := (Finset.mem_filter.mp hj).2
    let σ' : Equiv.Perm ι := σ * Equiv.swap i j
    have hsub : (Finset.univ.filter fun k => x k ≠ (y ∘ σ') k) ⊆
        (Finset.univ.filter fun k => x k ≠ z k).erase i := fun k hk => by
      have hk' : x k ≠ z (Equiv.swap i j k) := (Finset.mem_filter.mp hk).2
      have hki : k ≠ i := fun h => hk' (by subst h; rw [Equiv.swap_apply_left, hj'.2, hi'.2])
      refine Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases eq_or_ne k j with rfl | hkj
      · exact fun heq => hj'.1 (heq.trans hj'.2)
      · rwa [Equiv.swap_apply_of_ne_of_ne hki hkj] at hk'
    have hmem : i ∈ Finset.univ.filter fun k => x k ≠ z k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩
    have hlt' : hammingDist x (y ∘ σ') < hammingDist x (y ∘ σ) :=
      (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hmem)
    exact absurd (hmin σ' (Finset.mem_univ _)) (not_le.mpr hlt')
  · rw [← countExcess_comp_equiv_right x y σ]
    exact countExcess_le_hammingDist x (y ∘ σ)

omit [Fintype X] in
private theorem abs_sub_le_hammingDist_of_sensitivity [DecidableEq X] {F₀ : (ι → X) → ℝ}
    (hF : Sensitivity HammingAdjacent F₀ 1) (x y : ι → X) :
    |F₀ x - F₀ y| ≤ hammingDist x y := by
  suffices h : ∀ k : ℕ, ∀ x y : ι → X, hammingDist x y ≤ k → |F₀ x - F₀ y| ≤ k from
    h (hammingDist x y) x y le_rfl
  intro k
  induction k with
  | zero =>
    intro x y hxy
    obtain rfl := hammingDist_eq_zero.mp (Nat.le_zero.mp hxy)
    simp
  | succ k ih =>
    intro x y hxy
    obtain ⟨z, hxz, hzy⟩ := exists_hammingDist_le_and_hammingAdjacent hxy
    calc |F₀ x - F₀ y| ≤ |F₀ x - F₀ z| + |F₀ z - F₀ y| := abs_sub_le _ _ _
      _ ≤ (k : ℝ) + 1 := add_le_add (ih x z hxz) (hF hzy)
      _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **McShane `ℓ₁`-Lipschitz extension.** Any query `F₀ : (ι → X) → ℝ` that is invariant under
row permutations and has Hamming sensitivity at most `1` is `(1 / 2)`-Lipschitz in
`histogramL1Dist (rowCount ·)`, and extends to all of `Histogram X` with the same `(1 / 2)`-
Lipschitz constant in `histogramL1Dist` (hence sensitivity at most `1 / 2 ≤ 1` under
`HistogramAdjacent`). Proved directly via `Finset.univ.inf'` on `ℕ`-valued `Nat.dist` rather than
Mathlib's `LipschitzOnWith.extend_real` through `PiLp 1 (fun _ : X => ℕ)` to avoid `PiLp`
typeclass elaboration overhead. -/
theorem exists_histogram_lipschitz_extension [DecidableEq X] {F₀ : (ι → X) → ℝ}
    (hFsymm : ∀ (x : ι → X) (σ : Equiv.Perm ι), F₀ (x ∘ σ) = F₀ x)
    (hFsens : Sensitivity HammingAdjacent F₀ 1) :
    ∃ F : Histogram X → ℝ,
      (∀ h₁ h₂, |F h₁ - F h₂| ≤ (histogramL1Dist h₁ h₂ : ℝ) / 2) ∧
      ∀ x, F (rowCount x) = F₀ x := by
  classical
  rcases isEmpty_or_nonempty (ι → X) with hEmpty | hNe
  · exact ⟨fun _ => 0, fun _ _ => by simp only [sub_self, abs_zero]; positivity,
      fun x => False.elim (hEmpty.false x)⟩
  have hlip :
      ∀ x y : ι → X, |F₀ x - F₀ y| ≤ (histogramL1Dist (rowCount x) (rowCount y) : ℝ) / 2 := by
    intro x y
    obtain ⟨σ, hσ⟩ := exists_perm_hammingDist_eq_countExcess x y
    calc |F₀ x - F₀ y| = |F₀ x - F₀ (y ∘ σ)| := by rw [hFsymm y σ]
      _ ≤ hammingDist x (y ∘ σ) := abs_sub_le_hammingDist_of_sensitivity hFsens x (y ∘ σ)
      _ = countExcess x y := by rw [hσ]
      _ = (histogramL1Dist (rowCount x) (rowCount y) : ℝ) / 2 := by
          rw [histogramL1Dist_rowCount_eq_two_mul_countExcess]
          push_cast; ring
  let F : Histogram X → ℝ := fun h =>
    Finset.univ.inf' Finset.univ_nonempty fun y : ι → X =>
      F₀ y + (histogramL1Dist (rowCount y) h : ℝ) / 2
  have hle : ∀ h₁ h₂ : Histogram X, F h₁ ≤ F h₂ + (histogramL1Dist h₁ h₂ : ℝ) / 2 := by
    intro h₁ h₂
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
      fun y : ι → X => F₀ y + (histogramL1Dist (rowCount y) h₂ : ℝ) / 2
    calc F h₁ ≤ F₀ y + (histogramL1Dist (rowCount y) h₁ : ℝ) / 2 :=
          Finset.inf'_le _ (Finset.mem_univ y)
      _ ≤ F₀ y + (histogramL1Dist (rowCount y) h₂ : ℝ) / 2 + (histogramL1Dist h₁ h₂ : ℝ) / 2 := by
          have htri : histogramL1Dist (rowCount y) h₁ ≤
              histogramL1Dist (rowCount y) h₂ + histogramL1Dist h₁ h₂ :=
            (histogramL1Dist_triangle (rowCount y) h₂ h₁).trans_eq
              (by rw [histogramL1Dist_comm h₂ h₁])
          rw [add_assoc, ← add_div]
          gcongr
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr htri
      _ = F h₂ + (histogramL1Dist h₁ h₂ : ℝ) / 2 := by rw [← hy]
  refine ⟨F, fun h₁ h₂ => abs_le.mpr ⟨?_, ?_⟩, fun x => le_antisymm ?_ ?_⟩
  · have := hle h₂ h₁; rw [histogramL1Dist_comm] at this; linarith
  · have := hle h₁ h₂; linarith
  · calc F (rowCount x) ≤ F₀ x + (histogramL1Dist (rowCount x) (rowCount x) : ℝ) / 2 :=
          Finset.inf'_le _ (Finset.mem_univ x)
      _ = F₀ x := by simp
  · refine Finset.le_inf' _ _ fun y _ => ?_
    have := (abs_le.mp (hlip x y)).2
    rw [histogramL1Dist_comm] at this
    linarith

/-- **De's lower bound over a small universe in add/remove histogram adjacency [DworkRoth2014,
Theorem 8.8].** Let the universe `X` have `d ≥ 33` items, let `k ≥ 2`, let `ε ∈ (0, 1 / 36]`
(which covers the source's `ε ≤ 1 / 40`), and let `min (k, d) / (2 ε) ≤ n`. Then some query
`F : Histogram X → Fin k → ℝ` of `HistogramAdjacent` sensitivity at most `1` (in fact `1 / 2`)
satisfies: every `(ε, 0)`-private mechanism `M` for add/remove histogram adjacency has, on some
histogram `h` of total weight `n`, noise of `ℓ∞` norm at least `min (k, d) / (2048 ε)` with
probability more than `1 / 2`. The McShane `ℓ₁`-Lipschitz extension
`exists_histogram_lipschitz_extension` replaces Claim 8.9 of `[DworkRoth2014]`. -/
theorem exists_histogram_query_forall_exists_half_lt {k n : ℕ} (hk : 2 ≤ k)
    (hX : 33 ≤ Fintype.card X) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 36)
    (hn : min (k : ℝ) (Fintype.card X) / (2 * ε) ≤ n) :
    ∃ F : Histogram X → Fin k → ℝ,
      PointwiseSensitivity HistogramAdjacent F 1 ∧
      ∀ M : Histogram X → PMF (Fin k → ℝ), DifferentiallyPrivate HistogramAdjacent M ε 0 →
        ∃ h : Histogram X, histogramWeight h = n ∧
          2⁻¹ < (M h).toOuterMeasure
            {a | ∃ j, min (k : ℝ) (Fintype.card X) / (2048 * ε) ≤ |a j - F h j|} := by
  classical
  obtain ⟨F₀, hF₀symm, hF₀sens, hF₀⟩ := exists_symmetric_query_forall_exists_half_lt
    (ι := Fin n) (X := X) hk hX (ε := 2 * ε) (by linarith) (by linarith)
    (by simpa only [Fintype.card_fin] using hn)
  choose F hFlip hFeq using fun j : Fin k =>
    exists_histogram_lipschitz_extension (fun x σ => congrFun (hF₀symm x σ) j)
      (pointwiseSensitivity_iff.mp hF₀sens j)
  refine ⟨fun h j => F j h, fun h₁ h₂ h12 j => ?_, fun M hM => ?_⟩
  · have hdist : (histogramL1Dist h₁ h₂ : ℝ) ≤ 1 := by exact_mod_cast h12
    exact (hFlip j h₁ h₂).trans (by linarith)
  · obtain ⟨x, hx⟩ := hF₀ (fun x => M (rowCount x)) hM.comp_rowCount_of_pure
    refine ⟨rowCount x, by simpa only [Fintype.card_fin] using histogramWeight_rowCount x, ?_⟩
    have hFx : ∀ j, F j (rowCount x) = F₀ x j := fun j => hFeq j x
    simpa only [hFx, show 1024 * (2 * ε) = 2048 * ε by ring] using hx

end McShaneAndDe

end Cslib.Privacy
