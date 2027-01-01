/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Histogram
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.PMF.Mix
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-range histograms, bounded geometric mechanism, and sparse-histogram lower bounds

This module formalizes core distributional mechanisms and information-theoretic lower bounds from
Balcer and Vadhan's *Differential Privacy on Finite Computers*
[BalcerVadhan2018, §§3–5, §7]:

1. **Pure differential privacy via background mixture ([BalcerVadhan2018, §3, Algorithm 3.1 and
   Lemma 3.2 Part (i), p. 12]):** mixing any mechanism `M'` that lies within statistical distance
   `δ` of a pure `(ε, 0)`-private mechanism `M` with a background distribution `bg` of minimum
   point mass `pmin` at weight `γ ∈ [0, 1)` recovers exact `(ε, 0)`-differential privacy whenever
   `δ ≤ ((exp ε - 1) / (exp ε + 1)) · (γ / (1 - γ)) · pmin`
   (`DifferentiallyPrivate.mix_of_closeTo`), while staying within statistical distance `γ + δ` of
   `M` (`closeTo_mix_of_closeTo`).
2. **Counting-query privacy and the Bounded (Clamped) Geometric Mechanism
   ([BalcerVadhan2018, §4, Definition 4.1, Lemma 4.4, Algorithm 4.5, and Theorem 4.6,
   pp. 13–15]):** `CountAdjacent n` captures neighboring counts in `{0, ..., n}`, proved equivalent
   to `HammingAdjacent` on binary datasets `Fin n → Bool`
   (`differentiallyPrivate_countAdjacent_iff_bool`) and lifted to arbitrary data universes `X` per
   bin (`DifferentiallyPrivate.comp_rowCount_bin`, Lemma 4.4). Clamping `c + discreteLaplace (2/ε)`
   to `{0, ..., n}` gives `boundedGeometric n ε hε c`, with explicit closed-form boundary and
   interior point masses (`boundedGeometric_apply_zero`, `boundedGeometric_apply_of_pos_of_lt`,
   `boundedGeometric_apply_self`, `boundedGeometric_apply_of_gt`), pure `(ε / 2, 0)`-DP
   (`differentiallyPrivate_boundedGeometric`), and `(⌈(2 / ε) · log (1 / β)⌉, β)`-accuracy for
   `c ≤ n` (`boundedGeometric_accuracy`, `boundedGeometric_accuracy_ge`).
3. **Generic `BasicHistogram` composition and the Bounded Geometric Histogram
   ([BalcerVadhan2018, §5.1, Algorithm 5.1 and Theorem 5.2 Parts (i)–(iii), pp. 21–22]):**
   applying an `(ε / 2, 0)`-private counting-query mechanism `M` independently to each bin in a
   fixed finite subset `A ⊆ X` (`basicHistogram M A`) is `(ε, 0)`-private under `HammingAdjacent`
   (`differentiallyPrivate_basicHistogram`), preserves `(a, β)`-per-query accuracy
   (`basicHistogram_perQuery_accuracy`), and achieves `(a, 1 - (1 - β) ^ |A|)`-simultaneous
   accuracy (`basicHistogram_simultaneous_accuracy`, implying `(a, |A| · β)`-simultaneous accuracy
   in `basicHistogram_simultaneous_accuracy_union`). Instantiating `M` with `boundedGeometric` over
   all bins `X` yields `boundedGeometricHistogram`, supported on histograms with bin counts in
   `{0, ..., |ι|}` (`mem_support_boundedGeometricHistogram_le`), achieving `(ε, 0)`-DP
   (`differentiallyPrivate_boundedGeometricHistogram`), `(⌈(2 / ε) · log (1 / β)⌉, β)`-per-query
   accuracy (`boundedGeometricHistogram_perQuery_accuracy`), and
   `(⌈(2 / ε) · log (|X| / β)⌉, β)`-simultaneous accuracy
   (`boundedGeometricHistogram_simultaneous_accuracy`).
4. **Histogram and sparse-histogram accuracy lower bounds ([BalcerVadhan2018, §7, Theorems 7.1
   and 7.2 / Theorem 1.5, pp. 39–40]):** using Balcer–Vadhan's group-privacy bound
   `DifferentiallyPrivate.hammingDist_le_balcerVadhan` (Lemma 2.3, p. 7), we formalize:
   - Per-query error lower bounds (`perQuery_error_lowerBound_pure`,
     `perQuery_error_lowerBound_approx`, Theorem 7.1 Part (i));
   - Simultaneous error lower bounds (`simultaneous_error_lowerBound_pure`,
     `simultaneous_error_lowerBound_approx`, Theorem 7.1 Part (ii));
   - Sparse-histogram per-query error lower bounds for any mechanism whose outputs have at most
     `n'` nonzero bins (`sparseHistogram_perQuery_exp_bound`,
     `sparseHistogram_perQuery_lowerBound_pure`,
     `sparseHistogram_perQuery_lowerBound_pure_combined`,
     and `sparseHistogram_perQuery_lowerBound`, Theorem 7.2 / Theorem 1.5).

## Scope and model disclosures

* **Distributional (`PMF`) model (no Word-RAM running time):** All mechanisms are formalized at the
  level of discrete output laws (`PMF`), abstracting away word-RAM running times, bit-length
  accounting, and finite-precision sampling algorithms. Accordingly, the running-time clauses of
  Lemma 3.2 Part (ii) and Theorem 5.2 Part (iv), the rational-CDF samplers `GeoSample` and
  `FastSample` (Theorems 4.7, 4.10, 5.3, 5.6), the polynomial-time sparse histogram
  `PureSparseHistogram` (§6, Theorem 6.11), and the `(n + 1)`-wise independent compact histogram
  `CompactHistogram` (§8, Theorem 8.6) are not formalized here and remain open.
* **Lower-bound output codomain and explicit non-degeneracy hypotheses:** Theorems 7.1 and 7.2 are
  stated for real-valued histogram outputs `M : (ι → X) → PMF (X → ℝ)`, strictly generalizing
  `ℕ`-valued histograms `Histogram X = X → ℕ` (which embed via `Nat.cast` without changing
  non-zero support sizes). Compared to the printed statements on pp. 39–40 of
  [BalcerVadhan2018], we make the implicit non-degeneracy hypotheses explicit: `[Nontrivial X]`
  (`|X| ≥ 2`) for Theorem 7.1 Parts (i)–(ii) and the combined Theorem 7.2 bound (since at
  `|X| = 1`, outputting the constant true count `n` deterministically achieves `a = 0` with
  `(ε, 0)`-privacy and `n' = 1`), `0 < n'` for logarithmic sparsity bounds, and `0 < δ` for
  approximate-DP bounds containing `log (ε / (4 * δ))` (with dedicated `δ = 0` pure-DP theorems
  omitting the `δ` branch).
* **Printed proof slip repaired in Theorem 7.2 (p. 40):** The proof of Theorem 7.2 on p. 40 of
  [BalcerVadhan2018] sets `m = ⌈2 a⌉` and counts `{x ∈ X : M(D^{(x₀)})_x ≥ a}`, which breaks at
  `a = 0` (where `m = 0` and `h_x ≥ 0` holds for all `x ∈ X`, not at most `n'` bins). Setting
  `m = ⌊2 a⌋₊ + 1` (still `≤ n` whenever `a < n / 2` and `≤ 2 a + 1`) ensures `h_x > 0`, so
  `{x ∈ X : h x ≠ 0}` has cardinality at most `n'` even at `a = 0`.

## Main definitions

* `Cslib.Privacy.CountAdjacent`: adjacency on counts in `{0, ..., n}` differing by at most `1`.
* `Cslib.Privacy.clampNat`: clamping an integer to `{0, ..., n}`.
* `Cslib.Privacy.boundedGeometric`: the bounded (clamped) geometric mechanism on `{0, ..., n}`.
* `Cslib.Privacy.basicHistogram`: generic coordinatewise histogram mechanism on a fixed subset
  `A : Finset X`.
* `Cslib.Privacy.boundedGeometricHistogram`: full bounded geometric histogram over `X`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.mix_of_closeTo`,
  `Cslib.Privacy.closeTo_mix_of_closeTo`: pure-DP recovery by background mixture
  ([BalcerVadhan2018, Lemma 3.2 Part (i)]).
* `Cslib.Privacy.differentiallyPrivate_countAdjacent_iff_bool`,
  `Cslib.Privacy.DifferentiallyPrivate.comp_rowCount_bin`: counting-query privacy equivalence and
  per-bin transfer ([BalcerVadhan2018, Definition 4.1, Lemma 4.4]).
* `Cslib.Privacy.differentiallyPrivate_boundedGeometric`,
  `Cslib.Privacy.boundedGeometric_accuracy`,
  `Cslib.Privacy.boundedGeometric_accuracy_ge`: Bounded Geometric Mechanism privacy and accuracy
  ([BalcerVadhan2018, Theorem 4.6]).
* `Cslib.Privacy.differentiallyPrivate_basicHistogram`,
  `Cslib.Privacy.basicHistogram_perQuery_accuracy`,
  `Cslib.Privacy.basicHistogram_simultaneous_accuracy`: generic `BasicHistogram` privacy and
  accuracy ([BalcerVadhan2018, Theorem 5.2 Parts (i)–(iii)]).
* `Cslib.Privacy.differentiallyPrivate_boundedGeometricHistogram`,
  `Cslib.Privacy.boundedGeometricHistogram_perQuery_accuracy`,
  `Cslib.Privacy.boundedGeometricHistogram_simultaneous_accuracy`: full Bounded Geometric Histogram.
* `Cslib.Privacy.perQuery_error_lowerBound_pure`,
  `Cslib.Privacy.perQuery_error_lowerBound_approx`,
  `Cslib.Privacy.simultaneous_error_lowerBound_pure`,
  `Cslib.Privacy.simultaneous_error_lowerBound_approx`: histogram error lower bounds
  ([BalcerVadhan2018, Theorem 7.1]).
* `Cslib.Privacy.sparseHistogram_perQuery_lowerBound_pure`,
  `Cslib.Privacy.sparseHistogram_perQuery_lowerBound_pure_combined`,
  `Cslib.Privacy.sparseHistogram_perQuery_lowerBound`: sparse-histogram per-query error lower
  bounds ([BalcerVadhan2018, Theorem 1.5 / Theorem 7.2]).

## References

* [BalcerVadhan2018]
* [GhoshRoughgardenSundararajan2012]
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

/-! ### Section 1: Pure DP from statistical closeness and background mixture (Lemma 3.2) -/

section BackgroundMixture

variable {D R : Type*}

/-- **Pure differential privacy via background mixture** ([BalcerVadhan2018, §3, Algorithm 3.1 and
Lemma 3.2 Part (i), eq. (1), p. 12]): if `M` is `(ε, 0)`-private, `M'` is within statistical
distance `δ` of `M` on every input, `bg` assigns probability at least `pmin` to every output `r`,
and `δ ≤ ((exp ε - 1) / (exp ε + 1)) · (γ / (1 - γ)) · pmin` for `γ ∈ [0, 1)`, then releasing `bg`
with probability `γ` and `M' x` with probability `1 - γ` is `(ε, 0)`-private. -/
theorem DifferentiallyPrivate.mix_of_closeTo {Adj : D → D → Prop} {M M' : D → PMF R}
    {bg : PMF R} {ε δ pmin : ℝ} {γ : I}
    (hM : DifferentiallyPrivate Adj M ε 0) (hγ : (γ : ℝ) < 1)
    (hclose : ∀ x, Probability.CloseTo (M x) (M' x) (ENNReal.ofReal δ))
    (hpmin : ∀ r, ENNReal.ofReal pmin ≤ bg r)
    (hδ : δ ≤ (Real.exp ε - 1) / (Real.exp ε + 1) * ((γ : ℝ) / (1 - γ)) * pmin) :
    DifferentiallyPrivate Adj (fun x => Probability.PMF.mix γ bg (M' x)) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
  have hε : 0 ≤ ε := nonneg_of_apply_le_exp_mul (DifferentiallyPrivate.iff_apply_le.mp hM hxy)
  have h1γ_pos : 0 < 1 - (γ : ℝ) := sub_pos.mpr hγ
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hden_pos : 0 < Real.exp ε + 1 := by linarith
  have hMxy : (M x r).toReal ≤ Real.exp ε * (M y r).toReal := by
    have h := DifferentiallyPrivate.iff_apply_le.mp hM hxy r
    ennreal_to_real at h
    exact h
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (Probability.PMF.mix γ bg (M' x)) r),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (Probability.PMF.mix γ bg (M' y)) r),
    ← ENNReal.ofReal_mul hexp_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Probability.PMF.mix_apply_toReal, Probability.PMF.mix_apply_toReal]
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · have hEq (z : D) : M' z r = M z r := by
      have h1 := (hclose z).symm {r}
      have h2 := hclose z {r}
      rw [ENNReal.ofReal_of_nonpos hδ0, add_zero, PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_apply_singleton] at h1 h2
      exact le_antisymm h1 h2
    rw [hEq x, hEq y]
    have h1e : 1 ≤ Real.exp ε := Real.one_le_exp hε
    have hbg0 : 0 ≤ (γ : ℝ) * (bg r).toReal := mul_nonneg γ.property.1 ENNReal.toReal_nonneg
    nlinarith
  · have hx' : (M' x r).toReal ≤ (M x r).toReal + δ := by
      have h := (hclose x).symm {r}
      rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
      ennreal_to_real at h
      exact h
    have hy' : (M y r).toReal ≤ (M' y r).toReal + δ := by
      have h := hclose y {r}
      rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
      ennreal_to_real at h
      exact h
    have hp : pmin ≤ (bg r).toReal := by
      have h := hpmin r
      rcases le_or_gt pmin 0 with hp0 | hp0
      · exact hp0.trans ENNReal.toReal_nonneg
      · ennreal_to_real at h
        exact h
    have hscaled : (Real.exp ε + 1) * (1 - (γ : ℝ)) * δ ≤
        (Real.exp ε - 1) * (γ : ℝ) * pmin := by
      have hmul := mul_le_mul_of_nonneg_left hδ (mul_nonneg hden_pos.le h1γ_pos.le)
      refine hmul.trans_eq ?_
      field_simp
    have hbg_step : (Real.exp ε - 1) * (γ : ℝ) * pmin ≤
        (Real.exp ε - 1) * (γ : ℝ) * (bg r).toReal :=
      mul_le_mul_of_nonneg_left hp
        (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) γ.property.1)
    have hchain : (M' x r).toReal ≤ Real.exp ε * (M' y r).toReal + (Real.exp ε + 1) * δ := by
      have h1 : Real.exp ε * (M y r).toReal ≤ Real.exp ε * ((M' y r).toReal + δ) :=
        mul_le_mul_of_nonneg_left hy' hexp_pos.le
      linarith
    have hmix_step : (1 - (γ : ℝ)) * (M' x r).toReal ≤
        (1 - (γ : ℝ)) * (Real.exp ε * (M' y r).toReal + (Real.exp ε + 1) * δ) :=
      mul_le_mul_of_nonneg_left hchain h1γ_pos.le
    linarith

/-- **Statistical distance of a background mixture** ([BalcerVadhan2018, §3, p. 12]): mixing a
distribution `μ'` at distance at most `η` from `μ` with an arbitrary distribution `bg` at weight
`γ` stays within statistical distance `γ + η` of `μ`. -/
theorem closeTo_mix_of_closeTo {μ μ' bg : PMF R} {γ : I} {η : ℝ≥0∞}
    (hclose : Probability.CloseTo μ' μ η) :
    Probability.CloseTo (Probability.PMF.mix γ bg μ') μ (ENNReal.ofReal γ + η) :=
  (Probability.CloseTo.of_le_apply γ.property.1 fun r => by
    rw [Probability.PMF.mix_apply]
    exact le_add_self).trans hclose

end BackgroundMixture

/-! ### Section 2: Counting-query privacy and Bounded Geometric Mechanism (Section 4) -/

section BoundedGeometric

/-- Adjacency on integer counts in `{0, ..., n}` differing by at most `1`, corresponding to
neighboring binary datasets in `{0, 1} ^ n` ([BalcerVadhan2018, §4, Definition 4.1, p. 13]). -/
@[expose] def CountAdjacent (n : ℕ) (c₁ c₂ : ℕ) : Prop :=
  c₁ ≤ n ∧ c₂ ≤ n ∧ Nat.dist c₁ c₂ ≤ 1

/-- `CountAdjacent n` is reflexive on `{0, ..., n}`. -/
theorem CountAdjacent.refl {n c : ℕ} (hc : c ≤ n) : CountAdjacent n c c :=
  ⟨hc, hc, by simp⟩

/-- `CountAdjacent n` is symmetric. -/
theorem CountAdjacent.symm {n c₁ c₂ : ℕ} (h : CountAdjacent n c₁ c₂) : CountAdjacent n c₂ c₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  rw [Nat.dist_comm]
  exact h.2.2

/-- Every bin count `rowCount D x` is bounded above by the dataset size `|ι|`. -/
private theorem rowCount_le_card {ι X : Type*} [Fintype ι] [DecidableEq X] (D : ι → X) (x : X) :
    rowCount D x ≤ Fintype.card ι := by
  rw [rowCount_apply]
  exact Finset.card_filter_le Finset.univ (fun i => D i = x)

/-- Equivalence between `CountAdjacent n` privacy and [BalcerVadhan2018, §4, Definition 4.1, p. 13]
(privacy for binary counting queries on `Fin n → Bool`). -/
theorem differentiallyPrivate_countAdjacent_iff_bool {R : Type*} (n : ℕ) (M : ℕ → PMF R)
    {ε : ℝ} {δ : ℝ≥0∞} :
    DifferentiallyPrivate (CountAdjacent n) M ε δ ↔
      DifferentiallyPrivate HammingAdjacent (fun D : Fin n → Bool => M (rowCount D true)) ε δ := by
  constructor
  · intro hM
    refine hM.comp (fun D : Fin n → Bool => rowCount D true) fun D₁ D₂ h12 => ⟨?_, ?_, ?_⟩
    · simpa only [Fintype.card_fin] using rowCount_le_card D₁ true
    · simpa only [Fintype.card_fin] using rowCount_le_card D₂ true
    · exact natDist_rowCount_le_one_of_hammingAdjacent h12 true
  · intro hM c₁ c₂ ⟨hc₁, hc₂, hdist⟩ S
    let D (c : ℕ) : Fin n → Bool := fun i => decide (i.val < c)
    have hcount (c : ℕ) (hc : c ≤ n) : rowCount (D c) true = c := by
      rw [rowCount_apply]
      have hcard : (Finset.univ.filter fun i : Fin n => i.val < c).card =
          (Finset.univ : Finset (Fin c)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hc⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      simpa only [D, decide_eq_true_eq, Finset.card_univ, Fintype.card_fin] using hcard
    have hadj : HammingAdjacent (D c₁) (D c₂) := by
      intro i hi j hj
      simp only [Set.mem_ofPred_eq, D, ne_eq, decide_eq_decide] at hi hj
      unfold Nat.dist at hdist
      ext
      omega
    have h := hM hadj S
    dsimp only at h
    rwa [hcount c₁ hc₁, hcount c₂ hc₂] at h

/-- **Per-bin transfer for counting-query mechanisms** ([BalcerVadhan2018, §4, Lemma 4.4, p. 13]):
if `M` is `(ε, δ)`-private for `CountAdjacent n` and `|ι| ≤ n`, then applying `M` to the bin count
`rowCount D x` of any fixed element `x : X` is `(ε, δ)`-private for `HammingAdjacent`. -/
theorem DifferentiallyPrivate.comp_rowCount_bin {ι X R : Type*} [Fintype ι] [DecidableEq X]
    {n : ℕ} (hn : Fintype.card ι ≤ n) {M : ℕ → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate (CountAdjacent n) M ε δ) (x : X) :
    DifferentiallyPrivate HammingAdjacent (fun D : ι → X => M (rowCount D x)) ε δ :=
  hM.comp (fun D : ι → X => rowCount D x) fun D₁ D₂ h12 =>
    ⟨(rowCount_le_card D₁ x).trans hn,
      (rowCount_le_card D₂ x).trans hn,
      natDist_rowCount_le_one_of_hammingAdjacent h12 x⟩

/-- Clamp an integer `z` to `{0, ..., n}`: `0` if `z ≤ 0`, `n` if `n ≤ z`, and `z` otherwise
([BalcerVadhan2018, §4.1, Algorithm 4.5, p. 14]). -/
@[expose] def clampNat (n : ℕ) (z : ℤ) : ℕ :=
  min z.toNat n

/-- Clamping always lands in `{0, ..., n}`. -/
@[simp] theorem clampNat_le (n : ℕ) (z : ℤ) : clampNat n z ≤ n :=
  Nat.min_le_right _ _

/-- Clamping at `n = 0` always returns `0`. -/
@[simp] theorem clampNat_zero (z : ℤ) : clampNat 0 z = 0 :=
  Nat.min_zero _

/-- Clamping `c + z` to `{0, ..., n}` never increases the distance to `c ∈ {0, ..., n}`. -/
theorem abs_clampNat_sub_le (n : ℕ) {c : ℕ} (hc : c ≤ n) (z : ℤ) :
    |(clampNat n ((c : ℤ) + z) : ℝ) - c| ≤ |(z : ℝ)| := by
  have hZ : |((clampNat n ((c : ℤ) + z) : ℤ) - c)| ≤ |z| := by
    unfold clampNat
    rw [abs_le]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      omega
    · rw [abs_of_nonpos hz]
      omega
  exact_mod_cast hZ

/-- **The Bounded (Clamped) Geometric Mechanism** ([BalcerVadhan2018, §4.1, Algorithm 4.5, p. 14];
[GhoshRoughgardenSundararajan2012]): adds `discreteLaplace (2 / ε)` noise to `c` and clamps the
result to `{0, ..., n}`. -/
noncomputable def boundedGeometric (n : ℕ) (ε : ℝ) (hε : 0 < ε) (c : ℕ) : PMF ℕ :=
  (discreteLaplace (2 / ε) (by positivity)).map fun z => clampNat n ((c : ℤ) + z)

/-- Defining pushforward equation for `boundedGeometric`. -/
theorem boundedGeometric_eq_map (n : ℕ) (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    boundedGeometric n ε hε c =
      (discreteLaplace (2 / ε) (by positivity)).map fun z => clampNat n ((c : ℤ) + z) := by
  rfl

/-- Every output in the support of `boundedGeometric n ε hε c` lies in `{0, ..., n}`. -/
theorem mem_support_boundedGeometric_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (c : ℕ) {y : ℕ}
    (hy : y ∈ (boundedGeometric n ε hε c).support) : y ≤ n := by
  rw [boundedGeometric, PMF.support_map] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact clampNat_le n _

/-- At upper bound `n = 0`, `boundedGeometric` is the point mass at `0`. -/
@[simp] theorem boundedGeometric_zero_bound {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    boundedGeometric 0 ε hε c = PMF.pure 0 := by
  rw [boundedGeometric]
  simp only [clampNat_zero]
  exact PMF.map_const _ 0

/-- Output values strictly above `n` have probability zero. -/
theorem boundedGeometric_apply_of_gt {n k : ℕ} (hk : n < k) {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    boundedGeometric n ε hε c k = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hy =>
    not_lt_of_ge (mem_support_boundedGeometric_le n hε c hy) hk

/-- Lower-boundary mass of `boundedGeometric n ε hε c` at `k = 0` (for `0 < n`):
`Pr[c + Z ≤ 0] = exp (-(ε / 2) * (c - 1)) / (exp (ε / 2) + 1)`. -/
theorem boundedGeometric_apply_zero {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    boundedGeometric n ε hε c 0 =
      ENNReal.ofReal (Real.exp (-(ε / 2) * ((c : ℝ) - 1)) / (Real.exp (ε / 2) + 1)) := by
  rw [← PMF.toOuterMeasure_apply_singleton, boundedGeometric, PMF.toOuterMeasure_map_apply]
  have hpre : (fun z : ℤ => clampNat n ((c : ℤ) + z)) ⁻¹' {0} = Set.Iic (-(c : ℤ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic, clampNat]
    omega
  rw [hpre]
  have hscale : (2 : ℝ) / ε = 1 / (ε / 2) := by field_simp
  simpa only [hscale] using discreteLaplace_toOuterMeasure_Iic (half_pos hε) c

/-- Interior mass of `boundedGeometric n ε hε c` at `0 < k < n`: equals the unclamped
`discreteLaplace (2 / ε)` mass at `k - c`. -/
theorem boundedGeometric_apply_of_pos_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    boundedGeometric n ε hε c k = discreteLaplace (2 / ε) (by positivity) ((k : ℤ) - c) := by
  rw [boundedGeometric]
  refine Probability.PMF.map_apply_eq_of_unique _ (a₀ := (k : ℤ) - c) ?_ ?_
  · unfold clampNat
    omega
  · intro z _ hz
    unfold clampNat at hz
    omega

/-- Upper-boundary mass of `boundedGeometric n ε hε c` at `k = n` (for `0 < n` and `c ≤ n`):
`Pr[c + Z ≥ n] = exp (-(ε / 2) * ((n - c : ℕ) - 1)) / (exp (ε / 2) + 1)`. -/
theorem boundedGeometric_apply_self {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    {c : ℕ} (hc : c ≤ n) :
    boundedGeometric n ε hε c n =
      ENNReal.ofReal (Real.exp (-(ε / 2) * (((n - c : ℕ) : ℝ) - 1)) / (Real.exp (ε / 2) + 1)) := by
  rw [← PMF.toOuterMeasure_apply_singleton, boundedGeometric, PMF.toOuterMeasure_map_apply]
  have hpre : (fun z : ℤ => clampNat n ((c : ℤ) + z)) ⁻¹' {n} = Set.Ici ((n - c : ℕ) : ℤ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, clampNat]
    omega
  rw [hpre]
  have hscale : (2 : ℝ) / ε = 1 / (ε / 2) := by field_simp
  simpa only [hscale] using discreteLaplace_toOuterMeasure_Ici (half_pos hε) (n - c)

/-- **Privacy of the Bounded Geometric Mechanism** ([BalcerVadhan2018, §4.1, Theorem 4.6 Part (i),
p. 14]; [GhoshRoughgardenSundararajan2012]): `boundedGeometric n ε hε` is `(ε / 2, 0)`-private
for neighboring integer counts `Nat.dist c₁ c₂ ≤ 1`. -/
theorem differentiallyPrivate_boundedGeometric (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate (fun c₁ c₂ : ℕ => Nat.dist c₁ c₂ ≤ 1)
      (boundedGeometric n ε hε) (ε / 2) 0 := by
  have hsens : Sensitivity (fun c₁ c₂ : ℕ => Nat.dist c₁ c₂ ≤ 1)
      (fun c : ℕ => ((c : ℤ) : ℝ)) 1 := by
    intro c₁ c₂ h12
    have hnat : ((c₁ : ℤ) - (c₂ : ℤ)).natAbs = Nat.dist c₁ c₂ := by
      unfold Nat.dist
      omega
    have hreal : |((c₁ : ℤ) : ℝ) - ((c₂ : ℤ) : ℝ)| = (Nat.dist c₁ c₂ : ℝ) := by
      rw [← hnat, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    cast_linarith [hreal, h12]
  have hdl := differentiallyPrivate_addNoise_discreteLaplace one_pos hsens (half_pos hε)
  have hpost := hdl.map (clampNat n)
  convert hpost using 1
  funext c
  rw [boundedGeometric, addNoise_eq_map, PMF.map_comp]
  have hscale : (2 : ℝ) / ε = 1 / (ε / 2) := by field_simp
  simp only [hscale, Function.comp_def]

/-- **Per-query failure-probability bound for the Bounded Geometric Mechanism**
([BalcerVadhan2018, §4.1, Theorem 4.6 Part (ii), pp. 14–15]): for `ε > 0`, `β > 0`, and `c ≤ n`,
the clamped output deviates from `c` by strictly more than `⌈(2 / ε) * log (1 / β)⌉₊` with
probability at most `β`. -/
theorem boundedGeometric_accuracy (n : ℕ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) {c : ℕ}
    (hc : c ≤ n) :
    (boundedGeometric n ε hε c).toOuterMeasure
        {y | (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ) < |(y : ℝ) - c|} ≤
      ENNReal.ofReal β := by
  rcases le_or_gt 1 β with hβ1 | hβ1
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1)
  set m : ℕ := ⌈(2 / ε) * Real.log (1 / β)⌉₊
  rw [boundedGeometric, PMF.toOuterMeasure_map_apply]
  have hsub : (fun z : ℤ => clampNat n ((c : ℤ) + z)) ⁻¹'
        {y | (m : ℝ) < |(y : ℝ) - c|} ⊆ {z : ℤ | m + 1 ≤ z.natAbs} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    have hlt : (m : ℝ) < |(z : ℝ)| := hz.trans_le (abs_clampNat_sub_le n hc z)
    have hcast : (m : ℝ) < (z.natAbs : ℝ) := by rwa [Nat.cast_natAbs, Int.cast_abs]
    have hnat : m < z.natAbs := Nat.cast_lt.mp hcast
    omega
  refine ((discreteLaplace (2 / ε) (by positivity)).toOuterMeasure.mono hsub).trans ?_
  change (discreteLaplace (2 / ε) (by positivity)).toOuterMeasure {z | m + 1 ≤ z.natAbs} ≤ _
  rw [discreteLaplace_toOuterMeasure_le_natAbs (2 / ε) (by positivity)
    (m := m + 1) (Nat.succ_ne_zero m)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : (2 / ε) * Real.log (1 / β) ≤ (m : ℝ) := Nat.le_ceil _
  have hexp_le : Real.exp (-(m : ℝ) * (ε / 2)) ≤ β := by
    have harg : -(m : ℝ) * (ε / 2) ≤ Real.log β := by
      have hlog : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
      rw [hlog] at hm
      have hmul := mul_le_mul_of_nonneg_right hm (half_pos hε).le
      have hcancel : (2 / ε) * (-Real.log β) * (ε / 2) = -Real.log β := by field_simp
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hβ)
  have hrewrite : 2 * Real.exp (-((m + 1 : ℕ) : ℝ) / (2 / ε)) / (1 + Real.exp (-1 / (2 / ε))) =
      2 * Real.exp (-(m : ℝ) * (ε / 2)) / (Real.exp (ε / 2) + 1) := by
    have hepos : Real.exp (ε / 2) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp (-((m + 1 : ℕ) : ℝ) / (2 / ε)) =
        Real.exp (-(m : ℝ) * (ε / 2)) * (Real.exp (ε / 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have h2 : Real.exp (-1 / (2 / ε)) = (Real.exp (ε / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      field_simp
    rw [h1, h2]
    field_simp
  rw [hrewrite]
  have hden : (2 : ℝ) ≤ Real.exp (ε / 2) + 1 := by
    linarith [Real.one_le_exp (half_pos hε).le]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Per-query success-probability form for the Bounded Geometric Mechanism**
([BalcerVadhan2018, §4.1, Theorem 4.6 Part (ii), pp. 14–15]): for `ε > 0`, `β > 0`, and `c ≤ n`,
`Pr[|boundedGeometric n ε hε c - c| ≤ ⌈(2 / ε) * log (1 / β)⌉₊] ≥ 1 - β`. -/
theorem boundedGeometric_accuracy_ge (n : ℕ) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) {c : ℕ}
    (hc : c ≤ n) :
    ENNReal.ofReal (1 - β) ≤
      (boundedGeometric n ε hε c).toOuterMeasure
        {y | |(y : ℝ) - c| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)} := by
  have hcompl : {y : ℕ | |(y : ℝ) - c| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)}ᶜ =
      {y : ℕ | (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ) < |(y : ℝ) - c|} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hfail := boundedGeometric_accuracy n hε hβ hc
  rw [← hcompl] at hfail
  have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (boundedGeometric n ε hε c)
    {y : ℕ | |(y : ℝ) - c| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)}
  rcases le_or_gt 1 β with hβ1 | hβ1
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  · ennreal_to_real at hfail hsum ⊢
    linarith

end BoundedGeometric

/-! ### Section 3: Generic `BasicHistogram` and Bounded Geometric Histogram (Section 5.1) -/

section BasicHistogram

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- **Generic coordinatewise histogram mechanism `BasicHistogram_{M, A}`**
([BalcerVadhan2018, §5.1, Algorithm 5.1, p. 21]): independently applies the counting-query
mechanism `M` to the true count `rowCount D x` of each bin `x ∈ A` for a fixed finite set
`A : Finset X`. -/
noncomputable def basicHistogram (M : ℕ → PMF ℕ) (A : Finset X) (D : ι → X) : PMF (A → ℕ) :=
  Probability.PMF.piFintype fun x : A => M (rowCount D x.val)

/-- Defining product equation for `basicHistogram`. -/
theorem basicHistogram_eq_piFintype (M : ℕ → PMF ℕ) (A : Finset X) (D : ι → X) :
    basicHistogram M A D = Probability.PMF.piFintype fun x : A => M (rowCount D x.val) := by
  rfl

/-- **Privacy of `basicHistogram`** ([BalcerVadhan2018, §5.1, Theorem 5.2 Part (i), pp. 21–22]):
if `M` is `(ε / 2, 0)`-private for `CountAdjacent n` and `|ι| ≤ n`, then `basicHistogram M A` is
`(ε, 0)`-private under `HammingAdjacent`. -/
theorem differentiallyPrivate_basicHistogram {n : ℕ} (hn : Fintype.card ι ≤ n)
    {M : ℕ → PMF ℕ} {ε : ℝ} (hM : DifferentiallyPrivate (CountAdjacent n) M (ε / 2) 0)
    (A : Finset X) :
    DifferentiallyPrivate HammingAdjacent (basicHistogram (ι := ι) M A) ε 0 := by
  have hε2 : 0 ≤ ε / 2 :=
    nonneg_of_apply_le_exp_mul
      (DifferentiallyPrivate.iff_apply_le.mp hM (CountAdjacent.refl (Nat.zero_le n)))
  have hε : 0 ≤ ε := by linarith
  refine DifferentiallyPrivate.of_apply_le fun D₁ D₂ h12 h => ?_
  simp only [basicHistogram, Probability.PMF.piFintype_apply]
  by_cases heq : D₁ = D₂
  · subst heq
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  let S : Finset A := Finset.univ.filter fun x : A => x.val = D₁ i ∨ x.val = D₂ i
  have hScard : S.card ≤ 2 := by
    have himg : S.image Subtype.val ⊆ {D₁ i, D₂ i} := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hx).2
    calc S.card = (S.image Subtype.val).card :=
          (Finset.card_image_of_injective S Subtype.val_injective).symm
      _ ≤ ({D₁ i, D₂ i} : Finset X).card := Finset.card_le_card himg
      _ ≤ 2 := Finset.card_le_two
  have hbin (x : A) :
      M (rowCount D₁ x.val) (h x) ≤
        ENNReal.ofReal (Real.exp (ε / 2)) * M (rowCount D₂ x.val) (h x) :=
    DifferentiallyPrivate.iff_apply_le.mp (hM.comp_rowCount_bin hn x.val) h12 (h x)
  have hout (x : A) (hx : x ∉ S) :
      M (rowCount D₁ x.val) (h x) = M (rowCount D₂ x.val) (h x) := by
    have hne : x.val ≠ D₁ i ∧ x.val ≠ D₂ i := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] using hx
    rw [rowCount_eq_of_ne_of_hammingAdjacent h12 hi hne.1 hne.2]
  rw [← Finset.prod_mul_prod_compl S,
    ← Finset.prod_mul_prod_compl S (f := fun x : A => M (rowCount D₂ x.val) (h x))]
  have hcompl : ∏ x ∈ Sᶜ, M (rowCount D₁ x.val) (h x) = ∏ x ∈ Sᶜ, M (rowCount D₂ x.val) (h x) :=
    Finset.prod_congr rfl fun x hx => hout x (Finset.mem_compl.mp hx)
  rw [hcompl, ← mul_assoc]
  gcongr
  calc ∏ x ∈ S, M (rowCount D₁ x.val) (h x)
      ≤ ∏ x ∈ S, (ENNReal.ofReal (Real.exp (ε / 2)) * M (rowCount D₂ x.val) (h x)) :=
        Finset.prod_le_prod fun x _ => hbin x
    _ = ENNReal.ofReal (Real.exp (ε / 2)) ^ S.card * ∏ x ∈ S, M (rowCount D₂ x.val) (h x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ENNReal.ofReal (Real.exp ε) * ∏ x ∈ S, M (rowCount D₂ x.val) (h x) := by
        gcongr
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        cast_nlinarith [hScard, hε2]

/-- **Per-query accuracy of `basicHistogram`** ([BalcerVadhan2018, §5.1, Theorem 5.2 Part (ii),
pp. 21–22]): each coordinate `x ∈ A` of `basicHistogram M A D` inherits the `(a, β)`-accuracy of
`M` on `c ≤ n`. -/
theorem basicHistogram_perQuery_accuracy {n : ℕ} (hn : Fintype.card ι ≤ n)
    {M : ℕ → PMF ℕ} {a β : ℝ}
    (hacc : ∀ c ≤ n, ENNReal.ofReal (1 - β) ≤ (M c).toOuterMeasure {y | |(y : ℝ) - c| ≤ a})
    (A : Finset X) (D : ι → X) (x : A) :
    ENNReal.ofReal (1 - β) ≤
      (basicHistogram M A D).toOuterMeasure {h | |(h x : ℝ) - rowCount D x.val| ≤ a} := by
  have hpre : {h : A → ℕ | |(h x : ℝ) - rowCount D x.val| ≤ a} =
      (fun h : A → ℕ => h x) ⁻¹' {y : ℕ | |(y : ℝ) - rowCount D x.val| ≤ a} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, basicHistogram, Probability.PMF.piFintype_map_eval]
  exact hacc (rowCount D x.val) ((rowCount_le_card D x.val).trans hn)

/-- **Simultaneous accuracy of `basicHistogram` (independent-product bound)**
([BalcerVadhan2018, §5.1, Theorem 5.2 Part (iii), pp. 21–22]): if `M` has `(a, β)`-accuracy on
`{0, ..., n}` (`β ≤ 1`), then all bins in `A` are simultaneously within error `a` with probability
at least `(1 - β) ^ |A|`. -/
theorem basicHistogram_simultaneous_accuracy {n : ℕ} (hn : Fintype.card ι ≤ n)
    {M : ℕ → PMF ℕ} {a β : ℝ} (hβ1 : β ≤ 1)
    (hacc : ∀ c ≤ n, ENNReal.ofReal (1 - β) ≤ (M c).toOuterMeasure {y | |(y : ℝ) - c| ≤ a})
    (A : Finset X) (D : ι → X) :
    ENNReal.ofReal ((1 - β) ^ A.card) ≤
      (basicHistogram M A D).toOuterMeasure {h | ∀ x : A, |(h x : ℝ) - rowCount D x.val| ≤ a} := by
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  rw [basicHistogram, Probability.PMF.piFintype_eq_map_piFin _ e, PMF.toOuterMeasure_map_apply]
  have hpre : (fun v : Fin (Fintype.card A) → ℕ => fun x : A => v (e.symm x)) ⁻¹'
        {h | ∀ x : A, |(h x : ℝ) - rowCount D x.val| ≤ a} =
      {v | ∀ i : Fin (Fintype.card A), v i ∈ {y : ℕ | |(y : ℝ) - rowCount D (e i).val| ≤ a}} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun hv i => by simpa only [Equiv.symm_apply_apply] using hv (e i),
      fun hv x => by simpa only [Equiv.apply_symm_apply] using hv (e.symm x)⟩
  rw [hpre, Probability.PMF.toOuterMeasure_piFin_forall]
  calc ENNReal.ofReal ((1 - β) ^ A.card)
      = ∏ _i : Fin (Fintype.card A), ENNReal.ofReal (1 - β) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
          ENNReal.ofReal_pow (sub_nonneg.mpr hβ1)]
    _ ≤ ∏ i : Fin (Fintype.card A),
          (M (rowCount D (e i).val)).toOuterMeasure {y | |(y : ℝ) - rowCount D (e i).val| ≤ a} :=
        Finset.prod_le_prod fun i _ =>
          hacc (rowCount D (e i).val) ((rowCount_le_card D (e i).val).trans hn)

/-- **Simultaneous accuracy of `basicHistogram` (linearized union-bound corollary)**
([BalcerVadhan2018, §5.1, Theorem 5.2 Part (iii), pp. 21–22]):
`Pr[∀ x ∈ A, |h x - c_x(D)| ≤ a] ≥ 1 - |A| * β`. -/
theorem basicHistogram_simultaneous_accuracy_union {n : ℕ} (hn : Fintype.card ι ≤ n)
    {M : ℕ → PMF ℕ} {a β : ℝ}
    (hacc : ∀ c ≤ n, ENNReal.ofReal (1 - β) ≤ (M c).toOuterMeasure {y | |(y : ℝ) - c| ≤ a})
    (A : Finset X) (D : ι → X) :
    ENNReal.ofReal (1 - A.card * β) ≤
      (basicHistogram M A D).toOuterMeasure {h | ∀ x : A, |(h x : ℝ) - rowCount D x.val| ≤ a} := by
  rcases le_or_gt β 1 with hβ1 | hβ1
  · have hbern : 1 - (A.card : ℝ) * β ≤ (1 - β) ^ A.card := by
      have h := one_add_mul_le_pow (a := -β) (by linarith) A.card
      simpa only [sub_eq_add_neg, mul_neg] using h
    exact (ENNReal.ofReal_le_ofReal hbern).trans
      (basicHistogram_simultaneous_accuracy hn hβ1 hacc A D)
  · rcases A.eq_empty_or_nonempty with rfl | hne
    · have huniv : {h : (∅ : Finset X) → ℕ |
          ∀ x : (∅ : Finset X), |(h x : ℝ) - rowCount D x.val| ≤ a} = Set.univ :=
        Set.eq_univ_of_forall fun _ x => (Finset.notMem_empty x.val x.property).elim
      rw [huniv, PMF.toOuterMeasure_apply]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, ENNReal.ofReal_one,
        Set.indicator_univ, PMF.tsum_coe, le_rfl]
    · have hnonpos : 1 - (A.card : ℝ) * β ≤ 0 := by cast_nlinarith [hne.card_pos, hβ1]
      rw [ENNReal.ofReal_of_nonpos hnonpos]
      exact zero_le

/-- **Full Bounded Geometric Histogram** ([BalcerVadhan2018, §5.1, Algorithm 5.1 with Algorithm 4.5,
Figure 3 row 1, pp. 21–23]; [GhoshRoughgardenSundararajan2012]): applies `boundedGeometric |ι| ε`
independently to every bin `x : X`, producing histograms with integer counts in `{0, ..., |ι|}`. -/
noncomputable def boundedGeometricHistogram [Fintype X] (ε : ℝ) (hε : 0 < ε) (D : ι → X) :
    PMF (Histogram X) :=
  Probability.PMF.piFintype fun x : X => boundedGeometric (Fintype.card ι) ε hε (rowCount D x)

/-- Defining product equation for `boundedGeometricHistogram`. -/
theorem boundedGeometricHistogram_eq_piFintype [Fintype X] (ε : ℝ) (hε : 0 < ε) (D : ι → X) :
    boundedGeometricHistogram ε hε D =
      Probability.PMF.piFintype fun x : X =>
        boundedGeometric (Fintype.card ι) ε hε (rowCount D x) := by
  rfl

/-- Pointwise mass of `boundedGeometricHistogram`: the product of single-bin bounded geometric
masses across all `x : X`. -/
theorem boundedGeometricHistogram_apply [Fintype X] (ε : ℝ) (hε : 0 < ε) (D : ι → X)
    (h : Histogram X) :
    boundedGeometricHistogram ε hε D h =
      ∏ x : X, boundedGeometric (Fintype.card ι) ε hε (rowCount D x) (h x) := by
  rw [boundedGeometricHistogram_eq_piFintype, Probability.PMF.piFintype_apply]

/-- `boundedGeometricHistogram` is `basicHistogram` on `A = Finset.univ` after forgetting subtype
membership. -/
theorem boundedGeometricHistogram_eq_map_basicHistogram [Fintype X] (ε : ℝ) (hε : 0 < ε)
    (D : ι → X) :
    boundedGeometricHistogram ε hε D =
      (basicHistogram (boundedGeometric (Fintype.card ι) ε hε) Finset.univ D).map
        fun h x => h ⟨x, Finset.mem_univ x⟩ := by
  let e : X ≃ ↥(Finset.univ : Finset X) :=
    { toFun := fun x => ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [boundedGeometricHistogram, basicHistogram, e, Equiv.coe_fn_mk] using
    Probability.PMF.piFintype_comp_equiv
      (fun x : ↥(Finset.univ : Finset X) =>
        boundedGeometric (Fintype.card ι) ε hε (rowCount D x.val))
      e

/-- Every histogram in the support of `boundedGeometricHistogram` has every bin count in
`{0, ..., |ι|}`. -/
theorem mem_support_boundedGeometricHistogram_le [Fintype X] {ε : ℝ} (hε : 0 < ε) (D : ι → X)
    {h : Histogram X} (hh : h ∈ (boundedGeometricHistogram ε hε D).support) (x : X) :
    h x ≤ Fintype.card ι :=
  mem_support_boundedGeometric_le (Fintype.card ι) hε (rowCount D x)
    ((Probability.PMF.mem_support_piFintype_iff _ _).mp hh x)

/-- **Privacy of `boundedGeometricHistogram`** ([BalcerVadhan2018, §5.1, Theorems 4.6 & 5.2,
pp. 21–22]): `(ε, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_boundedGeometricHistogram [Fintype X] {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (boundedGeometricHistogram (ι := ι) (X := X) ε hε)
      ε 0 := by
  have hbasic := differentiallyPrivate_basicHistogram (ι := ι) (n := Fintype.card ι) le_rfl
    ((differentiallyPrivate_boundedGeometric (Fintype.card ι) hε).mono_adj fun _ _ h => h.2.2)
    (Finset.univ : Finset X)
  have hmap := hbasic.map fun (h : ↥(Finset.univ : Finset X) → ℕ) x => h ⟨x, Finset.mem_univ x⟩
  convert hmap using 1
  funext D
  exact boundedGeometricHistogram_eq_map_basicHistogram ε hε D

/-- **Per-query accuracy of `boundedGeometricHistogram`** ([BalcerVadhan2018, §5.1, Theorem 5.2
Part (ii) and Figure 3 row 1, pp. 21–23]): for every `ε > 0`, `β > 0`, dataset `D`, and bin `x`,
`Pr[|h x - rowCount D x| ≤ ⌈(2 / ε) * log (1 / β)⌉₊] ≥ 1 - β`. -/
theorem boundedGeometricHistogram_perQuery_accuracy [Fintype X] {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (D : ι → X) (x : X) :
    ENNReal.ofReal (1 - β) ≤
      (boundedGeometricHistogram ε hε D).toOuterMeasure
        {h | |(h x : ℝ) - rowCount D x| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)} := by
  have hpre : {h : Histogram X | |(h x : ℝ) - rowCount D x| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)} =
      (fun h : Histogram X => h x) ⁻¹'
        {y : ℕ | |(y : ℝ) - rowCount D x| ≤ (⌈(2 / ε) * Real.log (1 / β)⌉₊ : ℝ)} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, boundedGeometricHistogram,
    Probability.PMF.piFintype_map_eval]
  exact boundedGeometric_accuracy_ge (Fintype.card ι) hε hβ (rowCount_le_card D x)

/-- **Simultaneous accuracy of `boundedGeometricHistogram`** ([BalcerVadhan2018, §5.1, Theorem 5.2
Part (iii) and Figure 3 row 1, pp. 21–23]): for every `ε > 0`, `β > 0`, and dataset `D`,
`Pr[∀ x : X, |h x - rowCount D x| ≤ ⌈(2 / ε) * log (|X| / β)⌉₊] ≥ 1 - β`. -/
theorem boundedGeometricHistogram_simultaneous_accuracy [Fintype X] {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < β) (D : ι → X) :
    ENNReal.ofReal (1 - β) ≤
      (boundedGeometricHistogram ε hε D).toOuterMeasure
        {h | ∀ x : X, |(h x : ℝ) - rowCount D x| ≤
          (⌈(2 / ε) * Real.log ((Fintype.card X : ℝ) / β)⌉₊ : ℝ)} := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · have huniv : {h : Histogram X | ∀ x : X, |(h x : ℝ) - rowCount D x| ≤
        (⌈(2 / ε) * Real.log ((Fintype.card X : ℝ) / β)⌉₊ : ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun _ x => hE.elim x
    rw [huniv, PMF.toOuterMeasure_apply]
    simp only [Set.indicator_univ, PMF.tsum_coe]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  set β' : ℝ := β / Fintype.card X
  have hβ'0 : 0 < β' := div_pos hβ hXpos
  have hinv : 1 / β' = (Fintype.card X : ℝ) / β := by
    simp only [β']
    field_simp
  rw [boundedGeometricHistogram_eq_map_basicHistogram, PMF.toOuterMeasure_map_apply]
  have hpre : (fun (h : ↥(Finset.univ : Finset X) → ℕ) x => h ⟨x, Finset.mem_univ x⟩) ⁻¹'
        {h | ∀ x : X, |(h x : ℝ) - rowCount D x| ≤
          (⌈(2 / ε) * Real.log ((Fintype.card X : ℝ) / β)⌉₊ : ℝ)} =
      {h | ∀ x : ↥(Finset.univ : Finset X), |(h x : ℝ) - rowCount D x.val| ≤
        (⌈(2 / ε) * Real.log (1 / β')⌉₊ : ℝ)} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hinv]
    exact ⟨fun hh x => hh x.val, fun hh x => hh ⟨x, Finset.mem_univ x⟩⟩
  rw [hpre]
  have hcard : ((Finset.univ : Finset X).card : ℝ) * β' = β := by
    simp only [Finset.card_univ, β']
    field_simp
  rw [← hcard]
  exact basicHistogram_simultaneous_accuracy_union le_rfl
    (fun c hc => boundedGeometric_accuracy_ge (Fintype.card ι) hε hβ'0 hc)
    (Finset.univ : Finset X) D

end BasicHistogram

/-! ### Section 4: Histogram and sparse-histogram lower bounds (Section 7) -/

section LowerBounds

/-- **Balcer–Vadhan group privacy** ([BalcerVadhan2018, §2.1, Lemma 2.3, p. 7]): if `M` is
`(ε, δ)`-private for `HammingAdjacent` with `0 < ε`, then at Hamming distance at most `m` it is
`(m * ε, (exp (m * ε) / ε) * δ)`-private. -/
theorem DifferentiallyPrivate.hammingDist_le_balcerVadhan {ι X R : Type*} [Fintype ι]
    [DecidableEq X] {M : (ι → X) → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 < ε) (m : ℕ) :
    DifferentiallyPrivate (fun x y => hammingDist x y ≤ m) M (m * ε)
      (ENNReal.ofReal (Real.exp (m * ε) / ε) * δ) := by
  refine (hM.hammingDist_le m).mono le_rfl ?_
  rw [← Finset.sum_mul]
  gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have htele : (Real.exp ε - 1) * ∑ i ∈ Finset.range m, Real.exp (i * ε) =
      Real.exp (m * ε) - 1 := by
    rw [Finset.mul_sum]
    have hterm (i : ℕ) : (Real.exp ε - 1) * Real.exp (i * ε) =
        Real.exp (((i + 1 : ℕ) : ℝ) * ε) - Real.exp ((i : ℝ) * ε) := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    simpa only [Nat.cast_zero, zero_mul, Real.exp_zero] using
      Finset.sum_range_sub (fun i : ℕ => Real.exp ((i : ℝ) * ε)) m
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range m, Real.exp (i * ε) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hεle : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  rw [le_div_iff₀ hε, mul_comm]
  calc ε * ∑ i ∈ Finset.range m, Real.exp (i * ε)
      ≤ (Real.exp ε - 1) * ∑ i ∈ Finset.range m, Real.exp (i * ε) :=
        mul_le_mul_of_nonneg_right hεle hsum_nonneg
    _ = Real.exp (m * ε) - 1 := htele
    _ ≤ Real.exp (m * ε) := by linarith

section Helpers

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- Construct a dataset with `m ≤ |ι|` rows equal to `x` and all remaining rows equal to `x₀` via
`padDataset`, recording its Hamming distance from `fun _ => x₀` and bin counts. -/
private theorem exists_prefixConst_dataset {m : ℕ} (hm : m ≤ Fintype.card ι) (x₀ x : X) :
    ∃ D : ι → X, hammingDist D (fun _ => x₀) ≤ m ∧
      m ≤ rowCount D x ∧ (x ≠ x₀ → rowCount D x = m) ∧
      ∀ y : X, y ≠ x → y ≠ x₀ → rowCount D y = 0 := by
  let pos : Fin m ↪ ι := (Fin.castLEEmb hm).trans (Fintype.equivFin ι).symm.toEmbedding
  refine ⟨padDataset pos x₀ (fun _ => x), ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hammingDist_padDataset_le pos x₀ (fun _ => x)
  · classical
    rw [rowCount_apply, card_filter_padDataset pos x₀ (fun _ => x) (· = x)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_add_right m _
  · intro hne
    classical
    rw [rowCount_apply, card_filter_padDataset pos x₀ (fun _ => x) (· = x)]
    simp [hne.symm]
  · intro y hyx hy0
    classical
    rw [rowCount_apply, card_filter_padDataset pos x₀ (fun _ => x) (· = y)]
    simp [hyx.symm, hy0.symm]

/-- Any per-query accurate mechanism with failure probability `β < 1` on a nonempty universe has
nonnegative error parameter `0 ≤ a`. -/
private theorem nonneg_of_perQuery_accuracy [Nonempty X] {M : (ι → X) → PMF (X → ℝ)}
    {a β : ℝ} (hβ : β < 1)
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    0 ≤ a := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h := hacc (fun _ => x₀) x₀
  have hpos : 0 < (M (fun _ => x₀)).toOuterMeasure
      {h | |h x₀ - (rowCount (fun _ : ι => x₀) x₀ : ℝ)| ≤ a} :=
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hβ)).trans_le h
  have hne : {h : X → ℝ | |h x₀ - (rowCount (fun _ : ι => x₀) x₀ : ℝ)| ≤ a}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, MeasureTheory.measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨h₀, hh₀⟩ := hne
  exact (abs_nonneg _).trans hh₀

/-- Convert an exponential upper bound `(1 - β) * exp (-((2 * a + 1) * ε)) ≤ r + δ / ε` (for
`a < n / 2`, `β ≤ 1 / 2`, `0 < r`, `0 < δ`) into Balcer–Vadhan's 3-branch `min` lower bound. -/
private theorem min_lowerBound_of_exp_approx {a ε β r δ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hβ1 : β ≤ 1 / 2) (hr : 0 < r) (hδ : 0 < δ)
    (hcase : a < (n : ℝ) / 2 → (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ r + δ / ε) :
    (1 / 2 : ℝ) * min (min (1 / ε * Real.log (1 / (4 * r)) - 1)
      (1 / ε * Real.log (ε / (4 * δ)) - 1)) (n : ℝ) ≤ a := by
  by_cases ha : a < (n : ℝ) / 2
  · have hexp : Real.exp (-((2 * a + 1) * ε)) ≤ 4 * max r (δ / ε) := by
      have h1 := hcase ha
      have hβ' : (1 / 2 : ℝ) ≤ 1 - β := by linarith
      have h2 : (1 / 2 : ℝ) * Real.exp (-((2 * a + 1) * ε)) ≤ r + δ / ε :=
        (mul_le_mul_of_nonneg_right hβ' (Real.exp_pos _).le).trans h1
      have h3 : r + δ / ε ≤ 2 * max r (δ / ε) := by
        linarith [le_max_left r (δ / ε), le_max_right r (δ / ε)]
      linarith
    have hlog_step : ∀ u : ℝ, 0 < u → Real.exp (-((2 * a + 1) * ε)) ≤ 4 * u →
        1 / ε * Real.log (1 / (4 * u)) - 1 ≤ 2 * a := by
      intro u hu hle
      have h1 : Real.log (1 / (4 * u)) ≤ (2 * a + 1) * ε := by
        have hinv : 1 / (4 * u) ≤ Real.exp ((2 * a + 1) * ε) := by
          rw [Real.exp_neg] at hle
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((2 * a + 1) * ε)).le
          rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
          linarith
        exact (Real.log_le_log (by positivity) hinv).trans_eq (Real.log_exp _)
      have h2 : 1 / ε * Real.log (1 / (4 * u)) ≤ 2 * a + 1 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hε]
        linarith
      linarith
    have hbranch : min (1 / ε * Real.log (1 / (4 * r)) - 1)
        (1 / ε * Real.log (ε / (4 * δ)) - 1) ≤ 2 * a := by
      rcases le_total r (δ / ε) with hle | hle
      · rw [max_eq_right hle] at hexp
        have h2 := hlog_step (δ / ε) (div_pos hδ hε) hexp
        have hrew : 1 / (4 * (δ / ε)) = ε / (4 * δ) := by field_simp
        rw [hrew] at h2
        exact (min_le_right _ _).trans h2
      · rw [max_eq_left hle] at hexp
        exact (min_le_left _ _).trans (hlog_step r hr hexp)
    have hmin : min (min (1 / ε * Real.log (1 / (4 * r)) - 1)
        (1 / ε * Real.log (ε / (4 * δ)) - 1)) (n : ℝ) ≤ 2 * a :=
      (min_le_left _ _).trans hbranch
    linarith
  · push Not at ha
    have hmin : min (min (1 / ε * Real.log (1 / (4 * r)) - 1)
        (1 / ε * Real.log (ε / (4 * δ)) - 1)) (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
    linarith

/-- Convert a pure-DP exponential upper bound `exp (-((2 * a + 1) * ε)) ≤ r` (for `a < n / 2`,
`0 < r`) into the 2-branch `min` lower bound `(1 / 2) * min (1 / ε * log (1 / r) - 1) n ≤ a`. -/
private theorem min_lowerBound_of_exp_pure {a ε r : ℝ} {n : ℕ}
    (hε : 0 < ε) (hr : 0 < r)
    (hcase : a < (n : ℝ) / 2 → Real.exp (-((2 * a + 1) * ε)) ≤ r) :
    (1 / 2 : ℝ) * min (1 / ε * Real.log (1 / r) - 1) (n : ℝ) ≤ a := by
  by_cases ha : a < (n : ℝ) / 2
  · have hle := hcase ha
    have hinv : 1 / r ≤ Real.exp ((2 * a + 1) * ε) := by
      rw [Real.exp_neg] at hle
      rw [div_le_iff₀ hr]
      have := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((2 * a + 1) * ε)).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
      linarith
    have hlog : Real.log (1 / r) ≤ (2 * a + 1) * ε :=
      (Real.log_le_log (by positivity) hinv).trans_eq (Real.log_exp _)
    have hdiv : 1 / ε * Real.log (1 / r) - 1 ≤ 2 * a := by
      have : 1 / ε * Real.log (1 / r) ≤ 2 * a + 1 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hε]
        linarith
      linarith
    have hmin : min (1 / ε * Real.log (1 / r) - 1) (n : ℝ) ≤ 2 * a :=
      (min_le_left _ _).trans hdiv
    linarith
  · push Not at ha
    have hmin : min (1 / ε * Real.log (1 / r) - 1) (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
    linarith

/-- Bounds for `m = ⌊2 * a⌋₊ + 1` when `0 ≤ a < n / 2`: `m ≤ n`, `2 * a < m`,
and `m ≤ 2 * a + 1`. -/
private theorem floor_two_mul_add_one_bounds {a : ℝ} {n : ℕ} (ha0 : 0 ≤ a) (ha : a < (n : ℝ) / 2) :
    ⌊2 * a⌋₊ + 1 ≤ n ∧ 2 * a < ((⌊2 * a⌋₊ + 1 : ℕ) : ℝ) ∧
      ((⌊2 * a⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * a + 1 := by
  have hfl : (⌊2 * a⌋₊ : ℝ) ≤ 2 * a := Nat.floor_le (by linarith)
  have hnat : ⌊2 * a⌋₊ < n := Nat.cast_lt.mp (hfl.trans_lt (by linarith))
  refine ⟨by omega, ?_, ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * a)
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Real-valued group-privacy lower bound from `hammingDist_le_balcerVadhan`: if
`Pr[M D₁ ∈ E] ≥ 1 - β` and `hammingDist D₁ D₂ ≤ m`, then
`(1 - β) * exp (-(m * ε)) - δ / ε ≤ Pr[M D₂ ∈ E]`. -/
private theorem exp_neg_mul_sub_le_of_hammingDist_le {M : (ι → X) → PMF (X → ℝ)}
    {ε δ β : ℝ} {m : ℕ} {D₁ D₂ : ι → X} {E : Set (X → ℝ)}
    (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hdist : hammingDist D₁ D₂ ≤ m)
    (hgood : ENNReal.ofReal (1 - β) ≤ (M D₁).toOuterMeasure E) :
    (1 - β) * Real.exp (-(m * ε)) - δ / ε ≤ ((M D₂).toOuterMeasure E).toReal := by
  have h1 := hgood.trans (hM.hammingDist_le_balcerVadhan hε m hdist E)
  ennreal_to_real at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (Real.exp_pos _)]
  have hrew : (((M D₂).toOuterMeasure E).toReal + δ / ε) * Real.exp (m * ε) =
      Real.exp (m * ε) * ((M D₂).toOuterMeasure E).toReal + Real.exp (m * ε) / ε * δ := by
    field_simp
  linarith

/-- Core exponential inequality for per-query error lower bounds ([BalcerVadhan2018, §7,
Theorem 7.1 Part (i), p. 39]). -/
private theorem perQuery_error_exp_bound [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β < 1)
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a})
    (ha : a < (Fintype.card ι : ℝ) / 2) :
    (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ β + δ / ε := by
  have ha0 : 0 ≤ a := nonneg_of_perQuery_accuracy hβ hacc
  obtain ⟨x, x₀, hne⟩ := exists_pair_ne X
  set m : ℕ := ⌊2 * a⌋₊ + 1
  obtain ⟨hm_le, hm_gt, hm_le_real⟩ := floor_two_mul_add_one_bounds ha0 ha
  obtain ⟨D, hdist, _, hcx, _⟩ := exists_prefixConst_dataset (ι := ι) hm_le x₀ x
  have hcx0 : rowCount (fun _ : ι => x₀) x = 0 := by
    rw [rowCount_apply]
    simp [hne.symm]
  set E : Set (X → ℝ) := {h | a < |h x - (rowCount D x : ℝ)|}
  have hfail : ((M D).toOuterMeasure E).toReal ≤ β := by
    have hsum := Probability.PMF.toOuterMeasure_add_compl_ennreal (M D)
      {h | |h x - (rowCount D x : ℝ)| ≤ a}
    have hcompl : {h : X → ℝ | |h x - (rowCount D x : ℝ)| ≤ a}ᶜ = E := by
      ext h
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E, not_le]
    rw [hcompl] at hsum
    have hgood := hacc D x
    ennreal_to_real at hgood hsum
    linarith
  have hsub : {h : X → ℝ | |h x - (rowCount (fun _ : ι => x₀) x : ℝ)| ≤ a} ⊆ E := by
    intro h hh
    simp only [Set.mem_ofPred_eq, E, hcx0, Nat.cast_zero, sub_zero, hcx hne] at hh ⊢
    rw [abs_le] at hh
    rw [lt_abs]
    right
    linarith
  have hdist' : hammingDist (fun _ : ι => x₀) D ≤ m := by
    rw [hammingDist_comm]
    exact hdist
  have hlow := exp_neg_mul_sub_le_of_hammingDist_le hM hε hδ hdist'
    ((hacc (fun _ : ι => x₀) x).trans ((M (fun _ : ι => x₀)).toOuterMeasure.mono hsub))
  have hmono : Real.exp (-((2 * a + 1) * ε)) ≤ Real.exp (-(m * ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hstep := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hβ.le)
  linarith

/-- **Per-query error lower bound for pure DP** ([BalcerVadhan2018, §7, Theorem 7.1 Part (i),
p. 39], `δ = 0` form): for a nontrivial universe `X`, any `(ε, 0)`-private mechanism with
`(a, β)`-per-query accuracy (`0 < β < 1`) satisfies
`a ≥ (1 / 2) * min (1 / ε * log ((1 - β) / β) - 1) |ι|`. -/
theorem perQuery_error_lowerBound_pure [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (1 / ε * Real.log ((1 - β) / β) - 1) (Fintype.card ι : ℝ) ≤ a := by
  have hM' : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal 0) := by
    simpa only [ENNReal.ofReal_zero] using hM
  have hrew : 1 / (β / (1 - β)) = (1 - β) / β := by
    field_simp
  rw [← hrew]
  exact min_lowerBound_of_exp_pure hε (div_pos hβ0 (sub_pos.mpr hβ1)) fun ha => by
    have h := perQuery_error_exp_bound hM' hε le_rfl hβ1 hacc ha
    rw [zero_div, add_zero] at h
    exact (le_div_iff₀' (sub_pos.mpr hβ1)).mpr h

/-- **Per-query error lower bound for approximate DP** ([BalcerVadhan2018, §7, Theorem 7.1
Part (i), p. 39]): for a nontrivial universe `X`, any `(ε, δ)`-private mechanism (`ε, δ > 0`)
with `(a, β)`-per-query accuracy (`0 < β < 1`) satisfies
`a ≥ (1 / 2) * min (1 / ε * log (1 / (4 * β)) - 1) (1 / ε * log (ε / (4 * δ)) - 1) |ι|`. -/
theorem perQuery_error_lowerBound_approx [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (min (1 / ε * Real.log (1 / (4 * β)) - 1)
      (1 / ε * Real.log (ε / (4 * δ)) - 1)) (Fintype.card ι : ℝ) ≤ a := by
  rcases le_or_gt β (1 / 2) with hβ | hβ
  · exact min_lowerBound_of_exp_approx hε hβ hβ0 hδ fun ha =>
      perQuery_error_exp_bound hM hε hδ.le hβ1 hacc ha
  · have ha0 : 0 ≤ a := nonneg_of_perQuery_accuracy hβ1 hacc
    have hlog : Real.log (1 / (4 * β)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    have hmul : 1 / ε * Real.log (1 / (4 * β)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog
    have hmin : min (min (1 / ε * Real.log (1 / (4 * β)) - 1)
        (1 / ε * Real.log (ε / (4 * δ)) - 1)) (Fintype.card ι : ℝ) ≤ 0 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
    linarith

end Helpers

section FiniteUniverse

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Core exponential inequality for simultaneous error lower bounds ([BalcerVadhan2018, §7,
Theorem 7.1 Part (ii), p. 39]). -/
private theorem simultaneous_error_exp_bound [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hβ : β < 1)
    (hacc : ∀ D, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | ∀ x, |h x - (rowCount D x : ℝ)| ≤ a})
    (ha : a < (Fintype.card ι : ℝ) / 2) :
    (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ β / ((Fintype.card X : ℝ) - 1) + δ / ε := by
  have ha0 : 0 ≤ a := nonneg_of_perQuery_accuracy hβ fun D x =>
    (hacc D).trans ((M D).toOuterMeasure.mono fun h hh => hh x)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  set m : ℕ := ⌊2 * a⌋₊ + 1
  obtain ⟨hm_le, hm_gt, hm_le_real⟩ := floor_two_mul_add_one_bounds ha0 ha
  choose D hdist _ hcx hcy using fun x : X => exists_prefixConst_dataset (ι := ι) hm_le x₀ x
  let G (x : X) : Set (X → ℝ) := {h | ∀ y, |h y - (rowCount (D x) y : ℝ)| ≤ a}
  let D₀ : ι → X := fun _ => x₀
  let G₀ : Set (X → ℝ) := {h | ∀ y, |h y - (rowCount D₀ y : ℝ)| ≤ a}
  have hdisj : ((Finset.univ.erase x₀ : Finset X) : Set X).PairwiseDisjoint G := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun h h1 h2 => ?_
    have h1x := abs_le.mp (h1 x)
    have h2x := abs_le.mp (h2 x)
    rw [hcx x (Finset.mem_erase.mp hx).1] at h1x
    rw [hcy y x hxy (Finset.mem_erase.mp hx).1, Nat.cast_zero, sub_zero] at h2x
    linarith
  have hsub_compl : ⋃ x ∈ Finset.univ.erase x₀, G x ⊆ G₀ᶜ := by
    rintro h hh hG₀
    obtain ⟨x, hx, hGx⟩ := Set.mem_iUnion₂.mp hh
    have hx0 : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have h1x := abs_le.mp (hGx x)
    have h0x := abs_le.mp (hG₀ x)
    have hcx0 : rowCount D₀ x = 0 := by
      rw [rowCount_apply]
      simp [D₀, hx0.symm]
    rw [hcx x hx0] at h1x
    rw [hcx0, Nat.cast_zero, sub_zero] at h0x
    linarith
  have hsum_le_beta : ∑ x ∈ Finset.univ.erase x₀, ((M D₀).toOuterMeasure (G x)).toReal ≤ β := by
    have h1 : (M D₀).toOuterMeasure (⋃ x ∈ Finset.univ.erase x₀, G x) ≤
        (M D₀).toOuterMeasure G₀ᶜ := (M D₀).toOuterMeasure.mono hsub_compl
    rw [Probability.PMF.toOuterMeasure_biUnion_finset (M D₀) _ hdisj] at h1
    have hsum_compl := Probability.PMF.toOuterMeasure_add_compl_ennreal (M D₀) G₀
    have hgood0 := hacc D₀
    ennreal_to_real at h1 hsum_compl hgood0
    linarith
  have hsum_lower : ((Fintype.card X : ℝ) - 1) * ((1 - β) * Real.exp (-(m * ε)) - δ / ε) ≤
      ∑ x ∈ Finset.univ.erase x₀, ((M D₀).toOuterMeasure (G x)).toReal := by
    have hcard : ((Finset.univ.erase x₀ : Finset X).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ =>
      exp_neg_mul_sub_le_of_hammingDist_le hM hε hδ (hdist x) (hacc (D x))
  have hX1 : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    cast_linarith [Fintype.one_lt_card (α := X)]
  have hdiv : (1 - β) * Real.exp (-(m * ε)) - δ / ε ≤ β / ((Fintype.card X : ℝ) - 1) :=
    (le_div_iff₀' hX1).mpr (hsum_lower.trans hsum_le_beta)
  have hmono : Real.exp (-((2 * a + 1) * ε)) ≤ Real.exp (-(m * ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hstep := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hβ.le)
  linarith

/-- **Simultaneous error lower bound for pure DP** ([BalcerVadhan2018, §7, Theorem 7.1 Part (ii),
p. 39], `δ = 0` form): for a nontrivial finite universe `X`, any `(ε, 0)`-private mechanism with
`(a, β)`-simultaneous accuracy (`0 < β < 1`) satisfies
`a ≥ (1 / 2) * min (1 / ε * log ((1 - β) * (|X| - 1) / β) - 1) |ι|`. -/
theorem simultaneous_error_lowerBound_pure [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hacc : ∀ D, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | ∀ x, |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (1 / ε * Real.log ((1 - β) * ((Fintype.card X : ℝ) - 1) / β) - 1)
      (Fintype.card ι : ℝ) ≤ a := by
  have hM' : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal 0) := by
    simpa only [ENNReal.ofReal_zero] using hM
  have hX1 : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    cast_linarith [Fintype.one_lt_card (α := X)]
  have hrew : 1 / (β / ((1 - β) * ((Fintype.card X : ℝ) - 1))) =
      (1 - β) * ((Fintype.card X : ℝ) - 1) / β := by
    field_simp
  rw [← hrew]
  exact min_lowerBound_of_exp_pure hε (div_pos hβ0 (mul_pos (sub_pos.mpr hβ1) hX1)) fun ha => by
    have h := simultaneous_error_exp_bound hM' hε le_rfl hβ1 hacc ha
    rw [zero_div, add_zero] at h
    rw [div_mul_eq_div_div_swap]
    exact (le_div_iff₀' (sub_pos.mpr hβ1)).mpr h

/-- **Simultaneous error lower bound for approximate DP** ([BalcerVadhan2018, §7, Theorem 7.1
Part (ii), p. 39]): for a nontrivial finite universe `X`, any `(ε, δ)`-private mechanism
(`ε, δ > 0`) with `(a, β)`-simultaneous accuracy (`0 < β ≤ 1 / 2`) satisfies
`a ≥ (1 / 2) * min (1 / ε * log ((|X| - 1) / (4 * β)) - 1) (1 / ε * log (ε / (4 * δ)) - 1) |ι|`. -/
theorem simultaneous_error_lowerBound_approx [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hacc : ∀ D, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | ∀ x, |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (min (1 / ε * Real.log (((Fintype.card X : ℝ) - 1) / (4 * β)) - 1)
      (1 / ε * Real.log (ε / (4 * δ)) - 1)) (Fintype.card ι : ℝ) ≤ a := by
  have hX1 : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    cast_linarith [Fintype.one_lt_card (α := X)]
  have hrew : 1 / (4 * (β / ((Fintype.card X : ℝ) - 1))) =
      ((Fintype.card X : ℝ) - 1) / (4 * β) := by
    field_simp
  rw [← hrew]
  exact min_lowerBound_of_exp_approx hε hβ1 (div_pos hβ0 hX1) hδ fun ha =>
    simultaneous_error_exp_bound hM hε hδ.le (by linarith) hacc ha

open Classical in
/-- **Core exponential lower bound for sparse histograms** ([BalcerVadhan2018, §7, Theorem 7.2,
p. 40]): if an `(ε, δ)`-private mechanism outputs histograms with at most `n'` nonzero bins on its
support and achieves `(a, β)`-per-query accuracy with `a < |ι| / 2`, then
`(1 - β) * exp (-((2 * a + 1) * ε)) ≤ n' / |X| + δ / ε`. Using `m = ⌊2 a⌋₊ + 1` ensures strict
positivity `h x > 0` on the accuracy event even at `a = 0`. -/
theorem sparseHistogram_perQuery_exp_bound [Nonempty X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} {n' : ℕ}
    (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hsparse : ∀ D, ∀ h ∈ (M D).support, (Finset.univ.filter fun x => h x ≠ 0).card ≤ n')
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a})
    (ha : a < (Fintype.card ι : ℝ) / 2) :
    (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ (n' : ℝ) / Fintype.card X + δ / ε := by
  rcases lt_or_ge β 1 with hβ | hβ
  · have ha0 : 0 ≤ a := nonneg_of_perQuery_accuracy hβ hacc
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let D₀ : ι → X := fun _ => x₀
    set m : ℕ := ⌊2 * a⌋₊ + 1
    obtain ⟨hm_le, hm_gt, hm_le_real⟩ := floor_two_mul_add_one_bounds ha0 ha
    have hbin_lower (x : X) :
        (1 - β) * Real.exp (-(m * ε)) - δ / ε ≤ ((M D₀).toOuterMeasure {h | h x ≠ 0}).toReal := by
      obtain ⟨D, hdist, hcx, _, _⟩ := exists_prefixConst_dataset (ι := ι) hm_le x₀ x
      have hsub : {h : X → ℝ | |h x - (rowCount D x : ℝ)| ≤ a} ⊆ {h : X → ℝ | h x ≠ 0} := by
        intro h hh
        simp only [Set.mem_ofPred_eq] at hh ⊢
        have h1 := (abs_le.mp hh).1
        cast_linarith [hcx, h1, hm_gt, ha0]
      exact exp_neg_mul_sub_le_of_hammingDist_le hM hε hδ hdist
        ((hacc D x).trans ((M D).toOuterMeasure.mono hsub))
    have hsum_upper : ∑ x : X, ((M D₀).toOuterMeasure {h | h x ≠ 0}).toReal ≤ (n' : ℝ) := by
      have heq (x : X) : (M D₀).toOuterMeasure {h | h x ≠ 0} =
          ((M D₀).map fun h => decide (h x ≠ 0)) true := by
        rw [PMF.toOuterMeasure_apply, PMF.map_apply]
        refine tsum_congr fun h => ?_
        by_cases hh : h x ≠ 0 <;> simp [hh]
      simp_rw [heq]
      exact Probability.PMF.sum_toReal_indicator_le (M D₀) (fun h x => decide (h x ≠ 0)) n'
        fun h hh => by simpa only [decide_eq_true_eq] using hsparse D₀ h hh
    have hsum_lower : (Fintype.card X : ℝ) * ((1 - β) * Real.exp (-(m * ε)) - δ / ε) ≤
        ∑ x : X, ((M D₀).toOuterMeasure {h | h x ≠ 0}).toReal := by
      rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hbin_lower x
    have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have hdiv : (1 - β) * Real.exp (-(m * ε)) - δ / ε ≤ (n' : ℝ) / Fintype.card X :=
      (le_div_iff₀' hXpos).mpr (hsum_lower.trans hsum_upper)
    have hmono : Real.exp (-((2 * a + 1) * ε)) ≤ Real.exp (-(m * ε)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hstep : (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ (1 - β) * Real.exp (-(m * ε)) :=
      mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hβ.le)
    linarith
  · have hlhs : (1 - β) * Real.exp (-((2 * a + 1) * ε)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ) (Real.exp_pos _).le
    have hrhs : (0 : ℝ) ≤ (n' : ℝ) / Fintype.card X + δ / ε := by positivity
    linarith

open Classical in
/-- **Sparse-histogram per-query error lower bound for pure DP** ([BalcerVadhan2018, §7,
Theorem 7.2 / Theorem 1.5, p. 40], `δ = 0` sparsity branch): any `(ε, 0)`-private mechanism whose
outputs have at most `n' > 0` nonzero bins and that achieves `(a, β)`-per-query accuracy (`β < 1`)
satisfies `a ≥ (1 / 2) * min (1 / ε * log ((1 - β) * |X| / n') - 1) |ι|`. -/
theorem sparseHistogram_perQuery_lowerBound_pure [Nonempty X] {M : (ι → X) → PMF (X → ℝ)}
    {ε a β : ℝ} {n' : ℕ} (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    (hε : 0 < ε) (hn' : 0 < n') (hβ : β < 1)
    (hsparse : ∀ D, ∀ h ∈ (M D).support, (Finset.univ.filter fun x => h x ≠ 0).card ≤ n')
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (1 / ε * Real.log ((1 - β) * Fintype.card X / n') - 1)
      (Fintype.card ι : ℝ) ≤ a := by
  have hM' : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal 0) := by
    simpa only [ENNReal.ofReal_zero] using hM
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hn'pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  have hrew : 1 / ((n' : ℝ) / ((1 - β) * Fintype.card X)) =
      (1 - β) * Fintype.card X / n' := by
    field_simp
  rw [← hrew]
  exact min_lowerBound_of_exp_pure hε (div_pos hn'pos (mul_pos (sub_pos.mpr hβ) hXpos)) fun ha => by
    have h := sparseHistogram_perQuery_exp_bound hM' hε le_rfl hsparse hacc ha
    rw [zero_div, add_zero] at h
    rw [div_mul_eq_div_div_swap]
    exact (le_div_iff₀' (sub_pos.mpr hβ)).mpr h

open Classical in
/-- **Sparse-histogram per-query error lower bound for pure DP (combined `|X| / (16 β n')` form)**
([BalcerVadhan2018, §7, Theorem 7.2 / Theorem 1.5, p. 40], `δ = 0` combined form): combining
`sparseHistogram_perQuery_lowerBound_pure` and `perQuery_error_lowerBound_pure` for a nontrivial
universe `X` and `0 < β ≤ 1 / 2` yields
`a ≥ (1 / 2) * min (1 / (2 * ε) * log (|X| / (16 * β * n')) - 1) |ι|`. -/
theorem sparseHistogram_perQuery_lowerBound_pure_combined [Nontrivial X]
    {M : (ι → X) → PMF (X → ℝ)} {ε a β : ℝ} {n' : ℕ}
    (hM : DifferentiallyPrivate HammingAdjacent M ε 0)
    (hε : 0 < ε) (hn' : 0 < n') (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hsparse : ∀ D, ∀ h ∈ (M D).support, (Finset.univ.filter fun x => h x ≠ 0).card ≤ n')
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) - 1)
      (Fintype.card ι : ℝ) ≤ a := by
  have h1 := sparseHistogram_perQuery_lowerBound_pure hM hε hn' (by linarith) hsparse hacc
  have h2 := perQuery_error_lowerBound_pure hM hε hβ0 (by linarith) hacc
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hn'pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  have h1β : 0 < 1 - β := by linarith
  have havg : 1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) - 1 ≤
      ((1 / ε * Real.log ((1 - β) * Fintype.card X / n') - 1) +
        (1 / ε * Real.log ((1 - β) / β) - 1)) / 2 := by
    have hlog_add : Real.log ((1 - β) * Fintype.card X / n') + Real.log ((1 - β) / β) =
        Real.log ((1 - β) ^ 2 * Fintype.card X / (β * n')) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have harg : Fintype.card X / (16 * β * n') ≤ (1 - β) ^ 2 * Fintype.card X / (β * n') := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (1 / 4 : ℝ) ≤ (1 - β) ^ 2 := by nlinarith
      nlinarith [mul_pos hXpos (mul_pos hβ0 hn'pos)]
    have hlog_le : Real.log (Fintype.card X / (16 * β * n')) ≤
        Real.log ((1 - β) ^ 2 * Fintype.card X / (β * n')) :=
      Real.log_le_log (by positivity) harg
    have hdiv_le : 1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) ≤
        1 / (2 * ε) * (Real.log ((1 - β) * Fintype.card X / n') + Real.log ((1 - β) / β)) := by
      rw [hlog_add]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hrew : ((1 / ε * Real.log ((1 - β) * Fintype.card X / n') - 1) +
        (1 / ε * Real.log ((1 - β) / β) - 1)) / 2 =
        1 / (2 * ε) * (Real.log ((1 - β) * Fintype.card X / n') + Real.log ((1 - β) / β)) - 1 := by
      field_simp
      ring
    linarith
  rcases le_or_gt ((Fintype.card ι : ℝ) / 2) a with ha | ha
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (by linarith)
  · have hb1 : 1 / ε * Real.log ((1 - β) * Fintype.card X / n') - 1 ≤ 2 * a := by
      have hm : min (1 / ε * Real.log ((1 - β) * Fintype.card X / n') - 1)
          (Fintype.card ι : ℝ) ≤ 2 * a := by linarith [h1]
      rcases min_le_iff.mp hm with h | h
      · exact h
      · linarith
    have hb2 : 1 / ε * Real.log ((1 - β) / β) - 1 ≤ 2 * a := by
      have hm : min (1 / ε * Real.log ((1 - β) / β) - 1) (Fintype.card ι : ℝ) ≤ 2 * a := by
        linarith [h2]
      rcases min_le_iff.mp hm with h | h
      · exact h
      · linarith
    have hcomb : 1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) - 1 ≤ 2 * a := by
      linarith
    exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hcomb) (by norm_num)).trans
      (by linarith)

open Classical in
/-- **Lower bound on per-query error for sparse histograms** ([BalcerVadhan2018, §7, Theorem 7.2
and §1, Theorem 1.5, p. 40]): for a nontrivial finite universe `X`, any `(ε, δ)`-private mechanism
(`ε, δ > 0`) outputting histograms with at most `n' > 0` nonzero bins and achieving
`(a, β)`-per-query accuracy (`0 < β ≤ 1 / 2`) satisfies
`a ≥ (1 / 2) * min (min (1 / (2 * ε) * log (|X| / (16 * β * n')) - 1)`
`  (1 / ε * log (ε / (4 * δ)) - 1)) |ι|`. -/
theorem sparseHistogram_perQuery_lowerBound [Nontrivial X] {M : (ι → X) → PMF (X → ℝ)}
    {ε δ a β : ℝ} {n' : ℕ}
    (hM : DifferentiallyPrivate HammingAdjacent M ε (ENNReal.ofReal δ))
    (hε : 0 < ε) (hδ : 0 < δ) (hn' : 0 < n') (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hsparse : ∀ D, ∀ h ∈ (M D).support, (Finset.univ.filter fun x => h x ≠ 0).card ≤ n')
    (hacc : ∀ D x, ENNReal.ofReal (1 - β) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) * min (min (1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) - 1)
      (1 / ε * Real.log (ε / (4 * δ)) - 1)) (Fintype.card ι : ℝ) ≤ a := by
  have hXpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hn'pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  have hsp : (1 / 2 : ℝ) * min (min (1 / ε * Real.log (Fintype.card X / (4 * n')) - 1)
      (1 / ε * Real.log (ε / (4 * δ)) - 1)) (Fintype.card ι : ℝ) ≤ a := by
    have hrew : 1 / (4 * ((n' : ℝ) / Fintype.card X)) = Fintype.card X / (4 * n') := by
      field_simp
    rw [← hrew]
    exact min_lowerBound_of_exp_approx hε hβ1 (div_pos hn'pos hXpos) hδ fun ha =>
      sparseHistogram_perQuery_exp_bound hM hε hδ.le hsparse hacc ha
  have hpq := perQuery_error_lowerBound_approx hM hε hδ hβ0 (by linarith) hacc
  set A := 1 / ε * Real.log (Fintype.card X / (4 * n')) - 1
  set B := 1 / ε * Real.log (1 / (4 * β)) - 1
  set C := 1 / ε * Real.log (ε / (4 * δ)) - 1
  have havg : 1 / (2 * ε) * Real.log (Fintype.card X / (16 * β * n')) - 1 = (A + B) / 2 := by
    have hlog : Real.log (Fintype.card X / (16 * β * n')) =
        Real.log (Fintype.card X / (4 * n')) + Real.log (1 / (4 * β)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    simp only [A, B, hlog]
    field_simp
    ring
  rw [havg]
  rcases le_or_gt (min C (Fintype.card ι : ℝ)) (2 * a) with hC | hC
  · have hmin : min (min ((A + B) / 2) C) (Fintype.card ι : ℝ) ≤ min C (Fintype.card ι : ℝ) :=
      le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    linarith
  · have hA : A ≤ 2 * a := by
      have hm : min A (min C (Fintype.card ι : ℝ)) ≤ 2 * a := by
        rw [← min_assoc]
        linarith
      rcases min_le_iff.mp hm with h | h
      · exact h
      · linarith
    have hB : B ≤ 2 * a := by
      have hm : min B (min C (Fintype.card ι : ℝ)) ≤ 2 * a := by
        rw [← min_assoc]
        linarith
      rcases min_le_iff.mp hm with h | h
      · exact h
      · linarith
    have hmin : min (min ((A + B) / 2) C) (Fintype.card ι : ℝ) ≤ (A + B) / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith

end FiniteUniverse

end LowerBounds

/-! ### Non-vacuity and concrete parameter witnesses -/

section Witnesses

/-- Non-vacuous witness for `boundedGeometricHistogram`: at `ε = 1 / 2`, `|ι| = 10`, `|X| = 4`,
`β = 1 / 4`, the mechanism is `(1 / 2, 0)`-private, outputs integer counts in `{0, ..., 10}`,
and achieves both per-query and simultaneous accuracy. -/
private example :
    DifferentiallyPrivate HammingAdjacent
      (boundedGeometricHistogram (ι := Fin 10) (X := Fin 4) (1 / 2) (by norm_num)) (1 / 2) 0 ∧
    (∀ D : Fin 10 → Fin 4, ∀ h ∈ (boundedGeometricHistogram (1 / 2) (by norm_num) D).support,
      ∀ x, h x ≤ 10) ∧
    (∀ D : Fin 10 → Fin 4, ENNReal.ofReal (3 / 4) ≤
      (boundedGeometricHistogram (1 / 2) (by norm_num) D).toOuterMeasure
        {h | ∀ x : Fin 4, |(h x : ℝ) - rowCount D x| ≤
          (⌈(2 / (1 / 2 : ℝ)) * Real.log (4 / (1 / 4 : ℝ))⌉₊ : ℝ)}) := by
  refine ⟨differentiallyPrivate_boundedGeometricHistogram (by norm_num),
    fun D h hh x => by simpa only [Fintype.card_fin] using
      mem_support_boundedGeometricHistogram_le (by norm_num) D hh x,
    fun D => ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
    boundedGeometricHistogram_simultaneous_accuracy (ι := Fin 10) (X := Fin 4)
      (ε := 1 / 2) (β := 1 / 4) (by norm_num) (by norm_num) D

/-- Non-vacuous quantitative witness for `sparseHistogram_perQuery_lowerBound` (Balcer–Vadhan
Theorem 7.2): at `ε = 1 / 2 < 1`, `δ = 1 / 1000`, `|ι| = 100`, `|X| = 1024`, `n' = 2`,
`β = 1 / 4`, every `(ε, δ)`-private sparse histogram with `(a, β)`-per-query accuracy must incur
strictly positive error `a > 0` (in fact `a ≥ 1 / 2`). -/
private example {M : (Fin 100 → Fin 1024) → PMF (Fin 1024 → ℝ)} {a : ℝ}
    (hM : DifferentiallyPrivate HammingAdjacent M (1 / 2) (ENNReal.ofReal (1 / 1000)))
    (hsparse : ∀ D, ∀ h ∈ (M D).support, (Finset.univ.filter fun x => h x ≠ 0).card ≤ 2)
    (hacc : ∀ D x, ENNReal.ofReal (1 - 1 / 4) ≤
      (M D).toOuterMeasure {h | |h x - (rowCount D x : ℝ)| ≤ a}) :
    (1 / 2 : ℝ) ≤ a := by
  have h := sparseHistogram_perQuery_lowerBound hM (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsparse hacc
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hexp2 : Real.exp 2 ≤ 9 := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    exact (mul_le_mul he he (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hlog1 : (2 : ℝ) ≤ Real.log (1024 / (16 * (1 / 4 : ℝ) * 2)) := by
    have harg : (1024 : ℝ) / (16 * (1 / 4 : ℝ) * 2) = 128 := by norm_num
    rw [harg]
    exact (Real.log_exp 2).symm.trans_le
      (Real.log_le_log (Real.exp_pos 2) (hexp2.trans (by norm_num)))
  have hlog2 : (2 : ℝ) ≤ Real.log ((1 / 2 : ℝ) / (4 * (1 / 1000 : ℝ))) := by
    have harg : (1 / 2 : ℝ) / (4 * (1 / 1000 : ℝ)) = 125 := by norm_num
    rw [harg]
    exact (Real.log_exp 2).symm.trans_le
      (Real.log_le_log (Real.exp_pos 2) (hexp2.trans (by norm_num)))
  have hb1 : (1 : ℝ) ≤ 1 / (2 * (1 / 2 : ℝ)) * Real.log (1024 / (16 * (1 / 4 : ℝ) * 2)) - 1 := by
    linarith
  have hb2 : (1 : ℝ) ≤ 1 / (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (4 * (1 / 1000 : ℝ))) - 1 := by
    linarith
  have hmin : (1 : ℝ) ≤ min (min (1 / (2 * (1 / 2 : ℝ)) *
      Real.log (1024 / (16 * (1 / 4 : ℝ) * 2)) - 1)
      (1 / (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (4 * (1 / 1000 : ℝ))) - 1)) 100 :=
    le_min (le_min hb1 hb2) (by norm_num)
  linarith

/-- Non-vacuous witness for `DifferentiallyPrivate.mix_of_closeTo` (Balcer–Vadhan Lemma 3.2):
mixing a `1 / 100`-close approximation of a `(1, 0)`-private mechanism on `Bool` with a fair coin
at weight `γ = 1 / 2` yields a `(1, 0)`-private mechanism. -/
private example {M M' : Bool → PMF Bool}
    (hM : DifferentiallyPrivate (fun _ _ => True) M 1 0)
    (hclose : ∀ x, Probability.CloseTo (M x) (M' x) (ENNReal.ofReal (1 / 100))) :
    DifferentiallyPrivate (fun _ _ => True)
      (fun x => Probability.PMF.mix ⟨1 / 2, by norm_num, by norm_num⟩
        (Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩) (M' x)) 1 0 := by
  refine hM.mix_of_closeTo (pmin := 1 / 2) (by norm_num) hclose ?_ ?_
  · intro r
    cases r
    · simp only [Probability.PMF.coin_apply, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · simp only [Probability.PMF.coin_apply, ↓reduceIte, le_rfl]
  · have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos : (0 : ℝ) < Real.exp 1 + 1 := by positivity
    have hfrac : (1 / 3 : ℝ) ≤ (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    norm_num
    linarith

end Witnesses

end Cslib.Privacy
