/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.ExponentialMechanism
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The SmallDB algorithm (Blum–Ligett–Roth)

The SmallDB algorithm ([Vadhan2016, §4.1, Theorem 4.1, pp. 26–28], due to Blum, Ligett, and Roth)
answers an exponentially large finite family `q : Q → X → ℝ` of `[0, 1]`-valued counting queries
with pure `(ε, 0)`-differential privacy by releasing a small synthetic dataset `y : Fin m → X`:

* **Existence of small accurate synthetic datasets (`exists_synthetic_dataset_approx`):** drawing
  `m ≥ 1` rows independently and uniformly with replacement from `x : ι → X` and applying
  Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`) with a union
  bound over `Q` shows that whenever `2 |Q| exp (-2 m α²) < 1`, there exists `y : Fin m → X`
  approximating every query `q j` on `x` to within `< α`.
* **Pure differential privacy (`differentiallyPrivate_smallDB`):** scoring each synthetic dataset
  `y : Fin m → X` by `-max_{j ∈ Q} |queryAvg (q j) y - queryAvg (q j) x|` (`smallDBUtility`) has
  `HammingAdjacent` sensitivity at most `1 / |ι|` (`pointwiseSensitivity_smallDBUtility`), so the
  exponential mechanism (`exponentialMechanism`) at sensitivity `1 / |ι|` and budget `ε ≥ 0`
  (`smallDB`) is `(ε, 0)`-differentially private.
* **Uniform accuracy (`smallDB_accuracy_of_size`, `smallDB_cube_root_accuracy`):** combining the
  existence of an `α`-accurate synthetic dataset with the exponential mechanism utility bound
  (`exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card`) yields uniform error at most
  `α + 2 (m ln |X| + ln (1 / β)) / (ε |ι|)` except with probability at most `β`. Balancing
  `α = ((ln (2 |Q|) · ln |X|) / (ε |ι|)) ^ (1 / 3)` and
  `m = ⌊ln (2 |Q|) / (2 α²)⌋₊ + 1` gives the explicit `O((ln |Q| · ln |X| / (ε n)) ^ (1 / 3))`
  rate `2 α + 2 (ln |X| + ln (1 / β)) / (ε |ι|)` for all `|ι| ≥ 1`, `|Q| ≥ 1`, `|X| ≥ 2`,
  `ε > 0`, and `β > 0`.

## Main definitions

* `Cslib.Privacy.queryAvg`: empirical average `|ι|⁻¹ ∑ i, f (x i)` of a row function on a dataset.
* `Cslib.Privacy.smallDBUtility`: negated maximum counting-query discrepancy between `x` and `y`.
* `Cslib.Privacy.smallDB`: the SmallDB synthetic-dataset release mechanism.

## Main results

* `Cslib.Privacy.exists_synthetic_dataset_approx`: Hoeffding net lemma for small synthetic
  datasets.
* `Cslib.Privacy.pointwiseSensitivity_smallDBUtility`: `1 / |ι|` sensitivity of `smallDBUtility`.
* `Cslib.Privacy.differentiallyPrivate_smallDB`: `(ε, 0)`-privacy of `smallDB`.
* `Cslib.Privacy.smallDB_accuracy_of_size`: accuracy of `smallDB` for any size `m` and error `α`.
* `Cslib.Privacy.smallDB_cube_root_accuracy`: balanced cube-root rate of [Vadhan2016, Theorem 4.1].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §4.1 Theorem 4.1 (printed
  pp. 26–28 / PDF pp. 27–29 of the August 9, 2016 tutorial manuscript).
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

/-- Empirical average of a row function `f : X → ℝ` over a finite dataset `x : ι → X`. -/
@[expose] noncomputable def queryAvg {ι X : Type*} [Fintype ι] (f : X → ℝ) (x : ι → X) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f (x i)

/-- **Small synthetic-dataset net lemma** ([Vadhan2016, §4.1, Theorem 4.1 proof, p. 27]): for any
finite family `q : Q → X → ℝ` of `[0, 1]`-valued counting queries, any nonempty dataset `x : ι → X`,
and any `m ≥ 1` and `α ≥ 0` with `2 |Q| exp (-2 m α²) < 1`, there exists an `m`-row synthetic
dataset `y : Fin m → X` such that `|queryAvg (q j) y - queryAvg (q j) x| < α` for every `j : Q`. -/
theorem exists_synthetic_dataset_approx {ι X Q : Type*} [Fintype ι] [Nonempty ι] [Fintype Q]
    (q : Q → X → ℝ) (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j a, q j a ≤ 1) (x : ι → X)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (hunion : 2 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * α ^ 2) < 1) :
    ∃ y : Fin m → X, ∀ j : Q, |queryAvg (q j) y - queryAvg (q j) x| < α := by
  let μ : PMF (Fin m → ι) := Probability.PMF.pi fun _ : Fin m => Probability.PMF.uniformOfFintype ι
  let bad (j : Q) : Set (Fin m → ι) :=
    {idx | α ≤ |queryAvg (q j) (x ∘ idx) - queryAvg (q j) x|}
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbad_le (j : Q) :
      (μ.toOuterMeasure (bad j)).toReal ≤ 2 * Real.exp (-2 * (m : ℝ) * α ^ 2) := by
    have hmean : ∑ _t : Fin m,
        ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal * q j (x i) =
        (m : ℝ) * queryAvg (q j) x := by
      have hinner : ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal * q j (x i) =
          queryAvg (q j) x := by
        simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        rw [← Finset.mul_sum, queryAvg]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinner]
    have hhoef := Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
      (fun _ : Fin m => Probability.PMF.uniformOfFintype ι) (fun _ i => q j (x i))
      (fun _ i _ => ⟨hq0 j (x i), hq1 j (x i)⟩) hα
    have hev : bad j = {idx : Fin m → ι | (Fintype.card (Fin m) : ℝ) * α ≤
        |(∑ t : Fin m, q j (x (idx t))) -
          ∑ _t : Fin m, ∑ i : ι, (Probability.PMF.uniformOfFintype ι i).toReal * q j (x i)|} := by
      ext idx
      simp only [bad, Set.mem_ofPred_eq, hmean, Fintype.card_fin]
      rw [show queryAvg (q j) (x ∘ idx) = (m : ℝ)⁻¹ * ∑ t : Fin m, q j (x (idx t)) by
        simp [queryAvg]]
      have hfactor : (∑ t : Fin m, q j (x (idx t))) - (m : ℝ) * queryAvg (q j) x =
          (m : ℝ) * ((m : ℝ)⁻¹ * (∑ t : Fin m, q j (x (idx t))) - queryAvg (q j) x) := by
        field_simp [hm_pos.ne']
      rw [hfactor, abs_mul, abs_of_pos hm_pos, mul_le_mul_iff_right₀ hm_pos]
    simpa only [μ, hev, Fintype.card_fin] using hhoef
  have hall : (μ.toOuterMeasure {idx | ∃ j : Q, idx ∈ bad j}).toReal < 1 := by
    have h := Probability.PMF.toOuterMeasure_toReal_le_card_mul μ Finset.univ bad
      (E := {idx | ∃ j : Q, idx ∈ bad j}) (c := 2 * Real.exp (-2 * (m : ℝ) * α ^ 2))
      (fun _ ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩) (fun j _ => hbad_le j)
    rw [Finset.card_univ] at h
    linarith
  have hnot_univ : {idx : Fin m → ι | ∃ j : Q, idx ∈ bad j} ≠ Set.univ := by
    intro huniv
    rw [huniv] at hall
    have h1 : μ.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]; exact μ.tsum_coe
    rw [h1, ENNReal.toReal_one] at hall
    exact lt_irrefl 1 hall
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin m → ι, idx ∉ {idx | ∃ j : Q, idx ∈ bad j} := by
    by_contra hnone
    push Not at hnone
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hnone)
  refine ⟨x ∘ idx, fun j => lt_of_not_ge fun hge => hidx ⟨j, hge⟩⟩

/-- Utility score for SmallDB: negated maximum discrepancy over all queries `q j` between the
empirical average on the synthetic dataset `y` and on the true dataset `x` (and `0` when `Q` is
empty) [Vadhan2016, §4.1, p. 27]. -/
noncomputable def smallDBUtility {ι X Q : Type*} [Fintype ι] [Fintype Q] {m : ℕ}
    (q : Q → X → ℝ) (x : ι → X) (y : Fin m → X) : ℝ :=
  if hQ : (Finset.univ : Finset Q).Nonempty then
    -(Finset.univ.sup' hQ fun j => |queryAvg (q j) y - queryAvg (q j) x|)
  else
    0

/-- Specification equation for `smallDBUtility` on a nonempty query family. -/
theorem smallDBUtility_eq_neg_sup' {ι X Q : Type*} [Fintype ι] [Fintype Q] [Nonempty Q] {m : ℕ}
    (q : Q → X → ℝ) (x : ι → X) (y : Fin m → X) :
    smallDBUtility q x y =
      -(Finset.univ.sup' Finset.univ_nonempty fun j => |queryAvg (q j) y - queryAvg (q j) x|) := by
  rw [smallDBUtility, dite_eq_left Finset.univ_nonempty]

/-- For every query `j : Q`, `|queryAvg (q j) y - queryAvg (q j) x| ≤ -smallDBUtility q x y`. -/
theorem abs_queryAvg_sub_le_neg_smallDBUtility {ι X Q : Type*} [Fintype ι] [Fintype Q] {m : ℕ}
    (q : Q → X → ℝ) (x : ι → X) (y : Fin m → X) (j : Q) :
    |queryAvg (q j) y - queryAvg (q j) x| ≤ -smallDBUtility q x y := by
  have hQ : (Finset.univ : Finset Q).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [smallDBUtility, dite_eq_left hQ, neg_neg]
  exact Finset.le_sup' (fun j => |queryAvg (q j) y - queryAvg (q j) x|) (Finset.mem_univ j)

/-- For `[0, 1]`-valued counting queries over a nonempty dataset of size `|ι|`, `smallDBUtility`
has `HammingAdjacent` pointwise sensitivity at most `1 / |ι|`. -/
theorem pointwiseSensitivity_smallDBUtility {ι X Q : Type*} [Fintype ι] [Nonempty ι] [Fintype Q]
    {m : ℕ} (q : Q → X → ℝ) (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j a, q j a ≤ 1) :
    PointwiseSensitivity HammingAdjacent (smallDBUtility (ι := ι) (m := m) q)
      (1 / Fintype.card ι) := by
  intro x₁ x₂ hxy y
  by_cases hQ : (Finset.univ : Finset Q).Nonempty
  · have hsup : Sensitivity HammingAdjacent
        (fun x : ι → X => Finset.univ.sup' hQ fun j => |queryAvg (q j) y - queryAvg (q j) x|)
        (Finset.univ.sup' hQ fun _ : Q => (1 : ℝ) / Fintype.card ι) := by
      refine Sensitivity.sup' hQ fun j _ => ?_
      intro a b hab
      have havg := sensitivity_average_unit (hq0 j) (hq1 j) hab
      have htri :
          |(|queryAvg (q j) y - queryAvg (q j) a| - |queryAvg (q j) y - queryAvg (q j) b|)| ≤
          |queryAvg (q j) a - queryAvg (q j) b| := by
        calc |(|queryAvg (q j) y - queryAvg (q j) a| - |queryAvg (q j) y - queryAvg (q j) b|)|
            ≤ |(queryAvg (q j) y - queryAvg (q j) a) - (queryAvg (q j) y - queryAvg (q j) b)| :=
              abs_abs_sub_abs_le_abs_sub _ _
          _ = |queryAvg (q j) a - queryAvg (q j) b| := by
              rw [show (queryAvg (q j) y - queryAvg (q j) a) -
                (queryAvg (q j) y - queryAvg (q j) b) =
                -(queryAvg (q j) a - queryAvg (q j) b) by ring, abs_neg]
      exact htri.trans havg
    have hconst : (Finset.univ.sup' hQ fun _ : Q => (1 : ℝ) / Fintype.card ι) =
        1 / Fintype.card ι := by
      refine le_antisymm (Finset.sup'_le hQ _ fun _ _ => le_rfl) ?_
      obtain ⟨j₀, hj₀⟩ := hQ
      exact Finset.le_sup' (fun _ : Q => (1 : ℝ) / Fintype.card ι) hj₀
    have h := hsup hxy
    rw [hconst] at h
    rw [smallDBUtility, dite_eq_left hQ, smallDBUtility, dite_eq_left hQ,
      show -Finset.univ.sup' hQ (fun j => |queryAvg (q j) y - queryAvg (q j) x₁|) -
          -Finset.univ.sup' hQ (fun j => |queryAvg (q j) y - queryAvg (q j) x₂|) =
        -(Finset.univ.sup' hQ (fun j => |queryAvg (q j) y - queryAvg (q j) x₁|) -
          Finset.univ.sup' hQ (fun j => |queryAvg (q j) y - queryAvg (q j) x₂|)) by ring,
      abs_neg]
    exact h
  · rw [smallDBUtility, dite_eq_right hQ, smallDBUtility, dite_eq_right hQ, sub_self, abs_zero]
    positivity

/-- **The SmallDB mechanism** ([Vadhan2016, §4.1, Theorem 4.1, pp. 27–28]): applies the exponential
mechanism (`exponentialMechanism`) over synthetic datasets `y : Fin m → X` with utility
`smallDBUtility q` and sensitivity `1 / |ι|`. -/
noncomputable def smallDB {ι X Q : Type*} [Fintype ι] [Fintype X] [Nonempty X] [Fintype Q]
    (q : Q → X → ℝ) (m : ℕ) (ε : ℝ) : (ι → X) → PMF (Fin m → X) :=
  exponentialMechanism (smallDBUtility q) (1 / Fintype.card ι) ε

/-- Specification equation for `smallDB`. -/
theorem smallDB_eq_exponentialMechanism {ι X Q : Type*} [Fintype ι] [Fintype X] [Nonempty X]
    [Fintype Q] (q : Q → X → ℝ) (m : ℕ) (ε : ℝ) :
    smallDB (ι := ι) q m ε = exponentialMechanism (smallDBUtility q) (1 / Fintype.card ι) ε := by
  rw [smallDB]

/-- **Pure differential privacy of SmallDB** ([Vadhan2016, §4.1, Theorem 4.1, p. 28]): for any
finite family of `[0, 1]`-valued counting queries and `ε ≥ 0`, `smallDB q m ε` is
`(ε, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_smallDB {ι X Q : Type*} [Fintype ι] [Nonempty ι] [Fintype X]
    [Nonempty X] [Fintype Q] (q : Q → X → ℝ) (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j a, q j a ≤ 1)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    DifferentiallyPrivate HammingAdjacent (smallDB (ι := ι) q m ε) ε 0 := by
  rw [smallDB_eq_exponentialMechanism]
  exact differentiallyPrivate_exponentialMechanism
    (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)) hε
    (pointwiseSensitivity_smallDBUtility q hq0 hq1)

/-- **SmallDB accuracy for a given synthetic size `m` and net error `α`**
([Vadhan2016, §4.1, Theorem 4.1, p. 28]): whenever `m ≥ 1`, `α ≥ 0`, and
`2 |Q| exp (-2 m α²) < 1`, for every `ε > 0`, `β > 0`, and dataset `x : ι → X`, `smallDB q m ε x`
fails to answer every query in `Q` within `α + 2 (m ln |X| + ln (1 / β)) / (ε |ι|)` with
probability at most `β`. -/
theorem smallDB_accuracy_of_size {ι X Q : Type*} [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    [Fintype Q] (q : Q → X → ℝ) (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j a, q j a ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (hunion : 2 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * α ^ 2) < 1)
    {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 0 < β) (x : ι → X) :
    (smallDB q m ε x).toOuterMeasure
        {y | ∃ j : Q, α + 2 / (ε * Fintype.card ι) *
          (m * Real.log (Fintype.card X) + Real.log (1 / β)) <
            |queryAvg (q j) y - queryAvg (q j) x|} ≤
      ENNReal.ofReal β := by
  obtain ⟨y₀, hy₀⟩ := exists_synthetic_dataset_approx q hq0 hq1 x hm hα hunion
  have hopt : -α ≤ optUtility (smallDBUtility (m := m) q) x := by
    refine le_trans ?_ (le_optUtility (smallDBUtility (m := m) q) x y₀)
    by_cases hQ : (Finset.univ : Finset Q).Nonempty
    · rw [smallDBUtility, dite_eq_left hQ, neg_le_neg_iff]
      exact Finset.sup'_le hQ _ fun j _ => (hy₀ j).le
    · rw [smallDBUtility, dite_eq_right hQ]
      linarith
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_pos : (0 : ℝ) < 1 / Fintype.card ι := div_pos one_pos hn_pos
  have hcard_log : Real.log (Fintype.card (Fin m → X) : ℝ) = m * Real.log (Fintype.card X) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have hexp_bound := exponentialMechanism_toOuterMeasure_utility_le_opt_sub_log_card
    (u := smallDBUtility (m := m) q) hΔ_pos hε x (Real.log (1 / β))
  have hrhs : Real.exp (-Real.log (1 / β)) = β := by
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hβ), one_div, inv_inv]
  rw [smallDB_eq_exponentialMechanism]
  refine ((exponentialMechanism (smallDBUtility q) (1 / Fintype.card ι) ε x).toOuterMeasure.mono
    fun y hy => ?_).trans (hrhs ▸ hexp_bound)
  obtain ⟨j, hj⟩ := hy
  have hutil := abs_queryAvg_sub_le_neg_smallDBUtility q x y j
  have hcoef : 2 * (1 / (Fintype.card ι : ℝ)) / ε = 2 / (ε * Fintype.card ι) := by
    field_simp [hε.ne', hn_pos.ne']
  simp only [Set.mem_ofPred_eq, hcard_log, hcoef]
  linarith

/-- **The SmallDB cube-root theorem** ([Vadhan2016, §4.1, Theorem 4.1, pp. 26–28]): for every
finite nonempty query family `q : Q → X → ℝ` with values in `[0, 1]`, finite data universe `X` with
`|X| ≥ 2`, nonempty dataset size `|ι|`, `ε > 0`, and `β > 0`, setting
`α = ((ln (2 |Q|) · ln |X|) / (ε |ι|)) ^ (1 / 3)` yields a synthetic dataset size
`m ≤ ln (2 |Q|) / (2 α²) + 1` such that `smallDB q m ε` is `(ε, 0)`-differentially private and
answers all queries in `Q` to within `2 α + 2 (ln |X| + ln (1 / β)) / (ε |ι|)` except with
probability at most `β`. -/
theorem smallDB_cube_root_accuracy {ι X Q : Type*} [Fintype ι] [Nonempty ι] [Fintype X]
    [Nonempty X] [Fintype Q] [Nonempty Q] (hX : 2 ≤ Fintype.card X)
    (q : Q → X → ℝ) (hq0 : ∀ j a, 0 ≤ q j a) (hq1 : ∀ j a, q j a ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : 0 < β) :
    let α : ℝ := ((Real.log (2 * Fintype.card Q) * Real.log (Fintype.card X)) /
      (ε * Fintype.card ι)) ^ (1 / 3 : ℝ)
    ∃ m : ℕ,
      (m : ℝ) ≤ Real.log (2 * Fintype.card Q) / (2 * α ^ 2) + 1 ∧
      DifferentiallyPrivate HammingAdjacent (smallDB (ι := ι) q m ε) ε 0 ∧
      ∀ x : ι → X, (smallDB q m ε x).toOuterMeasure
        {y | ∃ j : Q, 2 * α + 2 * (Real.log (Fintype.card X) + Real.log (1 / β)) /
          (ε * Fintype.card ι) < |queryAvg (q j) y - queryAvg (q j) x|} ≤ ENNReal.ofReal β := by
  intro α
  set m : ℕ := ⌊Real.log (2 * Fintype.card Q) / (2 * α ^ 2)⌋₊ + 1
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have h2Q_gt : (1 : ℝ) < 2 * Fintype.card Q := by linarith
  have hlogQ_pos : 0 < Real.log (2 * Fintype.card Q) := Real.log_pos h2Q_gt
  have hX_gt : (1 : ℝ) < Fintype.card X := by cast_linarith
  have hlogX_pos : 0 < Real.log (Fintype.card X) := Real.log_pos hX_gt
  have hbase_pos : 0 < Real.log (2 * Fintype.card Q) * Real.log (Fintype.card X) /
      (ε * Fintype.card ι) := by positivity
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hbase_pos _
  have hα_cube : α ^ 3 =
      Real.log (2 * Fintype.card Q) * Real.log (Fintype.card X) / (ε * Fintype.card ι) := by
    rw [show α ^ 3 = α ^ (3 : ℝ) by exact_mod_cast rfl,
      ← Real.rpow_mul hbase_pos.le, show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
  have hm_ge : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_lt : Real.log (2 * Fintype.card Q) / (2 * α ^ 2) < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (Real.log (2 * Fintype.card Q) / (2 * α ^ 2))
  have hm_le : (m : ℝ) ≤ Real.log (2 * Fintype.card Q) / (2 * α ^ 2) + 1 := by
    have hfl : (⌊Real.log (2 * Fintype.card Q) / (2 * α ^ 2)⌋₊ : ℝ) ≤
        Real.log (2 * Fintype.card Q) / (2 * α ^ 2) := Nat.floor_le (by positivity)
    dsimp only [m]
    cast_linarith
  have hunion : 2 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * α ^ 2) < 1 := by
    have hexp_lt : Real.exp (-2 * (m : ℝ) * α ^ 2) < Real.exp (-Real.log (2 * Fintype.card Q)) := by
      apply Real.exp_lt_exp.mpr
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * α ^ 2)).mp hm_lt
      nlinarith
    have hinv : Real.exp (-Real.log (2 * (Fintype.card Q : ℝ))) = (2 * (Fintype.card Q : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]
    rw [hinv] at hexp_lt
    calc 2 * (Fintype.card Q : ℝ) * Real.exp (-2 * (m : ℝ) * α ^ 2)
        < 2 * (Fintype.card Q : ℝ) * (2 * (Fintype.card Q : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt (by linarith)
      _ = 1 := mul_inv_cancel₀ (by linarith)
  refine ⟨m, hm_le, differentiallyPrivate_smallDB q hq0 hq1 m hε.le, fun x => ?_⟩
  refine ((smallDB q m ε x).toOuterMeasure.mono fun y hy => ?_).trans
    (smallDB_accuracy_of_size q hq0 hq1 hm_ge hα_pos.le hunion hε hβ x)
  obtain ⟨j, hj⟩ := hy
  refine ⟨j, lt_of_le_of_lt ?_ hj⟩
  have hmain : 2 / (ε * Fintype.card ι) *
      ((Real.log (2 * Fintype.card Q) / (2 * α ^ 2)) * Real.log (Fintype.card X)) = α := by
    have hden : ε * (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hα2 : α ^ 2 ≠ 0 := by positivity
    calc 2 / (ε * Fintype.card ι) *
          ((Real.log (2 * Fintype.card Q) / (2 * α ^ 2)) * Real.log (Fintype.card X))
        = (Real.log (2 * Fintype.card Q) * Real.log (Fintype.card X) / (ε * Fintype.card ι)) /
            α ^ 2 := by field_simp [hden, hα2]
      _ = α ^ 3 / α ^ 2 := by rw [hα_cube]
      _ = α := by field_simp [hα_pos.ne']
  have hstep : (m : ℝ) * Real.log (Fintype.card X) ≤
      (Real.log (2 * Fintype.card Q) / (2 * α ^ 2)) * Real.log (Fintype.card X) +
        Real.log (Fintype.card X) := by
    nlinarith
  have hcoef_pos : (0 : ℝ) ≤ 2 / (ε * Fintype.card ι) := by positivity
  have hineq : 2 / (ε * Fintype.card ι) * (m * Real.log (Fintype.card X) + Real.log (1 / β)) ≤
      α + 2 * (Real.log (Fintype.card X) + Real.log (1 / β)) / (ε * Fintype.card ι) := by
    calc 2 / (ε * Fintype.card ι) * (m * Real.log (Fintype.card X) + Real.log (1 / β))
        ≤ 2 / (ε * Fintype.card ι) *
            ((Real.log (2 * Fintype.card Q) / (2 * α ^ 2)) * Real.log (Fintype.card X) +
              Real.log (Fintype.card X) + Real.log (1 / β)) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoef_pos
      _ = 2 / (ε * Fintype.card ι) *
            ((Real.log (2 * Fintype.card Q) / (2 * α ^ 2)) * Real.log (Fintype.card X)) +
          2 * (Real.log (Fintype.card X) + Real.log (1 / β)) / (ε * Fintype.card ι) := by ring
      _ = α + 2 * (Real.log (Fintype.card X) + Real.log (1 / β)) / (ε * Fintype.card ι) := by
          rw [hmain]
  linarith

end Cslib.Privacy
