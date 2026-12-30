/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.AboveThreshold
public import CslibFrontier.Privacy.DifferentialPrivacy.Composition
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.PMF.RealExpect
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Privacy.DifferentialPrivacy.AdvancedComposition
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Private multiplicative weights (Vadhan §4.2)

This module formalizes the Private Multiplicative Weights (PMW) mechanism for releasing many
counting (more generally `[0, 1]`-valued linear/statistical) queries over a finite data universe
`X` with `(ε, δ)`-differential privacy ([Vadhan2016, §4.2, Theorem 4.3 and Claim 4.4, pp. 29–32],
originally due to Hardt and Rothblum).

The algorithm maintains a hypothesis distribution `h : PMF X`, initialized to the uniform
distribution on `X`, and executes at most `T` outer rounds. Each outer round runs
`AboveThreshold` (`aboveThresholdMechanism` from `AboveThreshold.lean`) with discrete Laplace
noise `discreteLaplace (1 / ε₀)` on the scaled discrepancies `n · |q(x) - q(h)|` against
threshold `n · α / 2`:

* Queries staying below the noisy threshold are answered directly using the current hypothesis
  `Probability.PMF.expect h q` with no privacy cost beyond the single `AboveThreshold` run.
* The first query crossing the noisy threshold receives a fresh noisy answer
  `a ~ noisyGridQuery k hk ε₀ hε₀ q x` (discretized to grid `1 / (k · n)` with sensitivity-`k`
  discrete Laplace noise `discreteLaplace (k / ε₀)`) and triggers a multiplicative weights update
  `mwUpdate h q (α / 8) (if Probability.PMF.expect h q < a then 1 else -1)` that reweights `h(w)`
  by `exp (± (α / 8) · q(w))` and renormalizes via `PMF.normalize`.

## Main components and results

* **Empirical distributions and query averages:** `empiricalDist`, `expect_empiricalDist`
  (bridging `Probability.PMF.expect` and `queryAvg` from `Hamming.lean`), and
  `Cslib.Probability.PMF.toReal_klDiv_uniformOfFintype_le` (`D(p ‖ Unif(X)) ≤ log |X|`).
* **Multiplicative weights KL potential drop ([Vadhan2016, §4.2, Claim 4.4, p. 31]):**
  `mwUpdate`, `klDiv_mwUpdate_le` (using Hoeffding's lemma `log_sum_mul_exp_le` to show
  `D(p ‖ h') ≤ D(p ‖ h) - η · s · (q(p) - q(h)) + η² / 8` for every `η : ℝ`),
  `klDiv_mwUpdate_pmw_le` (giving the explicit drop `15 / 512 · α²` at Vadhan's learning rate
  `η = α / 8`), and `pmwTraceGood_exhausts` (when all noise draws are small, the outer loop
  cannot exceed `T` rounds whenever `log |X| < T · (15 / 512 · α²)`).
* **Privacy analysis:** each outer round `pmwRound` combines a `(3 ε₀, 0)`-private
  `AboveThreshold` run (`DifferentiallyPrivate.aboveThresholdMechanism`) with an `(ε₀, 0)`-private
  `noisyGridQuery` (`differentiallyPrivate_noisyGridQuery`) via `DifferentiallyPrivate.bind_pair`,
  giving exact `(4 ε₀, 0)`-DP (`differentiallyPrivate_pmwRound`). Composing `T` adaptive rounds
  via `DifferentiallyPrivate.advancedComposition_sqrt` and deterministically post-processing the
  transcript via `pmwAnswers` gives `differentiallyPrivate_pmwMechanism`.
* **Utility analysis:** a `3 · qs.length` union bound on accuracy-affecting noise draws
  (`pmwTranscript_not_good_le`, with zero `T` factor inside the log; this bounds bad-transcript
  probability via accuracy-affecting draws rather than counting total draws of the modeled
  computation, since e.g. on empty `qs` with `T = 1`, `aboveThreshold` still binds a threshold
  draw before returning `none` with certainty and accuracy failure bound `0`) combined with
  Claim 4.4 yields `pmwMechanism_accuracy` (simultaneous error `≤ 3 α / 4` except with probability
  `≤ 6 · qs.length · exp (-ε₀ n α / 16)`).
* **Online prefix-causality:** `pmwMechanism_map_take` and `pmwTuned_map_take` prove that
  answering a prefix `qs.take r` has the exact same output distribution as taking the first `r`
  answers of `qs`.
* **Tuned mechanism ([Vadhan2016, §4.2, Theorem 4.3, p. 29]):** `pmwTuned` (on finite query
  sequences `List (X → ℝ)` up to length `M`) and `pmwQueryFamily` (on any finite indexed family
  `q : Q → X → ℝ`) achieve exact `(ε, δ)`-DP (`differentiallyPrivate_pmwTuned`,
  `differentiallyPrivate_pmwQueryFamily`) and simultaneous error at most
  `pmwError |X| M n ε δ β = 34 · √(√(log |X| · (log (1 / δ) + ε / 8)) · log (6 M / β) / (ε n))`
  except with probability at most `β` (`pmwTuned_accuracy`, `pmwQueryFamily_accuracy`),
  simplifying to `41 · √(√(log |X| · log (1 / δ)) · log (6 M / β) / (ε n))` in the standard
  regime `ε ≤ 8 · log (1 / δ)` (`pmwError_le_standard`, `pmwQueryFamily_accuracy_standard`).

## Scope and deviations from [Vadhan2016, §4.2]

* **Discrete `PMF` noise instead of continuous `Lap(1 / (ε₀ n))`:** following the library's `PMF`
  setting and [Vadhan2016, §1.5, p. 8], threshold/query comparisons use integer-valued
  `discreteLaplace (1 / ε₀)` via `aboveThresholdMechanism` on scaled discrepancies, and update
  answers use `noisyGridQuery` with grid resolution `1 / (k · n)` and `discreteLaplace (k / ε₀)`.
* **Non-asymptotic fixed-parameter bounds:** instead of asymptotic `O(·)` / "with high
  probability", all theorems give explicit constants (`34` / `41`, `ln (6 M / β)`, and
  `ln (1 / δ) + ε / 8` for general `ε > 0`, simplifying to `ln (1 / δ)` when
  `ε ≤ 8 · ln (1 / δ)`).
* **General `[0, 1]`-valued linear queries and fixed-sequence online causality:** queries are
  `q : X → ℝ` with `q w ∈ [0, 1]` (generalizing `{0, 1}` counting queries). Online answering is
  proved formally as prefix-causality on finite query lists (`pmwTuned_map_take`); adaptive
  adversarial query selection across rounds is not formalized here.
* **No runtime model:** [Vadhan2016, Theorem 4.3]'s `poly(n, |X|)` per-query runtime claim and
  exact sampling cost are not modelled and remain open.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §4.2 Theorem 4.3 and
  Claim 4.4 (August 9, 2016 tutorial manuscript, printed pp. 29–32 / PDF pp. 30–33).
-/

open scoped ENNReal
open MeasureTheory InformationTheory
open Cslib.Probability.PMF (monad_bind_eq_bind monad_pure_eq_pure)

public section

namespace Cslib.Privacy

section Empirical

variable {ι X : Type*}

/-- The empirical distribution of a nonempty finite dataset `x : ι → X`. -/
noncomputable def empiricalDist [Fintype ι] [Nonempty ι] (x : ι → X) : PMF X :=
  (Probability.PMF.uniformOfFintype ι).map x

/-- Unfolding `empiricalDist`. -/
theorem empiricalDist_eq_map [Fintype ι] [Nonempty ι] (x : ι → X) :
    empiricalDist x = (Probability.PMF.uniformOfFintype ι).map x := by
  rw [empiricalDist]

/-- Evaluating `Probability.PMF.expect` on the empirical distribution `empiricalDist x` recovers
`queryAvg q x`. -/
theorem expect_empiricalDist [Fintype ι] [Nonempty ι] [Fintype X] (q : X → ℝ) (x : ι → X) :
    Probability.PMF.expect (empiricalDist x) q = queryAvg q x := by
  rw [empiricalDist, Probability.PMF.expect, Probability.PMF.sum_uniformOfFintype_map_mul,
    Fintype.expect_eq_sum_div_card, queryAvg, div_eq_inv_mul]

/-- The empirical average of a `[0, 1]`-valued query on a nonempty dataset lies in `[0, 1]`. -/
theorem queryAvg_mem_Icc [Fintype ι] [Nonempty ι] {q : X → ℝ}
    (hq : ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (x : ι → X) :
    queryAvg q x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨mul_nonneg (inv_nonneg.mpr hn.le) (Finset.sum_nonneg fun i _ => (hq (x i)).1), ?_⟩
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, q (x i)
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hq (x i)).2)
          (inv_nonneg.mpr hn.le)
    _ = 1 := by simp [hn.ne']

/-- For any `[0, 1]`-valued query `q` and constant `c`, the scaled discrepancy
`n · |queryAvg q x - c|` has Hamming sensitivity at most `1`. -/
theorem sensitivity_scaled_abs_queryAvg_sub [Fintype ι] {q : X → ℝ}
    (hq : ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    Sensitivity HammingAdjacent
      (fun x : ι → X => (Fintype.card ι : ℝ) * |queryAvg q x - c|) 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro x y _; simp [Fintype.card_eq_zero]
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  intro x y hxy
  have hsens := sensitivity_average_unit (ι := ι) (fun w => (hq w).1) (fun w => (hq w).2) hxy
  have htri : |(|queryAvg q x - c| - |queryAvg q y - c|)| ≤
      |queryAvg q x - queryAvg q y| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (queryAvg q x - c) (queryAvg q y - c)
  rw [← mul_sub, abs_mul, abs_of_pos hn]
  calc (Fintype.card ι : ℝ) * |(|queryAvg q x - c| - |queryAvg q y - c|)|
      ≤ (Fintype.card ι : ℝ) * |queryAvg q x - queryAvg q y| :=
        mul_le_mul_of_nonneg_left htri hn.le
    _ ≤ (Fintype.card ι : ℝ) * (1 / Fintype.card ι) :=
        mul_le_mul_of_nonneg_left hsens hn.le
    _ = 1 := by field_simp

end Empirical

section MultiplicativeWeights

variable {X : Type*}

private theorem mwUpdate_tsum_ne_zero (h : PMF X) (q : X → ℝ) (η s : ℝ) :
    ∑' w : X, h w * ENNReal.ofReal (Real.exp (s * η * q w)) ≠ 0 := by
  obtain ⟨w₀, hw₀⟩ := h.support_nonempty
  intro hzero
  have hterm : h w₀ * ENNReal.ofReal (Real.exp (s * η * q w₀)) = 0 :=
    (tsum_eq_zero_iff.mp hzero) w₀
  rcases mul_eq_zero.mp hterm with h0 | h0
  · exact hw₀ h0
  · exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0

/-- **Multiplicative weights update** ([Vadhan2016, §4.2, Step 2c, p. 30]): reweights `h : PMF X`
by `w ↦ exp (s · η · q w)` and renormalizes via `PMF.normalize`. -/
noncomputable def mwUpdate [Fintype X] (h : PMF X) (q : X → ℝ) (η s : ℝ) : PMF X :=
  PMF.normalize (fun w => h w * ENNReal.ofReal (Real.exp (s * η * q w)))
    (mwUpdate_tsum_ne_zero h q η s)
    (by
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun w _ =>
        ENNReal.mul_ne_top (h.apply_ne_top w) ENNReal.ofReal_ne_top)

/-- Pointwise real-valued mass formula for `mwUpdate`. -/
theorem mwUpdate_apply_toReal [Fintype X] (h : PMF X) (q : X → ℝ) (η s : ℝ) (w : X) :
    (mwUpdate h q η s w).toReal =
      (h w).toReal * Real.exp (s * η * q w) /
        ∑ v : X, (h v).toReal * Real.exp (s * η * q v) := by
  rw [mwUpdate, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv,
    tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top (h.apply_ne_top v) ENNReal.ofReal_ne_top]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- `mwUpdate` preserves the support of `h`. -/
theorem mwUpdate_support [Fintype X] (h : PMF X) (q : X → ℝ) (η s : ℝ) :
    (mwUpdate h q η s).support = h.support := by
  ext w
  simp only [PMF.mem_support_iff, mwUpdate, PMF.normalize_apply]
  have hdenTop : ∑' v : X, h v * ENNReal.ofReal (Real.exp (s * η * q v)) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun v _ =>
      ENNReal.mul_ne_top (h.apply_ne_top v) ENNReal.ofReal_ne_top
  have hexp0 : ENNReal.ofReal (Real.exp (s * η * q w)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  constructor
  · intro hne hw
    exact hne (by simp [hw])
  · intro hw
    exact mul_ne_zero (mul_ne_zero hw hexp0) (ENNReal.inv_ne_zero.mpr hdenTop)

variable [Fintype X]

/-- **KL potential step for multiplicative weights** (quantitative core of
[Vadhan2016, §4.2, Claim 4.4, p. 31]): for any `[0, 1]`-valued query `q` on `h.support`, any
learning rate `η : ℝ`, and any `|s| ≤ 1`,
`D(p ‖ mwUpdate h q η s) ≤ D(p ‖ h) - η · s · (q(p) - q(h)) + η² / 8`. -/
theorem klDiv_mwUpdate_le [MeasurableSpace X] [MeasurableSingletonClass X] {p h : PMF X}
    (hp : p.support ⊆ h.support) {q : X → ℝ} (hq : ∀ w ∈ h.support, q w ∈ Set.Icc (0 : ℝ) 1)
    (η : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    (klDiv p.toMeasure (mwUpdate h q η s).toMeasure).toReal ≤
      (klDiv p.toMeasure h.toMeasure).toReal -
        η * (s * (Probability.PMF.expect p q - Probability.PMF.expect h q)) +
        η ^ 2 / 8 := by
  have hp' : p.support ⊆ (mwUpdate h q η s).support := by rwa [mwUpdate_support]
  rw [Probability.PMF.toReal_klDiv_toMeasure hp', Probability.PMF.toReal_klDiv_toMeasure hp]
  set Z : ℝ := ∑ v : X, (h v).toReal * Real.exp (s * η * q v)
  have hZ : 0 < Z := by
    obtain ⟨w₀, hw₀⟩ := h.support_nonempty
    exact Finset.sum_pos' (fun v _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨w₀, Finset.mem_univ _,
        mul_pos (ENNReal.toReal_pos hw₀ (h.apply_ne_top w₀)) (Real.exp_pos _)⟩
  have hdiff :
      ∑ w : X, (p w).toReal * Real.log ((p w).toReal / (mwUpdate h q η s w).toReal) -
        ∑ w : X, (p w).toReal * Real.log ((p w).toReal / (h w).toReal) =
      Real.log Z - s * η * Probability.PMF.expect p q := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ w : X,
        (p w).toReal * Real.log ((p w).toReal / (mwUpdate h q η s w).toReal) -
          (p w).toReal * Real.log ((p w).toReal / (h w).toReal) =
        (p w).toReal * Real.log Z - s * η * ((p w).toReal * q w) := by
      intro w
      by_cases hpw : p w = 0
      · simp [hpw]
      · have hpw_pos : 0 < (p w).toReal := ENNReal.toReal_pos hpw (p.apply_ne_top w)
        have hhw : h w ≠ 0 := hp hpw
        have hhw_pos : 0 < (h w).toReal := ENNReal.toReal_pos hhw (h.apply_ne_top w)
        rw [mwUpdate_apply_toReal,
          show (p w).toReal / ((h w).toReal * Real.exp (s * η * q w) / Z) =
            ((p w).toReal / (h w).toReal) * (Z / Real.exp (s * η * q w)) by field_simp,
          Real.log_mul (div_pos hpw_pos hhw_pos).ne' (div_pos hZ (Real.exp_pos _)).ne',
          Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Probability.PMF.sum_toReal p, one_mul, Probability.PMF.expect]
  have hhoeff : Real.log Z ≤ s * η * Probability.PMF.expect h q + (s * η) ^ 2 * (1 - 0) ^ 2 / 8 :=
    Probability.PMF.log_sum_mul_exp_le h q hq (s * η)
  have hs_sq : (s * η) ^ 2 * (1 - 0) ^ 2 / 8 ≤ η ^ 2 / 8 := by
    have hs2 : s ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (show |s| ≤ |(1 : ℝ)| by simpa using hs)
      simpa using this
    nlinarith [sq_nonneg η]
  linarith

/-- **Per-update KL drop at Vadhan's learning rate `η = α / 8`**
([Vadhan2016, §4.2, Claim 4.4, p. 31]): whenever `|q(p) - q(h)| ≥ α / 4` and the noisy answer `a`
satisfies `|a - q(p)| < α / 8`, updating `h` with `η = α / 8` and `s = ±1` chosen by `q(h) < a`
strictly decreases `D(p ‖ h)` by at least `15 / 512 · α²`. -/
theorem klDiv_mwUpdate_pmw_le [MeasurableSpace X] [MeasurableSingletonClass X] {p h : PMF X}
    (hp : p.support ⊆ h.support) {q : X → ℝ} (hq : ∀ w ∈ h.support, q w ∈ Set.Icc (0 : ℝ) 1)
    {α a : ℝ} (hgap : α / 4 ≤ |Probability.PMF.expect p q - Probability.PMF.expect h q|)
    (hnoise : |a - Probability.PMF.expect p q| < α / 8) :
    (klDiv p.toMeasure
        (mwUpdate h q (α / 8)
          (if Probability.PMF.expect h q < a then 1 else -1)).toMeasure).toReal ≤
      (klDiv p.toMeasure h.toMeasure).toReal - 15 / 512 * α ^ 2 := by
  have hα : 0 < α := by linarith [abs_nonneg (a - Probability.PMF.expect p q)]
  set s : ℝ := if Probability.PMF.expect h q < a then 1 else -1
  have hs_abs : |s| ≤ 1 := by simp only [s]; split_ifs <;> norm_num
  have hsign : α / 4 ≤ s * (Probability.PMF.expect p q - Probability.PMF.expect h q) := by
    have habs := abs_lt.mp hnoise
    rcases le_or_gt 0 (Probability.PMF.expect p q - Probability.PMF.expect h q) with hge | hlt
    · have h1 : α / 4 ≤ Probability.PMF.expect p q - Probability.PMF.expect h q := by
        rwa [abs_of_nonneg hge] at hgap
      have hha : Probability.PMF.expect h q < a := by linarith
      simp only [s, hha, ↓reduceIte, one_mul]
      exact h1
    · have h1 : α / 4 ≤ -(Probability.PMF.expect p q - Probability.PMF.expect h q) := by
        rwa [abs_of_neg hlt] at hgap
      have hha : ¬ Probability.PMF.expect h q < a := by linarith
      simp only [s, hha, ↓reduceIte, neg_one_mul]
      exact h1
  have hdrop := klDiv_mwUpdate_le hp hq (α / 8) hs_abs
  have hprod : (α / 8) * (α / 4) ≤
      (α / 8) * (s * (Probability.PMF.expect p q - Probability.PMF.expect h q)) :=
    mul_le_mul_of_nonneg_left hsign (by linarith)
  linarith

end MultiplicativeWeights

section Mechanism

variable {ι X : Type*}

/-- Discretized scaled sum `⌊k · ∑ i, q (x i)⌋` of a `[0, 1]`-valued query `q` on a dataset
`x : ι → X`. -/
@[expose] noncomputable def gridQuery [Fintype ι] (k : ℕ) (q : X → ℝ) (x : ι → X) : ℤ :=
  ⌊(k : ℝ) * ∑ i : ι, q (x i)⌋

/-- `gridQuery k q` has Hamming sensitivity at most `k` for every `[0, 1]`-valued query `q`. -/
theorem sensitivity_gridQuery [Fintype ι] (k : ℕ) {q : X → ℝ}
    (hq : ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) :
    Sensitivity HammingAdjacent (fun x : ι → X => (gridQuery k q x : ℝ)) (k : ℝ) := by
  intro x y hxy
  rcases isEmpty_or_nonempty ι with _ | _
  · have hxy' : x = y := Subsingleton.elim x y
    subst hxy'; simp
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsens := sensitivity_average_unit (ι := ι) (fun w => (hq w).1) (fun w => (hq w).2) hxy
  have hsum : |∑ i : ι, q (x i) - ∑ i : ι, q (y i)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hn, inv_mul_eq_div, div_le_div_iff_of_pos_right hn]
      at hsens
    exact hsens
  have hmul : |(k : ℝ) * ∑ i : ι, q (x i) - (k : ℝ) * ∑ i : ι, q (y i)| ≤ (k : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)).trans_eq (mul_one _)
  have habs := abs_le.mp hmul
  have hle1 : gridQuery k q x ≤ gridQuery k q y + (k : ℤ) := by
    rw [gridQuery, gridQuery, ← Int.floor_add_intCast]
    exact Int.floor_mono (by cast_linarith [habs.2])
  have hle2 : gridQuery k q y ≤ gridQuery k q x + (k : ℤ) := by
    rw [gridQuery, gridQuery, ← Int.floor_add_intCast]
    exact Int.floor_mono (by cast_linarith [habs.1])
  rw [abs_le]
  constructor <;> cast_linarith [hle1, hle2]

/-- Discrete-Laplace noisy answer to a `[0, 1]`-valued query `q` on grid resolution `1 / (k · n)`:
adds `discreteLaplace (k / ε₀)` to `gridQuery k q x` and divides by `k · |ι|`. -/
noncomputable def noisyGridQuery [Fintype ι] (k : ℕ) (hk : 0 < k) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (q : X → ℝ) (x : ι → X) : PMF ℝ :=
  (addNoise (gridQuery k q) (discreteLaplace ((k : ℝ) / ε₀) (by positivity)) x).map
    fun z : ℤ => (z : ℝ) / ((k : ℝ) * Fintype.card ι)

/-- Unfolding `noisyGridQuery`. -/
theorem noisyGridQuery_eq_map [Fintype ι] (k : ℕ) (hk : 0 < k) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (q : X → ℝ) (x : ι → X) :
    noisyGridQuery k hk ε₀ hε₀ q x =
      (addNoise (gridQuery k q) (discreteLaplace ((k : ℝ) / ε₀) (by positivity)) x).map
        fun z : ℤ => (z : ℝ) / ((k : ℝ) * Fintype.card ι) := by
  rw [noisyGridQuery]

/-- `noisyGridQuery k hk ε₀ hε₀ q` is `(ε₀, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_noisyGridQuery [Fintype ι] (k : ℕ) (hk : 0 < k)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {q : X → ℝ} (hq : ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiallyPrivate HammingAdjacent (noisyGridQuery (ι := ι) k hk ε₀ hε₀ q) ε₀ 0 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact (differentiallyPrivate_addNoise_discreteLaplace (D := ι → X) (Adj := HammingAdjacent)
    (q := gridQuery k q) hk' (sensitivity_gridQuery k hq) hε₀).map _

/-- Two-sided accuracy tail of `noisyGridQuery`: discretization error is strictly below
`1 / (k · n)` and discrete-Laplace noise exceeds `t` with probability at most
`2 exp (-ε₀ · n · t)`. -/
theorem noisyGridQuery_toOuterMeasure_ge_le [Fintype ι] [Nonempty ι] (k : ℕ) (hk : 0 < k)
    {ε₀ t : ℝ} (hε₀ : 0 < ε₀) (q : X → ℝ) (x : ι → X) :
    (noisyGridQuery k hk ε₀ hε₀ q x).toOuterMeasure
        {a | 1 / ((k : ℝ) * Fintype.card ι) + t ≤ |a - queryAvg q x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * t))) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases lt_or_ge t 0 with ht | ht
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
    exact ENNReal.one_le_ofReal.mpr <| by
      have : 1 ≤ Real.exp (-(ε₀ * Fintype.card ι * t)) :=
        Real.one_le_exp (by nlinarith [mul_pos hε₀ hn])
      linarith
  have hkn : (0 : ℝ) < (k : ℝ) * Fintype.card ι := mul_pos hk' hn
  rw [noisyGridQuery, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    ← (Equiv.addLeft (gridQuery k q x)).tsum_eq]
  have hle :
      (∑' v : ℤ,
        ((fun z : ℤ => (z : ℝ) / ((k : ℝ) * Fintype.card ι)) ⁻¹'
          {a | 1 / ((k : ℝ) * Fintype.card ι) + t ≤ |a - queryAvg q x|}).indicator
          (addNoise (gridQuery k q) (discreteLaplace ((k : ℝ) / ε₀) (by positivity)) x)
          (gridQuery k q x + v)) ≤
      (discreteLaplace ((k : ℝ) / ε₀) (by positivity)).toOuterMeasure
        {v : ℤ | (k : ℝ) * Fintype.card ι * t < |(v : ℝ)|} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun v => ?_
    by_cases hv : 1 / ((k : ℝ) * Fintype.card ι) + t ≤
        |((gridQuery k q x + v : ℤ) : ℝ) / ((k : ℝ) * Fintype.card ι) - queryAvg q x|
    · have hgt : (k : ℝ) * Fintype.card ι * t < |(v : ℝ)| := by
        set S : ℝ := (k : ℝ) * ∑ i : ι, q (x i)
        have hfl1 : (gridQuery k q x : ℝ) ≤ S := Int.floor_le S
        have hfl2 : S - 1 < (gridQuery k q x : ℝ) := Int.sub_one_lt_floor S
        have hround : |(gridQuery k q x : ℝ) - S| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hdiff : ((gridQuery k q x + v : ℤ) : ℝ) / ((k : ℝ) * Fintype.card ι) -
            queryAvg q x =
            (((gridQuery k q x : ℝ) - S) + (v : ℝ)) / ((k : ℝ) * Fintype.card ι) := by
          simp only [queryAvg, S, Int.cast_add]; field_simp; ring
        rw [hdiff, abs_div, abs_of_pos hkn, le_div_iff₀ hkn] at hv
        have htri := abs_add_le ((gridQuery k q x : ℝ) - S) (v : ℝ)
        have hmul_eq : (1 / ((k : ℝ) * Fintype.card ι) + t) * ((k : ℝ) * Fintype.card ι) =
            1 + (k : ℝ) * Fintype.card ι * t := by field_simp
        linarith
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hgt, addNoise_apply, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem hv]; exact zero_le
  refine hle.trans ?_
  have hexp : -((k : ℝ) * Fintype.card ι * t) / ((k : ℝ) / ε₀) =
      -(ε₀ * Fintype.card ι * t) := by field_simp
  exact hexp ▸ discreteLaplace_toOuterMeasure_lt_abs_le ((k : ℝ) / ε₀) (by positivity)
    (a := (k : ℝ) * Fintype.card ι * t) (by positivity)

/-- State maintained between outer rounds of Private Multiplicative Weights: the index `pos` of
the next unanswered query in the stream and the current hypothesis distribution `hyp : PMF X`. -/
structure PMWState (X : Type*) where
  /-- Number of queries already processed (`qs.length` once the stream is exhausted). -/
  pos : ℕ
  /-- Current hypothesis distribution over the data universe `X`. -/
  hyp : PMF X

/-- Deterministic state transition of one PMW outer round: `none` exhausts the stream, while
`some (j, a)` advances past the `j`-th remaining query and applies `mwUpdate` with learning rate
`η`. -/
@[expose] noncomputable def pmwStep [Fintype X] (qs : List (X → ℝ)) (η : ℝ) (st : PMWState X) :
    Option (ℕ × ℝ) → PMWState X
  | none => ⟨qs.length, st.hyp⟩
  | some (j, a) =>
    match (qs.drop st.pos)[j]? with
    | none => ⟨qs.length, st.hyp⟩
    | some q =>
      ⟨st.pos + j + 1, mwUpdate st.hyp q η (if Probability.PMF.expect st.hyp q < a then 1 else -1)⟩

/-- Replays a newest-first PMW transcript `history` from a starting state `st`. -/
@[expose] noncomputable def pmwStateFrom [Fintype X] (qs : List (X → ℝ)) (η : ℝ) (st : PMWState X)
    (history : List (Option (ℕ × ℝ))) : PMWState X :=
  history.foldr (fun o s => pmwStep qs η s o) st

/-- Current PMW state after a newest-first transcript `history`, starting from `(0, Unif(X))`. -/
@[expose] noncomputable def pmwState [Fintype X] [Nonempty X] (qs : List (X → ℝ)) (η : ℝ)
    (history : List (Option (ℕ × ℝ))) : PMWState X :=
  pmwStateFrom qs η ⟨0, Probability.PMF.uniformOfFintype X⟩ history

private theorem pmwStateFrom_nil [Fintype X] (qs : List (X → ℝ)) (η : ℝ) (st : PMWState X) :
    pmwStateFrom qs η st [] = st :=
  rfl

private theorem pmwStateFrom_append [Fintype X] (qs : List (X → ℝ)) (η : ℝ) (st : PMWState X)
    (h₁ h₂ : List (Option (ℕ × ℝ))) :
    pmwStateFrom qs η st (h₁ ++ h₂) = pmwStateFrom qs η (pmwStateFrom qs η st h₂) h₁ :=
  List.foldr_append

/-- Reconstructs the sequence of answers for `qs.drop st.pos` from an oldest-first list of
outer-round outputs `trace`. -/
@[expose] noncomputable def pmwReplayList [Fintype X] (qs : List (X → ℝ)) (η : ℝ) :
    PMWState X → List (Option (ℕ × ℝ)) → List ℝ
  | st, [] => (qs.drop st.pos).map fun q => Probability.PMF.expect st.hyp q
  | st, none :: _ => (qs.drop st.pos).map fun q => Probability.PMF.expect st.hyp q
  | st, some (j, a) :: rest =>
    let rem := qs.drop st.pos
    match rem[j]? with
    | none => rem.map fun q => Probability.PMF.expect st.hyp q
    | some q =>
      (rem.take j).map (fun q' => Probability.PMF.expect st.hyp q') ++ [a] ++
        pmwReplayList qs η
          ⟨st.pos + j + 1,
            mwUpdate st.hyp q η (if Probability.PMF.expect st.hyp q < a then 1 else -1)⟩ rest

/-- Deterministic post-processing mapping a newest-first PMW transcript to the list of answers
for `qs`. -/
@[expose] noncomputable def pmwAnswers [Fintype X] [Nonempty X] (qs : List (X → ℝ)) (η : ℝ)
    (history : List (Option (ℕ × ℝ))) : List ℝ :=
  pmwReplayList qs η ⟨0, Probability.PMF.uniformOfFintype X⟩ history.reverse

/-- `pmwReplayList` always returns exactly `(qs.drop st.pos).length` answers. -/
theorem pmwReplayList_length [Fintype X] (qs : List (X → ℝ)) (η : ℝ) (st : PMWState X)
    (trace : List (Option (ℕ × ℝ))) :
    (pmwReplayList qs η st trace).length = (qs.drop st.pos).length := by
  induction trace generalizing st with
  | nil => simp [pmwReplayList]
  | cons o rest ih =>
    cases o with
    | none => simp [pmwReplayList]
    | some p =>
      rcases p with ⟨j, a⟩
      simp only [pmwReplayList]
      cases hget : (qs.drop st.pos)[j]? with
      | none => simp
      | some q =>
        have hj : j < (qs.drop st.pos).length := (List.getElem?_eq_some_iff.mp hget).1
        simp only [List.length_append, List.length_map, List.length_take, List.length_singleton,
          ih, List.length_drop] at hj ⊢
        omega

/-- `pmwAnswers` always returns exactly `qs.length` answers. -/
theorem pmwAnswers_length [Fintype X] [Nonempty X] (qs : List (X → ℝ)) (η : ℝ)
    (history : List (Option (ℕ × ℝ))) :
    (pmwAnswers qs η history).length = qs.length := by
  simpa only [pmwAnswers, List.drop_zero] using
    pmwReplayList_length qs η ⟨0, Probability.PMF.uniformOfFintype X⟩ history.reverse

/-- Single outer-loop submechanism of PMW from state `st`: runs `aboveThresholdMechanism` on the
remaining queries `qs.drop st.pos` with threshold `n · α / 2` and discrete Laplace noise
`discreteLaplace (1 / ε₀)`, and if query `j` crosses threshold, releases a fresh noisy answer
`noisyGridQuery k hk ε₀ hε₀`. -/
noncomputable def pmwRoundState [Fintype ι] [Fintype X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ))
    (st : PMWState X) (x : ι → X) : PMF (Option (ℕ × ℝ)) :=
  let rem := qs.drop st.pos
  let fs : List ((ι → X) → ℝ) :=
    rem.map fun q y => (Fintype.card ι : ℝ) * |queryAvg q y - Probability.PMF.expect st.hyp q|
  let noise := discreteLaplace (1 / ε₀) (by positivity)
  (aboveThresholdMechanism noise noise ((Fintype.card ι : ℝ) * (α / 2)) fs x).bind fun o =>
    match o with
    | none => PMF.pure none
    | some j =>
      match rem[j]? with
      | none => PMF.pure none
      | some q => (noisyGridQuery k hk ε₀ hε₀ q x).map fun a => some (j, a)

/-- One adaptive outer round of PMW given the prior newest-first transcript `history`. -/
noncomputable def pmwRound [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ))
    (history : List (Option (ℕ × ℝ))) (x : ι → X) : PMF (Option (ℕ × ℝ)) :=
  pmwRoundState α ε₀ hε₀ k hk qs (pmwState qs (α / 8) history) x

/-- The `T`-round adaptive transcript of PMW (`adaptiveComposition` of `pmwRound`). -/
noncomputable def pmwTranscript [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ)) (T : ℕ) :
    (ι → X) → PMF (List (Option (ℕ × ℝ))) :=
  adaptiveComposition (pmwRound α ε₀ hε₀ k hk qs) T

/-- **Private Multiplicative Weights mechanism** ([Vadhan2016, §4.2, p. 30]): runs `T` adaptive
outer rounds (`pmwTranscript`) and deterministically reconstructs all `qs.length` query answers
via `pmwAnswers`. -/
noncomputable def pmwMechanism [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ)) (T : ℕ) (x : ι → X) :
    PMF (List ℝ) :=
  (pmwTranscript α ε₀ hε₀ k hk qs T x).map (pmwAnswers qs (α / 8))

/-- Unfolding `pmwRoundState`. -/
theorem pmwRoundState_eq [Fintype ι] [Fintype X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ))
    (st : PMWState X) (x : ι → X) :
    pmwRoundState α ε₀ hε₀ k hk qs st x =
      (aboveThresholdMechanism (discreteLaplace (1 / ε₀) (by positivity))
          (discreteLaplace (1 / ε₀) (by positivity)) ((Fintype.card ι : ℝ) * (α / 2))
          ((qs.drop st.pos).map fun q y =>
            (Fintype.card ι : ℝ) *
              |queryAvg q y - Probability.PMF.expect st.hyp q|) x).bind fun o =>
        match o with
        | none => PMF.pure none
        | some j =>
          match (qs.drop st.pos)[j]? with
          | none => PMF.pure none
          | some q => (noisyGridQuery k hk ε₀ hε₀ q x).map fun a => some (j, a) := by
  rw [pmwRoundState]; rfl

/-- Unfolding `pmwRound`. -/
theorem pmwRound_eq_pmwRoundState [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ))
    (history : List (Option (ℕ × ℝ))) (x : ι → X) :
    pmwRound α ε₀ hε₀ k hk qs history x =
      pmwRoundState α ε₀ hε₀ k hk qs (pmwState qs (α / 8) history) x := by
  rw [pmwRound]

/-- Unfolding `pmwTranscript`. -/
theorem pmwTranscript_eq_adaptiveComposition [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ)) (T : ℕ) :
    pmwTranscript (ι := ι) α ε₀ hε₀ k hk qs T =
      adaptiveComposition (pmwRound α ε₀ hε₀ k hk qs) T := by
  rw [pmwTranscript]

/-- Unfolding `pmwMechanism`. -/
theorem pmwMechanism_eq_map [Fintype ι] [Fintype X] [Nonempty X]
    (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k) (qs : List (X → ℝ)) (T : ℕ) (x : ι → X) :
    pmwMechanism α ε₀ hε₀ k hk qs T x =
      (pmwTranscript α ε₀ hε₀ k hk qs T x).map (pmwAnswers qs (α / 8)) := by
  rw [pmwMechanism]

end Mechanism

section Privacy

variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- **Single outer-round privacy** ([Vadhan2016, §4.2, pp. 31–32]): each PMW outer round
`pmwRoundState` is `(4 · ε₀, 0)`-differentially private under `HammingAdjacent`, regardless of
the length of `qs`. -/
theorem differentiallyPrivate_pmwRoundState (α : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (st : PMWState X) :
    DifferentiallyPrivate HammingAdjacent
      (pmwRoundState (ι := ι) α ε₀ hε₀ k hk qs st) (4 * ε₀) 0 := by
  set rem := qs.drop st.pos
  set fs : List ((ι → X) → ℝ) :=
    rem.map fun q y => (Fintype.card ι : ℝ) * |queryAvg q y - Probability.PMF.expect st.hyp q|
  set noise := discreteLaplace (1 / ε₀) (by positivity)
  have hfs : ∀ f ∈ fs, Sensitivity HammingAdjacent f ((1 : ℤ) : ℝ) := by
    intro f hf
    obtain ⟨q, hqrem, rfl⟩ := List.mem_map.mp hf
    simpa only [Int.cast_one] using
      sensitivity_scaled_abs_queryAvg_sub (ι := ι) (hqs q (List.mem_of_mem_drop hqrem))
        (Probability.PMF.expect st.hyp q)
  have hρ : ∀ r, noise r ≤ ENNReal.ofReal (Real.exp ε₀) * noise (r + 1) := fun r => by
    have h := discreteLaplace_apply_le (1 / ε₀) (by positivity) (Δ := 1) r 1 (by norm_num)
    simpa only [show (1 : ℝ) / (1 / ε₀) = ε₀ by field_simp] using h
  have hν : ∀ v, noise v ≤ ENNReal.ofReal (Real.exp (2 * ε₀)) * noise (v + 2 * 1) := fun v => by
    have h := discreteLaplace_apply_le (1 / ε₀) (by positivity) (Δ := 2) v 2 (by norm_num)
    simpa only [mul_one, show (2 : ℝ) / (1 / ε₀) = 2 * ε₀ by field_simp] using h
  have hAT : DifferentiallyPrivate HammingAdjacent
      (aboveThresholdMechanism noise noise ((Fintype.card ι : ℝ) * (α / 2)) fs)
      (ε₀ + 2 * ε₀) 0 :=
    DifferentiallyPrivate.aboveThresholdMechanism (by positivity) hfs hρ hν
  set M₂ : Option ℕ → (ι → X) → PMF (Option (ℕ × ℝ)) := fun o x =>
    match o with
    | none => PMF.pure none
    | some j =>
      match rem[j]? with
      | none => PMF.pure none
      | some q => (noisyGridQuery k hk ε₀ hε₀ q x).map fun a => some (j, a)
  have hM₂ : ∀ o, DifferentiallyPrivate HammingAdjacent (M₂ o) ε₀ 0 := by
    intro o
    have hpure : DifferentiallyPrivate HammingAdjacent
        (fun _ : ι → X => (PMF.pure none : PMF (Option (ℕ × ℝ)))) ε₀ 0 :=
      DifferentiallyPrivate.of_apply_le fun _ _ _ _ =>
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε₀.le))
    cases o with
    | none => exact hpure
    | some j =>
      dsimp only [M₂]
      cases hget : rem[j]? with
      | none => exact hpure
      | some q =>
        have hq : q ∈ qs := List.mem_of_mem_drop (List.mem_of_getElem? hget)
        exact (differentiallyPrivate_noisyGridQuery k hk hε₀ (hqs q hq)).map _
  have hpair := (DifferentiallyPrivate.bind_pair hAT hM₂).map Prod.snd
  have heq : (fun x => (do
        let o ← aboveThresholdMechanism noise noise ((Fintype.card ι : ℝ) * (α / 2)) fs x
        let r ← M₂ o x
        return (o, r)).map Prod.snd) =
      pmwRoundState (ι := ι) α ε₀ hε₀ k hk qs st := by
    funext x
    simp only [pmwRoundState, M₂, monad_bind_eq_bind, monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun o _ => ?_
    exact PMF.bind_pure _
  rw [heq, show ε₀ + 2 * ε₀ + ε₀ = 4 * ε₀ by ring, add_zero] at hpair
  exact hpair

/-- Each adaptive PMW outer round `pmwRound history` is `(4 · ε₀, 0)`-differentially private. -/
theorem differentiallyPrivate_pmwRound [Nonempty X] (α : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ)
    (hk : 0 < k) {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1)
    (history : List (Option (ℕ × ℝ))) :
    DifferentiallyPrivate HammingAdjacent
      (pmwRound (ι := ι) α ε₀ hε₀ k hk qs history) (4 * ε₀) 0 :=
  differentiallyPrivate_pmwRoundState α hε₀ k hk hqs _

/-- **Transcript privacy via advanced composition** ([Vadhan2016, §4.2, p. 31]): for `0 < δ ≤ 1`,
`T` adaptive outer rounds of PMW satisfy
`(√(2 T ln (1 / δ)) · (4 ε₀) + T · (4 ε₀) · tanh (2 ε₀), δ)`-differential privacy. -/
theorem differentiallyPrivate_pmwTranscript [Nonempty X] (α : ℝ) {ε₀ δ : ℝ} (hε₀ : 0 < ε₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) (hk : 0 < k) {qs : List (X → ℝ)}
    (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    DifferentiallyPrivate HammingAdjacent (pmwTranscript (ι := ι) α ε₀ hε₀ k hk qs T)
      (Real.sqrt (2 * T * Real.log (1 / δ)) * (4 * ε₀) + T * (4 * ε₀) * Real.tanh (2 * ε₀))
      (ENNReal.ofReal δ) := by
  have hcomp := DifferentiallyPrivate.advancedComposition_sqrt (Adj := HammingAdjacent)
    (fun _ _ h => h.symm) (by positivity)
    (differentiallyPrivate_pmwRound (ι := ι) α hε₀ k hk hqs) T hδ hδ1
  rw [pmwTranscript_eq_adaptiveComposition]
  simpa only [show (4 * ε₀) / 2 = 2 * ε₀ by ring, mul_zero, zero_add] using hcomp

/-- **Privacy of `pmwMechanism`** by post-processing `pmwTranscript` via `pmwAnswers`. -/
theorem differentiallyPrivate_pmwMechanism [Nonempty X] (α : ℝ) {ε₀ δ : ℝ} (hε₀ : 0 < ε₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) (hk : 0 < k) {qs : List (X → ℝ)}
    (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    DifferentiallyPrivate HammingAdjacent (pmwMechanism (ι := ι) α ε₀ hε₀ k hk qs T)
      (Real.sqrt (2 * T * Real.log (1 / δ)) * (4 * ε₀) + T * (4 * ε₀) * Real.tanh (2 * ε₀))
      (ENNReal.ofReal δ) :=
  (differentiallyPrivate_pmwTranscript α hε₀ hδ hδ1 k hk hqs T).map _

end Privacy

section InnerRecursion

variable {ι X : Type*} [Fintype ι] [Fintype X]

/-- State-parameterized `T`-round PMW transcript starting from state `st`. -/
private noncomputable def pmwTranscriptFrom (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (st : PMWState X) (T : ℕ) (x : ι → X) :
    PMF (List (Option (ℕ × ℝ))) :=
  adaptiveComposition (fun h => pmwRoundState α ε₀ hε₀ k hk qs (pmwStateFrom qs (α / 8) st h)) T x

private theorem pmwTranscriptFrom_succ (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (st : PMWState X) (T : ℕ) (x : ι → X) :
    pmwTranscriptFrom α ε₀ hε₀ k hk qs st (T + 1) x =
      (pmwRoundState α ε₀ hε₀ k hk qs st x).bind fun o =>
        (pmwTranscriptFrom α ε₀ hε₀ k hk qs (pmwStep qs (α / 8) st o) T x).map (· ++ [o]) := by
  have h := adaptiveComposition_succ_left
    (M := fun h => pmwRoundState α ε₀ hε₀ k hk qs (pmwStateFrom qs (α / 8) st h)) [] T x
  simp only [List.append_nil, pmwStateFrom_nil] at h
  rw [pmwTranscriptFrom, h]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun o _ => ?_
  have hfn : (fun h : List (Option (ℕ × ℝ)) =>
        pmwRoundState (ι := ι) α ε₀ hε₀ k hk qs (pmwStateFrom qs (α / 8) st (h ++ [o]))) =
      (fun h : List (Option (ℕ × ℝ)) =>
        pmwRoundState (ι := ι) α ε₀ hε₀ k hk qs
          (pmwStateFrom qs (α / 8) (pmwStep qs (α / 8) st o) h)) := by
    funext h
    rw [pmwStateFrom_append]
    rfl
  rw [pmwTranscriptFrom, hfn]

/-- Shared inner-loop continuation of one PMW outer round at fixed noisy threshold `thresh`
followed by `T` remaining outer rounds, reused by both accuracy and online-causality proofs. -/
private noncomputable def pmwInnerRun (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (thresh : ℝ) (st : PMWState X) (T : ℕ) (x : ι → X) :
    PMF (List (Option (ℕ × ℝ))) :=
  ((aboveThresholdAux (discreteLaplace (1 / ε₀) (by positivity)) thresh
    ((qs.drop st.pos).map fun q =>
      (Fintype.card ι : ℝ) * |queryAvg q x - Probability.PMF.expect st.hyp q|)).bind
    fun o => match o with
      | none => PMF.pure none
      | some j => match (qs.drop st.pos)[j]? with
        | none => PMF.pure none
        | some q => (noisyGridQuery k hk ε₀ hε₀ q x).map fun a => some (j, a)).bind
    fun o => (pmwTranscriptFrom α ε₀ hε₀ k hk qs (pmwStep qs (α / 8) st o) T x).map (· ++ [o])

private theorem pmwTranscriptFrom_succ_eq_bind (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (st : PMWState X) (T : ℕ) (x : ι → X) :
    pmwTranscriptFrom α ε₀ hε₀ k hk qs st (T + 1) x =
      (discreteLaplace (1 / ε₀) (by positivity)).bind fun r =>
        pmwInnerRun α ε₀ hε₀ k hk qs ((Fintype.card ι : ℝ) * (α / 2) + r) st T x := by
  rw [pmwTranscriptFrom_succ, pmwRoundState]
  dsimp only
  rw [aboveThresholdMechanism_eq, aboveThreshold_eq_bind, List.map_map]
  simp only [pmwInnerRun, Function.comp_def, PMF.bind_bind]

private theorem pmwInnerRun_of_drop_nil (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (thresh : ℝ) (st : PMWState X) (T : ℕ) (x : ι → X)
    (hrem : qs.drop st.pos = []) :
    pmwInnerRun α ε₀ hε₀ k hk qs thresh st T x =
      (pmwTranscriptFrom α ε₀ hε₀ k hk qs ⟨qs.length, st.hyp⟩ T x).map (· ++ [none]) := by
  simp only [pmwInnerRun, hrem, List.map_nil, aboveThresholdAux_nil, PMF.pure_bind, pmwStep]

private def shiftFirstRound (hist : List (Option (ℕ × ℝ))) : List (Option (ℕ × ℝ)) :=
  match hist.reverse with
  | [] => []
  | o :: rest => (Option.map (Prod.map Nat.succ id) o :: rest).reverse

private theorem pmwInnerRun_of_drop_cons (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (thresh : ℝ) (pos : ℕ) (h : PMF X) (T : ℕ) (x : ι → X)
    (hpos : pos < qs.length) :
    pmwInnerRun α ε₀ hε₀ k hk qs thresh ⟨pos, h⟩ T x =
      (discreteLaplace (1 / ε₀) (by positivity)).bind fun v =>
        if thresh ≤ (Fintype.card ι : ℝ) *
            |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]| + v then
          (noisyGridQuery k hk ε₀ hε₀ qs[pos] x).bind fun a =>
            (pmwTranscriptFrom α ε₀ hε₀ k hk qs
              ⟨pos + 1,
                mwUpdate h qs[pos] (α / 8) (if Probability.PMF.expect h qs[pos] < a then 1 else -1)⟩
              T x).map (· ++ [some (0, a)])
        else
          (pmwInnerRun α ε₀ hε₀ k hk qs thresh ⟨pos + 1, h⟩ T x).map shiftFirstRound := by
  have hcons : qs.drop pos = qs[pos] :: qs.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  have hget0 : (qs.drop pos)[0]? = some qs[pos] := by rw [hcons]; rfl
  have hshift_eq : ∀ o, (fun hist => hist ++ [Option.map (Prod.map Nat.succ id) o]) =
      shiftFirstRound ∘ (· ++ [o]) := fun o => funext fun hist => by simp [shiftFirstRound]
  unfold pmwInnerRun
  rw [show (qs.drop pos).map
      (fun q => (Fintype.card ι : ℝ) * |queryAvg q x - Probability.PMF.expect h q|) =
    ((Fintype.card ι : ℝ) * |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]|) ::
      (qs.drop (pos + 1)).map
        (fun q => (Fintype.card ι : ℝ) * |queryAvg q x - Probability.PMF.expect h q|) by
    rw [hcons, List.map_cons], aboveThresholdAux_cons, PMF.bind_bind, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  split_ifs with hge
  · simp only [PMF.pure_bind, hget0, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    simp only [Function.comp_apply, pmwStep, hget0, Nat.add_zero]
  · simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun o _ => ?_
    cases o with
    | none =>
      simp only [Function.comp_apply, Option.map_none, PMF.pure_bind, pmwStep, PMF.map_comp,
        ← hshift_eq none, Option.map_none]
    | some j =>
      have hget_s : (qs.drop pos)[j + 1]? = (qs.drop (pos + 1))[j]? := by
        rw [hcons, List.getElem?_cons_succ]
      simp only [Function.comp_apply, Option.map_some, hget_s]
      cases hget : (qs.drop (pos + 1))[j]? with
      | none =>
        simp only [PMF.pure_bind, pmwStep, PMF.map_comp, ← hshift_eq none, Option.map_none]
      | some q' =>
        simp only [PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
        have hstep_s : pmwStep qs (α / 8) ⟨pos, h⟩ (some (j + 1, a)) =
            pmwStep qs (α / 8) ⟨pos + 1, h⟩ (some (j, a)) := by
          simp only [pmwStep, hget_s, hget]; congr 1; omega
        simp only [Function.comp_apply, hstep_s, PMF.map_comp, ← hshift_eq (some (j, a)),
          Option.map_some, Prod.map, id_eq]

end InnerRecursion

section Accuracy

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [Fintype X]

/-- Single-round good-noise event for PMW at state `st`: every answered query below threshold has
discrepancy `≤ 3 α / 4`, and any query triggering an update has discrepancy `≥ α / 4` and noisy
answer error `< α / 8`. -/
@[expose] def PMWRoundGood (qs : List (X → ℝ)) (x : ι → X) (α : ℝ) (st : PMWState X) :
    Option (ℕ × ℝ) → Prop
  | none => ∀ q ∈ qs.drop st.pos, |queryAvg q x - Probability.PMF.expect st.hyp q| ≤ 3 * α / 4
  | some (j, a) =>
    ∃ hj : j < (qs.drop st.pos).length,
      (∀ i (hi : i < j),
        |queryAvg (qs.drop st.pos)[i] x - Probability.PMF.expect st.hyp (qs.drop st.pos)[i]| ≤
          3 * α / 4) ∧
      α / 4 ≤
        |queryAvg (qs.drop st.pos)[j] x - Probability.PMF.expect st.hyp (qs.drop st.pos)[j]| ∧
      |a - queryAvg (qs.drop st.pos)[j] x| < α / 8

/-- Multi-round good-noise event for an oldest-first PMW transcript `trace` starting at `st`. -/
@[expose] def PMWTraceGood (qs : List (X → ℝ)) (x : ι → X) (α : ℝ) :
    PMWState X → List (Option (ℕ × ℝ)) → Prop
  | _, [] => True
  | st, o :: rest =>
    PMWRoundGood qs x α st o ∧ PMWTraceGood qs x α (pmwStep qs (α / 8) st o) rest

/-- Every `some (j, a)` step of a `PMWTraceGood` trace drops `D(empiricalDist x ‖ st.hyp)` by at
least `15 / 512 · α²` while preserving full support. -/
private theorem klDiv_pmwTraceGood_le [MeasurableSpace X] [MeasurableSingletonClass X]
    {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1)
    (x : ι → X) {α : ℝ} :
    ∀ {st : PMWState X} {trace : List (Option (ℕ × ℝ))},
      (empiricalDist x).support ⊆ st.hyp.support →
      PMWTraceGood qs x α st trace →
      none ∉ trace →
      (trace.length : ℝ) * (15 / 512 * α ^ 2) ≤
        (klDiv (empiricalDist x).toMeasure st.hyp.toMeasure).toReal := by
  intro st trace
  induction trace generalizing st with
  | nil => intro _ _ _; simp [ENNReal.toReal_nonneg]
  | cons o rest ih =>
    intro hsupp ⟨hgood, hrest⟩ hnone
    cases o with
    | none => exact absurd List.mem_cons_self hnone
    | some p =>
      rcases p with ⟨j, a⟩
      obtain ⟨hj, _, hgap, hnoise⟩ := hgood
      have hget : (qs.drop st.pos)[j]? = some (qs.drop st.pos)[j] := List.getElem?_eq_getElem hj
      have hqmem : (qs.drop st.pos)[j] ∈ qs := List.mem_of_mem_drop (List.getElem_mem hj)
      have hstep_eq : pmwStep qs (α / 8) st (some (j, a)) =
          ⟨st.pos + j + 1,
            mwUpdate st.hyp (qs.drop st.pos)[j] (α / 8)
              (if Probability.PMF.expect st.hyp (qs.drop st.pos)[j] < a then 1 else -1)⟩ := by
        simp only [pmwStep, hget]
      rw [hstep_eq] at hrest
      have hsupp' : (empiricalDist x).support ⊆
          (mwUpdate st.hyp (qs.drop st.pos)[j] (α / 8)
            (if Probability.PMF.expect st.hyp (qs.drop st.pos)[j] < a then 1 else -1)).support := by
        rwa [mwUpdate_support]
      have hih := ih hsupp' hrest (fun hm => hnone (List.mem_cons_of_mem _ hm))
      have hdrop := klDiv_mwUpdate_pmw_le hsupp (fun w _ => hqs _ hqmem w)
        (by rwa [expect_empiricalDist]) (by rwa [expect_empiricalDist])
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- **Claim 4.4 ([Vadhan2016, §4.2, p. 31]):** assuming all noise draws are small (`PMWTraceGood`),
the outer loop cannot exceed its budget of `T` rounds whenever
`log |X| < T · (15 / 512 · α²)` — i.e., `none` must occur in the trace and the mechanism does not
stop early. -/
theorem pmwTraceGood_exhausts [Nonempty X] {qs : List (X → ℝ)}
    (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (x : ι → X) {α : ℝ}
    {trace : List (Option (ℕ × ℝ))}
    (hgood : PMWTraceGood qs x α ⟨0, Probability.PMF.uniformOfFintype X⟩ trace)
    (hT : Real.log (Fintype.card X) < (trace.length : ℝ) * (15 / 512 * α ^ 2)) :
    none ∈ trace := by
  let _ : MeasurableSpace X := ⊤
  by_contra hnone
  have hsupp : (empiricalDist x).support ⊆ (Probability.PMF.uniformOfFintype X).support :=
    fun w _ => Probability.PMF.mem_support_uniformOfFintype w
  have hkl := klDiv_pmwTraceGood_le hqs x hsupp hgood hnone
  have hinit := Probability.PMF.toReal_klDiv_uniformOfFintype_le (empiricalDist x)
  linarith

omit [Nonempty ι] in
/-- If a `PMWTraceGood` trace contains `none` (exhausts the stream), then every answer produced by
`pmwReplayList` is within `3 · α / 4` of the true empirical average. -/
theorem pmwReplayList_accurate {qs : List (X → ℝ)} {x : ι → X} {α : ℝ} :
    ∀ {st : PMWState X} {trace : List (Option (ℕ × ℝ))},
      PMWTraceGood qs x α st trace →
      none ∈ trace →
      ∀ i (hi : i < (qs.drop st.pos).length),
        |(pmwReplayList qs (α / 8) st trace)[i]'(by rw [pmwReplayList_length]; exact hi) -
          queryAvg (qs.drop st.pos)[i] x| ≤ 3 * α / 4 := by
  intro st trace
  induction trace generalizing st with
  | nil => intro _ hnone; cases hnone
  | cons o rest ih =>
    intro ⟨hgood, hrest⟩ hnone i hi
    cases o with
    | none =>
      simp only [pmwReplayList, List.getElem_map]
      rw [abs_sub_comm]
      exact hgood _ (List.getElem_mem hi)
    | some p =>
      rcases p with ⟨j, a⟩
      obtain ⟨hj, hlt, _, hnoise⟩ := hgood
      have hget : (qs.drop st.pos)[j]? = some (qs.drop st.pos)[j] := List.getElem?_eq_getElem hj
      have hrest_none : none ∈ rest := (List.mem_cons.mp hnone).resolve_left (by simp)
      set st' : PMWState X := ⟨st.pos + j + 1,
        mwUpdate st.hyp (qs.drop st.pos)[j] (α / 8)
          (if Probability.PMF.expect st.hyp (qs.drop st.pos)[j] < a then 1 else -1)⟩
      rw [show pmwStep qs (α / 8) st (some (j, a)) = st' by simp [pmwStep, hget, st']] at hrest
      set pre := ((qs.drop st.pos).take j).map (fun q' => Probability.PMF.expect st.hyp q') ++ [a]
      have hpre_len : pre.length = j + 1 := by
        simp only [pre, List.length_append, List.length_map, List.length_take,
          List.length_singleton]
        omega
      have hrep : pmwReplayList qs (α / 8) st (some (j, a) :: rest) =
          pre ++ pmwReplayList qs (α / 8) st' rest := by
        simp only [pmwReplayList, hget, pre, st']
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp only [hrep, List.getElem_append_left (show i < pre.length by omega), pre,
          List.getElem_append_left (show i < (((qs.drop st.pos).take j).map _).length by
            simp only [List.length_map, List.length_take]
            omega),
          List.getElem_map, List.getElem_take]
        rw [abs_sub_comm]
        exact hlt i hij
      · simp only [hrep, List.getElem_append_left (show i < pre.length by omega), pre,
          List.getElem_append_right (show (((qs.drop st.pos).take i).map _).length ≤ i by
            simp only [List.length_map, List.length_take]
            omega),
          List.getElem_singleton]
        linarith [abs_nonneg (a - queryAvg (qs.drop st.pos)[i] x)]
      · have hi' : i - (j + 1) < (qs.drop st'.pos).length := by
          simp only [st', List.length_drop] at hi ⊢
          omega
        simp only [hrep, List.getElem_append_right (show pre.length ≤ i by omega), hpre_len]
        have hqeq : (qs.drop st'.pos)[i - (j + 1)]'hi' = (qs.drop st.pos)[i]'hi := by
          simp only [st', List.getElem_drop]
          congr 1
          omega
        rw [← hqeq]
        exact ih hrest hrest_none (i - (j + 1)) hi'

omit [Nonempty ι] in
private theorem pmwTraceGood_shiftFirstRound {qs : List (X → ℝ)} {x : ι → X} {α : ℝ}
    {pos : ℕ} {h : PMF X} (hpos : pos < qs.length)
    (hsmall : |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]| ≤ 3 * α / 4)
    {hist : List (Option (ℕ × ℝ))}
    (hgood : PMWTraceGood qs x α ⟨pos + 1, h⟩ hist.reverse) :
    PMWTraceGood qs x α ⟨pos, h⟩ (shiftFirstRound hist).reverse := by
  have hcons : qs.drop pos = qs[pos] :: qs.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  unfold shiftFirstRound
  cases hrev : hist.reverse with
  | nil => simp [PMWTraceGood]
  | cons o rest =>
    rw [hrev] at hgood
    obtain ⟨hg1, hrest1⟩ := hgood
    simp only [List.reverse_reverse, PMWTraceGood]
    rcases o with _ | ⟨j, a⟩
    · refine ⟨fun q' hq' => ?_, hrest1⟩
      rw [hcons, List.mem_cons] at hq'
      exact hq'.elim (fun he => he ▸ hsmall) (hg1 q')
    · obtain ⟨hj, hlt, hgap', hnoise'⟩ := hg1
      have hstep_eq : pmwStep qs (α / 8) ⟨pos, h⟩ (some (j + 1, a)) =
          pmwStep qs (α / 8) ⟨pos + 1, h⟩ (some (j, a)) := by
        simp only [pmwStep, hcons, List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
        congr 1; omega
      refine ⟨⟨by rw [hcons, List.length_cons]; exact Nat.succ_lt_succ hj, fun i hi => ?_,
        by simpa only [hcons, List.getElem_cons_succ] using hgap',
        by simpa only [hcons, List.getElem_cons_succ, id_eq] using hnoise'⟩,
        by simpa only [Option.map_some, Prod.map, id_eq, hstep_eq] using hrest1⟩
      cases i with
      | zero => simpa only [hcons, List.getElem_cons_zero] using hsmall
      | succ i' =>
        simpa only [hcons, List.getElem_cons_succ] using hlt i' (Nat.lt_of_succ_lt_succ hi)

private theorem pmwNoise_tail_le (α ε₀ : ℝ) (hα : 0 < α) (hε₀ : 0 < ε₀) :
    (discreteLaplace (1 / ε₀) (by positivity)).toOuterMeasure
        {v : ℤ | (Fintype.card ι : ℝ) * (α / 8) < |(v : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) :=
  (discreteLaplace_toOuterMeasure_lt_abs_le (1 / ε₀) (by positivity)
    (a := (Fintype.card ι : ℝ) * (α / 8)) (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (by gcongr; field_simp; nlinarith))

omit [Fintype X] in
private theorem pmwGrid_tail_le (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (hk_grid : 1 / ((k : ℝ) * Fintype.card ι) < α / 16) (q : X → ℝ) (x : ι → X) :
    (noisyGridQuery k hk ε₀ hε₀ q x).toOuterMeasure {a | α / 8 ≤ |a - queryAvg q x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) :=
  (MeasureTheory.measure_mono fun a ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    linarith).trans
    ((noisyGridQuery_toOuterMeasure_ge_le k hk hε₀ (t := α / 16) q x).trans_eq
      (by congr 3; ring))

omit [Nonempty ι] in
private theorem preimage_append_none_not_good {qs : List (X → ℝ)} {x : ι → X} {α : ℝ}
    {pos : ℕ} {h : PMF X} (hrem : qs.drop pos = []) :
    (· ++ [none]) ⁻¹' {hist | ¬ PMWTraceGood qs x α ⟨pos, h⟩ hist.reverse} =
      {hist | ¬ PMWTraceGood qs x α ⟨qs.length, h⟩ hist.reverse} := by
  ext hist
  have hg0 : PMWRoundGood qs x α ⟨pos, h⟩ none := fun q hq => by rw [hrem] at hq; cases hq
  simp [PMWTraceGood, pmwStep, hg0]

omit [Nonempty ι] in
private theorem preimage_append_some_zero_not_good {qs : List (X → ℝ)} {x : ι → X} {α a : ℝ}
    {pos : ℕ} {h : PMF X} (hpos : pos < qs.length)
    (hgap : α / 4 ≤ |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]|)
    (ha : |a - queryAvg qs[pos] x| < α / 8) :
    (· ++ [some (0, a)]) ⁻¹' {hist | ¬ PMWTraceGood qs x α ⟨pos, h⟩ hist.reverse} =
      {hist | ¬ PMWTraceGood qs x α
        ⟨pos + 1,
          mwUpdate h qs[pos] (α / 8) (if Probability.PMF.expect h qs[pos] < a then 1 else -1)⟩
        hist.reverse} := by
  have hcons : qs.drop pos = qs[pos] :: qs.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  have hget0 : (qs.drop pos)[0]? = some qs[pos] := by rw [hcons]; rfl
  have hg0 : PMWRoundGood qs x α ⟨pos, h⟩ (some (0, a)) :=
    ⟨by rw [hcons, List.length_cons]; exact Nat.succ_pos _,
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      by simpa only [hcons, List.getElem_cons_zero] using hgap,
      by simpa only [hcons, List.getElem_cons_zero] using ha⟩
  ext hist
  simp [PMWTraceGood, pmwStep, hget0, hg0]

/-- Shared bind-step union-bound accounting: a noise draw failing `G` with probability at most `p`
followed by a continuation failing `E` with probability at most `c · p` fails `E` with probability
at most `(1 + c) · p`. -/
private theorem toOuterMeasure_bind_tail_step {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (G : Set α) (E : Set β) {p : ℝ≥0∞} (c : ℕ) {c' : ℕ} (hc : 1 + c = c')
    (htail : μ.toOuterMeasure Gᶜ ≤ p)
    (hgood : ∀ a ∈ μ.support, a ∈ G → (f a).toOuterMeasure E ≤ (c : ℝ≥0∞) * p) :
    (μ.bind f).toOuterMeasure E ≤ (c' : ℝ≥0∞) * p :=
  (Probability.PMF.toOuterMeasure_bind_failure_le μ f G E ((c : ℝ≥0∞) * p) hgood).trans
    ((add_le_add htail le_rfl).trans_eq (by
      rw [← hc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]))

/-- Inner-loop induction for the `3 · |rem|` accuracy-affecting noise-draw bound: for a fixed
threshold draw `|r| ≤ n · α / 8`, `pmwInnerRun` fails `PMWTraceGood` with probability at most
`(3 · |rem| - 1) · p`. -/
private theorem pmwInner_not_good_le (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (x : ι → X) (hα : 0 < α)
    (hk_grid : 1 / ((k : ℝ) * Fintype.card ι) < α / 16) (T : ℕ)
    (houter : ∀ pos' h',
      (pmwTranscriptFrom α ε₀ hε₀ k hk qs ⟨pos', h'⟩ T x).toOuterMeasure
        {hist | ¬ PMWTraceGood qs x α ⟨pos', h'⟩ hist.reverse} ≤
      (3 * (qs.drop pos').length : ℕ) *
        ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * α / 16))))
    (h : PMF X) {r : ℤ} (hr : |(r : ℝ)| ≤ (Fintype.card ι : ℝ) * (α / 8)) :
    ∀ pos : ℕ,
      (pmwInnerRun α ε₀ hε₀ k hk qs
          ((Fintype.card ι : ℝ) * (α / 2) + r) ⟨pos, h⟩ T x).toOuterMeasure
        {hist | ¬ PMWTraceGood qs x α ⟨pos, h⟩ hist.reverse} ≤
      ((3 * (qs.drop pos).length - 1 : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  intro pos
  induction hlen : (qs.drop pos).length generalizing pos with
  | zero =>
    have hrem := List.eq_nil_of_length_eq_zero hlen
    rw [pmwInnerRun_of_drop_nil _ _ _ _ _ _ _ _ _ _ hrem, PMF.toOuterMeasure_map_apply,
      preimage_append_none_not_good hrem]
    simpa [List.drop_length] using houter qs.length h
  | succ m ih =>
    have hpos : pos < qs.length := by rw [List.length_drop] at hlen; omega
    have hm_len : (qs.drop (pos + 1)).length = m := by rw [List.length_drop] at hlen ⊢; omega
    rw [pmwInnerRun_of_drop_cons _ _ _ _ _ _ _ _ _ _ _ hpos]
    refine toOuterMeasure_bind_tail_step _ _ {v : ℤ | |(v : ℝ)| ≤ (Fintype.card ι : ℝ) * (α / 8)}
      _ (3 * m + 1) (by omega)
      (by simpa only [Set.compl_ofPred, not_le] using pmwNoise_tail_le (ι := ι) α ε₀ hα hε₀)
      fun v _ hv => ?_
    have hr_abs := abs_le.mp hr
    have hv_abs := abs_le.mp (show |(v : ℝ)| ≤ (Fintype.card ι : ℝ) * (α / 8) from hv)
    split_ifs with hge
    · have hgap : α / 4 ≤ |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]| :=
        le_of_mul_le_mul_left (by linarith) hn
      refine toOuterMeasure_bind_tail_step _ _ {a : ℝ | |a - queryAvg qs[pos] x| < α / 8}
        _ (3 * m) (by omega)
        (by simpa only [Set.compl_ofPred, not_lt] using
          pmwGrid_tail_le α ε₀ hε₀ k hk hk_grid qs[pos] x)
        fun a _ ha => ?_
      rw [PMF.toOuterMeasure_map_apply, preimage_append_some_zero_not_good hpos hgap ha]
      simpa only [hm_len] using houter (pos + 1) _
    · have hsmall : |queryAvg qs[pos] x - Probability.PMF.expect h qs[pos]| ≤ 3 * α / 4 :=
        le_of_mul_le_mul_left (by linarith) hn
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : shiftFirstRound ⁻¹' {hist | ¬ PMWTraceGood qs x α ⟨pos, h⟩ hist.reverse} ⊆
          {hist | ¬ PMWTraceGood qs x α ⟨pos + 1, h⟩ hist.reverse} :=
        fun _ hbad hg => hbad (pmwTraceGood_shiftFirstRound hpos hsmall hg)
      exact (MeasureTheory.measure_mono hsub).trans ((ih (pos + 1) hm_len).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le))

/-- Union bound with factor `3 · |qs.drop pos|` on the probability that `pmwTranscriptFrom`
violates `PMWTraceGood` (counting accuracy-affecting noise draws, with zero dependence on `T`,
rather than total draws of the modeled computation when `qs.drop pos = []`). -/
private theorem pmwTranscriptFrom_not_good_le (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (x : ι → X) (hα : 0 < α)
    (hk_grid : 1 / ((k : ℝ) * Fintype.card ι) < α / 16) (T : ℕ) :
    ∀ pos h,
      (pmwTranscriptFrom α ε₀ hε₀ k hk qs ⟨pos, h⟩ T x).toOuterMeasure
        {hist | ¬ PMWTraceGood qs x α ⟨pos, h⟩ hist.reverse} ≤
      (3 * (qs.drop pos).length : ℕ) *
        ENNReal.ofReal (2 * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) := by
  induction T with
  | zero => intro pos h; simp [pmwTranscriptFrom, adaptiveComposition_zero, PMWTraceGood]
  | succ T ih =>
    intro pos h
    rw [pmwTranscriptFrom_succ_eq_bind]
    rcases Nat.eq_zero_or_pos (qs.drop pos).length with hlen0 | hlen_pos
    · have hrem : qs.drop pos = [] := List.eq_nil_of_length_eq_zero hlen0
      simp_rw [pmwInnerRun_of_drop_nil (st := ⟨pos, h⟩) _ _ _ _ _ _ _ _ _ hrem]
      rw [PMF.bind_const, PMF.toOuterMeasure_map_apply, preimage_append_none_not_good hrem,
        hlen0, Nat.mul_zero, Nat.cast_zero, zero_mul]
      simpa only [List.drop_length, List.length_nil, Nat.mul_zero, Nat.cast_zero, zero_mul] using
        ih qs.length h
    · exact toOuterMeasure_bind_tail_step _ _ {r : ℤ | |(r : ℝ)| ≤ (Fintype.card ι : ℝ) * (α / 8)}
        _ (3 * (qs.drop pos).length - 1) (by omega)
        (by simpa only [Set.compl_ofPred, not_le] using pmwNoise_tail_le (ι := ι) α ε₀ hα hε₀)
        fun r _ hr => pmwInner_not_good_le α ε₀ hε₀ k hk qs x hα hk_grid T ih h hr pos

/-- Union bound with factor `3 · |qs|` on the probability that `pmwTranscript` violates
`PMWTraceGood` (counting accuracy-affecting noise draws, with zero dependence on `T`; this does
not bound total draws of the modeled computation — e.g. on empty `qs` with `T = 1`,
`aboveThreshold` still binds a threshold draw before returning `none` with certainty, giving
accuracy failure bound `0`). -/
theorem pmwTranscript_not_good_le [Nonempty X] {α ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ)
    (hk : 0 < k) (hk_grid : 1 / ((k : ℝ) * Fintype.card ι) < α / 16)
    (qs : List (X → ℝ)) (T : ℕ) (x : ι → X) :
    (pmwTranscript α ε₀ hε₀ k hk qs T x).toOuterMeasure
        {hist | ¬ PMWTraceGood qs x α ⟨0, Probability.PMF.uniformOfFintype X⟩ hist.reverse} ≤
      ENNReal.ofReal (6 * qs.length * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) := by
  have hα : 0 < α := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) * Fintype.card ι) by positivity]
  refine (pmwTranscriptFrom_not_good_le α ε₀ hε₀ k hk qs x hα hk_grid T 0
    (Probability.PMF.uniformOfFintype X)).trans_eq ?_
  rw [List.drop_zero, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

/-- **Utility of `pmwMechanism`** ([Vadhan2016, §4.2, p. 31]): when `T` satisfies Claim 4.4's
budget `log |X| < T · (15 / 512 · α²)` and the discretization grid satisfies
`1 / (k · n) < α / 16`, every query in `qs` is answered within `3 · α / 4` except with
probability at most `6 · qs.length · exp (-ε₀ · n · α / 16)`. -/
theorem pmwMechanism_accuracy [Nonempty X] {α ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ)
    (hk : 0 < k) (hk_grid : 1 / ((k : ℝ) * Fintype.card ι) < α / 16)
    {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hT : Real.log (Fintype.card X) < (T : ℝ) * (15 / 512 * α ^ 2)) (x : ι → X) :
    (pmwMechanism α ε₀ hε₀ k hk qs T x).toOuterMeasure
        {a | ¬ ∃ hlen : a.length = qs.length,
          ∀ i (hi : i < qs.length),
            |a[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤ 3 * α / 4} ≤
      ENNReal.ofReal (6 * qs.length * Real.exp (-(ε₀ * Fintype.card ι * α / 16))) := by
  rw [pmwMechanism, PMF.toOuterMeasure_map_apply]
  set bad : Set (List (Option (ℕ × ℝ))) :=
    (pmwAnswers qs (α / 8)) ⁻¹'
      {a | ¬ ∃ hlen : a.length = qs.length,
        ∀ i (hi : i < qs.length), |a[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤ 3 * α / 4}
  have hsub : bad ∩ (pmwTranscript α ε₀ hε₀ k hk qs T x).support ⊆
      {hist | ¬ PMWTraceGood qs x α ⟨0, Probability.PMF.uniformOfFintype X⟩ hist.reverse} := by
    rintro hist ⟨hbad, hsupp⟩ hgood
    apply hbad
    have hlen : hist.reverse.length = T := by
      rw [List.length_reverse]
      exact length_of_mem_support_adaptiveComposition _ T x hsupp
    have hnone : none ∈ hist.reverse :=
      pmwTraceGood_exhausts hqs x hgood (by rwa [hlen])
    refine ⟨pmwAnswers_length qs (α / 8) hist, fun i hi => ?_⟩
    simpa only [pmwAnswers, List.drop_zero] using
      pmwReplayList_accurate hgood hnone i (by simpa only [List.drop_zero] using hi)
  have hinter :
      (pmwTranscript α ε₀ hε₀ k hk qs T x).toOuterMeasure bad =
      (pmwTranscript α ε₀ hε₀ k hk qs T x).toOuterMeasure
        (bad ∩ (pmwTranscript α ε₀ hε₀ k hk qs T x).support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun hist => ?_
    by_cases hsupp : hist ∈ (pmwTranscript α ε₀ hε₀ k hk qs T x).support
    · by_cases hm : hist ∈ bad <;> simp [hm, hsupp]
    · have h0 : pmwTranscript α ε₀ hε₀ k hk qs T x hist = 0 := by
        simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  rw [hinter]
  exact (MeasureTheory.measure_mono hsub).trans
    (pmwTranscript_not_good_le hε₀ k hk hk_grid qs T x)

end Accuracy

section Online

variable {ι X : Type*} [Fintype ι] [Fintype X]

private theorem pmwReplayList_shiftFirstRound (qs : List (X → ℝ)) (η : ℝ) (pos : ℕ) (h : PMF X)
    (hpos : pos < qs.length) (hist : List (Option (ℕ × ℝ))) :
    pmwReplayList qs η ⟨pos, h⟩ (shiftFirstRound hist).reverse =
      Probability.PMF.expect h qs[pos] :: pmwReplayList qs η ⟨pos + 1, h⟩ hist.reverse := by
  have hcons : qs.drop pos = qs[pos] :: qs.drop (pos + 1) := List.drop_eq_getElem_cons hpos
  unfold shiftFirstRound
  cases hrev : hist.reverse with
  | nil =>
    simp only [List.reverse_nil, pmwReplayList]
    rw [hcons, List.map_cons]
  | cons o rest =>
    simp only [List.reverse_reverse]
    cases o with
    | none =>
      simp only [Option.map_none, pmwReplayList]
      rw [hcons, List.map_cons]
    | some p =>
      rcases p with ⟨j, a⟩
      have hget_s : (qs.drop pos)[j + 1]? = (qs.drop (pos + 1))[j]? := by
        rw [hcons, List.getElem?_cons_succ]
      simp only [Option.map_some, Prod.map, id_eq, pmwReplayList, hget_s]
      cases hget : (qs.drop (pos + 1))[j]? with
      | none => rw [hcons, List.map_cons]
      | some q' =>
        simp only [hcons, List.take_succ_cons, List.map_cons, List.cons_append]
        have hpos_eq : pos + (j + 1) + 1 = pos + 1 + j + 1 := by omega
        rw [hpos_eq]

private theorem pmwInner_map_take (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (r : ℕ) (x : ι → X) (T : ℕ)
    (houter : ∀ st : PMWState X,
      (pmwTranscriptFrom α ε₀ hε₀ k hk qs st T x).map
          (fun hist => (pmwReplayList qs (α / 8) st hist.reverse).take (r - st.pos)) =
        (pmwTranscriptFrom α ε₀ hε₀ k hk (qs.take r) st T x).map
          (fun hist => pmwReplayList (qs.take r) (α / 8) st hist.reverse))
    (h : PMF X) (thresh : ℝ) :
    ∀ (d pos : ℕ), r - pos = d →
      (pmwInnerRun α ε₀ hε₀ k hk qs thresh ⟨pos, h⟩ T x).map
          (fun hist => (pmwReplayList qs (α / 8) ⟨pos, h⟩ hist.reverse).take d) =
        (pmwInnerRun α ε₀ hε₀ k hk (qs.take r) thresh ⟨pos, h⟩ T x).map
          (fun hist => pmwReplayList (qs.take r) (α / 8) ⟨pos, h⟩ hist.reverse) := by
  have hcons_eq : ∀ {μ₁ μ₂ : PMF (List (Option (ℕ × ℝ)))}
      {f₁ f₂ : List (Option (ℕ × ℝ)) → List (Option (ℕ × ℝ))}
      {g₁ g₂ k₁ k₂ : List (Option (ℕ × ℝ)) → List ℝ} (c : ℝ),
      μ₁.map k₁ = μ₂.map k₂ → (∀ z, g₁ (f₁ z) = c :: k₁ z) → (∀ z, g₂ (f₂ z) = c :: k₂ z) →
      (μ₁.map f₁).map g₁ = (μ₂.map f₂).map g₂ := by
    intro μ₁ μ₂ f₁ f₂ g₁ g₂ k₁ k₂ c hμ h₁ h₂
    rw [PMF.map_comp, PMF.map_comp, show g₁ ∘ f₁ = (c :: ·) ∘ k₁ from funext h₁,
      show g₂ ∘ f₂ = (c :: ·) ∘ k₂ from funext h₂, ← PMF.map_comp, ← PMF.map_comp, hμ]
  have hnil : ∀ d pos, (d = 0 ∨ qs.length ≤ pos) → min r qs.length ≤ pos →
      (pmwInnerRun α ε₀ hε₀ k hk qs thresh ⟨pos, h⟩ T x).map
          (fun hist => (pmwReplayList qs (α / 8) ⟨pos, h⟩ hist.reverse).take d) =
        (pmwInnerRun α ε₀ hε₀ k hk (qs.take r) thresh ⟨pos, h⟩ T x).map
          (fun hist => pmwReplayList (qs.take r) (α / 8) ⟨pos, h⟩ hist.reverse) := by
    intro d pos _ _
    simp_rw [fun hist : List (Option (ℕ × ℝ)) => List.eq_nil_of_length_eq_zero (by
      rw [List.length_take, pmwReplayList_length, List.length_drop]; dsimp only; omega :
        ((pmwReplayList qs (α / 8) ⟨pos, h⟩ hist.reverse).take d).length = 0),
      fun hist : List (Option (ℕ × ℝ)) => List.eq_nil_of_length_eq_zero (by
        rw [pmwReplayList_length, List.length_drop, List.length_take]; dsimp only; omega :
          (pmwReplayList (qs.take r) (α / 8) ⟨pos, h⟩ hist.reverse).length = 0)]
    exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  intro d
  induction d with
  | zero => intro pos hd; exact hnil 0 pos (Or.inl rfl) (by omega)
  | succ d ih =>
    intro pos hd
    by_cases hpos : pos < qs.length
    · have hpos_r : pos < (qs.take r).length := by rw [List.length_take]; omega
      have hq_eq : (qs.take r)[pos]'hpos_r = qs[pos]'hpos := List.getElem_take
      rw [pmwInnerRun_of_drop_cons _ _ _ _ _ _ _ _ _ _ _ hpos,
        pmwInnerRun_of_drop_cons _ _ _ _ _ _ _ _ _ _ _ hpos_r, PMF.map_bind, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
      simp only [hq_eq]
      split_ifs with hge
      · rw [PMF.map_bind, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
        set h' :=
          mwUpdate h qs[pos] (α / 8) (if Probability.PMF.expect h qs[pos] < a then 1 else -1)
        have hget1 : (qs.drop pos)[0]? = some qs[pos] := by rw [List.drop_eq_getElem_cons hpos]; rfl
        have hget2 : ((qs.take r).drop pos)[0]? = some qs[pos] := by
          rw [List.drop_eq_getElem_cons hpos_r, hq_eq]; rfl
        have hstep := houter ⟨pos + 1, h'⟩
        rw [show r - (pos + 1) = d by omega] at hstep
        exact hcons_eq a hstep (fun _ => by simp [pmwReplayList, hget1, h'])
          (fun _ => by simp [pmwReplayList, hget2, h'])
      · exact hcons_eq (Probability.PMF.expect h qs[pos]) (ih (pos + 1) (by omega))
          (fun _ => by
            rw [pmwReplayList_shiftFirstRound qs (α / 8) pos h hpos, List.take_succ_cons])
          (fun _ => by
            rw [pmwReplayList_shiftFirstRound (qs.take r) (α / 8) pos h hpos_r, hq_eq])
    · exact hnil (d + 1) pos (Or.inr (by omega)) (by omega)

private theorem pmwTranscriptFrom_map_replay_take (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (r : ℕ) (x : ι → X) (T : ℕ) :
    ∀ st : PMWState X,
      (pmwTranscriptFrom α ε₀ hε₀ k hk qs st T x).map
          (fun hist => (pmwReplayList qs (α / 8) st hist.reverse).take (r - st.pos)) =
        (pmwTranscriptFrom α ε₀ hε₀ k hk (qs.take r) st T x).map
          (fun hist => pmwReplayList (qs.take r) (α / 8) st hist.reverse) := by
  induction T with
  | zero =>
    intro st
    simp only [pmwTranscriptFrom, adaptiveComposition_zero, PMF.pure_map, List.reverse_nil,
      pmwReplayList, List.map_take, List.drop_take]
  | succ T ih =>
    intro ⟨pos, h⟩
    rw [pmwTranscriptFrom_succ_eq_bind, pmwTranscriptFrom_succ_eq_bind, PMF.map_bind, PMF.map_bind]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun r_thr _ =>
      pmwInner_map_take α ε₀ hε₀ k hk qs r x T ih h _ (r - pos) pos rfl

/-- **Online prefix-causality of `pmwMechanism`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]):
for every `r : ℕ`, taking the first `r` answers from `pmwMechanism` on `qs` has the exact same
output distribution as running `pmwMechanism` on the prefix `qs.take r`. -/
theorem pmwMechanism_map_take [Nonempty X] (α ε₀ : ℝ) (hε₀ : 0 < ε₀) (k : ℕ) (hk : 0 < k)
    (qs : List (X → ℝ)) (T r : ℕ) (x : ι → X) :
    (pmwMechanism α ε₀ hε₀ k hk qs T x).map (List.take r) =
      pmwMechanism α ε₀ hε₀ k hk (qs.take r) T x := by
  have htr (l : List (X → ℝ)) :
      pmwTranscript α ε₀ hε₀ k hk l T x =
        pmwTranscriptFrom α ε₀ hε₀ k hk l ⟨0, Probability.PMF.uniformOfFintype X⟩ T x := rfl
  rw [pmwMechanism_eq_map, pmwMechanism_eq_map, htr, htr, PMF.map_comp]
  exact pmwTranscriptFrom_map_replay_take α ε₀ hε₀ k hk qs r x T
    ⟨0, Probability.PMF.uniformOfFintype X⟩

end Online

section Theorem4_3

variable {ι X : Type*}

/-- Non-asymptotic accuracy bound of `pmwTuned` for universe size `cardX`, query budget `m`,
dataset size `n`, privacy parameters `(ε, δ)`, and failure probability `β`:
`34 · √(√(log cardX · (log (1 / δ) + ε / 8)) · log (6 m / β) / (ε n))`. -/
@[expose] noncomputable def pmwError (cardX m n : ℕ) (ε δ β : ℝ) : ℝ :=
  34 * Real.sqrt
    (Real.sqrt (Real.log cardX * (Real.log (1 / δ) + ε / 8)) * Real.log (6 * m / β) / (ε * n))

/-- In the standard regime `ε ≤ 8 · log (1 / δ)` (which includes every `ε ≤ 1, δ ≤ 1 / 2`),
`pmwError` simplifies to `41 · √(√(log |X| · log (1 / δ)) · log (6 m / β) / (ε n))`, matching
the rate of [Vadhan2016, §4.2, Theorem 4.3, p. 29]. -/
theorem pmwError_le_standard (cardX m n : ℕ) {ε δ β : ℝ} (hε : 0 < ε)
    (hreg : ε ≤ 8 * Real.log (1 / δ)) :
    pmwError cardX m n ε δ β ≤
      41 * Real.sqrt
        (Real.sqrt (Real.log cardX * Real.log (1 / δ)) * Real.log (6 * m / β) / (ε * n)) := by
  unfold pmwError
  have hlogX : 0 ≤ Real.log cardX := Real.log_natCast_nonneg cardX
  have hlogδ : 0 ≤ Real.log (1 / δ) := by linarith
  rcases le_or_gt (Real.log (6 * (m : ℝ) / β)) 0 with hlogm | hlogm
  · have h1 : Real.sqrt (Real.log cardX * (Real.log (1 / δ) + ε / 8)) * Real.log (6 * m / β) /
        (ε * n) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hlogm) (by positivity)
    rw [Real.sqrt_eq_zero_of_nonpos h1, mul_zero]
    positivity
  · have hA : Real.sqrt (Real.log cardX * (Real.log (1 / δ) + ε / 8)) ≤
        Real.sqrt 2 * Real.sqrt (Real.log cardX * Real.log (1 / δ)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hB : Real.sqrt
        (Real.sqrt (Real.log cardX * (Real.log (1 / δ) + ε / 8)) * Real.log (6 * m / β) /
          (ε * n)) ≤
        Real.sqrt (Real.sqrt 2) * Real.sqrt
          (Real.sqrt (Real.log cardX * Real.log (1 / δ)) * Real.log (6 * m / β) / (ε * n)) := by
      rw [← Real.sqrt_mul (Real.sqrt_nonneg 2)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_div_assoc', ← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hlogm.le) (by positivity)
    have hconst : (34 : ℝ) * Real.sqrt (Real.sqrt 2) ≤ 41 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    calc 34 * Real.sqrt
            (Real.sqrt (Real.log cardX * (Real.log (1 / δ) + ε / 8)) * Real.log (6 * m / β) /
              (ε * n))
        ≤ 34 * (Real.sqrt (Real.sqrt 2) * Real.sqrt
            (Real.sqrt (Real.log cardX * Real.log (1 / δ)) * Real.log (6 * m / β) / (ε * n))) :=
          mul_le_mul_of_nonneg_left hB (by norm_num)
      _ = (34 * Real.sqrt (Real.sqrt 2)) * Real.sqrt
            (Real.sqrt (Real.log cardX * Real.log (1 / δ)) * Real.log (6 * m / β) / (ε * n)) := by
          ring
      _ ≤ 41 * Real.sqrt
            (Real.sqrt (Real.log cardX * Real.log (1 / δ)) * Real.log (6 * m / β) / (ε * n)) :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-- Tuned outer-round budget `T = ⌊35 · log |X| / α²⌋ + 1`. -/
@[expose] noncomputable def pmwBudget (cardX : ℕ) (α : ℝ) : ℕ :=
  ⌊35 * Real.log cardX / α ^ 2⌋₊ + 1

/-- `pmwBudget` is always positive. -/
theorem pmwBudget_pos (cardX : ℕ) (α : ℝ) : 0 < pmwBudget cardX α := Nat.succ_pos _

/-- `pmwBudget` strictly exceeds Claim 4.4's exhaustion threshold `log |X| / (15 / 512 · α²)`
whenever `0 < α`. -/
theorem pmwBudget_gt {cardX : ℕ} {α : ℝ} (hα : 0 < α) :
    Real.log cardX < (pmwBudget cardX α : ℝ) * (15 / 512 * α ^ 2) := by
  have hlogX : 0 ≤ Real.log cardX := Real.log_natCast_nonneg cardX
  have hlt : 35 * Real.log cardX / α ^ 2 < (pmwBudget cardX α : ℝ) := by
    simpa only [pmwBudget, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (35 * Real.log cardX / α ^ 2)
  have hmul := mul_lt_mul_of_pos_right hlt (show 0 < 15 / 512 * α ^ 2 by positivity)
  rw [show 35 * Real.log cardX / α ^ 2 * (15 / 512 * α ^ 2) =
    525 / 512 * Real.log cardX by field_simp; ring] at hmul
  linarith

/-- Tuned grid factor `k = ⌊16 / (α · n)⌋ + 1` ensuring `1 / (k · n) < α / 16`. -/
@[expose] noncomputable def pmwGrid (n : ℕ) (α : ℝ) : ℕ :=
  ⌊16 / (α * n)⌋₊ + 1

/-- `pmwGrid` is always positive. -/
theorem pmwGrid_pos (n : ℕ) (α : ℝ) : 0 < pmwGrid n α := Nat.succ_pos _

/-- `pmwGrid` achieves discretization error `1 / (k · n) < α / 16` whenever `0 < n` and `0 < α`. -/
theorem pmwGrid_inv_lt {n : ℕ} {α : ℝ} (hn : 0 < n) (hα : 0 < α) :
    1 / ((pmwGrid n α : ℝ) * n) < α / 16 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < pmwGrid n α := Nat.cast_pos.mpr (pmwGrid_pos _ _)
  have hlt : 16 / (α * n) < (pmwGrid n α : ℝ) := by
    simpa only [pmwGrid, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (16 / (α * n))
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  rw [div_lt_iff₀ (by positivity)] at hlt
  nlinarith

/-- Tuned per-round privacy parameter `ε₀ = ε / (8 · √(2 T · (log (1 / δ) + ε / 8)))`, calibrated
so `T` adaptive rounds of `(4 ε₀, 0)`-DP satisfy `(ε, δ)`-DP for every `ε > 0`, `0 < δ ≤ 1`,
`T ≥ 1`. -/
@[expose] noncomputable def pmwPerRoundEps (T : ℕ) (ε δ : ℝ) : ℝ :=
  ε / (8 * Real.sqrt (2 * T * (Real.log (1 / δ) + ε / 8)))

/-- `pmwPerRoundEps` is positive whenever `0 < T`, `0 < ε`, and `0 < δ ≤ 1`. -/
theorem pmwPerRoundEps_pos {T : ℕ} (hT : 0 < T) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : 0 < pmwPerRoundEps T ε δ := by
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  unfold pmwPerRoundEps
  positivity

private theorem pmwPerRoundEps_total_le {T : ℕ} (hT : 0 < T) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    Real.sqrt (2 * T * Real.log (1 / δ)) * (4 * pmwPerRoundEps T ε δ) +
      T * (4 * pmwPerRoundEps T ε δ) * Real.tanh (2 * pmwPerRoundEps T ε δ) ≤ ε := by
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hε₀ : 0 < pmwPerRoundEps T ε δ := pmwPerRoundEps_pos hT hε hδ hδ1
  set A : ℝ := Real.sqrt (2 * T * (Real.log (1 / δ) + ε / 8))
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAsq : A ^ 2 = 2 * T * (Real.log (1 / δ) + ε / 8) := Real.sq_sqrt (by positivity)
  have hterm1 : Real.sqrt (2 * T * Real.log (1 / δ)) * (4 * pmwPerRoundEps T ε δ) ≤ ε / 2 := by
    have hleA : Real.sqrt (2 * T * Real.log (1 / δ)) ≤ A := Real.sqrt_le_sqrt (by nlinarith)
    calc Real.sqrt (2 * T * Real.log (1 / δ)) * (4 * pmwPerRoundEps T ε δ)
        ≤ A * (4 * (ε / (8 * A))) := mul_le_mul_of_nonneg_right hleA (by positivity)
      _ = ε / 2 := by field_simp; ring
  have hterm2 : T * (4 * pmwPerRoundEps T ε δ) * Real.tanh (2 * pmwPerRoundEps T ε δ) ≤ ε / 2 := by
    have htanh : Real.tanh (2 * pmwPerRoundEps T ε δ) ≤ 2 * pmwPerRoundEps T ε δ :=
      ForMathlib.Real.tanh_le_self (by positivity)
    calc T * (4 * pmwPerRoundEps T ε δ) * Real.tanh (2 * pmwPerRoundEps T ε δ)
        ≤ T * (4 * pmwPerRoundEps T ε δ) * (2 * pmwPerRoundEps T ε δ) :=
          mul_le_mul_of_nonneg_left htanh (by positivity)
      _ = T * ε ^ 2 / (8 * A ^ 2) := by simp only [pmwPerRoundEps, A]; field_simp; ring
      _ = ε ^ 2 / (16 * Real.log (1 / δ) + 2 * ε) := by rw [hAsq]; field_simp; ring
      _ ≤ ε ^ 2 / (2 * ε) :=
          div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)
      _ = ε / 2 := by field_simp
  linarith

private theorem pmwError_pos {cardX M n : ℕ} {ε δ β : ℝ}
    (hX : 2 ≤ cardX) (hM : 0 < M) (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) : 0 < pmwError cardX M n ε δ β := by
  have : 0 < Real.log cardX := Real.log_pos (by exact_mod_cast hX)
  have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  have : 0 < Real.log (6 * (M : ℝ) / β) := Real.log_pos ((one_lt_div hβ).mpr
    (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]))
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold pmwError
  positivity

/-- Calibration inequality showing that the tuned per-round privacy parameter `pmwPerRoundEps`
satisfies `log (6 M / β) ≤ ε₀ · n · α / 16` in the non-trivial regime `2 ≤ |X|`, `0 < α < 1`. -/
private theorem log_le_pmwPerRoundEps_mul {cardX M n : ℕ} {ε δ β : ℝ}
    (hX : 2 ≤ cardX) (hM : 0 < M) (hn : 0 < n) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hα1 : pmwError cardX M n ε δ β < 1) :
    Real.log (6 * (M : ℝ) / β) ≤
      pmwPerRoundEps (pmwBudget cardX (pmwError cardX M n ε δ β)) ε δ *
        n * pmwError cardX M n ε δ β / 16 := by
  set α := pmwError cardX M n ε δ β
  set T := pmwBudget cardX α
  set B : ℝ := Real.log (1 / δ) + ε / 8
  have hlogX : 0 < Real.log cardX := Real.log_pos (by exact_mod_cast hX)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Real.log_nonneg ((one_le_div hδ).mpr hδ1))
    (by positivity)
  have hlogM : 0 < Real.log (6 * (M : ℝ) / β) := Real.log_pos ((one_lt_div hβ).mpr
    (by linarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := pmwError_pos hX hM hn hε hδ hδ1 hβ hβ1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log cardX :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by exact_mod_cast hX))
  have hT_le : (T : ℝ) ≤ 37 * Real.log cardX / α ^ 2 := by
    have hfl := Nat.floor_le (show 0 ≤ 35 * Real.log cardX / α ^ 2 by positivity)
    have h1le : (1 : ℝ) ≤ 2 * Real.log cardX / α ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg α])
    simp only [T, pmwBudget, Nat.cast_add, Nat.cast_one]
    linarith [show 35 * Real.log cardX / α ^ 2 + 2 * Real.log cardX / α ^ 2 =
      37 * Real.log cardX / α ^ 2 by ring]
  have hden : Real.sqrt (2 * (T : ℝ) * B) ≤ Real.sqrt 74 * Real.sqrt (Real.log cardX * B) / α := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq hα_pos.le, ← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt (by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le zero_le_two) hB.le
      linarith [show 2 * (37 * Real.log cardX / α ^ 2) * B =
        74 * (Real.log cardX * B) / α ^ 2 by ring])
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [pmwPerRoundEps, show ε / (8 * Real.sqrt (2 * (T : ℝ) * B)) * n * α / 16 =
    ε * n * α / (128 * Real.sqrt (2 * (T : ℝ) * B)) by ring, le_div_iff₀ (by positivity)]
  have hα_sq : α ^ 2 * (ε * n) =
      34 ^ 2 * (Real.sqrt (Real.log cardX * B) * Real.log (6 * (M : ℝ) / β)) := by
    rw [show α ^ 2 = 34 ^ 2 *
        (Real.sqrt (Real.log cardX * B) * Real.log (6 * (M : ℝ) / β) / (ε * n)) by
      simp only [α, pmwError, B, mul_pow, Real.sq_sqrt (by positivity :
        0 ≤ Real.sqrt (Real.log cardX * B) * Real.log (6 * (M : ℝ) / β) / (ε * n))]]
    field_simp
  calc Real.log (6 * (M : ℝ) / β) * (128 * Real.sqrt (2 * (T : ℝ) * B))
      ≤ (128 * Real.sqrt 74) *
          (Real.sqrt (Real.log cardX * B) * Real.log (6 * (M : ℝ) / β) / α) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (by norm_num)) hlogM.le).trans_eq
          (by ring)
    _ ≤ 34 ^ 2 * (Real.sqrt (Real.log cardX * B) * Real.log (6 * (M : ℝ) / β) / α) :=
        mul_le_mul_of_nonneg_right
          (le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num))
          (by positivity)
    _ = ε * n * α := by
        rw [← mul_div_assoc, div_eq_iff hα_pos.ne']
        linarith [show ε * n * α * α = α ^ 2 * (ε * n) by ring]

/-- **Tuned Private Multiplicative Weights mechanism** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]):
given query-count budget `M`, privacy parameters `ε > 0`, `0 < δ ≤ 1`, and target failure
probability `β`, runs `pmwMechanism` with tuned parameters `(α, ε₀, T, k)` in the non-trivial
regime `2 ≤ |X| ∧ 0 < α < 1`, and answers with the uniform hypothesis `PMF.uniformOfFintype X`
otherwise (where `|X| = 1` gives zero error and `α ≥ 1` makes any `[0, 1]` answer `α`-accurate). -/
noncomputable def pmwTuned [Fintype ι] [Fintype X] [Nonempty X]
    (M : ℕ) (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (qs : List (X → ℝ)) (x : ι → X) : PMF (List ℝ) :=
  let α := pmwError (Fintype.card X) M (Fintype.card ι) ε δ β
  if 2 ≤ Fintype.card X ∧ 0 < α ∧ α < 1 then
    let T := pmwBudget (Fintype.card X) α
    let k := pmwGrid (Fintype.card ι) α
    pmwMechanism α (pmwPerRoundEps T ε δ) (pmwPerRoundEps_pos (pmwBudget_pos _ _) hε hδ hδ1)
      k (pmwGrid_pos _ _) qs T x
  else
    PMF.pure (qs.map fun q => Probability.PMF.expect (Probability.PMF.uniformOfFintype X) q)

/-- Specification equation for `pmwTuned` in the non-trivial regime `2 ≤ |X| ∧ 0 < α < 1`. -/
theorem pmwTuned_eq_pmwMechanism [Fintype ι] [Fintype X] [Nonempty X]
    (M : ℕ) (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hreg : 2 ≤ Fintype.card X ∧
      0 < pmwError (Fintype.card X) M (Fintype.card ι) ε δ β ∧
      pmwError (Fintype.card X) M (Fintype.card ι) ε δ β < 1)
    (qs : List (X → ℝ)) (x : ι → X) :
    let α := pmwError (Fintype.card X) M (Fintype.card ι) ε δ β
    let T := pmwBudget (Fintype.card X) α
    let k := pmwGrid (Fintype.card ι) α
    pmwTuned M ε δ β hε hδ hδ1 qs x =
      pmwMechanism α (pmwPerRoundEps T ε δ) (pmwPerRoundEps_pos (pmwBudget_pos _ _) hε hδ hδ1)
        k (pmwGrid_pos _ _) qs T x := by
  rw [pmwTuned]; dsimp only; rw [ite_eq_left hreg]

/-- Specification equation for `pmwTuned` in the trivial/degenerate regime. -/
theorem pmwTuned_eq_pure [Fintype ι] [Fintype X] [Nonempty X]
    (M : ℕ) (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hreg : ¬ (2 ≤ Fintype.card X ∧
      0 < pmwError (Fintype.card X) M (Fintype.card ι) ε δ β ∧
      pmwError (Fintype.card X) M (Fintype.card ι) ε δ β < 1))
    (qs : List (X → ℝ)) (x : ι → X) :
    pmwTuned M ε δ β hε hδ hδ1 qs x =
      PMF.pure (qs.map fun q => Probability.PMF.expect (Probability.PMF.uniformOfFintype X) q) := by
  rw [pmwTuned]; dsimp only; rw [ite_eq_right hreg]

/-- **Privacy of `pmwTuned`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]): for every `ε > 0`,
`0 < δ ≤ 1`, `M : ℕ`, `β : ℝ`, and list `qs` of `[0, 1]`-valued queries (of any length),
`pmwTuned M ε δ β` is `(ε, δ)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_pmwTuned [Fintype ι] [Fintype X] [Nonempty X]
    (M : ℕ) {ε δ : ℝ} (β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiallyPrivate HammingAdjacent (pmwTuned (ι := ι) M ε δ β hε hδ hδ1 qs)
      ε (ENNReal.ofReal δ) := by
  by_cases hreg : 2 ≤ Fintype.card X ∧
      0 < pmwError (Fintype.card X) M (Fintype.card ι) ε δ β ∧
      pmwError (Fintype.card X) M (Fintype.card ι) ε δ β < 1
  · have hfn : pmwTuned (ι := ι) M ε δ β hε hδ hδ1 qs =
        pmwMechanism (pmwError (Fintype.card X) M (Fintype.card ι) ε δ β)
          (pmwPerRoundEps (pmwBudget (Fintype.card X)
            (pmwError (Fintype.card X) M (Fintype.card ι) ε δ β)) ε δ)
          (pmwPerRoundEps_pos (pmwBudget_pos _ _) hε hδ hδ1)
          (pmwGrid (Fintype.card ι) (pmwError (Fintype.card X) M (Fintype.card ι) ε δ β))
          (pmwGrid_pos _ _) qs
          (pmwBudget (Fintype.card X) (pmwError (Fintype.card X) M (Fintype.card ι) ε δ β)) :=
      funext fun x => pmwTuned_eq_pmwMechanism M ε δ β hε hδ hδ1 hreg qs x
    rw [hfn]
    exact (differentiallyPrivate_pmwMechanism _ _ hδ hδ1 _ (pmwGrid_pos _ _) hqs _).mono
      (pmwPerRoundEps_total_le (pmwBudget_pos _ _) hε hδ hδ1) le_rfl
  · intro x y _ S
    rw [pmwTuned_eq_pure M ε δ β hε hδ hδ1 hreg qs x,
      pmwTuned_eq_pure M ε δ β hε hδ hδ1 hreg qs y]
    exact le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le)))

/-- **Online prefix-causality of `pmwTuned`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]):
taking the first `r` answers of `pmwTuned` on `qs` has the exact same distribution as running
`pmwTuned` on `qs.take r`. -/
theorem pmwTuned_map_take [Fintype ι] [Fintype X] [Nonempty X]
    (M : ℕ) (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (qs : List (X → ℝ)) (r : ℕ) (x : ι → X) :
    (pmwTuned M ε δ β hε hδ hδ1 qs x).map (List.take r) =
      pmwTuned M ε δ β hε hδ hδ1 (qs.take r) x := by
  by_cases hreg : 2 ≤ Fintype.card X ∧
      0 < pmwError (Fintype.card X) M (Fintype.card ι) ε δ β ∧
      pmwError (Fintype.card X) M (Fintype.card ι) ε δ β < 1
  · rw [pmwTuned_eq_pmwMechanism M ε δ β hε hδ hδ1 hreg qs x,
      pmwTuned_eq_pmwMechanism M ε δ β hε hδ hδ1 hreg (qs.take r) x]
    exact pmwMechanism_map_take _ _ _ _ _ qs _ r x
  · rw [pmwTuned_eq_pure M ε δ β hε hδ hδ1 hreg qs x,
      pmwTuned_eq_pure M ε δ β hε hδ hδ1 hreg (qs.take r) x, PMF.pure_map, List.map_take]

/-- **Accuracy of `pmwTuned`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]): for every `ε > 0`,
`0 < δ ≤ 1`, `β > 0`, query list `qs` of `[0, 1]`-valued queries with `qs.length ≤ M`, and
dataset `x : ι → X`, `pmwTuned` answers all queries simultaneously within
`pmwError |X| M |ι| ε δ β` except with probability at most `β`. -/
theorem pmwTuned_accuracy [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    (M : ℕ) {ε δ β : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β)
    {qs : List (X → ℝ)} (hqs : ∀ q ∈ qs, ∀ w, q w ∈ Set.Icc (0 : ℝ) 1) (hM : qs.length ≤ M)
    (x : ι → X) :
    (pmwTuned M ε δ β hε hδ hδ1 qs x).toOuterMeasure
        {a | ¬ ∃ hlen : a.length = qs.length,
          ∀ i (hi : i < qs.length),
            |a[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤
              pmwError (Fintype.card X) M (Fintype.card ι) ε δ β} ≤
      ENNReal.ofReal β := by
  set α := pmwError (Fintype.card X) M (Fintype.card ι) ε δ β
  have hα0 : 0 ≤ α := by unfold α pmwError; positivity
  by_cases hβ1 : 1 ≤ β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1)
  push Not at hβ1
  by_cases hreg : 2 ≤ Fintype.card X ∧ 0 < α ∧ α < 1
  · obtain ⟨hX, hα_pos, hα1⟩ := hreg
    have hMpos : 0 < M := Nat.pos_of_ne_zero fun hM0 => by simp [α, pmwError, hM0] at hα_pos
    rw [pmwTuned_eq_pmwMechanism M ε δ β hε hδ hδ1 ⟨hX, hα_pos, hα1⟩ qs x]
    set T := pmwBudget (Fintype.card X) α
    refine (MeasureTheory.measure_mono (t := {a : List ℝ | ¬ ∃ hlen : a.length = qs.length,
        ∀ i (hi : i < qs.length), |a[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤ 3 * α / 4})
      fun _ ha ⟨hlen, hg⟩ => ha ⟨hlen, fun i hi => (hg i hi).trans (by linarith)⟩).trans
      ((pmwMechanism_accuracy (pmwPerRoundEps_pos (Nat.succ_pos _) hε hδ hδ1)
        (pmwGrid (Fintype.card ι) α) (Nat.succ_pos _) (pmwGrid_inv_lt Fintype.card_pos hα_pos)
        hqs (pmwBudget_gt hα_pos) x).trans (ENNReal.ofReal_le_ofReal ?_))
    have hexp_ge := log_le_pmwPerRoundEps_mul hX hMpos Fintype.card_pos hε hδ hδ1 hβ hβ1 hα1
    calc 6 * (qs.length : ℝ) * Real.exp (-(pmwPerRoundEps T ε δ * Fintype.card ι * α / 16))
        ≤ 6 * (M : ℝ) * Real.exp (-Real.log (6 * (M : ℝ) / β)) := by gcongr
      _ = β := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  · rw [pmwTuned_eq_pure M ε δ β hε hδ hδ1 hreg qs x, PMF.toOuterMeasure_pure_apply]
    set out := qs.map fun q => Probability.PMF.expect (Probability.PMF.uniformOfFintype X) q
    have hgood : ∃ hlen : out.length = qs.length,
        ∀ i (hi : i < qs.length), |out[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤ α := by
      refine ⟨List.length_map _, fun i hi => ?_⟩
      by_cases hX : 2 ≤ Fintype.card X
      · have hMpos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hM
        have hα1 : 1 ≤ α := not_lt.mp fun hlt =>
          hreg ⟨hX, pmwError_pos hX hMpos Fintype.card_pos hε hδ hδ1 hβ hβ1, hlt⟩
        have hqi := hqs _ (List.getElem_mem hi)
        have h1_lo := Probability.PMF.sum_toReal_mul_nonneg (Probability.PMF.uniformOfFintype X)
          fun w _ => (hqi w).1
        have h1_hi := Probability.PMF.sum_toReal_mul_le_of_support
          (Probability.PMF.uniformOfFintype X) fun w _ => (hqi w).2
        have h2 := queryAvg_mem_Icc hqi x
        rw [List.getElem_map, Probability.PMF.expect]
        exact (abs_le.mpr ⟨by linarith [h1_lo, h2.2], by linarith [h1_hi, h2.1]⟩).trans hα1
      · have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hpmf : Probability.PMF.uniformOfFintype X = empiricalDist x := PMF.ext fun w => by
          simpa [tsum_fintype, Fintype.sum_subsingleton _ w] using
            (Probability.PMF.uniformOfFintype X).tsum_coe.trans (empiricalDist x).tsum_coe.symm
        rw [List.getElem_map, congrArg (fun p => Probability.PMF.expect p qs[i]) hpmf,
          expect_empiricalDist, sub_self, abs_zero]
        exact hα0
    rw [ite_eq_right (fun hm => hm hgood)]
    exact zero_le

/-- **PMW mechanism for a finite query family `q : Q → X → ℝ`** ([Vadhan2016, §4.2, Theorem 4.3,
p. 29]): enumerates `Q` via `Fintype.equivFin Q`, runs `pmwTuned (Fintype.card Q)`, and maps the
output list back to `Q → ℝ`. -/
noncomputable def pmwQueryFamily [Fintype ι] [Fintype X] [Nonempty X]
    {Q : Type*} [Fintype Q] (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (q : Q → X → ℝ) (x : ι → X) : PMF (Q → ℝ) :=
  let e := Fintype.equivFin Q
  let qs : List (X → ℝ) := (List.finRange (Fintype.card Q)).map fun i => q (e.symm i)
  (pmwTuned (Fintype.card Q) ε δ β hε hδ hδ1 qs x).map fun a j => a.getD (e j).val 0

/-- Specification equation for `pmwQueryFamily`. -/
theorem pmwQueryFamily_eq_map [Fintype ι] [Fintype X] [Nonempty X]
    {Q : Type*} [Fintype Q] (ε δ β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (q : Q → X → ℝ) (x : ι → X) :
    pmwQueryFamily ε δ β hε hδ hδ1 q x =
      (pmwTuned (Fintype.card Q) ε δ β hε hδ hδ1
          ((List.finRange (Fintype.card Q)).map fun i => q ((Fintype.equivFin Q).symm i)) x).map
        fun a j => a.getD (Fintype.equivFin Q j).val 0 := by
  rw [pmwQueryFamily]

/-- **Privacy of `pmwQueryFamily`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]): for every `ε > 0`,
`0 < δ ≤ 1`, `β : ℝ`, and finite family `q : Q → X → ℝ` of `[0, 1]`-valued queries,
`pmwQueryFamily` is `(ε, δ)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_pmwQueryFamily [Fintype ι] [Fintype X] [Nonempty X]
    {Q : Type*} [Fintype Q] {ε δ : ℝ} (β : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {q : Q → X → ℝ} (hq : ∀ j w, q j w ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiallyPrivate HammingAdjacent (pmwQueryFamily (ι := ι) ε δ β hε hδ hδ1 q)
      ε (ENNReal.ofReal δ) := by
  refine (differentiallyPrivate_pmwTuned (Fintype.card Q) β hε hδ hδ1 ?_).map _
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact hq _

/-- **Accuracy of `pmwQueryFamily`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]): for every `ε > 0`,
`0 < δ ≤ 1`, `β > 0`, finite family `q : Q → X → ℝ` of `[0, 1]`-valued queries, and dataset
`x : ι → X`, all queries in `Q` are answered simultaneously within
`pmwError |X| |Q| |ι| ε δ β` except with probability at most `β`. -/
theorem pmwQueryFamily_accuracy [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    {Q : Type*} [Fintype Q] {ε δ β : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β)
    {q : Q → X → ℝ} (hq : ∀ j w, q j w ∈ Set.Icc (0 : ℝ) 1) (x : ι → X) :
    (pmwQueryFamily ε δ β hε hδ hδ1 q x).toOuterMeasure
        {a | ∃ j : Q,
          pmwError (Fintype.card X) (Fintype.card Q) (Fintype.card ι) ε δ β <
            |a j - queryAvg (q j) x|} ≤
      ENNReal.ofReal β := by
  set e := Fintype.equivFin Q
  set qs : List (X → ℝ) := (List.finRange (Fintype.card Q)).map fun i => q (e.symm i)
  have hqs_len : qs.length = Fintype.card Q := by simp [qs]
  have hqs : ∀ f ∈ qs, ∀ w, f w ∈ Set.Icc (0 : ℝ) 1 := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact hq _
  rw [pmwQueryFamily, PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun a : List ℝ => fun j : Q => a.getD (e j).val 0) ⁻¹'
          {a | ∃ j : Q,
            pmwError (Fintype.card X) (Fintype.card Q) (Fintype.card ι) ε δ β <
              |a j - queryAvg (q j) x|} ⊆
        {a : List ℝ | ¬ ∃ hlen : a.length = qs.length,
          ∀ i (hi : i < qs.length),
            |a[i]'(hlen.symm ▸ hi) - queryAvg qs[i] x| ≤
              pmwError (Fintype.card X) (Fintype.card Q) (Fintype.card ι) ε δ β} := by
    rintro a ⟨j, hj⟩ ⟨hlen, hacc⟩
    have hi : (e j).val < qs.length := by rw [hqs_len]; exact (e j).isLt
    have hget : a.getD (e j).val 0 = a[(e j).val]'(hlen.symm ▸ hi) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show (e j).val < a.length by omega)]
    have hq_eq : qs[(e j).val]'hi = q j := by
      simp [qs, List.getElem_map, List.getElem_finRange]
    have hle := hacc (e j).val hi
    rw [hq_eq, ← hget] at hle
    exact hj.not_ge hle
  exact (MeasureTheory.measure_mono hsub).trans
    (pmwTuned_accuracy (Fintype.card Q) hε hδ hδ1 hβ hqs hqs_len.le x)

/-- **Standard-regime accuracy of `pmwQueryFamily`** ([Vadhan2016, §4.2, Theorem 4.3, p. 29]):
when `ε ≤ 8 · log (1 / δ)`, all queries in `Q` are answered simultaneously within
`41 · √(√(log |X| · log (1 / δ)) · log (6 |Q| / β) / (ε n))` except with probability at most `β`.
-/
theorem pmwQueryFamily_accuracy_standard [Fintype ι] [Nonempty ι] [Fintype X] [Nonempty X]
    {Q : Type*} [Fintype Q] {ε δ β : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β)
    (hreg : ε ≤ 8 * Real.log (1 / δ))
    {q : Q → X → ℝ} (hq : ∀ j w, q j w ∈ Set.Icc (0 : ℝ) 1) (x : ι → X) :
    (pmwQueryFamily ε δ β hε hδ hδ1 q x).toOuterMeasure
        {a | ∃ j : Q,
          41 * Real.sqrt
              (Real.sqrt (Real.log (Fintype.card X) * Real.log (1 / δ)) *
                Real.log (6 * Fintype.card Q / β) / (ε * Fintype.card ι)) <
            |a j - queryAvg (q j) x|} ≤
      ENNReal.ofReal β := by
  refine (MeasureTheory.measure_mono ?_).trans (pmwQueryFamily_accuracy hε hδ hδ1 hβ hq x)
  rintro a ⟨j, hj⟩
  exact ⟨j, (pmwError_le_standard (Fintype.card X) (Fintype.card Q) (Fintype.card ι)
    hε hreg).trans_lt hj⟩

end Theorem4_3

end Cslib.Privacy
