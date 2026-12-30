/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussianExactDP
public import CslibFrontier.Probability.PMF.RejectionSample
import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Las Vegas samplers for `Bernoulli(exp (-γ))`, discrete Laplace, and discrete Gaussian

This module formalizes the three exact Las Vegas sampling algorithms of
[CanonneKamathSteinke2020, §5] (Algorithms 1, 2, and 3; Proposition 33, Proposition 34, and
Theorem 32) as discrete Markov-chain `PMF` samplers built over `Cslib.Probability.PMF.coin`,
`Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.loopExit`, and
`Cslib.Probability.PMF.rejectionSample`, without evaluating `Real.exp` inside the sampler
definitions:

1. **Algorithm 1 (`bernoulliExpSampler`, [CanonneKamathSteinke2020, §5.1, Proposition 33]):**
   For `γ ∈ [0, 1]`, `bernoulliExpUnitState` runs the von Neumann–Forsythe `while`-loop sampling
   `A ← coin (γ / K)` for `K = 1, 2, ...` until `A = false` and returning `Odd K*`
   (`bernoulliExpUnit`). We prove the exact stopping-time tail `Pr[K* > k] = γ ^ k / k!`
   (`bernoulliExpUnitState_toOuterMeasure_ge`), exact expected loop iterations `E[K*] = exp γ ≤ e`
   (`bernoulliExpUnitState_tsum_iters`), and exact output law `Bernoulli(exp (-γ))`
   (`bernoulliExpUnit_eq_coin`). For arbitrary `γ ≥ 0`, `bernoulliExpSamplerWithCalls` splits into
   up to `⌊γ⌋₊` short-circuiting sequential calls to `bernoulliExpUnit 1` followed by one call at
   `γ - ⌊γ⌋₊`, yielding exact output law `Bernoulli(exp (-γ))` (`bernoulliExpSampler_eq_coin`) and
   expected recursive call count at most `(1 - exp (-1))⁻¹`
   (`bernoulliExpSamplerWithCalls_tsum_calls_le`).
2. **Algorithm 2 (`discreteLaplaceSampler`, [CanonneKamathSteinke2020, §5.2, Proposition 34]):**
   For positive integers `s, t : ℕ`, each outer attempt `discreteLaplaceStep` runs the geometric
   sub-step `discreteLaplaceGeomStep t` (uniform `U ∈ Fin t`, `D ← bernoulliExpSampler (U / t)`,
   inner `loopExit` `V ← geometricExpNegOne`, `X = U + t * V`), divides `Y = X / s`, draws a fair
   sign bit `B`, and rejects on `!D ∨ (B ∧ Y = 0)`. Using
   `Cslib.Probability.PMF.geometric_map_div` ([CanonneKamathSteinke2020, Fact 35]) and
   `rejectionSample`, we prove exact output equality
   `discreteLaplaceSampler s t hs ht = discreteLaplace (t / s)`
   (`discreteLaplaceSampler_eq_discreteLaplace`), exact outer acceptance probability at least
   `(1 - exp (-1)) / 2` (`discreteLaplaceStep_acceptProb_ge`), expected outer iterations at most
   `2 / (1 - exp (-1)) < 16 / 5` (`discreteLaplaceSampler_tsum_trials_lt`), and the immediate
   `(ε, 0)`-DP corollary (`differentiallyPrivate_addNoise_discreteLaplaceSampler`).
3. **Algorithm 3 (`discreteGaussianSampler`, [CanonneKamathSteinke2020, §5.3, Theorem 32]):**
   For `σ > 0` with `t = ⌊σ⌋₊ + 1`, each outer attempt `discreteGaussianStep` draws
   `Y ← discreteLaplaceSampler 1 t` and accepts with
   `C ← bernoulliExpSampler ((|Y| - σ² / t)² / (2 σ²))`. Via `rejectionSample`, we prove exact
   output equality `discreteGaussianSampler σ hσ = discreteGaussian σ hσ 0`
   (`discreteGaussianSampler_eq_discreteGaussian`), outer acceptance probability strictly greater
   than `29 / 100` (`discreteGaussianStep_acceptProb_gt`), expected outer iterations strictly less
   than `100 / 29` (`discreteGaussianSampler_tsum_trials_lt`), and zero-slack zCDP and exact
   `(ε, δ)`-DP corollaries (`zeroConcentratedDP_addNoise_discreteGaussianSampler`,
   `differentiallyPrivate_addNoise_discreteGaussianSampler_exact`).

## Scope and model disclosures

* **Distributional and iteration-count model (not Word-RAM runtime):** The samplers are modeled as
  exact `PMF` Las Vegas `while`-loops (`loopExit` / `rejectionSample`) over exact real-parameter
  `PMF.coin` and `uniformOfFintype` primitives (for rational `γ`, `s / t`, and `σ²`, every coin
  bias in Algorithms 1–3 is rational). We prove exact output laws, exact stopping-time /
  acceptance-probability identities, and universal constant upper bounds on per-level expected loop
  iterations and recursive calls (not composed total nested subroutine iterations). Word-RAM machine
  step counts, bit-complexity of arithmetic operations, uniform random bit-stream simulation of
  `Bernoulli(n / d)`, subexponential tail bounds on nested runtimes
  ([CanonneKamathSteinke2020, §5.4, Lemma 37]), and physical timing side-channels are not
  formalized here (though `Cslib.Probability.PMF.rejectionTrialLoop_eq_prod` establishes exact
  probabilistic independence between the outer rejection-loop iteration count and the accepted
  sample, matching [CanonneKamathSteinke2020, §5.4, footnote 13 in arXiv v6 / footnote 12 in
  arXiv v5]).
* **Minor printed proof slips noted in [CanonneKamathSteinke2020, §5]:**
  - In Proposition 33 (p. 31), the proof display writes `∏_{i=1}^ℓ` and `exp (γ - ⌊γ⌋)` instead of
    `∏_{i=1}^{ℓ - 1}` and `exp (-(γ - ⌊γ⌋))` (Algorithm 1 itself has the correct `1 to ⌊γ⌋` and
    `exp (⌊γ⌋ - γ)`).
  - In Fact 35 (p. 32), `p ∈ (0, 1]` includes `p = 1`, where `(1 - p) p ^ ℓ = 0` is not a
    probability distribution; `Cslib.Probability.PMF.geometric_map_div` holds for all `p ∈ [0, 1)`.
  - In the proof of Theorem 32 (p. 34), the intermediate inequality
    `((1 - e⁻¹/ᵗ) / (1 + e⁻¹/ᵗ)) e⁻¹/² max{1, √(2π) σ} ≥`
    `(e⁻¹/² √(2π) / 2) (1 - e⁻¹/ᵗ) max{1, t - 1}`
    fails at `t = 1` when `σ < 1 / √(2π)` (where the LHS is `≈ 0.280 < 0.29 < 0.481`). The true
    acceptance probability `E[C]` is strictly greater than `0.29` (in fact `> 0.33`, minimum
    `≈ 0.445`) for every `σ > 0`, which `discreteGaussianStep_acceptProb_gt` proves directly.

## Main definitions

* `Cslib.Privacy.bernoulliExpUnitState`, `Cslib.Privacy.bernoulliExpUnit`,
  `Cslib.Privacy.bernoulliExpSamplerWithCalls`, `Cslib.Privacy.bernoulliExpSampler`: Algorithm 1.
* `Cslib.Privacy.discreteLaplaceGeomStep`, `Cslib.Privacy.discreteLaplaceStep`,
  `Cslib.Privacy.discreteLaplaceSampler`: Algorithm 2.
* `Cslib.Privacy.discreteGaussianStep`, `Cslib.Privacy.discreteGaussianSampler`: Algorithm 3.

## Main results

* `Cslib.Privacy.bernoulliExpUnitState_toOuterMeasure_ge`,
  `Cslib.Privacy.bernoulliExpUnitState_tsum_iters`, `Cslib.Privacy.bernoulliExpUnit_eq_coin`,
  `Cslib.Privacy.bernoulliExpSampler_eq_coin`,
  `Cslib.Privacy.bernoulliExpSamplerWithCalls_tsum_calls_le`: exactness and expected iteration/call
  bounds for Algorithm 1 [CanonneKamathSteinke2020, §5.1, Proposition 33].
* `Cslib.Privacy.discreteLaplaceGeomStep_apply_some`,
  `Cslib.Privacy.discreteLaplaceStep_acceptProb_ge`,
  `Cslib.Privacy.discreteLaplaceSampler_eq_discreteLaplace`,
  `Cslib.Privacy.discreteLaplaceSampler_tsum_trials_lt`,
  `Cslib.Privacy.differentiallyPrivate_addNoise_discreteLaplaceSampler`: exactness, acceptance
  bound, expected outer iterations, and `(ε, 0)`-DP for Algorithm 2
  [CanonneKamathSteinke2020, §5.2, Proposition 34].
* `Cslib.Privacy.discreteGaussianStep_acceptProb_gt`,
  `Cslib.Privacy.discreteGaussianSampler_eq_discreteGaussian`,
  `Cslib.Privacy.discreteGaussianSampler_tsum_trials_lt`,
  `Cslib.Privacy.zeroConcentratedDP_addNoise_discreteGaussianSampler`,
  `Cslib.Privacy.differentiallyPrivate_addNoise_discreteGaussianSampler_exact`: exactness,
  acceptance bound, expected outer iterations, zCDP, and exact `(ε, δ)`-DP for Algorithm 3
  [CanonneKamathSteinke2020, §5.3, Theorem 32].

## References

* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal
open Cslib.Probability.PMF

public section

namespace Cslib.Privacy

/-! ### Algorithm 1: Sampling `Bernoulli(exp (-γ))` -/

section Algorithm1

/-- Step-dependent continuation coin `γ / (m + 1) ∈ [0, 1]` used in Algorithm 1
[CanonneKamathSteinke2020, §5.1] for `γ ∈ [0, 1]`. -/
@[expose] noncomputable def bernoulliExpUnitCoin (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (m : ℕ) :
    unitInterval :=
  ⟨γ / ((m : ℝ) + 1), by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]⟩

/-- The exit state distribution `(K* - 1, false)` of the `γ ∈ [0, 1]` loop in Algorithm 1
[CanonneKamathSteinke2020, §5.1], built directly via `counterLoopBody` and `loopExit`. -/
@[expose] noncomputable def bernoulliExpUnitState (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    PMF (ℕ × Bool) :=
  loopExit (fun s : ℕ × Bool => s.2 = true)
    (counterLoopBody (bernoulliExpUnitCoin γ h0 h1)) (0, true)

private theorem prod_bernoulliExpUnitCoin {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (m : ℕ) :
    (∏ i ∈ Finset.range m, (bernoulliExpUnitCoin γ h0 h1 i : ℝ)) = γ ^ m / (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, bernoulliExpUnitCoin, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, pow_succ]
    dsimp only
    field_simp [Nat.factorial_ne_zero m, show ((m : ℝ) + 1) ≠ 0 by positivity]

private theorem term_sub_succ_eq (γ : ℝ) (m : ℕ) :
    γ ^ m / (m.factorial : ℝ) * (1 - γ / ((m : ℝ) + 1)) =
      γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hfac, pow_succ]
  field_simp [hm1]

private theorem term_sub_succ_nonneg {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (m : ℕ) :
    0 ≤ γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  rw [← term_sub_succ_eq]
  have hle : γ / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)

private theorem hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_pow_div_factorial_sub {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : ℕ) :
    HasSum (fun m : ℕ =>
        γ ^ (k + m) / ((k + m).factorial : ℝ) - γ ^ (k + m + 1) / ((k + m + 1).factorial : ℝ))
      (γ ^ k / (k.factorial : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => term_sub_succ_nonneg h0 h1 (k + m))]
  have hpart (N : ℕ) :
      (∑ m ∈ Finset.range N,
        (γ ^ (k + m) / ((k + m).factorial : ℝ) -
          γ ^ (k + m + 1) / ((k + m + 1).factorial : ℝ))) =
        γ ^ k / (k.factorial : ℝ) - γ ^ (k + N) / ((k + N).factorial : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show k + (N + 1) = k + N + 1 by omega]
      ring
  simp_rw [hpart]
  have hzero : Filter.Tendsto (fun N : ℕ => γ ^ (k + N) / ((k + N).factorial : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, add_comm _ k] using
      ((hasSum_exp_real γ).summable.tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat k)
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-- Pointwise mass formula for `bernoulliExpUnitState`: `(m, false)` has exact mass
`γ ^ m / m! - γ ^ (m + 1) / (m + 1)!`, and active states `(m, true)` have mass `0`. -/
theorem bernoulliExpUnitState_apply {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (s : ℕ × Bool) :
    bernoulliExpUnitState γ h0 h1 s =
      if s.2 = false then
        ENNReal.ofReal (γ ^ s.1 / (s.1.factorial : ℝ) - γ ^ (s.1 + 1) / ((s.1 + 1).factorial : ℝ))
      else 0 := by
  have hzero : Filter.Tendsto
      (fun N : ℕ => ∏ i ∈ Finset.range N, (bernoulliExpUnitCoin γ h0 h1 i : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [prod_bernoulliExpUnitCoin] using (hasSum_exp_real γ).summable.tendsto_atTop_zero
  rw [bernoulliExpUnitState, counterLoopExit_apply _ hzero, prod_bernoulliExpUnitCoin]
  by_cases hs : s.2 = false
  · rw [ite_eq_left hs, ite_eq_left hs, bernoulliExpUnitCoin]
    dsimp only
    rw [term_sub_succ_eq]
  · rw [ite_eq_right hs, ite_eq_right hs]

/-- **Exact stopping-time tail of Algorithm 1** ([CanonneKamathSteinke2020, §5.1, p. 30]):
since `K* = s.1 + 1`, `Pr[K* > k] = Pr[k ≤ s.1] = γ ^ k / k!` for every `k : ℕ`. -/
theorem bernoulliExpUnitState_toOuterMeasure_ge {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : ℕ) :
    (bernoulliExpUnitState γ h0 h1).toOuterMeasure {s : ℕ × Bool | k ≤ s.1} =
      ENNReal.ofReal (γ ^ k / (k.factorial : ℝ)) := by
  have htail : HasSum
      (fun m : ℕ => if k ≤ m then
        γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ) else 0)
      (γ ^ k / (k.factorial : ℝ)) := by
    rw [← hasSum_nat_add_iff' k,
      Finset.sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), sub_zero]
    refine (hasSum_pow_div_factorial_sub h0 h1 k).congr_fun fun m => ?_
    rw [add_comm m k, ite_eq_left (Nat.le_add_right k m)]
  rw [PMF.toOuterMeasure_apply,
    tsum_prod (f := fun m b => Set.indicator {s : ℕ × Bool | k ≤ s.1}
      (bernoulliExpUnitState γ h0 h1) (m, b))]
  have hinner (m : ℕ) :
      (∑' b : Bool, Set.indicator {s : ℕ × Bool | k ≤ s.1}
        (bernoulliExpUnitState γ h0 h1) (m, b)) =
        ENNReal.ofReal (if k ≤ m then
          γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ) else 0) := by
    rw [tsum_fintype, Fintype.sum_bool]
    by_cases hm : k ≤ m
    · simp [Set.indicator_of_mem, hm, bernoulliExpUnitState_apply]
    · simp [Set.indicator_of_notMem, hm]
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
        split_ifs
        · exact term_sub_succ_nonneg h0 h1 m
        · exact le_rfl) htail.summable, htail.tsum_eq]

/-- **Expected loop iterations of Algorithm 1 on `γ ∈ [0, 1]`**
([CanonneKamathSteinke2020, §5.1, p. 31]): `E[K*] = E[s.1 + 1] = exp γ`. -/
theorem bernoulliExpUnitState_tsum_iters {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (∑' s : ℕ × Bool, (bernoulliExpUnitState γ h0 h1 s).toReal * ((s.1 : ℝ) + 1)) =
      Real.exp γ := by
  have hreal : HasSum
      (fun m : ℕ =>
        (γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m : ℝ) + 1))
      (Real.exp γ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun m =>
      mul_nonneg (term_sub_succ_nonneg h0 h1 m) (by positivity)]
    have hpart (N : ℕ) :
        (∑ m ∈ Finset.range N,
          (γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m : ℝ) + 1)) =
          (∑ m ∈ Finset.range N, γ ^ m / (m.factorial : ℝ)) -
            (N : ℝ) * (γ ^ N / (N.factorial : ℝ)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
        ring
    simp_rw [hpart]
    have hexp := (hasSum_exp_real γ).tendsto_sum_nat
    have hrem : Filter.Tendsto (fun N : ℕ => (N : ℝ) * (γ ^ N / (N.factorial : ℝ)))
        Filter.atTop (nhds 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have hrew (n : ℕ) :
          (((n + 1 : ℕ) : ℝ) * (γ ^ (n + 1) / ((n + 1).factorial : ℝ))) =
            γ * (γ ^ n / (n.factorial : ℝ)) := by
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
        field_simp [hn1]
      simp_rw [hrew]
      simpa only [mul_zero] using ((hasSum_exp_real γ).summable.tendsto_atTop_zero).const_mul γ
    simpa only [sub_zero] using hexp.sub hrem
  have henn : (∑' s : ℕ × Bool, bernoulliExpUnitState γ h0 h1 s * ((s.1 + 1 : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp γ) := by
    rw [tsum_prod (f := fun m b => bernoulliExpUnitState γ h0 h1 (m, b) * ((m + 1 : ℕ) : ℝ≥0∞))]
    have hinner (m : ℕ) :
        (∑' b : Bool, bernoulliExpUnitState γ h0 h1 (m, b) * ((m + 1 : ℕ) : ℝ≥0∞)) =
          ENNReal.ofReal
            ((γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ)) *
              ((m : ℝ) + 1)) := by
      rw [tsum_fintype, Fintype.sum_bool]
      simp only [bernoulliExpUnitState_apply, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add]
      rw [← ENNReal.ofReal_natCast (m + 1), Nat.cast_add, Nat.cast_one,
        ← ENNReal.ofReal_mul (term_sub_succ_nonneg h0 h1 m)]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m =>
      mul_nonneg (term_sub_succ_nonneg h0 h1 m) (by positivity)) hreal.summable, hreal.tsum_eq]
  have hconv := ENNReal.tsum_toReal_eq
    (f := fun s : ℕ × Bool => bernoulliExpUnitState γ h0 h1 s * ((s.1 + 1 : ℕ) : ℝ≥0∞))
    fun s => ENNReal.mul_ne_top (PMF.apply_ne_top _ s) (ENNReal.natCast_ne_top _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hconv
  have hrew : (fun s : ℕ × Bool => (bernoulliExpUnitState γ h0 h1 s).toReal * ((s.1 : ℝ) + 1)) =
      fun s : ℕ × Bool => (bernoulliExpUnitState γ h0 h1 s).toReal * ((s.1 + 1 : ℕ) : ℝ) :=
    funext fun s => by
      push_cast
      rfl
  rw [hrew, ← hconv, henn, ENNReal.toReal_ofReal (Real.exp_pos γ).le]

/-- Output bit of the `γ ∈ [0, 1]` branch of Algorithm 1 [CanonneKamathSteinke2020, §5.1]:
return `true` if `K* = s.1 + 1` is odd (i.e. `Even s.1`), `false` if `K*` is even. -/
@[expose] noncomputable def bernoulliExpUnit (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : PMF Bool :=
  (bernoulliExpUnitState γ h0 h1).map fun s => decide (Even s.1)

/-- **Exactness of Algorithm 1 on `γ ∈ [0, 1]`** ([CanonneKamathSteinke2020, §5.1, Proposition 33]):
`bernoulliExpUnit γ h0 h1 = coin (exp (-γ))`. -/
theorem bernoulliExpUnit_eq_coin {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    bernoulliExpUnit γ h0 h1 =
      coin ⟨Real.exp (-γ), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)⟩ := by
  have htrue : bernoulliExpUnit γ h0 h1 true = ENNReal.ofReal (Real.exp (-γ)) := by
    let term : ℕ → ℝ := fun m => γ ^ m / (m.factorial : ℝ) - γ ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hseries : HasSum (fun k : ℕ => term (2 * k)) (Real.exp (-γ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun k => term_sub_succ_nonneg h0 h1 (2 * k)]
      have hpart (N : ℕ) : (∑ k ∈ Finset.range N, term (2 * k)) =
          ∑ n ∈ Finset.range (2 * N), (-γ) ^ n / (n.factorial : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, mul_add, mul_one, Finset.sum_range_succ,
            Finset.sum_range_succ, Even.neg_pow ⟨N, by omega⟩, Odd.neg_pow ⟨N, rfl⟩]
          dsimp only [term]
          ring
      exact (((hasSum_exp_real (-γ)).tendsto_sum_nat).comp
        (Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) Filter.tendsto_id)).congr
        fun N => (hpart N).symm
    rw [bernoulliExpUnit, PMF.map_apply]
    let f : ℕ → Bool → ℝ≥0∞ := fun m b =>
      if Even m then bernoulliExpUnitState γ h0 h1 (m, b) else 0
    trans ∑' u : ℕ × Bool, f u.1 u.2
    · exact tsum_congr fun u => by by_cases h : Even u.1 <;> simp [f, h]
    rw [tsum_prod]
    have hinner (m : ℕ) : (∑' b : Bool, f m b) = if Even m then ENNReal.ofReal (term m) else 0 := by
      rw [tsum_fintype, Fintype.sum_bool]
      by_cases hm : Even m
      · simp [f, term, hm, bernoulliExpUnitState_apply]
      · simp [f, hm]
    simp_rw [hinner]
    have hreidx : (∑' m : ℕ, if Even m then ENNReal.ofReal (term m) else 0) =
        ∑' k : ℕ, ENNReal.ofReal (term (2 * k)) := by
      rw [← Function.Injective.tsum_eq (g := fun k : ℕ => 2 * k)
        (f := fun m : ℕ => if Even m then ENNReal.ofReal (term m) else 0)
        (fun _ _ h => Nat.eq_of_mul_eq_mul_left two_pos h)
        fun m hm => by
          have hev : Even m := by
            by_contra hnot
            exact hm (ite_eq_right hnot)
          obtain ⟨k, rfl⟩ := hev
          exact ⟨k, two_mul k⟩]
      exact tsum_congr fun k => ite_eq_left ⟨k, by omega⟩
    rw [hreidx, ← ENNReal.ofReal_tsum_of_nonneg (fun k => term_sub_succ_nonneg h0 h1 (2 * k))
      hseries.summable, hseries.tsum_eq]
  ext b
  cases b with
  | true => simp [htrue, coin_apply]
  | false =>
    have hsum := (bernoulliExpUnit γ h0 h1).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, htrue, add_comm] at hsum
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum, coin_apply,
      ite_eq_right Bool.false_ne_true, ENNReal.ofReal_sub _ (Real.exp_pos (-γ)).le,
      ENNReal.ofReal_one]

/-- Short-circuiting sequential `for k = 1 to n` loop in the `γ > 1` branch of Algorithm 1
[CanonneKamathSteinke2020, §5.1], returning `(output, recursiveCalls)`: performs up to `n`
independent calls to `bernoulliExpUnit 1`, breaking immediately with `(false, calls)` on `false`,
and finishing with `tail` if all `n` calls return `true`. -/
@[expose] noncomputable def bernoulliExpChain (tail : PMF Bool) : ℕ → PMF (Bool × ℕ)
  | 0 => tail.map fun c => (c, 1)
  | n + 1 =>
      (bernoulliExpUnit 1 zero_le_one le_rfl).bind fun b =>
        if b then (bernoulliExpChain tail n).map fun p => (p.1, p.2 + 1)
        else PMF.pure (false, 1)

private theorem bernoulliExpChain_map_fst (q : unitInterval) (n : ℕ) :
    (bernoulliExpChain (coin q) n).map Prod.fst =
      coin ⟨Real.exp (-1) ^ n * (q : ℝ),
        mul_nonneg (pow_nonneg (Real.exp_pos _).le n) q.property.1,
        (mul_le_of_le_one_left q.property.1
          (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num)))).trans
          q.property.2⟩ := by
  induction n with
  | zero =>
    rw [bernoulliExpChain, PMF.map_comp]
    ext b
    simp [coin_apply]
  | succ n ih =>
    rw [bernoulliExpChain, PMF.map_bind, bernoulliExpUnit_eq_coin]
    have htrue_p : ((bernoulliExpChain (coin q) n).map fun p => (p.1, p.2 + 1)).map Prod.fst =
        (bernoulliExpChain (coin q) n).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    have hbind : (fun b : Bool =>
        (if b then (bernoulliExpChain (coin q) n).map fun p => (p.1, p.2 + 1)
         else PMF.pure (false, 1)).map Prod.fst) =
        fun b : Bool =>
          if b then ((bernoulliExpChain (coin q) n).map fun p => (p.1, p.2 + 1)).map Prod.fst
          else (PMF.pure (false, 1)).map Prod.fst :=
      funext fun c => by cases c <;> rfl
    rw [hbind]
    have htrue : (((coin ⟨Real.exp (-1), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (by norm_num)⟩).bind fun b =>
        if b then ((bernoulliExpChain (coin q) n).map fun p => (p.1, p.2 + 1)).map Prod.fst
        else (PMF.pure (false, 1)).map Prod.fst) true) =
        ENNReal.ofReal (Real.exp (-1) ^ (n + 1) * (q : ℝ)) := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [coin_apply, ↓reduceIte, Bool.false_eq_true, htrue_p, ih, PMF.pure_map,
        PMF.pure_apply, Bool.true_eq_false, mul_zero, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [add_zero]
      congr 1
      rw [pow_succ']
      ring
    ext b
    cases b with
    | true => rw [htrue, coin_apply, ite_eq_left rfl]
    | false =>
      have hsum := ((coin ⟨Real.exp (-1), (Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (by norm_num)⟩).bind fun b =>
          if b then ((bernoulliExpChain (coin q) n).map fun p => (p.1, p.2 + 1)).map Prod.fst
          else (PMF.pure (false, 1)).map Prod.fst).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, htrue, add_comm] at hsum
      rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum, coin_apply,
        ite_eq_right Bool.false_ne_true,
        ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) q.property.1),
        ENNReal.ofReal_one]

private theorem bernoulliExpChain_tsum_calls (tail : PMF Bool) (n : ℕ) :
    (∑' p : Bool × ℕ, (bernoulliExpChain tail n p).toReal * (p.2 : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), Real.exp (-1) ^ k := by
  have henn : ∀ m : ℕ,
      (∑' p : Bool × ℕ, bernoulliExpChain tail m p * (p.2 : ℝ≥0∞)) =
        ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), Real.exp (-1) ^ k) := by
    intro m
    induction m with
    | zero =>
      rw [bernoulliExpChain, tsum_map_mul]
      simp only [Nat.cast_one, mul_one, PMF.tsum_coe, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, pow_zero, ENNReal.ofReal_one]
    | succ m ih =>
      rw [bernoulliExpChain, tsum_bind_mul, bernoulliExpUnit_eq_coin, tsum_fintype,
        Fintype.sum_bool]
      simp only [coin_apply, ↓reduceIte, Bool.false_eq_true, tsum_pure_mul, Nat.cast_one, mul_one,
        tsum_map_mul, Nat.cast_add, mul_add, tsum_add, PMF.tsum_coe, ih]
      have hnn : 0 ≤ ∑ k ∈ Finset.range (m + 1), Real.exp (-1) ^ k :=
        Finset.sum_nonneg fun k _ => pow_nonneg (Real.exp_pos _).le k
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, add_assoc,
        ← ENNReal.ofReal_add (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))), add_sub_cancel,
        ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hnn) zero_le_one]
      congr 1
      rw [Finset.sum_range_succ' _ (m + 1), pow_zero, Finset.mul_sum]
      simp_rw [← pow_succ']
  have hconv := ENNReal.tsum_toReal_eq
    (f := fun p : Bool × ℕ => bernoulliExpChain tail n p * (p.2 : ℝ≥0∞))
    fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ p) (ENNReal.natCast_ne_top _)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hconv
  rw [← hconv, henn n,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => pow_nonneg (Real.exp_pos _).le k)]

/-- Full Algorithm 1 [CanonneKamathSteinke2020, §5.1] returning `(output, recursiveCalls)` for any
`γ ≥ 0`: calls `bernoulliExpUnit γ` once when `γ ≤ 1`, and runs `bernoulliExpChain` for `⌊γ⌋₊`
steps followed by `bernoulliExpUnit (γ - ⌊γ⌋₊)` when `γ > 1`. -/
@[expose] noncomputable def bernoulliExpSamplerWithCalls (γ : ℝ) (h0 : 0 ≤ γ) : PMF (Bool × ℕ) :=
  if h1 : γ ≤ 1 then
    (bernoulliExpUnit γ h0 h1).map fun b => (b, 1)
  else
    bernoulliExpChain
      (bernoulliExpUnit (γ - (⌊γ⌋₊ : ℝ)) (sub_nonneg.mpr (Nat.floor_le h0))
        (by linarith [Nat.lt_floor_add_one γ]))
      ⌊γ⌋₊

/-- Algorithm 1 output sampler `Bernoulli(exp (-γ))` [CanonneKamathSteinke2020, §5.1]. -/
@[expose] noncomputable def bernoulliExpSampler (γ : ℝ) (h0 : 0 ≤ γ) : PMF Bool :=
  (bernoulliExpSamplerWithCalls γ h0).map Prod.fst

/-- **Exactness of Algorithm 1** ([CanonneKamathSteinke2020, §5.1, Proposition 33]):
for every `γ ≥ 0`, `bernoulliExpSampler γ h0 = coin (exp (-γ))`. -/
theorem bernoulliExpSampler_eq_coin {γ : ℝ} (h0 : 0 ≤ γ) :
    bernoulliExpSampler γ h0 =
      coin ⟨Real.exp (-γ), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)⟩ := by
  unfold bernoulliExpSampler bernoulliExpSamplerWithCalls
  split_ifs with h1
  · rw [PMF.map_comp]
    exact (PMF.map_id _).trans (bernoulliExpUnit_eq_coin h0 h1)
  · rw [bernoulliExpUnit_eq_coin, bernoulliExpChain_map_fst]
    congr 1
    apply Subtype.ext
    dsimp only
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring

/-- **Constant expected recursive call bound for Algorithm 1**
([CanonneKamathSteinke2020, §5.1, Proposition 33]): for every `γ ≥ 0`, the expected number of
unit-interval recursive calls made by `bernoulliExpSamplerWithCalls γ h0` is at most
`(1 - exp (-1))⁻¹` (strictly less than `1.59`). -/
theorem bernoulliExpSamplerWithCalls_tsum_calls_le {γ : ℝ} (h0 : 0 ≤ γ) :
    (∑' p : Bool × ℕ, (bernoulliExpSamplerWithCalls γ h0 p).toReal * (p.2 : ℝ)) ≤
      (1 - Real.exp (-1))⁻¹ := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1sub : 0 < 1 - Real.exp (-1) := sub_pos.mpr he1
  unfold bernoulliExpSamplerWithCalls
  split_ifs with h1
  · have henn : (∑' p : Bool × ℕ,
        ((bernoulliExpUnit γ h0 h1).map fun b => (b, 1)) p * (p.2 : ℝ≥0∞)) = 1 := by
      rw [tsum_map_mul]
      simp only [Nat.cast_one, mul_one, PMF.tsum_coe]
    have hconv := ENNReal.tsum_toReal_eq
      (f := fun p : Bool × ℕ => ((bernoulliExpUnit γ h0 h1).map fun b => (b, 1)) p * (p.2 : ℝ≥0∞))
      fun p => ENNReal.mul_ne_top (PMF.apply_ne_top _ p) (ENNReal.natCast_ne_top _)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hconv
    rw [← hconv, henn, ENNReal.toReal_one]
    exact (one_le_inv₀ h1sub).mpr (by linarith [Real.exp_pos (-1)])
  · rw [bernoulliExpChain_tsum_calls]
    have hgeom := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le he1
    exact (hgeom.summable.sum_le_tsum (Finset.range (⌊γ⌋₊ + 1))
      fun k _ => pow_nonneg (Real.exp_pos _).le k).trans_eq hgeom.tsum_eq

end Algorithm1

/-! ### Algorithm 2: Sampling from a Discrete Laplace `Lap_ℤ(t / s)` -/

section Algorithm2

/-- Inner geometric loop of Algorithm 2 [CanonneKamathSteinke2020, §5.2]: repeatedly calls
`bernoulliExpSampler 1` until `false`, returning the number `V` of consecutive `true` draws. -/
@[expose] noncomputable def geometricExpNegOne : PMF ℕ :=
  (loopExit (fun u : ℕ × Bool => u.2 = true)
    (fun u => (bernoulliExpSampler 1 zero_le_one).map fun a =>
      if a then (u.1 + 1, true) else (u.1, false))
    (0, true)).map Prod.fst

/-- `geometricExpNegOne` equals `geometric (exp (-1))`. -/
theorem geometricExpNegOne_eq :
    geometricExpNegOne =
      geometric (Real.exp (-1)) (Real.exp_pos (-1)).le
        (Real.exp_lt_one_iff.mpr (by norm_num)) := by
  have hbody : (fun u : ℕ × Bool => (bernoulliExpSampler 1 zero_le_one).map fun a =>
      if a then (u.1 + 1, true) else (u.1, false)) =
      counterLoopBody fun _ => ⟨Real.exp (-1), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (by norm_num)⟩ := by
    funext u
    rw [counterLoopBody, bernoulliExpSampler_eq_coin]
  rw [geometricExpNegOne, hbody]
  exact geometric_eq_loopExit _ (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Geometric sub-step of Algorithm 2 [CanonneKamathSteinke2020, §5.2]: draws `U` uniformly from
`Fin t`, tests `D ← bernoulliExpSampler (U / t)`, and on `D = true` draws `V ← geometricExpNegOne`
and returns `some (U + t * V)` (otherwise `none`). Conditioned on `some`, the output follows
`geometric (exp (-1 / t))`. -/
@[expose] noncomputable def discreteLaplaceGeomStep (t : ℕ) (ht : 0 < t) : PMF (Option ℕ) :=
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  (uniformOfFintype (Fin t)).bind fun u =>
    (bernoulliExpSampler ((u.val : ℝ) / (t : ℝ)) (by positivity)).bind fun d =>
      if !d then PMF.pure none
      else geometricExpNegOne.map fun v => some (u.val + t * v)

/-- Pointwise mass of `discreteLaplaceGeomStep t ht` on `some x`
([CanonneKamathSteinke2020, §5.2, p. 32]): equals
`((1 - exp (-1)) / (t * (1 - exp (-1 / t)))) * geometric (exp (-1 / t)) x`. -/
theorem discreteLaplaceGeomStep_apply_some {t : ℕ} (ht : 0 < t) (x : ℕ) :
    discreteLaplaceGeomStep t ht (some x) =
      ENNReal.ofReal ((1 - Real.exp (-1)) / ((t : ℝ) * (1 - Real.exp (-1 / (t : ℝ))))) *
        geometric (Real.exp (-1 / (t : ℝ))) (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr ht)))
          x := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1et_pos : 0 < 1 - Real.exp (-1 / (t : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htR))
  rw [discreteLaplaceGeomStep, PMF.bind_apply, tsum_fintype]
  let u₀ : Fin t := ⟨x % t, Nat.mod_lt x ht⟩
  let v₀ : ℕ := x / t
  rw [Finset.sum_eq_single u₀]
  · rw [uniformOfFintype_apply, Fintype.card_fin, PMF.bind_apply, bernoulliExpSampler_eq_coin,
      tsum_fintype, Fintype.sum_bool]
    simp only [coin_apply, Bool.not_false, Bool.not_true, ↓reduceIte,
      PMF.pure_apply, reduceCtorEq, mul_zero, add_zero, geometricExpNegOne_eq, PMF.map_apply]
    rw [tsum_eq_single v₀]
    · have huv : u₀.val + t * v₀ = x := by
        simpa only [u₀, v₀, add_comm] using Nat.div_add_mod x t
      rw [ite_eq_left (congrArg some huv.symm), geometric_apply, geometric_apply,
        show ((t : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((t : ℝ)⁻¹) by
          rw [ENNReal.ofReal_inv_of_pos htR, ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr htR.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcast : (u₀.val : ℝ) + (t : ℝ) * (v₀ : ℝ) = (x : ℝ) := by exact_mod_cast huv
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      have hexp : Real.exp (-((u₀.val : ℝ) / (t : ℝ))) * Real.exp ((v₀ : ℝ) * -1) =
          Real.exp ((x : ℝ) * (-1 / (t : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        rw [← hcast]
        field_simp [htR.ne']
        ring
      calc (t : ℝ)⁻¹ * (Real.exp (-((u₀.val : ℝ) / (t : ℝ))) *
            ((1 - Real.exp (-1)) * Real.exp ((v₀ : ℝ) * -1)))
          = (1 - Real.exp (-1)) / (t : ℝ) *
              (Real.exp (-((u₀.val : ℝ) / (t : ℝ))) * Real.exp ((v₀ : ℝ) * -1)) := by ring
        _ = (1 - Real.exp (-1)) / ((t : ℝ) * (1 - Real.exp (-1 / (t : ℝ)))) *
              ((1 - Real.exp (-1 / (t : ℝ))) * Real.exp ((x : ℝ) * (-1 / (t : ℝ)))) := by
            rw [hexp, div_mul_eq_div_div, ← mul_assoc, div_mul_cancel₀ _ h1et_pos.ne']
    · intro v hv
      refine ite_eq_right fun heq => hv ?_
      have hdiv := congrArg (· / t) (Option.some.inj heq).symm
      rwa [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt u₀.isLt, zero_add] at hdiv
  · intro u _ hu
    rw [PMF.bind_apply, bernoulliExpSampler_eq_coin, tsum_fintype, Fintype.sum_bool]
    simp only [coin_apply, Bool.not_false, Bool.not_true, ↓reduceIte,
      PMF.pure_apply, reduceCtorEq, mul_zero, add_zero, PMF.map_apply]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun v => ?_))
    have hne : some x ≠ some (u.val + t * v) := fun heq => hu <| Fin.ext <| by
      have hmod := congrArg (· % t) (Option.some.inj heq).symm
      rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt] at hmod
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ u₀)).elim

/-- One outer-loop attempt of Algorithm 2 [CanonneKamathSteinke2020, §5.2] for positive integers
`s, t : ℕ`: runs `discreteLaplaceGeomStep t ht`, divides `Y = X / s`, draws a fair sign bit `B`,
and rejects on `!D ∨ (B ∧ Y = 0)`. -/
@[expose] noncomputable def discreteLaplaceStep (s t : ℕ) (ht : 0 < t) :
    PMF (Option ℤ) :=
  (discreteLaplaceGeomStep t ht).bind fun ox =>
    match ox with
    | none => PMF.pure none
    | some x =>
        let y : ℕ := x / s
        (uniformOfFintype Bool).bind fun b =>
          if b && y == 0 then PMF.pure none
          else PMF.pure (some (if b then -(y : ℤ) else (y : ℤ)))

/-- Exact per-iteration acceptance probability of Algorithm 2 [CanonneKamathSteinke2020, §5.2,
p. 33]: `((1 + exp (-s / t)) / 2) * ((1 - exp (-1)) / (t * (1 - exp (-1 / t))))`. -/
@[expose] noncomputable def discreteLaplaceAcceptProb (s t : ℕ) : ℝ :=
  (1 + Real.exp (-(s : ℝ) / (t : ℝ))) / 2 *
    ((1 - Real.exp (-1)) / ((t : ℝ) * (1 - Real.exp (-1 / (t : ℝ)))))

/-- **Numeric acceptance-probability lower bound for Algorithm 2**
([CanonneKamathSteinke2020, §5.2, p. 33]): `(1 - exp (-1)) / 2 ≤ discreteLaplaceAcceptProb s t`
for every `s : ℕ` and `t > 0`. -/
theorem discreteLaplaceAcceptProb_ge {s t : ℕ} (ht : 0 < t) :
    (1 - Real.exp (-1)) / 2 ≤ discreteLaplaceAcceptProb s t := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1et : 0 < 1 - Real.exp (-1 / (t : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htR))
  have ht_mul_le : (t : ℝ) * (1 - Real.exp (-1 / (t : ℝ))) ≤ 1 := by
    have hle := Real.add_one_le_exp (-1 / (t : ℝ))
    rw [neg_div] at hle
    have h1 : 1 - Real.exp (-1 / (t : ℝ)) ≤ 1 / (t : ℝ) := by
      rw [neg_div]
      linarith
    calc (t : ℝ) * (1 - Real.exp (-1 / (t : ℝ))) ≤ (t : ℝ) * (1 / (t : ℝ)) := by gcongr
      _ = 1 := mul_one_div_cancel htR.ne'
  have hfrac : 1 - Real.exp (-1) ≤
      (1 - Real.exp (-1)) / ((t : ℝ) * (1 - Real.exp (-1 / (t : ℝ)))) :=
    (le_div_iff₀ (mul_pos htR h1et)).mpr (mul_le_of_le_one_right h1e.le ht_mul_le)
  have hhalf : (1 / 2 : ℝ) ≤ (1 + Real.exp (-(s : ℝ) / (t : ℝ))) / 2 := by
    linarith [Real.exp_pos (-(s : ℝ) / (t : ℝ))]
  calc (1 - Real.exp (-1)) / 2 = (1 / 2) * (1 - Real.exp (-1)) := by ring
    _ ≤ discreteLaplaceAcceptProb s t := mul_le_mul hhalf hfrac h1e.le (by positivity)

private theorem sign_branch_apply_some (y : ℕ) (z : ℤ) :
    ((uniformOfFintype Bool).bind fun b =>
      if b && y == 0 then PMF.pure (none : Option ℤ)
      else PMF.pure (some (if b then -(y : ℤ) else (y : ℤ)))) (some z) =
      if z.natAbs = y then ENNReal.ofReal (1 / 2) else 0 := by
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Option.some.injEq]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2]
  by_cases hy0 : y = 0
  · subst hy0
    simp only [beq_self_eq_true, ↓reduceIte, PMF.pure_apply, reduceCtorEq, mul_zero, zero_add,
      Nat.cast_zero]
    by_cases hz : z = 0
    · subst hz
      simp
    · simp [hz, Int.natAbs_eq_zero]
  · simp only [beq_iff_eq, hy0, ↓reduceIte, PMF.pure_apply, Option.some.injEq]
    by_cases hzy : z.natAbs = y
    · rw [ite_eq_left hzy]
      have hz0 : z ≠ 0 := by
        intro h
        subst h
        exact hy0 hzy.symm
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · have hneg : z = -(y : ℤ) := by omega
        have hpos : z ≠ (y : ℤ) := by omega
        rw [ite_eq_left hneg, ite_eq_right hpos, mul_one, mul_zero, add_zero]
      · have hpos : z = (y : ℤ) := by omega
        have hneg : z ≠ -(y : ℤ) := by omega
        rw [ite_eq_right hneg, ite_eq_left hpos, mul_zero, mul_one, zero_add]
    · have h1 : z ≠ -(y : ℤ) := fun h => hzy (by rw [h, Int.natAbs_neg, Int.natAbs_natCast])
      have h2' : z ≠ (y : ℤ) := fun h => hzy (by rw [h, Int.natAbs_natCast])
      simp [hzy, h1, h2']

private theorem discreteLaplaceStep_apply_some {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (z : ℤ) :
    discreteLaplaceStep s t ht (some z) =
      ENNReal.ofReal (discreteLaplaceAcceptProb s t) *
        discreteLaplace ((t : ℝ) / (s : ℝ)) (by positivity) z := by
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have het_lt : Real.exp (-1 / (t : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htR)
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1et_pos : 0 < 1 - Real.exp (-1 / (t : ℝ)) := sub_pos.mpr het_lt
  set pD : ℝ := (1 - Real.exp (-1)) / ((t : ℝ) * (1 - Real.exp (-1 / (t : ℝ))))
  have hpD_pos : 0 < pD := by positivity
  rw [discreteLaplaceStep, PMF.bind_apply, Cslib.Probability.tsum_option_eq]
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
  simp_rw [discreteLaplaceGeomStep_apply_some ht, sign_branch_apply_some]
  have hfact35 := congrArg (fun ν : PMF ℕ => ν z.natAbs)
    (geometric_map_div (Real.exp_pos (-1 / (t : ℝ))).le het_lt hs)
  rw [PMF.map_apply, geometric_apply] at hfact35
  have hpull :
      (∑' x : ℕ, ENNReal.ofReal pD *
          geometric (Real.exp (-1 / (t : ℝ))) (Real.exp_pos _).le het_lt x *
          (if z.natAbs = x / s then ENNReal.ofReal (1 / 2) else 0)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal pD *
          ENNReal.ofReal ((1 - Real.exp (-1 / (t : ℝ)) ^ s) *
            (Real.exp (-1 / (t : ℝ)) ^ s) ^ z.natAbs) := by
    rw [← hfact35, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : z.natAbs = x / s
    · simp only [hx, ↓reduceIte]
      ring
    · simp [hx]
  rw [hpull, discreteLaplace_eq_twoSidedGeometric, twoSidedGeometric_apply]
  have hpow_le : Real.exp (-1 / (t : ℝ)) ^ s ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le het_lt.le
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by
      have hge := discreteLaplaceAcceptProb_ge (s := s) ht
      linarith)]
  congr 1
  have hpow_s : Real.exp (-1 / (t : ℝ)) ^ s = Real.exp (-(s : ℝ) / (t : ℝ)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hdiv_ts : -1 / ((t : ℝ) / (s : ℝ)) = -(s : ℝ) / (t : ℝ) := by
    field_simp [htR.ne', hsR.ne']
  rw [hpow_s, hdiv_ts]
  have h1p : 1 + Real.exp (-(s : ℝ) / (t : ℝ)) ≠ 0 := by positivity
  dsimp only [discreteLaplaceAcceptProb, pD]
  field_simp [h1p]

/-- **Exact acceptance probability of Algorithm 2** ([CanonneKamathSteinke2020, §5.2, p. 33]):
`1 - discreteLaplaceStep s t ht none = ENNReal.ofReal (discreteLaplaceAcceptProb s t)`. -/
theorem discreteLaplaceStep_one_sub_none {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    1 - discreteLaplaceStep s t ht none = ENNReal.ofReal (discreteLaplaceAcceptProb s t) := by
  rw [← tsum_some_eq_one_sub_none]
  simp_rw [discreteLaplaceStep_apply_some hs ht, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- **Universal acceptance-probability lower bound for Algorithm 2**
([CanonneKamathSteinke2020, §5.2, p. 33]): every outer iteration accepts with probability at least
`(1 - exp (-1)) / 2`. -/
theorem discreteLaplaceStep_acceptProb_ge {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ENNReal.ofReal ((1 - Real.exp (-1)) / 2) ≤
      (discreteLaplaceStep s t ht).toOuterMeasure {o : Option ℤ | o.isSome} := by
  rw [toOuterMeasure_isSome_eq_one_sub_none, discreteLaplaceStep_one_sub_none hs ht]
  exact ENNReal.ofReal_le_ofReal (discreteLaplaceAcceptProb_ge ht)

/-- Every outer iteration of Algorithm 2 rejects with probability strictly less than `1`. -/
theorem discreteLaplaceStep_none_lt_one {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    discreteLaplaceStep s t ht none < 1 := by
  have hpos : (0 : ℝ≥0∞) < 1 - discreteLaplaceStep s t ht none := by
    rw [discreteLaplaceStep_one_sub_none hs ht, ENNReal.ofReal_pos]
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos)
      (discreteLaplaceAcceptProb_ge ht)
  exact tsub_pos_iff_lt.mp hpos

/-- Algorithm 2 exact discrete Laplace sampler `Lap_ℤ(t / s)` [CanonneKamathSteinke2020, §5.2]
via exact Las Vegas rejection sampling (`rejectionSample`) over `discreteLaplaceStep`. -/
@[expose] noncomputable def discreteLaplaceSampler (s t : ℕ) (hs : 0 < s) (ht : 0 < t) : PMF ℤ :=
  rejectionSample (discreteLaplaceStep s t ht) (discreteLaplaceStep_none_lt_one hs ht)

/-- **Exactness of Algorithm 2** ([CanonneKamathSteinke2020, §5.2, Proposition 34]):
for all positive integers `s, t : ℕ`, `discreteLaplaceSampler s t hs ht = discreteLaplace (t / s)`.
-/
theorem discreteLaplaceSampler_eq_discreteLaplace {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    discreteLaplaceSampler s t hs ht = discreteLaplace ((t : ℝ) / (s : ℝ)) (by positivity) := by
  ext z
  rw [discreteLaplaceSampler, rejectionSample_apply, discreteLaplaceStep_apply_some hs ht z,
    discreteLaplaceStep_one_sub_none hs ht, div_eq_mul_inv, mul_comm, ← mul_assoc]
  have hpos : 0 < discreteLaplaceAcceptProb s t :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos)
      (discreteLaplaceAcceptProb_ge ht)
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **Expected outer-loop iterations of Algorithm 2** ([CanonneKamathSteinke2020, §5.2, p. 33]):
the expected number of outer iterations of `rejectionTrialLoop (discreteLaplaceStep s t ht)` is
at most `2 / (1 - exp (-1)) < 16 / 5`. -/
theorem discreteLaplaceSampler_tsum_trials_lt {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (∑' p : ℕ × Option ℤ, (rejectionTrialLoop (discreteLaplaceStep s t ht) p).toReal *
        (p.1 : ℝ)) < 16 / 5 := by
  rw [rejectionTrialLoop_tsum_trials _ (discreteLaplaceStep_none_lt_one hs ht)]
  have hacc_pos : 0 < discreteLaplaceAcceptProb s t :=
    lt_of_lt_of_le (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos)
      (discreteLaplaceAcceptProb_ge ht)
  have hsub : 1 - (discreteLaplaceStep s t ht none).toReal = discreteLaplaceAcceptProb s t := by
    have h1 := discreteLaplaceStep_one_sub_none hs ht
    ennreal_to_real at h1
    simpa only [max_eq_left hacc_pos.le] using h1
  rw [hsub]
  have h1e_gt : (63 / 100 : ℝ) < 1 - Real.exp (-1) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < 37 / 100 :=
      (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
    linarith
  have hacc_gt : (5 / 16 : ℝ) < discreteLaplaceAcceptProb s t :=
    lt_of_lt_of_le (by linarith) (discreteLaplaceAcceptProb_ge ht)
  rw [inv_lt_comm₀ hacc_pos (by norm_num)]
  linarith

/-- **Zero-slack `(ε, 0)`-differential privacy for Algorithm 2:** adding exact
`discreteLaplaceSampler s t hs ht` noise to an integer-valued query `q` of sensitivity `Δ`
satisfies `(Δ * s / t, 0)`-DP. -/
theorem differentiallyPrivate_addNoise_discreteLaplaceSampler {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ : ℝ} (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ)
    {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    DifferentiallyPrivate Adj (addNoise q (discreteLaplaceSampler s t hs ht))
      (Δ * (s : ℝ) / (t : ℝ)) 0 := by
  rw [discreteLaplaceSampler_eq_discreteLaplace hs ht]
  refine DifferentiallyPrivate.addNoise hq fun z d hd => ?_
  simpa only [div_div_eq_mul_div] using
    discreteLaplace_apply_le ((t : ℝ) / (s : ℝ)) (by positivity) z d hd

end Algorithm2

/-! ### Algorithm 3: Sampling from a Discrete Gaussian `N_ℤ(0, σ²)` -/

section Algorithm3

/-- One outer-loop attempt of Algorithm 3 [CanonneKamathSteinke2020, §5.3] for `σ > 0`:
sets `t = ⌊σ⌋₊ + 1`, draws `Y ← discreteLaplaceSampler 1 t`, and accepts `Y` with probability
`bernoulliExpSampler ((|Y| - σ² / t)² / (2 σ²))`. -/
@[expose] noncomputable def discreteGaussianStep (σ : ℝ) (hσ : 0 < σ) : PMF (Option ℤ) :=
  let t : ℕ := ⌊σ⌋₊ + 1
  (discreteLaplaceSampler 1 t one_pos (Nat.succ_pos _)).bind fun y =>
    (bernoulliExpSampler (((|(y : ℝ)| - σ ^ 2 / (t : ℝ)) ^ 2) / (2 * σ ^ 2))
      (by positivity)).map fun c => if c then some y else none

/-- Exact per-iteration acceptance probability of Algorithm 3 [CanonneKamathSteinke2020, §5.3,
p. 34] with `t = ⌊σ⌋₊ + 1`. -/
@[expose] noncomputable def discreteGaussianAcceptProb (σ : ℝ) : ℝ :=
  let t : ℕ := ⌊σ⌋₊ + 1
  (1 - Real.exp (-1 / (t : ℝ))) / (1 + Real.exp (-1 / (t : ℝ))) *
    Real.exp (-σ ^ 2 / (2 * (t : ℝ) ^ 2)) *
    ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))

private theorem discreteGaussianStep_apply_some {σ : ℝ} (hσ : 0 < σ) (y : ℤ) :
    discreteGaussianStep σ hσ (some y) =
      ENNReal.ofReal (discreteGaussianAcceptProb σ) * discreteGaussian σ hσ 0 y := by
  set t : ℕ := ⌊σ⌋₊ + 1
  have ht : 0 < t := Nat.succ_pos _
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hZ : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    simpa only [sub_zero] using discreteGaussian_norm_pos hσ 0
  rw [discreteGaussianStep, PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, reduceCtorEq, add_zero, bernoulliExpSampler_eq_coin, coin_apply]
    rw [discreteLaplaceSampler_eq_discreteLaplace, discreteLaplace_eq_twoSidedGeometric,
      twoSidedGeometric_apply, Nat.cast_one, div_one, discreteGaussian_apply]
    simp_rw [sub_zero]
    rw [← ENNReal.ofReal_div_of_pos hZ]
    have h1et : 0 < 1 - Real.exp (-1 / (t : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htR))
    have hacc_pos : 0 < discreteGaussianAcceptProb σ := by
      dsimp only [discreteGaussianAcceptProb]
      positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hacc_pos.le]
    congr 1
    rw [← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs, mul_assoc, ← Real.exp_add]
    have hcomp :
        |(y : ℝ)| * (-1 / (t : ℝ)) + -((|(y : ℝ)| - σ ^ 2 / (t : ℝ)) ^ 2 / (2 * σ ^ 2)) =
          -σ ^ 2 / (2 * (t : ℝ) ^ 2) + -(y : ℝ) ^ 2 / (2 * σ ^ 2) := by
      have habs2 : |(y : ℝ)| ^ 2 = (y : ℝ) ^ 2 := sq_abs _
      field_simp [hσ.ne', htR.ne']
      nlinarith [habs2]
    dsimp only [discreteGaussianAcceptProb]
    rw [hcomp, Real.exp_add]
    dsimp only [t]
    have hcancel : ∀ a b c d : ℝ, d ≠ 0 → a * (b * c) = a * b * d * (c / d) := fun a b c d hd => by
      field_simp [hd]
    exact hcancel _ _ _ _ hZ.ne'
  · intro w hw
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [hw.symm]

/-- Lower bound `1 ≤ Z` and Poisson lower bound `√(2 π) * σ ≤ Z` for the discrete Gaussian
normalizing sum ([CanonneKamathSteinke2020, Fact 19]). -/
private theorem discreteGaussian_norm_ge_max {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) ∧
      Real.sqrt (2 * Real.pi) * σ ≤ ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
  have hmass : (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) =
      ZLattice.gaussianMass ZLattice.intLatticeReal (σ * Real.sqrt (2 * Real.pi)) 0 := by
    simpa only [sub_zero] using discreteGaussian_norm_eq_gaussianMass σ 0
  have hsum : Summable fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    have h := ZLattice.summable_gaussianWeight ZLattice.intLatticeReal
      (σ * Real.sqrt (2 * Real.pi)) (by positivity) 0
    rw [← ZLattice.intLatticeRealEquiv.toEquiv.summable_iff] at h
    refine h.congr fun z => ?_
    dsimp only [Function.comp_apply]
    have he : ZLattice.intLatticeRealEquiv.toEquiv z = ZLattice.intLatticeRealEquiv z := rfl
    rw [he, ZLattice.coe_intLatticeRealEquiv, sub_zero]
    unfold ProbabilityTheory.gaussianWeight
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.norm_eq_abs, sq_abs]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hσ.ne']
  refine ⟨?_, ?_⟩
  · have h0 := hsum.le_tsum (0 : ℤ) fun z _ => (Real.exp_pos _).le
    simpa using h0
  · rw [hmass]
    have hlb := Cslib.ForMathlib.ZLattice.div_covolume_le_gaussianMass_zero
      ZLattice.intLatticeReal (σ * Real.sqrt (2 * Real.pi)) (by positivity)
    rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hlb
    exact (mul_comm (Real.sqrt (2 * Real.pi)) σ).le.trans hlb

private theorem one_sub_exp_div_one_add_exp_ge {x : ℝ} (hx : 0 < x) :
    (2 * x + 1) / (4 * x ^ 2 + 2 * x + 1) ≤
      (1 - Real.exp (-1 / x)) / (1 + Real.exp (-1 / x)) := by
  have he_eq : (1 - Real.exp (-1 / x)) / (1 + Real.exp (-1 / x)) =
      (Real.exp (1 / x) - 1) / (Real.exp (1 / x) + 1) := by
    rw [neg_div, Real.exp_neg]
    field_simp [(Real.exp_pos (1 / x)).ne']
  rw [he_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left
    (Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 1 / x))
    (show (0 : ℝ) ≤ 2 * x ^ 2 by positivity)
  have h2 : 2 * x ^ 2 * (1 + 1 / x + (1 / x) ^ 2 / 2) = 2 * x ^ 2 + 2 * x + 1 := by
    field_simp [hx.ne']
  nlinarith

/-- **Universal acceptance-probability lower bound `> 0.29` for Algorithm 3**
([CanonneKamathSteinke2020, §5.3, p. 34]): for every `σ > 0`,
`29 / 100 < discreteGaussianAcceptProb σ`. -/
theorem discreteGaussianAcceptProb_gt {σ : ℝ} (hσ : 0 < σ) :
    (29 / 100 : ℝ) < discreteGaussianAcceptProb σ := by
  set t : ℕ := ⌊σ⌋₊ + 1
  have htR : (0 : ℝ) < (t : ℝ) := by positivity
  have hσ_lt_t : σ < (t : ℝ) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one σ
  have ht_sub_le : (t : ℝ) - 1 ≤ σ := by
    simpa only [t, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using Nat.floor_le hσ.le
  obtain ⟨hZ1, hZpi⟩ := discreteGaussian_norm_ge_max hσ
  have hsqrt2pi : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d2])
  have hexp_ge_half : (60 / 100 : ℝ) < Real.exp (-σ ^ 2 / (2 * (t : ℝ) ^ 2)) := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have hehalf : (60 / 100 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr
        (by nlinarith [Real.exp_pos (1 / 2 : ℝ), hsq, Real.exp_one_lt_d9])
    have hratio : σ ^ 2 / (2 * (t : ℝ) ^ 2) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) two_pos).mpr (by nlinarith [hσ_lt_t])
    refine lt_of_lt_of_le hehalf (Real.exp_le_exp.mpr ?_)
    rw [neg_div]
    linarith
  dsimp only [discreteGaussianAcceptProb]
  change (29 / 100 : ℝ) < (1 - Real.exp (-1 / (t : ℝ))) / (1 + Real.exp (-1 / (t : ℝ))) *
    Real.exp (-σ ^ 2 / (2 * (t : ℝ) ^ 2)) * ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))
  by_cases hσ1 : σ < 1
  · have ht1 : (t : ℝ) = 1 := by simp [t, Nat.floor_eq_zero.mpr hσ1]
    rw [ht1, div_one, one_pow, mul_one]
    have hlap1 : (45 / 100 : ℝ) < (1 - Real.exp (-1)) / (1 + Real.exp (-1)) := by
      have he1 : Real.exp (-1) < 37 / 100 := by
        rw [Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have htail : (3 / 4 : ℝ) ≤ Real.exp (-σ ^ 2 / 2) *
        ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
      by_cases hσh : σ < 1 / 2
      · nlinarith [hZ1, Real.add_one_le_exp (-σ ^ 2 / 2), show σ ^ 2 < 1 / 4 by nlinarith]
      · push Not at hσh
        nlinarith [lt_of_lt_of_le (by nlinarith : (5 / 4 : ℝ) < Real.sqrt (2 * Real.pi) * σ) hZpi,
          show (60 / 100 : ℝ) < Real.exp (-σ ^ 2 / 2) by
            simpa only [ht1, one_pow, mul_one] using hexp_ge_half]
    nlinarith [mul_assoc ((1 - Real.exp (-1)) / (1 + Real.exp (-1))) (Real.exp (-σ ^ 2 / 2))
      (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)))]
  · push Not at hσ1
    have hfl : (1 : ℕ) ≤ ⌊σ⌋₊ := Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ σ)
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
      simp only [t]
      cast_linarith [hfl]
    have hZ_gt : (5 / 2 : ℝ) * ((t : ℝ) - 1) < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) :=
      lt_of_lt_of_le (by nlinarith) hZpi
    have hratio : (5 / 21 : ℝ) ≤
        (2 * (t : ℝ) + 1) / (4 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1) * ((t : ℝ) - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (t : ℝ) - 2 by linarith)
        (show (0 : ℝ) ≤ 22 * (t : ℝ) + 13 by positivity)]
    have h1et_pos : 0 < (1 - Real.exp (-1 / (t : ℝ))) / (1 + Real.exp (-1 / (t : ℝ))) :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htR)))
        (by positivity)
    have hstep := mul_le_mul (one_sub_exp_div_one_add_exp_ge htR) hZ_gt.le (by linarith) h1et_pos.le
    nlinarith [hexp_ge_half, hratio, hstep]

/-- **Exact acceptance probability of Algorithm 3** ([CanonneKamathSteinke2020, §5.3, p. 34]):
`1 - discreteGaussianStep σ hσ none = ENNReal.ofReal (discreteGaussianAcceptProb σ)`. -/
theorem discreteGaussianStep_one_sub_none {σ : ℝ} (hσ : 0 < σ) :
    1 - discreteGaussianStep σ hσ none = ENNReal.ofReal (discreteGaussianAcceptProb σ) := by
  rw [← tsum_some_eq_one_sub_none]
  simp_rw [discreteGaussianStep_apply_some hσ, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- **Universal acceptance-probability lower bound for Algorithm 3**
([CanonneKamathSteinke2020, §5.3, p. 34]): every outer iteration accepts with probability strictly
greater than `29 / 100`. -/
theorem discreteGaussianStep_acceptProb_gt {σ : ℝ} (hσ : 0 < σ) :
    ENNReal.ofReal (29 / 100) <
      (discreteGaussianStep σ hσ).toOuterMeasure {o : Option ℤ | o.isSome} := by
  rw [toOuterMeasure_isSome_eq_one_sub_none, discreteGaussianStep_one_sub_none hσ]
  have hgt := discreteGaussianAcceptProb_gt hσ
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) hgt)).mpr hgt

/-- Every outer iteration of Algorithm 3 rejects with probability strictly less than `1`. -/
theorem discreteGaussianStep_none_lt_one {σ : ℝ} (hσ : 0 < σ) :
    discreteGaussianStep σ hσ none < 1 := by
  have hpos : (0 : ℝ≥0∞) < 1 - discreteGaussianStep σ hσ none := by
    rw [discreteGaussianStep_one_sub_none hσ, ENNReal.ofReal_pos]
    exact lt_trans (by norm_num) (discreteGaussianAcceptProb_gt hσ)
  exact tsub_pos_iff_lt.mp hpos

/-- Algorithm 3 exact discrete Gaussian sampler `N_ℤ(0, σ²)` [CanonneKamathSteinke2020, §5.3]
via exact Las Vegas rejection sampling (`rejectionSample`) over `discreteGaussianStep`. -/
@[expose] noncomputable def discreteGaussianSampler (σ : ℝ) (hσ : 0 < σ) : PMF ℤ :=
  rejectionSample (discreteGaussianStep σ hσ) (discreteGaussianStep_none_lt_one hσ)

/-- **Exactness of Algorithm 3** ([CanonneKamathSteinke2020, §5.3, Theorem 32]):
for every `σ > 0`, `discreteGaussianSampler σ hσ = discreteGaussian σ hσ 0`. -/
theorem discreteGaussianSampler_eq_discreteGaussian {σ : ℝ} (hσ : 0 < σ) :
    discreteGaussianSampler σ hσ = discreteGaussian σ hσ 0 := by
  ext y
  rw [discreteGaussianSampler, rejectionSample_apply, discreteGaussianStep_apply_some hσ y,
    discreteGaussianStep_one_sub_none hσ, div_eq_mul_inv, mul_comm, ← mul_assoc]
  have hpos : 0 < discreteGaussianAcceptProb σ :=
    lt_trans (by norm_num) (discreteGaussianAcceptProb_gt hσ)
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- **Expected outer-loop iterations of Algorithm 3** ([CanonneKamathSteinke2020, §5.3, p. 34]):
the expected number of outer iterations of `rejectionTrialLoop (discreteGaussianStep σ hσ)` is
strictly less than `100 / 29` (`< 3.45`). -/
theorem discreteGaussianSampler_tsum_trials_lt {σ : ℝ} (hσ : 0 < σ) :
    (∑' p : ℕ × Option ℤ, (rejectionTrialLoop (discreteGaussianStep σ hσ) p).toReal *
        (p.1 : ℝ)) < 100 / 29 := by
  rw [rejectionTrialLoop_tsum_trials _ (discreteGaussianStep_none_lt_one hσ)]
  have hgt := discreteGaussianAcceptProb_gt hσ
  have hsub : 1 - (discreteGaussianStep σ hσ none).toReal = discreteGaussianAcceptProb σ := by
    have h1 := discreteGaussianStep_one_sub_none hσ
    ennreal_to_real at h1
    exact h1
  rw [hsub]
  rw [inv_lt_comm₀ (lt_trans (by norm_num) hgt) (by norm_num)]
  linarith

/-- **Zero-slack zCDP for Algorithm 3:** adding exact `discreteGaussianSampler σ hσ` noise to an
integer-valued query `q` of sensitivity `Δ` satisfies `(Δ² / (2 σ²))`-zCDP. -/
theorem zeroConcentratedDP_addNoise_discreteGaussianSampler {D : Type*} {Adj : D → D → Prop}
    {q : D → ℤ} {Δ σ : ℝ} (hσ : 0 < σ) (hq : Sensitivity Adj (fun x => (q x : ℝ)) Δ) :
    ZeroConcentratedDP Adj (addNoise q (discreteGaussianSampler σ hσ)) (Δ ^ 2 / (2 * σ ^ 2)) := by
  rw [discreteGaussianSampler_eq_discreteGaussian hσ]
  exact zeroConcentratedDP_addNoise_discreteGaussian hσ hq

/-- **Zero-slack exact `(ε, δ)`-DP for Algorithm 3:** adding exact `discreteGaussianSampler σ hσ`
noise to an integer-valued query `q` of positive integer sensitivity `Δ : ℕ` satisfies
`(ε, discreteGaussianDelta σ hσ Δ hΔ ε)`-DP ([CanonneKamathSteinke2020, Theorem 7 + Theorem 32]). -/
theorem differentiallyPrivate_addNoise_discreteGaussianSampler_exact {D : Type*}
    {Adj : D → D → Prop} {q : D → ℤ} {σ : ℝ} (hσ : 0 < σ) {Δ : ℕ} (hΔ : 0 < Δ)
    (hq : Sensitivity Adj (fun x => (q x : ℝ)) (Δ : ℝ)) (ε : ℝ) :
    DifferentiallyPrivate Adj (addNoise q (discreteGaussianSampler σ hσ)) ε
      (discreteGaussianDelta σ hσ Δ hΔ ε) := by
  rw [discreteGaussianSampler_eq_discreteGaussian hσ]
  exact differentiallyPrivate_addNoise_discreteGaussian_exact hσ hΔ hq ε

end Algorithm3

/-! ### Non-vacuous closed witnesses -/

section Witnesses

-- 1. Algorithm 1 at `γ = 3 / 2 > 1` (exercising the recursive `γ > 1` branch) and boundary `γ = 0`.
private example :
    bernoulliExpSampler (3 / 2) (by norm_num) true = ENNReal.ofReal (Real.exp (-(3 / 2))) ∧
    (∑' p : Bool × ℕ,
      (bernoulliExpSamplerWithCalls (3 / 2) (by norm_num) p).toReal * (p.2 : ℝ)) ≤
      (1 - Real.exp (-1))⁻¹ ∧
    bernoulliExpSampler 0 le_rfl = PMF.pure true := by
  refine ⟨?_, bernoulliExpSamplerWithCalls_tsum_calls_le (by norm_num), ?_⟩
  · rw [bernoulliExpSampler_eq_coin, coin_apply]
    rfl
  · rw [bernoulliExpSampler_eq_coin]
    ext b
    cases b <;> simp [coin_apply, PMF.pure_apply]

-- 2. Algorithm 2 at `s = 2, t = 3` (`Lap_ℤ(3 / 2)`): exact law, expected trials `< 16 / 5`,
--    and zero-slack `(2 / 3, 0)`-DP on an `n = 2` Hamming-adjacent counting query.
private example :
    let q : (Fin 2 → Bool) → ℤ := fun x => (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    discreteLaplaceSampler 2 3 (by norm_num) (by norm_num) =
      discreteLaplace ((3 : ℝ) / 2) (by norm_num) ∧
    (∑' p : ℕ × Option ℤ,
      (rejectionTrialLoop (discreteLaplaceStep 2 3 (by norm_num)) p).toReal *
        (p.1 : ℝ)) < 16 / 5 ∧
    DifferentiallyPrivate (HammingAdjacent (ι := Fin 2) (X := Bool))
      (addNoise q (discreteLaplaceSampler 2 3 (by norm_num) (by norm_num)))
      (1 * (2 : ℝ) / (3 : ℝ)) 0 := by
  intro q
  have hq : Sensitivity (HammingAdjacent (ι := Fin 2) (X := Bool)) (fun x => (q x : ℝ)) 1 := by
    intro x y hsub
    by_cases h0 : x 0 = y 0
    · cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp [q, h0, hx1, hy1]
    · have h1 : x 1 = y 1 := by
        by_contra h1ne
        exact (by decide : (0 : Fin 2) ≠ 1) (hsub h0 h1ne)
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp [q, h1, hx0, hy0]
  exact ⟨by simpa only [Nat.cast_ofNat] using
      discreteLaplaceSampler_eq_discreteLaplace (s := 2) (t := 3) (by norm_num) (by norm_num),
    discreteLaplaceSampler_tsum_trials_lt (s := 2) (t := 3) (by norm_num) (by norm_num),
    differentiallyPrivate_addNoise_discreteLaplaceSampler hq (by norm_num) (by norm_num)⟩

-- 3. Algorithm 3 at `σ = 1` (`N_ℤ(0, 1)`): exact law, expected trials `< 100 / 29`,
--    zero-slack `1 / 2`-zCDP, and CKS20 Theorem 7 exact `(1, δ)`-DP on an `n = 2` counting query.
private example :
    let q : (Fin 2 → Bool) → ℤ := fun x => (if x 0 then 1 else 0) + (if x 1 then 1 else 0)
    discreteGaussianSampler 1 one_pos = discreteGaussian 1 one_pos 0 ∧
    (∑' p : ℕ × Option ℤ,
      (rejectionTrialLoop (discreteGaussianStep 1 one_pos) p).toReal * (p.1 : ℝ)) < 100 / 29 ∧
    ZeroConcentratedDP (HammingAdjacent (ι := Fin 2) (X := Bool))
      (addNoise q (discreteGaussianSampler 1 one_pos)) (1 ^ 2 / (2 * 1 ^ 2)) ∧
    DifferentiallyPrivate (HammingAdjacent (ι := Fin 2) (X := Bool))
      (addNoise q (discreteGaussianSampler 1 one_pos)) 1
      (discreteGaussianDelta 1 one_pos 1 one_pos 1) := by
  intro q
  have hq : Sensitivity (HammingAdjacent (ι := Fin 2) (X := Bool)) (fun x => (q x : ℝ)) 1 := by
    intro x y hsub
    by_cases h0 : x 0 = y 0
    · cases hx1 : x 1 <;> cases hy1 : y 1 <;> simp [q, h0, hx1, hy1]
    · have h1 : x 1 = y 1 := by
        by_contra h1ne
        exact (by decide : (0 : Fin 2) ≠ 1) (hsub h0 h1ne)
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp [q, h1, hx0, hy0]
  exact ⟨discreteGaussianSampler_eq_discreteGaussian one_pos,
    discreteGaussianSampler_tsum_trials_lt one_pos,
    zeroConcentratedDP_addNoise_discreteGaussianSampler one_pos hq,
    differentiallyPrivate_addNoise_discreteGaussianSampler_exact one_pos one_pos
      (by simpa only [Nat.cast_one] using hq) 1⟩

end Witnesses

end Cslib.Privacy
