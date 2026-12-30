/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Measure
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Probability.Divergence.Renyi.Gaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Gaussian Rényi DP, zCDP, and the analytic Gaussian mechanism

This module formalizes zero-concentrated differential privacy (zCDP) and the exact
`(ε, δ)`-differential privacy characterization of the continuous Gaussian mechanism over
`ProbabilityTheory.gaussianReal` and its finite-dimensional isotropic products `Measure.pi`.

* **Gaussian zCDP:** Using the exact Gaussian Rényi divergence formulas for finite orders `α > 1`
  from `CslibFrontier.Probability.Divergence.Renyi.Gaussian` (`Probability.renyiDiv_gaussianReal`,
  `Probability.renyiDiv_pi_gaussianReal`, `Probability.renyiDiv_pi_gaussianReal_const`,
  [Mironov2017, Proposition 7, p. 8; BunSteinke2016, Lemmas 2.4–2.5, p. 13]), releasing a query of
  sensitivity `Δ` with 1-D or isotropic multivariate Gaussian noise of variance `v ≠ 0` satisfies
  `(Δ² / (2 * v))`-zCDP (`measureZeroConcentratedDP_gaussianReal`,
  `measureZeroConcentratedDP_pi_gaussianReal`,
  `measureZeroConcentratedDP_pi_gaussianReal_isotropic`, [BunSteinke2016, Proposition 1.6 and
  Lemmas 2.4–2.5; Mironov2017, Corollary 3]), which in turn converts to `(ε, δ)`-DP for all `ε`
  via `MeasureZeroConcentratedDP.measureDifferentiallyPrivate_sharp` and
  `MeasureZeroConcentratedDP.measureDifferentiallyPrivate`.
* **Analytic Gaussian mechanism ([BalleWang2018]):** For isotropic multivariate Gaussian outputs
  `N(m₀, v I)` and `N(m₁, v I)` (`v ≠ 0`), the affine log-likelihood ratio `gaussianLogLikelihood`
  gives the exact Radon–Nikodym density (`pi_gaussianReal_eq_withDensity_logLikelihood`) and has
  exact law `N(η, 2η)` under `N(m₀, v I)` and `N(-η, 2η)` under `N(m₁, v I)` where
  `η = ‖m₀ - m₁‖₂² / (2 * v)` (`map_gaussianLogLikelihood_left`, `map_gaussianLogLikelihood_right`,
  [BalleWang2018, Lemma 3, pp. 3, 16–17]), yielding the standard Gaussian CDF tail formulas
  (`pi_gaussianReal_logLikelihood_ge_left`, `pi_gaussianReal_logLikelihood_ge_right`,
  [BalleWang2018, Lemma 6, eqs. (4)–(5)]). Combining the exact threshold characterization
  (`measure_apply_le_ofReal_iff_of_withDensity`, [BalleWang2018, Theorem 5]) with strict
  monotonicity of `analyticGaussianDelta ε D σ` on `D > 0`
  (`strictMonoOn_analyticGaussianDelta`, [BalleWang2018, Lemma 7]) gives both
  sufficiency for upper bounds on `ℓ₂`-sensitivity
  (`measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le`) and the exact
  necessary-and-sufficient characterization for a query with exact global `ℓ₂`-sensitivity
  `Δ = sSup {‖q x - q y‖₂ | Adj x y} > 0`
  (`measureDifferentiallyPrivate_pi_gaussianReal_iff_analyticGaussianDelta_le`,
  [BalleWang2018, Theorem 8, eq. (6)]). Specializing to `ε = 0` recovers `(0, δ)`-DP at
  `σ = Δ / (2 δ)` (`analyticGaussianDelta_zero_le`,
  `measureDifferentiallyPrivate_pi_gaussianReal_zero`, [BalleWang2018, Theorem 2]).

As in `Laplace.lean`, these are exact analytic measures (`ProbabilityTheory.gaussianReal` and
`Measure.pi`); numerical root-finding (Algorithm 1 / Theorem 9) and finite-precision floating-point
implementations are not modelled here.

## Main definitions

* `Cslib.Privacy.gaussianLogLikelihood`: affine log-likelihood ratio between isotropic Gaussian
  product measures of equal variance `v`.
* `Cslib.Privacy.analyticGaussianDelta`: exact Gaussian hockey-stick excess
  `Φ(D / (2 σ) - ε σ / D) - exp ε · Φ(-D / (2 σ) - ε σ / D)` [BalleWang2018, eq. (6)].

## Main results

* `Cslib.Privacy.measureZeroConcentratedDP_gaussianReal`,
  `Cslib.Privacy.measureZeroConcentratedDP_pi_gaussianReal`,
  `Cslib.Privacy.measureZeroConcentratedDP_pi_gaussianReal_isotropic`: 1-D, weighted, and isotropic
  multivariate continuous Gaussian zCDP mechanisms [BunSteinke2016, Proposition 1.6 and Lemmas
  2.4–2.5; Mironov2017, Corollary 3].
* `Cslib.Privacy.pi_gaussianReal_eq_withDensity_logLikelihood`,
  `Cslib.Privacy.map_gaussianLogLikelihood_left`, `Cslib.Privacy.map_gaussianLogLikelihood_right`,
  `Cslib.Privacy.pi_gaussianReal_logLikelihood_ge_left`,
  `Cslib.Privacy.pi_gaussianReal_logLikelihood_ge_right`: density link, privacy-loss law, and CDF
  tail formulas [BalleWang2018, Lemmas 3 and 6].
* `Cslib.Privacy.hasDerivAt_analyticGaussianDelta`,
  `Cslib.Privacy.strictMonoOn_analyticGaussianDelta`: derivative and strict monotonicity in
  distance `D > 0` [BalleWang2018, Lemma 7].
* `Cslib.Privacy.pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le`,
  `Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le`,
  `Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_iff_analyticGaussianDelta_le`: exact
  analytic Gaussian `(ε, δ)`-DP characterization [BalleWang2018, Theorem 8].
* `Cslib.Privacy.analyticGaussianDelta_zero_le`,
  `Cslib.Privacy.measureDifferentiallyPrivate_pi_gaussianReal_zero`: `(0, δ)`-DP in the high-privacy
  regime `ε = 0` [BalleWang2018, Theorem 2].

## References

* [B. Balle and Y.-X. Wang, *Improving the Gaussian Mechanism for Differential Privacy: Analytical
  Calibration and Optimal Denoising*][BalleWang2018]
* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

public section

namespace Cslib.Privacy

section GaussianRenyiZCDP

/-- **1-D continuous Gaussian zCDP mechanism** [BunSteinke2016, Proposition 1.6, p. 7 and Lemma 2.4,
p. 13; Mironov2017, Corollary 3, p. 8]: releasing `gaussianReal (q x) v` (`v ≠ 0`) for a query `q`
of sensitivity at most `Δ` satisfies `(Δ² / (2 * v))`-zCDP (hence `(α, α * Δ² / (2 * v))`-RDP for
every `1 < α` via `MeasureZeroConcentratedDP.toRenyi`). -/
theorem measureZeroConcentratedDP_gaussianReal {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ} (hq : Sensitivity Adj q Δ) :
    MeasureZeroConcentratedDP Adj (fun x => gaussianReal (q x) v) (Δ ^ 2 / (2 * (v : ℝ))) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  rw [Probability.renyiDiv_gaussianReal hα (q x) (q y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (q x - q y) ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hq hxy) 2
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  rw [show Δ ^ 2 / (2 * (v : ℝ)) * α = α * Δ ^ 2 / (2 * (v : ℝ)) by ring]
  gcongr

/-- **Weighted multivariate continuous Gaussian zCDP mechanism:** releasing independent coordinates
`gaussianReal (q x i) (v i)` (`v i ≠ 0`) with weighted `ℓ₂`-sensitivity
`∑ i, (q x i - q y i)² / v i ≤ ε²` satisfies `(ε² / 2)`-zCDP. -/
theorem measureZeroConcentratedDP_pi_gaussianReal {D ι : Type*} [Fintype ι] {Adj : D → D → Prop}
    {q : D → ι → ℝ} {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) {ε : ℝ}
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 / (v i : ℝ) ≤ ε ^ 2) :
    MeasureZeroConcentratedDP Adj (fun x => Measure.pi fun i => gaussianReal (q x i) (v i))
      (ε ^ 2 / 2) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  rw [Probability.renyiDiv_pi_gaussianReal hα (q x) (q y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : ∑ i : ι, α * (q x i - q y i) ^ 2 / (2 * (v i : ℝ)) =
      (∑ i : ι, (q x i - q y i) ^ 2 / (v i : ℝ)) / 2 * α := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hle := hq hxy
  gcongr

/-- **Isotropic multivariate continuous Gaussian zCDP mechanism** [BunSteinke2016, Lemma 2.5,
p. 13]: releasing `Measure.pi fun i => gaussianReal (q x i) v` (`v ≠ 0`) for a query with
`ℓ₂`-sensitivity `∑ i, (q x i - q y i)² ≤ Δ²` satisfies `(Δ² / (2 * v))`-zCDP. -/
theorem measureZeroConcentratedDP_pi_gaussianReal_isotropic {D ι : Type*} [Fintype ι]
    {Adj : D → D → Prop} {q : D → ι → ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Δ : ℝ}
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 ≤ Δ ^ 2) :
    MeasureZeroConcentratedDP Adj (fun x => Measure.pi fun i => gaussianReal (q x i) v)
      (Δ ^ 2 / (2 * (v : ℝ))) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  rw [Probability.renyiDiv_pi_gaussianReal_const hα (q x) (q y) hv]
  refine ENNReal.ofReal_le_ofReal ?_
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  rw [show Δ ^ 2 / (2 * (v : ℝ)) * α = α * Δ ^ 2 / (2 * (v : ℝ)) by ring]
  have hle := hq hxy
  gcongr

end GaussianRenyiZCDP

section AnalyticGaussian

/-- The affine log-likelihood ratio `log (p_{m₀, v}(y) / p_{m₁, v}(y))` between two isotropic
Gaussian product measures `N(m₀, v I)` and `N(m₁, v I)` [BalleWang2018, §2.2 & Appendix A.1]. -/
@[expose] noncomputable def gaussianLogLikelihood {ι : Type*} [Fintype ι]
    (m₀ m₁ : ι → ℝ) (v : ℝ≥0) (y : ι → ℝ) : ℝ :=
  ∑ i, ((m₀ i - m₁ i) / (v : ℝ) * (y i - m₁ i) - (m₀ i - m₁ i) ^ 2 / (2 * (v : ℝ)))

/-- The exact Gaussian hockey-stick excess of [BalleWang2018, Theorem 8, eq. (6)]:
`Φ(D / (2 σ) - ε σ / D) - exp ε · Φ(-D / (2 σ) - ε σ / D)`, where `Φ = cdf (gaussianReal 0 1)`. -/
@[expose] noncomputable def analyticGaussianDelta (ε D σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (D / (2 * σ) - ε * σ / D) -
    Real.exp ε * cdf (gaussianReal 0 1) (-D / (2 * σ) - ε * σ / D)

/-- Measurability of the affine Gaussian log-likelihood ratio `gaussianLogLikelihood m₀ m₁ v`. -/
@[fun_prop]
theorem measurable_gaussianLogLikelihood {ι : Type*} [Fintype ι]
    (m₀ m₁ : ι → ℝ) (v : ℝ≥0) : Measurable (gaussianLogLikelihood m₀ m₁ v) := by
  unfold gaussianLogLikelihood
  exact Finset.measurable_sum _ fun i _ => by fun_prop

/-- Swapping the two means negates the Gaussian log-likelihood ratio. -/
theorem gaussianLogLikelihood_swap {ι : Type*} [Fintype ι]
    (m₀ m₁ : ι → ℝ) (v : ℝ≥0) (y : ι → ℝ) :
    gaussianLogLikelihood m₀ m₁ v y = -gaussianLogLikelihood m₁ m₀ v y := by
  unfold gaussianLogLikelihood
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp [hv]
    ring

/-- **Density representation of isotropic multivariate Gaussians** [BalleWang2018, §2.2]: for
`v ≠ 0`, `N(m₀, v I)` has Radon–Nikodym density `exp (gaussianLogLikelihood m₀ m₁ v y)` with
respect to `N(m₁, v I)`. -/
theorem pi_gaussianReal_eq_withDensity_logLikelihood {ι : Type*} [Fintype ι]
    (m₀ m₁ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i => gaussianReal (m₀ i) v) =
      (Measure.pi fun i => gaussianReal (m₁ i) v).withDensity
        fun y => ENNReal.ofReal (Real.exp (gaussianLogLikelihood m₀ m₁ v y)) := by
  let f : ι → ℝ → ℝ≥0∞ := fun i x =>
    ENNReal.ofReal (Real.exp ((m₀ i - m₁ i) / (v : ℝ) * (x - m₁ i) -
      (m₀ i - m₁ i) ^ 2 / (2 * (v : ℝ))))
  have hf : ∀ i, Measurable (f i) := fun i => by dsimp [f]; fun_prop
  have hcoord (i : ι) : gaussianReal (m₀ i) v = (gaussianReal (m₁ i) v).withDensity (f i) :=
    Probability.gaussianReal_eq_withDensity_exp (m₀ i) (m₁ i) hv
  have : ∀ i, SigmaFinite ((gaussianReal (m₁ i) v).withDensity (f i)) :=
    fun i => (hcoord i).symm ▸ inferInstance
  have hpi : Measure.pi (fun i => gaussianReal (m₀ i) v) =
      (Measure.pi fun i => gaussianReal (m₁ i) v).withDensity fun y => ∏ i, f i (y i) := by
    rw [← Measure.pi_withDensity hf]
    exact congrArg Measure.pi (funext hcoord)
  rw [hpi]
  congr 1
  funext y
  dsimp only [f]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  rfl

private theorem pi_gaussianReal_eq_map_std {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ℝ≥0) :
    (Measure.pi fun i => gaussianReal (m i) v) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun z i => m i + √(v : ℝ) * z i) := by
  have h1 (i : ι) :
      gaussianReal (m i) v = (gaussianReal 0 1).map (fun t => m i + √(v : ℝ) * t) := by
    have hmul : (gaussianReal 0 1).map (fun t => √(v : ℝ) * t) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    have hcomp : (fun t : ℝ => m i + √(v : ℝ) * t) =
        (fun t => m i + t) ∘ (fun t => √(v : ℝ) * t) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_const_add,
      zero_add]
  have (i : ι) : SigmaFinite ((gaussianReal 0 1).map (fun t => m i + √(v : ℝ) * t)) :=
    (h1 i).symm ▸ inferInstance
  rw [Measure.pi_map_pi (f := fun i t => m i + √(v : ℝ) * t) fun i => by fun_prop]
  exact congrArg Measure.pi (funext h1)

/-- **Gaussian privacy-loss law** [BalleWang2018, Lemma 3, pp. 3, 16–17]: under
`Y ~ N(m₀, v I)` (`v ≠ 0`), the log-likelihood ratio `gaussianLogLikelihood m₀ m₁ v Y` has law
`N(η, 2η)` where `η = (∑ i, (m₀ i - m₁ i)²) / (2 * v)`. -/
theorem map_gaussianLogLikelihood_left {ι : Type*} [Fintype ι] (m₀ m₁ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i => gaussianReal (m₀ i) v).map (gaussianLogLikelihood m₀ m₁ v) =
      gaussianReal ((∑ i, (m₀ i - m₁ i) ^ 2) / (2 * (v : ℝ)))
        (((∑ i, (m₀ i - m₁ i) ^ 2) / (v : ℝ)).toNNReal) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hstd_meas : Measurable (fun (z : ι → ℝ) (i : ι) => m₀ i + √(v : ℝ) * z i) :=
    measurable_pi_iff.mpr fun i => by fun_prop
  rw [pi_gaussianReal_eq_map_std m₀ v,
    Measure.map_map (measurable_gaussianLogLikelihood m₀ m₁ v) hstd_meas]
  set a : ι → ℝ := fun i => (m₀ i - m₁ i) / √(v : ℝ)
  set η : ℝ := (∑ i, (m₀ i - m₁ i) ^ 2) / (2 * (v : ℝ))
  have hcomp : gaussianLogLikelihood m₀ m₁ v ∘ (fun z i => m₀ i + √(v : ℝ) * z i) =
      (fun t => t + η) ∘ (a ⬝ᵥ ·) := by
    funext z
    simp only [Function.comp_apply, gaussianLogLikelihood, dotProduct, a, η]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvsq : √(v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
    have h1 : (m₀ i - m₁ i) / (v : ℝ) * (m₀ i + √(v : ℝ) * z i - m₁ i) -
        (m₀ i - m₁ i) ^ 2 / (2 * (v : ℝ)) =
        (m₀ i - m₁ i) / √(v : ℝ) * z i + (m₀ i - m₁ i) ^ 2 / (2 * (v : ℝ)) := by
      have hv0 : (v : ℝ) ≠ 0 := hvpos.ne'
      field_simp [hv0, hsqrt_pos.ne']
      linear_combination 2 * (m₀ i - m₁ i) * z i * hvsq
    exact h1
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.pi_gaussianReal_map_dotProduct a, gaussianReal_map_add_const, zero_add]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_pow, coe_nnNorm,
    ← ProbabilityTheory.sqrt_dotProduct_self_eq_norm, Real.sq_sqrt (by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _), dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [a]
  rw [← sq, div_pow, Real.sq_sqrt hvpos.le]

/-- **Companion Gaussian privacy-loss law** [BalleWang2018, Lemma 3 & Lemma 6]: under
`Y' ~ N(m₁, v I)` (`v ≠ 0`), `gaussianLogLikelihood m₀ m₁ v Y'` has law `N(-η, 2η)` where
`η = (∑ i, (m₀ i - m₁ i)²) / (2 * v)`. -/
theorem map_gaussianLogLikelihood_right {ι : Type*} [Fintype ι] (m₀ m₁ : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i => gaussianReal (m₁ i) v).map (gaussianLogLikelihood m₀ m₁ v) =
      gaussianReal (-((∑ i, (m₀ i - m₁ i) ^ 2) / (2 * (v : ℝ))))
        (((∑ i, (m₀ i - m₁ i) ^ 2) / (v : ℝ)).toNNReal) := by
  have hneg : gaussianLogLikelihood m₀ m₁ v = Neg.neg ∘ gaussianLogLikelihood m₁ m₀ v :=
    funext fun y => gaussianLogLikelihood_swap m₀ m₁ v y
  rw [hneg, ← Measure.map_map measurable_neg (measurable_gaussianLogLikelihood m₁ m₀ v),
    map_gaussianLogLikelihood_left m₁ m₀ hv, gaussianReal_map_neg]
  have hsq : ∑ i, (m₁ i - m₀ i) ^ 2 = ∑ i, (m₀ i - m₁ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hsq]

private theorem gaussianReal_real_Ici_eq_cdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (ε : ℝ) :
    (gaussianReal μ v).real (Ici ε) = cdf (gaussianReal 0 1) ((μ - ε) / √(v : ℝ)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hsqrt : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hlaw : gaussianReal μ v = (gaussianReal 0 1).map (fun z => μ - √(v : ℝ) * z) := by
    have hcomp : (fun z : ℝ => μ - √(v : ℝ) * z) =
        (fun t => μ + t) ∘ (fun t => √(v : ℝ) * t) ∘ Neg.neg := by
      funext z; simp [sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) measurable_neg, gaussianReal_zero_map_neg,
      gaussianReal_map_const_mul, mul_zero, mul_one, gaussianReal_map_const_add, zero_add]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt hvpos.le]
  rw [hlaw, map_measureReal_apply (by fun_prop) measurableSet_Ici, cdf_eq_real]
  congr 1
  ext z
  simp only [mem_preimage, mem_Ici, mem_Iic]
  rw [le_div_iff₀ hsqrt]
  constructor <;> intro h <;> linarith

private theorem pi_gaussianReal_logLikelihood_ge_aux {ι : Type*} [Fintype ι] {μ : Measure (ι → ℝ)}
    {m₀ m₁ : ι → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hD : 0 < √(∑ i, (m₀ i - m₁ i) ^ 2)) (s ε : ℝ)
    (hmap : μ.map (gaussianLogLikelihood m₀ m₁ v) =
      gaussianReal (s * ((∑ i, (m₀ i - m₁ i) ^ 2) / (2 * (v : ℝ))))
        (((∑ i, (m₀ i - m₁ i) ^ 2) / (v : ℝ)).toNNReal)) :
    μ.real {y | ε ≤ gaussianLogLikelihood m₀ m₁ v y} =
      cdf (gaussianReal 0 1)
        (s * √(∑ i, (m₀ i - m₁ i) ^ 2) / (2 * √(v : ℝ)) -
          ε * √(v : ℝ) / √(∑ i, (m₀ i - m₁ i) ^ 2)) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hsqrt_v : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  set S := ∑ i, (m₀ i - m₁ i) ^ 2
  have hSpos : 0 < S := Real.sqrt_pos.mp hD
  set vL : ℝ≥0 := (S / (v : ℝ)).toNNReal
  have hvL : vL ≠ 0 := by
    intro h0
    have : (vL : ℝ) = 0 := by exact_mod_cast h0
    rw [Real.coe_toNNReal _ (div_nonneg hSpos.le hvpos.le)] at this
    exact (div_pos hSpos hvpos).ne' this
  have hmeas := measurable_gaussianLogLikelihood m₀ m₁ v
  have hpre : {y | ε ≤ gaussianLogLikelihood m₀ m₁ v y} =
      gaussianLogLikelihood m₀ m₁ v ⁻¹' Ici ε := rfl
  rw [hpre, ← map_measureReal_apply hmeas measurableSet_Ici, hmap,
    gaussianReal_real_Ici_eq_cdf _ hvL ε]
  congr 1
  have hsqrt_vL : √(vL : ℝ) = √S / √(v : ℝ) := by
    rw [Real.coe_toNNReal _ (div_nonneg hSpos.le hvpos.le), Real.sqrt_div hSpos.le]
  rw [hsqrt_vL]
  set a := √S
  set b := √(v : ℝ)
  have hS : S = a * a := (Real.mul_self_sqrt hSpos.le).symm
  have hv' : (v : ℝ) = b * b := (Real.mul_self_sqrt hvpos.le).symm
  rw [hS, hv']
  field_simp [hsqrt_v.ne', hD.ne']

/-- **Privacy-loss tail formula under `N(m₀, v I)`** [BalleWang2018, Lemma 6, eq. (4)]: for `v ≠ 0`
and `D = √(∑ i, (m₀ i - m₁ i)²) > 0`,
`Pr_{Y ~ N(m₀, v I)}[L(Y) ≥ ε] = Φ(D / (2 √v) - ε √v / D)`. -/
theorem pi_gaussianReal_logLikelihood_ge_left {ι : Type*} [Fintype ι] {m₀ m₁ : ι → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hD : 0 < √(∑ i, (m₀ i - m₁ i) ^ 2)) (ε : ℝ) :
    (Measure.pi fun i => gaussianReal (m₀ i) v).real {y | ε ≤ gaussianLogLikelihood m₀ m₁ v y} =
      cdf (gaussianReal 0 1)
        (√(∑ i, (m₀ i - m₁ i) ^ 2) / (2 * √(v : ℝ)) -
          ε * √(v : ℝ) / √(∑ i, (m₀ i - m₁ i) ^ 2)) := by
  simpa using pi_gaussianReal_logLikelihood_ge_aux hv hD 1 ε
    (by simpa using map_gaussianLogLikelihood_left m₀ m₁ hv)

/-- **Privacy-loss tail formula under `N(m₁, v I)`** [BalleWang2018, Lemma 6, eq. (5)]: for `v ≠ 0`
and `D = √(∑ i, (m₀ i - m₁ i)²) > 0`,
`Pr_{Y' ~ N(m₁, v I)}[L(Y') ≥ ε] = Φ(-D / (2 √v) - ε √v / D)`. -/
theorem pi_gaussianReal_logLikelihood_ge_right {ι : Type*} [Fintype ι] {m₀ m₁ : ι → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hD : 0 < √(∑ i, (m₀ i - m₁ i) ^ 2)) (ε : ℝ) :
    (Measure.pi fun i => gaussianReal (m₁ i) v).real {y | ε ≤ gaussianLogLikelihood m₀ m₁ v y} =
      cdf (gaussianReal 0 1)
        (-√(∑ i, (m₀ i - m₁ i) ^ 2) / (2 * √(v : ℝ)) -
          ε * √(v : ℝ) / √(∑ i, (m₀ i - m₁ i) ^ 2)) := by
  simpa using pi_gaussianReal_logLikelihood_ge_aux hv hD (-1) ε
    (by simpa using map_gaussianLogLikelihood_right m₀ m₁ hv)

/-- **Derivative of `analyticGaussianDelta` in the distance `D > 0`** [BalleWang2018, Lemma 7,
pp. 5, 18–19]: `d/dD [analyticGaussianDelta ε D σ] = φ(D / (2 σ) - ε σ / D) / σ > 0`. -/
theorem hasDerivAt_analyticGaussianDelta (ε : ℝ) {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    HasDerivAt (fun d => analyticGaussianDelta ε d σ)
      (gaussianPDFReal 0 1 (D / (2 * σ) - ε * σ / D) / σ) D := by
  have ha : HasDerivAt (fun d => d / (2 * σ) - ε * σ / d)
      (1 / (2 * σ) + ε * σ / D ^ 2) D := by
    have h1 : HasDerivAt (fun d : ℝ => d / (2 * σ)) (1 / (2 * σ)) D :=
      (hasDerivAt_id D).div_const (2 * σ)
    have h2 : HasDerivAt (fun d : ℝ => ε * σ / d) (-(ε * σ) / D ^ 2) D := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hD.ne').const_mul (ε * σ)
    convert h1.sub h2 using 1
    ring
  have hb : HasDerivAt (fun d => -d / (2 * σ) - ε * σ / d)
      (-(1 / (2 * σ)) + ε * σ / D ^ 2) D := by
    have h1 : HasDerivAt (fun d : ℝ => -d / (2 * σ)) (-(1 / (2 * σ))) D := by
      simpa [neg_div] using ((hasDerivAt_id D).neg).div_const (2 * σ)
    have h2 : HasDerivAt (fun d : ℝ => ε * σ / d) (-(ε * σ) / D ^ 2) D := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hD.ne').const_mul (ε * σ)
    convert h1.sub h2 using 1
    ring
  have hc1 := (ProbabilityTheory.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (D / (2 * σ) - ε * σ / D)).comp D ha
  have hc2 := ((ProbabilityTheory.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (-D / (2 * σ) - ε * σ / D)).comp D hb).const_mul (Real.exp ε)
  have hpdf : Real.exp ε * gaussianPDFReal 0 1 (-D / (2 * σ) - ε * σ / D) =
      gaussianPDFReal 0 1 (D / (2 * σ) - ε * σ / D) := by
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [← mul_assoc, mul_comm (Real.exp ε), mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hD.ne', hσ.ne']
    ring
  have hsub : HasDerivAt (fun d => analyticGaussianDelta ε d σ)
      (gaussianPDFReal 0 1 (D / (2 * σ) - ε * σ / D) * (1 / (2 * σ) + ε * σ / D ^ 2) -
        Real.exp ε *
          (gaussianPDFReal 0 1 (-D / (2 * σ) - ε * σ / D) * (-(1 / (2 * σ)) + ε * σ / D ^ 2)))
      D :=
    hc1.sub hc2
  convert hsub using 1
  rw [← mul_assoc, hpdf]
  ring

/-- **Strict monotonicity of `analyticGaussianDelta` in `D > 0`** [BalleWang2018, Lemma 7, p. 5]. -/
theorem strictMonoOn_analyticGaussianDelta (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun D => analyticGaussianDelta ε D σ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro D hD
    exact (hasDerivAt_analyticGaussianDelta ε hD hσ).continuousAt.continuousWithinAt
  · intro D hD
    rw [interior_Ioi] at hD
    rw [(hasDerivAt_analyticGaussianDelta ε hD hσ).deriv]
    exact div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) hσ

/-- **Exact pairwise `(ε, δ)`-closeness for isotropic multivariate Gaussians** [BalleWang2018,
Theorem 5 + Lemma 6]: for `v ≠ 0`, `D = √(∑ i, (m₀ i - m₁ i)²) > 0`, and `0 ≤ δ`,
`N(m₀, v I)(A) ≤ exp ε · N(m₁, v I)(A) + ofReal δ` holds for all measurable `A` if and only if
`analyticGaussianDelta ε D √v ≤ δ`. -/
theorem pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le {ι : Type*} [Fintype ι]
    {m₀ m₁ : ι → ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hD : 0 < √(∑ i, (m₀ i - m₁ i) ^ 2))
    (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ A : Set (ι → ℝ), MeasurableSet A →
      (Measure.pi fun i => gaussianReal (m₀ i) v) A ≤
        ENNReal.ofReal (Real.exp ε) * (Measure.pi fun i => gaussianReal (m₁ i) v) A +
          ENNReal.ofReal δ) ↔
      analyticGaussianDelta ε (√(∑ i, (m₀ i - m₁ i) ^ 2)) (√(v : ℝ)) ≤ δ := by
  have hwd := pi_gaussianReal_eq_withDensity_logLikelihood m₀ m₁ hv
  have hf : Measurable fun y => ENNReal.ofReal (Real.exp (gaussianLogLikelihood m₀ m₁ v y)) :=
    (measurable_gaussianLogLikelihood m₀ m₁ v).exp.ennreal_ofReal
  rw [measure_apply_le_ofReal_iff_of_withDensity hf hwd ε hδ]
  have hset : {y | ENNReal.ofReal (Real.exp ε) ≤
      ENNReal.ofReal (Real.exp (gaussianLogLikelihood m₀ m₁ v y))} =
      {y | ε ≤ gaussianLogLikelihood m₀ m₁ v y} := by
    ext y
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]
  rw [hset, pi_gaussianReal_logLikelihood_ge_left hv hD ε,
    pi_gaussianReal_logLikelihood_ge_right hv hD ε]
  rfl

private theorem analyticGaussianDelta_eq_sub_unit (ε : ℝ) {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let m₀ : Unit → ℝ := fun _ => D
    let m₁ : Unit → ℝ := fun _ => 0
    let E := {y : Unit → ℝ | ε ≤ gaussianLogLikelihood m₀ m₁ v y}
    analyticGaussianDelta ε D σ =
      (Measure.pi fun i => gaussianReal (m₀ i) v).real E -
        Real.exp ε * (Measure.pi fun i => gaussianReal (m₁ i) v).real E := by
  intro v m₀ m₁ E
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by exact_mod_cast h0
    exact (sq_pos_of_pos hσ).ne' this
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hD_eq : √(∑ i : Unit, (m₀ i - m₁ i) ^ 2) = D := by
    simp [m₀, m₁, Real.sqrt_sq hD.le]
  have hge := pi_gaussianReal_logLikelihood_ge_left (m₀ := m₀) (m₁ := m₁) hv (hD_eq ▸ hD) ε
  have hle := pi_gaussianReal_logLikelihood_ge_right (m₀ := m₀) (m₁ := m₁) hv (hD_eq ▸ hD) ε
  rw [hD_eq, hsqrt_v] at hge hle
  simp only [analyticGaussianDelta, ← hge, ← hle]
  rfl

/-- Nonnegativity of `analyticGaussianDelta` for arbitrary `ε : ℝ`, `0 < D`, and `0 < σ`. -/
theorem analyticGaussianDelta_nonneg (ε : ℝ) {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    0 ≤ analyticGaussianDelta ε D σ := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by exact_mod_cast h0
    exact (sq_pos_of_pos hσ).ne' this
  set m₀ : Unit → ℝ := fun _ => D
  set m₁ : Unit → ℝ := fun _ => 0
  set μ := Measure.pi fun i => gaussianReal (m₀ i) v
  set ν := Measure.pi fun i => gaussianReal (m₁ i) v
  set E := {y : Unit → ℝ | ε ≤ gaussianLogLikelihood m₀ m₁ v y}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_gaussianLogLikelihood m₀ m₁ v)
  have hle : ENNReal.ofReal (Real.exp ε) * ν E ≤ μ E := by
    dsimp only [μ, ν]
    rw [pi_gaussianReal_eq_withDensity_logLikelihood m₀ m₁ hv, withDensity_apply _ hE_meas]
    calc ENNReal.ofReal (Real.exp ε) * ν E
        = ∫⁻ _ in E, ENNReal.ofReal (Real.exp ε) ∂ν := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in E, ENNReal.ofReal (Real.exp (gaussianLogLikelihood m₀ m₁ v y)) ∂ν :=
            setLIntegral_mono' hE_meas fun y hy =>
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hy)
  have hto := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at hto
  rw [analyticGaussianDelta_eq_sub_unit ε hD hσ]
  exact sub_nonneg.mpr hto

/-- Lower bound on `analyticGaussianDelta` for arbitrary `ε : ℝ`, `0 < D`, and `0 < σ`:
`1 - exp ε ≤ analyticGaussianDelta ε D σ`. -/
theorem one_sub_exp_le_analyticGaussianDelta (ε : ℝ) {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    1 - Real.exp ε ≤ analyticGaussianDelta ε D σ := by
  have hnonneg := analyticGaussianDelta_nonneg ε hD hσ
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by exact_mod_cast h0
    exact (sq_pos_of_pos hσ).ne' this
  have hD_eq : √(∑ _ : Unit, (D - (0 : ℝ)) ^ 2) = D := by simp [Real.sqrt_sq hD.le]
  have hD_pos : 0 < √(∑ _ : Unit, (D - (0 : ℝ)) ^ 2) := by rwa [hD_eq]
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  have hle : analyticGaussianDelta ε (√(∑ _ : Unit, (D - (0 : ℝ)) ^ 2)) (√(v : ℝ)) ≤
      analyticGaussianDelta ε D σ := by rw [hD_eq, hsqrt_v]
  have huniv := (pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le
    (m₀ := fun _ : Unit => D) (m₁ := fun _ : Unit => (0 : ℝ)) hv hD_pos ε hnonneg).mpr hle
    Set.univ MeasurableSet.univ
  simp only [measure_univ, mul_one] at huniv
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top⟩) huniv
  rw [ENNReal.toReal_one, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos ε).le, ENNReal.toReal_ofReal hnonneg] at hto
  linarith

/-- **Analytic Gaussian mechanism (sufficiency)** [BalleWang2018, Theorem 8, eq. (6)]: if `0 < Δ`,
`0 < σ`, `q : D → ι → ℝ` has `ℓ₂`-sensitivity at most `Δ`, and
`analyticGaussianDelta ε Δ σ ≤ δ`, then releasing `Measure.pi fun i => gaussianReal (q x i) ⟨σ², _⟩`
is `(ε, ofReal δ)`-differentially private (for arbitrary `ε : ℝ`; `0 ≤ δ` follows from
`analyticGaussianDelta_nonneg`). -/
theorem measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le
    {D ι : Type*} [Fintype ι] {Adj : D → D → Prop} {q : D → ι → ℝ}
    {ε Δ σ δ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ)
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 ≤ Δ ^ 2)
    (hcal : analyticGaussianDelta ε Δ σ ≤ δ) :
    MeasureDifferentiallyPrivate Adj
      (fun x => Measure.pi fun i => gaussianReal (q x i) ⟨σ ^ 2, sq_nonneg σ⟩)
      ε (ENNReal.ofReal δ) := by
  have hδ : 0 ≤ δ := (analyticGaussianDelta_nonneg ε hΔ hσ).trans hcal
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by exact_mod_cast h0
    exact (sq_pos_of_pos hσ).ne' this
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  intro x y hxy A hA
  set d := √(∑ i, (q x i - q y i) ^ 2)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  rcases hd_nn.eq_or_lt with hd0 | hdpos
  · have hsum0 : ∑ i : ι, (q x i - q y i) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hd0.symm
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), zero_pow two_ne_zero] at this
    have hqeq : q x = q y := funext fun i => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (q x j - q y j)).mp hsum0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    dsimp only
    rw [hqeq]
    rcases le_or_gt 0 ε with hε | hε
    · exact (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))).trans
        le_self_add
    · have h1e : 0 ≤ 1 - Real.exp ε := sub_nonneg.mpr (Real.exp_le_one_iff.mpr hε.le)
      have h1e_le : 1 - Real.exp ε ≤ δ :=
        (one_sub_exp_le_analyticGaussianDelta ε hΔ hσ).trans hcal
      have hp_le : (Measure.pi fun i => gaussianReal (q y i) v) A ≤ 1 :=
        (measure_mono (Set.subset_univ A)).trans_eq measure_univ
      calc (Measure.pi fun i => gaussianReal (q y i) v) A
          = ENNReal.ofReal (Real.exp ε + (1 - Real.exp ε)) *
              (Measure.pi fun i => gaussianReal (q y i) v) A := by simp
        _ = ENNReal.ofReal (Real.exp ε) * (Measure.pi fun i => gaussianReal (q y i) v) A +
              ENNReal.ofReal (1 - Real.exp ε) *
                (Measure.pi fun i => gaussianReal (q y i) v) A := by
            rw [ENNReal.ofReal_add (Real.exp_pos ε).le h1e, add_mul]
        _ ≤ ENNReal.ofReal (Real.exp ε) * (Measure.pi fun i => gaussianReal (q y i) v) A +
              ENNReal.ofReal δ * 1 :=
            add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal h1e_le) hp_le)
        _ = ENNReal.ofReal (Real.exp ε) * (Measure.pi fun i => gaussianReal (q y i) v) A +
              ENNReal.ofReal δ := by rw [mul_one]
  · have hd_le : d ≤ Δ := by
      calc d ≤ √(Δ ^ 2) := Real.sqrt_le_sqrt (hq hxy)
        _ = Δ := Real.sqrt_sq hΔ.le
    have hcal_d : analyticGaussianDelta ε d (√(v : ℝ)) ≤ δ := by
      rw [hsqrt_v]
      exact ((strictMonoOn_analyticGaussianDelta ε hσ).monotoneOn hdpos hΔ hd_le).trans hcal
    exact (pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le hv hdpos ε hδ).mpr hcal_d A hA

/-- **Analytic Gaussian mechanism (exact necessary and sufficient condition)** [BalleWang2018,
Theorem 8, eq. (6), p. 5]: if `0 < σ`, `0 ≤ δ`, and `Δ > 0` is the exact global `ℓ₂`-sensitivity
`sSup {√(∑ i, (q x i - q y i)²) | ∃ x y, Adj x y}` (bounded above), then for any `ε : ℝ`, the
isotropic Gaussian mechanism `x ↦ N(q x, σ² I)` is `(ε, ofReal δ)`-differentially private if and
only if `analyticGaussianDelta ε Δ σ ≤ δ`. -/
theorem measureDifferentiallyPrivate_pi_gaussianReal_iff_analyticGaussianDelta_le
    {D ι : Type*} [Fintype ι] {Adj : D → D → Prop} {q : D → ι → ℝ}
    {ε Δ σ δ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hbdd : BddAbove {d : ℝ | ∃ x y, Adj x y ∧ d = √(∑ i : ι, (q x i - q y i) ^ 2)})
    (hsup : sSup {d : ℝ | ∃ x y, Adj x y ∧ d = √(∑ i : ι, (q x i - q y i) ^ 2)} = Δ) :
    MeasureDifferentiallyPrivate Adj
        (fun x => Measure.pi fun i => gaussianReal (q x i) ⟨σ ^ 2, sq_nonneg σ⟩)
        ε (ENNReal.ofReal δ) ↔
      analyticGaussianDelta ε Δ σ ≤ δ := by
  set S := {d : ℝ | ∃ x y, Adj x y ∧ d = √(∑ i : ι, (q x i - q y i) ^ 2)}
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := by exact_mod_cast h0
    exact (sq_pos_of_pos hσ).ne' this
  have hsqrt_v : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  constructor
  · intro hdp
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hsup
      linarith
    have hle_below : ∀ r ∈ Ioo 0 Δ, analyticGaussianDelta ε r σ ≤ δ := by
      intro r hr
      obtain ⟨d, ⟨x, y, hxy, rfl⟩, hrd⟩ := exists_lt_of_lt_csSup hS_ne (hsup.symm ▸ hr.2)
      have hdpos : 0 < √(∑ i, (q x i - q y i) ^ 2) := hr.1.trans hrd
      have hcal_d : analyticGaussianDelta ε (√(∑ i, (q x i - q y i) ^ 2)) σ ≤ δ := by
        rw [← hsqrt_v]
        exact (pi_gaussianReal_apply_le_iff_analyticGaussianDelta_le hv hdpos ε hδ).mp
          (fun A hA => hdp hxy A hA)
      exact ((strictMonoOn_analyticGaussianDelta ε hσ).monotoneOn hr.1 hdpos hrd.le).trans hcal_d
    have hcont : ContinuousAt (fun d => analyticGaussianDelta ε d σ) Δ :=
      (hasDerivAt_analyticGaussianDelta ε hΔ hσ).continuousAt
    have hseq :
        Filter.Tendsto (fun n : ℕ => Δ * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop (nhds Δ) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hc :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hc.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h1 :
          Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa using h1.const_mul Δ
    refine le_of_tendsto (hcont.tendsto.comp hseq) (Filter.Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hr1 : 0 < Δ * (1 - 1 / ((n : ℝ) + 2)) := by
      refine mul_pos hΔ (sub_pos.mpr ?_)
      rw [div_lt_one hn]
      linarith
    have hr2 : Δ * (1 - 1 / ((n : ℝ) + 2)) < Δ := by
      have : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (one_div_pos.mpr hn)
      nlinarith
    exact hle_below _ ⟨hr1, hr2⟩
  · intro hcal
    refine measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le hΔ hσ
      (fun x y hxy => ?_) hcal
    have hd_le : √(∑ i : ι, (q x i - q y i) ^ 2) ≤ Δ :=
      hsup ▸ le_csSup hbdd ⟨x, y, hxy, rfl⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_le 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq

/-- **High-privacy bound at `ε = 0`** [BalleWang2018, Theorem 2, pp. 3, 16]: for `0 < D` and
`0 < σ`, `analyticGaussianDelta 0 D σ ≤ D / (2 * σ)`. -/
theorem analyticGaussianDelta_zero_le {D σ : ℝ} (hD : 0 < D) (hσ : 0 < σ) :
    analyticGaussianDelta 0 D σ ≤ D / (2 * σ) := by
  have hcdf : analyticGaussianDelta 0 D σ =
      cdf (gaussianReal 0 1) (D / (2 * σ)) - cdf (gaussianReal 0 1) (-(D / (2 * σ))) := by
    simp [analyticGaussianDelta, neg_div]
  rw [hcdf, cdf_eq_real, cdf_eq_real]
  have hsub := gaussianReal_real_Iic_add_le 0 (-(D / (2 * σ))) one_ne_zero
    (ε := D / σ) (by positivity)
  have hadd : -(D / (2 * σ)) + D / σ = D / (2 * σ) := by ring
  rw [hadd, NNReal.coe_one, mul_one] at hsub
  have hpi : 2 ≤ √(2 * Real.pi) := by
    calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hdiv : D / σ / √(2 * Real.pi) ≤ D / (2 * σ) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hσ (Real.sqrt_pos.mpr Real.two_pi_pos)) (by positivity)]
    have h2 : 2 * σ ≤ σ * √(2 * Real.pi) := by nlinarith
    exact mul_le_mul_of_nonneg_left h2 hD.le
  linarith

/-- **`(0, δ)`-DP of the continuous Gaussian mechanism** [BalleWang2018, Theorem 2, p. 3]:
for `0 < Δ` and `0 < δ`, releasing `N(q x, (Δ / (2 δ))² I)` for a query of `ℓ₂`-sensitivity at most
`Δ` satisfies `(0, ofReal δ)`-differential privacy. -/
theorem measureDifferentiallyPrivate_pi_gaussianReal_zero {D ι : Type*} [Fintype ι]
    {Adj : D → D → Prop} {q : D → ι → ℝ} {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hq : ∀ ⦃x y⦄, Adj x y → ∑ i : ι, (q x i - q y i) ^ 2 ≤ Δ ^ 2) :
    MeasureDifferentiallyPrivate Adj
      (fun x => Measure.pi fun i => gaussianReal (q x i) ⟨(Δ / (2 * δ)) ^ 2, sq_nonneg _⟩)
      0 (ENNReal.ofReal δ) := by
  have hσ : 0 < Δ / (2 * δ) := by positivity
  refine measureDifferentiallyPrivate_pi_gaussianReal_of_analyticGaussianDelta_le hΔ hσ
    hq ?_
  exact (analyticGaussianDelta_zero_le hΔ hσ).trans_eq (by field_simp [hΔ.ne', hδ.ne'])

end AnalyticGaussian

end Cslib.Privacy
