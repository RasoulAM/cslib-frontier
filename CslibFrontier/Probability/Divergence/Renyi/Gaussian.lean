/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Divergence.Renyi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Divergence.Gaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measure-theoretic Rényi divergence of continuous Gaussian distributions

This module establishes the exact Rényi moment (for arbitrary real `α`) and Rényi divergence
for finite orders `α > 1` of 1-D real Gaussians (`ProbabilityTheory.gaussianReal`) and
finite-dimensional product Gaussians (`Measure.pi`) whose two laws share the same positive
diagonal variance vector (`v i ≠ 0`; coordinates may have different variances).

## Main results

* `Cslib.Probability.gaussianReal_eq_withDensity_exp`: Radon–Nikodym density of `N(m₀, v)` with
  respect to `N(m₁, v)` via exponential tilting (`Cslib.Probability.gaussianReal_tilted_mul`).
* `Cslib.Probability.measureRenyiMoment_gaussianReal`: exact order-`α` Rényi moment
  `exp (α * (α - 1) * (m₀ - m₁)² / (2 * v))`.
* `Cslib.Probability.renyiDiv_gaussianReal`: exact order-`α` (`1 < α`) Rényi divergence
  `α * (m₀ - m₁)² / (2 * v)` [Mironov2017, Proposition 7, p. 8; BunSteinke2016, Lemma 2.4, p. 13].
* `Cslib.Probability.renyiDiv_pi_gaussianReal`,
  `Cslib.Probability.renyiDiv_pi_gaussianReal_const`: finite product and isotropic multivariate
  Gaussian Rényi divergence [BunSteinke2016, Lemma 2.5, p. 13].

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

namespace Cslib.Probability

/-- Exponential density representation of `gaussianReal m₀ v` with respect to `gaussianReal m₁ v`
for positive variance `v ≠ 0`:
`dN(m₀, v) / dN(m₁, v)(x) = exp ((m₀ - m₁) / v * (x - m₁) - (m₀ - m₁)² / (2 * v))`. -/
theorem gaussianReal_eq_withDensity_exp (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m₀ v = (gaussianReal m₁ v).withDensity fun x =>
      ENNReal.ofReal
        (Real.exp ((m₀ - m₁) / (v : ℝ) * (x - m₁) - (m₀ - m₁) ^ 2 / (2 * (v : ℝ)))) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  set t := (m₀ - m₁) / (v : ℝ)
  have hT : gaussianReal m₀ v = (gaussianReal m₁ v).tilted (fun x => t * x) := by
    rw [Cslib.Probability.gaussianReal_tilted_mul _ _ hv]
    congr 1
    dsimp [t]
    field_simp [hv']
    ring
  have hmgf :
      ∫ x, Real.exp (t * x) ∂gaussianReal m₁ v = Real.exp (m₁ * t + (v : ℝ) * t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m₁) (v := v)) t
  rw [hT, Measure.tilted, hmgf]
  congr 1
  funext x
  congr 1
  rw [← Real.exp_sub]
  congr 1
  dsimp [t]
  field_simp [hv']
  ring

/-- Exact order-`α` Rényi moment between two 1-D real Gaussians of equal variance `v ≠ 0`:
`measureRenyiMoment α (gaussianReal m₀ v) (gaussianReal m₁ v)` equals
`exp (α * (α - 1) * (m₀ - m₁)² / (2 * v))`. -/
theorem measureRenyiMoment_gaussianReal (α m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    measureRenyiMoment α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (Real.exp (α * (α - 1) * (m₀ - m₁) ^ 2 / (2 * (v : ℝ)))) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  set t := (m₀ - m₁) / (v : ℝ)
  set c := (m₀ - m₁) / (v : ℝ) * m₁ + (m₀ - m₁) ^ 2 / (2 * (v : ℝ))
  have hwd : gaussianReal m₀ v = (gaussianReal m₁ v).withDensity fun x =>
      ENNReal.ofReal (Real.exp (t * x - c)) := by
    rw [gaussianReal_eq_withDensity_exp m₀ m₁ hv]
    congr 1
    funext x
    congr 2
    dsimp [t, c]
    ring
  rw [hwd, measureRenyiMoment_withDensity_left α (gaussianReal m₁ v) (by fun_prop)]
  have hpt (x : ℝ) : (ENNReal.ofReal (Real.exp (t * x - c))) ^ α =
      ENNReal.ofReal (Real.exp (α * t * x) * Real.exp (-(α * c))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_mul_gaussianReal (μ := m₁) (v := v) (α * t)).mul_const _)
    (ae_of_all _ fun _ => by positivity), integral_mul_const]
  have hmgf : ∫ x, Real.exp (α * t * x) ∂gaussianReal m₁ v =
      Real.exp (m₁ * (α * t) + (v : ℝ) * (α * t) ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m₁) (v := v)) (α * t)
  rw [hmgf, ← Real.exp_add]
  congr 2
  dsimp [t, c]
  field_simp [hv']
  ring

/-- **Exact order-`α` Rényi divergence between 1-D real Gaussians of equal variance `v ≠ 0`**
[Mironov2017, Proposition 7, p. 8; BunSteinke2016, Lemma 2.4, p. 13]: for `1 < α`,
`D_α(N(m₀, v) ‖ N(m₁, v)) = α * (m₀ - m₁)² / (2 * v)`. -/
theorem renyiDiv_gaussianReal {α : ℝ} (hα : 1 < α) (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    measureRenyiDiv α (gaussianReal m₀ v) (gaussianReal m₁ v) =
      ENNReal.ofReal (α * (m₀ - m₁) ^ 2 / (2 * (v : ℝ))) := by
  have ht : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  rw [measureRenyiDiv_of_ne_top α
      (by rw [measureRenyiMoment_gaussianReal α m₀ m₁ hv]; exact ENNReal.ofReal_ne_top),
    measureRenyiMoment_gaussianReal α m₀ m₁ hv, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp]
  congr 1
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp [ht, hv']

/-- **Exact order-`α` Rényi divergence between independent product Gaussians with per-coordinate
variances `v i ≠ 0`:**
`D_α(∏ᵢ N(m₀ i, v i) ‖ ∏ᵢ N(m₁ i, v i)) = ∑ᵢ α * (m₀ i - m₁ i)² / (2 * v i)`. -/
theorem renyiDiv_pi_gaussianReal {ι : Type*} [Fintype ι] {α : ℝ} (hα : 1 < α)
    (m₀ m₁ : ι → ℝ) {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    measureRenyiDiv α (Measure.pi fun i => gaussianReal (m₀ i) (v i))
        (Measure.pi fun i => gaussianReal (m₁ i) (v i)) =
      ENNReal.ofReal (∑ i, α * (m₀ i - m₁ i) ^ 2 / (2 * (v i : ℝ))) := by
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  rw [measureRenyiDiv_pi hα, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  exact Finset.sum_congr rfl fun i _ => renyiDiv_gaussianReal hα (m₀ i) (m₁ i) (hv i)

/-- **Exact order-`α` Rényi divergence between isotropic multivariate Gaussians**
[BunSteinke2016, Lemma 2.5, p. 13]: for `1 < α` and `v ≠ 0`,
`D_α(N(m₀, v I) ‖ N(m₁, v I)) = α * (∑ i, (m₀ i - m₁ i)²) / (2 * v)`. -/
theorem renyiDiv_pi_gaussianReal_const {ι : Type*} [Fintype ι] {α : ℝ} (hα : 1 < α)
    (m₀ m₁ : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    measureRenyiDiv α (Measure.pi fun i => gaussianReal (m₀ i) v)
        (Measure.pi fun i => gaussianReal (m₁ i) v) =
      ENNReal.ofReal (α * (∑ i, (m₀ i - m₁ i) ^ 2) / (2 * (v : ℝ))) := by
  rw [renyiDiv_pi_gaussianReal hα m₀ m₁ fun _ => hv]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]

end Cslib.Probability
