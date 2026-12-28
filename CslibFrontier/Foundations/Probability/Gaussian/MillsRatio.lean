/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa, Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/MillsRatio.lean`)

public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Mills's ratio for the standard Gaussian

The ratio of the upper tail to the density satisfies `R'(t) = t R(t) - 1`.
The expected positive part of `Z - t` gives `t R(t) ≤ 1`, so the ratio is decreasing.
The lower bound `t / (1 + t²) ≤ R(t)` gives the other side of the derivative estimate
`0 ≤ (t R(t))' ≤ 2` on the positive half-line. These bounds are shared by the two
Berry–Esseen proofs and the normal approximation for the absolute first moment.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Mills's ratio `R(t) = (1 - Φ(t)) / φ(t)` for the standard Gaussian. -/
@[expose] noncomputable def millsRatio (t : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t

/-- The derivative of the standard Gaussian density. -/
theorem hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  convert hasDerivAt_gaussianPDFReal 0 1 x using 1
  simp only [sub_zero, NNReal.coe_one, div_one]

/-- For all `t : ℝ`, `t * R(t) ≤ 1` (from `𝔼[(Z - t)₊] = φ(t) - t P(Z > t) ≥ 0`). -/
theorem mul_millsRatio_le_one (t : ℝ) : t * millsRatio t ≤ 1 := by
  have hnonneg : 0 ≤ ∫ z, max (z - t) 0 ∂gaussianReal 0 1 :=
    integral_nonneg fun z => le_max_right (z - t) 0
  rw [integral_max_sub_gaussianReal,
    show (gaussianReal 0 1).real (Ioi t) = 1 - cdf (gaussianReal 0 1) t by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]] at hnonneg
  rw [millsRatio, mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 t one_ne_zero)]
  linarith

/-- The differential equation for the standard Gaussian Mills ratio. -/
theorem hasDerivAt_millsRatio (x : ℝ) : HasDerivAt millsRatio (x * millsRatio x - 1) x := by
  have hφ_ne : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1).div
    (hasDerivAt_gaussianPDFReal_std x) hφ_ne).congr_deriv ?_
  rw [millsRatio]
  field_simp [hφ_ne]
  ring

/-- For `t ≥ 0`, Mills's ratio satisfies `R(t) ≤ 2`. -/
theorem millsRatio_le_two {t : ℝ} (ht : 0 ≤ t) : millsRatio t ≤ 2 := by
  refine (antitone_of_deriv_nonpos (fun x => (hasDerivAt_millsRatio x).differentiableAt)
    (fun x => by
      rw [(hasDerivAt_millsRatio x).deriv]
      linarith [mul_millsRatio_le_one x]) ht).trans ?_
  rw [millsRatio, cdf_gaussianReal_zero_zero one_ne_zero, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero, div_inv_eq_mul]
  linarith [show √(2 * Real.pi) ≤ 4 from
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩]

/-- Gordon's rational Mills-ratio lower bound for the standard Gaussian tail: for every `B : ℝ`,
`(B / (B² + 1)) φ(B) ≤ 1 - Φ(B)` (proved self-contained by monotonicity; cf.
[Vershynin2018, Proposition 2.1.2], which records the weaker `(1 / B - 1 / B³) φ(B)` lower bound
for `B > 1`). -/
theorem div_sq_add_one_mul_gaussianPDFReal_le (B : ℝ) :
    B / (B ^ 2 + 1) * gaussianPDFReal 0 1 B ≤ 1 - cdf (gaussianReal 0 1) B := by
  let g : ℝ → ℝ := fun x =>
    (1 - cdf (gaussianReal 0 1) x) - x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x
  have hg_deriv (x : ℝ) :
      HasDerivAt g (-(2 / (x ^ 2 + 1) ^ 2) * gaussianPDFReal 0 1 x) x := by
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub (1 : ℝ)).sub
      (((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).add_const 1) hden).mul
        (hasDerivAt_gaussianPDFReal_std x))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.div_apply]
    field_simp [hden]
    ring
  have htend_prod : Tendsto (fun x => x / (x ^ 2 + 1) * gaussianPDFReal 0 1 x) atTop (𝓝 0) :=
    squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx =>
        mul_nonneg (div_nonneg hx (by positivity)) (gaussianPDFReal_nonneg 0 1 x))
      ((eventually_ge_atTop (0 : ℝ)).mono fun x _ =>
        mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 x)
          ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (x - 1)])))
      tendsto_gaussianPDFReal_atTop
  exact sub_nonneg.1 (show 0 ≤ g B from le_of_tendsto
    (by simpa only [sub_self, sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_cdf_atTop (gaussianReal 0 1))).sub htend_prod)
    ((eventually_ge_atTop B).mono fun _ hs => antitone_of_deriv_nonpos
      (fun x => (hg_deriv x).differentiableAt) (fun x => by
        rw [(hg_deriv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
          (gaussianPDFReal_nonneg 0 1 x)) hs))

/-- For `t ≥ 0`, `0 ≤ (1 + t ^ 2) * R(t) - t ≤ 2`. -/
theorem millsRatio_curvature_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 + t ^ 2) * millsRatio t - t ∧ (1 + t ^ 2) * millsRatio t - t ≤ 2 := by
  have hlower : t / (t ^ 2 + 1) ≤ millsRatio t :=
    (le_div_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero)).2
      (div_sq_add_one_mul_gaussianPDFReal_le t)
  refine ⟨?_, ?_⟩
  · linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < t ^ 2 + 1)).1 hlower]
  · nlinarith [millsRatio_le_two ht, mul_le_mul_of_nonneg_left (mul_millsRatio_le_one t) ht]

end Cslib.ForMathlib.ProbabilityTheory
