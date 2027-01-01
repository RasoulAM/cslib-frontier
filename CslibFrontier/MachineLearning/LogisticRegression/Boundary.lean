/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logistic Regression Phase-Transition Boundary `h_MLE`

Formalizes the population phase-transition boundary curve `h_MLE(β₀, γ₀)` for the existence of
the maximum likelihood estimate in high-dimensional Gaussian logistic regression, following
Candès and Sur [CandesSur2020]:

* **Gaussian hinge moment** (`hingeSecondMoment`): `u ↦ 𝔼[(u - Z)₊²]` for `Z ~ N(0, 1)`, with
  positivity, `hingeSecondMoment 0 = 1 / 2`, the reflection identity
  `𝔼[(u - Z)₊²] + 𝔼[(-u - Z)₊²] = u² + 1`, convexity, and continuity.
* **Population objective** (`fObj`): `𝔼[(t₀ Y + t₁ V - Z)₊²]` via the logistic conditional
  kernel over `X ~ N(0, 1)`, explicit uniform strong convexity and coercivity
  (`strongConvexConst B Γ`) on every box `[-B, B] × [-Γ, Γ]`, strict convexity, and continuity.
* **Phase-transition boundary** (`hMLE`, `hMLEMinimizer`, `hMLENoIntercept`): unique global
  minimizer, quadratic growth, `0 < hMLE β₀ γ₀ ≤ 1 / 2`, uniform minimizer norm bound, sign
  symmetries, Cover's value `hMLE 0 0 = 1 / 2`, and one-dimensional axis reductions (`hMLE β₀ 0`
  and `hMLE 0 γ₀ = hMLENoIntercept γ₀`).

## Main definitions

* `Cslib.MachineLearning.LogisticRegression.hingeSecondMoment`: `𝔼[(u - Z)₊²]` for `Z ~ N(0, 1)`.
* `Cslib.MachineLearning.LogisticRegression.fObj`: population objective `𝔼[(t₀ Y + t₁ V - Z)₊²]`.
* `Cslib.MachineLearning.LogisticRegression.strongConvexConst`: uniform strong-convexity modulus
  `2 σ(-(B + Γ)) ∫_{[-1, 1]} x² dN(0, 1)` on `|β₀| ≤ B, |γ₀| ≤ Γ`.
* `Cslib.MachineLearning.LogisticRegression.hMLEMinimizer`,
  `Cslib.MachineLearning.LogisticRegression.hMLE`,
  `Cslib.MachineLearning.LogisticRegression.hMLENoIntercept`: unique minimizer and critical
  phase-transition boundary curve (with and without intercept).

## Main results

* `Cslib.MachineLearning.LogisticRegression.hingeSecondMoment_add_neg`: reflection sum `u² + 1`.
* `Cslib.MachineLearning.LogisticRegression.fObj_strong_convex`,
  `Cslib.MachineLearning.LogisticRegression.fObj_ge_quadratic`,
  `Cslib.MachineLearning.LogisticRegression.strictConvexOn_fObj`: strong convexity and coercivity.
* `Cslib.MachineLearning.LogisticRegression.existsUnique_fObj_minimizer`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_pos`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_le_half`,
  `Cslib.MachineLearning.LogisticRegression.hMLEMinimizer_norm_sq_le`: attainment and uniform
  bounds.
* `Cslib.MachineLearning.LogisticRegression.hMLE_neg_left`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_neg_right`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_zero_zero`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_gamma_zero`,
  `Cslib.MachineLearning.LogisticRegression.hMLE_beta_zero`: symmetries, Cover's threshold, and
  axis reductions.

## References

* [E. J. Candès and P. Sur, *The phase transition for the existence of the maximum likelihood
  estimate in high-dimensional logistic regression*][CandesSur2020], Ann. Statist. 48(1), 27–42.
-/

public noncomputable section

open Real Set Filter MeasureTheory ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

namespace Cslib.MachineLearning.LogisticRegression

/-! ## Gaussian Hinge Calculus -/

section GaussianHinge

private theorem integrable_posPart_sq_stdGaussian (u : ℝ) :
    Integrable (fun z : ℝ => (max (u - z) 0) ^ 2) (gaussianReal 0 1) := by
  refine integrable_of_abs_le_poly_gaussianReal 0 1
    (((continuous_const.sub continuous_id).max continuous_const).pow 2).aestronglyMeasurable
    (C := 2 * u ^ 2 + 2) (k := 2) fun z => ?_
  rw [abs_of_nonneg (sq_nonneg _), sq_abs]
  rcases le_total 0 (u - z) with h | h
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (u + z), sq_nonneg u, sq_nonneg z]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg u, sq_nonneg z]

/-- Second Gaussian hinge moment `𝔼[(u - Z)₊²]` for `Z ~ N(0, 1)`. -/
def hingeSecondMoment (u : ℝ) : ℝ :=
  ∫ z : ℝ, (max (u - z) 0) ^ 2 ∂(gaussianReal 0 1)

/-- `hingeSecondMoment u` is strictly positive for all `u : ℝ`. -/
theorem hingeSecondMoment_pos (u : ℝ) : 0 < hingeSecondMoment u := by
  have hpos : 0 < (gaussianReal 0 1).real (Ioo (u - 2) (u - 1)) :=
    gaussianReal_real_Ioo_pos 0 one_ne_zero (by linarith)
  refine lt_of_lt_of_le hpos ?_
  have hind : (gaussianReal 0 1).real (Ioo (u - 2) (u - 1)) =
      ∫ z : ℝ, (Ioo (u - 2) (u - 1)).indicator (fun _ => (1 : ℝ)) z ∂(gaussianReal 0 1) := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, hingeSecondMoment]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioo)
    (integrable_posPart_sq_stdGaussian u) fun z => ?_
  by_cases hz : z ∈ Ioo (u - 2) (u - 1)
  · rw [Set.indicator_of_mem hz]
    have h1 : 1 ≤ max (u - z) 0 := le_trans (by linarith [hz.2]) (le_max_left _ _)
    nlinarith
  · rw [Set.indicator_of_notMem hz]
    exact sq_nonneg _

/-- Exact reflection sum `𝔼[(u - Z)₊²] + 𝔼[(-u - Z)₊²] = u² + 1`. -/
theorem hingeSecondMoment_add_neg (u : ℝ) :
    hingeSecondMoment u + hingeSecondMoment (-u) = u ^ 2 + 1 := by
  have hneg : hingeSecondMoment (-u) = ∫ z : ℝ, (max (z - u) 0) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← integral_neg_gaussianReal_zero 1 (fun z : ℝ => (max (z - u) 0) ^ 2), hingeSecondMoment]
    congr 1
    ext z
    ring_nf
  have hi2 : Integrable (fun z : ℝ => (max (z - u) 0) ^ 2) (gaussianReal 0 1) := by
    rw [← gaussianReal_zero_map_neg 1]
    refine (integrable_map_measure
      (by fun_prop : Continuous (fun z : ℝ => (max (z - u) 0) ^ 2)).aestronglyMeasurable
      measurable_neg.aemeasurable).mpr ?_
    have heq : (fun z : ℝ => (max (-z - u) 0) ^ 2) = fun z => (max (-u - z) 0) ^ 2 := by
      ext z
      ring_nf
    simpa only [Function.comp_def, heq] using integrable_posPart_sq_stdGaussian (-u)
  rw [hneg, hingeSecondMoment, ← integral_add (integrable_posPart_sq_stdGaussian u) hi2]
  have hpt : (fun z : ℝ => (max (u - z) 0) ^ 2 + (max (z - u) 0) ^ 2) =
      fun z => (u ^ 2 - (2 * u) * z) + z ^ 2 := by
    ext z
    rcases le_total z u with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hid : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hlin : Integrable (fun z : ℝ => u ^ 2 - (2 * u) * z) (gaussianReal 0 1) :=
    (integrable_const (u ^ 2)).sub (hid.const_mul (2 * u))
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_memLp (memLp_id_gaussianReal (μ := 0) (v := 1) 2) le_rfl
  rw [hpt, integral_add hlin hsq,
    integral_sub (integrable_const (u ^ 2)) (hid.const_mul (2 * u)),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_id_gaussianReal, integral_sq_gaussianReal]
  simp

/-- At zero, `hingeSecondMoment 0 = 1 / 2`. -/
@[simp]
theorem hingeSecondMoment_zero : hingeSecondMoment 0 = 1 / 2 := by
  have h := hingeSecondMoment_add_neg 0
  rw [neg_zero] at h
  linarith

/-- Quadratic upper bound `hingeSecondMoment u ≤ u² + 1` for all `u : ℝ`. -/
theorem hingeSecondMoment_le_sq_add_one (u : ℝ) : hingeSecondMoment u ≤ u ^ 2 + 1 := by
  linarith [hingeSecondMoment_add_neg u, hingeSecondMoment_pos (-u)]

/-- `hingeSecondMoment` is convex on `ℝ`. -/
theorem convexOn_hingeSecondMoment : ConvexOn ℝ univ hingeSecondMoment := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, hingeSecondMoment]
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((integrable_posPart_sq_stdGaussian u).const_mul a)
      ((integrable_posPart_sq_stdGaussian v).const_mul b)]
  refine integral_mono (integrable_posPart_sq_stdGaussian (a * u + b * v))
    (((integrable_posPart_sq_stdGaussian u).const_mul a).add
      ((integrable_posPart_sq_stdGaussian v).const_mul b)) fun z => ?_
  have hlin : max (a * u + b * v - z) 0 ≤ a * max (u - z) 0 + b * max (v - z) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    have heq : a * u + b * v - z = a * (u - z) + b * (v - z) := by
      linear_combination z * hab
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hsq1 := pow_le_pow_left₀ (le_max_right (a * u + b * v - z) 0) hlin 2
  have hdiff : a * (max (u - z) 0) ^ 2 + b * (max (v - z) 0) ^ 2 -
      (a * max (u - z) 0 + b * max (v - z) 0) ^ 2 =
      a * b * (max (u - z) 0 - max (v - z) 0) ^ 2 := by
    rw [show a = 1 - b by linarith]
    ring
  have hnn : 0 ≤ a * b * (max (u - z) 0 - max (v - z) 0) ^ 2 := by positivity
  linarith

/-- `hingeSecondMoment` is continuous on `ℝ`. -/
theorem continuous_hingeSecondMoment : Continuous hingeSecondMoment := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hdom : Integrable (fun z : ℝ => 2 * (|u₀| + 1) ^ 2 + 2 * z ^ 2) (gaussianReal 0 1) :=
    (integrable_const _).add
      ((integrable_pow_of_memLp (memLp_id_gaussianReal (μ := 0) (v := 1) 2) le_rfl).const_mul 2)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun u =>
      (((continuous_const.sub continuous_id).max continuous_const).pow 2).aestronglyMeasurable)
    ?_ hdom (ae_of_all _ fun z => by fun_prop)
  filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
  refine ae_of_all _ fun z => ?_
  have hub : |u| ≤ |u₀| + 1 := by
    have h1 : |u - u₀| < 1 := by simpa [Real.dist_eq] using hu
    linarith [abs_sub_abs_le_abs_sub u u₀]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total 0 (u - z) with h | h
  · rw [max_eq_left h]
    have hu2 : u ^ 2 ≤ (|u₀| + 1) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hub 2
    nlinarith [sq_nonneg (u + z)]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (|u₀| + 1), sq_nonneg z]

end GaussianHinge

/-! ## Population Objective `fObj` and Uniform Strong Convexity -/

section PopulationObjective

/-- Population objective `fObj β₀ γ₀ t₀ t₁ = 𝔼[(t₀ Y + t₁ V - Z)₊²]` following [CandesSur2020],
written via the logistic conditional kernel over `X ~ N(0, 1)`. -/
def fObj (β₀ γ₀ t₀ t₁ : ℝ) : ℝ :=
  ∫ x : ℝ, (sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
    (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x))) ∂(gaussianReal 0 1)

private theorem continuous_fObj_integrand (β₀ γ₀ t₀ t₁ : ℝ) :
    Continuous (fun x : ℝ =>
      sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
        (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x))) := by
  have hs : Continuous (fun x : ℝ => sigmoid (β₀ + γ₀ * x)) :=
    continuous_sigmoid.comp (by fun_prop)
  have hu : Continuous (fun x : ℝ => t₀ + t₁ * x) := by fun_prop
  exact (hs.mul (continuous_hingeSecondMoment.comp hu)).add
    ((continuous_const.sub hs).mul (continuous_hingeSecondMoment.comp hu.neg))

private theorem fObj_integrand_le (β₀ γ₀ t₀ t₁ x : ℝ) :
    sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
      (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x)) ≤
      (t₀ + t₁ * x) ^ 2 + 1 := by
  have hs0 := (sigmoid_pos (β₀ + γ₀ * x)).le
  have hs1 := (sigmoid_lt_one (β₀ + γ₀ * x)).le
  have hg1 := hingeSecondMoment_le_sq_add_one (t₀ + t₁ * x)
  have hg2 := hingeSecondMoment_le_sq_add_one (-(t₀ + t₁ * x))
  rw [neg_sq] at hg2
  nlinarith

private theorem fObj_integrand_nonneg (β₀ γ₀ t₀ t₁ x : ℝ) :
    0 ≤ sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
      (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x)) := by
  have hs0 := (sigmoid_pos (β₀ + γ₀ * x)).le
  have hs1 := sub_nonneg.mpr (sigmoid_lt_one (β₀ + γ₀ * x)).le
  exact add_nonneg (mul_nonneg hs0 (hingeSecondMoment_pos _).le)
    (mul_nonneg hs1 (hingeSecondMoment_pos _).le)

/-- The integrand defining `fObj β₀ γ₀ t₀ t₁` is integrable under `N(0, 1)`. -/
theorem integrable_fObj_integrand (β₀ γ₀ t₀ t₁ : ℝ) :
    Integrable (fun x : ℝ =>
      sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
        (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x)))
      (gaussianReal 0 1) := by
  refine integrable_of_abs_le_poly_gaussianReal 0 1
    (continuous_fObj_integrand β₀ γ₀ t₀ t₁).aestronglyMeasurable
    (C := 2 * t₀ ^ 2 + 2 * t₁ ^ 2 + 1) (k := 2) fun x => ?_
  rw [abs_of_nonneg (fObj_integrand_nonneg β₀ γ₀ t₀ t₁ x), sq_abs]
  have h1 := fObj_integrand_le β₀ γ₀ t₀ t₁ x
  nlinarith [sq_nonneg (t₀ - t₁ * x), sq_nonneg t₀, sq_nonneg t₁, sq_nonneg x]

private theorem integrable_affine_sq_stdGaussian (v₀ v₁ : ℝ) :
    Integrable (fun x : ℝ => (v₀ + v₁ * x) ^ 2) (gaussianReal 0 1) := by
  refine integrable_of_abs_le_poly_gaussianReal 0 1
    (by fun_prop : Continuous (fun x : ℝ => (v₀ + v₁ * x) ^ 2)).aestronglyMeasurable
    (C := 2 * (v₀ ^ 2 + v₁ ^ 2)) (k := 2) fun x => ?_
  rw [abs_of_nonneg (sq_nonneg _), sq_abs]
  nlinarith [sq_nonneg (v₀ - v₁ * x), sq_nonneg v₀, sq_nonneg v₁, sq_nonneg x]

/-- Explicit uniform strong-convexity modulus of `fObj β₀ γ₀` for `|β₀| ≤ B`, `|γ₀| ≤ Γ`:
`α₀(B, Γ) = 2 σ(-(B + Γ)) ∫_{[-1, 1]} x² dN(0, 1)`. -/
def strongConvexConst (B Γ : ℝ) : ℝ :=
  2 * sigmoid (-(B + Γ)) * ∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)

/-- `strongConvexConst B Γ` is strictly positive for all `B, Γ : ℝ`. -/
theorem strongConvexConst_pos (B Γ : ℝ) : 0 < strongConvexConst B Γ := by
  have hsq2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_memLp (memLp_id_gaussianReal (μ := 0) (v := 1) 2) le_rfl
  have hint : 0 < ∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1) := by
    have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2.le⟩
    have h1 : (1 / 4 : ℝ) * (gaussianReal 0 1).real (Ioo (1 / 2 : ℝ) 1) ≤
        ∫ x in Ioo (1 / 2 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1) := by
      have hc : ∫ _x in Ioo (1 / 2 : ℝ) 1, (1 / 4 : ℝ) ∂(gaussianReal 0 1) =
          (1 / 4 : ℝ) * (gaussianReal 0 1).real (Ioo (1 / 2 : ℝ) 1) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact setIntegral_mono_on (integrable_const _).integrableOn
        hsq2.integrableOn measurableSet_Ioo
        fun x hx => by nlinarith [hx.1]
    have h2 : ∫ x in Ioo (1 / 2 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1) ≤
        ∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1) :=
      setIntegral_mono_set hsq2.integrableOn
        (ae_of_all _ fun x => sq_nonneg x) (ae_of_all _ fun x hx => hsub hx)
    exact lt_of_lt_of_le (mul_pos (by norm_num)
      (gaussianReal_real_Ioo_pos 0 one_ne_zero (by norm_num))) (h1.trans h2)
  unfold strongConvexConst
  exact mul_pos (mul_pos (by norm_num) (sigmoid_pos _)) hint

private theorem sigmoid_affine_ge_of_mem_Icc {B Γ β₀ γ₀ x : ℝ}
    (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    sigmoid (-(B + Γ)) ≤ sigmoid (β₀ + γ₀ * x) ∧
      sigmoid (-(B + Γ)) ≤ 1 - sigmoid (β₀ + γ₀ * x) := by
  have habs : |β₀ + γ₀ * x| ≤ B + Γ := by
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    calc |β₀ + γ₀ * x| ≤ |β₀| + |γ₀| * |x| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ B + Γ := by nlinarith [abs_nonneg γ₀]
  refine ⟨sigmoid_strictMono.monotone (by linarith [neg_abs_le (β₀ + γ₀ * x)]), ?_⟩
  rw [← sigmoid_neg]
  exact sigmoid_strictMono.monotone (by linarith [le_abs_self (β₀ + γ₀ * x)])

private theorem integral_Icc_affine_sq_ge (v₀ v₁ : ℝ) :
    (∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)) * (v₀ ^ 2 + v₁ ^ 2) ≤
      ∫ x in Icc (-1 : ℝ) 1, (v₀ + v₁ * x) ^ 2 ∂(gaussianReal 0 1) := by
  have hodd : ∫ x in Icc (-1 : ℝ) 1, x ∂(gaussianReal 0 1) = 0 := by
    have hsym := integral_neg_gaussianReal_zero 1
      ((Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ))
    have hneg : (fun z : ℝ => (Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ) (-z)) =
        fun z => -(Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ) z := by
      ext z
      by_cases hz : z ∈ Icc (-1 : ℝ) 1
      · have hzn : -z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
        simp [Set.indicator_of_mem hz, Set.indicator_of_mem hzn]
      · have hzn : -z ∉ Icc (-1 : ℝ) 1 := fun h => hz ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzn]
    rw [hneg, integral_neg, integral_indicator measurableSet_Icc] at hsym
    change ∫ x in Icc (-1 : ℝ) 1, id x ∂(gaussianReal 0 1) = 0
    linarith
  have hi2 : IntegrableOn (fun x : ℝ => x ^ 2) (Icc (-1 : ℝ) 1) (gaussianReal 0 1) :=
    (integrable_pow_of_memLp (memLp_id_gaussianReal (μ := 0) (v := 1) 2) le_rfl).integrableOn
  have hc_le : ∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1) ≤
      ∫ _x in Icc (-1 : ℝ) 1, (1 : ℝ) ∂(gaussianReal 0 1) :=
    setIntegral_mono_on hi2
      (integrable_const _).integrableOn measurableSet_Icc fun x hx => by nlinarith [hx.1, hx.2]
  have hi1 : IntegrableOn (fun x : ℝ => x) (Icc (-1 : ℝ) 1) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).integrableOn
  have hi0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).integrableOn
  have hexp : (fun x : ℝ => (v₀ + v₁ * x) ^ 2) =
      fun x => (v₀ ^ 2 * (1 : ℝ) + (2 * v₀ * v₁) * x) + v₁ ^ 2 * x ^ 2 := by
    ext x
    ring
  have hi01 : IntegrableOn (fun x : ℝ => v₀ ^ 2 * (1 : ℝ) + (2 * v₀ * v₁) * x)
      (Icc (-1 : ℝ) 1) (gaussianReal 0 1) :=
    (hi0.const_mul _).add (hi1.const_mul _)
  rw [hexp, integral_add hi01 (hi2.const_mul _),
    integral_add (hi0.const_mul _) (hi1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hodd, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left hc_le (sq_nonneg v₀)]

/-- At the origin `(t₀, t₁) = (0, 0)`, `fObj β₀ γ₀ 0 0 = 1 / 2` for all `β₀, γ₀ : ℝ`. -/
@[simp]
theorem fObj_zero_zero (β₀ γ₀ : ℝ) : fObj β₀ γ₀ 0 0 = 1 / 2 := by
  unfold fObj
  have h : ∀ x : ℝ, sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (0 + 0 * x) +
      (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(0 + 0 * x)) = 1 / 2 := fun x => by
    simp only [zero_mul, add_zero, neg_zero, hingeSecondMoment_zero]
    ring
  simp_rw [h, integral_const, probReal_univ, one_smul]

private theorem fObj_integrand_ge_on_Icc {B Γ β₀ γ₀ t₀ t₁ x : ℝ}
    (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    sigmoid (-(B + Γ)) * ((t₀ + t₁ * x) ^ 2 + 1) ≤
      sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (t₀ + t₁ * x) +
        (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(t₀ + t₁ * x)) := by
  have ⟨hs1, hs2⟩ := sigmoid_affine_ge_of_mem_Icc hβ hγ hx
  have hsum := hingeSecondMoment_add_neg (t₀ + t₁ * x)
  have hg1 := (hingeSecondMoment_pos (t₀ + t₁ * x)).le
  have hg2 := (hingeSecondMoment_pos (-(t₀ + t₁ * x))).le
  nlinarith

/-- Uniform strictly positive lower bound on `fObj β₀ γ₀ t₀ t₁` over all `(t₀, t₁) ∈ ℝ²` and
`|β₀| ≤ B`, `|γ₀| ≤ Γ`. -/
theorem fObj_ge_uniform {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) (t₀ t₁ : ℝ) :
    sigmoid (-(B + Γ)) * (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) ≤ fObj β₀ γ₀ t₀ t₁ := by
  have h1 : sigmoid (-(B + Γ)) * (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) =
      ∫ _x in Icc (-1 : ℝ) 1, sigmoid (-(B + Γ)) ∂(gaussianReal 0 1) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [h1, fObj]
  refine (setIntegral_mono_on (integrable_const _).integrableOn
    (integrable_fObj_integrand β₀ γ₀ t₀ t₁).integrableOn measurableSet_Icc fun x hx => ?_).trans
    (setIntegral_le_integral (integrable_fObj_integrand β₀ γ₀ t₀ t₁)
      (ae_of_all _ fun x => fObj_integrand_nonneg β₀ γ₀ t₀ t₁ x))
  have hge := fObj_integrand_ge_on_Icc (t₀ := t₀) (t₁ := t₁) hβ hγ hx
  nlinarith [sq_nonneg (t₀ + t₁ * x), sigmoid_pos (-(B + Γ))]

/-- Uniform quadratic coercivity of `fObj β₀ γ₀` for `|β₀| ≤ B`, `|γ₀| ≤ Γ`:
`strongConvexConst B Γ / 2 * (t₀ ^ 2 + t₁ ^ 2) ≤ fObj β₀ γ₀ t₀ t₁`. -/
theorem fObj_ge_quadratic {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) (t₀ t₁ : ℝ) :
    strongConvexConst B Γ / 2 * (t₀ ^ 2 + t₁ ^ 2) ≤ fObj β₀ γ₀ t₀ t₁ := by
  have hstep1 : strongConvexConst B Γ / 2 * (t₀ ^ 2 + t₁ ^ 2) ≤
      ∫ x in Icc (-1 : ℝ) 1, sigmoid (-(B + Γ)) * (t₀ + t₁ * x) ^ 2 ∂(gaussianReal 0 1) := by
    rw [integral_const_mul, strongConvexConst, show 2 * sigmoid (-(B + Γ)) *
      (∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)) / 2 * (t₀ ^ 2 + t₁ ^ 2) =
      sigmoid (-(B + Γ)) * ((∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)) *
        (t₀ ^ 2 + t₁ ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (integral_Icc_affine_sq_ge t₀ t₁) (sigmoid_pos _).le
  refine hstep1.trans ?_
  rw [fObj]
  refine (setIntegral_mono_on ((integrable_affine_sq_stdGaussian t₀ t₁).const_mul _).integrableOn
    (integrable_fObj_integrand β₀ γ₀ t₀ t₁).integrableOn measurableSet_Icc fun x hx => ?_).trans
    (setIntegral_le_integral (integrable_fObj_integrand β₀ γ₀ t₀ t₁)
      (ae_of_all _ fun x => fObj_integrand_nonneg β₀ γ₀ t₀ t₁ x))
  have hge := fObj_integrand_ge_on_Icc (t₀ := t₀) (t₁ := t₁) hβ hγ hx
  nlinarith [sigmoid_pos (-(B + Γ))]

private theorem fObj_convex_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (t s : ℝ × ℝ) (x : ℝ) :
    hingeSecondMoment ((a * t.1 + b * s.1) + (a * t.2 + b * s.2) * x) ≤
      a * hingeSecondMoment (t.1 + t.2 * x) + b * hingeSecondMoment (s.1 + s.2 * x) ∧
    hingeSecondMoment (-((a * t.1 + b * s.1) + (a * t.2 + b * s.2) * x)) ≤
      a * hingeSecondMoment (-(t.1 + t.2 * x)) + b * hingeSecondMoment (-(s.1 + s.2 * x)) := by
  have h1 := convexOn_hingeSecondMoment.2 (mem_univ (t.1 + t.2 * x))
    (mem_univ (s.1 + s.2 * x)) ha hb hab
  have h2 := convexOn_hingeSecondMoment.2 (mem_univ (-(t.1 + t.2 * x)))
    (mem_univ (-(s.1 + s.2 * x))) ha hb hab
  simp only [smul_eq_mul] at h1 h2
  have hm1 : a * (t.1 + t.2 * x) + b * (s.1 + s.2 * x) =
      (a * t.1 + b * s.1) + (a * t.2 + b * s.2) * x := by ring
  have hm2 : a * -(t.1 + t.2 * x) + b * -(s.1 + s.2 * x) =
      -((a * t.1 + b * s.1) + (a * t.2 + b * s.2) * x) := by ring
  exact ⟨hm1 ▸ h1, hm2 ▸ h2⟩

/-- Uniform strong convexity of `fObj β₀ γ₀` on `ℝ × ℝ` for `|β₀| ≤ B`, `|γ₀| ≤ Γ`. -/
theorem fObj_strong_convex {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (t s : ℝ × ℝ) :
    fObj β₀ γ₀ (a * t.1 + b * s.1) (a * t.2 + b * s.2) +
        strongConvexConst B Γ / 2 * (a * b) * ((t.1 - s.1) ^ 2 + (t.2 - s.2) ^ 2) ≤
      a * fObj β₀ γ₀ t.1 t.2 + b * fObj β₀ γ₀ s.1 s.2 := by
  let g : ℝ × ℝ → ℝ → ℝ := fun p x =>
    sigmoid (β₀ + γ₀ * x) * hingeSecondMoment (p.1 + p.2 * x) +
      (1 - sigmoid (β₀ + γ₀ * x)) * hingeSecondMoment (-(p.1 + p.2 * x))
  let m : ℝ × ℝ := (a * t.1 + b * s.1, a * t.2 + b * s.2)
  let δ : ℝ → ℝ := fun x => a * g t x + b * g s x - g m x
  have hδ_int : Integrable δ (gaussianReal 0 1) :=
    (((integrable_fObj_integrand β₀ γ₀ t.1 t.2).const_mul a).add
      ((integrable_fObj_integrand β₀ γ₀ s.1 s.2).const_mul b)).sub
      (integrable_fObj_integrand β₀ γ₀ m.1 m.2)
  have hδ_eq : ∫ x, δ x ∂(gaussianReal 0 1) =
      a * fObj β₀ γ₀ t.1 t.2 + b * fObj β₀ γ₀ s.1 s.2 - fObj β₀ γ₀ m.1 m.2 := by
    have hgt : Integrable (g t) (gaussianReal 0 1) := integrable_fObj_integrand β₀ γ₀ t.1 t.2
    have hgs : Integrable (g s) (gaussianReal 0 1) := integrable_fObj_integrand β₀ γ₀ s.1 s.2
    have hgm : Integrable (g m) (gaussianReal 0 1) := integrable_fObj_integrand β₀ γ₀ m.1 m.2
    have hsum : Integrable (fun x => a * g t x + b * g s x) (gaussianReal 0 1) :=
      (hgt.const_mul a).add (hgs.const_mul b)
    dsimp only [δ]
    rw [integral_sub hsum hgm, integral_add (hgt.const_mul a) (hgs.const_mul b),
      integral_const_mul, integral_const_mul]
    rfl
  have hconv_pt : ∀ x : ℝ, 0 ≤ δ x := fun x => by
    have ⟨h1, h2⟩ := fObj_convex_pair ha hb hab t s x
    have hs0 := (sigmoid_pos (β₀ + γ₀ * x)).le
    have hs1 := sub_nonneg.mpr (sigmoid_lt_one (β₀ + γ₀ * x)).le
    dsimp only [δ, g, m]
    nlinarith
  have hδ_Icc : ∀ x ∈ Icc (-1 : ℝ) 1,
      sigmoid (-(B + Γ)) * (a * b) * ((t.1 - s.1) + (t.2 - s.2) * x) ^ 2 ≤ δ x := fun x hx => by
    have ⟨hs1, hs2⟩ := sigmoid_affine_ge_of_mem_Icc hβ hγ hx
    have ⟨h1, h2⟩ := fObj_convex_pair ha hb hab t s x
    have ht := hingeSecondMoment_add_neg (t.1 + t.2 * x)
    have hs := hingeSecondMoment_add_neg (s.1 + s.2 * x)
    have hm := hingeSecondMoment_add_neg (m.1 + m.2 * x)
    have hquad : a * ((t.1 + t.2 * x) ^ 2 + 1) + b * ((s.1 + s.2 * x) ^ 2 + 1) -
        ((m.1 + m.2 * x) ^ 2 + 1) = a * b * ((t.1 - s.1) + (t.2 - s.2) * x) ^ 2 := by
      dsimp only [m]
      rw [show a = 1 - b by linarith]
      ring
    dsimp only [δ, g, m] at h1 h2 hm hquad ⊢
    set D1 : ℝ := a * hingeSecondMoment (t.1 + t.2 * x) + b * hingeSecondMoment (s.1 + s.2 * x) -
      hingeSecondMoment (a * t.1 + b * s.1 + (a * t.2 + b * s.2) * x)
    set D2 : ℝ := a * hingeSecondMoment (-(t.1 + t.2 * x)) +
      b * hingeSecondMoment (-(s.1 + s.2 * x)) -
      hingeSecondMoment (-(a * t.1 + b * s.1 + (a * t.2 + b * s.2) * x))
    have hD12 : D1 + D2 = a * b * ((t.1 - s.1) + (t.2 - s.2) * x) ^ 2 := by
      dsimp only [D1, D2]
      linear_combination a * ht + b * hs - hm + hquad
    have hmul := add_le_add (mul_le_mul_of_nonneg_right hs1 (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_right hs2 (sub_nonneg.mpr h2))
    have hlin : (β₀ + γ₀ * x).sigmoid * D1 + (1 - (β₀ + γ₀ * x).sigmoid) * D2 =
        a * ((β₀ + γ₀ * x).sigmoid * hingeSecondMoment (t.1 + t.2 * x) +
            (1 - (β₀ + γ₀ * x).sigmoid) * hingeSecondMoment (-(t.1 + t.2 * x))) +
          b * ((β₀ + γ₀ * x).sigmoid * hingeSecondMoment (s.1 + s.2 * x) +
            (1 - (β₀ + γ₀ * x).sigmoid) * hingeSecondMoment (-(s.1 + s.2 * x))) -
          ((β₀ + γ₀ * x).sigmoid *
              hingeSecondMoment (a * t.1 + b * s.1 + (a * t.2 + b * s.2) * x) +
            (1 - (β₀ + γ₀ * x).sigmoid) *
              hingeSecondMoment (-(a * t.1 + b * s.1 + (a * t.2 + b * s.2) * x))) := by
      dsimp only [D1, D2]
      ring
    linarith [show sigmoid (-(B + Γ)) * (a * b) * ((t.1 - s.1) + (t.2 - s.2) * x) ^ 2 =
        sigmoid (-(B + Γ)) * D1 + sigmoid (-(B + Γ)) * D2 by
      rw [← mul_add, hD12]
      ring]
  have hlow : strongConvexConst B Γ / 2 * (a * b) * ((t.1 - s.1) ^ 2 + (t.2 - s.2) ^ 2) ≤
      ∫ x in Icc (-1 : ℝ) 1,
        sigmoid (-(B + Γ)) * (a * b) * ((t.1 - s.1) + (t.2 - s.2) * x) ^ 2
        ∂(gaussianReal 0 1) := by
    rw [integral_const_mul, strongConvexConst,
      show 2 * sigmoid (-(B + Γ)) * (∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)) / 2 *
        (a * b) * ((t.1 - s.1) ^ 2 + (t.2 - s.2) ^ 2) =
        sigmoid (-(B + Γ)) * (a * b) * ((∫ x in Icc (-1 : ℝ) 1, x ^ 2 ∂(gaussianReal 0 1)) *
          ((t.1 - s.1) ^ 2 + (t.2 - s.2) ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left (integral_Icc_affine_sq_ge (t.1 - s.1) (t.2 - s.2))
      (mul_nonneg (sigmoid_pos _).le (mul_nonneg ha hb))
  have hmid := (setIntegral_mono_on
    ((integrable_affine_sq_stdGaussian (t.1 - s.1) (t.2 - s.2)).const_mul _).integrableOn
    hδ_int.integrableOn measurableSet_Icc hδ_Icc).trans
    (setIntegral_le_integral hδ_int (ae_of_all _ hconv_pt))
  linarith [hlow.trans hmid, hδ_eq]

/-- `(t₀, t₁) ↦ fObj β₀ γ₀ t₀ t₁` is strictly convex on `ℝ × ℝ`. -/
theorem strictConvexOn_fObj (β₀ γ₀ : ℝ) :
    StrictConvexOn ℝ univ (fun t : ℝ × ℝ => fObj β₀ γ₀ t.1 t.2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hsc := fObj_strong_convex (le_refl |β₀|) (le_refl |γ₀|) ha.le hb.le hab x y
  have hα : 0 < strongConvexConst |β₀| |γ₀| := strongConvexConst_pos _ _
  have hdpos : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    by_contra h
    have hle := not_lt.mp h
    apply hxy
    ext <;> nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have hpos : 0 < strongConvexConst |β₀| |γ₀| / 2 * (a * b) *
      ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith

/-- `(t₀, t₁) ↦ fObj β₀ γ₀ t₀ t₁` is continuous on `ℝ × ℝ`. -/
theorem continuous_fObj (β₀ γ₀ : ℝ) : Continuous (fun t : ℝ × ℝ => fObj β₀ γ₀ t.1 t.2) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R : ℝ := |t₀.1| + |t₀.2| + 2
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_of_memLp (memLp_id_gaussianReal (μ := 0) (v := 1) 2) le_rfl
  have hdom : Integrable (fun x : ℝ => 2 * R ^ 2 * (1 + x ^ 2) + 1) (gaussianReal 0 1) :=
    (((integrable_const (1 : ℝ)).add hsq).const_mul (2 * R ^ 2)).add (integrable_const 1)
  refine continuousAt_of_dominated
    (Eventually.of_forall fun t => (continuous_fObj_integrand β₀ γ₀ t.1 t.2).aestronglyMeasurable)
    ?_ hdom (ae_of_all _ fun x => by
      have hc1 := continuous_hingeSecondMoment.comp (show Continuous fun t : ℝ × ℝ =>
        t.1 + t.2 * x by fun_prop)
      have hc2 := continuous_hingeSecondMoment.comp (show Continuous fun t : ℝ × ℝ =>
        -(t.1 + t.2 * x) by fun_prop)
      exact ((continuous_const.mul hc1).add (continuous_const.mul hc2)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (fObj_integrand_nonneg β₀ γ₀ t.1 t.2 x)]
  have hmax : max |t.1 - t₀.1| |t.2 - t₀.2| < 1 := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using ht
  have h1 : |t.1| ≤ R := by
    dsimp only [R]
    linarith [(max_lt_iff.mp hmax).1, abs_sub_abs_le_abs_sub t.1 t₀.1, abs_nonneg t₀.2]
  have h2 : |t.2| ≤ R := by
    dsimp only [R]
    linarith [(max_lt_iff.mp hmax).2, abs_sub_abs_le_abs_sub t.2 t₀.2, abs_nonneg t₀.1]
  have ht1 : t.1 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs t.1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have ht2 : t.2 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs t.2]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hbd := fObj_integrand_le β₀ γ₀ t.1 t.2 x
  nlinarith [sq_nonneg (t.1 - t.2 * x), sq_nonneg x]

end PopulationObjective

/-! ## Critical Boundary `h_MLE`, Existence, Symmetries, and Axis Reductions -/

section BoundaryCurve

/-- `fObj β₀ γ₀` has a unique global minimizer on `ℝ × ℝ`. -/
theorem existsUnique_fObj_minimizer (β₀ γ₀ : ℝ) :
    ∃! t : ℝ × ℝ, ∀ s : ℝ × ℝ, fObj β₀ γ₀ t.1 t.2 ≤ fObj β₀ γ₀ s.1 s.2 := by
  set α := strongConvexConst |β₀| |γ₀|
  have hα : 0 < α := strongConvexConst_pos _ _
  let R : ℝ := √(α⁻¹) + 1
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_self]
    positivity
  obtain ⟨tStar, _, htMin⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMinOn
    ⟨(0, 0), h0_mem⟩ (continuous_fObj β₀ γ₀).continuousOn
  have htMin' := isMinOn_iff.mp htMin
  have h0 : fObj β₀ γ₀ tStar.1 tStar.2 ≤ 1 / 2 :=
    (htMin' (0, 0) h0_mem).trans_eq (fObj_zero_zero β₀ γ₀)
  have hglob : ∀ s : ℝ × ℝ, fObj β₀ γ₀ tStar.1 tStar.2 ≤ fObj β₀ γ₀ s.1 s.2 := fun s => by
    by_cases hs : ‖s‖ ≤ R
    · exact htMin' s (mem_closedBall_zero_iff.mpr hs)
    · have hgt : R < ‖s‖ := not_le.mp hs
      have hnsq : ‖s‖ ^ 2 ≤ s.1 ^ 2 + s.2 ^ 2 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total |s.1| |s.2| with h | h
        · rw [max_eq_right h, sq_abs]
          linarith only [sq_nonneg s.1]
        · rw [max_eq_left h, sq_abs]
          linarith only [sq_nonneg s.2]
      have hRsq : α⁻¹ ≤ ‖s‖ ^ 2 := by
        have h1 : √(α⁻¹) ≤ ‖s‖ := by
          dsimp only [R] at hgt
          linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (inv_nonneg.mpr hα.le)] at h2
      have hq := fObj_ge_quadratic (le_refl |β₀|) (le_refl |γ₀|) s.1 s.2
      have hmul := mul_le_mul_of_nonneg_left (hRsq.trans hnsq) (by positivity : 0 ≤ α / 2)
      have hinv : α / 2 * α⁻¹ = 1 / 2 := by rw [div_mul_eq_mul_div, mul_inv_cancel₀ hα.ne']
      linarith
  refine ⟨tStar, hglob, fun t' ht' => ?_⟩
  by_contra hne
  have hlt := (strictConvexOn_fObj β₀ γ₀).2 (mem_univ t') (mem_univ tStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hlt
  linarith [hglob ((1 / 2 : ℝ) • t' + (1 / 2 : ℝ) • tStar), ht' tStar]

/-- The unique global minimizer `(t₀*, t₁*) ∈ ℝ²` of `fObj β₀ γ₀`. -/
def hMLEMinimizer (β₀ γ₀ : ℝ) : ℝ × ℝ :=
  Classical.choose (existsUnique_fObj_minimizer β₀ γ₀).exists

/-- Candès–Sur phase-transition boundary `h_MLE(β₀, γ₀) = min_{t₀, t₁ ∈ ℝ} 𝔼[(t₀ Y + t₁ V - Z)₊²]`
following [CandesSur2020]. -/
def hMLE (β₀ γ₀ : ℝ) : ℝ :=
  sInf (Set.range fun t : ℝ × ℝ => fObj β₀ γ₀ t.1 t.2)

/-- No-intercept phase-transition boundary `min_{t ∈ ℝ} 𝔼[(t V - Z)₊²]` following
[CandesSur2020]. -/
def hMLENoIntercept (γ₀ : ℝ) : ℝ :=
  sInf (Set.range fun t : ℝ => fObj 0 γ₀ 0 t)

/-- `hMLEMinimizer β₀ γ₀` globally minimizes `fObj β₀ γ₀`. -/
theorem hMLEMinimizer_isMin (β₀ γ₀ : ℝ) (t₀ t₁ : ℝ) :
    fObj β₀ γ₀ (hMLEMinimizer β₀ γ₀).1 (hMLEMinimizer β₀ γ₀).2 ≤ fObj β₀ γ₀ t₀ t₁ :=
  Classical.choose_spec (existsUnique_fObj_minimizer β₀ γ₀).exists (t₀, t₁)

/-- Uniqueness of `hMLEMinimizer β₀ γ₀`. -/
theorem eq_hMLEMinimizer_of_isMin {β₀ γ₀ : ℝ} {t : ℝ × ℝ}
    (ht : ∀ s : ℝ × ℝ, fObj β₀ γ₀ t.1 t.2 ≤ fObj β₀ γ₀ s.1 s.2) :
    t = hMLEMinimizer β₀ γ₀ :=
  (existsUnique_fObj_minimizer β₀ γ₀).unique ht (fun s => hMLEMinimizer_isMin β₀ γ₀ s.1 s.2)

/-- `hMLE β₀ γ₀` is attained at `hMLEMinimizer β₀ γ₀`. -/
theorem hMLE_eq_fObj_minimizer (β₀ γ₀ : ℝ) :
    hMLE β₀ γ₀ = fObj β₀ γ₀ (hMLEMinimizer β₀ γ₀).1 (hMLEMinimizer β₀ γ₀).2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨fObj β₀ γ₀ (hMLEMinimizer β₀ γ₀).1 (hMLEMinimizer β₀ γ₀).2, ?_⟩
      ⟨hMLEMinimizer β₀ γ₀, rfl⟩
    rintro _ ⟨s, rfl⟩
    exact hMLEMinimizer_isMin β₀ γ₀ s.1 s.2
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact hMLEMinimizer_isMin β₀ γ₀ s.1 s.2

/-- `hMLE β₀ γ₀ ≤ fObj β₀ γ₀ t₀ t₁` for all `t₀, t₁ : ℝ`. -/
theorem hMLE_le_fObj (β₀ γ₀ t₀ t₁ : ℝ) : hMLE β₀ γ₀ ≤ fObj β₀ γ₀ t₀ t₁ := by
  rw [hMLE_eq_fObj_minimizer]
  exact hMLEMinimizer_isMin β₀ γ₀ t₀ t₁

/-- Strong-convexity quadratic growth of `fObj` around `hMLEMinimizer`. -/
theorem fObj_ge_hMLE_add_sq {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) (t₀ t₁ : ℝ) :
    hMLE β₀ γ₀ + strongConvexConst B Γ / 4 *
        ((t₀ - (hMLEMinimizer β₀ γ₀).1) ^ 2 + (t₁ - (hMLEMinimizer β₀ γ₀).2) ^ 2) ≤
      fObj β₀ γ₀ t₀ t₁ := by
  set tStar := hMLEMinimizer β₀ γ₀
  have hsc := fObj_strong_convex hβ hγ (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (t₀, t₁) tStar
  have hmin := hMLE_le_fObj β₀ γ₀ (1 / 2 * t₀ + 1 / 2 * tStar.1) (1 / 2 * t₁ + 1 / 2 * tStar.2)
  rw [← hMLE_eq_fObj_minimizer] at hsc
  linarith

/-- Uniform positive lower bound on `hMLE β₀ γ₀` for `|β₀| ≤ B`, `|γ₀| ≤ Γ`. -/
theorem hMLE_ge_uniform {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) :
    sigmoid (-(B + Γ)) * (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) ≤ hMLE β₀ γ₀ := by
  rw [hMLE_eq_fObj_minimizer]
  exact fObj_ge_uniform hβ hγ _ _

/-- `0 < hMLE β₀ γ₀` for all `β₀, γ₀ : ℝ`. -/
theorem hMLE_pos (β₀ γ₀ : ℝ) : 0 < hMLE β₀ γ₀ := by
  have hm : 0 < (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) :=
    lt_of_lt_of_le (gaussianReal_real_Ioo_pos 0 one_ne_zero (by norm_num : (-1 : ℝ) < 1))
      (measureReal_mono Ioo_subset_Icc_self)
  exact lt_of_lt_of_le (mul_pos (sigmoid_pos _) hm) (hMLE_ge_uniform (le_refl |β₀|) (le_refl |γ₀|))

/-- `hMLE β₀ γ₀ ≤ 1 / 2` for all `β₀, γ₀ : ℝ`. -/
theorem hMLE_le_half (β₀ γ₀ : ℝ) : hMLE β₀ γ₀ ≤ 1 / 2 :=
  (hMLE_le_fObj β₀ γ₀ 0 0).trans_eq (fObj_zero_zero β₀ γ₀)

/-- Uniform Euclidean norm-squared bound on `hMLEMinimizer β₀ γ₀` for `|β₀| ≤ B`, `|γ₀| ≤ Γ`. -/
theorem hMLEMinimizer_norm_sq_le {B Γ β₀ γ₀ : ℝ} (hβ : |β₀| ≤ B) (hγ : |γ₀| ≤ Γ) :
    (hMLEMinimizer β₀ γ₀).1 ^ 2 + (hMLEMinimizer β₀ γ₀).2 ^ 2 ≤
      (strongConvexConst B Γ)⁻¹ := by
  have hα : 0 < strongConvexConst B Γ := strongConvexConst_pos B Γ
  have h1 := fObj_ge_quadratic hβ hγ (hMLEMinimizer β₀ γ₀).1 (hMLEMinimizer β₀ γ₀).2
  rw [← hMLE_eq_fObj_minimizer] at h1
  have h2 := hMLE_le_half β₀ γ₀
  rw [inv_eq_one_div, le_div_iff₀' hα]
  linarith

/-- Intercept-sign symmetry of `fObj`: `fObj (-β₀) γ₀ (-t₀) t₁ = fObj β₀ γ₀ t₀ t₁`. -/
theorem fObj_neg_beta (β₀ γ₀ t₀ t₁ : ℝ) :
    fObj (-β₀) γ₀ (-t₀) t₁ = fObj β₀ γ₀ t₀ t₁ := by
  unfold fObj
  rw [← integral_neg_gaussianReal_zero 1]
  congr 1
  ext x
  have hs : -β₀ + γ₀ * -x = -(β₀ + γ₀ * x) := by ring
  have hu : -t₀ + t₁ * -x = -(t₀ + t₁ * x) := by ring
  rw [hs, hu, sigmoid_neg, neg_neg]
  ring

/-- Signal-sign symmetry of `fObj`: `fObj β₀ (-γ₀) t₀ (-t₁) = fObj β₀ γ₀ t₀ t₁`. -/
theorem fObj_neg_gamma (β₀ γ₀ t₀ t₁ : ℝ) :
    fObj β₀ (-γ₀) t₀ (-t₁) = fObj β₀ γ₀ t₀ t₁ := by
  unfold fObj
  rw [← integral_neg_gaussianReal_zero 1]
  congr 1
  ext x
  simp only [neg_mul_neg]

/-- Intercept-sign symmetry of `hMLE` following [CandesSur2020]: `hMLE (-β₀) γ₀ = hMLE β₀ γ₀`. -/
theorem hMLE_neg_left (β₀ γ₀ : ℝ) : hMLE (-β₀) γ₀ = hMLE β₀ γ₀ := by
  refine le_antisymm ?_ ?_
  · rw [hMLE_eq_fObj_minimizer β₀ γ₀, ← fObj_neg_beta]
    exact hMLE_le_fObj _ _ _ _
  · rw [hMLE_eq_fObj_minimizer (-β₀) γ₀]
    have h := fObj_neg_beta (-β₀) γ₀ (hMLEMinimizer (-β₀) γ₀).1 (hMLEMinimizer (-β₀) γ₀).2
    rw [neg_neg] at h
    rw [← h]
    exact hMLE_le_fObj _ _ _ _

/-- Signal-sign symmetry of `hMLE`: `hMLE β₀ (-γ₀) = hMLE β₀ γ₀`. -/
theorem hMLE_neg_right (β₀ γ₀ : ℝ) : hMLE β₀ (-γ₀) = hMLE β₀ γ₀ := by
  refine le_antisymm ?_ ?_
  · rw [hMLE_eq_fObj_minimizer β₀ γ₀, ← fObj_neg_gamma]
    exact hMLE_le_fObj _ _ _ _
  · rw [hMLE_eq_fObj_minimizer β₀ (-γ₀)]
    have h := fObj_neg_gamma β₀ (-γ₀) (hMLEMinimizer β₀ (-γ₀)).1 (hMLEMinimizer β₀ (-γ₀)).2
    rw [neg_neg] at h
    rw [← h]
    exact hMLE_le_fObj _ _ _ _

/-- At `γ₀ = 0`, the unique minimizer of `fObj β₀ 0` has `t₁* = 0`. -/
theorem hMLEMinimizer_gamma_zero_snd (β₀ : ℝ) : (hMLEMinimizer β₀ 0).2 = 0 := by
  set t := hMLEMinimizer β₀ 0
  have heq : (t.1, -t.2) = t := eq_hMLEMinimizer_of_isMin fun s => by
    have h := fObj_neg_gamma β₀ 0 t.1 t.2
    rw [neg_zero] at h
    dsimp only
    rw [h]
    exact hMLEMinimizer_isMin β₀ 0 s.1 s.2
  have h2 := congrArg Prod.snd heq
  dsimp only at h2
  linarith

/-- At `β₀ = 0`, the unique minimizer of `fObj 0 γ₀` has `t₀* = 0`. -/
theorem hMLEMinimizer_beta_zero_fst (γ₀ : ℝ) : (hMLEMinimizer 0 γ₀).1 = 0 := by
  set t := hMLEMinimizer 0 γ₀
  have heq : (-t.1, t.2) = t := eq_hMLEMinimizer_of_isMin fun s => by
    have h := fObj_neg_beta 0 γ₀ t.1 t.2
    rw [neg_zero] at h
    dsimp only
    rw [h]
    exact hMLEMinimizer_isMin 0 γ₀ s.1 s.2
  have h1 := congrArg Prod.fst heq
  dsimp only at h1
  linarith

/-- Cover's threshold following [CandesSur2020]: `hMLE 0 0 = 1 / 2`. -/
@[simp]
theorem hMLE_zero_zero : hMLE 0 0 = 1 / 2 := by
  rw [hMLE_eq_fObj_minimizer, hMLEMinimizer_beta_zero_fst 0, hMLEMinimizer_gamma_zero_snd 0,
    fObj_zero_zero]

/-- Axis reduction at `γ₀ = 0` following [CandesSur2020]: `hMLE β₀ 0` reduces to the
one-dimensional infimum over `t₀`, attained at `(hMLEMinimizer β₀ 0).1`. -/
theorem hMLE_gamma_zero (β₀ : ℝ) :
    hMLE β₀ 0 = sInf (Set.range fun t : ℝ => fObj β₀ 0 t 0) ∧
      (∃ t : ℝ, fObj β₀ 0 t 0 = hMLE β₀ 0) ∧
      ∀ t : ℝ, fObj β₀ 0 t 0 =
        sigmoid β₀ * hingeSecondMoment t + (1 - sigmoid β₀) * hingeSecondMoment (-t) := by
  have hval : fObj β₀ 0 (hMLEMinimizer β₀ 0).1 0 = hMLE β₀ 0 := by
    rw [hMLE_eq_fObj_minimizer, hMLEMinimizer_gamma_zero_snd β₀]
  refine ⟨le_antisymm ?_ ?_, ⟨(hMLEMinimizer β₀ 0).1, hval⟩, fun t => ?_⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact hMLE_le_fObj β₀ 0 t 0
  · rw [← hval]
    refine csInf_le ⟨hMLE β₀ 0, ?_⟩ ⟨(hMLEMinimizer β₀ 0).1, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact hMLE_le_fObj β₀ 0 t 0
  · simp [fObj, integral_const, probReal_univ]

/-- Axis reduction at `β₀ = 0` following [CandesSur2020]: `hMLE 0 γ₀ = hMLENoIntercept γ₀`,
attained at `(hMLEMinimizer 0 γ₀).2`. -/
theorem hMLE_beta_zero (γ₀ : ℝ) :
    hMLE 0 γ₀ = hMLENoIntercept γ₀ ∧ ∃ t : ℝ, fObj 0 γ₀ 0 t = hMLE 0 γ₀ := by
  have hval : fObj 0 γ₀ 0 (hMLEMinimizer 0 γ₀).2 = hMLE 0 γ₀ := by
    rw [hMLE_eq_fObj_minimizer, hMLEMinimizer_beta_zero_fst γ₀]
  refine ⟨le_antisymm ?_ ?_, ⟨(hMLEMinimizer 0 γ₀).2, hval⟩⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact hMLE_le_fObj 0 γ₀ 0 t
  · rw [← hval]
    refine csInf_le ⟨hMLE 0 γ₀, ?_⟩ ⟨(hMLEMinimizer 0 γ₀).2, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact hMLE_le_fObj 0 γ₀ 0 t

/-- Non-vacuity witness: `hMLE` is strictly positive, equals `1 / 2` at `(0, 0)`, agrees with
`hMLENoIntercept` along `β₀ = 0`, and is symmetric under sign flips. -/
private example :
    0 < hMLE 1 2 ∧ hMLE 0 0 = 1 / 2 ∧ hMLE 0 2 = hMLENoIntercept 2 ∧
      hMLE (-1) (-2) = hMLE 1 2 :=
  ⟨hMLE_pos 1 2, hMLE_zero_zero, (hMLE_beta_zero 2).1,
    (hMLE_neg_left 1 (-2)).trans (hMLE_neg_right 1 2)⟩

end BoundaryCurve

end Cslib.MachineLearning.LogisticRegression
