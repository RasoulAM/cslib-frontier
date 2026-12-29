/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.InnerProductSpace.ConvexCutoff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.ConvexGradient
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A second Gaussian moment against translated cutoffs

A single directional integration by parts turns a centered quadratic Gaussian
weight into a linear one. For a difference of translates this costs only the
variation of the derivative. Applying the averaged derivative bound gives an
estimate proportional to the noise scale, useful near the endpoint with small
Gaussian noise in a comparison of convex events.
-/

public section

open MeasureTheory ProbabilityTheory Real Module Set
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- First absolute moment of a linear projection of a standard Gaussian. -/
theorem integral_abs_inner_stdGaussian (u : E) :
    (∫ x, |⟪u, x⟫| ∂stdGaussian E) = ‖u‖ * √(2 / π) := by
  by_cases hu : u = 0
  · simp [hu]
  let v := NormedSpace.normalize u
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hu
  have he (x : E) : |⟪u, x⟫| = ‖u‖ * |⟪v, x⟫| := by
    rw [← abs_of_nonneg (norm_nonneg u), ← abs_mul, ← real_inner_smul_left,
      show ‖u‖ • v = u from NormedSpace.norm_smul_normalize _]
  simp_rw [he]
  rw [integral_const_mul, ← integral_map (f := fun r : ℝ => |r|)
    (by fun_prop) (by fun_prop), stdGaussian_map_inner_unit hv, integral_abs_gaussianReal]

private theorem centered_sq_stein {f f' : E → ℝ} {u : E} {B C : ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ B) (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x u)
    (hc : ∀ x, ‖f' x‖ ≤ C) :
    (∫ x, f x * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E) =
      ∫ x, f' x * ⟪u, x⟫ ∂stdGaussian E := by
  let G := stdGaussian E
  have hi : Integrable (fun x => ⟪u, x⟫) G := IsGaussian.integrable_id.const_inner u
  have hi₂ : Integrable (fun x => ⟪u, x⟫ ^ 2) G :=
    (IsGaussian.memLp_two_id.const_inner u).integrable_sq
  have hm : AEStronglyMeasurable f' G := by
    rw [show f' = fun x => lineDeriv ℝ f x u from funext fun x => (hd x).lineDeriv.symm]
    exact aestronglyMeasurable_lineDeriv hf G
  have h₁ := hi.bdd_mul hf.aestronglyMeasurable (.of_forall hb)
  have h₂ := hi₂.bdd_mul hf.aestronglyMeasurable (.of_forall hb)
  have h₃ := hi.bdd_mul hm (.of_forall hc)
  have h₄ : Integrable (fun x => f x * ‖u‖ ^ 2) G :=
    (integrable_const _).bdd_mul hf.aestronglyMeasurable (.of_forall hb)
  have hp (x : E) : HasLineDerivAt ℝ (fun y => f y * ⟪u, y⟫)
      (f' x * ⟪u, x⟫ + f x * ‖u‖ ^ 2) x u := by
    have hl : HasDerivAt (fun t : ℝ => ⟪u, x + t • u⟫) (‖u‖ ^ 2) 0 := by
      simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (‖u‖ ^ 2)).const_add ⟪u, x⟫
    have h : HasDerivAt (fun t : ℝ => f (x + t • u)) (f' x) 0 := hd x
    simpa only [HasLineDerivAt, zero_smul, add_zero] using! h.mul hl
  have hin : Integrable (fun x => f x * ⟪u, x⟫ * ⟪u, x⟫) G := by
    simpa only [sq, mul_assoc] using h₂
  have ht := integral_mul_inner_stdGaussian hp h₁ (h₃.add h₄) hin
  simp only [mul_assoc, ← sq] at ht
  simp_rw [mul_sub]
  rw [integral_sub h₂ h₄]
  rw [integral_add h₃ h₄] at ht
  exact sub_eq_of_eq_add ht

private theorem centered_sq_shift {f : E → ℝ} {s B M : ℝ} {a b : E}
    (hf : Differentiable ℝ f) (hb : ∀ z, ‖f z‖ ≤ B)
    (hl : ∀ z, ‖fderiv ℝ f (z + a) - fderiv ℝ f (z + b)‖ ≤ M) (u : E) :
    |∫ x, (f (s • x + a) - f (s • x + b)) * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E| ≤
      M * |s| * ‖u‖ ^ 2 * √(2 / π) := by
  let D := fderiv ℝ f
  let g (x : E) := f (s • x + a) - f (s • x + b)
  let g' (x : E) := (D (s • x + a) - D (s • x + b)) (s • u)
  have hd (x y : E) : HasDerivAt (fun t : ℝ => f (s • (x + t • u) + y))
      (D (s • x + y) (s • u)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => s • (x + t • u) + y) (s • u) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x).const_smul s).add_const y
    simpa [D, Function.comp_def] using!
      (hf (s • (x + (0 : ℝ) • u) + y)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hg (x) : HasLineDerivAt ℝ g (g' x) x u := (hd x a).sub (hd x b)
  have hc : Continuous g := by unfold g; have := hf.continuous; fun_prop
  have hbound (x) : ‖g x‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  have ht (x) : ‖g' x‖ ≤ M * (|s| * ‖u‖) := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hl _) (norm_nonneg _))
  rw [centered_sq_stein hc hbound hg ht, ← Real.norm_eq_abs]
  have hi : Integrable (fun x => |⟪u, x⟫|) (stdGaussian E) :=
    (IsGaussian.integrable_id.const_inner u).abs
  refine (norm_integral_le_of_norm_le (hi.const_mul (M * (|s| * ‖u‖))) ?_).trans_eq ?_
  · filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs (⟪u, x⟫)]
    exact mul_le_mul_of_nonneg_right (ht x) (abs_nonneg _)
  · rw [integral_const_mul, integral_abs_inner_stdGaussian]
    ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {μ : Measure E} [IsFiniteMeasure μ] {A : F →L[ℝ] E} {K : Set E} {r t ε δ : ℝ}

/-- **Small-noise estimate for a centered quadratic Gaussian weight**. The inner
average is taken against a measure within `δ` of a linear image of the standard
Gaussian on convex sets. The bound is linear in both the shift distance and
the absolute noise scale, including when either is zero. -/
theorem abs_integral_convexCutoff_sub_mul_centered_sq_le (hr : 0 < r)
    (hl : ∀ z, ∃ y, A y = z ∧ r * ‖y‖ ≤ ‖z‖)
    (h : ∀ U : Set E, Convex ℝ U → MeasurableSet U →
      |μ.real U - ((stdGaussian F).map A).real U| ≤ δ)
    (hK : Convex ℝ K) (hε : 0 ≤ ε) (ht : t ≠ 0) (a b u : E) (s : ℝ) :
    let f := fun z => ∫ y, convexCutoff ε K (t • y + z) ∂μ
    |∫ x, (f (s • x + a) - f (s • x + b)) * (⟪u, x⟫ ^ 2 - ‖u‖ ^ 2) ∂stdGaussian E| ≤
      32 / ε ^ 2 * ‖a - b‖ * (7 * √(√(finrank ℝ F)) * (ε / (r * |t|)) + 2 * δ) *
        |s| * ‖u‖ ^ 2 * √(2 / π) := by
  intro f
  have hy : AEStronglyMeasurable (fun y : E => t • y) μ := by fun_prop
  have hf : Differentiable ℝ f := fun z =>
    (hasFDerivAt_integral_convexCutoff hK hy ε z).differentiableAt
  have hb (z : E) : ‖f z‖ ≤ 1 * μ.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with y
    have hm := convexCutoff_mem_Icc ε K (t • y + z)
    exact (Real.norm_of_nonneg hm.1).trans_le hm.2
  refine centered_sq_shift hf hb (fun z => ?_) u
  simpa only [f, add_sub_add_left_eq_sub] using
    norm_fderiv_integral_convexCutoff_sub_le hr hl h hK hε ht (z + a) (z + b)

-- A nonzero comparison error and nonzero noise on the line. Even with a
-- unit translation and a unit direction the resulting bound is below one.
private example {K : Set ℝ} (hK : Convex ℝ K) :
    let μ := (99 / 100 : NNReal) • stdGaussian ℝ
    let f := fun z : ℝ => ∫ y, convexCutoff (1 / 100) K (y + z) ∂μ
    |∫ x, (f (x / 100000 + 1) - f (x / 100000)) * (x ^ 2 - 1) ∂stdGaussian ℝ| ≤
      36 / 125 := by
  intro μ f
  have hgap (U : Set ℝ) (_ : Convex ℝ U) (_ : MeasurableSet U) :
      |μ.real U - ((stdGaussian ℝ).map (ContinuousLinearMap.id ℝ ℝ)).real U| ≤ 1 / 100 := by
    change |μ.real U - ((stdGaussian ℝ).map id).real U| ≤ _
    rw [Measure.map_id, measureReal_nnreal_smul_apply, abs_le]
    norm_num
    constructor <;> linarith [measureReal_le_one (μ := stdGaussian ℝ) (s := U),
      measureReal_nonneg (μ := stdGaussian ℝ) (s := U)]
  have hb := abs_integral_convexCutoff_sub_mul_centered_sq_le
    (r := 1) zero_lt_one (fun z => ⟨z, rfl, by simp⟩) hgap hK
    (by norm_num : (0 : ℝ) ≤ 1 / 100) (t := 1) one_ne_zero 1 0 1 (1 / 100000)
  have hs : √(2 / π) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one pi_pos).mpr two_le_pi)
  have he (x : ℝ) : (1 / 100000 : ℝ) • x = x / 100000 := by rw [smul_eq_mul]; ring
  simp only [one_smul, he, add_zero, Real.inner_apply, mul_one, one_mul, norm_one,
    sub_zero, one_pow, Module.finrank_self, Nat.cast_one, Real.sqrt_one] at hb
  refine hb.trans ?_
  norm_num at hs ⊢
  linarith

end Cslib.ForMathlib.ProbabilityTheory
