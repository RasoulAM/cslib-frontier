/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Keith Ball's Sharp $L^p$ Sinc Integral Inequality

This module proves Keith Ball's sharp $L^p$ sinc integral inequality [Ball1986] (Proc. Amer. Math.
Soc. 97(3):465–473; exact lemma/page locator unverified against the journal PDF):
$$\forall p \ge 2,\qquad \frac{1}{\pi} \int_{-\infty}^{\infty} |\operatorname{sinc} t|^p\,dt
  \le \sqrt{\frac{2}{p}},$$
using Mathlib's `Real.sinc t = Real.sin t / t` (so `Real.sinc 0 = 1`). Equality holds at `p = 2`,
witnessed by `integral_sinc_sq`.

## Main results

- `integrable_abs_sinc_rpow`: `|Real.sinc t| ^ p` is integrable on `ℝ` for every `p > 1`.
- `integral_sinc_sq`: exact `p = 2` Plancherel identity
  `(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1` via tent-function Fourier inversion,
  witnessing tightness of `ball_sinc_integral_le` at `p = 2`.
- `ball_sinc_integral_three_le_exp`: sharp `p = 3` exponential bound
  `(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`, used as the
  `p = 3` endpoint for Hölder interpolation on `2 < p < 3`.
- `ball_sinc_integral_le`: full Keith Ball sharp inequality [Ball1986] for all `p ≥ 2`, bridging
  `2 < p < 3` by Hölder interpolation between `p = 2` and `p = 3`.
- `integral_abs_sinc_mul_rpow_le`: scaled inequality for `t ↦ |Real.sinc (c * t)| ^ p`.

## References

- [K. Ball, *Cube slicing in $\mathbb{R}^n$*][Ball1986]
-/

set_option autoImplicit false

namespace Cslib.Probability.AntiConcentration.BallSincIntegral

open MeasureTheory Set Filter Topology

/-- Tent function `x ↦ max (1 - |x|) 0` viewed in `ℂ`, whose Fourier transform is
`t ↦ (Real.sinc (Real.pi * t)) ^ 2`. -/
private noncomputable def tentComplex (x : ℝ) : ℂ :=
  ((max (1 - |x|) 0 : ℝ) : ℂ)

/-! ### Part 1: Integrability, Evenness, Gaussian Normalization, and `p = 2` Plancherel -/

/-- Pointwise inverse-modulus bound `|Real.sinc t| ≤ |t|⁻¹` for `t ≠ 0`. -/
private theorem abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) : |Real.sinc t| ≤ |t|⁻¹ := by
  rw [Real.sinc_of_ne_zero ht, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg t)) (Real.abs_sin_le_one t)

/-- Continuity of `t ↦ |Real.sinc t| ^ p` for `0 < p`. -/
private theorem continuous_abs_sinc_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ => |Real.sinc t| ^ p) :=
  (Real.continuous_sinc.abs).rpow_const fun _ => Or.inr hp.le

/-- Integrability of `|Real.sinc t| ^ p` on `Set.Ioi (0 : ℝ)` for `p > 1`. -/
private theorem integrableOn_abs_sinc_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi (0 : ℝ)) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ((continuous_abs_sinc_rpow hp0).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union
    ((integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) zero_lt_one).mono'
      (continuous_abs_sinc_rpow hp0).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
  exact Real.rpow_le_rpow (abs_nonneg _)
    ((abs_sinc_le_inv_abs ht0.ne').trans_eq (by rw [abs_of_pos ht0])) hp0.le

/-- Integrability of `|Real.sinc t| ^ p` on `ℝ` for every `p > 1`. -/
public theorem integrable_abs_sinc_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => |Real.sinc t| ^ p) volume := by
  have hpos := integrableOn_abs_sinc_rpow_Ioi hp
  have hneg : IntegrableOn (fun t : ℝ => |Real.sinc t| ^ p) (Set.Iio (0 : ℝ)) volume := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 from Set.ext fun _ => neg_pos] at h
    exact h.congr_fun (fun _ _ => by simp only [Function.comp_apply, Real.sinc_neg])
      measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact (hneg.congr_set_ae Iio_ae_eq_Iic.symm).union hpos

/-- Evenness folding and splitting at `π`:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p` splits into `(0, π]` and `(π, ∞)`. -/
private theorem integral_abs_sinc_rpow_split_pi {p : ℝ} (hp : 1 < p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p =
      ((2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p) +
      ((2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p) := by
  have hneg : ∫ t in Set.Iio (0 : ℝ), |Real.sinc t| ^ p =
      ∫ t in Set.Ioi (0 : ℝ), |Real.sinc t| ^ p := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => |Real.sinc t| ^ p) (Set.Ioi 0)
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 from Set.ext fun _ => neg_pos] at h
    simpa only [Real.sinc_neg] using h
  have hint := integrableOn_abs_sinc_rpow_Ioi hp
  rw [← integral_add_compl measurableSet_Ioi (integrable_abs_sinc_rpow hp), Set.compl_Ioi,
    integral_Iic_eq_integral_Iio, hneg, ← two_mul,
    ← Set.Ioc_union_Ioi_eq_Ioi Real.pi_pos.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi Real.pi_pos.le))]
  ring

/-- Integrability of `(Real.sinc t) ^ 2` on `ℝ`. -/
private theorem integrable_sinc_sq : Integrable (fun t : ℝ => (Real.sinc t) ^ 2) volume :=
  (integrable_abs_sinc_rpow (p := 2) one_lt_two).congr (Filter.Eventually.of_forall fun _ => by
    simp only [Real.rpow_two, sq_abs])

@[local fun_prop]
private theorem continuous_tentComplex : Continuous tentComplex := by
  unfold tentComplex
  fun_prop

private theorem integrable_tentComplex : Integrable tentComplex volume :=
  continuous_tentComplex.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx => abs_le.mp <| not_lt.mp fun h =>
        hx (by simp only [tentComplex, max_eq_right (sub_nonpos.mpr h.le), Complex.ofReal_zero]))

private theorem fourier_tentComplex (t : ℝ) :
    FourierTransform.fourier tentComplex t = ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (-1 : ℝ) 1 →
      Real.fourierChar (-inner ℝ x t) • tentComplex x = 0 := fun x hx => by
    have habs : 1 ≤ |x| := not_lt.mp fun h => hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
    simp only [tentComplex, max_eq_right (sub_nonpos.mpr habs), Complex.ofReal_zero, smul_zero]
  have hcont : Continuous (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x) := by
    simp_rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    fun_prop
  have hcont_neg :
      Continuous (fun x : ℝ => Real.fourierChar (-inner ℝ (-x) t) • tentComplex (-x)) :=
    hcont.comp continuous_neg
  have hneg_int := intervalIntegral.integral_comp_neg
    (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • tentComplex x) (a := (0 : ℝ)) (b := 1)
  rw [neg_zero] at hneg_int
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1),
    ← hneg_int,
    ← intervalIntegral.integral_add (hcont_neg.intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1),
    intervalIntegral.integral_congr (g := fun x : ℝ =>
      (((2 * ((1 - x) * Real.cos (2 * Real.pi * t * x)) : ℝ) : ℂ))) fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hmax : max (1 - |x|) 0 = 1 - x := by
        rw [abs_of_nonneg hx.1, max_eq_left (sub_nonneg.mpr hx.2)]
      have hθ : 2 * Real.pi * (t * x) = 2 * Real.pi * t * x := by ring
      simp only [tentComplex, abs_neg, hmax, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, mul_neg, neg_neg, hθ, Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  congr 1
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_id' : Continuous fun x : ℝ => x).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id]
    norm_num
  · set ω : ℝ := 2 * Real.pi * t
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => (1 - y) * Real.sin (ω * y) / ω - Real.cos (ω * y) / ω ^ 2)
          ((1 - x) * Real.cos (ω * x)) x := fun x _ => by
      have h2 : HasDerivAt (fun y : ℝ => ω * y) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
      refine (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul
        ((Real.hasDerivAt_sin (ω * x)).comp x h2)).div_const ω).sub
        (((Real.hasDerivAt_cos (ω * x)).comp x h2).div_const (ω ^ 2))).congr_deriv ?_
      simp only [Function.comp_apply, Pi.sub_apply, id_eq]
      field_simp [hω]
      ring
    rw [show (fun x : ℝ => (1 - x) * Real.cos (2 * Real.pi * t * x)) =
        fun x => (1 - x) * Real.cos (ω * x) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous _).intervalIntegrable 0 1),
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
    have hcos : 1 - Real.cos ω = 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show ω = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linear_combination -Real.sin_sq_add_cos_sq (Real.pi * t)
    simp only [sub_self, zero_mul, zero_div, zero_sub, sub_zero, mul_one, mul_zero,
      Real.sin_zero, Real.cos_zero]
    rw [show 2 * (-(Real.cos ω / ω ^ 2) - -(1 / ω ^ 2)) = 2 * (1 - Real.cos ω) / ω ^ 2 by ring,
      hcos, show ω = 2 * (Real.pi * t) by ring]
    field_simp [Real.pi_ne_zero, ht]

/-- Exact `p = 2` Plancherel identity for `Real.sinc`:
`(1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1`. -/
public theorem integral_sinc_sq : (1 / Real.pi) * ∫ t : ℝ, (Real.sinc t) ^ 2 = 1 := by
  have hf_eq : FourierTransform.fourier tentComplex =
      fun t : ℝ => ((Real.sinc (Real.pi * t) ^ 2 : ℝ) : ℂ) := funext fourier_tentComplex
  have hf_int_real : Integrable (fun t : ℝ => Real.sinc (Real.pi * t) ^ 2) volume :=
    integrable_sinc_sq.comp_mul_left' Real.pi_ne_zero
  have h0 := congrFun (Continuous.fourierInv_fourier_eq continuous_tentComplex
    integrable_tentComplex (hf_eq ▸ Complex.ofRealCLM.integrable_comp hf_int_real)) (0 : ℝ)
  rw [Real.fourierInv_eq, hf_eq] at h0
  simp only [inner_zero_right, Circle.smul_def, Real.fourierChar_apply, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, one_mul,
    tentComplex, abs_zero, sub_zero, max_eq_left zero_le_one, Complex.ofReal_one] at h0
  rw [show ∫ v : ℝ, ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) =
      ((∫ v : ℝ, Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) from
    Complex.ofRealCLM.integral_comp_comm hf_int_real] at h0
  have hscale := Measure.integral_comp_mul_left (fun t : ℝ => Real.sinc t ^ 2) Real.pi
  rw [Complex.ofReal_injective h0, smul_eq_mul, abs_inv, abs_of_pos Real.pi_pos,
    ← one_div] at hscale
  exact hscale.symm

/-! ### Part 2: Elementary Sharp Bound for `p ≥ 3` -/

private theorem nonpos_of_deriv_nonpos_Icc {b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f (Set.Icc 0 b)) (h0 : f 0 ≤ 0)
    (h' : ∀ x ∈ Set.Ioo (0 : ℝ) b, f' x ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 b) : f x ≤ 0 :=
  (antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hcont
    (fun t ht => (hf t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hf t ht).deriv]
      exact h' t ht)
    ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans h0

private theorem nonpos_of_forall_deriv_nonpos {b : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : f 0 ≤ 0)
    (h' : ∀ x ∈ Set.Ioo (0 : ℝ) b, f' x ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 b) : f x ≤ 0 :=
  nonpos_of_deriv_nonpos_Icc (fun t _ => hf t) (fun t _ => (hf t).continuousAt.continuousWithinAt)
    h0 h' hx

private theorem auxR_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    7 * t * Real.cos t - (7 + t ^ 2) * Real.sin t ≤ 0 := by
  by_cases hhalf : t ≤ Real.pi / 2
  · exact nonpos_of_forall_deriv_nonpos (f' := fun x => -x * (x * Real.cos x + 9 * Real.sin x))
      (fun x => ((((hasDerivAt_id x).const_mul (7 : ℝ)).mul (Real.hasDerivAt_cos x)).sub
        (((hasDerivAt_const x (7 : ℝ)).add (hasDerivAt_pow 2 x)).mul
          (Real.hasDerivAt_sin x))).congr_deriv (by
            simp only [Pi.add_apply, id_eq]
            ring))
      (by norm_num [Real.sin_zero]) (fun x ⟨hx0, hxpi2⟩ =>
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0.le) (add_nonneg
          (mul_nonneg hx0.le (Real.cos_nonneg_of_mem_Icc
            ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hx0.le, hxpi2.le⟩))
          (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le
            (hxpi2.le.trans (half_le_self Real.pi_pos.le))))))
      ⟨ht0, hhalf⟩
  · push Not at hhalf
    have hcos : Real.cos t ≤ 0 := by
      rw [show t = (t - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hhalf.le)
        (sub_le_iff_le_add.mpr (htpi.trans (le_add_of_nonneg_right (half_pos Real.pi_pos).le))))
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht0) hcos).trans
      (mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi)))

private theorem auxQ_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    (15 * t + t ^ 3) * Real.cos t + (-15 + 4 * t ^ 2) * Real.sin t ≤ 0 :=
  nonpos_of_forall_deriv_nonpos
    (f' := fun x => x * (7 * x * Real.cos x - (7 + x ^ 2) * Real.sin x))
    (fun x => (((((hasDerivAt_id x).const_mul (15 : ℝ)).add (hasDerivAt_pow 3 x)).mul
      (Real.hasDerivAt_cos x)).add
      (((hasDerivAt_const x (-15 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul 4)).mul
        (Real.hasDerivAt_sin x))).congr_deriv (by
          simp only [Pi.add_apply, id_eq]
          ring))
    (by norm_num [Real.sin_zero])
    (fun x ⟨hx0, hxpi⟩ => mul_nonpos_of_nonneg_of_nonpos hx0.le (auxR_nonpos hx0.le hxpi.le))
    ⟨ht0, htpi⟩

private theorem auxP_nonpos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    t * Real.cos t + (-1 + t ^ 2 / 3 + t ^ 4 / 45) * Real.sin t ≤ 0 :=
  nonpos_of_forall_deriv_nonpos
    (f' := fun x => (x / 45) * ((15 * x + x ^ 3) * Real.cos x + (-15 + 4 * x ^ 2) * Real.sin x))
    (fun x => (((hasDerivAt_id x).mul (Real.hasDerivAt_cos x)).add
      (((((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 3)).add
        ((hasDerivAt_pow 4 x).div_const 45))).mul (Real.hasDerivAt_sin x))).congr_deriv (by
          simp only [Pi.add_apply, id_eq]
          ring))
    (by norm_num [Real.sin_zero])
    (fun x ⟨hx0, hxpi⟩ =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hx0.le (by norm_num))
        (auxQ_nonpos hx0.le hxpi.le))
    ⟨ht0, htpi⟩

/-- Elementary sharp bound on `[0, π]`:
`Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)`. -/
private theorem sinc_le_exp_neg_sq_div_six_sub_pow_four (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sinc t ≤ Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180) := by
  set H : ℝ → ℝ := fun x => Real.sinc x * Real.exp (x ^ 2 / 6 + x ^ 4 / 180) - 1
  have hH : H t ≤ 0 := nonpos_of_deriv_nonpos_Icc
    (f' := fun x => Real.exp (x ^ 2 / 6 + x ^ 4 / 180) / x ^ 2 *
      (x * Real.cos x + (-1 + x ^ 2 / 3 + x ^ 4 / 45) * Real.sin x))
    (fun x ⟨hx0_lt, _⟩ => by
      have hx0 : x ≠ 0 := hx0_lt.ne'
      have hsinc : HasDerivAt Real.sinc ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
        (((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0).congr_of_eventuallyEq
          ((eventually_ne_nhds hx0).mono fun _ => Real.sinc_of_ne_zero)).congr_deriv (by
            simp only [id_eq]
            ring)
      refine ((hsinc.mul ((Real.hasDerivAt_exp _).comp x
        (((hasDerivAt_pow 2 x).div_const 6).add ((hasDerivAt_pow 4 x).div_const 180)))).sub_const
        1).congr_deriv ?_
      rw [Real.sinc_of_ne_zero hx0]
      simp only [Function.comp_apply, Pi.add_apply]
      field_simp [hx0]
      ring)
    (by fun_prop : Continuous H).continuousOn
    (by simp only [H, Real.sinc_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, Real.exp_zero, mul_one, sub_self, le_rfl])
    (fun x ⟨hx0, hxpi⟩ =>
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (sq_nonneg x))
        (auxP_nonpos hx0.le hxpi.le))
    ht
  rw [show -(t ^ 2) / 6 - t ^ 4 / 180 = -(t ^ 2 / 6 + t ^ 4 / 180) by ring, Real.exp_neg, ← one_div,
    le_div_iff₀ (Real.exp_pos _)]
  exact sub_nonpos.mp hH

/-- Elementary tail bound on `(a, ∞)` for `a > 0` and `p > 1`. -/
private theorem integral_Ioi_abs_sinc_rpow_le {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    ∫ t in Set.Ioi a, |Real.sinc t| ^ p ≤ a ^ (1 - p) / (p - 1) := by
  refine (setIntegral_mono_on
    ((integrableOn_abs_sinc_rpow_Ioi hp).mono_set (Set.Ioi_subset_Ioi ha.le))
    (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hp) ha) measurableSet_Ioi fun t ht => ?_).trans_eq ?_
  · have ht0 : 0 < t := ha.trans ht
    rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sinc_le_inv_abs ht0.ne').trans_eq (by rw [abs_of_pos ht0])) (zero_lt_one.trans hp).le
  · rw [integral_Ioi_rpow_of_lt (neg_lt_neg hp) ha, show -p + 1 = 1 - p by ring, neg_div,
      ← div_neg, neg_sub]

/-- Elementary tail bound for `p > 1`:
`(2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤ 2 / ((p - 1) * Real.pi ^ p)`. -/
private theorem sinc_tail_integral_le {p : ℝ} (hp : 1 < p) :
    (2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p ≤
      2 / ((p - 1) * Real.pi ^ p) :=
  (mul_le_mul_of_nonneg_left (integral_Ioi_abs_sinc_rpow_le Real.pi_pos hp)
    (by positivity)).trans_eq (by
      rw [Real.rpow_sub Real.pi_pos, Real.rpow_one, div_div, mul_comm (Real.pi ^ p),
        div_mul_div_cancel₀ Real.pi_pos.ne'])

private theorem integrableOn_pow_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
  (integrableOn_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))).congr_fun
    (fun _ _ => by simp only [Real.rpow_natCast]) measurableSet_Ioi

private theorem integral_Ioi_pow_add_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (n + 2) * Real.exp (-b * x ^ 2) =
      ((n + 1 : ℝ) / (2 * b)) * ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x ^ 2) := by
  set F : ℝ → ℝ := fun x => -(1 / (2 * b)) * x ^ (n + 1) * Real.exp (-b * x ^ 2)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlim := ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n + 1 : ℝ)).trans_tendsto
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
        fun x => by simp only [Function.comp_apply, id_eq, neg_mul])).const_mul (-(1 / (2 * b)))
    rw [mul_zero] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ => ?_)
    rw [show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_one],
      Real.rpow_natCast, ← mul_assoc]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun x => x ^ (n + 2) * Real.exp (-b * x ^ 2) -
      ((n + 1 : ℝ) / (2 * b)) * (x ^ n * Real.exp (-b * x ^ 2)))
    (by fun_prop : Continuous F).continuousWithinAt
    (fun x _ => by
      have h1 := (hasDerivAt_pow (n + 1) x).const_mul (-(1 / (2 * b)))
      have h2 := (Real.hasDerivAt_exp (-b * x ^ 2)).comp x ((hasDerivAt_pow 2 x).const_mul (-b))
      refine (h1.mul h2).congr_deriv ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hb.ne']
      ring)
    ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2)).sub
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul ((n + 1 : ℝ) / (2 * b)))) htend
  rw [show F 0 = 0 by simp only [F, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_mul], sub_zero,
    integral_sub (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb (n + 2))
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb n).const_mul _), integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

private theorem ball_p_ge_three_algebra {p : ℝ} (hp : 3 ≤ p) :
    Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) +
      Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 0 < p - 1 := sub_pos.mpr (lt_of_lt_of_le (by norm_num) hp)
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hsq3pi : Real.sqrt (3 / Real.pi) ≤ 978 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ Real.pi_pos).mpr (by linarith)⟩
  have hpoly_nn : 0 ≤ 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) :=
    add_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))) (by positivity)
  have htail {k : ℕ} {c r u : ℝ} (hk : (k : ℝ) ≤ p) (hc : 0 < c) (hpk : c ≤ Real.pi ^ k)
      (hr : Real.sqrt (2 * p) / (p - 1) ≤ r) (hu : r ≤ u * c) :
      Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p) ≤ u := by
    have hpip : c ≤ Real.pi ^ p := hpk.trans (Real.rpow_natCast Real.pi k ▸
      Real.rpow_le_rpow_of_exponent_le (by linarith) hk)
    rw [div_mul_eq_div_div, div_le_iff₀ (hc.trans_le hpip)]
    exact hr.trans (hu.trans (mul_le_mul_of_nonneg_left hpip
      (nonneg_of_mul_nonneg_left (le_trans (by positivity) (hr.trans hu)) hc)))
  by_cases hp4 : p ≤ 4
  · have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 469 / 480 := by
      have h1 : 3 / (20 * (4 : ℝ)) ≤ 3 / (20 * p) := by gcongr
      have h2 : 21 / (160 * p ^ 2) ≤ 21 / (160 * (3 : ℝ) ^ 2) := by gcongr
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 5 / 4 := by
      rw [div_le_iff₀ hp1, Real.sqrt_le_iff]
      refine ⟨mul_nonneg (by norm_num) hp1.le, ?_⟩
      linarith [show (5 / 4 * (p - 1)) ^ 2 - 2 * p = ((p - 3) * (25 * p - 7) + 4) / 16 by ring,
        mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 25 * p - 7 by linarith)]
    exact (add_le_add (mul_le_mul hsq3pi hpoly hpoly_nn (by norm_num))
      (htail (k := 3) (c := 309 / 10) (u := 41 / 1000) (by norm_num [hp]) (by norm_num)
        ((by norm_num : (309 / 10 : ℝ) ≤ (314 / 100) ^ 3).trans (by gcongr)) hrat
        (by norm_num))).trans (by norm_num)
  · push Not at hp4
    have hpoly : 1 - 3 / (20 * p) + 21 / (160 * p ^ 2) ≤ 1 := by
      have h : 21 / (160 * p ^ 2) ≤ 3 / (20 * p) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show 3 * (160 * p ^ 2) - 21 * (20 * p) = 20 * p * (24 * p - 21) by ring,
          mul_nonneg (show 0 ≤ 20 * p by positivity) (show 0 ≤ 24 * p - 21 by linarith)]
      linarith
    have hrat : Real.sqrt (2 * p) / (p - 1) ≤ 1 := by
      rw [div_le_one hp1, Real.sqrt_le_iff]
      refine ⟨hp1.le, ?_⟩
      linarith [show (p - 1) ^ 2 - 2 * p = (p - 4) * p + 1 by ring,
        mul_nonneg (sub_nonneg.mpr hp4.le) hp0.le]
    exact (add_le_add (mul_le_mul hsq3pi hpoly hpoly_nn (by norm_num))
      (htail (k := 4) (c := 97) (u := 2 / 100) (by norm_num [hp4.le]) (by norm_num)
        ((by norm_num : (97 : ℝ) ≤ (314 / 100) ^ 4).trans (by gcongr)) hrat
        (by norm_num))).trans (by norm_num)

/-- Elementary proof of Keith Ball's inequality for all `p ≥ 3`:
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`. -/
private theorem ball_sinc_integral_le_of_three_le {p : ℝ} (hp : 3 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rw [integral_abs_sinc_rpow_split_pi hp1]
  set b : ℝ := p / 6
  have hb : 0 < b := by positivity
  set g : ℝ → ℝ := fun t =>
    Real.exp (-b * t ^ 2) - (p / 180) * (t ^ 4 * Real.exp (-b * t ^ 2)) +
      (p ^ 2 / 64800) * (t ^ 8 * Real.exp (-b * t ^ 2))
  have h0int := (integrable_exp_neg_mul_sq hb).integrableOn (s := Set.Ioi (0 : ℝ))
  have h4int := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 4).const_mul (p / 180)
  have h8int := (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hb 8).const_mul (p ^ 2 / 64800)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := (h0int.sub h4int).add h8int
  have hg_eq (t : ℝ) : g t = Real.exp (-b * t ^ 2) *
      (1 - p * t ^ 4 / 180 + (p * t ^ 4 / 180) ^ 2 / 2) := by
    simp only [g]
    ring
  have hmain_le : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p ≤
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine (setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi hp1).mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ⟨ht0, htpi⟩ => ?_).trans
      (setIntegral_mono_set hg_int (Eventually.of_forall fun t => by
        rw [hg_eq, show 1 - p * t ^ 4 / 180 + (p * t ^ 4 / 180) ^ 2 / 2 =
          (p * t ^ 4 / 180 - 1) ^ 2 / 2 + 1 / 2 by ring]
        positivity) (Eventually.of_forall Set.Ioc_subset_Ioi_self))
    have hsn : 0 ≤ Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
    rw [abs_of_nonneg hsn, hg_eq]
    calc (Real.sinc t) ^ p ≤ (Real.exp (-(t ^ 2) / 6 - (t ^ 4) / 180)) ^ p :=
          Real.rpow_le_rpow hsn (sinc_le_exp_neg_sq_div_six_sub_pow_four t ⟨ht0.le, htpi⟩) hp0.le
      _ = Real.exp (-b * t ^ 2) * Real.exp (-(p * t ^ 4 / 180)) := by
          rw [← Real.exp_mul, ← Real.exp_add]
          congr 1
          simp only [b]
          ring
      _ ≤ Real.exp (-b * t ^ 2) * (1 - p * t ^ 4 / 180 + (p * t ^ 4 / 180) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_neg_le_one_sub_add_sq_div_two (by positivity))
            (Real.exp_pos _).le
  have hsqrt : (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
      Real.sqrt (2 / p) * Real.sqrt (3 / Real.pi) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp only [b]
      field_simp [hp0.ne', Real.pi_pos.ne']
      norm_num)
  have hGint : ∫ t in Set.Ioi (0 : ℝ), g t =
      (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) * (Real.sqrt (Real.pi / b) / 2) := by
    simp only [g]
    rw [integral_add (show Integrable (fun t => Real.exp (-b * t ^ 2) -
          p / 180 * (t ^ 4 * Real.exp (-b * t ^ 2))) _ from h0int.sub h4int) h8int,
      integral_sub h0int h4int, integral_const_mul, integral_const_mul,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 6,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 4,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 2,
      integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb 0,
      show (fun t : ℝ => t ^ 0 * Real.exp (-b * t ^ 2)) = fun t => Real.exp (-b * t ^ 2) from
        funext fun _ => one_mul _, integral_gaussian_Ioi b]
    simp only [Nat.cast_ofNat, b]
    field_simp [hp0.ne']
    ring
  have h2 : Real.sqrt (2 / p) * Real.sqrt (2 * p) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / p) * (2 * p) = 2 ^ 2 by
      rw [div_mul_eq_mul_div, mul_comm 2 p, mul_div_assoc, mul_div_cancel_left₀ _ hp0.ne']
      norm_num, Real.sqrt_sq zero_le_two]
  calc ((2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ p) +
        ((2 / Real.pi) * ∫ t in Set.Ioi Real.pi, |Real.sinc t| ^ p)
      ≤ ((2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g t) + 2 / ((p - 1) * Real.pi ^ p) :=
        add_le_add (mul_le_mul_of_nonneg_left hmain_le (by positivity)) (sinc_tail_integral_le hp1)
    _ = Real.sqrt (2 / p) * (Real.sqrt (3 / Real.pi) * (1 - 3 / (20 * p) + 21 / (160 * p ^ 2)) +
          Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p)) := by
        rw [hGint, mul_left_comm, hsqrt, show 2 / ((p - 1) * Real.pi ^ p) =
            Real.sqrt (2 / p) * (Real.sqrt (2 * p) / ((p - 1) * Real.pi ^ p)) by
          rw [← mul_div_assoc, h2]]
        ring
    _ ≤ Real.sqrt (2 / p) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (ball_p_ge_three_algebra hp)

/-! ### Part 3: Full Sharp Keith Ball (1986) Inequality for All `p ≥ 2` -/

/-- Cusa–Huygens inequality on `[0, π]`: `Real.sin u ≤ u * (2 + Real.cos u) / 3`. -/
private theorem sin_le_cusa_huygens {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin u ≤ u * (2 + Real.cos u) / 3 := by
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, x * Real.cos x - Real.sin x ≤ 0 := fun x hx =>
    nonpos_of_forall_deriv_nonpos (f' := fun y => -y * Real.sin y) (fun y =>
      (((hasDerivAt_id y).mul (Real.hasDerivAt_cos y)).sub (Real.hasDerivAt_sin y)).congr_deriv (by
        simp only [id_eq]
        ring))
      (by norm_num [Real.sin_zero]) (fun y hy => mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hy.1.le) (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2.le)) hx
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, 2 * Real.cos x + x * Real.sin x - 2 ≤ 0 :=
    fun x hx => nonpos_of_forall_deriv_nonpos (f' := fun y => y * Real.cos y - Real.sin y) (fun y =>
      ((((Real.hasDerivAt_cos y).const_mul 2).add
        ((hasDerivAt_id y).mul (Real.hasDerivAt_sin y))).sub_const 2).congr_deriv (by
          simp only [id_eq]
          ring))
      (by norm_num [Real.cos_zero]) (fun y hy => hd2 y ⟨hy.1.le, hy.2.le⟩) hx
  have h := nonpos_of_forall_deriv_nonpos (f' := fun y => 2 * Real.cos y + y * Real.sin y - 2)
    (fun y => (((Real.hasDerivAt_sin y).const_mul 3).sub
      ((hasDerivAt_id y).mul ((hasDerivAt_const y 2).add (Real.hasDerivAt_cos y)))).congr_deriv (by
        simp only [Pi.add_apply, id_eq]
        ring))
    (by norm_num [Real.sin_zero]) (fun y hy => hd1 y ⟨hy.1.le, hy.2.le⟩) hu
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, id_eq] at h
  linarith

private theorem integral_Ioc_zero_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      77 / 216 + 512 / (405 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set dom : ℝ → ℝ := fun t => (Real.cos (t / 2) * (2 + Real.cos (t / 2)) / 3) ^ 3
  have hcont_dom : Continuous dom := by
    unfold dom
    fun_prop
  have hmono : ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ) ≤
      ∫ t in Set.Ioc (0 : ℝ) Real.pi, dom t := by
    refine setIntegral_mono_on
      ((integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set Set.Ioc_subset_Ioi_self)
      (hcont_dom.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t ⟨ht0, htpi⟩ => ?_
    have hsn : 0 ≤ Real.sinc t := by
      rw [Real.sinc_of_ne_zero ht0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htpi) ht0.le
    have ht2 : t / 2 ≤ Real.pi / 2 := div_le_div_of_nonneg_right htpi zero_le_two
    have hcos_nn : 0 ≤ Real.cos (t / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (half_pos hpi).le).trans (half_pos ht0).le, ht2⟩
    rw [abs_of_nonneg hsn, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine pow_le_pow_left₀ hsn ?_ 3
    rw [Real.sinc_of_ne_zero ht0.ne', div_le_iff₀ ht0,
      show Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) by
        rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]]
    linarith [mul_le_mul_of_nonneg_left
      (sin_le_cusa_huygens ⟨(half_pos ht0).le, ht2.trans (half_le_self hpi.le)⟩)
      (mul_nonneg zero_le_two hcos_nn)]
  set G : ℝ → ℝ := fun u =>
    (77 / 16) * u + Real.sin u * (128 / 15 + (77 / 16) * Real.cos u +
      (64 / 15) * Real.cos u ^ 2 + (77 / 24) * Real.cos u ^ 3 +
      (6 / 5) * Real.cos u ^ 4 + (1 / 6) * Real.cos u ^ 5)
  have hG (u : ℝ) : HasDerivAt G ((Real.cos u * (2 + Real.cos u)) ^ 3) u := by
    have hc := Real.hasDerivAt_cos u
    refine (((hasDerivAt_id u).const_mul (77 / 16 : ℝ)).add ((Real.hasDerivAt_sin u).mul
      ((((((hasDerivAt_const u (128 / 15 : ℝ)).add (hc.const_mul (77 / 16))).add
        (((hasDerivAt_pow 2 _).comp u hc).const_mul (64 / 15))).add
        (((hasDerivAt_pow 3 _).comp u hc).const_mul (77 / 24))).add
        (((hasDerivAt_pow 4 _).comp u hc).const_mul (6 / 5))).add
        (((hasDerivAt_pow 5 _).comp u hc).const_mul (1 / 6))))).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply]
    linear_combination
      -(77 / 16 + 128 / 15 * Real.cos u + 77 / 8 * Real.cos u ^ 2 +
        24 / 5 * Real.cos u ^ 3 + 5 / 6 * Real.cos u ^ 4) * Real.sin_sq_add_cos_sq u
  refine (mul_le_mul_of_nonneg_left (hmono.trans_eq
    (c := (77 / 432) * Real.pi + 256 / 405) ?_) (by positivity)).trans_eq (by
    rw [mul_add, mul_comm (77 / 432 : ℝ), ← mul_assoc, div_mul_cancel₀ _ hpi.ne']
    ring)
  rw [← intervalIntegral.integral_of_le hpi.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (2 / 27 : ℝ) * G (s / 2))
      (fun x _ => (((hG (x / 2)).comp x ((hasDerivAt_id x).div_const 2)).const_mul
        (2 / 27 : ℝ)).congr_deriv (by
          simp only [dom]
          ring))
      (hcont_dom.intervalIntegrable 0 Real.pi)]
  simp only [G, zero_div, Real.sin_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private theorem integral_Ioc_abs_sinc_cube_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : s = 1 ∨ s = -1) (hsin : ∀ t ∈ Set.Ioc a b, 0 ≤ s * Real.sin t) :
    ∫ t in Set.Ioc a b, |Real.sinc t| ^ (3 : ℝ) ≤
      s * ((Real.cos a - Real.cos a ^ 3 / 3) - (Real.cos b - Real.cos b ^ 3 / 3)) / a ^ 3 := by
  have hs3 : s ^ 3 = s := by rcases hs with rfl | rfl <;> norm_num
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcont_dom : Continuous (fun t : ℝ => (s * Real.sin t) ^ 3 / a ^ 3) := by fun_prop
  refine (setIntegral_mono_on
    ((integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)).mono_set
      fun _ (ht : _ ∈ Set.Ioc a b) => ha.trans ht.left)
    (hcont_dom.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    measurableSet_Ioc fun t ht => ?_).trans_eq ?_
  · have ht0 : 0 < t := ha.trans ht.1
    have hnn := hsin t ht
    rw [Real.sinc_of_ne_zero ht0.ne', abs_div,
      show |Real.sin t| = s * Real.sin t by rw [← abs_of_nonneg hnn, abs_mul, habs_s, one_mul],
      abs_of_pos ht0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (s * Real.sin t) ^ 3 / a ^ 3 = (s * Real.sin t / a) ^ 3 by ring]
    exact pow_le_pow_left₀ (div_nonneg hnn ht0.le) (div_le_div_of_nonneg_left hnn ha ht.1.le) 3
  · rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -s * (Real.cos t - Real.cos t ^ 3 / 3) / a ^ 3)
      (fun x _ => ((((Real.hasDerivAt_cos x).sub (((hasDerivAt_pow 3 (Real.cos x)).comp x
        (Real.hasDerivAt_cos x)).div_const 3)).const_mul (-s)).div_const (a ^ 3)).congr_deriv (by
          congr 1
          simp only [Nat.cast_ofNat, mul_pow, hs3]
          linear_combination -s * Real.sin x * Real.sin_sq_add_cos_sq x))
      (hcont_dom.intervalIntegrable a b)]
    ring

private theorem integral_Ioc_pi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      (603931 / 518400) / Real.pi ^ 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint := integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  have hsplit {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
      ∫ t in Set.Ioc (x * Real.pi) (z * Real.pi), |Real.sinc t| ^ (3 : ℝ) =
        (∫ t in Set.Ioc (x * Real.pi) (y * Real.pi), |Real.sinc t| ^ (3 : ℝ)) +
        (∫ t in Set.Ioc (y * Real.pi) (z * Real.pi), |Real.sinc t| ^ (3 : ℝ)) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set fun _ ht => (mul_pos hx hpi).trans ht.1)
      (hint.mono_set fun _ ht => (mul_pos (hx.trans_le hxy) hpi).trans ht.1),
      Set.Ioc_union_Ioc_eq_Ioc (mul_le_mul_of_nonneg_right hxy hpi.le)
        (mul_le_mul_of_nonneg_right hyz hpi.le)]
  have hneg {c d vc vd : ℝ} (hc1 : 1 ≤ c) (hcd : c ≤ d) (hd2 : d ≤ 2)
      (hvc : Real.cos (c * Real.pi) = vc) (hvd : Real.cos (d * Real.pi) = vd) :
      ∫ t in Set.Ioc (c * Real.pi) (d * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
        ((vd - vd ^ 3 / 3) - (vc - vc ^ 3 / 3)) / (c * Real.pi) ^ 3 := by
    simpa only [neg_one_mul, neg_sub, hvc, hvd] using
      integral_Ioc_abs_sinc_cube_le (s := -1) (mul_pos (zero_lt_one.trans_le hc1) hpi)
        (mul_le_mul_of_nonneg_right hcd hpi.le) (Or.inr rfl) fun t ht => by
          rw [neg_one_mul, neg_nonneg, show t = (t - Real.pi) + Real.pi by ring, Real.sin_add_pi,
            neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (sub_nonneg.mpr ((le_mul_of_one_le_left hpi.le hc1).trans ht.1.le))
            (sub_le_iff_le_add.mpr (ht.2.trans ((mul_le_mul_of_nonneg_right hd2 hpi.le).trans_eq
              (two_mul Real.pi))))
  have hc43 : Real.cos ((4 / 3 : ℝ) * Real.pi) = -1 / 2 := by
    rw [show (4 / 3 : ℝ) * Real.pi = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three, neg_div]
  have hc32 : Real.cos ((3 / 2 : ℝ) * Real.pi) = 0 := by
    rw [show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hc53 : Real.cos ((5 / 3 : ℝ) * Real.pi) = 1 / 2 := by
    rw [show (5 / 3 : ℝ) * Real.pi = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hsum : ∫ t in Set.Ioc (1 * Real.pi) (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      (603931 / 1036800) / Real.pi ^ 3 := by
    rw [hsplit zero_lt_one (by norm_num : (1 : ℝ) ≤ 4 / 3) (by norm_num),
      hsplit (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2) (by norm_num),
      hsplit (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 5 / 3) (by norm_num)]
    exact (add_le_add
      (hneg (c := 1) (d := 4 / 3) le_rfl (by norm_num) (by norm_num)
        (by rw [one_mul, Real.cos_pi]) hc43)
      (add_le_add
        (hneg (c := 4 / 3) (d := 3 / 2) (by norm_num) (by norm_num) (by norm_num) hc43 hc32)
        (add_le_add
          (hneg (c := 3 / 2) (d := 5 / 3) (by norm_num) (by norm_num) (by norm_num) hc32 hc53)
          (hneg (c := 5 / 3) (d := 2) (by norm_num) (by norm_num) le_rfl hc53
            Real.cos_two_pi)))).trans_eq (by ring)
  rw [one_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

private theorem integral_Ioi_two_pi_abs_sinc_cube_le :
    (2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤
      1 / (3 * Real.pi ^ 4) + 1 / (9 * Real.pi ^ 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint := integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  have h23 := integral_Ioc_abs_sinc_cube_le (s := 1) (mul_pos two_pos hpi)
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hpi.le) (Or.inl rfl) fun t ht => by
      rw [one_mul, show t = (t - 2 * Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1.le)
        (sub_le_iff_le_add.mpr (ht.2.trans_eq (by ring)))
  rw [Real.cos_two_pi, show Real.cos (3 * Real.pi) = -1 by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]] at h23
  have htail : ∫ t in Set.Ioi (3 * Real.pi), |Real.sinc t| ^ (3 : ℝ) ≤ 1 / (18 * Real.pi ^ 2) := by
    have h3pi : 0 < 3 * Real.pi := mul_pos (by norm_num) hpi
    refine (integral_Ioi_abs_sinc_rpow_le h3pi (by norm_num)).trans_eq ?_
    rw [show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h3pi.le, Real.rpow_natCast]
    ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3) hpi.le),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set fun _ ht => (mul_pos two_pos hpi).trans ht.1)
      (hint.mono_set (Set.Ioi_subset_Ioi (mul_pos (by norm_num) hpi).le)), mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_left h23 (by positivity))
    (mul_le_mul_of_nonneg_left htail (by positivity))).trans_eq (by ring)

/-- Sharp `p = 3` exponential bound
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ))`, proved via the
Cusa–Huygens half-angle bound on `(0, π]` and trigonometric tail estimates on `(π, ∞)`. Used as
the `p = 3` endpoint for Hölder interpolation in `ball_sinc_integral_le` on `2 < p < 3`. -/
public theorem ball_sinc_integral_three_le_exp :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint := integrableOn_abs_sinc_rpow_Ioi (p := 3) (by norm_num)
  rw [integral_abs_sinc_rpow_split_pi (p := 3) (by norm_num),
    ← Set.Ioc_union_Ioi_eq_Ioi (le_mul_of_one_le_left hpi.le one_le_two),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set fun _ ht => hpi.trans ht.1)
      (hint.mono_set (Set.Ioi_subset_Ioi (mul_pos two_pos hpi).le)), mul_add]
  have hpi_gt : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hexp : (299 / 384 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have hb := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
    norm_num [Nat.factorial] at hb
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [(abs_le.mp hb).2]
  calc ((2 / Real.pi) * ∫ t in Set.Ioc (0 : ℝ) Real.pi, |Real.sinc t| ^ (3 : ℝ)) +
        (((2 / Real.pi) * ∫ t in Set.Ioc Real.pi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)) +
          ((2 / Real.pi) * ∫ t in Set.Ioi (2 * Real.pi), |Real.sinc t| ^ (3 : ℝ)))
      ≤ (77 / 216 + 512 / (405 * Real.pi)) +
        ((603931 / 518400) / Real.pi ^ 4 + (1 / (3 * Real.pi ^ 4) + 1 / (9 * Real.pi ^ 3))) :=
        add_le_add integral_Ioc_zero_pi_abs_sinc_cube_le
          (add_le_add integral_Ioc_pi_two_pi_abs_sinc_cube_le integral_Ioi_two_pi_abs_sinc_cube_le)
    _ ≤ (77 / 216 + 512 / (405 * (314 / 100))) +
        ((603931 / 518400) / (314 / 100) ^ 4 +
          (1 / (3 * (314 / 100) ^ 4) + 1 / (9 * (314 / 100) ^ 3))) := by gcongr
    _ ≤ 299 / 384 := by norm_num
    _ ≤ Real.exp (-(1 / 4 : ℝ)) := hexp

private theorem ball_sinc_integral_le_of_between_two_three {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  set θ : ℝ := p - 2
  have hθ0 : 0 < θ := sub_pos.mpr hp2
  have hθ1 : 0 < 1 - θ := sub_pos.mpr (sub_lt_iff_lt_add.mpr (by linarith))
  have hrq : (1 - θ)⁻¹.HolderConjugate θ⁻¹ := Real.holderConjugate_iff.mpr
    ⟨one_lt_inv_iff₀.mpr ⟨hθ1, sub_lt_self 1 hθ0⟩, by rw [inv_inv, inv_inv, sub_add_cancel]⟩
  have hprod (t : ℝ) :
      |Real.sinc t| ^ p = |Real.sinc t| ^ (2 * (1 - θ)) * |Real.sinc t| ^ (3 * θ) :=
    (show p = 2 * (1 - θ) + 3 * θ by
      simp only [θ]
      ring) ▸ Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by positivity)
  have hfp (t : ℝ) : (|Real.sinc t| ^ (2 * (1 - θ))) ^ (1 - θ)⁻¹ = |Real.sinc t| ^ (2 : ℝ) := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel_right₀ hθ1.ne']
  have hgq (t : ℝ) : (|Real.sinc t| ^ (3 * θ)) ^ θ⁻¹ = |Real.sinc t| ^ (3 : ℝ) := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel_right₀ hθ0.ne']
  have hmem {s α β : ℝ} (hs : 0 < s) (hα : 1 < α) (hβ : 0 < β)
      (hpow : ∀ t : ℝ, (|Real.sinc t| ^ β) ^ s = |Real.sinc t| ^ α) :
      MemLp (fun t : ℝ => |Real.sinc t| ^ β) (ENNReal.ofReal s) volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr hs).ne',
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hs).ne'
        ENNReal.ofReal_ne_top (continuous_abs_sinc_rpow hβ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hs.le,
      show (fun t : ℝ => ‖|Real.sinc t| ^ β‖ₑ ^ s) = fun t : ℝ => ‖|Real.sinc t| ^ α‖ₑ from
        funext fun t => by
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
            Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hs.le, hpow t]]
    exact (integrable_abs_sinc_rpow hα).hasFiniteIntegral
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hrq
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (hmem (inv_pos.mpr hθ1) one_lt_two (mul_pos two_pos hθ1) hfp)
    (hmem (inv_pos.mpr hθ0) (by norm_num) (mul_pos (by norm_num) hθ0) hgq)
  simp_rw [← hprod, hfp, hgq] at hholder
  rw [one_div, inv_inv, one_div, inv_inv] at hholder
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI2 : ∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ) = Real.pi := by
    rw [show (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t => (Real.sinc t) ^ 2 from
      funext fun _ => by simp only [Real.rpow_two, sq_abs]]
    have hfull := integral_sinc_sq
    rwa [one_div, inv_mul_eq_iff_eq_mul₀ hpi.ne', mul_one] at hfull
  have hI3 : ∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ) ≤ Real.pi * Real.exp (-(1 / 4 : ℝ)) := by
    have h := ball_sinc_integral_three_le_exp
    rwa [one_div, inv_mul_le_iff₀ hpi] at h
  refine (calc (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p
      ≤ (1 / Real.pi) * ((∫ t : ℝ, |Real.sinc t| ^ (2 : ℝ)) ^ (1 - θ) *
          (∫ t : ℝ, |Real.sinc t| ^ (3 : ℝ)) ^ θ) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
    _ ≤ (1 / Real.pi) * (Real.pi ^ (1 - θ) * (Real.pi * Real.exp (-(1 / 4 : ℝ))) ^ θ) := by
        rw [hI2]
        gcongr
    _ = Real.exp (-(θ / 4)) := by
        rw [Real.mul_rpow hpi.le (Real.exp_pos _).le, ← mul_assoc (Real.pi ^ (1 - θ)),
          ← Real.rpow_add hpi, sub_add_cancel, Real.rpow_one, ← mul_assoc,
          one_div_mul_cancel hpi.ne', one_mul, ← Real.exp_mul]
        congr 1
        ring).trans (Real.le_sqrt_of_sq_le ?_)
  rw [sq, ← Real.exp_add, show -(θ / 4) + -(θ / 4) = -(θ / 2) by ring, Real.exp_neg,
    inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm (2 / p),
    ← div_le_iff₀ (by positivity : (0 : ℝ) < 2 / p), one_div_div,
    show p / 2 = θ / 2 + 1 by
      simp only [θ]
      ring]
  exact Real.add_one_le_exp (θ / 2)

/-- Keith Ball's sharp `L^p` sinc integral inequality [Ball1986] (Proc. Amer. Math. Soc.
97(3):465–473; exact lemma/page locator unverified against the journal PDF): for all `p ≥ 2`,
`(1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p)`, where `Real.sinc t = sin t / t`.
Equality holds at `p = 2` (`integral_sinc_sq`). -/
public theorem ball_sinc_integral_le {p : ℝ} (hp : 2 ≤ p) :
    (1 / Real.pi) * ∫ t : ℝ, |Real.sinc t| ^ p ≤ Real.sqrt (2 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show (fun t : ℝ => |Real.sinc t| ^ (2 : ℝ)) = fun t => (Real.sinc t) ^ 2 from
        funext fun _ => by simp only [Real.rpow_two, sq_abs],
      integral_sinc_sq]
    norm_num
  · by_cases hp3 : p < 3
    · exact ball_sinc_integral_le_of_between_two_three hp2 hp3
    · exact ball_sinc_integral_le_of_three_le (not_lt.mp hp3)

/-- Scaled Keith Ball inequality for `t ↦ |Real.sinc (c * t)| ^ p`:
for `c ≠ 0` and `p ≥ 2`,
`∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c|`. -/
public theorem integral_abs_sinc_mul_rpow_le {c p : ℝ} (hc : c ≠ 0) (hp : 2 ≤ p) :
    ∫ t : ℝ, |Real.sinc (c * t)| ^ p ≤ Real.pi * Real.sqrt (2 / p) / |c| := by
  have _ := hc
  rw [Measure.integral_comp_mul_left (fun u : ℝ => |Real.sinc u| ^ p) c, smul_eq_mul, abs_inv,
    ← div_eq_inv_mul]
  have hint : ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.pi * Real.sqrt (2 / p) := by
    have h := ball_sinc_integral_le hp
    rwa [one_div, inv_mul_le_iff₀ Real.pi_pos] at h
  exact div_le_div_of_nonneg_right hint (abs_nonneg c)

end Cslib.Probability.AntiConcentration.BallSincIntegral
