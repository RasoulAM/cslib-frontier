/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex-Analytic Jensen–Taylor Lower Bound for Polynomials Vanishing at `-1`

This module isolates the complex-analytic core of `GapHammingCompletions` (Mathlib's
`MahlerMeasure`, `CauchyIntegral`, and `FundThmCalculus`): every complex polynomial `P` of degree
at most `n ≥ 1` with `1 ≤ ‖P(0)‖` and a root of multiplicity at least `m` at `w = -1` satisfies
`exp (m ^ 2 / (π * e ^ 2 * n)) ≤ ∑_{j ≤ n} ‖P.coeff j‖`.

The proof bounds `‖P(e^{i θ})‖ ≤ e^{-m} · B` on the arc `|θ - π| ≤ m / (e ^ 2 * n)` via iterated
differentiation and a Taylor remainder estimate (`norm_le_of_iteratedDeriv_eq_zero`, whose `x ≤ x₀`
branch is obtained from `x₀ ≤ x` by reflecting `t ↦ g (-t)` via `iteratedDeriv_comp_neg`), then
integrates `log ‖P(e^{i θ})‖`, whose mean is not negative because `‖P(0)‖` is at most the Mahler
measure of `P` (`Polynomial.norm_coeff_le_choose_mul_mahlerMeasure`).

## Main results

* `Cslib.Communication.exp_le_l1Coeff_of_X_add_one_pow_dvd_of_natDegree_le`: degree-form
  coefficient-`ℓ₁` lower bound using `P.natDegree ≤ n` and `P.coeff j`.
* `Cslib.Communication.exp_le_l1Coeff_of_X_add_one_pow_dvd`: explicit coefficient-map form of the
  Jensen–Taylor lower bound.

## References

* [K. Hosseini, *Complex-Analytic Lower Bounds for Completions of Gap
  Hamming*][Hosseini2026GapHamming], ECCC TR26-344 (Nov. 2026)
-/

public section

namespace Cslib.Communication

open Finset MeasureTheory Filter
open scoped BigOperators

/-- One-sided (`x₀ ≤ x`) Taylor remainder bound when derivatives `0, …, m - 1` vanish at `x₀`. -/
private theorem norm_le_of_iteratedDeriv_eq_zero_of_le :
    ∀ (m : ℕ) {g : ℝ → ℂ} {x₀ C : ℝ},
      ContDiff ℝ ⊤ g →
      (∀ k < m, iteratedDeriv k g x₀ = 0) →
      0 ≤ C →
      (∀ t : ℝ, ‖iteratedDeriv m g t‖ ≤ C) →
      ∀ {x : ℝ}, x₀ ≤ x → ‖g x‖ ≤ C * (x - x₀) ^ m / (m.factorial : ℝ)
  | 0, g, x₀, C, _, _, _, hC, x, _ => by
      simpa only [iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one] using hC x
  | m + 1, g, x₀, C, hsmooth, hzero, hC0, hC, x, hle => by
      have hg'smooth : ContDiff ℝ ⊤ (deriv g) := ContDiff.deriv' (hsmooth.of_le le_top)
      have hg'zero : ∀ k < m, iteratedDeriv k (deriv g) x₀ = 0 := fun k hk => by
        rw [← iteratedDeriv_succ']
        exact hzero (k + 1) (Nat.succ_lt_succ hk)
      have hg'bd : ∀ t : ℝ, ‖iteratedDeriv m (deriv g) t‖ ≤ C := fun t => by
        rw [← iteratedDeriv_succ']
        exact hC t
      have hih : ∀ {t : ℝ}, x₀ ≤ t → ‖deriv g t‖ ≤ C * (t - x₀) ^ m / (m.factorial : ℝ) :=
        norm_le_of_iteratedDeriv_eq_zero_of_le m hg'smooth hg'zero hC0 hg'bd
      have hg0 : g x₀ = 0 := by
        simpa only [iteratedDeriv_zero] using hzero 0 (Nat.succ_pos m)
      have hdiff : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t =>
        (hsmooth.differentiable (by simp) t).hasDerivAt
      have hftc : ∫ t in x₀..x, deriv g t = g x := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t)
          (hg'smooth.continuous.intervalIntegrable x₀ x), hg0, sub_zero]
      have hcont : Continuous (fun t : ℝ => C * (t - x₀) ^ m / (m.factorial : ℝ)) := by fun_prop
      have hpoly_int :
          ∫ t in x₀..x, C * (t - x₀) ^ m / (m.factorial : ℝ) =
            C * (x - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have hderiv : ∀ t : ℝ,
            HasDerivAt (fun s : ℝ => C * (s - x₀) ^ (m + 1) / ((m + 1).factorial : ℝ))
              (C * (t - x₀) ^ m / (m.factorial : ℝ)) t := fun t => by
          have h1 : HasDerivAt (fun s : ℝ => (s - x₀) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (t - x₀) ^ m) t := by
            simpa only [mul_one, Nat.add_sub_cancel] using
              ((hasDerivAt_id' t).sub_const x₀).fun_pow (m + 1)
          have h2 := (h1.const_mul C).div_const ((m + 1).factorial : ℝ)
          convert h2 using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hcont.intervalIntegrable x₀ x)]
        simp only [sub_self, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, sub_zero]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle
        (Filter.Eventually.of_forall fun t ht => hih (le_of_lt ht.1))
        (hcont.intervalIntegrable x₀ x)
      rwa [hftc, hpoly_int] at hnorm

/-- Two-sided Taylor remainder bound when derivatives `0, …, m - 1` vanish at `x₀`, factoring the
`x ≤ x₀` branch by reflecting `t ↦ g (-t)`. -/
private theorem norm_le_of_iteratedDeriv_eq_zero (m : ℕ) {g : ℝ → ℂ} {x₀ C : ℝ}
    (hsmooth : ContDiff ℝ ⊤ g) (hzero : ∀ k < m, iteratedDeriv k g x₀ = 0)
    (hC0 : 0 ≤ C) (hC : ∀ t : ℝ, ‖iteratedDeriv m g t‖ ≤ C) (x : ℝ) :
    ‖g x‖ ≤ C * |x - x₀| ^ m / (m.factorial : ℝ) := by
  rcases le_total x₀ x with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact norm_le_of_iteratedDeriv_eq_zero_of_le m hsmooth hzero hC0 hC hle
  · have hrefl := norm_le_of_iteratedDeriv_eq_zero_of_le m (g := fun t => g (-t)) (x₀ := -x₀)
      (hsmooth.comp contDiff_neg)
      (fun k hk => by
        rw [iteratedDeriv_comp_neg, neg_neg, hzero k hk, smul_zero])
      hC0
      (fun t => by
        rw [iteratedDeriv_comp_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]
        exact hC (-t))
      (neg_le_neg hle)
    have habs : |x - x₀| = -x - -x₀ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    simpa only [neg_neg, habs] using hrefl

private theorem contDiff_exp_ofReal_mul_I (c : ℂ) :
    ContDiff ℝ ⊤ (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) := by
  have h1 : ContDiff ℝ ⊤ (fun θ : ℝ => c * (θ : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact (Complex.contDiff_exp (𝕜 := ℂ) (n := ⊤)).restrict_scalars ℝ |>.comp h1

private theorem hasDerivAt_exp_mul_ofReal (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using h0.const_mul c
  simpa only [mul_comm] using h1.cexp

private theorem iteratedDeriv_exp_mul_ofReal (c : ℂ) :
    ∀ (m : ℕ) (θ : ℝ),
      iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) θ =
        c ^ m * Complex.exp (c * (θ : ℂ))
  | 0, θ => by simp
  | m + 1, θ => by
      rw [iteratedDeriv_succ']
      have hderiv : deriv (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
          fun t : ℝ => c * Complex.exp (c * (t : ℂ)) :=
        funext fun t => (hasDerivAt_exp_mul_ofReal c t).deriv
      rw [hderiv, iteratedDeriv_const_mul c ((contDiff_exp_ofReal_mul_I c).contDiffAt.of_le le_top),
        iteratedDeriv_exp_mul_ofReal c m θ]
      ring

private theorem contDiff_exp_ofReal_mul_I_right :
    ContDiff ℝ ⊤ (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by
  have heq : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) =
      fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) :=
    funext fun θ => by ring_nf
  rw [heq]
  exact contDiff_exp_ofReal_mul_I Complex.I

private theorem iteratedDeriv_mul_exp_add_one_pow_eq_zero :
    ∀ (k : ℕ) {r : ℕ} {h : ℝ → ℂ},
      k < r →
      ContDiff ℝ ⊤ h →
      iteratedDeriv k (fun θ : ℝ => (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r * h θ) Real.pi = 0
  | 0, r, h, hr, _ => by
      simp only [iteratedDeriv_zero, Complex.exp_pi_mul_I, neg_add_cancel,
        zero_pow (by omega : r ≠ 0), zero_mul]
  | k + 1, r, h, hr, hsmooth => by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [iteratedDeriv_succ']
      have hderiv_eq :
          deriv (fun θ : ℝ => (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ (r' + 1) * h θ) =
            fun θ : ℝ =>
              (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r' *
                (((r' + 1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) * h θ +
                  (Complex.exp ((θ : ℂ) * Complex.I) + 1) * deriv h θ) := by
        funext θ
        have hd1 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) + 1)
            (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
          have := (hasDerivAt_exp_mul_ofReal Complex.I θ).add_const (1 : ℂ)
          simpa only [mul_comm Complex.I] using this
        have hd_pow : HasDerivAt (fun t : ℝ => (Complex.exp ((t : ℂ) * Complex.I) + 1) ^ (r' + 1))
            (((r' + 1 : ℕ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) + 1) ^ r' *
              (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
          simpa only [Nat.add_sub_cancel] using hd1.fun_pow (r' + 1)
        have hdh : HasDerivAt h (deriv h θ) θ :=
          (hsmooth.differentiable (by simp) θ).hasDerivAt
        have hprod := hd_pow.fun_mul hdh
        rw [hprod.deriv]
        push_cast
        ring
      rw [hderiv_eq]
      have hexp_sm := contDiff_exp_ofReal_mul_I_right
      have hh'_sm : ContDiff ℝ ⊤ (fun θ : ℝ =>
          (((r' + 1 : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) * h θ +
            (Complex.exp ((θ : ℂ) * Complex.I) + 1) * deriv h θ)) :=
        ((contDiff_const.mul hexp_sm).mul hsmooth).add
          ((hexp_sm.add contDiff_const).mul (ContDiff.deriv' (hsmooth.of_le le_top)))
      exact iteratedDeriv_mul_exp_add_one_pow_eq_zero k (by omega) hh'_sm

private theorem contDiff_poly_eval_exp (Q : Polynomial ℂ) :
    ContDiff ℝ ⊤ (fun θ : ℝ => Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) := by
  have hsum : (fun θ : ℝ => Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) =
      fun θ : ℝ => ∑ j ∈ range (Q.natDegree + 1),
        Q.coeff j * (Complex.exp ((θ : ℂ) * Complex.I)) ^ j := by
    funext θ
    rw [Polynomial.eval_eq_sum_range]
  rw [hsum]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_exp_ofReal_mul_I_right.pow j)

private theorem norm_iteratedDeriv_poly_exp_le {n m : ℕ} {B : ℝ}
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    (hB : ∑ j ∈ range (n + 1), ‖P.coeff j‖ ≤ B) (θ : ℝ) :
    ‖iteratedDeriv m (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I))) θ‖ ≤
      (n : ℝ) ^ m * B := by
  have hP_eq : P = ∑ j ∈ range (n + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg)
  have hg_sum : (fun t : ℝ => P.eval (Complex.exp ((t : ℂ) * Complex.I))) =
      fun t : ℝ => ∑ j ∈ range (n + 1),
        P.coeff j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ)) := by
    funext t
    conv_lhs => rw [hP_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_natCast_mul]
    refine sum_congr rfl fun j _ => ?_
    congr 2
    ring
  have hcd : ∀ j ∈ range (n + 1), ContDiffAt ℝ m
      (fun t : ℝ => P.coeff j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ := fun j _ =>
    (contDiff_const.mul (contDiff_exp_ofReal_mul_I ((j : ℂ) * Complex.I))).contDiffAt.of_le le_top
  rw [hg_sum, iteratedDeriv_fun_sum hcd]
  calc ‖∑ j ∈ range (n + 1), iteratedDeriv m
          (fun t : ℝ => P.coeff j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ‖
      ≤ ∑ j ∈ range (n + 1), ‖iteratedDeriv m
          (fun t : ℝ => P.coeff j * Complex.exp (((j : ℂ) * Complex.I) * (t : ℂ))) θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), ‖P.coeff j‖ * (n : ℝ) ^ m := by
        refine sum_le_sum fun j hj => ?_
        rw [iteratedDeriv_const_mul (P.coeff j)
          ((contDiff_exp_ofReal_mul_I ((j : ℂ) * Complex.I)).contDiffAt.of_le le_top),
          iteratedDeriv_exp_mul_ofReal]
        have hnorm_exp : ‖Complex.exp (((j : ℂ) * Complex.I) * (θ : ℂ))‖ = 1 := by
          have harg : ((j : ℂ) * Complex.I) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I,
          mul_one, hnorm_exp, mul_one]
        have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg j) hjn m) (norm_nonneg _)
    _ = (∑ j ∈ range (n + 1), ‖P.coeff j‖) * (n : ℝ) ^ m := (sum_mul _ _ _).symm
    _ ≤ B * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = (n : ℝ) ^ m * B := mul_comm _ _

private theorem integral_log_norm_poly_exp_nonneg (P : Polynomial ℂ) (hP0 : 1 ≤ ‖P.eval 0‖) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  have h : 0 ≤ P.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
    refine Real.log_nonneg (hP0.trans ?_)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using
      Polynomial.norm_coeff_le_choose_mul_mahlerMeasure 0 P
  rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul] at h
  simpa [circleMap] using nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)

private theorem ae_poly_eval_exp_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∀ᵐ (θ : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
  let Z : Set ℝ :=
    {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | P.eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0}
  have hinj : Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have hdiff : ((θ₁ - θ₂ : ℝ) : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast
      linear_combination hk
    have hreal : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hdiff
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |θ₁ - θ₂| < 2 * Real.pi := by
        rw [abs_lt]
        exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
      have h3 : 2 * Real.pi ≤ |θ₁ - θ₂| := by
        rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      linarith
    subst hk0
    simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hreal
    exact hreal
  have hZ₁_fin : {θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) |
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)) = 0}.Finite :=
    Set.Finite.of_finite_image
      ((P.roots.toFinset.finite_toSet).subset fun z hz => by
        rcases hz with ⟨θ, hθ, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
        exact hθ.2)
      (hinj.mono fun _ h => h.1)
  have hZ_fin : Z.Finite :=
    (hZ₁_fin.union (Set.finite_singleton (0 : ℝ))).subset fun θ hθ => by
      rcases eq_or_lt_of_le hθ.1.1 with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨hpos, hθ.1.2⟩, hθ.2⟩
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null (t := Z) (fun θ hθ => ⟨hθ.2, not_not.mp hθ.1⟩)
    (hZ_fin.measure_zero volume)

private theorem norm_poly_exp_le_on_arc {n m : ℕ} (hn : 1 ≤ n)
    {B : ℝ} (hB0 : 0 ≤ B) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n)
    (hB : ∑ j ∈ range (n + 1), ‖P.coeff j‖ ≤ B) (hdvd : (Polynomial.X + 1) ^ m ∣ P)
    {θ : ℝ} (hθ : |θ - Real.pi| ≤ (m : ℝ) / (Real.exp 1 ^ 2 * (n : ℝ))) :
    ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ Real.exp (-(m : ℝ)) * B := by
  let g : ℝ → ℂ := fun t => P.eval (Complex.exp ((t : ℂ) * Complex.I))
  have hg_zero : ∀ k < m, iteratedDeriv k g Real.pi = 0 := fun k hk => by
    obtain ⟨Q, hQ⟩ := hdvd
    have hg_fac : g = fun t : ℝ =>
        (Complex.exp ((t : ℂ) * Complex.I) + 1) ^ m *
          Q.eval (Complex.exp ((t : ℂ) * Complex.I)) :=
      funext fun t => by
        simp only [g, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
    rw [hg_fac]
    exact iteratedDeriv_mul_exp_add_one_pow_eq_zero k hk (contDiff_poly_eval_exp Q)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set δ : ℝ := (m : ℝ) / (Real.exp 1 ^ 2 * (n : ℝ))
  have htaylor := norm_le_of_iteratedDeriv_eq_zero m (contDiff_poly_eval_exp P) hg_zero
    (by positivity : 0 ≤ (n : ℝ) ^ m * B) (norm_iteratedDeriv_poly_exp_le P hdeg hB) θ
  have hfac : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
  have h2 : (n : ℝ) ^ m * δ ^ m = ((m : ℝ) / Real.exp 1 ^ 2) ^ m := by
    rw [← mul_pow]
    congr 1
    dsimp only [δ]
    field_simp [hn_pos.ne', he_pos.ne']
  have h4 : (Real.exp 1 ^ 2)⁻¹ ^ m * Real.exp (m : ℝ) = Real.exp (-(m : ℝ)) := by real_log
  have hpow : (n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ) ≤ Real.exp (-(m : ℝ)) :=
    calc (n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ)
        ≤ (n : ℝ) ^ m * δ ^ m / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hθ m) (by positivity))
            (Nat.cast_nonneg _)
      _ = (Real.exp 1 ^ 2)⁻¹ ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
          rw [h2, div_pow, inv_pow]
          ring
      _ ≤ (Real.exp 1 ^ 2)⁻¹ ^ m * Real.exp (m : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = Real.exp (-(m : ℝ)) := h4
  calc ‖g θ‖ ≤ (n : ℝ) ^ m * B * |θ - Real.pi| ^ m / (m.factorial : ℝ) := htaylor
    _ = ((n : ℝ) ^ m * |θ - Real.pi| ^ m / (m.factorial : ℝ)) * B := by ring
    _ ≤ Real.exp (-(m : ℝ)) * B := mul_le_mul_of_nonneg_right hpow hB0

/-- **Complex-analytic Jensen–Taylor coefficient-`ℓ₁` lower bound** (degree form): if a complex
polynomial `P` with `P.natDegree ≤ n` (`1 ≤ n`) satisfies `1 ≤ ‖P.eval 0‖`,
`∑ j ∈ range (n + 1), ‖P.coeff j‖ ≤ B`, and `(X + 1) ^ m ∣ P`, then
`exp (m ^ 2 / (π * e ^ 2 * n)) ≤ B`. -/
theorem exp_le_l1Coeff_of_X_add_one_pow_dvd_of_natDegree_le {n m : ℕ}
    (hn : 1 ≤ n) {B : ℝ}
    (P : Polynomial ℂ) (hdeg : P.natDegree ≤ n) (hP0 : 1 ≤ ‖P.eval 0‖)
    (hB : ∑ j ∈ range (n + 1), ‖P.coeff j‖ ≤ B)
    (hdvd : (Polynomial.X + 1) ^ m ∣ P) :
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) ≤ B := by
  have hB1 : 1 ≤ B := by
    have hle : ‖P.coeff 0‖ ≤ ∑ j ∈ range (n + 1), ‖P.coeff j‖ :=
      single_le_sum (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.succ_pos n))
    rw [Polynomial.coeff_zero_eq_eval_zero] at hle
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hP_ne : P ≠ 0 := fun h0 =>
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hP0)) (by rw [h0, Polynomial.eval_zero])
  have hmn : m ≤ n := by
    have h := (Polynomial.natDegree_le_of_dvd hdvd hP_ne).trans hdeg
    rwa [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one] at h
  let g : ℝ → ℂ := fun θ => P.eval (Complex.exp ((θ : ℂ) * Complex.I))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set δ : ℝ := (m : ℝ) / (Real.exp 1 ^ 2 * (n : ℝ))
  have hδ_lt_pi : δ < Real.pi := by
    have hmn_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hesq : (1 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    have hnum : (m : ℝ) ≤ Real.exp 1 ^ 2 * (n : ℝ) := by nlinarith
    have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr hnum
    linarith [Real.pi_gt_three]
  have hint_log : IntervalIntegrable (fun θ : ℝ => Real.log ‖g θ‖) volume 0 (2 * Real.pi) := by
    simpa only [circleMap, zero_add, Complex.ofReal_one, one_mul] using
      Polynomial.intervalIntegrable_mahlerMeasure (p := P)
  let φ : ℝ → ℝ := fun θ =>
    Real.log B - Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)) θ
  have hint_ind : IntervalIntegrable
      (Set.indicator (Set.Icc (Real.pi - δ) (Real.pi + δ)) (fun _ => (m : ℝ)))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) |>.indicator measurableSet_Icc)
  have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), Real.log ‖g θ‖ ≤ φ θ := by
    filter_upwards [ae_poly_eval_exp_ne_zero hP_ne] with θ hne
    have hpos : 0 < ‖g θ‖ := norm_pos_iff.mpr hne
    dsimp only [φ]
    by_cases hθ : θ ∈ Set.Icc (Real.pi - δ) (Real.pi + δ)
    · rw [Set.indicator_of_mem hθ]
      have hθ_abs : |θ - Real.pi| ≤ (m : ℝ) / (Real.exp 1 ^ 2 * (n : ℝ)) := by
        dsimp only [δ] at hθ
        exact abs_sub_le_iff.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have harc := norm_poly_exp_le_on_arc hn hB_pos.le P hdeg hB hdvd hθ_abs
      real_log [harc]
    · rw [Set.indicator_of_notMem hθ, sub_zero]
      have h0 := norm_iteratedDeriv_poly_exp_le (m := 0) P hdeg hB θ
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
      exact Real.log_le_log hpos h0
  have hint_le : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ :=
    (integral_log_norm_poly_exp_nonneg P hP0).trans
      (intervalIntegral.integral_mono_ae_restrict (by positivity) hint_log
        (intervalIntegrable_const.sub hint_ind) hae_le)
  have hφ_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ =
      2 * Real.pi * Real.log B - 2 * δ * (m : ℝ) := by
    have hsub : Set.Icc (Real.pi - δ) (Real.pi + δ) ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_ind,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub,
      Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [show 0 ≤ δ by positivity] :
        0 ≤ (Real.pi + δ) - (Real.pi - δ))]
    ring
  have hlog_ge : (m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) ≤ Real.log B := by
    have h2 : δ * (m : ℝ) / Real.pi ≤ Real.log B := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
    have heq : δ * (m : ℝ) / Real.pi = (m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ)) := by
      dsimp only [δ]
      field_simp [Real.pi_pos.ne', he_pos.ne', hn_pos.ne']
    rwa [heq] at h2
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hB_pos)

/-- **Complex-analytic Jensen–Taylor coefficient-`ℓ₁` lower bound**: if a complex polynomial
`P(w) = ∑_{j ≤ n} c_j w^j` of degree at most `n ≥ 1` satisfies `1 ≤ ‖P(0)‖`,
`∑_{j ≤ n} ‖c_j‖ ≤ B`, and `(X + 1) ^ m ∣ P` for any `m : ℕ`, then
`exp (m ^ 2 / (π * e ^ 2 * n)) ≤ B`. -/
theorem exp_le_l1Coeff_of_X_add_one_pow_dvd {n m : ℕ} (hn : 1 ≤ n)
    {c : ℕ → ℂ} {B : ℝ}
    (P : Polynomial ℂ)
    (hP_eq : P = ∑ j ∈ range (n + 1), Polynomial.C (c j) * Polynomial.X ^ j)
    (hP0 : 1 ≤ ‖P.eval 0‖)
    (hB : ∑ j ∈ range (n + 1), ‖c j‖ ≤ B)
    (hdvd : (Polynomial.X + 1) ^ m ∣ P) :
    Real.exp ((m : ℝ) ^ 2 / (Real.pi * Real.exp 1 ^ 2 * (n : ℝ))) ≤ B := by
  subst hP_eq
  refine exp_le_l1Coeff_of_X_add_one_pow_dvd_of_natDegree_le hn _
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (Polynomial.natDegree_C_mul_X_pow_le (c j) j).trans (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    hP0 ?_ hdvd
  refine (sum_congr rfl fun j hj => ?_).trans_le hB
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, hj,
    ↓reduceIte]

end Cslib.Communication
