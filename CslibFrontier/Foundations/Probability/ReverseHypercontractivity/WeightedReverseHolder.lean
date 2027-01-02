/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted `L^p` Means, Reverse Hölder Duality, and Reverse Minkowski Inequalities

This module develops generalized `L^p` power means for arbitrary real exponents `p ∈ ℝ` (including
negative exponents and the geometric mean at `p = 0`) over general probability measures (`lpMean`)
and finite discrete probability distributions (`finLpMean`), following Sections 1.2 and 5 of
Mossel, Oleszkiewicz, and Sen [MosselOleszkiewiczSen2013] (arXiv:1108.1210v5, Definitions 1.1-1.2
on p. 3 and Lemma 5.2 on p. 13; reverse Minkowski used in Lemma 5.4, p. 14).

For a probability measure `μ`, `lpMean μ p f` is `(∫ x, |f x| ^ p ∂μ) ^ p⁻¹` when `p ≠ 0`, and the
geometric mean `Real.exp (∫ x, Real.log (f x) ∂μ)` when `p = 0`. For a finite distribution
`μ : FinDist ℝ α`, `finLpMean μ p f` is the exact finite-sum counterpart, proved to coincide with
`lpMean μ.toPMF.toMeasure p f` (`lpMean_toPMF_toMeasure_eq_finLpMean`) and with `Cslib.lpNorm` on
the uniform distribution for `p ≠ 0` (`finLpMean_uniform_eq_lpNorm`). Conjugate exponents reuse
Mathlib's `Real.conjExponent` (`p / (p - 1)`, with `0' = 0`), supplemented here by `p ≠ 1` and
`p < 1` algebraic lemmas.

## Main definitions

* `Cslib.Probability.ReverseHypercontractivity.lpMean`: generalized `L^p` mean over a measure `μ`,
  with geometric mean at `p = 0` [MosselOleszkiewiczSen2013, Definition 1.1, p. 3].
* `Cslib.Probability.ReverseHypercontractivity.finLpMean`: finite-distribution specialization of
  `lpMean` over `Cslib.Probability.FinDist ℝ α`.

## Main results

* `Cslib.Probability.ReverseHypercontractivity.lpMean_le_lpMean_of_le`,
  `Cslib.Probability.ReverseHypercontractivity.finLpMean_le_finLpMean_of_le`: monotonicity of
  `p ↦ ‖f‖_p` across all `p ≤ q` in `ℝ` (including negative exponents and `0`).
* `Cslib.Probability.ReverseHypercontractivity.lpMean_mul_lpMean_le_integral_mul`,
  `Cslib.Probability.ReverseHypercontractivity.finLpMean_mul_finLpMean_le_expect_mul`: the
  general weighted reverse Hölder inequality `‖f‖_p ‖g‖_{p'} ≤ E[f g]` for all `p < 1` (including
  `p = 0`) [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13].
* `Cslib.Probability.ReverseHypercontractivity.finLpMean_isLeast_expect_mul`,
  `Cslib.Probability.ReverseHypercontractivity.finLpMean_eq_sInf_expect_mul`: variational infimum
  duality `‖f‖_p = inf {E[f g] | g > 0, ‖g‖_{p'} ≥ 1}` for all `p < 1`
  [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13].
* `Cslib.Probability.ReverseHypercontractivity.expect_finLpMean_le_finLpMean_expect`,
  `Cslib.Probability.ReverseHypercontractivity.finLpMean_add_ge`,
  `Cslib.Probability.ReverseHypercontractivity.finLpMean_finLpMean_le`: reverse Minkowski
  inequalities and the mixed-norm swap inequality for `q ≤ p` [MosselOleszkiewiczSen2013,
  Section 5, pp. 13-14; proof of Lemma 5.4].
* `Cslib.Probability.ReverseHypercontractivity.continuous_finLpMean`: continuity of
  `p ↦ finLpMean μ p f` across `p = 0` for positive `f`.

## References

* [C. Borell, *Positivity improving operators and hypercontractivity*][Borell1982]
* [E. Mossel, K. Oleszkiewicz, A. Sen, *On Reverse Hypercontractivity*][MosselOleszkiewiczSen2013]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Probability.ReverseHypercontractivity

open MeasureTheory Filter Finset
open scoped BigOperators Topology

/-! ### Extended Hölder conjugate lemmas for `Real.conjExponent` -/

/-- The Hölder conjugate of `0` is `0` [MosselOleszkiewiczSen2013, Definition 1.2, p. 3]. -/
@[simp, scoped grind =]
theorem conjExponent_zero : Real.conjExponent 0 = 0 := by simp [Real.conjExponent]

/-- `Real.conjExponent` is an involution on `ℝ \ {1}`
[MosselOleszkiewiczSen2013, Definition 1.2, p. 3]. -/
@[simp, scoped grind =]
theorem conjExponent_involutive {p : ℝ} (hp : p ≠ 1) :
    Real.conjExponent (Real.conjExponent p) = p := by
  simp only [Real.conjExponent]
  field_simp [sub_ne_zero.mpr hp]
  ring

/-- Reciprocal sum `p⁻¹ + (Real.conjExponent p)⁻¹ = 1` for `p ≠ 0, 1`. -/
theorem inv_add_inv_conjExponent {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    p⁻¹ + (Real.conjExponent p)⁻¹ = 1 := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  simp only [Real.conjExponent]
  field_simp [hp0, h1]
  ring

/-- Reflection identity `1 - Real.conjExponent p = (1 - p)⁻¹` for `p ≠ 1`. -/
theorem one_sub_conjExponent {p : ℝ} (hp1 : p ≠ 1) : 1 - Real.conjExponent p = (1 - p)⁻¹ := by
  simp only [Real.conjExponent]
  field_simp [sub_ne_zero.mpr hp1, sub_ne_zero.mpr hp1.symm]
  ring

/-- For `p ≠ 1`, the Hölder conjugate `Real.conjExponent p` is not equal to `1`. -/
theorem conjExponent_ne_one {p : ℝ} (hp1 : p ≠ 1) : Real.conjExponent p ≠ 1 := by
  intro h
  have h1 := one_sub_conjExponent hp1
  rw [h, sub_self] at h1
  exact inv_ne_zero (sub_ne_zero.mpr hp1.symm) h1.symm

/-- For `0 < p < 1`, the Hölder conjugate `Real.conjExponent p` is strictly negative. -/
theorem conjExponent_neg_of_pos_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.conjExponent p < 0 :=
  div_neg_of_pos_of_neg hp0 (sub_neg.mpr hp1)

/-- For `p < 0`, the Hölder conjugate `Real.conjExponent p` is strictly positive. -/
theorem conjExponent_pos_of_neg {p : ℝ} (hp : p < 0) : 0 < Real.conjExponent p :=
  div_pos_of_neg_of_neg hp (by linarith)

/-- For `p < 1`, the Hölder conjugate `Real.conjExponent p` also satisfies `p' < 1`. -/
theorem conjExponent_lt_one_of_lt_one {p : ℝ} (hp : p < 1) : Real.conjExponent p < 1 :=
  (div_lt_one_of_neg (by linarith)).mpr (by linarith)

/-- For `p ≠ 0, 1`, `Real.conjExponent p` is nonzero. -/
theorem conjExponent_ne_zero {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) : Real.conjExponent p ≠ 0 :=
  div_ne_zero hp0 (sub_ne_zero.mpr hp1)

/-- `Real.conjExponent` is order-reversing on `(-∞, 1)`. -/
theorem conjExponent_le_conjExponent_of_lt_one {p q : ℝ} (hpq : p ≤ q) (hq1 : q < 1) :
    Real.conjExponent q ≤ Real.conjExponent p := by
  have h1 : 0 < 1 - q := sub_pos.mpr hq1
  have h2 : 0 < 1 - p := by linarith
  have h3 : (1 - p)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ h1 (by linarith)
  linarith [one_sub_conjExponent (show p ≠ 1 by linarith), one_sub_conjExponent hq1.ne]

/-! ### Measure-theoretic `L^p` power mean -/

section MeasureLpMean

variable {α : Type*} [MeasurableSpace α]

/-- Generalized **`L^p` mean** of a real function `f` under a measure `μ`
[MosselOleszkiewiczSen2013, Definition 1.1, p. 3]: `(∫ x, |f x| ^ p ∂μ) ^ p⁻¹` for `p ≠ 0`, and
the geometric mean `Real.exp (∫ x, Real.log (f x) ∂μ)` for `p = 0`. For `f ≥ 0` and `p ≠ 0`,
`|f x| ^ p = f x ^ p` (`lpMean_of_nonneg`). -/
noncomputable def lpMean (μ : Measure α) (p : ℝ) (f : α → ℝ) : ℝ :=
  if p = 0 then Real.exp (∫ x, Real.log (f x) ∂μ) else (∫ x, |f x| ^ p ∂μ) ^ p⁻¹

/-- At `p = 0`, `lpMean` is the geometric mean `exp (∫ log f dμ)`. -/
@[simp, scoped grind =]
theorem lpMean_zero (μ : Measure α) (f : α → ℝ) :
    lpMean μ 0 f = Real.exp (∫ x, Real.log (f x) ∂μ) := by simp [lpMean]

/-- For `p ≠ 0`, `lpMean` is `(∫ |f|^p dμ) ^ (1 / p)`. -/
@[scoped grind =]
theorem lpMean_of_ne_zero (μ : Measure α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    lpMean μ p f = (∫ x, |f x| ^ p ∂μ) ^ p⁻¹ := by simp [lpMean, hp]

/-- For a nonnegative function and `p ≠ 0`, `lpMean` needs no absolute values. -/
theorem lpMean_of_nonneg (μ : Measure α) {p : ℝ} (hp : p ≠ 0) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : lpMean μ p f = (∫ x, f x ^ p ∂μ) ^ p⁻¹ := by
  simp only [lpMean_of_ne_zero μ hp, abs_of_nonneg (hf _)]

/-- `lpMean` is always nonnegative. -/
theorem lpMean_nonneg (μ : Measure α) (p : ℝ) (f : α → ℝ) : 0 ≤ lpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    rw [lpMean_zero]
    exact (Real.exp_pos _).le
  · rw [lpMean_of_ne_zero μ hp]
    exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) _

scoped grind_pattern lpMean_nonneg => lpMean μ p f

/-- Raising `lpMean μ p f` to the `p`-th power recovers the `p`-th absolute moment for `p ≠ 0`. -/
theorem lpMean_rpow (μ : Measure α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    lpMean μ p f ^ p = ∫ x, |f x| ^ p ∂μ := by
  rw [lpMean_of_ne_zero μ hp]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) hp

/-- For a probability measure, `lpMean μ p` of a positive constant is that constant. -/
theorem lpMean_const (μ : Measure α) [IsProbabilityMeasure μ] (p : ℝ) {c : ℝ} (hc : 0 < c) :
    lpMean μ p (fun _ => c) = c := by
  by_cases hp : p = 0
  · subst hp
    simp [lpMean_zero, Real.exp_log hc]
  · rw [lpMean_of_ne_zero μ hp]
    simp [abs_of_pos hc, Real.rpow_rpow_inv hc.le hp]

/-- At `p = 1`, `lpMean` is the mean absolute value. -/
@[simp, scoped grind =]
theorem lpMean_one (μ : Measure α) (f : α → ℝ) : lpMean μ 1 f = ∫ x, |f x| ∂μ := by
  simp [lpMean_of_ne_zero μ one_ne_zero]

/-- At `p = 2`, `lpMean` is the root mean square. -/
theorem lpMean_two (μ : Measure α) (f : α → ℝ) : lpMean μ 2 f = √(∫ x, f x ^ 2 ∂μ) := by
  have h (x : α) : |f x| ^ (2 : ℝ) = f x ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  simp only [lpMean_of_ne_zero μ (by norm_num : (2 : ℝ) ≠ 0), h, Real.sqrt_eq_rpow, one_div]

/-- The square of `lpMean μ 2 f` is the second moment. -/
theorem lpMean_two_sq (μ : Measure α) (f : α → ℝ) : lpMean μ 2 f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpMean_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- For `0 < p`, `lpMean` of a measurable indicator of finite measure is its measure to the power
`p⁻¹`. -/
theorem lpMean_indicator_one (μ : Measure α) {p : ℝ} (hp : 0 < p) {A : Set α}
    (hA : MeasurableSet A) (_ : μ A ≠ ⊤) : lpMean μ p (A.indicator 1) = (μ.real A) ^ p⁻¹ := by
  have h (x : α) : |A.indicator (1 : α → ℝ) x| ^ p = A.indicator (1 : α → ℝ) x := by
    by_cases hx : x ∈ A <;> simp [hx, Real.zero_rpow hp.ne']
  rw [lpMean_of_ne_zero μ hp.ne']
  simp only [h, integral_indicator_one hA]

/-- Positive homogeneity `lpMean μ p (c * f) = c * lpMean μ p f` for `c > 0` and any `p ∈ ℝ`. -/
theorem lpMean_const_mul_of_pos (μ : Measure α) [IsProbabilityMeasure μ] (p : ℝ) {c : ℝ}
    (hc : 0 < c) {f : α → ℝ}
    (hf : p = 0 → (∀ x, 0 < f x) ∧ Integrable (fun x => Real.log (f x)) μ) :
    lpMean μ p (fun x => c * f x) = c * lpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    obtain ⟨hfpos, hfint⟩ := hf rfl
    have hlog : (fun x => Real.log (c * f x)) = fun x => Real.log c + Real.log (f x) :=
      funext fun x => Real.log_mul hc.ne' (hfpos x).ne'
    rw [lpMean_zero, lpMean_zero, hlog, integral_add (integrable_const _) hfint, integral_const,
      probReal_univ, one_smul, Real.exp_add, Real.exp_log hc]
  · rw [lpMean_of_ne_zero μ hp, lpMean_of_ne_zero μ hp]
    have hmul : (fun x => |c * f x| ^ p) = fun x => c ^ p * |f x| ^ p :=
      funext fun x => by rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    have hnn : 0 ≤ ∫ x, |f x| ^ p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p
    rw [hmul, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc.le p) hnn,
      Real.rpow_rpow_inv hc.le hp]

/-- Absolute homogeneity `lpMean μ p (c * f) = |c| * lpMean μ p f` for `p ≠ 0`. -/
theorem lpMean_const_mul (μ : Measure α) {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : α → ℝ) :
    lpMean μ p (fun x => c * f x) = |c| * lpMean μ p f := by
  rw [lpMean_of_ne_zero μ hp, lpMean_of_ne_zero μ hp]
  have hmul : (fun x => |c * f x| ^ p) = fun x => |c| ^ p * |f x| ^ p :=
    funext fun x => by rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hmul, integral_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) p)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p),
    Real.rpow_rpow_inv (abs_nonneg c) hp]

/-- Reciprocal identity `lpMean μ (-p) (fun x => (f x)⁻¹) = (lpMean μ p f)⁻¹` for positive `f`. -/
theorem lpMean_neg_inv (μ : Measure α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    lpMean μ (-p) (fun x => (f x)⁻¹) = (lpMean μ p f)⁻¹ := by
  by_cases hp : p = 0
  · subst hp
    simp only [neg_zero, lpMean_zero, Real.log_inv, integral_neg, Real.exp_neg]
  · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
    rw [lpMean_of_nonneg μ hnp fun x => (inv_pos.mpr (hf x)).le,
      lpMean_of_nonneg μ hp fun x => (hf x).le]
    have hpow : (fun x => (f x)⁻¹ ^ (-p)) = fun x => f x ^ p :=
      funext fun x => by rw [Real.inv_rpow (hf x).le, Real.rpow_neg (hf x).le, inv_inv]
    rw [hpow, inv_neg, Real.rpow_neg (integral_nonneg fun x => Real.rpow_nonneg (hf x).le p)]

/-- For `p ≠ 0`, `lpMean μ p f` is strictly positive whenever `∫ |f|^p dμ > 0`. -/
theorem lpMean_pos (μ : Measure α) {p : ℝ} (hp : p ≠ 0) {f : α → ℝ}
    (hint : 0 < ∫ x, |f x| ^ p ∂μ) : 0 < lpMean μ p f := by
  rw [lpMean_of_ne_zero μ hp]
  exact Real.rpow_pos_of_pos hint _

/-- `lpMean μ p f` is strictly positive for strictly positive `f` under a probability measure
(with `log f` integrable at `p = 0` and `f ^ p` integrable for `p ≠ 0`). -/
theorem lpMean_pos_of_pos (μ : Measure α) [IsProbabilityMeasure μ] (p : ℝ)
    {f : α → ℝ} (hf : ∀ x, 0 < f x)
    (hlog : p = 0 → Integrable (fun x => Real.log (f x)) μ)
    (hfp : p ≠ 0 → Integrable (fun x => f x ^ p) μ) :
    0 < lpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    rw [lpMean_zero]
    exact Real.exp_pos _
  · refine lpMean_pos μ hp ?_
    simp only [abs_of_pos (hf _)]
    rw [integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg (hf x).le p) (hfp hp)]
    have hsupp : Function.support (fun x => f x ^ p) = Set.univ :=
      Set.eq_univ_of_forall fun x => (Real.rpow_pos_of_pos (hf x) p).ne'
    simp [hsupp]

/-- Pointwise monotonicity of `lpMean` for positive functions and any real exponent `p`. -/
theorem lpMean_mono (μ : Measure α) (p : ℝ) {f g : α → ℝ}
    (hf : ∀ x, 0 < f x) (hfg : ∀ x, f x ≤ g x)
    (hint : if p = 0 then Integrable (fun x => Real.log (f x)) μ ∧
        Integrable (fun x => Real.log (g x)) μ
      else Integrable (fun x => f x ^ p) μ ∧ Integrable (fun x => g x ^ p) μ) :
    lpMean μ p f ≤ lpMean μ p g := by
  have hg : ∀ x, 0 < g x := fun x => (hf x).trans_le (hfg x)
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte] at hint
    rw [lpMean_zero, lpMean_zero]
    exact Real.exp_le_exp.mpr (integral_mono hint.1 hint.2 fun x => Real.log_le_log (hf x) (hfg x))
  · simp only [hp, ↓reduceIte] at hint
    rw [lpMean_of_nonneg μ hp fun x => (hf x).le, lpMean_of_nonneg μ hp fun x => (hg x).le]
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · have hgnn : 0 ≤ ∫ x, g x ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hg x).le p
      rcases hgnn.eq_or_lt with hg0 | hgpos
      · have hae : (fun x => g x ^ p) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hg x).le p) hint.2).mp
            hg0.symm
        have hf0 : ∫ x, f x ^ p ∂μ = 0 := integral_eq_zero_of_ae
          (hae.mono fun x hx => absurd hx (Real.rpow_pos_of_pos (hg x) p).ne')
        rw [← hg0, hf0]
      · have hle : ∫ x, g x ^ p ∂μ ≤ ∫ x, f x ^ p ∂μ :=
          integral_mono hint.2 hint.1 fun x => Real.rpow_le_rpow_of_nonpos (hf x) (hfg x) hneg.le
        exact Real.rpow_le_rpow_of_nonpos hgpos hle (inv_nonpos.mpr hneg.le)
    · have hle : ∫ x, f x ^ p ∂μ ≤ ∫ x, g x ^ p ∂μ :=
        integral_mono hint.1 hint.2 fun x => Real.rpow_le_rpow (hf x).le (hfg x) hpos.le
      exact Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hf x).le p) hle
        (inv_nonneg.mpr hpos.le)

/-- Under a probability measure, `L^q` integrability implies `L^p` integrability for `0 < p ≤ q`. -/
private theorem integrable_rpow_of_pos_le (μ : Measure α) [IsProbabilityMeasure μ] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfq : Integrable (fun x => f x ^ q) μ) : Integrable (fun x => f x ^ p) μ := by
  have hq : 0 < q := hp.trans_le hpq
  have heq : (fun x => f x ^ p) = fun x => (f x ^ q) ^ (p / q) := funext fun x => by
    rw [← Real.rpow_mul (hf x), mul_div_cancel₀ _ hq.ne']
  have hcont : Continuous (fun t : ℝ => t ^ (p / q)) :=
    continuous_id.rpow_const fun _ => Or.inr (div_nonneg hp.le hq.le)
  have hdom : Integrable (fun x => 1 + f x ^ q) μ := (integrable_const (1 : ℝ)).add hfq
  refine hdom.mono' (heq ▸ hcont.comp_aestronglyMeasurable hfq.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf x) p)]
  rcases le_total (f x) 1 with h1 | h1
  · linarith [Real.rpow_le_one (hf x) h1 hp.le, Real.rpow_nonneg (hf x) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 hpq]

/-- Monotonicity of `lpMean` for `0 < p ≤ q` under any probability measure `μ`. -/
theorem lpMean_le_lpMean_of_pos_le (μ : Measure α) [IsProbabilityMeasure μ] {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    lpMean μ p f ≤ lpMean μ q f := by
  have hq : 0 < q := hp.trans_le hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hfp : Integrable (fun x => f x ^ p) μ := integrable_rpow_of_pos_le μ hp hpq hf hfq
  by_cases hA : lpMean μ q f = 0
  · have hq0 : ∫ x, f x ^ q ∂μ = 0 := by
      have h := lpMean_rpow μ hq.ne' f
      simp only [hA, Real.zero_rpow hq.ne', abs_of_nonneg (hf _)] at h
      exact h.symm
    have hae : (fun x => f x ^ q) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (f := fun x => f x ^ q)
        (fun x => Real.rpow_nonneg (hf x) q) hfq).mp hq0
    have hp0 : ∫ x, f x ^ p ∂μ = 0 := integral_eq_zero_of_ae (hae.mono fun x hx => by
      simp [(Real.rpow_eq_zero (hf x) hq.ne').mp hx, Real.zero_rpow hp.ne'])
    rw [lpMean_of_nonneg μ hp.ne' hf, hp0, Real.zero_rpow (inv_ne_zero hp.ne'), hA]
  · have hApos : 0 < lpMean μ q f := lt_of_le_of_ne (lpMean_nonneg μ q f) (Ne.symm hA)
    set A := lpMean μ q f
    have hAq : ∫ x, f x ^ q ∂μ = A ^ q := by
      simpa only [abs_of_nonneg (hf _)] using (lpMean_rpow μ hq.ne' f).symm
    have hpt : ∀ x, (f x / A) ^ p ≤ (p / q) * (f x / A) ^ q + (1 - p / q) := fun x => by
      have hy := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hp.le hq.le)
        (sub_nonneg.mpr ((div_le_one hq).mpr hpq))
        (Real.rpow_nonneg (div_nonneg (hf x) hApos.le) q) zero_le_one (by ring)
      rwa [← Real.rpow_mul (div_nonneg (hf x) hApos.le), mul_div_cancel₀ _ hq.ne',
        Real.one_rpow, mul_one, mul_one] at hy
    have hdiv_p : Integrable (fun x => (f x / A) ^ p) μ := by
      simpa only [Real.div_rpow (hf _) hApos.le] using hfp.div_const (A ^ p)
    have hdiv_q : Integrable (fun x => (f x / A) ^ q) μ := by
      simpa only [Real.div_rpow (hf _) hApos.le] using hfq.div_const (A ^ q)
    have hrhs : Integrable (fun x => (p / q) * (f x / A) ^ q + (1 - p / q)) μ :=
      (hdiv_q.const_mul (p / q)).add (integrable_const _)
    have hint := integral_mono hdiv_p hrhs hpt
    rw [integral_add (hdiv_q.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hint
    have hq_one : ∫ x, (f x / A) ^ q ∂μ = 1 := by
      simp only [Real.div_rpow (hf _) hApos.le, integral_div, hAq,
        div_self (Real.rpow_pos_of_pos hApos q).ne']
    rw [hq_one, mul_one, add_sub_cancel] at hint
    have hp_le : ∫ x, f x ^ p ∂μ ≤ A ^ p := by
      simp only [Real.div_rpow (hf _) hApos.le, integral_div] at hint
      exact (div_le_one (Real.rpow_pos_of_pos hApos p)).mp hint
    rw [lpMean_of_nonneg μ hp.ne' hf]
    exact (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hf x) p) hp_le
      (inv_nonneg.mpr hp.le)).trans_eq (Real.rpow_rpow_inv hApos.le hp.ne')

/-- Geometric mean is bounded above by every positive `L^q` mean (`0 < q`). -/
theorem lpMean_zero_le_of_pos (μ : Measure α) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q)
    {f : α → ℝ} (hf : ∀ x, 0 < f x) (hlog : Integrable (fun x => Real.log (f x)) μ)
    (hfq : Integrable (fun x => f x ^ q) μ) :
    lpMean μ 0 f ≤ lpMean μ q f := by
  set A := lpMean μ q f
  have hApos : 0 < A := lpMean_pos_of_pos μ q hf (fun h => absurd h hq.ne') fun _ => hfq
  have hAq : ∫ x, f x ^ q ∂μ = A ^ q := by
    simpa only [abs_of_pos (hf _)] using (lpMean_rpow μ hq.ne' f).symm
  have hpt : ∀ x, q * (Real.log (f x) - Real.log A) ≤ (f x / A) ^ q - 1 := fun x => by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos (hf x) hApos) q)
    rwa [Real.log_rpow (div_pos (hf x) hApos), Real.log_div (hf x).ne' hApos.ne'] at h
  have hdiv_q : Integrable (fun x => (f x / A) ^ q) μ := by
    simpa only [Real.div_rpow (hf _).le hApos.le] using hfq.div_const (A ^ q)
  have hint := integral_mono ((hlog.sub (integrable_const _)).const_mul q)
    (hdiv_q.sub (integrable_const _)) hpt
  dsimp only [Pi.sub_apply] at hint
  rw [integral_const_mul, integral_sub hlog (integrable_const _), integral_sub hdiv_q
    (integrable_const _), integral_const, integral_const, probReal_univ, one_smul, one_smul]
    at hint
  have hq_one : ∫ x, (f x / A) ^ q ∂μ = 1 := by
    simp only [Real.div_rpow (hf _).le hApos.le, integral_div, hAq,
      div_self (Real.rpow_pos_of_pos hApos q).ne']
  rw [hq_one, sub_self] at hint
  have hle : ∫ x, Real.log (f x) ∂μ ≤ Real.log A := by nlinarith
  rw [lpMean_zero]
  exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hApos)

/-- Monotonicity of `lpMean` across all real exponents `p ≤ q` for positive functions
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem lpMean_le_lpMean_of_le (μ : Measure α) [IsProbabilityMeasure μ] {p q : ℝ} (hpq : p ≤ q)
    {f : α → ℝ} (hf : ∀ x, 0 < f x)
    (hlog : p = 0 ∨ q = 0 → Integrable (fun x => Real.log (f x)) μ)
    (hfp : p < 0 → Integrable (fun x => f x ^ p) μ)
    (hfq : 0 < q → Integrable (fun x => f x ^ q) μ) :
    lpMean μ p f ≤ lpMean μ q f := by
  have hinv_pow (r : ℝ) : (fun x => (f x)⁻¹ ^ (-r)) = fun x => f x ^ r :=
    funext fun x => by rw [Real.inv_rpow (hf x).le, Real.rpow_neg (hf x).le, inv_inv]
  rcases lt_trichotomy p 0 with hpneg | rfl | hppos
  · have hfp' := hfp hpneg
    have hApos := lpMean_pos_of_pos μ p hf (fun h => absurd h hpneg.ne) fun _ => hfp'
    rcases lt_trichotomy q 0 with hqneg | rfl | hqpos
    · have hfq' : Integrable (fun x => f x ^ q) μ := by
        simpa only [hinv_pow] using integrable_rpow_of_pos_le μ (neg_pos.mpr hqneg) (neg_le_neg hpq)
          (fun x => (inv_pos.mpr (hf x)).le) (by simpa only [hinv_pow] using hfp')
      have h := lpMean_le_lpMean_of_pos_le μ (neg_pos.mpr hqneg) (neg_le_neg hpq)
        (fun x => (inv_pos.mpr (hf x)).le) (by simpa only [hinv_pow] using hfp')
      rw [lpMean_neg_inv μ q hf, lpMean_neg_inv μ p hf] at h
      exact (inv_le_inv₀ (lpMean_pos_of_pos μ q hf (by simp [hqneg.ne]) fun _ => hfq') hApos).mp h
    · have hlog_inv : Integrable (fun x => Real.log (f x)⁻¹) μ := by
        simpa only [Real.log_inv] using
          (show Integrable (fun x => -Real.log (f x)) μ from (hlog (Or.inr rfl)).neg)
      have h := lpMean_zero_le_of_pos μ (neg_pos.mpr hpneg) (fun x => inv_pos.mpr (hf x)) hlog_inv
        (by simpa only [hinv_pow] using hfp')
      rw [← neg_zero, lpMean_neg_inv μ 0 hf, lpMean_neg_inv μ p hf] at h
      exact (inv_le_inv₀ (lpMean_pos_of_pos μ 0 hf (fun _ => hlog (.inr rfl)) (by simp)) hApos).mp h
    · have hfq' := hfq hqpos
      set A := lpMean μ p f
      set B := lpMean μ q f
      have hBpos : 0 < B := lpMean_pos_of_pos μ q hf (fun h => absurd h hqpos.ne') fun _ => hfq'
      have hAp : ∫ x, f x ^ p ∂μ = A ^ p := by
        simpa only [abs_of_pos (hf _)] using (lpMean_rpow μ hpneg.ne f).symm
      have hBq : ∫ x, f x ^ q ∂μ = B ^ q := by
        simpa only [abs_of_pos (hf _)] using (lpMean_rpow μ hqpos.ne' f).symm
      let θ := q / (q - p)
      let η := (-p) / (q - p)
      have hqp : 0 < q - p := by linarith
      have hsum : θ + η = 1 := by rw [← add_div, ← sub_eq_add_neg, div_self hqp.ne']
      have hpt (x : α) : (A / B) ^ (q * η) ≤ θ * (f x ^ p / A ^ p) + η * (f x ^ q / B ^ q) := by
        have hy := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hqpos.le hqp.le)
          (div_nonneg (neg_pos.mpr hpneg).le hqp.le)
          (div_nonneg (Real.rpow_nonneg (hf x).le p) (Real.rpow_pos_of_pos hApos p).le)
          (div_nonneg (Real.rpow_nonneg (hf x).le q) (Real.rpow_pos_of_pos hBpos q).le) hsum
        have hmul : A / f x * (f x / B) = A / B := by field_simp [(hf x).ne']
        have hlhs : (f x ^ p / A ^ p) ^ θ * (f x ^ q / B ^ q) ^ η = (A / B) ^ (q * η) := by
          rw [← Real.div_rpow (hf x).le hApos.le, ← Real.div_rpow (hf x).le hBpos.le,
            ← Real.rpow_mul (div_pos (hf x) hApos).le, ← Real.rpow_mul (div_pos (hf x) hBpos).le,
            show p * θ = -(q * η) by ring, Real.rpow_neg (div_pos (hf x) hApos).le,
            ← Real.inv_rpow (div_pos (hf x) hApos).le, inv_div,
            ← Real.mul_rpow (div_pos hApos (hf x)).le (div_pos (hf x) hBpos).le, hmul]
        rwa [hlhs] at hy
      have hrhs : Integrable (fun x => θ * (f x ^ p / A ^ p) + η * (f x ^ q / B ^ q)) μ :=
        ((hfp'.div_const (A ^ p)).const_mul θ).add ((hfq'.div_const (B ^ q)).const_mul η)
      have hint := integral_mono (integrable_const ((A / B) ^ (q * η))) hrhs hpt
      rw [integral_const, probReal_univ, one_smul, integral_add ((hfp'.div_const _).const_mul θ)
        ((hfq'.div_const _).const_mul η), integral_const_mul, integral_const_mul, integral_div,
        integral_div, hAp, hBq, div_self (Real.rpow_pos_of_pos hApos p).ne',
        div_self (Real.rpow_pos_of_pos hBpos q).ne', mul_one, mul_one, hsum] at hint
      by_contra hlt
      push Not at hlt
      linarith [Real.one_lt_rpow ((one_lt_div hBpos).mpr hlt)
        (mul_pos hqpos (div_pos (neg_pos.mpr hpneg) hqp))]
  · rcases hpq.eq_or_lt with rfl | hq
    · exact le_rfl
    · exact lpMean_zero_le_of_pos μ hq hf (hlog (Or.inl rfl)) (hfq hq)
  · exact lpMean_le_lpMean_of_pos_le μ hppos hpq (fun x => (hf x).le) (hfq (hppos.trans_le hpq))

/-! ### Measure-theoretic weighted reverse Hölder inequality -/

/-- **Weighted reverse Hölder inequality for `0 < p < 1`** [MosselOleszkiewiczSen2013, Lemma 5.2,
p. 13]: for any measure `μ`, nonnegative `f`, and positive `g`,
`‖f‖_p ‖g‖_{p'} ≤ ∫ f g dμ`. Here `p' = Real.conjExponent p < 0`. -/
theorem lpMean_mul_lpMean_le_integral_mul_of_pos (μ : Measure α) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hgp' : Integrable (fun x => g x ^ Real.conjExponent p) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    lpMean μ p f * lpMean μ (Real.conjExponent p) g ≤ ∫ x, f x * g x ∂μ := by
  set p' := Real.conjExponent p
  have hp'0 : p' ≠ 0 := conjExponent_ne_zero hp0.ne' hp1.ne
  rcases (lpMean_nonneg μ p f).eq_or_lt with hA | hApos
  · rw [← hA, zero_mul]
    exact integral_nonneg fun x => mul_nonneg (hf x) (hg x).le
  rcases (lpMean_nonneg μ p' g).eq_or_lt with hB | hBpos
  · rw [← hB, mul_zero]
    exact integral_nonneg fun x => mul_nonneg (hf x) (hg x).le
  set A := lpMean μ p f
  set B := lpMean μ p' g
  have hAp : ∫ x, f x ^ p ∂μ = A ^ p := by
    simpa only [abs_of_nonneg (hf _)] using (lpMean_rpow μ hp0.ne' f).symm
  have hBp' : ∫ x, g x ^ p' ∂μ = B ^ p' := by
    simpa only [abs_of_pos (hg _)] using (lpMean_rpow μ hp'0 g).symm
  have hexp : p + p' * (1 - p) = 0 := by
    have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
    simp only [p', Real.conjExponent]
    field_simp [h1]
    ring
  have hpt : ∀ x, (f x / A) ^ p ≤
      p * ((f x * g x) / (A * B)) + (1 - p) * (g x / B) ^ p' := fun x => by
    have hy := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1.le)
      (div_nonneg (mul_nonneg (hf x) (hg x).le) (mul_pos hApos hBpos).le)
      (Real.rpow_nonneg (div_pos (hg x) hBpos).le p') (by ring)
    have hlhs : ((f x * g x) / (A * B)) ^ p * ((g x / B) ^ p') ^ (1 - p) = (f x / A) ^ p := by
      rw [mul_div_mul_comm, Real.mul_rpow (div_nonneg (hf x) hApos.le) (div_pos (hg x) hBpos).le,
        ← Real.rpow_mul (div_pos (hg x) hBpos).le, mul_assoc,
        ← Real.rpow_add (div_pos (hg x) hBpos), hexp, Real.rpow_zero, mul_one]
    rwa [hlhs] at hy
  have h1 : Integrable (fun x => (f x / A) ^ p) μ := by
    simpa only [Real.div_rpow (hf _) hApos.le] using hfp.div_const (A ^ p)
  have h2 : Integrable (fun x => p * ((f x * g x) / (A * B))) μ :=
    (hfg.div_const (A * B)).const_mul p
  have h3 : Integrable (fun x => (1 - p) * (g x / B) ^ p') μ := by
    simpa only [Real.div_rpow (hg _).le hBpos.le] using
      (hgp'.div_const (B ^ p')).const_mul (1 - p)
  have hint := integral_mono h1 (h2.add h3) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add h2 h3, integral_const_mul, integral_const_mul, integral_div] at hint
  have hA_one : ∫ x, (f x / A) ^ p ∂μ = 1 := by
    simp only [Real.div_rpow (hf _) hApos.le, integral_div, hAp,
      div_self (Real.rpow_pos_of_pos hApos p).ne']
  have hB_one : ∫ x, (g x / B) ^ p' ∂μ = 1 := by
    simp only [Real.div_rpow (hg _).le hBpos.le, integral_div, hBp',
      div_self (Real.rpow_pos_of_pos hBpos p').ne']
  rw [hA_one, hB_one, mul_one] at hint
  exact (one_le_div (mul_pos hApos hBpos)).mp (by nlinarith)

/-- **Weighted reverse Hölder inequality for `p < 0`**: for any measure `μ`, positive `f`, and
nonnegative `g`, `‖f‖_p ‖g‖_{p'} ≤ ∫ f g dμ`. Here `p' ∈ (0, 1)`. -/
theorem lpMean_mul_lpMean_le_integral_mul_of_neg (μ : Measure α) {p : ℝ}
    (hp : p < 0) {f g : α → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 ≤ g x)
    (hfp : Integrable (fun x => f x ^ p) μ)
    (hgp' : Integrable (fun x => g x ^ Real.conjExponent p) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    lpMean μ p f * lpMean μ (Real.conjExponent p) g ≤ ∫ x, f x * g x ∂μ := by
  have h1 : p ≠ 1 := by linarith
  have h := lpMean_mul_lpMean_le_integral_mul_of_pos μ (conjExponent_pos_of_neg hp)
    (conjExponent_lt_one_of_lt_one (hp.trans zero_lt_one)) hg hf hgp'
    (by rwa [conjExponent_involutive h1]) (by simpa only [mul_comm] using hfg)
  rw [conjExponent_involutive h1, mul_comm] at h
  simpa only [mul_comm (g _)] using h

/-- **Weighted reverse Hölder inequality at `p = 0`** (geometric mean case):
`‖f‖_0 ‖g‖_0 ≤ ∫ f g dμ` for positive `f` and `g`. -/
theorem lpMean_mul_lpMean_le_integral_mul_zero (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hflog : Integrable (fun x => Real.log (f x)) μ)
    (hglog : Integrable (fun x => Real.log (g x)) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    lpMean μ 0 f * lpMean μ 0 g ≤ ∫ x, f x * g x ∂μ := by
  set c := Real.exp (∫ x, Real.log (f x) ∂μ) * Real.exp (∫ x, Real.log (g x) ∂μ)
  have hc : 0 < c := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlogc : Real.log c = (∫ x, Real.log (f x) ∂μ) + ∫ x, Real.log (g x) ∂μ := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have hpt : ∀ x, 1 + Real.log (f x) + Real.log (g x) - Real.log c ≤ (f x * g x) / c := fun x => by
    have h := Real.add_one_le_exp (Real.log (f x * g x / c))
    rw [Real.exp_log (div_pos (mul_pos (hf x) (hg x)) hc),
      Real.log_div (mul_pos (hf x) (hg x)).ne' hc.ne', Real.log_mul (hf x).ne' (hg x).ne'] at h
    linarith
  have h1 : Integrable (fun x => 1 + Real.log (f x)) μ := (integrable_const (1 : ℝ)).add hflog
  have h2 : Integrable (fun x => 1 + Real.log (f x) + Real.log (g x)) μ := h1.add hglog
  have hlhs_int : Integrable (fun x => 1 + Real.log (f x) + Real.log (g x) - Real.log c) μ :=
    h2.sub (integrable_const _)
  have hint := integral_mono hlhs_int (hfg.div_const c) hpt
  rw [integral_sub h2 (integrable_const _), integral_add h1 hglog,
    integral_add (integrable_const (1 : ℝ)) hflog,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, hlogc, integral_div] at hint
  have h1 : 1 ≤ (∫ x, f x * g x ∂μ) / c := by linarith
  rw [lpMean_zero, lpMean_zero]
  exact (one_le_div hc).mp h1

/-- **Unified weighted reverse Hölder inequality** for all `p < 1` (including `p = 0`) and
positive functions `f`, `g` [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13]. -/
theorem lpMean_mul_lpMean_le_integral_mul (μ : Measure α) [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : p < 1) {f g : α → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hfint : if p = 0 then Integrable (fun x => Real.log (f x)) μ
      else Integrable (fun x => f x ^ p) μ)
    (hgint : if p = 0 then Integrable (fun x => Real.log (g x)) μ
      else Integrable (fun x => g x ^ Real.conjExponent p) μ) :
    lpMean μ p f * lpMean μ (Real.conjExponent p) g ≤ ∫ x, f x * g x ∂μ := by
  rcases lt_trichotomy p 0 with hneg | rfl | hpos
  · simp only [hneg.ne, ↓reduceIte] at hfint hgint
    exact lpMean_mul_lpMean_le_integral_mul_of_neg μ hneg hf (fun x => (hg x).le) hfint hgint hfg
  · simp only [↓reduceIte, conjExponent_zero] at hfint hgint ⊢
    exact lpMean_mul_lpMean_le_integral_mul_zero μ hf hg hfint hgint hfg
  · simp only [hpos.ne', ↓reduceIte] at hfint hgint
    exact lpMean_mul_lpMean_le_integral_mul_of_pos μ hpos hp1 (fun x => (hf x).le) hg
      hfint hgint hfg

end MeasureLpMean

/-! ### Finite-distribution `L^p` mean (`finLpMean`) -/

section FinLpMean

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Generalized **`L^p` mean** on a finite probability space `(α, μ)`
[MosselOleszkiewiczSen2013, Definition 1.1, p. 3]: `(E_μ[|f|^p]) ^ p⁻¹` for `p ≠ 0`, and the
geometric mean `exp (E_μ[log f])` for `p = 0`. -/
noncomputable def finLpMean (μ : FinDist ℝ α) (p : ℝ) (f : α → ℝ) : ℝ :=
  if p = 0 then Real.exp (μ.expect fun x => Real.log (f x))
  else (μ.expect fun x => |f x| ^ p) ^ p⁻¹

/-- At `p = 0`, `finLpMean` is the geometric mean `exp (E_μ[log f])`. -/
@[simp, scoped grind =]
theorem finLpMean_zero (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 0 f = Real.exp (μ.expect fun x => Real.log (f x)) := by simp [finLpMean]

/-- For `p ≠ 0`, `finLpMean` is `(E_μ[|f|^p]) ^ (1 / p)`. -/
@[scoped grind =]
theorem finLpMean_of_ne_zero (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    finLpMean μ p f = (μ.expect fun x => |f x| ^ p) ^ p⁻¹ := by simp [finLpMean, hp]

/-- Bridge between Bochner integration against `μ.toPMF.toMeasure` and `FinDist.expect`. -/
private theorem integral_toPMF_toMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : FinDist ℝ α) (g : α → ℝ) :
    ∫ x, g x ∂μ.toPMF.toMeasure = μ.expect g := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), smul_eq_mul,
    FinDist.toPMF_apply_toReal]

/-- `lpMean` under `μ.toPMF.toMeasure` coincides with `finLpMean μ`. -/
theorem lpMean_toPMF_toMeasure_eq_finLpMean [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : FinDist ℝ α) (p : ℝ) (f : α → ℝ) :
    lpMean μ.toPMF.toMeasure p f = finLpMean μ p f := by
  by_cases hp : p = 0
  · subst hp
    rw [lpMean_zero, finLpMean_zero, integral_toPMF_toMeasure]
  · rw [lpMean_of_ne_zero _ hp, finLpMean_of_ne_zero _ hp, integral_toPMF_toMeasure]

/-- On the uniform finite distribution and `p ≠ 0`, `finLpMean` agrees with `Cslib.lpNorm`. -/
theorem finLpMean_uniform_eq_lpNorm [Nonempty α] {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    finLpMean (FinDist.uniform ℝ α) p f = Cslib.lpNorm p f := by
  rw [finLpMean_of_ne_zero _ hp, FinDist.expect_uniform, Cslib.lpNorm,
    Fintype.expect_eq_sum_div_card]

/-- For a nonnegative function and `p ≠ 0`, `finLpMean` needs no absolute values. -/
theorem finLpMean_of_nonneg (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : finLpMean μ p f = (μ.expect fun x => f x ^ p) ^ p⁻¹ := by
  simp only [finLpMean_of_ne_zero μ hp, abs_of_nonneg (hf _)]

/-- `finLpMean` is always nonnegative. -/
theorem finLpMean_nonneg (μ : FinDist ℝ α) (p : ℝ) (f : α → ℝ) : 0 ≤ finLpMean μ p f := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_nonneg _ p f

scoped grind_pattern finLpMean_nonneg => finLpMean μ p f

/-- Expectation of a strictly positive function under any `FinDist ℝ α` is strictly positive. -/
private theorem expect_pos_of_pos (μ : FinDist ℝ α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < μ.expect f := by
  have hex : ∃ x, 0 < μ.pmf x := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x, μ.pmf x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (μ.nonneg x)
    linarith [μ.sum_eq_one]
  obtain ⟨x₀, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ => mul_nonneg (μ.nonneg x) (hf x).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hf x₀)⟩

/-- `finLpMean` of a strictly positive function is strictly positive for every `p ∈ ℝ`. -/
theorem finLpMean_pos (μ : FinDist ℝ α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    0 < finLpMean μ p f := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_pos_of_pos _ p hf (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)

/-- `finLpMean` of a positive constant is that constant. -/
@[simp]
theorem finLpMean_const (μ : FinDist ℝ α) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    finLpMean μ p (fun _ => c) = c := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_const _ p hc

/-- At `p = 1`, `finLpMean` is `E_μ[|f|]`. -/
@[simp, scoped grind =]
theorem finLpMean_one (μ : FinDist ℝ α) (f : α → ℝ) :
    finLpMean μ 1 f = μ.expect fun x => |f x| := by
  simp [finLpMean_of_ne_zero μ one_ne_zero]

/-- Raising `finLpMean μ p f` to the `p`-th power recovers `E_μ[|f|^p]` for `p ≠ 0`. -/
theorem finLpMean_rpow (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    finLpMean μ p f ^ p = μ.expect fun x => |f x| ^ p := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, lpMean_rpow _ hp, integral_toPMF_toMeasure]

/-- For `0 < p`, `finLpMean` of a set indicator is its probability to the power `p⁻¹`. -/
theorem finLpMean_indicator_one (μ : FinDist ℝ α) {p : ℝ} (hp : 0 < p) (A : Set α) :
    finLpMean μ p (A.indicator 1) = (μ.prob (· ∈ A)) ^ p⁻¹ := by
  classical
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean,
    lpMean_indicator_one _ hp (show MeasurableSet A from trivial) (measure_ne_top _ A)]
  congr 1
  rw [← integral_indicator_one (show MeasurableSet A from trivial), integral_toPMF_toMeasure,
    μ.prob_eq_expect_ite (· ∈ A)]
  exact μ.expect_congr fun x => by by_cases hx : x ∈ A <;> simp [hx]

/-- Positive homogeneity `finLpMean μ p (c * f) = c * finLpMean μ p f` for `c > 0`, `f > 0`. -/
theorem finLpMean_const_mul_of_pos (μ : FinDist ℝ α) (p : ℝ) {c : ℝ} (hc : 0 < c) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean μ p (fun x => c * f x) = c * finLpMean μ p f := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_const_mul_of_pos _ p hc fun _ => ⟨hf, Integrable.of_finite⟩

/-- Absolute homogeneity `finLpMean μ p (c * f) = |c| * finLpMean μ p f` for `p ≠ 0`. -/
theorem finLpMean_const_mul (μ : FinDist ℝ α) {p : ℝ} (hp : p ≠ 0) (c : ℝ) (f : α → ℝ) :
    finLpMean μ p (fun x => c * f x) = |c| * finLpMean μ p f := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_const_mul _ hp c f

/-- Reciprocal identity `finLpMean μ (-p) (f⁻¹) = (finLpMean μ p f)⁻¹` for positive `f`. -/
theorem finLpMean_neg_inv (μ : FinDist ℝ α) (p : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ (-p) (fun x => (f x)⁻¹) = (finLpMean μ p f)⁻¹ := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_neg_inv _ p hf

/-- Pointwise monotonicity of `finLpMean` for positive functions and any real exponent `p`. -/
theorem finLpMean_mono (μ : FinDist ℝ α) (p : ℝ) {f g : α → ℝ} (hf : ∀ x, 0 < f x)
    (hfg : ∀ x, f x ≤ g x) : finLpMean μ p f ≤ finLpMean μ p g := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_mono _ p hf hfg (by split_ifs <;> exact ⟨Integrable.of_finite, Integrable.of_finite⟩)

/-- On a product distribution `μ.prod ν`, `finLpMean` equals the iterated `finLpMean`. -/
theorem finLpMean_prod (μ : FinDist ℝ α) (ν : FinDist ℝ β) (p : ℝ) (f : α × β → ℝ) :
    finLpMean (μ.prod ν) p f = finLpMean μ p (fun a => finLpMean ν p (fun b => f (a, b))) := by
  by_cases hp : p = 0
  · subst hp
    simp only [finLpMean_zero, Real.log_exp, FinDist.expect_prod]
  · rw [finLpMean_of_ne_zero _ hp, finLpMean_of_ne_zero _ hp, FinDist.expect_prod]
    congr 1
    refine μ.expect_congr fun a => ?_
    rw [abs_of_nonneg (finLpMean_nonneg ν p _), finLpMean_rpow ν hp]

/-- Monotonicity of `finLpMean` in the exponent `p ≤ q` for positive functions
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem finLpMean_le_finLpMean_of_le (μ : FinDist ℝ α) {p q : ℝ} (hpq : p ≤ q) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : finLpMean μ p f ≤ finLpMean μ q f := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean]
  exact lpMean_le_lpMean_of_le _ hpq hf (fun _ => Integrable.of_finite)
    (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)

/-- Continuity of `p ↦ finLpMean μ p f` at `p = 0` for strictly positive `f`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem tendsto_finLpMean_zero (μ : FinDist ℝ α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    Tendsto (fun p => finLpMean μ p f) (𝓝 0) (𝓝 (finLpMean μ 0 f)) := by
  set M : ℝ → ℝ := fun p => μ.expect fun x => f x ^ p
  have hM0 : M 0 = 1 := by simp [M, μ.expect_const]
  have hM_deriv : HasDerivAt M (μ.expect fun x => Real.log (f x)) 0 :=
    HasDerivAt.fun_sum fun x _ => by
      have hr : HasDerivAt (fun p : ℝ => f x ^ p) (Real.log (f x)) 0 := by
        simpa [Real.rpow_zero] using (hasDerivAt_id' (0 : ℝ)).const_rpow (hf x)
      exact hr.const_mul (μ.pmf x)
  have hlogM : HasDerivAt (fun p => Real.log (M p)) (μ.expect fun x => Real.log (f x)) 0 := by
    have h := hM_deriv.log (hM0.symm ▸ one_ne_zero)
    simpa only [hM0, div_one] using h
  have hslope : Tendsto (fun p => Real.log (M p) / p) (𝓝[≠] 0)
      (𝓝 (μ.expect fun x => Real.log (f x))) := by
    have h := hlogM.tendsto_slope_zero
    refine h.congr' (Eventually.of_forall fun p => ?_)
    simp only [zero_add, hM0, Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hexp : Tendsto (fun p => Real.exp (Real.log (M p) / p)) (𝓝[≠] 0)
      (𝓝 (finLpMean μ 0 f)) := by
    rw [finLpMean_zero]
    exact (Real.continuous_exp.tendsto _).comp hslope
  have hne : Tendsto (fun p => finLpMean μ p f) (𝓝[≠] 0) (𝓝 (finLpMean μ 0 f)) := by
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : p ≠ 0 := hp
    have hMp : 0 < M p := expect_pos_of_pos μ fun x => Real.rpow_pos_of_pos (hf x) p
    rw [finLpMean_of_nonneg μ hp0 fun x => (hf x).le, Real.rpow_def_of_pos hMp, div_eq_mul_inv]
  exact continuousAt_iff_punctured_nhds.mpr hne

/-- `p ↦ finLpMean μ p f` is continuous on all of `ℝ` for strictly positive `f`
[MosselOleszkiewiczSen2013, Section 1.2, p. 3]. -/
theorem continuous_finLpMean (μ : FinDist ℝ α) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    Continuous (fun p => finLpMean μ p f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp₀ : p₀ = 0
  · subst hp₀
    exact tendsto_finLpMean_zero μ hf
  · have hM : Continuous (fun p : ℝ => μ.expect fun x => f x ^ p) :=
      continuous_finsetSum Finset.univ fun x _ =>
        continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl (hf x).ne')
    have hMpos : 0 < μ.expect (fun x => f x ^ p₀) :=
      expect_pos_of_pos μ fun x => Real.rpow_pos_of_pos (hf x) p₀
    have hcont : ContinuousAt (fun p => (μ.expect fun x => f x ^ p) ^ p⁻¹) p₀ :=
      hM.continuousAt.rpow (continuousAt_inv₀ hp₀) (Or.inl hMpos.ne')
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hp₀] with p hp
    exact (finLpMean_of_nonneg μ hp fun x => (hf x).le).symm

/-! ### Finite reverse Hölder inequality and variational duality -/

/-- **Finite weighted reverse Hölder inequality for `0 < p < 1`**:
`‖f‖_p ‖g‖_{p'} ≤ E_μ[f g]` for nonnegative `f` and positive `g`. -/
theorem finLpMean_mul_finLpMean_le_expect_mul_of_pos (μ : FinDist ℝ α) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x) :
    finLpMean μ p f * finLpMean μ (Real.conjExponent p) g ≤ μ.expect fun x => f x * g x := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean,
    ← integral_toPMF_toMeasure]
  exact lpMean_mul_lpMean_le_integral_mul_of_pos _ hp0 hp1 hf hg Integrable.of_finite
    Integrable.of_finite Integrable.of_finite

/-- **Finite weighted reverse Hölder inequality for all `p < 1`** (including `p = 0`) and positive
`f`, `g` [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13]. -/
theorem finLpMean_mul_finLpMean_le_expect_mul (μ : FinDist ℝ α) {p : ℝ} (hp1 : p < 1)
    {f g : α → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    finLpMean μ p f * finLpMean μ (Real.conjExponent p) g ≤ μ.expect fun x => f x * g x := by
  let _ : MeasurableSpace α := ⊤
  rw [← lpMean_toPMF_toMeasure_eq_finLpMean, ← lpMean_toPMF_toMeasure_eq_finLpMean,
    ← integral_toPMF_toMeasure]
  exact lpMean_mul_lpMean_le_integral_mul _ hp1 hf hg Integrable.of_finite
    (by split_ifs <;> exact Integrable.of_finite) (by split_ifs <;> exact Integrable.of_finite)

/-- **Variational infimum duality** [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13; Borell1982]:
for all `p < 1` (including `p = 0`) and positive `f`, `‖f‖_p` is the least value of `E_μ[f g]` over
positive `g` with `‖g‖_{p'} ≥ 1`, attained at `g x = (f x / ‖f‖_p) ^ (p - 1)`. -/
theorem finLpMean_isLeast_expect_mul (μ : FinDist ℝ α) {p : ℝ} (hp1 : p < 1) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    IsLeast {c : ℝ | ∃ g : α → ℝ, (∀ x, 0 < g x) ∧ 1 ≤ finLpMean μ (Real.conjExponent p) g ∧
      c = μ.expect fun x => f x * g x} (finLpMean μ p f) := by
  set A := finLpMean μ p f
  have hA : 0 < A := finLpMean_pos μ p hf
  have hAp (hp0 : p ≠ 0) : μ.expect (fun x => f x ^ p) = A ^ p := by
    simpa only [abs_of_pos (hf _)] using (finLpMean_rpow μ hp0 f).symm
  set g₀ : α → ℝ := fun x => (f x / A) ^ (p - 1)
  have hg₀ : ∀ x, 0 < g₀ x := fun x => Real.rpow_pos_of_pos (div_pos (hf x) hA) _
  refine ⟨⟨g₀, hg₀, ?_, ?_⟩, ?_⟩
  · by_cases hp0 : p = 0
    · subst hp0
      have hlog : (fun x => Real.log (g₀ x)) = fun x => Real.log A - Real.log (f x) :=
        funext fun x => by
          simp only [g₀, zero_sub, Real.rpow_neg_one, Real.log_inv,
            Real.log_div (hf x).ne' hA.ne']
          ring
      rw [conjExponent_zero, finLpMean_zero, hlog, μ.expect_sub, μ.expect_const]
      have hlogA : Real.log A = μ.expect fun x => Real.log (f x) := by
        simp [A, finLpMean_zero]
      rw [hlogA, sub_self, Real.exp_zero]
    · have hp'0 : Real.conjExponent p ≠ 0 := conjExponent_ne_zero hp0 hp1.ne
      have hpow : (fun x => g₀ x ^ Real.conjExponent p) = fun x => f x ^ p / A ^ p :=
        funext fun x => by
          dsimp only [g₀]
          rw [← Real.rpow_mul (div_pos (hf x) hA).le, Real.conjExponent,
            mul_div_cancel₀ _ (sub_ne_zero.mpr hp1.ne), Real.div_rpow (hf x).le hA.le]
      rw [finLpMean_of_nonneg μ hp'0 fun x => (hg₀ x).le, hpow]
      have hexp : (μ.expect fun x => f x ^ p / A ^ p) = 1 := by
        simp only [div_eq_mul_inv, μ.expect_mul_const, hAp hp0,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hA p).ne']
      rw [hexp, Real.one_rpow]
  · by_cases hp0 : p = 0
    · subst hp0
      have hpt : (fun x => f x * g₀ x) = fun _ => A := funext fun x => by
        simp only [g₀, zero_sub, Real.rpow_neg_one, inv_div]
        field_simp [(hf x).ne']
      rw [hpt, μ.expect_const]
    · have hpt : (fun x => f x * g₀ x) = fun x => A * (f x ^ p / A ^ p) := funext fun x => by
        have h1 : f x * (f x / A) ^ (p - 1) = A * ((f x / A) * (f x / A) ^ (p - 1)) := by
          field_simp [hA.ne']
        dsimp only [g₀]
        rw [h1, ← Real.rpow_one_add' (div_pos (hf x) hA).le
          (by simpa only [add_sub_cancel] using hp0),
          add_sub_cancel, Real.div_rpow (hf x).le hA.le]
      rw [hpt, μ.expect_const_mul]
      simp only [div_eq_mul_inv, μ.expect_mul_const, hAp hp0,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hA p).ne', mul_one]
  · rintro c ⟨g, hg, hg1, rfl⟩
    calc finLpMean μ p f = finLpMean μ p f * 1 := (mul_one _).symm
      _ ≤ finLpMean μ p f * finLpMean μ (Real.conjExponent p) g :=
          mul_le_mul_of_nonneg_left hg1 (finLpMean_nonneg μ p f)
      _ ≤ μ.expect fun x => f x * g x := finLpMean_mul_finLpMean_le_expect_mul μ hp1 hf hg

/-- Infimum form of variational duality [MosselOleszkiewiczSen2013, Lemma 5.2, p. 13]:
`‖f‖_p = sInf {E_μ[f g] | g > 0, ‖g‖_{p'} ≥ 1}` for all `p < 1` and positive `f`. -/
theorem finLpMean_eq_sInf_expect_mul (μ : FinDist ℝ α) {p : ℝ} (hp1 : p < 1) {f : α → ℝ}
    (hf : ∀ x, 0 < f x) :
    finLpMean μ p f =
      sInf {c : ℝ | ∃ g : α → ℝ, (∀ x, 0 < g x) ∧ 1 ≤ finLpMean μ (Real.conjExponent p) g ∧
        c = μ.expect fun x => f x * g x} :=
  (finLpMean_isLeast_expect_mul μ hp1 hf).csInf_eq.symm

/-! ### Reverse Minkowski inequalities -/

/-- **Weighted reverse Minkowski inequality** [MosselOleszkiewiczSen2013, Section 5, pp. 13-14;
from Lemma 5.2]: for all `p ≤ 1` (including `p = 0`, `p < 0`, and `p = 1`) and positive
`F : α → β → ℝ`, `E_ν[‖F(·, y)‖_{L^p(μ)}] ≤ ‖E_ν[F(·, y)]‖_{L^p(μ)}`. -/
theorem expect_finLpMean_le_finLpMean_expect (μ : FinDist ℝ α) (ν : FinDist ℝ β) {p : ℝ}
    (hp1 : p ≤ 1) {F : α → β → ℝ} (hF : ∀ x y, 0 < F x y) :
    ν.expect (fun y => finLpMean μ p (fun x => F x y)) ≤
      finLpMean μ p (fun x => ν.expect fun y => F x y) := by
  have havg : ∀ x, 0 < ν.expect fun y => F x y := fun x => expect_pos_of_pos ν (hF x)
  rcases hp1.eq_or_lt with rfl | hlt
  · simp only [finLpMean_one, abs_of_pos (hF _ _), abs_of_pos (havg _)]
    simp only [FinDist.expect, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
  obtain ⟨⟨g, hg, hg1, hEq⟩, _⟩ := finLpMean_isLeast_expect_mul μ hlt havg
  rw [hEq]
  have hswap : μ.expect (fun x => (ν.expect fun y => F x y) * g x) =
      ν.expect fun y => μ.expect fun x => F x y * g x := by
    simp only [FinDist.expect, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hswap]
  refine ν.expect_mono fun y => ?_
  calc finLpMean μ p (fun x => F x y)
      = finLpMean μ p (fun x => F x y) * 1 := (mul_one _).symm
    _ ≤ finLpMean μ p (fun x => F x y) * finLpMean μ (Real.conjExponent p) g :=
        mul_le_mul_of_nonneg_left hg1 (finLpMean_nonneg μ p _)
    _ ≤ μ.expect fun x => F x y * g x :=
        finLpMean_mul_finLpMean_le_expect_mul μ hlt (fun x => hF x y) hg

/-- **Binary reverse Minkowski inequality** for `p ≤ 1` and positive `f`, `g`:
`‖f‖_p + ‖g‖_p ≤ ‖f + g‖_p`. -/
theorem finLpMean_add_ge (μ : FinDist ℝ α) {p : ℝ} (hp1 : p ≤ 1) {f g : α → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    finLpMean μ p f + finLpMean μ p g ≤ finLpMean μ p (fun x => f x + g x) := by
  let ν : FinDist ℝ Bool := FinDist.uniform ℝ Bool
  let F : α → Bool → ℝ := fun x b => if b then 2 * f x else 2 * g x
  have hF : ∀ x b, 0 < F x b := fun x b => by cases b <;> dsimp [F] <;> positivity [hf x, hg x]
  have h := expect_finLpMean_le_finLpMean_expect μ ν hp1 hF
  have hlhs : ν.expect (fun b => finLpMean μ p (fun x => F x b)) =
      finLpMean μ p f + finLpMean μ p g := by
    rw [FinDist.expect_uniform, Fintype.sum_bool]
    simp only [F, ↓reduceIte, Bool.false_eq_true, finLpMean_const_mul_of_pos μ p two_pos hf,
      finLpMean_const_mul_of_pos μ p two_pos hg, Fintype.card_bool, Nat.cast_ofNat]
    ring
  have hrhs : (fun x => ν.expect fun b => F x b) = fun x => f x + g x := funext fun x => by
    rw [FinDist.expect_uniform, Fintype.sum_bool]
    simp only [F, ↓reduceIte, Bool.false_eq_true, Fintype.card_bool, Nat.cast_ofNat]
    ring
  rwa [hlhs, hrhs] at h

/-- Power-scaling identity for `finLpMean`: for any `p, r ∈ ℝ` (including `p = 0` or `r = 0`) and
positive `f`, `‖f ^ p‖_r = ‖f‖_{p * r} ^ p`. -/
theorem finLpMean_rpow_apply (μ : FinDist ℝ α) (p r : ℝ) {f : α → ℝ} (hf : ∀ x, 0 < f x) :
    finLpMean μ r (fun x => f x ^ p) = finLpMean μ (p * r) f ^ p := by
  by_cases hp : p = 0
  · subst hp
    simp [finLpMean_const μ r one_pos]
  by_cases hr : r = 0
  · subst hr
    rw [mul_zero, finLpMean_zero, finLpMean_zero, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp]
    simp only [Real.log_rpow (hf _)]
    rw [μ.expect_const_mul, mul_comm]
  · have hpr : p * r ≠ 0 := mul_ne_zero hp hr
    rw [finLpMean_of_nonneg μ hr fun x => (Real.rpow_pos_of_pos (hf x) p).le,
      finLpMean_of_nonneg μ hpr fun x => (hf x).le,
      ← Real.rpow_mul (expect_pos_of_pos μ fun x => Real.rpow_pos_of_pos (hf x) (p * r)).le]
    have hpow : (fun x => (f x ^ p) ^ r) = fun x => f x ^ (p * r) :=
      funext fun x => (Real.rpow_mul (hf x).le p r).symm
    rw [hpow]
    congr 1
    field_simp [hp, hr]

/-- **Mixed-norm reverse Minkowski swap inequality** for all `q ≤ p` in `ℝ` and positive
`F : α → β → ℝ` [MosselOleszkiewiczSen2013, Section 5, p. 14; used in Lemma 5.4]:
`‖y ↦ ‖F(·, y)‖_{L^p(μ)}‖_{L^q(ν)} ≥ ‖x ↦ ‖F(x, ·)‖_{L^q(ν)}‖_{L^p(μ)}`. -/
theorem finLpMean_finLpMean_le (μ : FinDist ℝ α) (ν : FinDist ℝ β) {p q : ℝ} (hqp : q ≤ p)
    {F : α → β → ℝ} (hF : ∀ x y, 0 < F x y) :
    finLpMean μ p (fun x => finLpMean ν q (fun y => F x y)) ≤
      finLpMean ν q (fun y => finLpMean μ p (fun x => F x y)) := by
  rcases hqp.eq_or_lt with rfl | hlt
  · rw [← finLpMean_prod μ ν q (fun z : α × β => F z.1 z.2),
      ← finLpMean_prod ν μ q (fun z : β × α => F z.2 z.1)]
    have hcomm (g : α × β → ℝ) : (μ.prod ν).expect g = (ν.prod μ).expect fun z => g (z.2, z.1) := by
      rw [FinDist.expect_prod, FinDist.expect_prod]
      simp only [FinDist.expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    by_cases hq0 : q = 0
    · subst hq0
      simp only [finLpMean_zero, hcomm, le_rfl]
    · simp only [finLpMean_of_ne_zero _ hq0, hcomm, le_rfl]
  · have hL := finLpMean_pos μ p fun x => finLpMean_pos ν q (hF x)
    have hR := finLpMean_pos ν q fun y => finLpMean_pos μ p fun x => hF x y
    by_cases hppos : 0 < p
    · have h := expect_finLpMean_le_finLpMean_expect ν μ ((div_lt_one hppos).mpr hlt).le
        (F := fun y x => F x y ^ p) fun y x => Real.rpow_pos_of_pos (hF x y) p
      have hlhs : (μ.expect fun x => finLpMean ν (q / p) (fun y => F x y ^ p)) =
          (finLpMean μ p fun x => finLpMean ν q fun y => F x y) ^ p := by
        rw [finLpMean_rpow μ hppos.ne']
        refine μ.expect_congr fun x => ?_
        rw [finLpMean_rpow_apply ν p (q / p) (hF x), mul_div_cancel₀ _ hppos.ne',
          abs_of_pos (finLpMean_pos ν q (hF x))]
      have hrhs : finLpMean ν (q / p) (fun y => μ.expect fun x => F x y ^ p) =
          (finLpMean ν q fun y => finLpMean μ p fun x => F x y) ^ p := by
        have hinner : (fun y => μ.expect fun x => F x y ^ p) =
            fun y => (finLpMean μ p fun x => F x y) ^ p := funext fun y => by
          simpa only [abs_of_pos (hF _ y)] using (finLpMean_rpow μ hppos.ne' fun x => F x y).symm
        rw [hinner, finLpMean_rpow_apply ν p (q / p) fun y => finLpMean_pos μ p fun x => hF x y,
          mul_div_cancel₀ _ hppos.ne']
      rw [hlhs, hrhs] at h
      have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hL p).le h (inv_nonneg.mpr hppos.le)
      rwa [Real.rpow_rpow_inv hL.le hppos.ne', Real.rpow_rpow_inv hR.le hppos.ne'] at h2
    · have hqneg : q < 0 := lt_of_lt_of_le hlt (not_lt.mp hppos)
      have h := expect_finLpMean_le_finLpMean_expect μ ν ((div_lt_one_of_neg hqneg).mpr hlt).le
        (F := fun x y => F x y ^ q) fun x y => Real.rpow_pos_of_pos (hF x y) q
      have hlhs : (ν.expect fun y => finLpMean μ (p / q) (fun x => F x y ^ q)) =
          (finLpMean ν q fun y => finLpMean μ p fun x => F x y) ^ q := by
        rw [finLpMean_rpow ν hqneg.ne]
        refine ν.expect_congr fun y => ?_
        rw [finLpMean_rpow_apply μ q (p / q) fun x => hF x y,
          mul_div_cancel₀ _ hqneg.ne, abs_of_pos (finLpMean_pos μ p fun x => hF x y)]
      have hrhs : finLpMean μ (p / q) (fun x => ν.expect fun y => F x y ^ q) =
          (finLpMean μ p fun x => finLpMean ν q fun y => F x y) ^ q := by
        have hinner : (fun x => ν.expect fun y => F x y ^ q) =
            fun x => (finLpMean ν q fun y => F x y) ^ q := funext fun x => by
          simpa only [abs_of_pos (hF x _)] using (finLpMean_rpow ν hqneg.ne (F x)).symm
        rw [hinner, finLpMean_rpow_apply μ q (p / q) fun x => finLpMean_pos ν q (hF x),
          mul_div_cancel₀ _ hqneg.ne]
      rw [hlhs, hrhs] at h
      have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR q) h
        (inv_lt_zero.mpr hqneg).le
      rwa [Real.rpow_rpow_inv hL.le hqneg.ne, Real.rpow_rpow_inv hR.le hqneg.ne] at h2

end FinLpMean

/-! ### Boundary and non-vacuity examples -/

section Examples

private noncomputable def asymTwoDist : FinDist ℝ Bool where
  pmf b := if b then 1 / 4 else 3 / 4
  nonneg b := by cases b <;> norm_num
  sum_eq_one := by norm_num [Fintype.sum_bool]

/-- Boundary check: `finLpMean` at `p = 0` and `p = -1` on a constant function equals that
constant, and on a non-constant function on an asymmetric two-point space is nondecreasing from
`p = -1` to `p = 0` to `p = 1/2`. -/
private example : finLpMean asymTwoDist 0 (fun _ => (3 : ℝ)) = 3 ∧
    finLpMean asymTwoDist (-1) (fun _ => (3 : ℝ)) = 3 :=
  ⟨finLpMean_const asymTwoDist 0 (by norm_num), finLpMean_const asymTwoDist (-1) (by norm_num)⟩

private example :
    finLpMean asymTwoDist (-1) (fun b => if b then 1 else 4) ≤
      finLpMean asymTwoDist 0 (fun b => if b then 1 else 4) ∧
    finLpMean asymTwoDist 0 (fun b => if b then 1 else 4) ≤
      finLpMean asymTwoDist (1 / 2) (fun b => if b then 1 else 4) := by
  have hf : ∀ b : Bool, 0 < (if b then (1 : ℝ) else 4) := fun b => by cases b <;> norm_num
  exact ⟨finLpMean_le_finLpMean_of_le asymTwoDist (by norm_num) hf,
    finLpMean_le_finLpMean_of_le asymTwoDist (by norm_num) hf⟩

/-- Non-vacuity check: reverse Hölder inequality holds for `p = 1/2` (`p' = -1`) and `p = 0`
(`p' = 0`) on an asymmetric two-point space with non-constant positive functions. -/
private example :
    finLpMean asymTwoDist (1 / 2) (fun b => if b then 1 else 4) *
      finLpMean asymTwoDist (Real.conjExponent (1 / 2)) (fun b => if b then 2 else 1) ≤
      asymTwoDist.expect fun b => (if b then (1 : ℝ) else 4) * (if b then 2 else 1) :=
  finLpMean_mul_finLpMean_le_expect_mul asymTwoDist (by norm_num)
    (fun b => by cases b <;> norm_num) (fun b => by cases b <;> norm_num)

private example :
    finLpMean asymTwoDist 0 (fun b => if b then 1 else 4) *
      finLpMean asymTwoDist 0 (fun b => if b then 2 else 1) ≤
      asymTwoDist.expect fun b => (if b then (1 : ℝ) else 4) * (if b then 2 else 1) := by
  simpa only [conjExponent_zero] using finLpMean_mul_finLpMean_le_expect_mul asymTwoDist zero_lt_one
    (fun b => by cases b <;> norm_num) (fun b => by cases b <;> norm_num)

end Examples

end Cslib.Probability.ReverseHypercontractivity
