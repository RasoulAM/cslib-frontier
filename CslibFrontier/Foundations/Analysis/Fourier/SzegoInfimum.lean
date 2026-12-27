/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-!
# Szegő's infimum

For a nonnegative integrable weight `w` on a circle, consider the weighted mean square
`∫ ‖A z‖ ^ 2 * w z` over all complex polynomials `A` with constant coefficient one. Szegő's theorem
says that the infimum is the geometric mean `exp (∫ log w)` of the weight if `log w` is integrable
and `w` is positive almost everywhere, and zero otherwise.

## Main definitions

* `Cslib.ForMathlib.Szego.infimum`: the infimum of the weighted mean squares.

## Main results

* `Cslib.ForMathlib.Szego.infimum_eq`: the infimum is the geometric mean of the weight.
* `Cslib.ForMathlib.Szego.infimum_pos_iff`: the infimum is positive exactly if the weight is
  positive almost everywhere and has an integrable logarithm.

The mean of `log ‖A‖` for a polynomial `A` without zeros in the open unit disc is
`Cslib.ForMathlib.Szego.integral_log_norm_eval`.

## Proof outline

The lower bound is Jensen's inequality for the exponential function, since the mean of `log ‖A‖` is
the logarithm of the Mahler measure of `A`, which is not negative. For the upper bound, the
truncated exponential series of a polynomial `-q` with `q 0 = 0` are admissible, so the infimum is
at most `∫ exp (-2 * re q) * w`. Real parts of polynomials are uniformly dense in the continuous
functions, which gives the bound `exp (∫ h) * ∫ exp (-h) * w` for continuous `h`. The logarithms of
continuous functions close to `w + ε` then give the bound `exp (∫ log (w + ε))`. For `ε → 0`, it
gives the theorem by dominated convergence, and the case of the infimum zero by Fatou's lemma.

## References

* [N. H. Bingham, *Szegő's theorem and its probabilistic descendants*][Bingham2012], §3, Theorem 3
-/

public section

open AddCircle (haarAddCircle toCircle)
open Filter MeasureTheory Polynomial Real Set
open scoped ComplexConjugate ENNReal Topology

namespace Cslib.ForMathlib

namespace Szego

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private theorem continuous_eval (A : ℂ[X]) :
    Continuous fun x : AddCircle T => A.eval (x.toCircle : ℂ) := by
  fun_prop

/-- The mean over the circle, in terms of Mathlib's circle average. -/
private theorem integral_toCircle (g : ℂ → ℝ) :
    ∫ x : AddCircle T, g (x.toCircle) ∂haarAddCircle = circleAverage g 0 1 := by
  have hT0 := hT.out
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0, zero_add,
    circleAverage_def]
  have h : ∀ x : ℝ, g (toCircle (x : AddCircle T)) = g (circleMap 0 1 (2 * π / T * x)) := by
    intro x
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap, zero_add, Complex.ofReal_one,
      one_mul]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => g (circleMap 0 1 θ))
    (by positivity : 2 * π / T ≠ 0), mul_zero, div_mul_cancel₀ _ hT0.ne', smul_smul]
  congr 1; field_simp

/-- The logarithm of the absolute value of a polynomial is integrable over the circle. -/
theorem integrable_log_norm_eval (A : ℂ[X]) :
    Integrable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) haarAddCircle := by
  have hT0 := hT.out
  have hm : AEStronglyMeasurable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) volume :=
    (measurable_log.comp (by fun_prop : Continuous fun x : AddCircle T =>
      ‖A.eval (x.toCircle : ℂ)‖).measurable).aestronglyMeasurable
  have h : Integrable (fun x : AddCircle T => log ‖A.eval (x.toCircle : ℂ)‖) volume := by
    rw [← (AddCircle.measurePreserving_mk T 0).integrable_comp hm, zero_add]
    have := (intervalIntegrable_mahlerMeasure (p := A)).comp_mul_left (c := 2 * π / T)
    rw [zero_div, div_div_cancel₀ (by positivity : 2 * π ≠ 0),
      intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le] at this
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Function.comp_apply]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap, zero_add, Complex.ofReal_one,
      one_mul]
  rw [AddCircle.volume_eq_smul_haarAddCircle] at h
  exact (integrable_smul_measure (by simpa using hT0) ENNReal.ofReal_ne_top).1 h

/-- The mean of `log ‖A‖` for a polynomial without zeros in the open unit disc. -/
theorem integral_log_norm_eval {A : ℂ[X]} (hA : ∀ z : ℂ, ‖z‖ < 1 → A.eval z ≠ 0) :
    ∫ x : AddCircle T, log ‖A.eval (x.toCircle : ℂ)‖ ∂haarAddCircle = log ‖A.coeff 0‖ := by
  have hA0 : A ≠ 0 := by rintro rfl; simpa using hA 0 (by simp)
  rw [integral_toCircle fun z => log ‖A.eval z‖, ← logMahlerMeasure_def,
    logMahlerMeasure_eq_log_MahlerMeasure, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    (IsAlgClosed.splits A).coeff_zero_eq_leadingCoeff_mul_prod_roots]
  congr 1
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  congr 1
  rw [show ‖A.roots.prod‖ = (A.roots.map fun a => ‖a‖).prod from
    map_multiset_prod (normHom : ℂ →*₀ ℝ) _]
  exact congrArg _ (Multiset.map_congr rfl fun a ha =>
    max_eq_right (not_lt.1 fun h => hA a h ((mem_roots hA0).1 ha)))

/-- A nonzero polynomial has no zeros almost everywhere on the circle. -/
theorem ae_eval_ne_zero {A : ℂ[X]} (hA : A ≠ 0) :
    ∀ᵐ x : AddCircle T ∂haarAddCircle, A.eval (x.toCircle : ℂ) ≠ 0 := by
  have hf : {x : AddCircle T | A.eval (x.toCircle : ℂ) = 0}.Finite := by
    refine (A.roots.toFinset.finite_toSet.preimage (f := fun x : AddCircle T => (x.toCircle : ℂ))
      ?_).subset fun x hx => ?_
    · intro x _ y _ h
      exact AddCircle.injective_toCircle hT.out.ne' (Subtype.ext h)
    · simpa [hA] using hx
  simpa [ae_iff] using hf.measure_zero haarAddCircle

/-- **Lower bound**: the geometric mean of the weight. -/
private theorem exp_integral_log_le {w : AddCircle T → ℝ} (h0 : ∀ᵐ x ∂haarAddCircle, 0 < w x)
    (hw : Integrable w haarAddCircle) (hl : Integrable (fun x => log (w x)) haarAddCircle)
    {A : ℂ[X]} (hA : A.coeff 0 = 1) :
    exp (∫ x, log (w x) ∂haarAddCircle) ≤
      ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hm : 0 ≤ ∫ x : AddCircle T, log ‖A.eval (x.toCircle : ℂ)‖ ∂haarAddCircle := by
    rw [integral_toCircle fun z => log ‖A.eval z‖, ← logMahlerMeasure_def,
      logMahlerMeasure_eq_log_MahlerMeasure]
    exact log_nonneg (by simpa [hA] using norm_coeff_le_choose_mul_mahlerMeasure 0 A)
  have hi : Integrable (fun x => 2 * log ‖A.eval (x.toCircle : ℂ)‖ + log (w x)) haarAddCircle :=
    ((integrable_log_norm_eval A).const_mul 2).add hl
  have he : (fun x => exp (2 * log ‖A.eval (x.toCircle : ℂ)‖ + log (w x))) =ᵐ[haarAddCircle]
      fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x := by
    filter_upwards [h0, ae_eval_ne_zero hA0] with x hx hx'
    rw [exp_add, exp_log hx, two_mul, exp_add, exp_log (norm_pos_iff.2 hx'), sq]
  have hb : Integrable (fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x) haarAddCircle := by
    let g : C(AddCircle T, ℝ) := ⟨fun x => ‖A.eval (x.toCircle : ℂ)‖ ^ 2, by fun_prop⟩
    exact hw.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  rw [← integral_congr_ae he]
  refine le_trans (exp_le_exp.2 ?_) (convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => mem_univ _) hi (hb.congr he.symm))
  rw [integral_add ((integrable_log_norm_eval A).const_mul 2) hl, integral_const_mul]
  linarith

/-! ### The upper bound -/

/-- The infimum of the weighted mean squares of the polynomials with constant coefficient one. It is
meaningful for integrable weights that are nonnegative almost everywhere. -/
noncomputable def infimum (w : AddCircle T → ℝ) : ℝ :=
  ⨅ A : {A : ℂ[X] // A.coeff 0 = 1}, ∫ x, ‖A.val.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle

variable {w : AddCircle T → ℝ}

/-- The infimum is at most each weighted mean square. -/
theorem infimum_le (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) {A : ℂ[X]} (hA : A.coeff 0 = 1) :
    infimum w ≤ ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle :=
  ciInf_le (f := fun A : {A : ℂ[X] // A.coeff 0 = 1} =>
    ∫ x, ‖A.val.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle)
    ⟨0, by
      rintro _ ⟨A, rfl⟩
      exact integral_nonneg_of_ae (h0.mono fun x hx => mul_nonneg (sq_nonneg _) hx)⟩ ⟨A, hA⟩

/-- A lower bound of all weighted mean squares is at most the infimum. -/
theorem le_infimum {c : ℝ} (h : ∀ A : ℂ[X], A.coeff 0 = 1 →
    c ≤ ∫ x, ‖A.eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle) : c ≤ infimum w :=
  have : Nonempty {A : ℂ[X] // A.coeff 0 = 1} := ⟨⟨1, by simp⟩⟩
  le_ciInf fun A => h A.val A.property

private theorem norm_eval_le (q : ℂ[X]) :
    ∃ K, ∀ x : AddCircle T, ‖q.eval (x.toCircle : ℂ)‖ ≤ K := by
  let g : C(AddCircle T, ℂ) := ⟨_, continuous_eval q⟩
  exact ⟨‖g‖, g.norm_coe_le_norm⟩

/-- Truncated exponential series of `-q` have mean squares that tend to that of `exp (-q)`. -/
private theorem infimum_le_exp (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) (hw : Integrable w haarAddCircle)
    {q : ℂ[X]} (hq : q.coeff 0 = 0) :
    infimum w ≤ ∫ x, exp (-2 * (q.eval (x.toCircle : ℂ)).re) * w x ∂haarAddCircle := by
  let A (n : ℕ) : ℂ[X] := ∑ k ∈ Finset.range (n + 1), C ((k.factorial : ℂ)⁻¹) * (-q) ^ k
  have hA (n : ℕ) : (A n).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero] at hq ⊢
    simp only [A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, hq, neg_zero]
    rw [Finset.sum_range_succ']
    simp
  have he (n : ℕ) (z : ℂ) : (A n).eval z =
      ∑ k ∈ Finset.range (n + 1), (-q.eval z) ^ k / k.factorial := by
    simp only [A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg]
    exact Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
  obtain ⟨K, hK⟩ := norm_eval_le (T := T) q
  refine ge_of_tendsto' (f := fun n => ∫ x : AddCircle T,
    ‖(A n).eval (x.toCircle : ℂ)‖ ^ 2 * w x ∂haarAddCircle) (x := atTop) ?_
    fun n => infimum_le h0 (hA n)
  refine tendsto_integral_of_dominated_convergence (fun x => exp K ^ 2 * w x)
    (fun n => ((continuous_eval (A n)).norm.pow 2).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) (hw.const_mul _) (fun n => ?_) (ae_of_all _ fun x => ?_)
  · filter_upwards [h0] with x hx
    rw [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg hx]
    gcongr
    rw [he]
    refine (norm_sum_le _ _).trans (le_trans ?_ (exp_le_exp.2 (hK x)))
    refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (norm_nonneg _) (n + 1))
    exact Finset.sum_congr rfl fun k _ => by simp
  · have h := (NormedSpace.expSeries_div_hasSum_exp
      (-q.eval (x.toCircle : ℂ))).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← Complex.exp_eq_exp_ℂ] at h
    have h2 := (h.norm.pow 2).mul_const (w x)
    rw [Complex.norm_exp, ← exp_natCast_mul] at h2
    convert h2 using 2
    · rw [he]; rfl
    · congr 2; simp

/-- Real parts of polynomials are uniformly dense in the continuous functions. -/
private theorem exists_re_eval_close (h : C(AddCircle T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ x : AddCircle T, |(p.eval (x.toCircle : ℂ)).re - h x| < ε := by
  have key : ∀ f ∈ Submodule.span ℂ (range (@AddCircle.fourier T)), ∃ p q : ℂ[X],
      ∀ x : AddCircle T, f x = p.eval (x.toCircle : ℂ) + conj (q.eval (x.toCircle : ℂ)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact ⟨X ^ n, 0, fun x => by simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]⟩
      · exact ⟨0, X ^ n, fun x => by
          rw [AddCircle.fourier_neg]
          simp [AddCircle.fourier_apply, AddCircle.toCircle_nsmul]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨p, q, h⟩ := hf
      obtain ⟨p', q', h'⟩ := hg
      exact ⟨p + p', q + q', fun x => by simp [h, h']; ring⟩
    | smul c f _ hf =>
      obtain ⟨p, q, h⟩ := hf
      exact ⟨C c * p, C (conj c) * q, fun x => by simp [h]; ring⟩
  let H : C(AddCircle T, ℂ) := ⟨fun x => (h x : ℂ), by fun_prop⟩
  have hH : H ∈ closure
      (Submodule.span ℂ (range (@AddCircle.fourier T)) : Set C(AddCircle T, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.1 hH ε hε
  obtain ⟨p, q, hpq⟩ := key f hf
  refine ⟨p + q, fun x => ?_⟩
  have hr : ((p + q).eval (x.toCircle : ℂ)).re - h x = (f x - H x).re := by
    rw [hpq]; simp [H]
  rw [hr]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist x).trans_lt hd

/-- The mean of the real part of a polynomial. -/
private theorem integral_re_eval (p : ℂ[X]) :
    ∫ x : AddCircle T, (p.eval (x.toCircle : ℂ)).re ∂haarAddCircle = (p.coeff 0).re := by
  rw [integral_toCircle fun z => (p.eval z).re, coeff_zero_eq_eval_zero]
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (f := fun z => (p.eval z).re)
    fun z _ => (Polynomial.differentiable p |>.analyticAt z).harmonicAt_re

private theorem infimum_le_continuous (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) (h : C(AddCircle T, ℝ)) :
    infimum w ≤ exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle := by
  have hi : Integrable (fun x => exp (-h x) * w x) haarAddCircle := by
    let g : C(AddCircle T, ℝ) := ⟨fun x => exp (-h x), by fun_prop⟩
    exact hw.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  have hhi : Integrable h haarAddCircle := h.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have key : ∀ ε > 0, infimum w ≤
      exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_re_eval_close ((2⁻¹ : ℝ) • h) hε
    have hp' (x : AddCircle T) : |2 * (p.eval (x.toCircle : ℂ)).re - h x| ≤ 2 * ε := by
      have := (hp x).le
      simp only [smul_apply, smul_eq_mul] at this
      rw [abs_le] at this ⊢
      constructor <;> linarith
    have hpi : Integrable (fun x : AddCircle T => (p.eval (x.toCircle : ℂ)).re) haarAddCircle :=
      (Complex.continuous_re.comp (continuous_eval p)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm : 2 * (p.coeff 0).re ≤ ∫ x, h x ∂haarAddCircle + 2 * ε := by
      rw [← integral_re_eval (T := T), ← integral_const_mul]
      have : ∫ x, h x ∂haarAddCircle + 2 * ε = ∫ x, (h x + 2 * ε) ∂haarAddCircle := by
        rw [integral_add hhi (integrable_const _)]; simp
      rw [this]
      exact integral_mono (hpi.const_mul 2) (hhi.add (integrable_const _)) fun x => by
        have := (abs_le.1 (hp' x)).2
        dsimp only
        linarith
    refine (infimum_le_exp h0 hw (q := p - C (p.coeff 0)) (by simp)).trans ?_
    rw [← mul_assoc, ← exp_add, ← integral_const_mul]
    refine integral_mono_of_nonneg (h0.mono fun x hx => mul_nonneg (exp_pos _).le hx)
      (hi.const_mul _) (h0.mono fun x hx => ?_)
    dsimp only
    rw [← mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hx
    have := (abs_le.1 (hp' x)).1
    simp only [eval_sub, eval_C, Complex.sub_re]
    linarith
  have ht : Tendsto (fun ε : ℝ => exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) *
      ∫ x, exp (-h x) * w x ∂haarAddCircle)) (𝓝[>] 0) (𝓝 (exp (4 * 0) *
        (exp (∫ x, h x ∂haarAddCircle) * ∫ x, exp (-h x) * w x ∂haarAddCircle))) :=
    ((by fun_prop : Continuous fun ε : ℝ => exp (4 * ε) * (exp (∫ x, h x ∂haarAddCircle) *
      ∫ x, exp (-h x) * w x ∂haarAddCircle)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, exp_zero, one_mul] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono key)

private theorem integrable_log_add (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => log (w x + ε)) haarAddCircle := by
  refine (hw.add (integrable_const (ε + |log ε|))).mono' (measurable_log.comp_aemeasurable
    (hw.aemeasurable.add_const ε)).aestronglyMeasurable (h0.mono fun x hx => ?_)
  have h1 : log ε ≤ log (w x + ε) := log_le_log hε (by linarith)
  have h2 := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos hx hε)
  have h3 := neg_abs_le (log ε)
  have h4 := abs_nonneg (log ε)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The bound for the logarithm of `w + ε`. The weight `w + ε` is close in the mean to a continuous
function `v ≥ ε`, and the logarithm is Lipschitz above `ε`. -/
private theorem infimum_le_exp_integral_log_add (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) {ε : ℝ} (hε : 0 < ε) :
    infimum w ≤ exp (∫ x, log (w x + ε) ∂haarAddCircle) := by
  have hwe : Integrable (fun x => w x + ε) haarAddCircle := hw.add (integrable_const _)
  have key : ∀ δ > 0, infimum w ≤
      exp (∫ x, log (w x + ε) ∂haarAddCircle + δ / ε) * (1 + δ / ε) := by
    intro δ hδ
    obtain ⟨f, hf, hfi⟩ := hwe.exists_boundedContinuous_integral_sub_le hδ
    let d (x : AddCircle T) : ℝ := ‖w x + ε - f x‖ / ε
    have hd : Integrable d haarAddCircle := (hwe.sub hfi).norm.div_const ε
    have hdi : ∫ x, d x ∂haarAddCircle ≤ δ / ε := by
      rw [integral_div]; exact div_le_div_of_nonneg_right hf hε.le
    let v (x : AddCircle T) : ℝ := max (f x) ε
    have hv (x : AddCircle T) : 0 < v x := hε.trans_le (le_max_right _ _)
    have hvd (x : AddCircle T) (hx : 0 ≤ w x) : |v x - (w x + ε)| ≤ d x * ε := by
      have := abs_max_sub_max_le_abs (f x) (w x + ε) ε
      rwa [max_eq_left (by linarith : ε ≤ w x + ε), abs_sub_comm (f x),
        ← Real.norm_eq_abs (_ - f x), ← div_mul_cancel₀ ‖_ - f x‖ hε.ne'] at this
    let h : C(AddCircle T, ℝ) :=
      ⟨fun x => log (v x), (f.continuous.max continuous_const).log fun x => (hv x).ne'⟩
    refine (infimum_le_continuous h0 hw h).trans (mul_le_mul (exp_le_exp.2 ?_) ?_
      (integral_nonneg_of_ae (h0.mono fun x hx => mul_nonneg (exp_pos _).le hx)) (exp_pos _).le)
    · refine le_trans ?_ (add_le_add_right hdi _)
      rw [← integral_add (integrable_log_add h0 hw hε) hd]
      refine integral_mono_ae (h.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ((integrable_log_add h0 hw hε).add hd)
        (h0.mono fun x hx => ?_)
      have hp := add_pos_of_nonneg_of_pos hx hε
      have h1 := log_le_sub_one_of_pos (div_pos (hv x) hp)
      rw [log_div (hv x).ne' hp.ne', div_sub_one hp.ne'] at h1
      have h2 : (v x - (w x + ε)) / (w x + ε) ≤ d x := by
        rw [div_le_iff₀ hp]
        have : 0 ≤ d x := by positivity
        nlinarith [(abs_le.1 (hvd x hx)).2]
      change log (v x) ≤ log (w x + ε) + d x
      linarith
    · refine le_trans (integral_mono_of_nonneg (g := fun x => 1 + d x)
        (h0.mono fun x hx => mul_nonneg (exp_pos _).le hx) ((integrable_const 1).add hd)
        (h0.mono fun x hx => ?_)) ?_
      · change exp (-log (v x)) * w x ≤ 1 + d x
        rw [exp_neg, exp_log (hv x), inv_mul_le_iff₀ (hv x)]
        have : 0 ≤ d x := by positivity
        nlinarith [(abs_le.1 (hvd x hx)).1, le_max_right (f x) ε]
      · rw [integral_add (integrable_const 1) hd]
        simpa using hdi
  have ht := ((by fun_prop : Continuous fun δ : ℝ =>
    exp (∫ x, log (w x + ε) ∂haarAddCircle + δ / ε) * (1 + δ / ε)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  rw [zero_div, add_zero, add_zero, mul_one] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono key)

/-- **Szegő's theorem**: the infimum is the geometric mean of the weight. -/
theorem infimum_eq (h0 : ∀ᵐ x ∂haarAddCircle, 0 < w x) (hw : Integrable w haarAddCircle)
    (hl : Integrable (fun x => log (w x)) haarAddCircle) :
    infimum w = exp (∫ x, log (w x) ∂haarAddCircle) := by
  have h0' := h0.mono fun _ h => h.le
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((continuous_exp.tendsto _).comp ?_)
      (eventually_mem_nhdsWithin.mono fun ε hε => infimum_le_exp_integral_log_add h0' hw hε)
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |log (w x)| + w x)
      (eventually_mem_nhdsWithin.mono fun ε hε =>
        (integrable_log_add h0' hw hε).aestronglyMeasurable) ?_ (hl.abs.add hw)
      (h0.mono fun x hx => ?_)
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      filter_upwards [h0] with x hx
      have h1 : log (w x) ≤ log (w x + ε) := log_le_log hx (by linarith [hε.1])
      have h2 := log_le_sub_one_of_pos (add_pos hx hε.1)
      have h3 := neg_abs_le (log (w x))
      have h4 := abs_nonneg (log (w x))
      exact abs_le.2 ⟨by linarith, by linarith [hε.2]⟩
    · have := (continuousAt_log hx.ne').tendsto.comp
        ((by fun_prop : Continuous fun ε : ℝ => w x + ε).tendsto' 0 _ (add_zero _))
      exact this.mono_left nhdsWithin_le_nhds
  · exact le_infimum fun A => exp_integral_log_le h0 hw hl

private theorem ae_pos_and_integrable_log_of_infimum_pos (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x)
    (hw : Integrable w haarAddCircle) (hc : 0 < infimum w) :
    (∀ᵐ x ∂haarAddCircle, 0 < w x) ∧ Integrable (fun x => log (w x)) haarAddCircle := by
  let e (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have he (n : ℕ) : 0 < e n := by positivity
  have he1 (n : ℕ) : e n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have het : Tendsto e atTop (𝓝 0) := by
    simpa [e, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hle (n : ℕ) (x : AddCircle T) (hx : 0 ≤ w x) : log (w x + e n) ≤ w x + 1 := by
    have := log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos hx (he n))
    linarith [he1 n]
  have hli (n : ℕ) := integrable_log_add h0 hw (he n)
  have hlow (n : ℕ) : log (infimum w) ≤ ∫ x, log (w x + e n) ∂haarAddCircle :=
    (log_le_iff_le_exp hc).2 (infimum_le_exp_integral_log_add h0 hw (he n))
  have hw1 : Integrable (fun x => w x + 1) haarAddCircle := hw.add (integrable_const 1)
  let f (n : ℕ) (x : AddCircle T) : ℝ := w x + 1 - log (w x + e n)
  have hf0 (n : ℕ) : 0 ≤ᵐ[haarAddCircle] f n := h0.mono fun x hx => by
    simpa [f] using hle n x hx
  have hfi (n : ℕ) : Integrable (f n) haarAddCircle := hw1.sub (hli n)
  set B : ℝ := ∫ x, w x ∂haarAddCircle + 1 - log (infimum w) with hB
  have hfB (n : ℕ) : ∫⁻ x, ENNReal.ofReal (f n x) ∂haarAddCircle ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (hf0 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ x, f n x ∂haarAddCircle =
        ∫ x, w x ∂haarAddCircle + 1 - ∫ x, log (w x + e n) ∂haarAddCircle := by
      simp only [f]
      rw [integral_sub hw1 (hli n), integral_add hw (integrable_const 1)]
      simp
    rw [this]
    linarith [hlow n]
  have hfm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) haarAddCircle :=
    (hfi n).aemeasurable.ennreal_ofReal
  have hlim : ∫⁻ x, liminf (fun n => ENNReal.ofReal (f n x)) atTop ∂haarAddCircle ≤
      ENNReal.ofReal B :=
    (lintegral_liminf_le' hfm).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hfB n))
  have hpos : ∀ᵐ x ∂haarAddCircle, 0 < w x := by
    filter_upwards [h0, ae_lt_top' (AEMeasurable.liminf hfm)
      (hlim.trans_lt ENNReal.ofReal_lt_top).ne] with x hx hfin
    refine hx.lt_of_ne' fun hz => hfin.ne ?_
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal_atTop.comp ?_)
    have : Tendsto (fun n => -log (e n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.2 ⟨het, .of_forall he⟩))
    simpa [f, hz, sub_eq_add_neg] using tendsto_atTop_add_const_left atTop (1 : ℝ) this
  refine ⟨hpos, ?_⟩
  have hg : Integrable (fun x => w x + 1 - log (w x)) haarAddCircle := by
    refine ⟨(hw1.aemeasurable.sub
      (measurable_log.comp_aemeasurable hw.aemeasurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hpos.mono fun x hx => by
      have := log_le_sub_one_of_pos hx
      simp only [Pi.zero_apply]; linarith)]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hlim.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hpos] with x hx
    refine (Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)).ge
    refine tendsto_const_nhds.sub ((continuousAt_log hx.ne').tendsto.comp ?_)
    simpa using tendsto_const_nhds.add het
  refine (hw1.sub hg).congr (ae_of_all _ fun x => ?_)
  simp

/-- The infimum is positive exactly if the weight is positive almost everywhere and has an
integrable logarithm. -/
theorem infimum_pos_iff (h0 : ∀ᵐ x ∂haarAddCircle, 0 ≤ w x) (hw : Integrable w haarAddCircle) :
    0 < infimum w ↔
      (∀ᵐ x ∂haarAddCircle, 0 < w x) ∧ Integrable (fun x => log (w x)) haarAddCircle :=
  ⟨ae_pos_and_integrable_log_of_infimum_pos h0 hw, fun h => by
    rw [infimum_eq h.1 hw h.2]
    exact exp_pos _⟩

end Szego

end Cslib.ForMathlib
