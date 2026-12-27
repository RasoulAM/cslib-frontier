/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.InfiniteMemory
public import CslibFrontier.Foundations.Analysis.Fourier.SzegoInfimum

/-!
# The infinite memory prediction error in terms of the spectral density

The least mean squared error of a linear prediction from the infinite past is the geometric mean of
the spectral density. The power of the sequence is the arithmetic mean, so the prediction gain is
the ratio of the two means. The error is zero exactly if the density vanishes on a set of positive
measure or its logarithm is not integrable.

## Main definitions

* `Cslib.LinearPrediction.HasSpectralDensity`: a spectral density of an autocorrelation.

## Main results

* `Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq_infimum`: the error is Szegő's
  infimum for the density.
* `Cslib.LinearPrediction.HasSpectralDensity.norm_innovation_sq_eq`: the error formula.
* `Cslib.LinearPrediction.HasSpectralDensity.innovation_ne_zero_iff`: when the error is not zero.
* `Cslib.LinearPrediction.HasSpectralDensity.predictionGain_eq`: the prediction gain.
* `Cslib.LinearPrediction.HasSpectralDensity.exists_filter`: the density of a filtered sequence.
* `Cslib.LinearPrediction.hasSpectralDensity_const`: the density of white noise.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.9
* [N. H. Bingham, *Szegő's theorem and its probabilistic descendants*][Bingham2012], §3
-/

public section

open AddCircle (haarAddCircle)
open Filter MeasureTheory Polynomial
open scoped ComplexConjugate InnerProductSpace Topology

namespace Cslib.LinearPrediction

variable {T : ℝ} [hT : Fact (0 < T)]

/-- `S` is a spectral density for the autocorrelation `r`: the values of `r` are its Fourier
coefficients. The frequency is a point of a circle of length `T`. If `r` is the autocorrelation of a
sequence, then the other two conditions imply that the density is not negative (not proved here). -/
structure HasSpectralDensity (r : ℤ → ℝ) (S : AddCircle T → ℝ) : Prop where
  /-- The density is not negative. -/
  nonneg : ∀ᵐ f ∂haarAddCircle, 0 ≤ S f
  /-- The density is integrable. -/
  integrable : Integrable S haarAddCircle
  /-- The autocorrelation is the inverse transform. -/
  eq_integral : ∀ k, (r k : ℂ) = ∫ f, AddCircle.fourier k f * (S f : ℂ) ∂haarAddCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}
  {S : AddCircle T → ℝ}

namespace HasSpectralDensity

/-- The transfer functions of two real filters give the inner product of their outputs. -/
private theorem integral_mul_conj (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (n : ℤ) (P Q : ℝ[X]) :
    Integrable (fun f : AddCircle T => aeval (f.toCircle : ℂ) P *
        conj (aeval (f.toCircle : ℂ) Q) * (S f : ℂ)) haarAddCircle ∧
      ∫ f : AddCircle T, aeval (f.toCircle : ℂ) P * conj (aeval (f.toCircle : ℂ) Q) *
        (S f : ℂ) ∂haarAddCircle = (⟪filter x n P, filter x n Q⟫_ℝ : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' =>
    simp only [map_add, add_mul, inner_add_left, Complex.ofReal_add]
    exact ⟨hP.1.add hP'.1, by rw [integral_add hP.1 hP'.1, hP.2, hP'.2]⟩
  | monomial i a =>
    induction Q using Polynomial.induction_on' with
    | add Q Q' hQ hQ' =>
      simp only [map_add, mul_add, add_mul, inner_add_right, Complex.ofReal_add]
      exact ⟨hQ.1.add hQ'.1, by rw [integral_add hQ.1 hQ'.1, hQ.2, hQ'.2]⟩
    | monomial j b =>
      have hf (f : AddCircle T) : aeval (f.toCircle : ℂ) (monomial i a) *
          conj (aeval (f.toCircle : ℂ) (monomial j b)) * (S f : ℂ) =
            ((a * b : ℝ) : ℂ) * (AddCircle.fourier ((i : ℤ) - j) f * (S f : ℂ)) := by
        have hz : (AddCircle.fourier ((i : ℤ) - j) f : ℂ) =
            (f.toCircle : ℂ) ^ i * conj (f.toCircle : ℂ) ^ j := by
          rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_sub, zpow_natCast,
            zpow_natCast, ← div_eq_mul_inv, Circle.coe_div, Circle.coe_pow, Circle.coe_pow,
            div_eq_mul_inv, ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
        rw [hz]
        simp only [aeval_monomial, map_mul, map_pow, Complex.coe_algebraMap, Complex.conj_ofReal,
          Complex.ofReal_mul]
        ring
      simp only [hf]
      refine ⟨Integrable.const_mul ?_ _, ?_⟩
      · exact hS.integrable.ofReal.bdd_mul (AddCircle.fourier _).continuous.aestronglyMeasurable
          (ae_of_all _ (AddCircle.fourier ((i : ℤ) - j)).norm_coe_le_norm)
      · rw [integral_const_mul, ← hS.eq_integral, filter_monomial, filter_monomial,
          inner_smul_left, inner_smul_right, h,
          ← h.even, ← Complex.ofReal_mul]
        congr 1
        rw [show n - (i : ℤ) - (n - j) = -(i - j) by ring]
        simp; ring

/-- The weighted mean square of a complex transfer function is the sum of the mean squares of the
outputs of the real and the imaginary part. -/
private theorem integral_norm_sq (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (n : ℤ) (P Q : ℝ[X]) :
    ∫ f : AddCircle T, ‖aeval (f.toCircle : ℂ) P + Complex.I * aeval (f.toCircle : ℂ) Q‖ ^ 2 *
      S f ∂haarAddCircle = ‖filter x n P‖ ^ 2 + ‖filter x n Q‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hPP := hS.integral_mul_conj h n P P
  have hQQ := hS.integral_mul_conj h n Q Q
  have hPQ := hS.integral_mul_conj h n P Q
  have hQP := hS.integral_mul_conj h n Q P
  rw [← integral_complex_ofReal, integral_congr_ae (ae_of_all _ fun f => ?_),
    integral_add (hPP.1.add hQQ.1) ((hQP.1.sub hPQ.1).const_mul Complex.I),
    integral_add' hPP.1 hQQ.1, integral_const_mul, integral_sub' hQP.1 hPQ.1, hPP.2, hQQ.2, hPQ.2,
    hQP.2, real_inner_comm (filter x n P) (filter x n Q), sub_self, mul_zero, add_zero,
    real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Complex.ofReal_add]
  simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_add, map_mul, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The mean square of the output of a filter. -/
theorem norm_filter_sq (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r) (n : ℤ)
    (P : ℝ[X]) : ‖filter x n P‖ ^ 2 =
      ∫ f : AddCircle T, ‖aeval (f.toCircle : ℂ) P‖ ^ 2 * S f ∂haarAddCircle := by
  simpa using (hS.integral_norm_sq h n P 0).symm

/-- **The infinite memory error is Szegő's infimum** for the spectral density. -/
theorem norm_innovation_sq_eq_infimum (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (n : ℤ) [(past ℝ x n).HasOrthogonalProjection] :
    ‖innovation ℝ x n‖ ^ 2 = ForMathlib.Szego.infimum S := by
  refine le_antisymm ?_ ?_
  · refine ForMathlib.Szego.le_infimum fun A hA => ?_
    let P : ℝ[X] := ∑ k ∈ Finset.range (A.natDegree + 1), monomial k (A.coeff k).re
    let Q : ℝ[X] := ∑ k ∈ Finset.range (A.natDegree + 1), monomial k (A.coeff k).im
    have he (z : ℂ) : A.eval z = aeval z P + Complex.I * aeval z Q := by
      simp only [P, Q, map_sum, aeval_monomial, Complex.coe_algebraMap, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      rw [eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_lhs => rw [← Complex.re_add_im (A.coeff k)]
      ring
    have hP0 : P.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [P, eval_finsetSum, Finset.sum_range_succ', hA]
    simp only [he]
    rw [hS.integral_norm_sq h n]
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    refine (h.norm_innovation_sq_le n P.natDegree).trans ?_
    rw [← (h.levinson_spec P.natDegree).1 n]
    gcongr
    exact h.norm_filter_levinson_le n le_rfl hP0
  · refine ge_of_tendsto' (h.tendsto_error_levinson n) fun m => ?_
    refine (ForMathlib.Szego.infimum_le hS.nonneg
      (A := (levinson r m).poly.map (algebraMap ℝ ℂ)) (by simp [coeff_zero_levinson])).trans ?_
    have := hS.integral_norm_sq h n (levinson r m).poly 0
    simp only [map_zero, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, (h.levinson_spec m).1] at this
    simp only [eval_map_algebraMap]
    exact this.le

/-- **The infinite past prediction error formula**: the least mean squared error is the geometric
mean of the spectral density (Theorem 4.9.3 of Gersho and Gray, Kolmogorov's formula). The density
must be positive almost everywhere and have an integrable logarithm; otherwise the error is zero. -/
theorem norm_innovation_sq_eq (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (h0 : ∀ᵐ f ∂haarAddCircle, 0 < S f)
    (hl : Integrable (fun f => Real.log (S f)) haarAddCircle) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    ‖innovation ℝ x n‖ ^ 2 = Real.exp (∫ f, Real.log (S f) ∂haarAddCircle) := by
  rw [hS.norm_innovation_sq_eq_infimum h, ForMathlib.Szego.infimum_eq h0 hS.integrable hl]

/-- The present value is not determined by the past exactly if the spectral density is positive
almost everywhere and has an integrable logarithm. -/
theorem innovation_ne_zero_iff (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    innovation ℝ x n ≠ 0 ↔ (∀ᵐ f ∂haarAddCircle, 0 < S f) ∧
      Integrable (fun f => Real.log (S f)) haarAddCircle := by
  rw [← ForMathlib.Szego.infimum_pos_iff hS.nonneg hS.integrable,
    ← hS.norm_innovation_sq_eq_infimum h n, sq_pos_iff, norm_ne_zero_iff]

/-- The power of the sequence is the arithmetic mean of the spectral density. -/
theorem norm_sq_eq (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r) (n : ℤ) :
    ‖x n‖ ^ 2 = ∫ f, S f ∂haarAddCircle := by
  have h0 := hS.eq_integral 0
  simp only [AddCircle.fourier_zero, one_mul, integral_complex_ofReal, Complex.ofReal_inj] at h0
  rw [← real_inner_self_eq_norm_sq, h, sub_self, h0]

/-- The **prediction gain** for infinite memory is the ratio of the arithmetic mean to the geometric
mean of the spectral density. -/
theorem predictionGain_eq (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (h0 : ∀ᵐ f ∂haarAddCircle, 0 < S f)
    (hl : Integrable (fun f => Real.log (S f)) haarAddCircle) (n : ℤ)
    [(past ℝ x n).HasOrthogonalProjection] :
    ‖x n‖ ^ 2 / ‖innovation ℝ x n‖ ^ 2 =
      (∫ f, S f ∂haarAddCircle) / Real.exp (∫ f, Real.log (S f) ∂haarAddCircle) := by
  rw [hS.norm_sq_eq h, hS.norm_innovation_sq_eq h h0 hl]

end HasSpectralDensity

private theorem filter_X_pow_mul (x : ℤ → E) (n : ℤ) (k : ℕ) (P : ℝ[X]) :
    filter x n (X ^ k * P) = filter x (n - k) P := by
  rw [mul_comm, ← filter_filter, ← monomial_one_right_eq_X_pow, filter_monomial, one_smul]

/-- The autocorrelation of the output of a finite filter, from the spectral density. -/
private theorem HasSpectralDensity.inner_filter_eq_integral (hS : HasSpectralDensity r S)
    (h : HasAutocorrelation x r) (i j : ℤ) (P : ℝ[X]) : (⟪filter x i P, filter x j P⟫_ℝ : ℂ) =
      ∫ f : AddCircle T, AddCircle.fourier (i - j) f *
        ((‖aeval (f.toCircle : ℂ) P‖ ^ 2 * S f : ℝ) : ℂ) ∂haarAddCircle := by
  have key (n : ℤ) (k : ℕ) : (⟪filter x (n - k) P, filter x n P⟫_ℝ : ℂ) =
      ∫ f : AddCircle T, AddCircle.fourier (k : ℤ) f *
        ((‖aeval (f.toCircle : ℂ) P‖ ^ 2 * S f : ℝ) : ℂ) ∂haarAddCircle := by
    rw [← filter_X_pow_mul, ← (hS.integral_mul_conj h n (X ^ k * P) P).2]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    dsimp only
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast, Circle.coe_pow, map_mul,
      map_pow, aeval_X, mul_assoc (_ ^ k), Complex.mul_conj', Complex.ofReal_mul,
      Complex.ofReal_pow, mul_assoc]
  rcases le_total j i with hij | hij
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    rw [real_inner_comm, show j = i - (k : ℤ) by lia, key, sub_sub_cancel]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    rw [show i = j - (k : ℤ) by lia, ← Complex.conj_ofReal, key, ← integral_conj,
      show j - (k : ℤ) - j = -(k : ℤ) by ring]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, AddCircle.fourier_neg]

/-- **The spectral density of a filtered stationary sequence**: a finite filter multiplies the
density by the squared absolute value of its transfer function. -/
theorem HasSpectralDensity.exists_filter (hS : HasSpectralDensity r S) (h : HasAutocorrelation x r)
    (P : ℝ[X]) : ∃ r', HasAutocorrelation (fun n => filter x n P) r' ∧
      HasSpectralDensity r' fun f : AddCircle T => ‖aeval (f.toCircle : ℂ) P‖ ^ 2 * S f := by
  refine ⟨fun k => ⟪filter x k P, filter x 0 P⟫_ℝ, fun i j => ?_,
    hS.nonneg.mono fun f hf => mul_nonneg (sq_nonneg _) hf, ?_,
    fun k => by rw [hS.inner_filter_eq_integral h, sub_zero]⟩
  · apply Complex.ofReal_injective
    rw [hS.inner_filter_eq_integral h, hS.inner_filter_eq_integral h, sub_zero]
  · have hc : Continuous fun f : AddCircle T => ‖aeval (f.toCircle : ℂ) P‖ ^ 2 :=
      (P.continuous_aeval.comp
        (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).norm.pow 2
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hS.integrable.bdd_mul hc.aestronglyMeasurable
      (ae_of_all _ fun f => hM f (Set.mem_univ f))

/-- White noise has a constant spectral density. -/
theorem hasSpectralDensity_const {c : ℝ} (hc : 0 ≤ c) :
    HasSpectralDensity (Pi.single 0 c) fun _ : AddCircle T => c where
  nonneg := ae_of_all _ fun _ => hc
  integrable := integrable_const c
  eq_integral k := by
    have h := congrFun (AddCircle.fourierCoeff_const (T := T) (c : ℂ)) (-k)
    simp only [AddCircle.fourierCoeff, neg_neg, smul_eq_mul] at h
    rw [h]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [hk]

end Cslib.LinearPrediction
