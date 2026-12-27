/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import CslibFrontier.Foundations.Analysis.Complex.ZeroFreePolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
# The Fejér–Riesz factorization

A positive trigonometric polynomial is the squared absolute value of a polynomial on the unit
circle. The theorem in the source is for nonnegative values and a factor without zeros in the open
unit disc. Here the values are strictly positive, and the factor has no zeros in the closed unit
disc.

## Main results

* `Cslib.ForMathlib.FejerRiesz.exists_eval_eq_norm_sq`: the factorization with complex
  coefficients.
* `Cslib.ForMathlib.FejerRiesz.exists_re_aeval_eq`: a cosine polynomial has a factor with real
  coefficients.
* `Cslib.ForMathlib.FejerRiesz.eq_of_norm_eval_eq`: a polynomial without zeros in the open unit
  disc is determined by its constant coefficient and its absolute values on the unit circle.

## Proof outline

The zeros of the trigonometric polynomial come in pairs `b` and `1 / conj b`. The proof removes one
pair at a time and keeps the zero outside the disc. The uniqueness is the maximum principle for the
quotient of two factors, and it shows that the factor of a cosine polynomial has real coefficients.

## References

* [M. A. Dritschel and J. Rovnyak, *The Operator Fejér-Riesz Theorem*][DritschelRovnyak2010], §1
  and §2
-/

public section

open Polynomial
open Cslib.ForMathlib.Polynomial (aeval_reflect_of_norm_eq_one eval_reflect_conj
  norm_eval_le_of_forall_norm_eq_one)
open scoped ComplexConjugate

namespace Cslib.ForMathlib.FejerRiesz

private theorem infinite_circle : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have h : (Metric.sphere (0 : ℂ) 1).Infinite :=
    IsPreconnected.infinite_of_nontrivial
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
      ⟨1, by simp, -1, by simp, by norm_num⟩
  exact h.mono fun z hz => mem_sphere_zero_iff_norm.1 hz

private theorem eq_of_circle {P Q : ℂ[X]} (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q :=
  eq_of_infinite_eval_eq P Q (infinite_circle.mono fun z hz => h z hz)

private theorem ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.1 (hz ▸ one_ne_zero)

/-- A polynomial with positive values of `P z / z ^ m` on the unit circle is its own conjugate
reciprocal, up to the power of `X` that makes up for a larger degree. -/
private theorem reflect_conj_eq_mul_pow {P : ℂ[X]} {m : ℕ} (k : ℕ) (hP : P.natDegree ≤ 2 * m + k)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ m) :
    (P.map (starRingEnd ℂ)).reflect (2 * m + k) = P * X ^ k := by
  refine eq_of_circle fun z hz => ?_
  have hzz : z * conj z = 1 := by
    rw [← Complex.inv_eq_conj hz, mul_inv_cancel₀ (ne_zero_of_norm_eq_one hz)]
  obtain ⟨t, -, ht⟩ := h z hz
  rw [eval_reflect_conj hP (ne_zero_of_norm_eq_one hz), ← eq_inv_of_mul_eq_one_left hzz, eval_mul,
    eval_pow, eval_X, ht, map_mul, Complex.conj_ofReal, map_pow]
  calc z ^ (2 * m + k) * (t * conj z ^ m) = t * z ^ m * z ^ k * (z * conj z) ^ m := by ring
    _ = t * z ^ m * z ^ k := by rw [hzz, one_pow, mul_one]

private theorem reflect_conj_eq {P : ℂ[X]} {m : ℕ} (hP : P.natDegree ≤ 2 * m)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ m) :
    (P.map (starRingEnd ℂ)).reflect (2 * m) = P := by
  simpa using reflect_conj_eq_mul_pow 0 hP h

/-- The zeros come in pairs `b` and `1 / conj b`, and there are none on the circle. -/
private theorem exists_root_pair {P : ℂ[X]} {m : ℕ} (hP : P.natDegree ≤ 2 * (m + 1))
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ (m + 1)) (h0 : P.coeff 0 ≠ 0) :
    ∃ b : ℂ, 1 < ‖b‖ ∧ P.eval b = 0 ∧ P.eval (conj b)⁻¹ = 0 := by
  have hsym := reflect_conj_eq hP h
  have hroot : ∀ w : ℂ, w ≠ 0 → P.eval w = 0 → P.eval (conj w)⁻¹ = 0 := by
    intro w hw hPw
    rw [← hsym, eval_reflect_conj hP (by simpa using hw)]
    simp [hPw]
  have hdeg : P.degree ≠ 0 := by
    intro hd
    have htop : P.coeff (2 * (m + 1)) ≠ 0 := by
      rw [← hsym, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_map]
      simpa using h0
    have := le_natDegree_of_ne_zero htop
    rw [natDegree_eq_zero_iff_degree_le_zero.2 hd.le] at this
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 ((coeff_zero_eq_eval_zero P).trans ha)
  rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
  · refine ⟨(conj a)⁻¹, ?_, hroot a ha0 ha, by simpa using ha⟩
    rw [norm_inv, Complex.norm_conj]
    exact (one_lt_inv₀ (norm_pos_iff.2 ha0)).2 hlt
  · obtain ⟨t, ht, he⟩ := h a heq
    refine absurd (he.symm.trans ha) (mul_ne_zero ?_ (pow_ne_zero _ ha0))
    exact_mod_cast ht.ne'
  · exact ⟨a, hgt, ha, hroot a ha0 ha⟩

/-- On the circle, the factor of a pair of zeros is a squared absolute value. -/
private theorem eval_root_pair {b z : ℂ} (hb : b ≠ 0) (hz : ‖z‖ = 1) :
    (z - b) * (z - (conj b)⁻¹) = (‖z - b‖ ^ 2 : ℝ) * z * -(conj b)⁻¹ := by
  have hcb : conj b ≠ 0 := by simpa using hb
  have : z - (conj b)⁻¹ = -(conj b)⁻¹ * (z * (conj z - conj b)) := by
    rw [mul_sub, ← Complex.inv_eq_conj hz, mul_inv_cancel₀ (ne_zero_of_norm_eq_one hz)]
    field_simp
    ring
  rw [this, Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
  ring

private theorem exists_factor (m : ℕ) : ∀ P : ℂ[X], P.natDegree ≤ 2 * m →
    (∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ m) →
    ∃ A : ℂ[X], A.natDegree ≤ m ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → P.eval z = (‖A.eval z‖ ^ 2 : ℝ) * z ^ m := by
  induction m with
  | zero =>
    intro P hP h
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hP)
    obtain ⟨t, ht, hc⟩ := h 1 (by simp)
    simp only [eval_C, pow_zero, mul_one] at hc
    refine ⟨C (√t : ℂ), by simp, fun z _ => by simp [Real.sqrt_ne_zero'.2 ht], fun z _ => ?_⟩
    simp [hc, abs_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht.le]
  | succ m ih =>
    intro P hP h
    by_cases h0 : P.coeff 0 = 0
    · have htop : P.coeff (2 * (m + 1)) = 0 := by
        rw [← reflect_conj_eq hP h, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_map, h0,
          map_zero]
      obtain ⟨Q, rfl⟩ := X_dvd_iff.2 h0
      have hQ : Q.natDegree ≤ 2 * m := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
        rw [← coeff_X_mul]
        rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN'
        · exact htop
        · exact coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega))
      obtain ⟨A, hA, hA0, hAP⟩ := ih Q hQ fun z hz => by
        obtain ⟨t, ht, he⟩ := h z hz
        refine ⟨t, ht, mul_left_cancel₀ (ne_zero_of_norm_eq_one hz) ?_⟩
        rw [eval_mul, eval_X] at he
        rw [he, pow_succ']
        ring
      refine ⟨A, hA.trans m.le_succ, hA0, fun z hz => ?_⟩
      rw [eval_mul, eval_X, hAP z hz]
      ring
    · obtain ⟨b, hb1, hb, hb'⟩ := exists_root_pair hP h h0
      have hb0 : b ≠ 0 := norm_pos_iff.1 (one_pos.trans hb1)
      have hbc : b ≠ (conj b)⁻¹ := fun he => by
        have := congrArg norm he
        rw [norm_inv, Complex.norm_conj] at this
        exact (inv_lt_one_of_one_lt₀ hb1).not_gt (this ▸ hb1)
      obtain ⟨Q, rfl⟩ : (X - C b) * (X - C (conj b)⁻¹) ∣ P :=
        (pairwise_coprime_X_sub_C Function.injective_id hbc).mul_dvd
          (dvd_iff_isRoot.2 hb) (dvd_iff_isRoot.2 hb')
      have hQ0 : Q ≠ 0 := fun h1 => h0 (by simp [h1])
      have hQ : (C (-(conj b)⁻¹) * Q).natDegree ≤ 2 * m := by
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hQ0,
          natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
          natDegree_X_sub_C] at hP
        omega
      have key (z : ℂ) (hz : ‖z‖ = 1) : ((X - C b) * (X - C (conj b)⁻¹) * Q).eval z =
          (‖z - b‖ ^ 2 : ℝ) * z * (C (-(conj b)⁻¹) * Q).eval z := by
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        rw [eval_root_pair hb0 hz]
        ring
      have hzb (z : ℂ) (hz : ‖z‖ ≤ 1) : z - b ≠ 0 := fun he =>
        hz.not_gt (sub_eq_zero.1 he ▸ hb1)
      obtain ⟨A, hA, hA0, hAP⟩ := ih _ hQ fun z hz => by
        obtain ⟨t, ht, he⟩ := h z hz
        have hn : ‖z - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hzb z hz.le))
        refine ⟨t / ‖z - b‖ ^ 2, by positivity, mul_left_cancel₀
          (mul_ne_zero (Complex.ofReal_ne_zero.2 hn) (ne_zero_of_norm_eq_one hz)) ?_⟩
        rw [← key z hz, he, Complex.ofReal_div]
        have := Complex.ofReal_ne_zero.2 hn
        field_simp
        ring
      refine ⟨(X - C b) * A, ?_, fun z hz => ?_, fun z hz => ?_⟩
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X_sub_C]
        omega
      · simpa using ⟨hzb z hz, hA0 z hz⟩
      · rw [key z hz, hAP z hz, eval_mul, norm_mul, mul_pow]
        simp only [eval_sub, eval_X, eval_C]
        push_cast
        ring

/-- Positive values of `P z / z ^ m` on the unit circle bound the degree, since the coefficients are
conjugate symmetric. -/
private theorem natDegree_le_two_mul {P : ℂ[X]} {m : ℕ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ m) : P.natDegree ≤ 2 * m := by
  by_contra hN
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (not_le.1 hN)
  have he := reflect_conj_eq_mul_pow (k + 1) hk.le h
  rw [← add_assoc, ← hk] at he
  have h0 := congrArg (fun Q : ℂ[X] => Q.coeff 0) he
  have hP : P = 0 := by
    simpa [coeff_reflect, revAt_le, mul_coeff_zero] using h0
  simp [hP] at hN

/-- **Fejér–Riesz theorem** for a strictly positive trigonometric polynomial `P z / z ^ m` with
complex coefficients: on the unit circle it is the squared absolute value of a polynomial without
zeros in the closed unit disc. -/
theorem exists_eval_eq_norm_sq {P : ℂ[X]} {m : ℕ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ P.eval z = t * z ^ m) :
    ∃ A : ℂ[X], A.natDegree ≤ m ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → A.eval z ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → P.eval z = (‖A.eval z‖ ^ 2 : ℝ) * z ^ m :=
  exists_factor m P (natDegree_le_two_mul h) h

/-- A polynomial without zeros in the open unit disc is determined by its constant coefficient and
its absolute values on the unit circle, even among all polynomials. -/
theorem eq_of_norm_eval_eq {A B : ℂ[X]}
    (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z ≠ 0) (h0 : A.coeff 0 = B.coeff 0)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ = ‖B.eval z‖) : A = B := by
  let f : ℂ → ℂ := fun z => A.eval z / B.eval z
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz =>
    (A.differentiable.differentiableAt.div B.differentiable.differentiableAt
      (hB z (mem_ball_zero_iff.1 hz))).differentiableWithinAt
  have h1 : f 0 = 1 := by
    simp only [f, ← coeff_zero_eq_eval_zero, h0]
    exact div_self (by rw [coeff_zero_eq_eval_zero]; exact hB 0 (by simp))
  have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz => by
    rw [norm_div]
    exact div_le_one_of_le₀ (norm_eval_le_of_forall_norm_eq_one hB (fun w hw => (h w hw).le)
      (mem_ball_zero_iff.1 hz).le) (norm_nonneg _)
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hf
    (Metric.mem_ball_self one_pos) (fun z hz => by simpa [h1] using hle z hz)
  refine eq_of_infinite_eval_eq A B ((infinite_of_mem_nhds (0 : ℂ)
    (Metric.ball_mem_nhds 0 one_pos)).mono fun z hz => ?_)
  have := hc hz
  simp only [Function.const_apply, h1, f] at this
  exact (div_eq_one_iff_eq (hB z (mem_ball_zero_iff.1 hz))).1 this

private theorem exists_factor_real {P : ℝ[X]} {m : ℕ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ t : ℝ, 0 < t ∧ aeval z P = t * z ^ m) :
    ∃ A : ℝ[X], A.natDegree ≤ m ∧ A.coeff 0 = 1 ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ = 1 → aeval z P = (c * ‖aeval z A‖ ^ 2 : ℝ) * z ^ m := by
  obtain ⟨A, hA, hA0, hAP⟩ := exists_eval_eq_norm_sq (P := P.map (algebraMap ℝ ℂ)) (m := m)
    (by simpa only [eval_map_algebraMap] using h)
  simp only [eval_map_algebraMap] at hAP
  have ha : A.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hA0 0 (by simp)
  let B : ℂ[X] := C (A.coeff 0)⁻¹ * A
  have hB0 : B.coeff 0 = 1 := by simp [B, ha]
  have hBz (z : ℂ) (hz : ‖z‖ ≤ 1) : B.eval z ≠ 0 := by simpa [B, ha] using hA0 z hz
  have hBn (z : ℂ) : ‖A.eval z‖ = ‖A.coeff 0‖ * ‖B.eval z‖ := by
    simp [B, ha]
  have hconj : B.map (starRingEnd ℂ) = B := by
    refine eq_of_norm_eval_eq (fun z hz => hBz z hz.le) (by simp [hB0]) fun z hz => ?_
    have hz' : ‖conj z‖ = 1 := by rwa [Complex.norm_conj]
    have he : (B.map (starRingEnd ℂ)).eval z = conj (B.eval (conj z)) := by
      conv_lhs => rw [← Complex.conj_conj z, eval_map_apply]
    have hz0 := ne_zero_of_norm_eq_one hz
    have h1 := hAP _ hz'
    rw [aeval_conj, hAP z hz, map_mul, Complex.conj_ofReal, map_pow] at h1
    have h2 := mul_right_cancel₀ (pow_ne_zero m ((_root_.map_ne_zero _).2 hz0)) h1
    rw [Complex.ofReal_inj, hBn, hBn, mul_pow, mul_pow] at h2
    have h3 := mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 ha)) h2
    rw [he, Complex.norm_conj]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3).symm
  have hre (k : ℕ) : ((B.coeff k).re : ℂ) = B.coeff k := by
    refine Complex.conj_eq_iff_re.1 ?_
    conv_rhs => rw [← hconj, coeff_map]
  obtain ⟨R, hR⟩ : ∃ R : ℝ[X], R.map (algebraMap ℝ ℂ) = B := by
    refine (mem_lifts B).1 ((lifts_iff_coeff_lifts B).2 fun k => ⟨(B.coeff k).re, hre k⟩)
  have hRB (z : ℂ) : aeval z R = B.eval z := by rw [← hR, eval_map_algebraMap]
  refine ⟨R, ?_, ?_, fun z hz => by rw [hRB]; exact hBz z hz, ‖A.coeff 0‖ ^ 2, by positivity,
    fun z hz => ?_⟩
  · rw [← natDegree_map (algebraMap ℝ ℂ), hR]
    exact (natDegree_C_mul_le _ _).trans hA
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_one, ← hB0, ← hR, coeff_map, Complex.coe_algebraMap]
  · rw [hAP z hz, hRB, hBn, mul_pow]

/-- **Fejér–Riesz factorization**: a positive cosine polynomial, written as the real part of a
polynomial with real coefficients on the unit circle, is a constant multiple of the squared absolute
value of a polynomial with real coefficients, constant coefficient one and no zeros in the closed
unit disc. -/
theorem exists_re_aeval_eq {P : ℝ[X]} (h : ∀ z : ℂ, ‖z‖ = 1 → 0 < (aeval z P).re) :
    ∃ A : ℝ[X], A.natDegree ≤ P.natDegree ∧ A.coeff 0 = 1 ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → aeval z A ≠ 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ = 1 → (aeval z P).re = c * ‖aeval z A‖ ^ 2 := by
  let m := P.natDegree
  have he (z : ℂ) (hz : ‖z‖ = 1) :
      aeval z (C (1 / 2) * (P * X ^ m + P.reflect m)) = ((aeval z P).re : ℂ) * z ^ m := by
    rw [Complex.re_eq_add_conj, map_mul, map_add, map_mul, map_pow, aeval_X, aeval_C,
      aeval_reflect_of_norm_eq_one le_rfl hz]
    simp only [Complex.coe_algebraMap]
    push_cast; ring
  obtain ⟨A, hA, h0, hA0, c, hc, hAP⟩ := exists_factor_real fun z hz => ⟨_, h z hz, he z hz⟩
  refine ⟨A, hA, h0, hA0, c, hc, fun z hz => ?_⟩
  have hz0 := ne_zero_of_norm_eq_one hz
  exact Complex.ofReal_injective (mul_right_cancel₀ (pow_ne_zero m hz0)
    ((he z hz).symm.trans (hAP z hz)))

end Cslib.ForMathlib.FejerRiesz
