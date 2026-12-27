/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Foundations.Analysis.Complex.ZeroFreePolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Minimum delay prediction filters

A filter has minimum delay if all its zeros are inside the unit circle, so that its inverse is
stable. As a polynomial in the unit delay `w = z⁻¹` it then has no zero in the closed unit disc.

## Main results

* `Cslib.LinearPrediction.forall_aeval_ne_zero_iff_exists_stepUp`: the stability test. A filter
  has minimum delay exactly if it has reflection coefficients of magnitude less than one.
* `Cslib.LinearPrediction.HasAutocorrelation.aeval_levinson_ne_zero`: the best predictor has minimum
  delay if its error is not zero.

## References

* [A. Gersho and R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], §4.7
-/

public section

open Polynomial

namespace Cslib.LinearPrediction

private theorem eval_reflect_succ (A : ℝ[X]) {m : ℕ} (hA : A.natDegree ≤ m) (w : ℂ) :
    aeval w (A.reflect (m + 1)) = w * aeval w (A.reflect m) := by
  have : A.reflect (m + 1) = X * A.reflect m := by
    have := reflect_mul (1 : ℝ[X]) A (F := 1) (G := m) (by simp) hA
    rw [one_mul, add_comm] at this
    rw [this, reflect_one, pow_one]
  rw [this, map_mul, aeval_X]

private theorem aeval_stepUp_ne_zero_and_norm_le {κ : ℕ → ℝ} {m : ℕ} (hκ : ∀ i < m, |κ i| < 1)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (stepUp κ m) ≠ 0 ∧ ‖aeval w ((stepUp κ m).reflect m)‖ ≤ ‖aeval w (stepUp κ m)‖ := by
  induction m with
  | zero => simp [stepUp]
  | succ m ih =>
    obtain ⟨h0, hle⟩ := ih fun i hi => hκ i (hi.trans m.lt_succ_self)
    have hk := hκ m m.lt_succ_self
    set a := aeval w (stepUp κ m) with ha
    set b := aeval w ((stepUp κ m).reflect (m + 1)) with hb
    have hba : ‖b‖ ≤ ‖a‖ := by
      rw [hb, eval_reflect_succ _ (natDegree_stepUp_le κ m), norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hle
    have h₁ : aeval w (stepUp κ (m + 1)) = a + κ m * b := by simp [stepUp, stepUpOnce, ha, hb]
    have h₂ : aeval w ((stepUp κ (m + 1)).reflect (m + 1)) = b + κ m * a := by
      simp [reflect_stepUp_succ, ha, hb]
    have hpos : 0 < ‖a‖ := norm_pos_iff.2 h0
    rw [h₁, h₂]
    constructor
    · intro h
      have : ‖a‖ = |κ m| * ‖b‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (κ m), norm_nonneg b]
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      have hsq : Complex.normSq b ≤ Complex.normSq a := by
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; gcongr
      have hk2 : κ m ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hk.le
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul] at hsq ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hk2) (sub_nonneg.2 hsq)]

/-- **Minimum delay**: a filter whose reflection coefficients have magnitude less than one has no
zero with `‖w‖ ≤ 1`, where `w = z⁻¹` is the unit delay. All its zeros `z` are inside the unit
circle. -/
theorem aeval_stepUp_ne_zero {κ : ℕ → ℝ} {m : ℕ} (hκ : ∀ i < m, |κ i| < 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : aeval w (stepUp κ m) ≠ 0 :=
  (aeval_stepUp_ne_zero_and_norm_le hκ hw).1

/-- For a real filter without zeros in the closed unit disc, the reversed filter is not larger
there. -/
private theorem norm_aeval_reflect_le {A : ℝ[X]} {m : ℕ} (hA : A.natDegree ≤ m)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖aeval w (A.reflect m)‖ ≤ ‖aeval w A‖ := by
  have := ForMathlib.Polynomial.norm_eval_le_of_forall_norm_eq_one
    (A := (A.reflect m).map (algebraMap ℝ ℂ)) (B := A.map (algebraMap ℝ ℂ))
    (by simpa only [eval_map_algebraMap] using fun z hz => h z hz.le) (fun z hz => ?_) hw
  · simpa only [eval_map_algebraMap] using this
  · rw [eval_map_algebraMap, eval_map_algebraMap,
      ForMathlib.Polynomial.aeval_reflect_of_norm_eq_one hA hz, norm_mul, norm_pow, hz, one_pow,
      one_mul, RCLike.norm_conj]

/-- For a filter without zeros in the closed unit disc the last coefficient has a smaller magnitude
than the first one. -/
private theorem abs_coeff_lt_abs_coeff_zero {A : ℝ[X]} {m : ℕ} (hm : m ≠ 0) (hA : A.natDegree ≤ m)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) : |A.coeff m| < |A.coeff 0| := by
  have h1 : A.coeff 0 ≠ 0 := fun h1 => h 0 (by simp) (by
    rw [← coeff_zero_eq_aeval_zero', h1, map_zero])
  rcases hA.lt_or_eq with hA | rfl
  · rw [coeff_eq_zero_of_natDegree_lt hA, abs_zero]; exact abs_pos.2 h1
  let P := A.map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 := fun h0 => h1 (by simpa [P] using congrArg (fun Q : ℂ[X] => Q.coeff 0) h0)
  have hsp := IsAlgClosed.splits P
  have hr (ρ : ℂ) (hρ : ρ ∈ P.roots) : 1 < ‖ρ‖ := by
    by_contra hle
    rw [mem_roots hP0, IsRoot, eval_map_algebraMap] at hρ
    exact h ρ (not_lt.1 hle) hρ
  have hprod : 1 < ‖P.roots.prod‖ := by
    have hne : P.roots ≠ 0 := by
      rw [← Multiset.card_pos, ← hsp.natDegree_eq_card_roots, natDegree_map]
      exact Nat.pos_of_ne_zero hm
    obtain ⟨ρ, hρ⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hρ
    have h₂ : 1 ≤ (s.map fun σ => ‖σ‖).prod := Multiset.one_le_prod_map fun σ hσ =>
      (hr σ (hs ▸ Multiset.mem_cons_of_mem hσ)).le
    have h₃ : ‖s.prod‖ = (s.map fun σ => ‖σ‖).prod := map_multiset_prod (normHom : ℂ →*₀ ℝ) s
    rw [hs, Multiset.prod_cons, norm_mul, h₃]
    exact one_lt_mul_of_lt_of_le (hr ρ hρ) h₂
  have h₄ := congrArg norm hsp.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, leadingCoeff,
    natDegree_map, coeff_map, coeff_map, Complex.coe_algebraMap, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h₄
  rw [h₄]
  refine lt_mul_of_one_lt_right (abs_pos.2 fun h0 => ?_) hprod
  exact h1 (by rw [leadingCoeff_eq_zero.1 h0, coeff_zero])

/-- **The stability test**: a filter has no zero in the closed unit disc exactly if it has
reflection coefficients of magnitude less than one. -/
theorem forall_aeval_ne_zero_iff_exists_stepUp {A : ℝ[X]} {m : ℕ} (hA : A.natDegree ≤ m)
    (h1 : A.coeff 0 = 1) :
    (∀ w : ℂ, ‖w‖ ≤ 1 → aeval w A ≠ 0) ↔ ∃ κ : ℕ → ℝ, (∀ i < m, |κ i| < 1) ∧ A = stepUp κ m := by
  refine ⟨fun h => ?_, fun ⟨κ, hκ, he⟩ w hw => he ▸ aeval_stepUp_ne_zero hκ hw⟩
  induction m generalizing A with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [eq_C_of_natDegree_le_zero hA, h1, map_one]; rfl
  | succ m ih =>
    set c := A.coeff (m + 1) with hc
    have hc1 : |c| < 1 := by
      simpa [h1] using abs_coeff_lt_abs_coeff_zero m.succ_ne_zero hA h
    have hc2 : 1 - c ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hc1)).ne'
    set R := A.reflect (m + 1) with hR
    have hRk (k : ℕ) (hk : k ≤ m + 1) : R.coeff k = A.coeff (m + 1 - k) := by
      rw [hR, coeff_reflect, revAt_le hk]
    have hS : stepDown m A = C (1 - c ^ 2)⁻¹ * (A - C c * R) := rfl
    have hd : (stepDown m A).natDegree ≤ m := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hS, coeff_C_mul, coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk'
      · rw [hRk _ le_rfl, Nat.sub_self, h1, mul_one, ← hc, sub_self, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk'), coeff_eq_zero_of_natDegree_lt
          ((natDegree_reflect_le.trans (max_le le_rfl hA)).trans_lt hk'), mul_zero, sub_zero,
          mul_zero]
    have h0 : (stepDown m A).coeff 0 = 1 := by
      rw [hS, coeff_C_mul, coeff_sub, coeff_C_mul, hRk 0 (Nat.zero_le _), Nat.sub_zero, h1, ← hc,
        ← sq, inv_mul_cancel₀ hc2]
    obtain ⟨κ, hκ, he⟩ := ih hd h0 fun w hw h' => by
      have h₁ : aeval w A = c * aeval w R := by
        have : aeval w (stepDown m A) = ((1 - c ^ 2 : ℝ) : ℂ)⁻¹ * (aeval w A - c * aeval w R) := by
          simp [hS]
        rw [this, mul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero] at h'
        exact sub_eq_zero.1 (h'.resolve_left hc2)
      have h₂ := norm_aeval_reflect_le hA h hw
      have h₃ := norm_pos_iff.2 (h w hw)
      have h₄ : ‖aeval w A‖ = |c| * ‖aeval w R‖ := by
        rw [h₁, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg c, norm_nonneg (aeval w R)]
    refine ⟨Function.update κ m c, fun i hi => ?_, ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi.ne]; exact hκ i hi
    · rw [stepUp, Function.update_self, stepUp_congr (κ' := κ) fun i hi =>
        Function.update_of_ne hi.ne _ _, ← he]
      exact (stepUpOnce_stepDown (sub_ne_zero.1 hc2).symm).symm

section Stationary
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

/-- **The minimum delay property** of the best predictors, as long as the prediction is not
perfect. -/
theorem HasAutocorrelation.aeval_levinson_ne_zero (h : HasAutocorrelation x r) {m : ℕ}
    (hD : (levinson r m).error ≠ 0) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (levinson r m).poly ≠ 0 := by
  rw [poly_levinson_eq_stepUp]
  refine aeval_stepUp_ne_zero (fun i hi => h.abs_reflection_lt_one ?_) hw
  induction m with
  | zero => exact absurd hi i.not_lt_zero
  | succ m ih =>
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
    · exact hD
    · exact ih (left_ne_zero_of_mul (by rwa [error_levinson_succ] at hD)) hi

end Stationary

/-- The polynomial of Problem 4.13 has the reflection coefficients `1 / 2`, `0` and `1 / 2`, so it
is a minimum delay filter. -/
private example {w : ℂ} (hw : ‖w‖ ≤ 1) :
    aeval w (1 + C (1 / 2) * X + C (1 / 4) * X ^ 2 + C (1 / 2) * X ^ 3 : ℝ[X]) ≠ 0 := by
  let κ (i : ℕ) : ℝ := if i = 1 then 0 else 1 / 2
  have h : (1 + C (1 / 2) * X + C (1 / 4) * X ^ 2 + C (1 / 2) * X ^ 3 : ℝ[X]) = stepUp κ 3 := by
    have h1 : stepUp κ 1 = 1 + C (1 / 2) * X := by simp [stepUp, stepUpOnce, κ]
    have h2 : stepUp κ 2 = 1 + C (1 / 2) * X := by rw [stepUp, h1]; simp [stepUpOnce, κ]
    rw [stepUp, h2]
    ext k
    simp only [stepUpOnce, κ, coeff_add, coeff_C_mul, coeff_reflect, coeff_one, coeff_X,
      coeff_X_pow]
    rcases le_or_gt k 3 with hk | hk
    · interval_cases k <;> norm_num [revAt_le]
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  rw [h]
  exact aeval_stepUp_ne_zero (fun i _ => by dsimp only [κ]; split_ifs <;> norm_num [abs_of_pos]) hw

end Cslib.LinearPrediction
