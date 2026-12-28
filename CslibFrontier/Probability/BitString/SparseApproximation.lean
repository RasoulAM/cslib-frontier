/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Probability.Concentration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sparse uniform approximation from the Fourier one-norm

Sample characters in proportion to the absolute values of their Fourier coefficients.
Hoeffding's inequality and a union bound give a short signed sum approximating the
function after scaling. For a Boolean target, accuracy below one gives an exact
majority representation [O'Donnell, Theorem 5.12 and Corollary 5.13][ODonnell2014].

## Main results

* `exists_sparse_approx_of_sum_abs_fourierCoeff` gives strict pointwise error control.
* `exists_majority_parityOn` represents a Boolean function by a majority of signed
  parities and a strict polynomial threshold function on the same family.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Theorem 5.12 and Corollary 5.13][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real

variable {n s : ℕ} {δ L : ℝ}

private theorem sparse_union_lt_one (hn : 0 < n) (hd : 0 < δ) (hL : 0 < L)
    (hs : 4 * n * L ^ 2 / δ ^ 2 ≤ s) :
    (2 : ℝ) ^ n * (2 * exp (-(s * (δ / L) ^ 2) / 2)) < 1 := by
  have he : (n + 1 : ℝ) * log 2 < s * (δ / L) ^ 2 / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine lt_of_lt_of_le (b := 2 * (n : ℝ)) (by nlinarith [log_two_lt_d9]) ?_
    rw [div_pow]
    field_simp
    linarith [(div_le_iff₀ (by positivity)).mp hs]
  rw [neg_div, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h := exp_lt_exp.mpr he
  rwa [add_mul, one_mul, exp_add, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at h

private theorem exists_signed_samples (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hf : f ≠ 0) (hd : 0 < δ) (hs : 4 * n * (∑ S, |fourierCoeff f S|) ^ 2 / δ ^ 2 ≤ s) :
    ∃ (T : Fin s → Finset (Fin n)) (b : Fin s → Bool), ∀ x,
      |f x - ((∑ S, |fourierCoeff f S|) / s) *
        ∑ i, signVal (b i) * chi ℝ (T i) x| < δ := by
  let A := ∑ S, |fourierCoeff f S|
  have hA : 0 < A := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact (abs_pos.mpr hx).trans_le (abs_le_sum_abs_fourierCoeff f x)
  let p : PMF (Finset (Fin n)) :=
    PMF.ofFintype (fun S => ENNReal.ofReal (|fourierCoeff f S| / A)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← sum_div,
        div_self hA.ne', ENNReal.ofReal_one])
  let b (S : Finset (Fin n)) := decide (fourierCoeff f S < 0)
  let v (x : Fin n → Bool) (S : Finset (Fin n)) := signVal (b S) * chi ℝ S x
  have hv (x S) : |v x S| ≤ 1 := by simp [v, chi_eq_signVal_parityOn, abs_mul]
  have hmean (x : Fin n → Bool) : ∑ S, (p S).toReal * v x S = f x / A := by
    conv_rhs => rw [← sum_fourierCoeff_mul_chi f x, sum_div]
    refine sum_congr rfl fun S _ => ?_
    have hb : |fourierCoeff f S| * signVal (b S) = fourierCoeff f S := by
      by_cases h : fourierCoeff f S < 0
      · simp [b, h, abs_of_neg h]
      · simp [b, h, abs_of_nonneg (le_of_not_gt h)]
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity :
      0 ≤ |fourierCoeff f S| / A), v, div_mul_eq_mul_div, ← mul_assoc, hb]
  have hs' : 0 < s := Nat.cast_pos.mp (lt_of_lt_of_le
    (by positivity : 0 < 4 * n * A ^ 2 / δ ^ 2) hs)
  obtain ⟨T, ht⟩ := Probability.PMF.exists_samples_close hs' p v hv (div_pos hd hA).le
    (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc, mul_left_comm] using sparse_union_lt_one hn hd hA hs)
  refine ⟨T, b ∘ T, fun x => ?_⟩
  have h := ht x
  rw [hmean, abs_sub_comm, lt_div_iff₀ hA] at h
  refine lt_of_eq_of_lt ?_ h
  conv_rhs => rhs; rw [← abs_of_pos hA]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hA.ne']
  simp only [Function.comp_apply, v, A, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm]

private theorem signed_samples_support (T : Fin s → Finset (Fin n)) (b : Fin s → Bool)
    (S : Finset (Fin n)) (hS : S ∉ univ.image T) :
    fourierCoeff (fun x => ∑ i, signVal (b i) * chi ℝ (T i) x) S = 0 := by
  rw [fourierCoeff_sum_mul (fun i => signVal (b i)) (fun i => chi ℝ (T i))]
  exact sum_eq_zero fun i _ => by
    have h : T i ≠ S := fun he => hS (mem_image.mpr ⟨i, mem_univ i, he⟩)
    simp [fourierCoeff_chi, h]

/-- **Sparse uniform approximation** [O'Donnell, Theorem 5.12][ODonnell2014].
For positive dimension any real function admits a polynomial with at most `s`
Fourier terms and strict uniform error below `δ` once `s ≥ 4n ‖f̂‖₁² / δ²`. -/
theorem exists_sparse_approx_of_sum_abs_fourierCoeff (hn : 0 < n) {f : (Fin n → Bool) → ℝ}
    (hd : 0 < δ) (hs : 4 * n * (∑ S, |fourierCoeff f S|) ^ 2 / δ ^ 2 ≤ s) :
    ∃ q : (Fin n → Bool) → ℝ, #{S | fourierCoeff q S ≠ 0} ≤ s ∧ ∀ x, |f x - q x| < δ := by
  by_cases hf : f = 0
  · subst f
    exact ⟨fun _ => 0, by simp [fourierCoeff_const], fun x => by simpa using hd⟩
  obtain ⟨T, b, h⟩ := exists_signed_samples hn hf hd hs
  refine ⟨_, ?_, h⟩
  refine le_trans (card_le_card ?_) (card_image_le (s := univ) (f := T) |>.trans_eq (by simp))
  intro S hS
  by_contra hmem
  apply (mem_filter.mp hS).2
  rw [fourierCoeff_const_mul, signed_samples_support T b S hmem, mul_zero]

private theorem majority_of_signed_samples {f : (Fin n → Bool) → Bool}
    (T : Fin s → Finset (Fin n)) (b : Fin s → Bool) (h : ∀ x, 0 < signVal (f x) *
      ∑ i, signVal (b i) * chi ℝ (T i) x) (x : Fin n → Bool) :
    f x = majority s (fun i => b i ^^ parityOn (T i) x) := by
  let y := fun i => b i ^^ parityOn (T i) x
  have hf : 0 < signVal (f x) * ∑ i, signVal (y i) := by
    simpa only [y, signVal_xor, chi_eq_signVal_parityOn] using h x
  have hm := signVal_majority_mul_sum_signVal_nonneg y
  change f x = majority s y
  cases he : f x <;> cases he' : majority s y <;>
    simp only [he, he', signVal_false, signVal_true, one_mul, neg_one_mul] at hf hm ⊢ <;>
    linarith

/-- **Majority of signed parities** [O'Donnell, Corollary 5.13][ODonnell2014].
The family of sampled characters gives a strict PTF of sparsity at most `s`.
The majority uses exactly `s` possibly repeated parities, with `b` selecting negations. -/
theorem exists_majority_parityOn (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    let s := ⌈4 * n * (∑ S, |fourierCoeff (fun x => signVal (f x)) S|) ^ 2⌉₊
    ∃ (T : Fin s → Finset (Fin n)) (b : Fin s → Bool),
      #(univ.image T) ≤ s ∧ IsPTFOn (univ.image T) f ∧
      ∀ x, f x = majority s (fun i => b i ^^ parityOn (T i) x) := by
  intro m
  let g := fun x => signVal (f x)
  let A := ∑ S, |fourierCoeff g S|
  have hA : 0 < A := zero_lt_one.trans_le (one_le_sum_abs_fourierCoeff_signVal f)
  have hg : g ≠ 0 := by
    intro he
    have h : signVal (f 0) = 0 := congrFun he 0
    cases hb : f 0 <;> simp [hb] at h
  have hm : 4 * n * A ^ 2 / 1 ^ 2 ≤ (m : ℝ) := by
    rw [one_pow, div_one]
    exact Nat.le_ceil _
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨T, b, h⟩ := exists_signed_samples hn hg one_pos hm
  have hpos (x : Fin n → Bool) :
      0 < signVal (f x) * ∑ i, signVal (b i) * chi ℝ (T i) x := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ A / m)
    have hx := abs_lt.mp (h x)
    rw [mul_left_comm]
    cases he : f x <;> simp only [g, he, signVal_true, signVal_false, A] at hx ⊢ <;> linarith
  exact ⟨T, b, card_image_le.trans_eq (by simp), ⟨_, signed_samples_support T b, hpos⟩,
    majority_of_signed_samples T b hpos⟩

-- In zero dimensions the sample bound permits no terms, which cannot approximate
-- the constant one to strict error below one.
private example : ¬ ∃ q : (Fin 0 → Bool) → ℝ,
    #{S | fourierCoeff q S ≠ 0} ≤ 0 ∧ ∀ x, |1 - q x| < 1 := by
  rintro ⟨q, hs, hq⟩
  have he : ∀ S, fourierCoeff q S = 0 := by
    simpa only [Nat.le_zero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies,
      not_ne_iff] using hs
  have hx := hq 0
  rw [← sum_fourierCoeff_mul_chi q 0] at hx
  simp [he] at hx

end Cslib.BitString
