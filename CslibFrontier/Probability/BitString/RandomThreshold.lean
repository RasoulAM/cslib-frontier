/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Polynomial approximation of random Boolean functions

The normalized projection of a point mass onto a character family has value one at the
point. The sum of its squares off that point controls the error when interpolating a
random truth table. This gives a uniform approximation and, for a Hamming ball of
characters, a threshold degree bound.

## Main results

* `dens_abs_sum_erase_parityKernel_ge_le` bounds interpolation error at a fixed input.
* `dens_not_exists_approx_of_card_ge` gives uniform approximation on a prescribed family.
* `dens_not_isPTF_le` bounds the fraction of truth tables lacking a low-degree threshold.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercises 1.7 and 5.15][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} {F : Finset (Finset ι)}

/-- The uniform average of character products over the family `F`. By
`fourierCoeff_ite_eq` this is the Fourier projection of the point indicator scaled
by `2ⁿ / |F|` [O'Donnell, Exercise 5.15(a)][ODonnell2014]. -/
noncomputable def parityKernel (F : Finset (Finset ι)) (a x : ι → Bool) : ℝ :=
  (∑ S ∈ F, chi ℝ S a * chi ℝ S x) / #F

/-- The parity kernel is symmetric. -/
theorem parityKernel_comm (F : Finset (Finset ι)) (a x : ι → Bool) :
    parityKernel F a x = parityKernel F x a := by
  simp only [parityKernel, mul_comm]

/-- The diagonal of the parity kernel is one for any nonempty family. -/
theorem parityKernel_self (hF : F.Nonempty) (a : ι → Bool) : parityKernel F a a = 1 := by
  have h : (0 : ℝ) < #F := by exact_mod_cast hF.card_pos
  simp [parityKernel, chi_mul_self, div_self h.ne']

variable [Fintype ι] [DecidableEq ι]

/-- Fourier coefficients of the normalized projection of a point indicator. -/
theorem fourierCoeff_parityKernel (F : Finset (Finset ι)) (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (parityKernel F a) S = if S ∈ F then chi ℝ S a / #F else 0 := by
  have h : parityKernel F a = fun x =>
      ∑ T, (if T ∈ F then chi ℝ T a / #F else 0) * chi ℝ T x := by
    funext x
    simp only [parityKernel, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter, div_mul_eq_mul_div, sum_div]
  rw [h, fourierCoeff_sum_mul_chi]

/-- The mean square of the kernel is the reciprocal of the number of characters. -/
theorem expect_sq_parityKernel (F : Finset (Finset ι)) (a : ι → Bool) :
    𝔼 x, parityKernel F a x ^ 2 = 1 / (#F : ℝ) := by
  rw [expect_sq_eq_sum_fourierCoeff_sq]
  simp only [fourierCoeff_parityKernel, ite_pow, div_pow, sq (chi ℝ _ _), chi_mul_self,
    zero_pow (by decide : 2 ≠ 0), ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul]
  by_cases h : (#F : ℝ) = 0
  · simp [h]
  · field_simp

/-- The exact squared weight of the off-diagonal terms in random interpolation
[O'Donnell, Exercise 5.15(a)][ODonnell2014]. -/
theorem sum_erase_sq_parityKernel (hF : F.Nonempty) (x : ι → Bool) :
    ∑ a ∈ univ.erase x, parityKernel F a x ^ 2 = 2 ^ Fintype.card ι / (#F : ℝ) - 1 := by
  have h := expect_sq_parityKernel F x
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_iff (by positivity), ← add_sum_erase _ _ (mem_univ x),
    parityKernel_self hF, one_pow] at h
  simp_rw [parityKernel_comm F _ x]
  linarith [show 1 / (#F : ℝ) * 2 ^ Fintype.card ι = 2 ^ Fintype.card ι / (#F : ℝ) by ring]

variable {n : ℕ} {T : Finset (Finset (Fin n))} {ε : ℝ}

private theorem nonempty_and_interpolation_variance_le (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (hT : (1 - ε ^ 2 / (6 * n)) * 2 ^ n ≤ (#T : ℝ)) :
    T.Nonempty ∧ (2 : ℝ) ^ n / #T - 1 ≤ ε ^ 2 / (5 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ε ^ 2 ≤ (n : ℝ) := by nlinarith
  have hpos : 0 < 1 - ε ^ 2 / (6 * n) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    linarith
  have ht : (0 : ℝ) < #T := lt_of_lt_of_le (by positivity) hT
  refine ⟨card_pos.mp (by exact_mod_cast ht), ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hT (by positivity))
  rw [← mul_assoc]
  refine le_mul_of_one_le_left (by positivity) ?_
  field_simp
  nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hle)]

private theorem interpolation_tail_le (hn : 0 < n) (he : 0 < ε) :
    2 * exp (-(ε ^ 2) / (2 * (ε ^ 2 / (5 * n)))) ≤ 1 / 4 ^ n := by
  have h : (2 * (n : ℝ) + 1) * log 2 ≤ 5 * n / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [log_two_lt_d9]
  have hb := exp_le_exp.mpr h
  rw [add_mul, one_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 2),
    mul_comm 2 (n : ℝ), mul_assoc, exp_natCast_mul, two_mul, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) * 2 = 4 by norm_num] at hb
  rw [show -(ε ^ 2) / (2 * (ε ^ 2 / (5 * n))) = -(5 * (n : ℝ) / 2) by field_simp,
    exp_neg]
  field_simp
  linarith

/-- **Pointwise error for a random truth table** [O'Donnell, Exercise 5.15(b)][ODonnell2014].
At each fixed point the off-diagonal terms have magnitude below `ε` except on at most
a `4⁻ⁿ` fraction of all truth tables. -/
theorem dens_abs_sum_erase_parityKernel_ge_le (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (hT : (1 - ε ^ 2 / (6 * n)) * 2 ^ n ≤ (#T : ℝ)) (x : Fin n → Bool) :
    (dens ({f : (Fin n → Bool) → Bool |
      ε ≤ |∑ a ∈ univ.erase x, parityKernel T a x * signVal (f a)|} : Finset _) : ℝ) ≤
      1 / 4 ^ n := by
  obtain ⟨hne, hvar⟩ := nonempty_and_interpolation_variance_le hn he he' hT
  let c (a : Fin n → Bool) := if a = x then 0 else parityKernel T a x
  have hv : ∑ a, c a ^ 2 ≤ ε ^ 2 / (5 * n) := by
    rw [← add_sum_erase _ _ (mem_univ x)]
    simp only [c, ite_true, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [sum_congr rfl fun a ha => by rw [ite_eq_right (mem_erase.mp ha).1],
      sum_erase_sq_parityKernel hne, Fintype.card_fin]
    exact hvar
  have hs (f : (Fin n → Bool) → Bool) :
      ∑ a, c a * signVal (f a) = ∑ a ∈ univ.erase x, parityKernel T a x * signVal (f a) := by
    rw [← add_sum_erase _ _ (mem_univ x), show c x = 0 by simp [c], zero_mul, zero_add]
    exact sum_congr rfl fun a ha => by simp only [c, ite_eq_right (mem_erase.mp ha).1]
  simp_rw [← hs]
  exact (dens_abs_sum_mul_signVal_ge_le c (by positivity) hv he.le).trans
    (interpolation_tail_le hn he)

open Classical in
/-- **Uniform polynomial approximation of a random Boolean function**
[O'Donnell, Exercise 5.15(c)][ODonnell2014]. Except on a fraction at most `2⁻ⁿ` of
truth tables, a real polynomial supported on the prescribed family `T` achieves
strict error below `ε` at every input. -/
theorem dens_not_exists_approx_of_card_ge (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (hT : (1 - ε ^ 2 / (6 * n)) * 2 ^ n ≤ (#T : ℝ)) :
    (dens ({f : (Fin n → Bool) → Bool | ¬ ∃ q : (Fin n → Bool) → ℝ,
      (∀ S ∉ T, fourierCoeff q S = 0) ∧ ∀ x, |signVal (f x) - q x| < ε} : Finset _) : ℝ) ≤
      1 / 2 ^ n := by
  let bad (x : Fin n → Bool) : Finset ((Fin n → Bool) → Bool) :=
    {f | ε ≤ |∑ a ∈ univ.erase x, parityKernel T a x * signVal (f a)|}
  suffices (dens (univ.biUnion bad) : ℝ) ≤ 1 / 2 ^ n by
    refine le_trans (NNRat.cast_le.mpr (dens_le_dens ?_)) this
    intro f hf
    by_contra h
    refine (mem_filter.mp hf).2 ⟨fun x => ∑ a, signVal (f a) * parityKernel T a x, ?_, ?_⟩
    · intro S hS
      rw [fourierCoeff_sum_mul (fun a => signVal (f a)) (parityKernel T)]
      simp [fourierCoeff_parityKernel, hS]
    · intro x
      have hx : |∑ a ∈ univ.erase x, parityKernel T a x * signVal (f a)| < ε :=
        lt_of_not_ge fun hx => h (mem_biUnion.mpr
          ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)
      have hne := (nonempty_and_interpolation_variance_le hn he he' hT).1
      dsimp only
      rw [← add_sum_erase _ _ (mem_univ x), parityKernel_self hne, mul_one,
        sub_add_cancel_left, abs_neg]
      simpa only [mul_comm] using hx
  refine le_trans (NNRat.cast_le.mpr dens_biUnion_le) ?_
  refine le_trans (le_of_eq (map_sum (NNRat.castHom ℝ) (fun x => (bad x).dens) univ)) ?_
  refine (sum_le_sum fun x _ => dens_abs_sum_erase_parityKernel_ge_le hn he he' hT x).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  field_simp
  exact le_rfl

private theorem card_low_degree_ge (hn : 0 < n) :
    (1 - (1 / 2 : ℝ) ^ 2 / (6 * n)) * 2 ^ n ≤
      (#{S : Finset (Fin n) | #S ≤ ⌊(n : ℝ) / 2 + √(n * log (24 * n) / 2)⌋₊} : ℝ) := by
  let r := √((n : ℝ) * log (24 * n) / 2)
  let k := ⌊(n : ℝ) / 2 + r⌋₊
  let tail : Finset (Fin n → Bool) := {x | 2 * r ≤ ∑ i, (-1 : ℝ) * signVal (x i)}
  have ht : (tail.dens : ℝ) ≤ 1 / (24 * n) := by
    have hlog : 0 ≤ log (24 * (n : ℝ)) := log_nonneg (by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hv : ∑ _ : Fin n, (-1 : ℝ) ^ 2 ≤ n := by simp
    refine (dens_sum_mul_signVal_ge_le (fun _ : Fin n => (-1 : ℝ))
      (by positivity) hv (by unfold r; positivity : 0 ≤ 2 * r)).trans_eq ?_
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ n * log (24 * n) / 2),
      show -(2 ^ 2 * (n * log (24 * n) / 2)) / (2 * n) = -log (24 * (n : ℝ)) by
        field_simp,
      exp_neg, exp_log (by positivity), one_div]
  have hi : #{S : Finset (Fin n) | ¬ #S ≤ k} ≤ #tail := by
    refine card_le_card_of_injOn (fun S i => decide (i ∈ S)) ?_ ?_
    · intro S hS
      have h := Nat.lt_of_floor_lt (show k < #S from lt_of_not_ge (mem_filter.mp hS).2)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [neg_one_mul, sum_neg_distrib, sum_signVal_eq_card_sub_two_mul_weight,
        Fintype.card_fin, weight, decide_eq_true_eq, filter_mem_eq_inter, univ_inter]
      linarith
    · intro S _ U _ h
      ext i
      simpa using congrFun h i
  rw [dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ (by positivity)] at ht
  have hsum := card_filter_add_card_filter_not (s := univ) (fun S : Finset (Fin n) => #S ≤ k)
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at hsum
  have hcard : (2 : ℝ) ^ n ≤ (#{S : Finset (Fin n) | #S ≤ k} : ℝ) + #tail := by
    exact_mod_cast hsum.ge.trans (Nat.add_le_add_left hi _)
  rw [show (1 / 2 : ℝ) ^ 2 / (6 * n) = 1 / (24 * n) by ring]
  change _ ≤ (#{S : Finset (Fin n) | #S ≤ k} : ℝ)
  linarith

open Classical in
/-- **Threshold degree of a random Boolean function** [O'Donnell, Exercise 5.15(d)][ODonnell2014].
For positive dimension the degree is at most `n/2 + √(n log(24n)/2)` except on a
fraction at most `2⁻ⁿ` of truth tables. The logarithm is natural. The degree bound
first improves on the trivial bound `n` at `n = 12`. -/
theorem dens_not_isPTF_le (hn : 0 < n) :
    (dens ({f : (Fin n → Bool) → Bool |
      ¬ IsPTF ⌊(n : ℝ) / 2 + √(n * log (24 * n) / 2)⌋₊ f} : Finset _) : ℝ) ≤
      1 / 2 ^ n := by
  refine le_trans (NNRat.cast_le.mpr (dens_le_dens ?_))
    (dens_not_exists_approx_of_card_ge hn (by norm_num) (by norm_num) (card_low_degree_ge hn))
  intro f hf
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rintro ⟨q, hq, ha⟩
  refine (mem_filter.mp hf).2 ⟨q, hq, fun x => ?_⟩
  have h := abs_lt.mp (ha x)
  cases hfx : f x <;> simp only [hfx, signVal_false, signVal_true] at h ⊢ <;> linarith

end Cslib.BitString
