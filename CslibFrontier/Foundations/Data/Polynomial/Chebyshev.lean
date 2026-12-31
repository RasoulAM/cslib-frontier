/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Lemmas

Properties of the Chebyshev polynomials `T_n` of the first kind (`Polynomial.Chebyshev.T`):

* **Growth beyond `1`**: for `μ ≥ 0` and every `n : ℕ`, `T_n(1 + μ) ≥ 1 + n² μ`
  (`Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`), since its successive
  differences at `1 + μ` grow by at least `(2 k + 1) μ`.
* **Chebyshev-basis splitting**: `chebQuot`, `chebRem`, `chebSum`, and `chebSum_split` split any
  length-`2 * M` Chebyshev expansion over a commutative ring `R` at `T_M` via
  `Polynomial.Chebyshev.T_mul_T`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot`: length-`M` quotient Chebyshev coefficient
  vector for splitting a length-`2 * M` expansion at `T_M`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebRem`: length-`M` remainder Chebyshev coefficient
  vector for splitting a length-`2 * M` expansion at `T_M`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebSum`: Chebyshev-basis polynomial evaluation
  `∑ i : Fin N, c i * (Polynomial.Chebyshev.T R i.val).eval x`.

## Main results

* `Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`:
  `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.two_pow_le_eval_T`,
  `Cslib.ForMathlib.Polynomial.Chebyshev.two_pow_le_eval_T_mul_sqrt`:
  `2 ^ t ≤ T_t(y)` for `y ≥ 2`, and `2 ^ u ≤ T_{(⌊√k⌋ + 1) * u}(1 + 2 / (k - 1))` for `k ≥ 2`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.sum_abs_coeff_T_le`,
  `Cslib.ForMathlib.Polynomial.Chebyshev.abs_coeff_T_le`: the `ℓ₁` coefficient norm (and every
  coefficient) of `T_r` over `ℝ` is bounded by `3 ^ r`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.eval_T_mul_T`: product-to-sum identity
  `2 * T_m(x) * T_k(x) = T_{m + k}(x) + T_{m - k}(x)` over any commutative ring.
* `Cslib.ForMathlib.Polynomial.Chebyshev.eval_T_three`: explicit cubic identity
  `(T R 3).eval x = 4 * x ^ 3 - 3 * x` over any commutative ring.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebSum_split`: exact splitting identity
  `chebSum c x = (Polynomial.Chebyshev.T R M).eval x * chebSum (chebQuot M c) x +
  chebSum (chebRem M c) x`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.exists_chebSum_of_coeff_eq_zero`: every polynomial over a
  field `R` with `2 ≠ 0` and vanishing coefficients from degree `N` onward is a linear combination
  of `T_0, …, T_{N - 1}`.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace Cslib.ForMathlib.Polynomial.Chebyshev

/-- **Growth of Chebyshev polynomials beyond `1`**: `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`. -/
theorem one_add_sq_mul_le_eval_T (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 + n ^ 2 * μ ≤ (T ℝ n).eval (1 + μ) := by
  set a : ℕ → ℝ := fun k => (T ℝ k).eval (1 + μ)
  have hrec (k : ℕ) : a (k + 2) = 2 * (1 + μ) * a (k + 1) - a k := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
      eval_ofNat, eval_X]
  -- the increments grow: `a (k + 1) - a k ≥ (2k + 1) μ`
  suffices h : ∀ k : ℕ, 1 + k ^ 2 * μ ≤ a k ∧ (2 * k + 1) * μ ≤ a (k + 1) - a k from (h n).1
  intro k
  induction k with
  | zero => simp [a]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have h₃ : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 * μ ≤ a (k + 1) := by cast_nlinarith
    refine ⟨h₃, ?_⟩
    have ha1 : 1 ≤ a (k + 1) := (le_add_of_nonneg_right (by positivity)).trans h₃
    have ha : μ ≤ μ * a (k + 1) := by nlinarith
    rw [hrec]
    cast_nlinarith

/-- For `y ≥ 2`, the Chebyshev polynomial `T_t` grows at least as fast as `2 ^ t`. -/
theorem two_pow_le_eval_T (t : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (2 : ℝ) ^ t ≤ (T ℝ t).eval y := by
  suffices h : ∀ k : ℕ,
      (2 : ℝ) ^ k ≤ (T ℝ k).eval y ∧ 2 * (T ℝ k).eval y ≤ (T ℝ (k + 1 : ℕ)).eval y from (h t).1
  intro k
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hpow : (2 : ℝ) ^ (k + 1) ≤ (T ℝ (k + 1 : ℕ)).eval y := by
      rw [pow_succ']
      linarith
    refine ⟨hpow, ?_⟩
    have hrec : (T ℝ (k + 2 : ℕ)).eval y =
        2 * y * (T ℝ (k + 1 : ℕ)).eval y - (T ℝ k).eval y := by
      rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, T_add_two]
      simp [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
    have hpos : 0 ≤ (T ℝ (k + 1 : ℕ)).eval y := (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1)).trans hpow
    nlinarith

/-- Chebyshev amplification at `1 + 2 / (k - 1)`: for `k ≥ 2` and any `u : ℕ`,
`2 ^ u ≤ T_{(⌊√k⌋ + 1) * u}(1 + 2 / (k - 1))`. -/
theorem two_pow_le_eval_T_mul_sqrt {k : ℕ} (hk : 2 ≤ k) (u : ℕ) :
    (2 : ℝ) ^ u ≤ (T ℝ ((Nat.sqrt k + 1) * u : ℕ)).eval (1 + 2 / ((k : ℝ) - 1)) := by
  set m : ℕ := Nat.sqrt k + 1
  have hsub : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hkm : (k : ℝ) < (m : ℝ) ^ 2 := by
    exact_mod_cast (by simpa only [pow_two] using Nat.lt_succ_sqrt k : k < m ^ 2)
  have hTm : (2 : ℝ) ≤ (T ℝ m).eval (1 + 2 / ((k : ℝ) - 1)) := by
    have h1 := one_add_sq_mul_le_eval_T m (μ := 2 / ((k : ℝ) - 1)) (by positivity)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 * (2 / ((k : ℝ) - 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hsub]
      nlinarith
    linarith
  rw [Nat.cast_mul, mul_comm (m : ℤ), T_mul, eval_comp]
  exact two_pow_le_eval_T u hTm

/-- The `ℓ₁` coefficient norm of the real Chebyshev polynomial `T_r` is at most `3 ^ r`. -/
theorem sum_abs_coeff_T_le : ∀ r : ℕ, ((T ℝ r).sum fun _ a => |a|) ≤ (3 : ℝ) ^ r
  | 0 => by
    rw [Nat.cast_zero, T_zero, ← C_1, sum_C_index abs_zero]
    norm_num
  | 1 => by
    rw [Nat.cast_one, T_one, ← mul_one (X : ℝ[X]),
      Cslib.ForMathlib.Polynomial.sum_X_mul_eq abs_zero, ← C_1, sum_C_index abs_zero]
    norm_num
  | m + 2 => by
    rw [Nat.cast_add, Nat.cast_ofNat, T_add_two, ← Nat.cast_succ,
      show (2 : ℝ[X]) * X * T ℝ ((m + 1 : ℕ) : ℤ) =
        C 2 * (X * T ℝ ((m + 1 : ℕ) : ℤ)) by rw [map_ofNat, mul_assoc]]
    have hsub := Cslib.ForMathlib.Polynomial.sum_sub_le_of_subadditive
      abs_zero abs_neg abs_add_le (C 2 * (X * T ℝ ((m + 1 : ℕ) : ℤ))) (T ℝ (m : ℤ))
    have hmul := Cslib.ForMathlib.Polynomial.sum_C_mul_le_of_submultiplicative
      abs_zero abs_add_le (fun a b => (abs_mul a b).le) (2 : ℝ) (X * T ℝ ((m + 1 : ℕ) : ℤ))
    rw [Cslib.ForMathlib.Polynomial.sum_X_mul_eq abs_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      at hmul
    have hm1 := sum_abs_coeff_T_le (m + 1)
    have hm := sum_abs_coeff_T_le m
    have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    have h3 : (3 : ℝ) ^ (m + 2) = 3 * (3 : ℝ) ^ (m + 1) := pow_succ' 3 (m + 1)
    linarith

/-- Every coefficient of the real Chebyshev polynomial `T_r` has absolute value at most `3 ^ r`. -/
theorem abs_coeff_T_le (r k : ℕ) : |(T ℝ r).coeff k| ≤ (3 : ℝ) ^ r := by
  by_cases hk : k ∈ (T ℝ r).support
  · exact (Finset.single_le_sum (fun _ _ => abs_nonneg _) hk).trans (sum_abs_coeff_T_le r)
  · rw [notMem_support_iff.mp hk, abs_zero]
    positivity

/-- Product-to-sum identity for evaluated Chebyshev polynomials of the first kind:
`2 * T_m(x) * T_k(x) = T_{m + k}(x) + T_{m - k}(x)`. -/
theorem eval_T_mul_T {R : Type*} [CommRing R] (m k : ℤ) (x : R) :
    2 * (T R m).eval x * (T R k).eval x = (T R (m + k)).eval x + (T R (m - k)).eval x := by
  simpa only [eval_mul, eval_add, eval_ofNat] using congrArg (eval x) (T_mul_T (R := R) m k)

/-- Explicit evaluation formula for the third Chebyshev polynomial of the first kind:
`T_3(x) = 4 * x ^ 3 - 3 * x`. -/
theorem eval_T_three {R : Type*} [CommRing R] (x : R) :
    (T R 3).eval x = 4 * x ^ 3 - 3 * x := by
  rw [show (3 : ℤ) = 1 + 2 from rfl, T_add_two, show (1 + 1 : ℤ) = 2 from rfl, T_two]
  simp only [T_one, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_one]
  ring

/-- Quotient Chebyshev coefficient vector of length `M` for splitting `c : Fin (2 * M) → R` at
`T_M`. -/
@[expose] def chebQuot {R : Type*} [CommRing R] (M : ℕ) (c : Fin (2 * M) → R) (r : Fin M) : R :=
  if r.val = 0 then c ⟨M, by have := r.isLt; omega⟩
  else (2 : R) * c ⟨M + r.val, by have := r.isLt; omega⟩

/-- Remainder Chebyshev coefficient vector of length `M` for splitting `c : Fin (2 * M) → R` at
`T_M`. -/
@[expose] def chebRem {R : Type*} [CommRing R] (M : ℕ) (c : Fin (2 * M) → R) (r : Fin M) : R :=
  if h0 : r.val = 0 then c ⟨0, by have := r.isLt; omega⟩
  else c ⟨r.val, by have := r.isLt; omega⟩ -
    c ⟨2 * M - r.val, Nat.sub_lt (by have := r.isLt; omega) (Nat.pos_of_ne_zero h0)⟩

/-- Evaluate the Chebyshev-basis expansion `∑ i : Fin N, c i * T_i(x)` in a commutative ring `R`. -/
@[expose] noncomputable def chebSum {R : Type*} [CommRing R] {N : ℕ} (c : Fin N → R) (x : R) : R :=
  ∑ i : Fin N, c i * (T R (i.val : ℤ)).eval x

/-- Exact splitting identity for a length-`2 * M` Chebyshev expansion over any commutative ring:
`chebSum c x = T_M(x) * chebSum (chebQuot M c) x + chebSum (chebRem M c) x`. -/
theorem chebSum_split {R : Type*} [CommRing R] {M : ℕ} (c : Fin (2 * M) → R) (x : R) :
    chebSum c x =
      (T R (M : ℤ)).eval x * chebSum (chebQuot M c) x + chebSum (chebRem M c) x := by
  cases M with
  | zero => simp [chebSum]
  | succ m =>
    have hsplit : chebSum c x =
        ∑ r : Fin (m + 1), c ⟨r.val, by omega⟩ * (T R (r.val : ℤ)).eval x +
        ∑ r : Fin (m + 1), c ⟨m + 1 + r.val, by omega⟩ *
          (T R ((m + 1 + r.val : ℕ) : ℤ)).eval x := by
      have hcast : ∀ f : Fin (2 * (m + 1)) → R,
          ∑ i : Fin (2 * (m + 1)), f i =
            ∑ i : Fin ((m + 1) + (m + 1)), f (Fin.cast (by omega) i) := fun f =>
        Fintype.sum_equiv (finCongr (by omega : 2 * (m + 1) = (m + 1) + (m + 1))) f
          (fun i => f (Fin.cast (by omega) i)) fun i => by simp
      rw [chebSum, hcast, Fin.sum_univ_add]
      rfl
    have hq : (T R ((m + 1 : ℕ) : ℤ)).eval x * chebSum (chebQuot (m + 1) c) x =
        c ⟨m + 1, by omega⟩ * (T R ((m + 1 : ℕ) : ℤ)).eval x +
        ∑ j : Fin m, (c ⟨m + 1 + (j.val + 1), by omega⟩ *
            (T R ((m + 1 + (j.val + 1) : ℕ) : ℤ)).eval x +
          c ⟨m + 1 + (j.val + 1), by omega⟩ *
            (T R ((m - j.val : ℕ) : ℤ)).eval x) := by
      rw [chebSum, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp only [chebQuot, Fin.val_zero, ↓reduceIte, Nat.cast_zero, T_zero, eval_one, mul_one,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h : 2 * (T R ((m + 1 : ℕ) : ℤ)).eval x * (T R ((j.val + 1 : ℕ) : ℤ)).eval x =
            (T R ((m + 1 + (j.val + 1) : ℕ) : ℤ)).eval x + (T R ((m - j.val : ℕ) : ℤ)).eval x := by
          have hadd : ((m + 1 : ℕ) : ℤ) + ((j.val + 1 : ℕ) : ℤ) =
              ((m + 1 + (j.val + 1) : ℕ) : ℤ) := by omega
          have hsub : ((m + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) = ((m - j.val : ℕ) : ℤ) := by
            have := j.isLt; omega
          simpa only [hadd, hsub] using eval_T_mul_T (R := R) (m + 1 : ℕ) (j.val + 1 : ℕ) x
        calc _ = c ⟨m + 1 + (j.val + 1), by omega⟩ *
              (2 * (T R ((m + 1 : ℕ) : ℤ)).eval x * (T R ((j.val + 1 : ℕ) : ℤ)).eval x) := by ring
          _ = _ := by rw [h, mul_add]
    have hr : chebSum (chebRem (m + 1) c) x =
        c ⟨0, by omega⟩ * (T R (0 : ℤ)).eval x +
        ∑ j : Fin m, (c ⟨j.val + 1, by omega⟩ * (T R ((j.val + 1 : ℕ) : ℤ)).eval x -
          c ⟨2 * (m + 1) - (j.val + 1), by omega⟩ * (T R ((j.val + 1 : ℕ) : ℤ)).eval x) := by
      rw [chebSum, Fin.sum_univ_succ]
      simp only [chebRem, Fin.val_zero, Nat.cast_zero, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => sub_mul _ _ _
    have hrev : ∑ j : Fin m, c ⟨m + 1 + (j.val + 1), by omega⟩ *
          (T R ((m - j.val : ℕ) : ℤ)).eval x =
        ∑ j : Fin m, c ⟨2 * (m + 1) - (j.val + 1), by omega⟩ *
          (T R ((j.val + 1 : ℕ) : ℤ)).eval x := by
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_).symm
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hj := j.isLt
      congr 2 <;> [congr 1; congr 1] <;> omega
    rw [hsplit, Fin.sum_univ_succ, Fin.sum_univ_succ, hq, hr, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hrev]
    simp only [Fin.val_zero, Fin.val_succ, add_zero, Nat.cast_zero]
    ring

/-- Every polynomial over a field `R` with `2 ≠ 0` whose coefficients vanish at all degrees
`n ≥ N` is a linear combination of the Chebyshev polynomials `T_0, …, T_{N - 1}`. -/
theorem exists_chebSum_of_coeff_eq_zero {R : Type*} [Field R] [NeZero (2 : R)] :
    ∀ (N : ℕ) (p : Polynomial R), (∀ n ≥ N, p.coeff n = 0) →
      ∃ c : Fin N → R, ∑ i : Fin N, c i • T R (i.val : ℤ) = p
  | 0, p, hp => ⟨Fin.elim0, by
      ext n
      simp [hp n (Nat.zero_le n)]⟩
  | N + 1, p, hp => by
      have hdeg : (T R (N : ℤ)).natDegree = N := by rw [natDegree_T, Int.natAbs_natCast]
      have hlc : (T R (N : ℤ)).coeff N ≠ 0 := by
        rw [congrArg (T R (N : ℤ)).coeff hdeg.symm]
        refine Polynomial.leadingCoeff_ne_zero.mpr fun h0 => ?_
        cases N with
        | zero => simp at h0
        | succ m =>
          rw [h0, Polynomial.natDegree_zero] at hdeg
          exact Nat.succ_ne_zero m hdeg.symm
      let a := p.coeff N / (T R (N : ℤ)).coeff N
      let q := p - a • T R (N : ℤ)
      have hq : ∀ n ≥ N, q.coeff n = 0 := fun n hn => by
        simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hn with rfl | hlt
        · simp [a, div_mul_cancel₀ _ hlc]
        · rw [hp n hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), mul_zero,
            sub_zero]
      obtain ⟨c', hc'⟩ := exists_chebSum_of_coeff_eq_zero N q hq
      refine ⟨Fin.snoc c' a, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hc', q]
      abel

end Cslib.ForMathlib.Polynomial.Chebyshev
