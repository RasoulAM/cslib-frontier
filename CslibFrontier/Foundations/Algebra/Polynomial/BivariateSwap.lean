/-
Copyright (c) 2026 Mayank Rathee, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, bivariate polynomial swap)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Coefficients, specialization, and Kronecker substitution for bivariate polynomials

Swapping the two variables transposes the coefficient array and turns outer-variable
evaluation at a constant into coefficient-wise evaluation.

Substituting `X ^ radix` for the outer variable packs the two indices into one exponent.
If the inner degree is strictly below `radix`, the coefficient at `i + radix * j`
recovers the coefficient at inner degree `i` and outer degree `j` (`coeff_eval_X_pow`),
adapting `LeanCanny.Algebra.PolynomialKronecker.coefficient` at
`970f28a5ecefc1327402ade16c068aa4b1b2c183` using the ordinary polynomial evaluation API.
-/

public section

namespace Polynomial.Bivariate

open scoped Polynomial.Bivariate

variable {R : Type*} [CommSemiring R]

/-- The coefficient indices exchange places when swapping the two variables. -/
theorem coeff_coeff_swap (p : R[X][Y]) (a b : ℕ) :
    ((swap p).coeff a).coeff b = (p.coeff b).coeff a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k c =>
    rw [swap_monomial, coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial]
    by_cases h : b = k
    · subst b
      simp
    · simp [coeff_monomial, h]

/-- Each outer coefficient has degree at most the degree in the inner variable. -/
theorem natDegree_coeff_le_natDegree_swap (p : R[X][Y]) (t : ℕ) :
    (p.coeff t).natDegree ≤ (swap p).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun d hd => by
    rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hd, coeff_zero]

/-- A bound on the inner degree is equivalent to a bound on every outer coefficient. -/
theorem natDegree_swap_le_iff (p : R[X][Y]) (m : ℕ) :
    (swap p).natDegree ≤ m ↔ ∀ t, (p.coeff t).natDegree ≤ m := by
  refine ⟨fun h t => (natDegree_coeff_le_natDegree_swap p t).trans h, fun h => ?_⟩
  refine natDegree_le_iff_coeff_eq_zero.2 fun d hd => ?_
  ext t
  rw [coeff_coeff_swap, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h t).trans_lt hd)

/-- The inner degrees add when multiplying two nonzero bivariate polynomials over a domain. -/
theorem natDegree_swap_mul [IsDomain R] {p q : R[X][Y]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (swap (p * q)).natDegree = (swap p).natDegree + (swap q).natDegree := by
  rw [map_mul, natDegree_mul ((map_ne_zero_iff swap swap.injective).2 hp)
    ((map_ne_zero_iff swap swap.injective).2 hq)]

/-- Substitution for the outer variable is coefficient-wise evaluation after swapping. -/
theorem eval_C_eq_map_swap (p : R[X][Y]) (x : R) :
    p.eval (C x) = (swap p).map (evalRingHom x) := by
  simpa only [coe_mapAlgHom, toRingHom_aeval_eq_evalRingHom, aeval_def, algebraMap_def,
    Algebra.algebraMap_self, mapRingHom_id, eval₂_id] using aeval_eq_map_swap x p

/-- After a coefficient map, swapping the polynomial exchanges the two evaluation points. -/
theorem eval₂_eval₂RingHom_swap {S : Type*} [CommSemiring S] (f : R →+* S)
    (x y : S) (p : R[X][Y]) :
    (swap p).eval₂ (eval₂RingHom f x) y = p.eval₂ (eval₂RingHom f y) x := by
  have h : (eval₂RingHom (eval₂RingHom f x) y).comp swap.toRingHom =
      eval₂RingHom (eval₂RingHom f y) x := by
    ext <;> simp [swap_C_C, swap_X, swap_Y]
  exact DFunLike.congr_fun h p

/-- Kronecker substitution recovers the original coefficient at inner index `i`
and outer index `j` when both `i` and the inner degree are strictly below the radix. -/
theorem coeff_eval_X_pow (p : R[X][Y]) {radix : ℕ}
    (hdegree : (swap p).natDegree < radix) (i j : ℕ) (hi : i < radix) :
    (p.eval (X ^ radix)).coeff (i + radix * j) = (p.coeff j).coeff i := by
  rw [eval_eq_sum_range]
  simp only [← pow_mul, finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · exact coeff_mul_X_pow (p.coeff j) (radix * j) i
  · intro k _ hkj
    rcases Nat.lt_or_gt_of_ne hkj with hk | hk
    · have hgap : radix * k + radix ≤ radix * j := by
        simpa only [Nat.mul_succ] using Nat.mul_le_mul_left radix (Nat.succ_le_of_lt hk)
      rw [coeff_mul_X_pow', ite_eq_left (by omega), ← coeff_coeff_swap,
        coeff_eq_zero_of_natDegree_lt (hdegree.trans_le (by omega)), coeff_zero]
    · have hgap : radix * j + radix ≤ radix * k := by
        simpa only [Nat.mul_succ] using Nat.mul_le_mul_left radix (Nat.succ_le_of_lt hk)
      rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · intro hj
    have h : p.natDegree < j := by
      simp only [Finset.mem_range] at hj
      omega
    rw [coeff_eq_zero_of_natDegree_lt h, zero_mul, coeff_zero]

/-- The packed degree is at most the inner degree plus the radix times the outer degree. -/
theorem natDegree_eval_X_pow_le (p : R[X][Y]) (radix : ℕ) :
    (p.eval (X ^ radix)).natDegree ≤ (swap p).natDegree + radix * p.natDegree := by
  rw [eval_eq_sum_range]
  simp only [← pow_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => natDegree_mul_le.trans ?_
  exact Nat.add_le_add (natDegree_coeff_le_natDegree_swap p k) ((natDegree_X_pow_le _).trans
    (Nat.mul_le_mul_left radix (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))

/-- Evaluating the packed polynomial at `z` evaluates the bivariate polynomial
at `z` and `z ^ radix`. -/
theorem aeval_eval_X_pow {A : Type*} [CommSemiring A] [Algebra R A]
    (p : R[X][Y]) (radix : ℕ) (z : A) :
    aeval z (p.eval (X ^ radix)) = aevalAeval z (z ^ radix) p := by
  let specialize : R[X][Y] →ₐ[R] R[X] :=
    (aeval (R := R[X]) (X ^ radix)).restrictScalars R
  change ((aeval z).comp specialize) p = _
  congr 1
  apply algHom_ext'
  · ext
    simp [specialize]
  · simp [specialize]

end Polynomial.Bivariate
