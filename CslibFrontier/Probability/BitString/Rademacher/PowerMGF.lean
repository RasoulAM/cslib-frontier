/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.BitString.Rademacher
import CslibFrontier.Probability.BitString.Rademacher.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MGF bounds for powers of Rademacher sums

Moment-generating-function bounds for polynomial powers of uniform i.i.d. Rademacher sums
`∑ j : Fin N, signVal (η j)` (averaged via `Fintype.expect` `𝔼`):

* `Cslib.BitString.expect_exp_neg_signVal_mul_pow_le`: symmetrization bound
  `𝔼[exp (-t * η_i * (∑_j η_j)^k)] ≤ 𝔼[cosh (t * (∑_j η_j)^k)]` for all `k : ℕ`, `i : Fin N`,
  and `t ≥ 0` (exact equality for even `k` by global negation; resampling coordinate `i` via
  `Fintype.expect_expect_update` and `Fintype.expect_bool` for odd `k`).
* `Cslib.BitString.expect_cosh_rademacher_pow_le`: truncated `cosh` MGF bound
  `𝔼[cosh (t * (∑_j η_j)^k)] ≤ exp (t^2 * N^k * (2 k - 1)‼ / 2 + (t^2 * B^(2 k) / 2)^2 +
  2 * exp (t * N^k - B^2 / (2 * N)))`, combining sub-Gaussian tails with the even-moment bound
  `expect_sum_signVal_even_pow_le`.
-/

public noncomputable section

namespace Cslib.BitString

open scoped BigOperators Nat

/-- **Symmetrized MGF bound for `η_i * (∑_j η_j)^k`:** for every `k : ℕ`, `i : Fin N`,
and `t ≥ 0`, `𝔼[exp (-t * η_i * (∑_j η_j)^k)] ≤ 𝔼[cosh (t * (∑_j η_j)^k)]`.
Note that `η_i` is *not* independent of `∑_j η_j`: for even `k` this is an equality by global
negation `η ↦ !η`, while for odd `k` it holds by resampling coordinate `i` and using monotonicity
of `x ↦ x^k` and `Real.exp` together with `t ≥ 0`. -/
theorem expect_exp_neg_signVal_mul_pow_le {N : ℕ} (k : ℕ) (i : Fin N)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 η : Fin N → Bool,
      Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k)) ≤
    𝔼 η : Fin N → Bool, Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k) := by
  rcases Nat.even_or_odd k with hk | hk
  · have hflip :
        (𝔼 η : Fin N → Bool,
          Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k)) =
        𝔼 η : Fin N → Bool,
          Real.exp (t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k) := by
      rw [← Fintype.expect_comp_not (fun η : Fin N → Bool =>
        Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k))]
      refine Finset.expect_congr rfl fun η _ => ?_
      have hS : (∑ j : Fin N, signVal (!η j)) = -∑ j : Fin N, signVal (η j) := by
        simp [signVal_not, Finset.sum_neg_distrib]
      rw [hS, signVal_not, hk.neg_pow]
      congr 1
      ring
    have havg :
        (𝔼 η : Fin N → Bool,
          Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k)) =
        𝔼 η : Fin N → Bool,
          (1 / 2 : ℝ) *
            (Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k) +
              Real.exp (t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k)) := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib, ← hflip]
      ring
    rw [havg]
    refine le_of_eq (Finset.expect_congr rfl fun η _ => ?_)
    rw [Real.cosh_eq]
    cases η i
    · simp only [signVal_false, mul_one, neg_mul]
      ring
    · simp only [signVal_true, mul_neg, mul_one, neg_neg, neg_mul]
      ring
  · rw [← Fintype.expect_expect_update (fun η : Fin N → Bool =>
        Real.exp (-t * signVal (η i) * (∑ j : Fin N, signVal (η j)) ^ k)) i,
      ← Fintype.expect_expect_update (fun η : Fin N → Bool =>
        Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k)) i]
    refine Finset.expect_le_expect fun η _ => ?_
    rw [Fintype.expect_bool, Fintype.expect_bool]
    set S : ℝ := ∑ j ∈ Finset.univ.erase i, signVal (η j)
    have hsum (b : Bool) :
        (∑ j : Fin N, signVal (Function.update η i b j)) = S + signVal b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self, hsum, signVal_false, signVal_true, mul_one, mul_neg,
      neg_mul, neg_neg]
    rw [show S + -1 = S - 1 by ring, Real.cosh_eq, Real.cosh_eq]
    have hle : t * (S - 1) ^ k ≤ t * (S + 1) ^ k :=
      mul_le_mul_of_nonneg_left (hk.strictMono_pow.monotone (by linarith)) ht
    have h1 : Real.exp (t * (S - 1) ^ k) ≤ Real.exp (t * (S + 1) ^ k) :=
      Real.exp_le_exp.mpr hle
    have h2 : Real.exp (-(t * (S + 1) ^ k)) ≤ Real.exp (-(t * (S - 1) ^ k)) :=
      Real.exp_le_exp.mpr (neg_le_neg hle)
    linarith

private theorem exp_le_exp_sq_add {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    Real.exp u ≤ Real.exp (v ^ 2) + u := by
  by_cases hv : v ≤ 1
  · have hexp := Cslib.ForMathlib.Real.exp_neg_le_one_sub_add_sq (y := -u) (by linarith)
    simp only [neg_neg, sub_neg_eq_add, neg_sq] at hexp
    have hsq : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu0 huv 2
    linarith [Real.add_one_le_exp (v ^ 2)]
  · have hle : u ≤ v ^ 2 := by nlinarith
    linarith [Real.exp_le_exp.mpr hle]

/-- **Truncated `cosh` MGF bound for powers of Rademacher sums:** for any `N, k : ℕ`, `t ≥ 0`,
and truncation parameter `B : ℝ`,
`𝔼[cosh (t * (∑_j η_j)^k)] ≤ exp (t^2 * N^k * (2 k - 1)‼ / 2 + (t^2 * B^(2 k) / 2)^2 +
2 * exp (t * N^k - B^2 / (2 * N)))`. -/
theorem expect_cosh_rademacher_pow_le {N : ℕ} (k : ℕ) {t B : ℝ} (ht : 0 ≤ t) :
    (𝔼 η : Fin N → Bool, Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k)) ≤
      Real.exp (t ^ 2 * (N : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) / 2 +
        (t ^ 2 * B ^ (2 * k) / 2) ^ 2 +
        2 * Real.exp (t * (N : ℝ) ^ k - B ^ 2 / (2 * (N : ℝ)))) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one,
        Finset.expect_const Finset.univ_nonempty, Nat.cast_zero, mul_zero, Nat.zero_sub,
        Nat.doubleFactorial, Nat.cast_one]
      refine (Real.cosh_le_exp_half_sq t).trans (Real.exp_le_exp.mpr ?_)
      linarith [sq_nonneg (t ^ 2 / 2), Real.exp_pos (t - B ^ 2 / 0)]
    | succ k =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_pow (Nat.succ_ne_zero k),
        mul_zero, Real.cosh_zero, Finset.expect_const Finset.univ_nonempty]
      exact Real.one_le_exp (by positivity)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set umax : ℝ := t ^ 2 * B ^ (2 * k) / 2
  set C : ℝ := 2 * Real.exp (t * (N : ℝ) ^ k - B ^ 2 / (2 * (N : ℝ)))
  have hpt (η : Fin N → Bool) :
      Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k) ≤
        Real.exp (umax ^ 2) + (t ^ 2 / 2) * (∑ j : Fin N, signVal (η j)) ^ (2 * k) +
          Real.exp (t * (N : ℝ) ^ k) *
            (if |B| ≤ |∑ j : Fin N, signVal (η j)| then (1 : ℝ) else 0) := by
    by_cases hge : |B| ≤ |∑ j : Fin N, signVal (η j)|
    · simp only [hge, ↓reduceIte, mul_one]
      have habs : |∑ j : Fin N, signVal (η j)| ≤ (N : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by simp)
      have hcosh : Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k) ≤
          Real.exp (t * (N : ℝ) ^ k) := by
        refine (Cslib.ForMathlib.Real.cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_mul, abs_of_nonneg ht, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs k) ht
      have hpow0 : 0 ≤ (∑ j : Fin N, signVal (η j)) ^ (2 * k) := by
        rw [pow_mul]
        positivity
      linarith [Real.exp_pos (umax ^ 2), mul_nonneg (by positivity : 0 ≤ t ^ 2 / 2) hpow0]
    · simp only [hge, ↓reduceIte, mul_zero, add_zero]
      set u : ℝ := (t * (∑ j : Fin N, signVal (η j)) ^ k) ^ 2 / 2
      have hu_eq : u = (t ^ 2 / 2) * (∑ j : Fin N, signVal (η j)) ^ (2 * k) := by
        dsimp only [u]
        rw [mul_pow, ← pow_mul, mul_comm k 2]
        ring
      have hpow_le : (∑ j : Fin N, signVal (η j)) ^ (2 * k) ≤ B ^ (2 * k) := by
        rw [pow_mul, pow_mul, ← sq_abs (∑ j : Fin N, signVal (η j)), ← sq_abs B]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge hge).le 2) k
      have huv : u ≤ umax := by
        rw [hu_eq]
        dsimp only [umax]
        linarith [mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ t ^ 2 / 2)]
      have hu0 : 0 ≤ u := by
        dsimp only [u]
        positivity
      exact ((Real.cosh_le_exp_half_sq (t * (∑ j : Fin N, signVal (η j)) ^ k)).trans
        (exp_le_exp_sq_add hu0 huv)).trans_eq (by rw [← hu_eq])
  have htail : Real.exp (t * (N : ℝ) ^ k) *
      (𝔼 η : Fin N → Bool, if |B| ≤ |∑ j : Fin N, signVal (η j)| then (1 : ℝ) else 0) ≤ C := by
    have hp : (𝔼 η : Fin N → Bool,
        if |B| ≤ |∑ j : Fin N, signVal (η j)| then (1 : ℝ) else 0) ≤
        2 * Real.exp (-(B ^ 2) / (2 * (N : ℝ))) := by
      have h := dens_abs_sum_mul_signVal_ge_le (fun _ : Fin N => (1 : ℝ)) hNpos (by simp)
        (abs_nonneg B)
      simpa only [one_mul, ← Fintype.expect_boole, sq_abs] using h
    refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
    dsimp only [C]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have havg : (𝔼 η : Fin N → Bool, Real.cosh (t * (∑ j : Fin N, signVal (η j)) ^ k)) ≤
      Real.exp (umax ^ 2) + (t ^ 2 * (N : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) / 2 + C) := by
    refine (Finset.expect_le_expect fun η _ => hpt η).trans ?_
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect, ← Finset.mul_expect]
    have hm := mul_le_mul_of_nonneg_left (expect_sum_signVal_even_pow_le N k)
      (by positivity : 0 ≤ t ^ 2 / 2)
    linarith
  set M : ℝ := t ^ 2 * (N : ℝ) ^ k * ((2 * k - 1)‼ : ℝ) / 2 + C
  have hcomb : Real.exp (umax ^ 2) + M ≤ Real.exp (umax ^ 2 + M) := by
    rw [Real.exp_add]
    nlinarith [Real.one_le_exp (sq_nonneg umax), Real.add_one_le_exp M,
      (by positivity : 0 ≤ M)]
  refine havg.trans (hcomb.trans (le_of_eq ?_))
  congr 1
  dsimp only [M]
  ring

end Cslib.BitString
