/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import CslibFrontier.Foundations.Algebra.LogConvex
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.DoubleFactorial
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.KWiseIndependent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Rademacher sums

A **Rademacher sum** is `Y = ∑ i, a i * signVal (x i)` for a uniformly random `x : ι → Bool`,
that is, a weighted sum of independent uniform signs. This file proves the moment and
moment-generating-function bounds used for random sign projections.

* **Moments.** `𝔼 Y² = ∑ a²` and `𝔼 Y⁴ = 3 (∑ a²)² - 2 ∑ a⁴ ≤ 3 (∑ a²)²`, normalized from the
  hypercube moment identities in `CslibFrontier.Foundations.Data.BitString.Sign.BigOperators`. The
  second moment also holds for vector coefficients in a real inner product space:
  `𝔼 ‖∑ i, signVal (x i) • v i‖² = ∑ i, ‖v i‖²`.
* **Elementary Khintchine `L¹`–`L²` bound.** Log-convexity of the absolute moments gives
  `(∑ f²)³ ≤ (∑ |f|)² (∑ f⁴)` (and the same for `𝔼`). Combined with `𝔼 Y² = ∑ a²` and
  `𝔼 Y⁴ ≤ 3 (∑ a²)²`, this yields `√((∑ a²) / 3) ≤ 𝔼 |Y|`.
* **Exponential moments.** The coordinates factor, so `𝔼 exp (s Y) = ∏ i, cosh (s a i)`. Since
  `cosh u ≤ exp (u² / 2)`, `Y` is sub-Gaussian: `𝔼 exp (s Y) ≤ exp (s² ∑ a² / 2)`.
* **Gaussian comparison.** For `0 ≤ t` and `t ∑ a² < 1 / 2`,
  `𝔼 exp (t Y²) ≤ 1 / √(1 - 2 t ∑ a²)`, which is `𝔼 exp (t (∑ a²) Z²)` for a standard Gaussian `Z`.
  Linearize the square with the Gaussian moment generating function,
  `exp (t y²) = 𝔼 exp (√(2t) y Z)`. Exchange the two averages and apply the sub-Gaussian bound to
  the inner one. What remains is the chi-squared moment generating function
  (`ProbabilityTheory.integral_exp_mul_sq_gaussianReal`). This is the standard comparison of the
  squares of sub-Gaussian and Gaussian variables; Gupta's lecture notes [Gupta2023, §11.6.2,
  Lemma 11.9] apply it to Rademacher projection matrices. Achlioptas proves the same bound
  [Achlioptas2003, Lemma 5.2] by comparing the even moments of `Y` with those of a Gaussian. For
  Gaussian entries `Y` is itself Gaussian and the bound is an equality, the case of
  [Achlioptas2003, Lemma 4.1]. Dasgupta and Gupta use the same chi-squared moment generating
  function for projections onto a random subspace [DasguptaGupta2003, Lemma 2.2].

## Main results

* `Cslib.BitString.expect_sq_sum_mul_signVal`, `Cslib.BitString.expect_sum_mul_signVal_pow_four`,
  `Cslib.BitString.expect_sum_mul_signVal_pow_four_le`,
  `Cslib.BitString.expect_sum_signVal_even_pow_le`: second, fourth, and all-order even moments.
* `Cslib.BitString.sqrt_sum_sq_div_three_le_expect_abs_sum_mul_signVal`,
  `Cslib.BitString.two_pow_mul_sqrt_sum_sq_div_three_le_sum_abs`: elementary Khintchine `L¹`–`L²`
  lower bound for arbitrary real weights, in average and hypercube-sum forms.
* `Cslib.BitString.expect_norm_sum_signVal_smul_sq`: the second moment of a vector Rademacher sum.
* `Cslib.BitString.expect_sq_inv_sqrt_card_mul_sum_signVal`,
  `Cslib.BitString.expect_sq_inv_sqrt_card_mul_sum_signVal_le`: the normalized sum `∑ᵢ xᵢ / √n`
  of `n` uniform signs has second moment one, and at most one when `n = 0`.
* `Cslib.BitString.expect_exp_mul_sum_mul_signVal`: `𝔼 exp (s Y) = ∏ i, cosh (s a i)`.
* `Cslib.BitString.expect_exp_mul_sum_mul_signVal_le`: `𝔼 exp (s Y) ≤ exp (s² ∑ a² / 2)`.
* `Cslib.BitString.expect_exp_mul_sq_sum_mul_signVal_le`: `𝔼 exp (t Y²) ≤ 1 / √(1 - 2 t ∑ a²)`.

## References

* [D. Achlioptas, *Database-friendly random projections: Johnson–Lindenstrauss with binary
  coins*][Achlioptas2003]
* [S. Dasgupta, A. Gupta, *An elementary proof of a theorem of Johnson and
  Lindenstrauss*][DasguptaGupta2003]
* [A. Gupta, *Dimension Reduction and the JL Lemma*, CMU 15-850 lecture notes][Gupta2023]
-/

public section

open Finset Real
open scoped Nat
open scoped BigOperators

namespace Cslib.BitString

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A uniform sign has mean zero. -/
theorem expect_bool_signVal : 𝔼 b : Bool, signVal b = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, signVal_true, signVal_false]
  norm_num

omit [Fintype ι] [DecidableEq ι] in
/-- A sign squares to one. -/
theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  rw [sq, signVal_mul_self]

/-- **The second moment of a Rademacher sum**: `𝔼 (∑ i, a i signVal (x i))² = ∑ i, a i ²`. -/
theorem expect_sq_sum_mul_signVal (a : ι → ℝ) :
    𝔼 x : ι → Bool, (∑ i, a i * signVal (x i)) ^ 2 = ∑ i, a i ^ 2 := by
  simp_rw [Fintype.expect_eq_sum_div_card, mul_comm (a _), sum_signVal_mul_pow_two,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- **The second moment of a vector Rademacher sum**: for vectors `v i` in a real inner product
space, `𝔼 ‖∑ i, signVal (x i) • v i‖² = ∑ i, ‖v i‖²`, because distinct signs are uncorrelated. -/
theorem expect_norm_sum_signVal_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) : 𝔼 x : ι → Bool, ‖∑ i, signVal (x i) • v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have hpair (i j : ι) :
      𝔼 x : ι → Bool, signVal (x i) * signVal (x j) = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      simp only [signVal_mul_self, Fintype.expect_const]
    · simpa only [prod_pair hij, expect_bool_signVal, zero_mul, id_eq] using
        (Probability.isKWiseIndependentHash_id (X := ι) (Y := Bool) 2).expect_prod
          (T := {i, j}) card_le_two fun _ b => signVal b
  have hexp (x : ι → Bool) : ‖∑ i, signVal (x i) • v i‖ ^ 2 =
      ∑ i, ∑ j, signVal (x i) * signVal (x j) * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [hexp]
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_sum_comm]
  simp only [← expect_mul, hpair, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    real_inner_self_eq_norm_sq]

/-- **The fourth moment of a Rademacher sum**:
`𝔼 (∑ i, a i signVal (x i))⁴ = 3 (∑ i, a i ²)² - 2 ∑ i, a i ⁴`. -/
theorem expect_sum_mul_signVal_pow_four (a : ι → ℝ) :
    𝔼 x : ι → Bool, (∑ i, a i * signVal (x i)) ^ 4 = 3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  simp_rw [Fintype.expect_eq_sum_div_card, mul_comm (a _), sum_signVal_mul_pow_four,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The fourth moment of a Rademacher sum is at most that of a Gaussian with the same variance:
`𝔼 (∑ i, a i signVal (x i))⁴ ≤ 3 (∑ i, a i ²)²`. -/
theorem expect_sum_mul_signVal_pow_four_le (a : ι → ℝ) :
    𝔼 x : ι → Bool, (∑ i, a i * signVal (x i)) ^ 4 ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  rw [expect_sum_mul_signVal_pow_four]
  have : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
  linarith

omit [Fintype ι] [DecidableEq ι] in
-- Littlewood `(1, 2, 4)` moment interpolation for uniform averages:
-- `(𝔼 x ∈ s, f x ^ 2) ^ 3 ≤ (𝔼 x ∈ s, |f x|) ^ 2 * 𝔼 x ∈ s, f x ^ 4`.
private theorem expect_sq_cube_le_sq_expect_abs_mul_expect_pow_four {α : Type*} (s : Finset α)
    (f : α → ℝ) :
    (𝔼 x ∈ s, f x ^ 2) ^ 3 ≤ (𝔼 x ∈ s, |f x|) ^ 2 * 𝔼 x ∈ s, f x ^ 4 := by
  let a (n : ℕ) := 𝔼 x ∈ s, |f x| ^ n
  have h (n : ℕ) : a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    simp only [a, expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (s.card : ℝ)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun _ _ => by positivity)
      (fun _ _ => by positivity) ?_
    intro x _
    rw [← pow_mul, ← pow_add, show (n + 1) * 2 = n + (n + 2) by omega]
  have h124 := Cslib.ForMathlib.pow_le_pow_mul_pow_of_sq_le_mul (a := a)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 4)
    (fun _ _ _ => expect_nonneg fun _ _ => by positivity) (fun n _ _ => h n)
  simpa [a, (show Even 4 from ⟨2, rfl⟩).pow_abs] using h124

/-- **Elementary Khintchine `L¹`–`L²` lower bound**: for any real weights `a : ι → ℝ`,
`√((∑ i, a i ^ 2) / 3) ≤ 𝔼 σ : ι → Bool, |∑ i, a i * signVal (σ i)|`, proved from Littlewood
`(1, 2, 4)` interpolation and the second and fourth Rademacher moments. -/
theorem sqrt_sum_sq_div_three_le_expect_abs_sum_mul_signVal (a : ι → ℝ) :
    √((∑ i, a i ^ 2) / 3) ≤ 𝔼 σ : ι → Bool, |∑ i, a i * signVal (σ i)| := by
  set V := ∑ i, a i ^ 2
  have hE1 : 0 ≤ 𝔼 σ : ι → Bool, |∑ i, a i * signVal (σ i)| :=
    expect_nonneg fun _ _ => abs_nonneg _
  rcases (sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (a i)).eq_or_lt with hV0 | hVpos
  · rw [show V = 0 from hV0.symm, zero_div, sqrt_zero]
    exact hE1
  have h3 : V ^ 3 ≤ (𝔼 σ : ι → Bool, |∑ i, a i * signVal (σ i)|) ^ 2 * (3 * V ^ 2) := by
    have h124 := expect_sq_cube_le_sq_expect_abs_mul_expect_pow_four
      (univ : Finset (ι → Bool)) fun σ => ∑ i, a i * signVal (σ i)
    rw [expect_sq_sum_mul_signVal a] at h124
    exact h124.trans (mul_le_mul_of_nonneg_left (expect_sum_mul_signVal_pow_four_le a)
      (sq_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨hE1, ?_⟩
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hle : V ^ 2 * V ≤ V ^ 2 * ((𝔼 σ : ι → Bool, |∑ i, a i * signVal (σ i)|) ^ 2 * 3) := by
    linarith
  exact le_of_mul_le_mul_left hle (sq_pos_of_pos hVpos)

/-- Sum form of the elementary Khintchine `L¹`–`L²` lower bound:
`2 ^ |ι| * √((∑ i, a i ^ 2) / 3) ≤ ∑ σ : ι → Bool, |∑ i, a i * signVal (σ i)|`. -/
theorem two_pow_mul_sqrt_sum_sq_div_three_le_sum_abs (a : ι → ℝ) :
    (2 : ℝ) ^ Fintype.card ι * √((∑ i, a i ^ 2) / 3) ≤
      ∑ σ : ι → Bool, |∑ i, a i * signVal (σ i)| := by
  have h := sqrt_sum_sq_div_three_le_expect_abs_sum_mul_signVal a
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, le_div_iff₀ (by positivity)] at h
  linarith

/-- The normalized sum `∑ᵢ xᵢ / √n` of `n ≥ 1` uniform signs has second moment one. -/
theorem expect_sq_inv_sqrt_card_mul_sum_signVal [Nonempty ι] :
    𝔼 x : ι → Bool, ((√(Fintype.card ι : ℝ))⁻¹ * ∑ i, signVal (x i)) ^ 2 = 1 := by
  simp only [mul_sum]
  rw [expect_sq_sum_mul_signVal, sum_const, card_univ, nsmul_eq_mul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The normalized sum `∑ᵢ xᵢ / √n` of `n` uniform signs has second moment at most one, for every
`n`, including `n = 0`. -/
theorem expect_sq_inv_sqrt_card_mul_sum_signVal_le :
    𝔼 x : ι → Bool, ((√(Fintype.card ι : ℝ))⁻¹ * ∑ i, signVal (x i)) ^ 2 ≤ 1 := by
  cases isEmpty_or_nonempty ι
  · simp
  · exact expect_sq_inv_sqrt_card_mul_sum_signVal.le

/-- **The moment generating function of a Rademacher sum**:
`𝔼 exp (s ∑ i, a i signVal (x i)) = ∏ i, cosh (s a i)`. -/
theorem expect_exp_mul_sum_mul_signVal (a : ι → ℝ) (s : ℝ) :
    𝔼 x : ι → Bool, exp (s * ∑ i, a i * signVal (x i)) = ∏ i, cosh (s * a i) := by
  have h (x : ι → Bool) :
      exp (s * ∑ i, a i * signVal (x i)) = ∏ i, exp (s * a i * signVal (x i)) := by
    rw [mul_sum, exp_sum]
    simp only [mul_assoc]
  simp only [h]
  refine ((Probability.isKWiseIndependentHash_id (Fintype.card ι)).expect_prod (T := univ)
    card_univ.le fun i b => exp (s * a i * signVal b)).trans (prod_congr rfl fun i _ => ?_)
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, signVal_true, signVal_false, cosh_eq,
    Fintype.card_bool]
  simp only [mul_neg, mul_one, Nat.cast_ofNat]
  ring

/-- **Rademacher sums are sub-Gaussian**:
`𝔼 exp (s ∑ i, a i signVal (x i)) ≤ exp (s² ∑ i, a i ² / 2)`. -/
theorem expect_exp_mul_sum_mul_signVal_le (a : ι → ℝ) (s : ℝ) :
    𝔼 x : ι → Bool, exp (s * ∑ i, a i * signVal (x i)) ≤ exp (s ^ 2 * (∑ i, a i ^ 2) / 2) := by
  rw [expect_exp_mul_sum_mul_signVal, mul_sum, sum_div, exp_sum]
  refine prod_le_prod₀ (fun i _ => (cosh_pos _).le) fun i _ => ?_
  calc cosh (s * a i) ≤ exp ((s * a i) ^ 2 / 2) := cosh_le_exp_half_sq _
    _ = exp (s ^ 2 * a i ^ 2 / 2) := by rw [mul_pow]

open MeasureTheory ProbabilityTheory in
/-- **Gaussian comparison for the square of a Rademacher sum**: for `0 ≤ t` and
`t ∑ i, a i ² < 1 / 2`, `𝔼 exp (t (∑ i, a i signVal (x i))²) ≤ 1 / √(1 - 2 t ∑ i, a i ²)`. The
right side is `𝔼 exp (t (∑ i, a i ²) Z²)` for a standard Gaussian `Z`. -/
theorem expect_exp_mul_sq_sum_mul_signVal_le (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hta : t * ∑ i, a i ^ 2 < 1 / 2) :
    𝔼 x : ι → Bool, exp (t * (∑ i, a i * signVal (x i)) ^ 2) ≤
      (√(1 - 2 * (t * ∑ i, a i ^ 2)))⁻¹ := by
  set Y : (ι → Bool) → ℝ := fun x => ∑ i, a i * signVal (x i)
  set γ := gaussianReal 0 1
  have h2t : (0 : ℝ) ≤ 2 * t := by linarith
  have hta' : (t * ∑ i, a i ^ 2) * ((1 : NNReal) : ℝ) < 1 / 2 := by
    rwa [NNReal.coe_one, mul_one]
  -- Linearize the square with the Gaussian moment generating function.
  have hlin (y : ℝ) : exp (t * y ^ 2) = ∫ z, exp (√(2 * t) * y * z) ∂γ := by
    have := mgf_gaussianReal (μ := 0) (v := 1) (p := γ) (X := id) (by simp [γ]) (√(2 * t) * y)
    rw [mgf] at this
    simp only [id, zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      Real.sq_sqrt h2t] at this
    rw [this]
    congr 1
    ring
  calc 𝔼 x, exp (t * Y x ^ 2)
      = 𝔼 x, ∫ z, exp (√(2 * t) * Y x * z) ∂γ := by simp only [hlin]
    _ = ∫ z, 𝔼 x, exp (√(2 * t) * Y x * z) ∂γ := by
        simp only [Fintype.expect_eq_sum_div_card]
        rw [integral_div, integral_finsetSum _ fun x _ => integrable_exp_mul_gaussianReal _]
    _ ≤ ∫ z, exp ((t * ∑ i, a i ^ 2) * z ^ 2) ∂γ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
          (integrable_exp_mul_sq_gaussianReal hta') (ae_of_all _ fun z => ?_)
        · exact expect_nonneg fun x _ => (exp_pos _).le
        · calc 𝔼 x, exp (√(2 * t) * Y x * z) = 𝔼 x, exp ((√(2 * t) * z) * Y x) := by
                simp only [mul_right_comm]
            _ ≤ _ := expect_exp_mul_sum_mul_signVal_le a _
            _ = _ := by
                rw [mul_pow, Real.sq_sqrt h2t]
                ring_nf
    _ = (√(1 - 2 * (t * ∑ i, a i ^ 2)))⁻¹ := by
        rw [integral_exp_mul_sq_gaussianReal hta', NNReal.coe_one, mul_one]

private theorem choose_two_mul_doubleFactorial_le {l r : ℕ} (hr : r ≤ l) :
    Nat.choose (2 * l) (2 * r) * (2 * r - 1)‼ ≤ (2 * l - 1)‼ * Nat.choose l r := by
  let f : Bool → ℕ := fun b => if b then l - r else r
  have hne : (false : Bool) ≠ true := Bool.false_ne_true
  have hsum : ∑ b ∈ ({false, true} : Finset Bool), f b = l := by
    rw [Finset.sum_pair hne]
    simp only [f, Bool.false_eq_true, ↓reduceIte]
    omega
  have hid := Cslib.ForMathlib.doubleFactorial_mul_multinomial hsum
  rw [Nat.binomial_eq_choose hne, Nat.binomial_eq_choose hne, Finset.prod_pair hne] at hid
  dsimp only [f] at hid
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_of_le hr,
    show 2 * r + 2 * (l - r) = 2 * l by omega] at hid
  rw [hid, ← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Nat.doubleFactorial_pos _)

private theorem avg_add_sub_one_pow_two_mul (x : ℝ) (l : ℕ) :
    ((x + 1) ^ (2 * l) + (x + (-1)) ^ (2 * l)) / 2 =
      ∑ r ∈ range (l + 1), (Nat.choose (2 * l) (2 * r) : ℝ) * x ^ (2 * r) := by
  rw [add_pow, add_pow, ← sum_add_distrib, sum_div]
  have hterm : ∀ k ∈ range (2 * l + 1),
      (x ^ k * (1 : ℝ) ^ (2 * l - k) * (Nat.choose (2 * l) k : ℝ) +
        x ^ k * (-1 : ℝ) ^ (2 * l - k) * (Nat.choose (2 * l) k : ℝ)) / 2 =
      if Even k then (Nat.choose (2 * l) k : ℝ) * x ^ k else 0 := fun k hk => by
    have hkle : k ≤ 2 * l := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases Nat.even_or_odd k with he | ho
    · have he' : Even (2 * l - k) := by
        rcases he with ⟨j, rfl⟩
        exact ⟨l - j, by omega⟩
      rw [ite_eq_left he, one_pow, he'.neg_one_pow]
      ring
    · have ho' : Odd (2 * l - k) := by
        rcases ho with ⟨j, rfl⟩
        exact ⟨l - j - 1, by omega⟩
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), one_pow, ho'.neg_one_pow]
      ring
  rw [sum_congr rfl hterm, ← sum_filter]
  refine (sum_bij (fun r _ => 2 * r)
    (fun r hr => mem_filter.mpr
      ⟨mem_range.mpr (by
        have := mem_range.mp hr
        omega), ⟨r, by omega⟩⟩)
    (fun _ _ _ _ h => by omega)
    (fun k hk => by
      rcases (mem_filter.mp hk).2 with ⟨r, rfl⟩
      have hkr := mem_range.mp (mem_filter.mp hk).1
      exact ⟨r, mem_range.mpr (by omega), by omega⟩)
    (fun _ _ => rfl)).symm

/-- **Gaussian-moment upper bound on even Rademacher moments:** for all `N, l : ℕ`,
`𝔼[(∑_{j=1}^N ε_j)^{2 l}] ≤ (2 l - 1)‼ * N^l`. -/
theorem expect_sum_signVal_even_pow_le (N : ℕ) :
    ∀ l : ℕ, (𝔼 ε : Fin N → Bool, (∑ j : Fin N, signVal (ε j)) ^ (2 * l)) ≤
      ((2 * l - 1)‼ : ℝ) * (N : ℝ) ^ l := by
  induction N with
  | zero =>
    intro l
    cases l with
    | zero => simp
    | succ l => simp
  | succ N ih =>
    intro l
    rw [Fin.expect_univ_cons_bool, ← expect_add_distrib, div_eq_mul_inv, expect_mul]
    have hbin (s : Fin N → Bool) :
        ((∑ j : Fin (N + 1), signVal ((Fin.cons false s : Fin (N + 1) → Bool) j)) ^ (2 * l) +
          (∑ j : Fin (N + 1), signVal ((Fin.cons true s : Fin (N + 1) → Bool) j)) ^ (2 * l)) / 2 =
          ∑ r ∈ range (l + 1),
            (Nat.choose (2 * l) (2 * r) : ℝ) * (∑ j : Fin N, signVal (s j)) ^ (2 * r) := by
      have hf : (∑ j : Fin (N + 1), signVal ((Fin.cons false s : Fin (N + 1) → Bool) j)) =
          (∑ j : Fin N, signVal (s j)) + 1 := by simp [Fin.sum_univ_succ, add_comm]
      have ht : (∑ j : Fin (N + 1), signVal ((Fin.cons true s : Fin (N + 1) → Bool) j)) =
          (∑ j : Fin N, signVal (s j)) + (-1) := by simp [Fin.sum_univ_succ, add_comm]
      rw [hf, ht]
      exact avg_add_sub_one_pow_two_mul _ l
    simp_rw [← div_eq_mul_inv, hbin]
    rw [expect_sum_comm]
    calc ∑ r ∈ range (l + 1),
            𝔼 s : Fin N → Bool,
              (Nat.choose (2 * l) (2 * r) : ℝ) * (∑ j : Fin N, signVal (s j)) ^ (2 * r)
        = ∑ r ∈ range (l + 1), (Nat.choose (2 * l) (2 * r) : ℝ) *
            𝔼 s : Fin N → Bool, (∑ j : Fin N, signVal (s j)) ^ (2 * r) :=
          sum_congr rfl fun r _ => (mul_expect _ _ _).symm
      _ ≤ ∑ r ∈ range (l + 1), (Nat.choose (2 * l) (2 * r) : ℝ) *
            (((2 * r - 1)‼ : ℝ) * (N : ℝ) ^ r) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih r) (Nat.cast_nonneg _)
      _ ≤ ∑ r ∈ range (l + 1), (((2 * l - 1)‼ : ℝ) * (Nat.choose l r : ℝ)) * (N : ℝ) ^ r := by
          refine sum_le_sum fun r hr => ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
          exact_mod_cast choose_two_mul_doubleFactorial_le (Nat.lt_succ_iff.mp (mem_range.mp hr))
      _ = ((2 * l - 1)‼ : ℝ) * ((N : ℝ) + 1) ^ l := by
          rw [add_pow, mul_sum]
          exact sum_congr rfl fun r _ => by ring
      _ = ((2 * l - 1)‼ : ℝ) * ((N + 1 : ℕ) : ℝ) ^ l := by
          rw [Nat.cast_add, Nat.cast_one]

end Cslib.BitString
