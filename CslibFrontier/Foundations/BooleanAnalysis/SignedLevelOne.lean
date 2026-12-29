/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.Probability.Gaussian.Isoperimetric
import CslibFrontier.Foundations.BooleanAnalysis.HammingBallWeight
import CslibFrontier.Foundations.BooleanAnalysis.RegularLevelOne

/-!
# The optimal leading term for regular level-one weight

Fix `b ≥ 0` and `0 < α ≤ 1/2`.
For functions with values in `[-b, 1]` and mean absolute value at most
`(1 + b) α`, the least possible leading term in a bound with linear
regularity error is `((1 + b) U(α))²`. Use an upper Hamming ball minus
`b` times its reflection, choosing its limiting mass slightly below `α`
so that the mass constraint holds in finite dimensions.

Consequently the signed assertion in [O'Donnell, Exercise 5.44][ODonnell2014]
fails at every mass in its stated range. We characterize exactly when the
printed leading term works on an interval `[-b, 1]` at a fixed mass bound.
-/

public section

namespace Cslib.BitString

open Finset Filter Real ProbabilityTheory
open Cslib.ForMathlib.ProbabilityTheory
open scoped Topology BigOperators

variable {n : ℕ} {α b ε B : ℝ}

private noncomputable def reflectedDiff (b : ℝ) (H : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  H x - b * H (fun i => !x i)

private theorem reflectedDiff_bounds (hb : 0 ≤ b) {H : (Fin n → Bool) → ℝ}
    (hH : ∀ x, H x ∈ Set.Icc (0 : ℝ) 1) (hm : 𝔼 x, H x ≤ α) :
    (∀ x, reflectedDiff b H x ∈ Set.Icc (-b) 1) ∧
      (𝔼 x, |reflectedDiff b H x|) ≤ (1 + b) * α := by
  have hp (x : Fin n → Bool) := mul_nonneg hb (hH (fun i => !x i)).1
  constructor
  · intro x
    have hl := mul_le_of_le_one_right hb (hH (fun i => !x i)).2
    unfold reflectedDiff
    exact ⟨by linarith [(hH x).1], (sub_le_self _ (hp x)).trans (hH x).2⟩
  · have he : (𝔼 x : Fin n → Bool, H (fun i => !x i)) = 𝔼 x, H x := by
      simpa using fourierCoeff_comp_not H ∅
    calc
      _ ≤ 𝔼 x : Fin n → Bool, (H x + b * H (fun i => !x i)) := by
        refine expect_le_expect fun x _ => ?_
        simpa only [reflectedDiff, abs_of_nonneg (hH x).1, abs_of_nonneg (hp x)] using
          abs_sub (H x) (b * H (fun i => !x i))
      _ ≤ _ := by
        rw [expect_add_distrib, ← mul_expect, he, add_mul, one_mul]
        exact add_le_add hm (mul_le_mul_of_nonneg_left hm hb)

private theorem levelWeight_reflectedDiff (b : ℝ) (H : (Fin n → Bool) → ℝ) :
    levelWeight 1 (reflectedDiff b H) = (1 + b) ^ 2 * levelWeight 1 H := by
  rw [levelWeight_one, levelWeight_one, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold reflectedDiff
  rw [fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_comp_not, card_singleton, pow_one]
  ring

private theorem singleton_le_of_symmetric {f : (Fin n → Bool) → ℝ}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) x, f (x ∘ σ) = f x)
    (hε : 0 < ε) (hw : levelWeight 1 f < n * ε ^ 2) (i : Fin n) :
    |fourierCoeff f {i}| ≤ ε := by
  have he (j : Fin n) : fourierCoeff f {j} = fourierCoeff f {i} :=
    fourierCoeff_singleton_eq_of_comp_swap (hs _)
  rw [levelWeight_one] at hw
  simp_rw [he] at hw
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
  exact le_of_sq_le_sq (by rw [sq_abs]; exact (lt_of_mul_lt_mul_left hw (by positivity)).le) hε.le

private theorem exists_smaller_volume (hα : 0 < α) (ha : α ≤ 1 / 2)
    (hB : B < ((1 + b) * gaussianIsoperimetric α) ^ 2) :
    ∃ β ∈ Set.Ioo 0 α, B < (1 + b) ^ 2 * gaussianIsoperimetric β ^ 2 := by
  have hc := (hasDerivAt_gaussianIsoperimetric ⟨hα, by linarith⟩).continuousAt
  have ht : Tendsto (fun x => (1 + b) ^ 2 * gaussianIsoperimetric x ^ 2) (𝓝[<] α)
      (𝓝 ((1 + b) ^ 2 * gaussianIsoperimetric α ^ 2)) :=
    ((hc.pow 2).const_mul _).tendsto.mono_left nhdsWithin_le_nhds
  rw [mul_pow] at hB
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hα)).and (ht.eventually (lt_mem_nhds hB))).exists

/-- Any smaller leading term is exceeded in all sufficiently large dimensions,
even with any prescribed positive bound on the singleton coefficients. -/
theorem eventually_exists_levelWeight_one_gt (hα : 0 < α) (ha : α ≤ 1 / 2)
    (hb : 0 ≤ b) (hB : B < ((1 + b) * gaussianIsoperimetric α) ^ 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → ℝ, (∀ x, f x ∈ Set.Icc (-b) 1) ∧
      (𝔼 x, |f x|) ≤ (1 + b) * α ∧ (∀ i, |fourierCoeff f {i}| ≤ ε) ∧ B < levelWeight 1 f := by
  obtain ⟨β, hβ, hB'⟩ := exists_smaller_volume hα ha hB
  let H := fun (n : ℕ) (x : Fin n → Bool) =>
    if -gaussianQuantile β < (√n)⁻¹ * ∑ i, signVal (x i) then (1 : ℝ) else 0
  obtain ⟨hm, hw⟩ := tendsto_hammingBall_of_volume (α := β) ⟨hβ.1, by linarith [hβ.2]⟩
  have ht : Tendsto (fun n => levelWeight 1 (reflectedDiff b (H n))) atTop
      (𝓝 ((1 + b) ^ 2 * gaussianIsoperimetric β ^ 2)) := by
    simp_rw [levelWeight_reflectedDiff]
    exact hw.const_mul _
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * ε ^ 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [hm.eventually (gt_mem_nhds hβ.2), ht.eventually (lt_mem_nhds hB'),
    ht.eventually (gt_mem_nhds (lt_add_one _)),
    hn.eventually (eventually_gt_atTop ((1 + b) ^ 2 * gaussianIsoperimetric β ^ 2 + 1))]
    with n hm' hw' h₁ h₂
  have hr : ∀ x, H n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold H
    split <;> simp
  obtain ⟨hf, hf'⟩ := reflectedDiff_bounds (α := α) hb hr (le_of_lt hm')
  refine ⟨_, hf, hf', singleton_le_of_symmetric ?_ hε (h₁.trans h₂), hw'⟩
  intro σ x
  simp only [reflectedDiff, H, Function.comp_apply, Equiv.sum_comp σ fun i => signVal (x i),
    Equiv.sum_comp σ fun i => signVal (!x i)]

private theorem eventually_add_mul_lt {x y : ℝ} (h : x < y) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + C * ε < y := by
  have ht : Tendsto (fun ε : ℝ => x + C * ε) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun ε : ℝ => x + C * ε) 0 := by fun_prop
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  exact ht.eventually (gt_mem_nhds h)

/-- The exact leading term in a uniform bound with linear regularity error.
The constant multiplying the error may depend on the range and the mass. -/
theorem isLeast_levelWeight_one_le_add_mul (hα : 0 < α) (ha : α ≤ 1 / 2) (hb : 0 ≤ b) :
    IsLeast {B : ℝ | ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Set.Icc (-b) 1) → (𝔼 x, |f x|) ≤ (1 + b) * α →
      ∀ ε : ℝ, 0 ≤ ε → (∀ i, |fourierCoeff f {i}| ≤ ε) → levelWeight 1 f ≤ B + C * ε}
      (((1 + b) * gaussianIsoperimetric α) ^ 2) := by
  constructor
  · exact ⟨(1 + b) * (4 + 60 * gaussianQuantile (1 - α)), fun _ _ hf hm _ hε hr =>
      levelWeight_one_le_gaussianIsoperimetric_sq_add hα ha hb hf hm hε hr⟩
  rintro B ⟨C, hC⟩
  by_contra! hB
  obtain ⟨ε, hε, he⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (eventually_add_mul_lt hB C)).exists
  obtain ⟨n, f, hf, hm, hr, hw⟩ := (eventually_exists_levelWeight_one_gt hα ha hb he hε).exists
  exact hw.not_ge (hC n f hf hm ε (le_of_lt hε) hr)

private theorem gaussian_sq_lt_scaled (hα : 0 < α) (ha : α ≤ 1) (hb : 0 < b) :
    gaussianIsoperimetric α ^ 2 <
      ((1 + b) * gaussianIsoperimetric (α / (1 + b))) ^ 2 := by
  have hp : 0 < 1 + b := by positivity
  have hlt : 1 / (1 + b) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h := strictConcaveOn_gaussianIsoperimetric.2 (Set.left_mem_Icc.mpr zero_le_one)
    (show α ∈ Set.Icc (0 : ℝ) 1 from ⟨hα.le, ha⟩) hα.ne (sub_pos.mpr hlt)
    (one_div_pos.mpr hp) (sub_add_cancel _ _)
  simp only [smul_eq_mul, gaussianIsoperimetric_zero, mul_zero, zero_add, one_div,
    inv_mul_eq_div] at h
  exact pow_lt_pow_left₀ ((div_lt_iff₀' hp).mp h) (gaussianIsoperimetric_nonneg _) (by norm_num)

private theorem gaussian_sq_lt_half (hα : 1 / 2 < α) (ha : α ≤ 1) :
    gaussianIsoperimetric α ^ 2 < gaussianIsoperimetric (1 / 2) ^ 2 := by
  have h := strictConcaveOn_gaussianIsoperimetric.2
    (show α ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, ha⟩)
    (show 1 - α ∈ Set.Icc (0 : ℝ) 1 by constructor <;> linarith)
    (by linarith : α ≠ 1 - α)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, gaussianIsoperimetric_one_sub,
    show 1 / 2 * α + 1 / 2 * (1 - α) = 1 / 2 by ring] at h
  exact pow_lt_pow_left₀ (by linarith) (gaussianIsoperimetric_nonneg _) (by norm_num)

/-- **Range correction for [O'Donnell, Exercise 5.44][ODonnell2014].**
At fixed mass bound `α`, the printed leading term `U(α)²` admits a uniform
linear error on `[-b,1]` exactly when the range is nonnegative and the mass
bound is at most one half. In particular, for the exercise's `0 < α < 1/2`,
every positive allowance for negative values makes the assertion false. -/
theorem exists_levelWeight_one_le_gaussianIsoperimetric_sq_add_iff
    (hα : 0 < α) (ha : α ≤ 1) (hb : 0 ≤ b) :
    (∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Set.Icc (-b) 1) → (𝔼 x, |f x|) ≤ α →
      ∀ ε : ℝ, 0 ≤ ε → (∀ i, |fourierCoeff f {i}| ≤ ε) →
        levelWeight 1 f ≤ gaussianIsoperimetric α ^ 2 + C * ε) ↔
      b = 0 ∧ α ≤ 1 / 2 := by
  constructor
  · rintro ⟨C, hC⟩
    have hhalf : α ≤ 1 / 2 := by
      by_contra! h
      apply (gaussian_sq_lt_half h ha).not_ge
      have hl := isLeast_levelWeight_one_le_add_mul (by norm_num : (0 : ℝ) < 1 / 2)
        le_rfl (le_refl 0)
      simp only [add_zero, one_mul, neg_zero] at hl
      refine hl.2 ⟨C, fun n f hf hm => hC n f (fun x => ?_) (hm.trans h.le)⟩
      exact ⟨(neg_nonpos.mpr hb).trans (hf x).1, (hf x).2⟩
    refine ⟨?_, hhalf⟩
    by_contra h
    have hp : 0 < 1 + b := by positivity
    apply (gaussian_sq_lt_scaled hα ha (lt_of_le_of_ne hb (Ne.symm h))).not_ge
    have hsmall := (div_le_self hα.le (by linarith : 1 ≤ 1 + b)).trans hhalf
    refine (isLeast_levelWeight_one_le_add_mul (div_pos hα hp) hsmall hb).2
      ⟨C, fun n f hf hm => hC n f hf ?_⟩
    rwa [mul_div_cancel₀ _ hp.ne'] at hm
  · rintro ⟨rfl, hhalf⟩
    simpa only [Set.mem_ofPred_eq, add_zero, one_mul] using
      (isLeast_levelWeight_one_le_add_mul hα hhalf (le_refl 0)).1

/-- **Failure of the signed bound at every mass** [O'Donnell, Exercise 5.44][ODonnell2014].
For each fixed mass and proposed constant, every sufficiently small positive
regularity parameter admits counterexamples in all sufficiently large dimensions. -/
theorem eventually_exists_signed_levelWeight_one_gt_gaussianIsoperimetric_sq_add
    (hα : 0 < α) (ha : α ≤ 1) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → ℝ,
      (∀ x, |f x| ≤ 1) ∧ (𝔼 x, |f x|) ≤ α ∧ (∀ i, |fourierCoeff f {i}| ≤ ε) ∧
      gaussianIsoperimetric α ^ 2 + C * ε < levelWeight 1 f := by
  have hgap : gaussianIsoperimetric α ^ 2 < ((1 + 1) * gaussianIsoperimetric (α / 2)) ^ 2 := by
    simpa only [one_add_one_eq_two] using gaussian_sq_lt_scaled hα ha zero_lt_one
  filter_upwards [self_mem_nhdsWithin, eventually_add_mul_lt hgap C] with ε hε he
  filter_upwards [eventually_exists_levelWeight_one_gt (by positivity : 0 < α / 2)
    (by linarith) zero_le_one he hε] with n hn
  obtain ⟨f, hf, hm, hr, hw⟩ := hn
  exact ⟨f, fun x => abs_le.mpr (hf x), by linarith, hr, hw⟩

end Cslib.BitString
