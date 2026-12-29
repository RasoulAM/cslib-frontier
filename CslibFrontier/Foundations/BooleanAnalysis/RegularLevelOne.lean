/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.Data.BitString.Sign.Rounding
public import CslibFrontier.Foundations.Probability.Gaussian.Isoperimetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.BooleanAnalysis.RegularExcess
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Foundations.BooleanAnalysis.RegularLinearForm
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The 2/π theorem

For functions taking values in `[-1,1]`, the mean absolute value of the degree-one part
bounds the degree-one weight from above. If every singleton coefficient has magnitude
at most `ε`, this yields the `2/π + 8ε` bound. Near equality forces a Boolean function to
agree with the sign of its degree-one part except near the threshold or where the loss is large.
See [O'Donnell, §5.4, pp. 127–129][ODonnell2014].

`levelWeight_one_le_gaussianIsoperimetric_sq_add` also takes the mean absolute
value into account, distinguishing nonnegative functions from signed ones.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ} {ε σ : ℝ}

private theorem normalized_levelPart_one (hσ : 0 < σ) (hw : levelWeight 1 f = σ ^ 2)
    (hr : ∀ i, |fourierCoeff f {i}| ≤ ε) :
    ∃ a : ι → ℝ, (∑ i, a i ^ 2) = 1 ∧ (∀ i, |a i| ≤ ε / σ) ∧
      ∀ x, (∑ i, signVal (x i) * a i) = levelPart 1 f x / σ := by
  refine ⟨fun i => fourierCoeff f {i} / σ, ?_, ?_, ?_⟩
  · simp only [div_pow, ← sum_div, ← levelWeight_one, hw, div_self (by positivity : σ ^ 2 ≠ 0)]
  · intro i
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hr i) hσ.le
  · intro x
    simp only [levelPart_one, ← mul_div_assoc, ← sum_div]

private theorem expect_mul_levelPart_one : (𝔼 x, f x * levelPart 1 f x) = levelWeight 1 f := by
  rw [expect_mul_eq_sum_fourierCoeff_mul, levelWeight, sum_filter]
  simp only [fourierCoeff_levelPart, mul_ite, mul_zero, sq]

private theorem levelPart_one_loss (hσ : 0 < σ) (hw : levelWeight 1 f = σ ^ 2)
    (hr : ∀ i, |fourierCoeff f {i}| ≤ ε) :
    (𝔼 x, (|levelPart 1 f x| - f x * levelPart 1 f x)) ≤
      (2 / π - levelWeight 1 f) / 2 + 4 * ε := by
  obtain ⟨a, ha, hb, he⟩ := normalized_levelPart_one hσ hw hr
  have hu := (abs_le.mp (abs_expect_abs_sum_signVal_mul_sub_sqrt_two_div_pi_le ha hb)).2
  simp only [he, abs_div, abs_of_pos hσ, ← expect_div] at hu
  have hm := (div_le_iff₀ hσ).mp (sub_le_iff_le_add.mp hu)
  rw [add_mul, mul_assoc 4, div_mul_cancel₀ _ hσ.ne'] at hm
  rw [expect_sub_distrib, expect_mul_levelPart_one, hw]
  nlinarith [sq_nonneg (σ - √(2 / π)), Real.sq_sqrt (by positivity : 0 ≤ 2 / π)]

/-- **The 2/π theorem, weight bound** [O'Donnell, §5.4, (5.16)][ODonnell2014].
If `|f| ≤ 1` and `|f̂({i})| ≤ ε` for all `i`, then `W¹[f] ≤ 2/π + 8ε`. -/
theorem levelWeight_one_le_two_div_pi_add (hf : ∀ x, |f x| ≤ 1) (hε : 0 ≤ ε)
    (hr : ∀ i, |fourierCoeff f {i}| ≤ ε) :
    levelWeight 1 f ≤ 2 / π + 8 * ε := by
  by_cases hw : 0 < levelWeight 1 f
  · have hl := levelPart_one_loss (Real.sqrt_pos.mpr hw) (Real.sq_sqrt hw.le).symm hr
    have hz : 0 ≤ 𝔼 x, (|levelPart 1 f x| - f x * levelPart 1 f x) := by
      refine expect_nonneg fun x _ => sub_nonneg.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf x)
    linarith
  · exact (not_lt.mp hw).trans (by positivity)

private theorem weighted_max_le {x y t b : ℝ} (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc (-b) 1) :
    x * y + (1 + b - |x|) * t ≤ max y t + b * max (-y) t := by
  rcases le_total 0 x with hp | hn
  · rw [abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left y t) hp,
      mul_le_mul_of_nonneg_left (le_max_right y t) (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left (le_max_right (-y) t) hb]
  · rw [abs_of_nonpos hn]
    nlinarith [le_max_right y t, mul_le_mul_of_nonneg_left (le_max_left (-y) t) (neg_nonneg.mpr hn),
      mul_le_mul_of_nonneg_left (le_max_right (-y) t) (show 0 ≤ b + x by linarith [hx.1])]

open ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory in
/-- **Gaussian level-one bound with asymmetric range.** A correction of
[O'Donnell, Exercise 5.44][ODonnell2014]. For `[0,1]` use `b = 0` and mass bound
`α`. For `[-1,1]` use `b = 1` and mass bound `2α`, giving the leading term
`4 U(α)²`. The printed signed estimate with leading term `U(2α)²` fails. -/
theorem levelWeight_one_le_gaussianIsoperimetric_sq_add {n : ℕ}
    {f : (Fin n → Bool) → ℝ} {α b : ℝ} (hα : 0 < α) (ha : α ≤ 1 / 2) (hb : 0 ≤ b)
    (hf : ∀ x, f x ∈ Set.Icc (-b) 1) (hm : 𝔼 x, |f x| ≤ (1 + b) * α)
    (hε : 0 ≤ ε) (hr : ∀ i, |fourierCoeff f {i}| ≤ ε) :
    levelWeight 1 f ≤ ((1 + b) * gaussianIsoperimetric α) ^ 2 +
      (1 + b) * (4 + 60 * gaussianQuantile (1 - α)) * ε := by
  let t := gaussianQuantile (1 - α)
  have hq : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht : 0 ≤ t := by
    rw [← gaussianQuantile_half]
    exact strictMonoOn_gaussianQuantile.monotoneOn
      (by constructor <;> norm_num) hq (by linarith)
  by_cases hw : 0 < levelWeight 1 f
  · let σ := √(levelWeight 1 f)
    have hs : 0 < σ := sqrt_pos.mpr hw
    have he : levelWeight 1 f = σ ^ 2 := (sq_sqrt hw.le).symm
    obtain ⟨a, hu, hr', hl⟩ := normalized_levelPart_one hs he hr
    let L (x : Fin n → Bool) := ∑ i, signVal (x i) * a i
    have hm' := expect_max_sum_signVal_mul_le hu hr' ht
    rw [← gaussianIsoperimetric_cdf, cdf_gaussianQuantile hq,
      gaussianIsoperimetric_one_sub] at hm'
    have hi : (𝔼 x, (f x * levelPart 1 f x / σ + (1 + b - |f x|) * t)) ≤
        𝔼 x, (max (L x) t + b * max (L (fun i => !x i)) t) := by
      refine expect_le_expect fun x _ => ?_
      rw [show L (fun i => !x i) = -L x by simp [L, sum_neg_distrib], mul_div_assoc, ← hl]
      exact weighted_max_le hb (hf x)
    rw [expect_add_distrib, ← expect_div, expect_mul_levelPart_one, ← expect_mul,
      expect_sub_distrib, Fintype.expect_const, he, sq, mul_div_cancel_right₀ _ hs.ne',
      expect_add_distrib, ← mul_expect, Fintype.expect_comp_not (fun x => max (L x) t)] at hi
    have h : σ ≤ (1 + b) * gaussianIsoperimetric α +
        (1 + b) * (2 + 30 * t) * (ε / σ) := by
      dsimp [L] at hi
      linarith only [hi, mul_le_mul_of_nonneg_left hm' (show 0 ≤ 1 + b by positivity),
        mul_le_mul_of_nonneg_right hm ht]
    have hmσ := mul_le_mul_of_nonneg_right h hs.le
    rw [add_mul, mul_assoc _ (ε / σ), div_mul_cancel₀ _ hs.ne'] at hmσ
    rw [he]
    change σ ^ 2 ≤ _ + (1 + b) * (4 + 60 * t) * ε
    nlinarith only [hmσ, sq_nonneg (σ - (1 + b) * gaussianIsoperimetric α)]
  · change levelWeight 1 f ≤ _ + (1 + b) * (4 + 60 * t) * ε
    exact (not_lt.mp hw).trans (by positivity)

private theorem disagreement_mul_le (b : Bool) (u : ℝ) (hs : 1 / 2 ≤ σ)
    {t : ℝ} (ht : 0 ≤ t) :
    (if b ≠ decide (u < 0) then (1 : ℝ) else 0) * t ≤
      (if -t ≤ u / σ ∧ u / σ ≤ t then (1 : ℝ) else 0) * t + (|u| - signVal b * u) := by
  have hs' : 0 < σ := by linarith
  have hloss : 0 ≤ |u| - signVal b * u := by
    cases b <;> simp only [signVal_false, signVal_true, one_mul, neg_one_mul] <;>
      linarith [le_abs_self u, neg_le_abs u]
  split_ifs with h h' h'
  · linarith
  · rw [← abs_le, abs_div, abs_of_pos hs', not_le, lt_div_iff₀ hs'] at h'
    have hlarge : t ≤ 2 * |u| := by nlinarith [mul_le_mul_of_nonneg_left hs ht]
    cases b
    · have hu : u < 0 := by simpa using h
      rw [signVal_false, abs_of_neg hu, one_mul] at *
      linarith
    · have hu : 0 ≤ u := by simpa using h
      rw [signVal_true, abs_of_nonneg hu, neg_one_mul] at *
      linarith
  · linarith
  · linarith

variable {n : ℕ} {g : (Fin n → Bool) → Bool}

private theorem disagreement_expect_mul_le
    (hs : 1 / 2 ≤ σ) (hw : levelWeight 1 (fun x => signVal (g x)) = σ ^ 2)
    (hr : ∀ i, |fourierCoeff (fun x => signVal (g x)) {i}| ≤ ε)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 x, if g x ≠ signRound (levelPart 1 (fun y => signVal (g y))) x
      then (1 : ℝ) else 0) * t ≤
        (2 * t + 8 * (ε / σ)) * t + ((2 / π - σ ^ 2) / 2 + 4 * ε) := by
  have hs' : 0 < σ := by linarith
  obtain ⟨a, ha, hb, he⟩ := normalized_levelPart_one hs' hw hr
  have hsmall := rademacher_antiConcentration_of_abs_le a ha hb (neg_le_self ht)
  simp only [he, sub_neg_eq_add, ← two_mul] at hsmall
  have hl := levelPart_one_loss hs' hw hr
  rw [hw] at hl
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hsmall ht) hl)
  rw [expect_mul, expect_mul, ← expect_add_distrib]
  exact expect_le_expect fun x _ => disagreement_mul_le _ _ hs ht

/-- **The 2/π theorem, stability** [O'Donnell, §5.4, p. 127][ODonnell2014].
If a Boolean function has singleton Fourier coefficients of magnitude at most `ε` and
degree-one weight at least `2/π - ε`, it disagrees with the sign of its degree-one part
on at most a `23√ε` fraction of inputs. Ties round to `+1`. -/
theorem hammingDist_signRound_levelPart_one_div_le
    (hr : ∀ i, |fourierCoeff (fun x => signVal (g x)) {i}| ≤ ε)
    (hw : 2 / π - ε ≤ levelWeight 1 (fun x => signVal (g x))) :
    (hammingDist g (signRound (levelPart 1 (fun x => signVal (g x)))) : ℝ) /
      2 ^ n ≤ 23 * √ε := by
  have hd := hammingDist_div_two_pow_eq_expect g (signRound (levelPart 1 (fun x => signVal (g x))))
  rw [Fintype.card_fin] at hd
  rw [hd]
  by_cases hlarge : 1 / 4 ≤ ε
  · refine expect_le univ_nonempty fun x _ => ?_
    have h := Real.sq_sqrt (by linarith : 0 ≤ ε)
    split <;> nlinarith [Real.sqrt_nonneg ε]
  let f := fun x => signVal (g x)
  let σ := √(levelWeight 1 f)
  have hσ : σ ^ 2 = levelWeight 1 f := Real.sq_sqrt (levelWeight_nonneg _ _)
  have hs : 1 / 2 ≤ σ := by
    have hp : 1 / 2 < 2 / π := (lt_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
    change 2 / π - ε ≤ levelWeight 1 f at hw
    nlinarith [show 0 ≤ σ from Real.sqrt_nonneg _]
  have hε : 0 < ε := by
    by_contra! he
    have hz (i) : fourierCoeff f {i} = 0 :=
      abs_nonpos_iff.mp ((hr i).trans he)
    rw [levelWeight_one] at hσ
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at hσ
    nlinarith
  have ht := Real.sqrt_pos.mpr hε
  have hreg : ε / σ ≤ 2 * ε :=
    (div_le_iff₀ (by linarith : 0 < σ)).2 (by nlinarith)
  apply le_of_mul_le_mul_right _ ht
  refine (disagreement_expect_mul_le hs hσ.symm hr ht.le).trans ?_
  change 2 / π - ε ≤ levelWeight 1 f at hw
  have heq := Real.sq_sqrt hε.le
  have hle : ε ≤ √ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (hreg.trans (by linarith : 2 * ε ≤ 2 * √ε)) ht.le]

end Cslib.BitString
