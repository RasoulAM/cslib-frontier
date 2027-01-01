/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Probability.PMF.Event

/-!
# Worst-case correction and stochastic error

Proposition 6.4.1 and Exercise 6.5 of [GuruswamiRudraSudan2025]. The reverse direction needs
positive crossover probability. At zero noise even the identity code has zero error.
-/

public section

namespace Cslib.BitString

open Finset Filter
open scoped unitInterval

variable {M : Type*} {n : ℕ}

/-- A decoder correcting errors up to fraction `p + ε` for message `m` has a tail bound
on the binary symmetric channel (Proposition 6.4.1). -/
theorem decodingError_le_exp_of_corrects (p : I) {ε : ℝ} (hε : 0 ≤ ε)
    (E : M → BitString n) (D : BitString n → M)
    (m : M) (h : ∀ e, (weight e : ℝ) ≤ (p + ε) * n → D (E m + e) = m) :
    decodingError p E D m ≤ Real.exp (-2 * ε ^ 2 * n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using decodingError_le_one p E D m
  let r := ⌊((p : ℝ) + ε) * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ((p : ℝ) + ε) * n < r + 1 := Nat.lt_floor_add_one _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ht := bscNoise_toOuterMeasure_lt_weight_toReal_le (ι := Fin n) p (r := r)
    (by rw [Fintype.card_fin]; nlinarith)
  rw [bscNoise_toOuterMeasure_lt_weight_toReal, ← bernoulliAverage_lt_weight,
    Fintype.card_fin] at ht
  rw [decodingError_eq_bernoulliAverage]
  refine le_trans ?_ (ht.trans ?_)
  · refine bernoulliAverage_mono p.property.1 p.property.2 fun e => ?_
    by_cases he : r < weight e
    · simp only [he, ↓reduceIte]
      split <;> norm_num
    · have hd := h e (Nat.le_floor_iff (by have := p.property.1; positivity) |>.mp
        (le_of_not_gt he))
      simp [hd, he]
  · apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hn']
    have hs : (ε * n) ^ 2 ≤ (r + 1 - n * (p : ℝ)) ^ 2 := by
      gcongr
      nlinarith
    linarith

private theorem likelihood_ratio_bound (p : I) (hp : (p : ℝ) ≤ 1 / 2)
    (x z y : BitString n) :
    ((p : ℝ) / (1 - p)) ^ hammingDist z x * (bsc p x y).toReal ≤ (bsc p z y).toReal := by
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have h (u : BitString n) : (bsc p u y).toReal =
      ((p : ℝ) / (1 - p)) ^ hammingDist u y * (1 - p) ^ n := by
    rw [bsc_apply_toReal, Fintype.card_fin, div_pow]
    have hd := hammingDist_le_card_fintype (x := u) (y := y)
    rw [Fintype.card_fin] at hd
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hd]
  rw [h x, h z, ← mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (div_nonneg p.property.1 hq.le)
    ((div_le_one hq).mpr (by linarith)) (hammingDist_triangle z x y)) (by positivity)

/-- Two different messages cannot both have error below half the likelihood ratio bound,
even when the encoder has collisions. -/
theorem pow_odds_le_add_decodingError (p : I) (hp : (p : ℝ) ≤ 1 / 2)
    (E : M → BitString n) (D : BitString n → M) {a b : M} (hab : a ≠ b) :
    ((p : ℝ) / (1 - p)) ^ hammingDist (E b) (E a) ≤
      decodingError p E D a + decodingError p E D b := by
  classical
  let t := ((p : ℝ) / (1 - p)) ^ hammingDist (E b) (E a)
  have ht : t ≤ 1 := pow_le_one₀ (div_nonneg p.property.1 (by linarith))
    ((div_le_one (by linarith : 0 < 1 - (p : ℝ))).mpr (by linarith))
  have hs := Probability.PMF.sum_toReal (bsc p (E a))
  rw [decodingError_def, decodingError_def, Probability.PMF.toOuterMeasure_apply_toReal,
    Probability.PMF.toOuterMeasure_apply_toReal, ← sum_add_distrib]
  change t ≤ _
  nth_rw 1 [← mul_one t, ← hs, mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hy : D y = a
  · simpa [hy, hab, t] using likelihood_ratio_bound p hp (E a) (E b) y
  · exact (mul_le_of_le_one_left ENNReal.toReal_nonneg ht).trans
      (by simp only [hy, ne_eq, not_false_eq_true, ↓reduceIte]; split <;> simp)

/-- Exercise 6.5. A uniform exponential bound on message errors forces a positive relative
distance for all large block lengths, with the threshold independent of the message space. -/
theorem eventually_hammingDist_lower_of_decodingError (p : I) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1 / 2) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ {A : Type*} (E : A → BitString n) (D : BitString n → A),
      (∀ m, decodingError p E D m ≤ Real.exp (-(γ * n))) →
      ∀ a b, a ≠ b → δ * n ≤ (hammingDist (E a) (E b) : ℝ) := by
  let t := (p : ℝ) / (1 - p)
  have hq : 0 < 1 - (p : ℝ) := by linarith
  have ht : 0 < t := div_pos hp hq
  have hl := Real.log_neg ht ((div_lt_one hq).mpr (by linarith))
  refine ⟨γ / (-2 * Real.log t), div_pos hγ (by linarith), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * Real.log 2 / γ))] with n hn A E D he a b hab
  have hb : t ^ hammingDist (E a) (E b) ≤ 2 * Real.exp (-(γ * n)) :=
    (pow_odds_le_add_decodingError p hp'.le E D hab.symm).trans (by linarith [he a, he b])
  have hg := Real.log_le_log (by positivity) hb
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_exp] at hg
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < -2 * Real.log t)]
  linarith [(div_le_iff₀ hγ).mp hn]

end Cslib.BitString
