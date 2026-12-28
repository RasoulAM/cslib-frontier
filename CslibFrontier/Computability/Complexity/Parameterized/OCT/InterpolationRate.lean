/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RestartBudget
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Transferring the interpolation exponent to Odd Cycle Transversal

For large budgets `k`, choose a dyadic denominator within a factor of two of
`(log k)^(1/4) / √(log log k)`. At this index the overhead and the padded SAT exponent
both fit the same asymptotic bound. This choice only witnesses a bound for the minimum
over all scheduled indices. Small budgets still use the pointwise envelope.

## Main results

* `Cslib.Complexity.OCT.InterpolationRate.isLittleO_octRate` proves sublinearity in the
  deletion budget.
* `Cslib.Complexity.OCT.InterpolationRate.joint` transfers the interpolation counting scale
  to the base-two exponent of the schedule.
* `Cslib.Complexity.OCT.InterpolationRate.log_le` bounds the extra logarithmic term for
  encoding an arbitrarily large budget.

## References

Adapted from SiliconRaven's [OCT/InterpolationRate.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/InterpolationRate.lean
-/

public section

namespace Cslib.Complexity.OCT.InterpolationRate

open Asymptotics Filter Real SubexponentialSAT

/-- Asymptotic scale in the deletion budget for vertex or edge deletion. -/
@[expose] noncomputable def octRate (k : ℕ) : ℝ :=
  k * log (log k) ^ (3 / 2 : ℝ) / log k ^ (1 / 4 : ℝ)

/-- The base-two exponent scale is sublinear in the deletion budget. -/
theorem isLittleO_octRate : octRate =o[atTop] fun k : ℕ => (k : ℝ) := by
  have ht : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : (fun k : ℕ => log (log k) ^ (3 / 2 : ℝ) / log k ^ (1 / 4 : ℝ))
      =o[atTop] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr ((isLittleO_log_rpow_rpow_atTop
      (s := (1 / 4 : ℝ)) (3 / 2) (by norm_num)).tendsto_div_nhds_zero.comp ht)
  unfold octRate
  simpa only [mul_one, mul_div_assoc] using
    (isBigO_refl (fun k : ℕ => (k : ℝ)) atTop).mul_isLittleO h

private noncomputable def ratio (k : ℕ) : ℝ := sqrt (sqrt (log k)) / sqrt (log (log k))

variable {k i C : ℕ}

private lemma large : ∀ᶠ k : ℕ in atTop,
    16 ≤ k ∧ 1 ≤ log k ∧ 1 ≤ log (log k) ∧ log k ^ 3 ≤ k ∧
      1 ≤ ratio k ∧ ratio k ≤ log k := by
  have ht : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_pow_log_id_atTop (n := 3)).bound zero_lt_one),
    ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound zero_lt_one)]
    with k hk hl hll hc hs
  have h₁ : 0 ≤ log k := zero_le_one.trans hl
  have h₂ : 0 ≤ log (log k) := zero_le_one.trans hll
  rw [← sqrt_eq_rpow, norm_of_nonneg h₂, norm_of_nonneg (sqrt_nonneg _), one_mul] at hs
  rw [id_eq, norm_of_nonneg (pow_nonneg h₁ _), Real.norm_natCast, one_mul] at hc
  refine ⟨hk, hl, hll, hc, ?_, ?_⟩
  · exact (one_le_div (zero_lt_one.trans_le (one_le_sqrt.mpr hll))).mpr (sqrt_le_sqrt hs)
  · apply (div_le_self (sqrt_nonneg _) (one_le_sqrt.mpr hll)).trans
    exact (sqrt_le_self_iff.mpr (.inr (one_le_sqrt.mpr hl))).trans
      (sqrt_le_self_iff.mpr (.inr hl))

private lemma rate_eq (hl : 1 ≤ log k) (hll : 1 ≤ log (log k)) :
    octRate k = k * log (log k) / ratio k := by
  unfold octRate ratio
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (zero_lt_one.trans_le hll), rpow_one,
    show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, rpow_mul (zero_le_one.trans hl)]
  simp only [sqrt_eq_rpow, div_div_eq_mul_div]
  ring

private lemma log_sq (hl : 1 ≤ log k) (hll : 1 ≤ log (log k)) (hc : log k ^ 3 ≤ k)
    (hp : 1 ≤ ratio k) (hq : ratio k ≤ log k) : log k ^ 2 ≤ octRate k := by
  rw [rate_eq hl hll, le_div_iff₀ (zero_lt_one.trans_le hp)]
  calc
    _ ≤ log k ^ 2 * log k := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = log k ^ 3 := by ring
    _ ≤ k := hc
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hll

private lemma log_shift (hk : 16 ≤ k) : log ((k : ℝ) + 3) ≤ 2 * log k := by
  real_log [show (k : ℝ) + 3 ≤ k ^ 2 by cast_nlinarith]

/-- Absorbing a polynomial factor in `k + 1` costs only a constant multiple of this rate. -/
theorem log_le : ∀ᶠ k : ℕ in atTop, log ((k : ℝ) + 1) ≤ 2 * octRate k := by
  filter_upwards [large] with k h
  obtain ⟨hk, hl, hll, hc, hp, hq⟩ := h
  refine (log_le_log (by positivity) (by linarith : (k : ℝ) + 1 ≤ k + 3)).trans ?_
  exact (log_shift hk).trans (mul_le_mul_of_nonneg_left
    ((le_self_pow₀ hl two_ne_zero).trans (log_sq hl hll hc hp hq)) (by norm_num))

private lemma overhead (hk : 16 ≤ k) (hl : 1 ≤ log k) (hll : 1 ≤ log (log k))
    (hc : log k ^ 3 ≤ k) (hp : 1 ≤ ratio k) (hq : ratio k ≤ log k)
    (hi : 2 ^ i ≤ k + 1) (lo : (2 : ℝ) ^ i ≤ ratio k) (up : ratio k ≤ 2 * 2 ^ i) :
    Rates.overhead (k + 1) (Rates.block (k + 1) i) ≤ 20 * octRate k := by
  have ho := (Rates.overhead_bounds hi lo up).2
  have hd : log (2 * ratio k) ≤ 2 * log (log k) := calc
    _ ≤ log (2 * log k) := log_le_log (by positivity) (by gcongr)
    _ = log 2 + log (log k) := log_mul (by norm_num) (zero_lt_one.trans_le hl).ne'
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ : 0 ≤ log ((k : ℝ) + 3) := log_nonneg (by cast_linarith)
  have h₂ : (k : ℝ) + 1 ≤ 2 * k := by cast_linarith
  have hn' : 0 ≤ log (2 * ratio k) := log_nonneg (by linarith)
  have hs := log_sq hl hll hc hp hq
  refine ho.trans ?_
  push_cast
  rw [show (k : ℝ) + 1 + 2 = k + 3 by ring]
  calc
    _ ≤ (2 * log k) ^ 2 + (4 * (2 * k) / ratio k) * (2 * log (log k)) := by
      gcongr
      exact log_shift hk
    _ = 4 * log k ^ 2 + 16 * octRate k := by rw [rate_eq hl hll]; ring
    _ ≤ _ := by linarith

private lemma solver (hk : 16 ≤ k) (hl : 1 ≤ log k) (hll : 1 ≤ log (log k))
    (hC : 0 < C) (hCk : C ≤ k) (hi : 2 ^ i ≤ k) (lo : (2 : ℝ) ^ i ≤ ratio k) :
    interpolationScale (Rates.padded C (k + 1) i) ≤ 32 * C * octRate k := by
  let n := Rates.padded C (k + 1) i
  have hkn : k ≤ n :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hC).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have hn : n + 16 ≤ k ^ 4 := calc
    _ ≤ k * (k + 1) * k + 16 := by unfold n Rates.padded; gcongr
    _ ≤ _ := by
      nlinarith [Nat.mul_le_mul_left (k ^ 3) hk, Nat.mul_le_mul_left (k ^ 2) hk,
        Nat.mul_le_mul_left k hk]
  have hn' : (n : ℝ) ≤ (C : ℝ) * (2 * k) * ratio k := by
    simp only [n, Rates.padded, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat]
    gcongr
    cast_linarith
  have hl₁ : log k ≤ log ((n : ℝ) + 16) :=
    log_le_log (by positivity) (by cast_linarith)
  have hl₂ : log ((n : ℝ) + 16) ≤ 4 * log k := by
    real_log [show (n : ℝ) + 16 ≤ k ^ 4 by exact_mod_cast hn]
  have hd : log (log ((n : ℝ) + 16)) ≤ 4 * log (log k) := calc
    _ ≤ log (4 * log k) := log_le_log (log_add_sixteen_pos _) hl₂
    _ = log 4 + log (log k) := log_mul (by norm_num) (zero_lt_one.trans_le hl).ne'
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hs := log_log_add_sixteen_pos n
  have hpos : 0 < ratio k := lt_of_lt_of_le (by positivity) lo
  have he : sqrt (sqrt (log k)) ^ 2 = sqrt (log k) := sq_sqrt (sqrt_nonneg _)
  change interpolationScale n ≤ _
  unfold interpolationScale
  calc
    _ ≤ C * (2 * (k : ℝ)) * ratio k * (4 * log (log k)) ^ 2 / sqrt (log k) := by gcongr
    _ = _ := by
      rw [← he, rate_eq hl hll, ratio]
      field_simp
      rw [sq_sqrt (zero_le_one.trans hll)]
      ring

/-- A SAT exponent bounded by the interpolation scale gives the displayed OCT rate
on the whole schedule. The argument does not require monotonicity of the exponent. -/
theorem joint (A : ℝ) (d C : ℕ) {f : ℕ → ℝ} (hf : f =O[atTop] interpolationScale) :
    Premises.joint A d C f =O[atTop] octRate := by
  obtain ⟨B, hB, hf⟩ := hf.exists_pos
  obtain ⟨n, hn⟩ := eventually_atTop.mp hf.bound
  let D := Time.coefficient A d
  have hD : 0 ≤ D := by unfold D Time.coefficient; positivity
  apply Premises.binary_bigO (A := 20 * D + 32 * C * B + |f 0|)
  filter_upwards [large, eventually_ge_atTop C, eventually_ge_atTop n] with k h hCk hnk
  obtain ⟨hk, hl, hll, hc, hp, hq⟩ := h
  obtain ⟨i, lo, up⟩ := exists_nat_pow_near hp (by norm_num : (1 : ℝ) < 2)
  have hi : 2 ^ i ≤ k := by
    exact_mod_cast lo.trans (hq.trans (log_le_self (Nat.cast_nonneg k)))
  have hi' := hi.trans (Nat.le_succ _)
  have hr : 1 ≤ octRate k := (one_le_pow₀ hl).trans (log_sq hl hll hc hp hq)
  have ho := overhead hk hl hll hc hp hq hi' lo (by simpa only [pow_succ'] using up.le)
  refine Rates.best_le (Nat.le_log_of_pow_le (by decide) hi') (by positivity) ?_
  have hcost := mul_le_mul_of_nonneg_left ho hD
  change D * _ + f (Rates.padded C (k + 1) i) ≤ _
  rcases Nat.eq_zero_or_pos C with hC | hC
  · simp only [hC, Rates.padded, zero_mul, Nat.cast_zero, mul_zero, add_zero]
    linarith only [hcost, (le_abs_self (f 0)).trans (le_mul_of_one_le_right (abs_nonneg _) hr)]
  · have hpad : k ≤ Rates.padded C (k + 1) i :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hC).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    have hs := hn _ (hnk.trans hpad)
    rw [norm_of_nonneg (interpolationScale_nonneg _)] at hs
    have hsolver := (Real.le_norm_self _).trans (hs.trans
      (mul_le_mul_of_nonneg_left (solver hk hl hll hC hCk hi lo) hB.le))
    linarith only [hcost, hsolver, mul_nonneg (abs_nonneg (f 0)) (zero_le_one.trans hr)]

end Cslib.Complexity.OCT.InterpolationRate
