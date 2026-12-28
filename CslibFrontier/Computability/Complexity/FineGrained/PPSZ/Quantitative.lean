/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Quantitative bounds on the PPSZ forcing probability

This module proves explicit non-asymptotic bounds on the PPSZ limit constant `mu k / (k - 1)` and
the depth-`d` forcing integral `qbar k d` of
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.GeneralK`:

* `qbar_two`: exact closed form `qbar 2 h = h / (h + 1)` for `k = 2` [PaturiSaksZane2000].
* `pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`, by termwise
  comparison of `mu_div_eq_tsum` with `∑_{j ≥ 1} 1 / j ^ 2 = π ^ 2 / 6` [Paturi, Pudlák, Saks,
  and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005].
* `mu_div_sub_qbar_le_eps`: `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`
  and `d ≥ 1`, the exact quantitative rate `ε_k^(d)` of
  [Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005], proved
  via the intermediate bound `3 / (d (k - 1))` by splitting `∫₀¹ (R k - Q k d)` at the critical
  threshold `r_c = (k - 2) / (k - 1)` with exponential decay `exp (-(d (k - 1) / 2) (r_c - r))` on
  `[0, r_c)` and Bernoulli decay `((k - 1) (1 - r)) ^ d` on `[r_c, 1]`.

## Main results

* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_quadratic`: sharp inverse-square deficit for
  fixed `k ≥ 3`, including the limiting constant (independent strengthening).

* `Cslib.Complexity.PPSZ.qbar_two`: exact `k = 2` forcing integral `qbar 2 h = h / (h + 1)`.
* `Cslib.Complexity.PPSZ.pi_sq_div_six_mul_le_mu_div`: `π ^ 2 / (6 k) ≤ mu k / (k - 1)` for `k ≥ 2`.
* `Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps`:
  `mu k / (k - 1) - qbar k d ≤ 3 / ((d - 1) (k - 2) + 2)` for `k ≥ 3`, `d ≥ 1` (PPSZ Lemma 8).

## References

* [R. Paturi, P. Pudlák, M. E. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
* [R. Paturi, M. E. Saks, F. Zane, *Exponential Lower Bounds for Depth 3 Boolean
  Circuits*][PaturiSaksZane2000]
-/

public section

namespace Cslib.Complexity.PPSZ

open Finset Filter MeasureTheory Set

variable {k d : ℕ}

/-- **Asymptotic lower bound on `μ_k / (k - 1)`**
[Paturi, Pudlák, Saks, and Zane, Section 5, proof of Theorem 6 (p. 363)][PaturiPudlakSaksZane2005]:
`π ^ 2 / (6 k) ≤ mu k / (k - 1)` for all `k ≥ 2`. -/
theorem pi_sq_div_six_mul_le_mu_div (hk : 2 ≤ k) :
    Real.pi ^ 2 / (6 * k) ≤ mu k / ((k : ℝ) - 1) := by
  rw [mu_div_eq_tsum hk]
  have hk1 : (0 : ℝ) < k - 1 := by cast_linarith
  have hscaled : HasSum (fun j : ℕ => (1 : ℝ) / (k * ((j : ℝ) + 1) ^ 2))
      (Real.pi ^ 2 / (6 * k)) := by
    simpa [← div_eq_inv_mul, div_div, mul_comm (k : ℝ)] using
      ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (k : ℝ)⁻¹
  rw [← hscaled.tsum_eq]
  exact hscaled.summable.tsum_le_tsum (fun j => one_div_le_one_div_of_le (by positivity)
    (by cast_nlinarith)) (((summable_mu hk).div_const ((k : ℝ) - 1)).congr fun j => by
      field_simp [hk1.ne'])

/-- Elementary sum-of-powers inequality `m ^ 2 * a ^ (m - 1) ≤ (∑ j < m, a ^ j) ^ 2` for `a ≥ 0`. -/
private theorem sq_mul_pow_le_geom_sum_sq (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (m : ℝ) ^ 2 * a ^ (m - 1) ≤ (∑ j ∈ range m, a ^ j) ^ 2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun j => √a ^ j) (fun j => √a ^ (m - 1 - j))
  rw [sum_congr rfl fun j hj => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hj))],
    sum_const, card_range, nsmul_eq_mul] at hcs
  simpa only [mul_pow, pow_right_comm _ _ 2, Real.sq_sqrt ha,
    sum_range_reflect (fun j => a ^ j) m, ← sq] using hcs

/-- For `a ∈ [0, 1]` and `m ≥ 1`, `∑ j < m, (1 - a ^ j) ≤ (m - 1) (1 - a) ∑ j < m, a ^ j`. -/
private theorem sum_one_sub_pow_le (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ j ∈ range m, (1 - a ^ j) ≤ ((m - 1 : ℕ) : ℝ) * (1 - a) * ∑ j ∈ range m, a ^ j := by
  rw [← add_sum_erase _ _ (mem_range.mpr hm), pow_zero, sub_self, zero_add]
  refine (sum_le_card_nsmul _ _ ((1 - a) * ∑ i ∈ range m, a ^ i) fun j hj => ?_).trans_eq ?_
  · rw [← geom_sum_mul_neg a j, mul_comm]
    have : 0 ≤ 1 - a := by linarith
    gcongr
    exact (mem_range.mp (mem_of_mem_erase hj)).le
  · simp [card_erase_of_mem (mem_range.mpr hm), mul_assoc]

/-- Pointwise convergence bound on `[r_c, 1]`: `1 - Q k d r ≤ ((k - 1) (1 - r)) ^ d`. -/
private theorem one_sub_Q_le (hk : 3 ≤ k) {r : ℝ}
    (hr0 : ((k : ℝ) - 2) / ((k : ℝ) - 1) ≤ r) (hr1 : r ≤ 1) :
    ∀ d : ℕ, 1 - Q k d r ≤ (((k : ℝ) - 1) * (1 - r)) ^ d
  | 0 => by simp
  | d + 1 => by
    have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (by cast_linarith) (by cast_linarith)) hr0, hr1⟩
    have hq := Q_mem_Icc (k := k) (d := d) hr_mem
    have hbern := one_add_mul_le_pow (a := (r + (1 - r) * Q k d r) - 1)
      (by nlinarith [hr_mem.1, hr_mem.2, hq.1, hq.2]) (k - 1)
    rw [add_sub_cancel, ← Q_succ, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hbern
    rw [pow_succ']
    have : 0 ≤ ((k : ℝ) - 1) * (1 - r) := mul_nonneg (by cast_linarith) (sub_nonneg.mpr hr1)
    nlinarith [one_sub_Q_le hk hr0 hr1 d]

/-- Pointwise convergence bound on `[0, r_c)`:
`R k r - Q k d r ≤ exp (-(d (k - 1) / 2) (r_c - r))`. -/
private theorem R_sub_Q_le_exp (hk : 3 ≤ k) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < ((k : ℝ) - 2) / ((k : ℝ) - 1)) (d : ℕ) :
    R k r - Q k d r ≤
      Real.exp (-((d : ℝ) * ((k : ℝ) - 1) / 2 * (((k : ℝ) - 2) / ((k : ℝ) - 1) - r))) := by
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hmcast : (m : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr_mem : r ∈ Icc (0 : ℝ) 1 :=
    ⟨hr0, hr.le.trans ((div_le_one (by cast_linarith)).mpr (by cast_linarith))⟩
  have hR_lt : R k r < 1 := R_lt_one hk hr0 hr
  set a : ℝ := r + (1 - r) * R k r
  have ha_pow : a ^ m = R k r := R_eq hr_mem
  have ha0 : 0 ≤ a := (add_one_sub_mul_mem_Icc hr_mem (R_mem_Icc hr_mem)).1
  have ha1 : a < 1 := by_contra fun h => hR_lt.not_ge (ha_pow ▸ one_le_pow₀ (le_of_not_gt h))
  set A : ℝ := ∑ j ∈ range m, a ^ j
  have hA_pos : 0 < A := sum_pos' (fun _ _ => by positivity) ⟨0, mem_range.mpr hm1, by simp⟩
  have h1rA : (1 - r) * A = 1 := mul_left_cancel₀ (sub_ne_zero.mpr ha1.ne') <| by
    linear_combination (1 - r) * geom_sum_mul_neg a m - (1 - r) * ha_pow
  set lam : ℝ := m * a ^ (m - 1) * (1 - r)
  have hlam0 : 0 ≤ lam := mul_nonneg (by positivity) (sub_nonneg.mpr hr_mem.2)
  have hRQ (t : ℕ) : R k r - Q k t r ≤ lam ^ t := by
    induction t with
    | zero => simp [hR_lt.le]
    | succ t ih =>
      rw [Q_succ, pow_succ']
      set b : ℝ := r + (1 - r) * Q k t r
      have hb0 : 0 ≤ b := (add_one_sub_mul_mem_Icc hr_mem (Q_mem_Icc hr_mem)).1
      have hba : b ≤ a := by nlinarith [hr_mem.2, Q_le_R (k := k) hr_mem t]
      have hsum : ∑ j ∈ range m, a ^ j * b ^ (m - 1 - j) ≤ m * a ^ (m - 1) := by
        refine (sum_le_card_nsmul _ _ (a ^ (m - 1)) fun j hj => ?_).trans_eq (by simp)
        rw [show a ^ (m - 1) = a ^ j * a ^ (m - 1 - j) by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hj))]]
        gcongr
      have hdiff : (a - b) * (m * a ^ (m - 1)) = lam * (R k r - Q k t r) := by
        dsimp only [a, b, lam]
        ring
      nlinarith [geom_sum₂_mul a b m, ha_pow]
  have hlam_sq : lam ^ 2 ≤ a ^ (m - 1) := by
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hA_pos)
    have hlamA : lam * A = m * a ^ (m - 1) := by linear_combination m * a ^ (m - 1) * h1rA
    rw [← mul_pow, hlamA, mul_pow, sq (a ^ (m - 1)), ← mul_assoc, mul_comm (a ^ (m - 1))]
    have := sq_mul_pow_le_geom_sum_sq m ha0
    gcongr
  have hrc : (m : ℝ) * (1 - r) - 1 ≤ ((m - 1 : ℕ) : ℝ) * (1 - a) := by
    have h1 := sum_one_sub_pow_le m hm1 ha0 ha1.le
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    refine le_of_mul_le_mul_right ?_ hA_pos
    nlinarith
  refine (hRQ d).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [pow_right_comm lam d 2, show Real.exp _ ^ 2 = Real.exp (-((m : ℝ) * (1 - r) - 1)) ^ d by
    simp only [← Real.exp_natCast_mul, hmcast]
    congr 1
    field_simp [show (k : ℝ) - 1 ≠ 0 by cast_linarith]
    ring]
  gcongr
  exact hlam_sq.trans <| (show a = 1 - (1 - a) by ring) ▸
    Real.one_sub_pow_le_exp (by linarith) hrc

/-- **Sharper quantitative rate for `qbar k d` (`k ≥ 3`)** (original constant `3 / (d (k - 1))`,
strengthening [Paturi, Pudlák, Saks, and Zane, Lemma 8 (p. 351)][PaturiPudlakSaksZane2005]):
for all `k ≥ 3` and `d ≥ 1`, `mu k / (k - 1) - qbar k d ≤ 3 / (d (k - 1))`. -/
private theorem mu_div_sub_qbar_le_three_div_mul (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (d * ((k : ℝ) - 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  set rc : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hrc0 : 0 ≤ rc := div_nonneg (by cast_linarith) hm_pos.le
  have hrc1 : rc ≤ 1 := (div_le_one hm_pos).mpr (by cast_linarith)
  have hint_R := (continuousOn_R hk).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_Q := (continuous_Q k d).intervalIntegrable (μ := volume) 0 1
  have hrc_mem : rc ∈ Set.uIcc (0 : ℝ) 1 :=
    (Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ ⟨hrc0, hrc1⟩
  have hint_0rc := (hint_R.sub hint_Q).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hrc_mem)
  have hint_rc1 := (hint_R.sub hint_Q).mono_set (Set.uIcc_subset_uIcc hrc_mem Set.right_mem_uIcc)
  rw [← integral_R (by omega), qbar, ← intervalIntegral.integral_sub hint_R hint_Q,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0rc hint_rc1,
    show (3 : ℝ) / (d * ((k : ℝ) - 1)) = 2 / (d * ((k : ℝ) - 1)) + 1 / (d * ((k : ℝ) - 1)) by ring]
  gcongr
  · set c : ℝ := d * ((k : ℝ) - 1) / 2
    have hc_pos : 0 < c := by positivity
    refine (intervalIntegral.integral_mono_ae_restrict (g := fun r => Real.exp (c * r - c * rc))
      hrc0 hint_0rc (Continuous.intervalIntegrable (by fun_prop) 0 rc) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ rc} = 0)),
        ae_restrict_mem measurableSet_Icc] with r hrne hrI
      simpa only [show c * r - c * rc = -(c * (rc - r)) by ring] using
        R_sub_Q_le_exp hk hrI.1 (lt_of_le_of_ne hrI.2 hrne) d
    · rw [intervalIntegral.integral_comp_mul_sub (f := Real.exp) hc_pos.ne', integral_exp]
      simp only [sub_self, Real.exp_zero, smul_eq_mul]
      nlinarith [inv_pos.mpr hc_pos, Real.exp_pos (c * 0 - c * rc),
        inv_div (d * ((k : ℝ) - 1)) 2]
  · refine (intervalIntegral.integral_mono_on (g := fun r => (((k : ℝ) - 1) * (1 - r)) ^ d)
      hrc1 hint_rc1 (Continuous.intervalIntegrable (by fun_prop) rc 1) fun r hr =>
        (congrArg (· - Q k d r) (R_eq_one hk hr.1 hr.2)).trans_le
          (one_sub_Q_le hk hr.1 hr.2 d)).trans ?_
    simp_rw [mul_pow, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ d) 1, integral_pow]
    have h1rc : 1 - rc = ((k : ℝ) - 1)⁻¹ := by
      dsimp only [rc]
      field_simp [hm_pos.ne']
      ring
    rw [sub_self, zero_pow (Nat.succ_ne_zero d), sub_zero, h1rc, pow_succ', inv_pow]
    have : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    field_simp
    nlinarith

/-- **PPSZ forcing-rate bound (Lemma 8)**
[Paturi, Pudlák, Saks, and Zane, Section 3, Lemma 8 (p. 351) and Section 1 (p. 343)]
[PaturiPudlakSaksZane2005]: for all `k ≥ 3` and `d ≥ 1`,
`mu k / (k - 1) - qbar k d ≤ ε_k^(d)` where `ε_k^(d) = 3 / ((d - 1) (k - 2) + 2)`. -/
theorem mu_div_sub_qbar_le_eps (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d ≤ 3 / (((d : ℝ) - 1) * ((k : ℝ) - 2) + 2) := by
  refine (mu_div_sub_qbar_le_three_div_mul hk hd).trans ?_
  gcongr
  · cast_nlinarith
  · cast_nlinarith

/-- At `k = 2`, the PPSZ depth recursion has closed form `Q 2 d r = 1 - (1 - r) ^ d`. -/
private theorem Q_two : ∀ d r, Q 2 d r = 1 - (1 - r) ^ d
  | 0, _ => by simp
  | d + 1, r => by
    rw [Q_succ, Q_two d r]
    ring

/-- **Closed-form `k = 2` PPSZ forcing integral** [PaturiSaksZane2000]:
`qbar 2 h = h / (h + 1)` for every `h : ℕ`. -/
theorem qbar_two (h : ℕ) : qbar 2 h = (h : ℝ) / ((h : ℝ) + 1) := by
  rw [qbar, intervalIntegral.integral_congr fun r _ => Q_two h r,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ h) 1, integral_pow]
  simp only [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero h)]
  field_simp
  ring

/-! ## The sharp inverse-square forcing rate

For `b = k - 1` use the mean parameter `a = b * (1 - r)`. Subtract the iterate from its
least fixed point. The error equals the fixed point times a binomial survival probability,
evaluated at the slope of the recursion at that point. On both sides of `a = 1`, the integral
is controlled by the same geometric-sum kernel `Z`. Substituting `t = x ^ d` identifies its
scaled integral exactly with the PPSZ constant `mu (d + 1)`, now indexed by depth instead of
clause width. This yields the strict finite bound and the limit by comparison with `π² / 6`.
-/

noncomputable section

namespace ForcingRate

open Topology intervalIntegral

/-! ### The survival map and its sharp quadratic coefficient -/

section

private def G (d : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range d, x ^ j
private def Z (d : ℕ) (x : ℝ) : ℝ := x ^ (d - 1) / G d x
private def c (b : ℕ) := ((b : ℝ) - 1) / (2 * b)
private def F (b : ℕ) (x : ℝ) := 1 - (1 - x / b) ^ b
private def surv (b : ℕ) (x : ℝ) : ℕ → ℝ
 | 0 => 1
 | j + 1 => F b (x * surv b x j)

variable {b d : ℕ} {x y : ℝ}

private theorem G_chord (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    2 * G b y ≤ (b : ℝ) * (1 + y ^ (b - 1)) := by
  have step : ∀ i ∈ range b, y ^ i + y ^ (b - 1 - i) ≤ 1 + y ^ (b - 1) := by
    intro i hi
    have h := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1 (n := i)))
      (sub_nonneg.mpr (pow_le_one₀ h0 h1 (n := b - 1 - i)))
    have e : y ^ i * y ^ (b - 1 - i) = y ^ (b - 1) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hi))]
    nlinarith
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_range_reflect (fun i => y ^ i) b] at h
  simpa [G, sum_const, nsmul_eq_mul, two_mul, mul_add] using h

private theorem c_bounds (hb : 2 ≤ b) : 1 / 4 ≤ c b ∧ c b ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h' : (0 : ℝ) < b := by linarith
  unfold c
  constructor <;> field_simp <;> linarith

private theorem F_bounds (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x * (1 - c b * x) ≤ F b x ∧ F b x * (1 + c b * x) ≤ x := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0 : ℝ) < b := by linarith
  let t := 1 - x / b
  have t0 : 0 ≤ t := sub_nonneg.mpr ((div_le_one bp).mpr (by linarith))
  have t1 : t ≤ 1 := sub_le_self _ (by positivity)
  have ef : F b x = 1 - t ^ b := rfl
  have g : G b t * (x / b) = F b x := by
    simpa [G, t, F] using geom_sum_mul_neg t b
  have ew : (↑(b - 1) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · have h : ∀ i ∈ range b, 1 - (i : ℝ) * (x / b) ≤ t ^ i := by
      intro i _
      simpa only [t, sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -(x / b)) (by dsimp [t] at t0; linarith) i
    have a := sum_le_sum h
    have r : ∑ i ∈ range b, (i : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
      have v := Finset.sum_range_id_mul_two b
      have w : (∑ i ∈ range b, (i : ℝ)) * 2 = (b : ℝ) * ((b : ℝ) - 1) := by
        rw [← ew, ← Nat.cast_sum]; exact_mod_cast v
      linarith
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_mul, r] at a
    rw [← g]
    calc
      _ = ((b : ℝ) - b * ((b : ℝ) - 1) / 2 * (x / b)) * (x / b) := by unfold c; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)
  · have hch := G_chord (b := b) t0 t1
    have ht : t ^ (b - 1) * t = t ^ b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hx' : (b : ℝ) * t ^ (b - 1) * (1 - t) ≤ F b x := by
      rw [← g, show x / (b : ℝ) = 1 - t by dsimp [t]; ring]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      simpa [G] using (sum_le_sum (s := range b) (f := fun _ => t ^ (b - 1))
        (g := fun i => t ^ i) fun i hi => pow_le_pow_of_le_one t0 t1
          (Nat.le_sub_one_of_lt (mem_range.mp hi)))
    have h : 2 * G b t ≤ 2 * (b : ℝ) - ((b : ℝ) - 1) * F b x := by
      rw [ef] at *
      nlinarith [congrArg (fun z => (b : ℝ) * z) ht]
    have v := mul_le_mul_of_nonneg_right h (show 0 ≤ x / (b : ℝ) by positivity)
    rw [mul_assoc, g] at v
    unfold c
    field_simp at v ⊢
    nlinarith

end

/-! ### Reciprocal iteration with a finite initial segment -/

section

variable {b d : ℕ} {x y : ℝ}

private theorem cp (hb : 2 ≤ b) : 0 < c b := by linarith [(c_bounds hb).1]

private theorem F_mem (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ F b x ∧ F b x ≤ 1 := by
  have hp : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hy := (div_le_one (show (0 : ℝ)<b by linarith)).mpr (h1.trans hp)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (sub_le_self _ (by positivity))),
    sub_le_self _ (pow_nonneg (by linarith) _)⟩

private theorem surv_mem (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) (d : ℕ) :
    0 ≤ surv b x d ∧ surv b x d ≤ 1 := by
  induction d with
  | zero => simp [surv]
  | succ d ih => exact F_mem hb (mul_nonneg h0 ih.1) ((mul_le_of_le_one_left ih.1 h1).trans ih.2)

private theorem surv_mono (hb : 2 ≤ b) (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) (d : ℕ) :
    surv b x d ≤ surv b y d := by
  induction d with
  | zero => simp [surv]
  | succ d ih =>
    have X := surv_mem hb h0 (h.trans h1) d
    have Y := surv_mem hb (h0.trans h) h1 d
    simp only [surv, F]
    have hp : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    apply sub_le_sub_left
    apply pow_le_pow_left₀
    · apply sub_nonneg.mpr
      exact (div_le_one (by linarith)).mpr (((mul_le_of_le_one_left Y.1 h1).trans Y.2).trans hp)
    · gcongr <;> linarith [X.1]

private theorem surv_upper (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) (d : ℕ) :
    surv b x d * (1 + c b * x * G d x) ≤ x ^ d := by
  induction d with
  | zero => simp [G, surv]
  | succ d ih =>
    have X := surv_mem hb h0 h1 d
    have j := (F_bounds hb (mul_nonneg h0 X.1) ((mul_le_of_le_one_left X.1 h1).trans X.2)).2
    have i := mul_le_mul_of_nonneg_right j
      (show 0 ≤ 1 + c b * x * G d x by have := cp hb; unfold G; positivity)
    have k := mul_le_mul_of_nonneg_left ih h0
    rw [show G (d + 1) x = G d x + x ^ d from sum_range_succ .., pow_succ']
    -- The induction needs the stronger lower bound on x ^ d on the right via cancellation.
    rw [surv]
    have hnext := surv_mem hb h0 h1 (d + 1)
    have u := mul_le_mul_of_nonneg_right
      (show 0 ≤ x * x ^ d - x * surv b x d * (1 + c b * x * G d x) by linarith)
      (show 0 ≤ 1 - c b * F b (x * surv b x d) from sub_nonneg.mpr
        ((mul_le_of_le_one_left hnext.1 (by linarith [(c_bounds hb).2] : c b ≤ 1)).trans hnext.2))
    linarith only [i, u]

private theorem cs_le (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hd : 1 ≤ d) :
    c b * surv b x d ≤ Z d x := by
  rcases h0.eq_or_lt with rfl | hx
  · cases d with
    | zero => omega
    | succ d =>
      have gg := geom_sum_pos h0 (Nat.succ_ne_zero d)
      simp only [surv, zero_mul, F, zero_div, sub_zero, one_pow, sub_self, mul_zero, Z]
      exact div_nonneg (by positivity) gg.le
  apply le_of_mul_le_mul_left _ hx
  have hdG : 0 < G d x := geom_sum_pos h0 (Nat.ne_of_gt hd)
  rw [Z, ← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel hd, le_div_iff₀ hdG]
  linarith only [surv_upper hb h0 h1 d, (surv_mem hb h0 h1 d).1]

private theorem survival_time (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) (d : ℕ) :
    surv b x d * (1 + c b * d) ≤ 1 := by
  have j := surv_upper hb (show (0 : ℝ) ≤ 1 by norm_num) le_rfl d
  simp only [G, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at j
  exact (mul_le_mul_of_nonneg_right (surv_mono hb h0 h1 le_rfl d)
    (show 0 ≤ 1 + c b * d by have := cp hb; positivity)).trans j

private def coeff (b M : ℕ) : ℝ := c b + 1 / ((M : ℝ) + 1)
private theorem coeff_bounds (hb : 2 ≤ b) {M : ℕ} (hm : 1 ≤ M) :
    0 < coeff b M ∧ coeff b M ≤ 1 := by
  have := cp hb
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have l : 1 / ((M : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  unfold coeff
  exact ⟨by positivity, by linarith [(c_bounds hb).2]⟩

private theorem inverse_step {a u : ℝ} (hb : 2 ≤ b) (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (ha : 0 ≤ a) (h : c b + a * (c b * u) ≤ a) : u ≤ F b u * (1 + a * u) := by
  have hl := mul_le_mul_of_nonneg_right (F_bounds hb h0 h1).1 (show 0 ≤ 1 + a * u by positivity)
  linarith only [hl, mul_le_mul_of_nonneg_right h (sq_nonneg u)]

private theorem transfer {s A p u a : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) (hp0 : 0 ≤ p)
    (hp : p ≤ u * A) (h : u ≤ s * (1 + a * u)) : p ≤ s * (A + a * p) := by
  by_cases hx : 1 ≤ s * a
  · linarith only [mul_le_mul_of_nonneg_right hx hp0, mul_nonneg hs hA]
  · linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (le_of_not_ge hx)),
      mul_le_mul_of_nonneg_right h hA]

private theorem surv_lower (hb : 2 ≤ b) (h0 : 0 ≤ x) (h1 : x ≤ 1) {M : ℕ} (hm : 1 ≤ M) (d : ℕ) :
    x ^ d ≤ surv b x d * (1 + (min d M:ℕ) + coeff b M * x * G d x) := by
  have ha := coeff_bounds hb hm
  induction d with
  | zero => simp [G, surv]
  | succ d ih =>
    let u := x * surv b x d
    have s := surv_mem hb h0 h1 d
    have u0 : 0 ≤ u := mul_nonneg h0 s.1
    have u1 : u ≤ 1 := (mul_le_of_le_one_left s.1 h1).trans s.2
    have sd := (surv_mem hb h0 h1 (d + 1)).1
    let A := 1 + ((min d M:ℕ) : ℝ) + coeff b M * x * G d x
    have A0 : 0 ≤ A := by have := ha.1; unfold A G; positivity
    have hx : x ^ (d + 1) ≤ u * A := by
      rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih h0).trans_eq (mul_assoc ..).symm
    rw [show G (d + 1) x = G d x + x ^ d from sum_range_succ ..]
    by_cases he : d < M
    · have j := inverse_step (a := 1) hb u0 u1 zero_le_one (by
        nlinarith [(c_bounds hb).2, cp hb])
      have w := transfer (p := x ^ (d + 1)) sd A0 (by positivity) hx j
      dsimp only [A] at w
      rw [min_eq_left he.le] at w
      rw [min_eq_left he, Nat.cast_succ]
      refine w.trans (mul_le_mul_of_nonneg_left ?_ sd)
      have hh := ha.1
      linarith [pow_le_one₀ h0 h1 (n := d + 1), show 0 ≤ coeff b M * x * x ^ d by positivity]
    · have ht : c b * u ≤ 1 / ((M : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hM : (M : ℝ) ≤ d := by exact_mod_cast (le_of_not_gt he)
        have huu : u ≤ surv b x d := mul_le_of_le_one_left s.1 h1
        calc
          _ ≤ surv b x d * (1 + c b * d) := by
            have j : c b * ((M : ℝ) + 1) ≤ 1 + c b * d := by nlinarith [(c_bounds hb).2, cp hb]
            linarith only [mul_le_mul_of_nonneg_right j s.1,
              mul_le_mul_of_nonneg_right huu
                (show 0 ≤ c b * ((M : ℝ) + 1) by have := cp hb; positivity)]
          _ ≤ _ := survival_time hb h0 h1 d
      have j := inverse_step (a := coeff b M) hb u0 u1 ha.1.le (by
        have h := mul_le_of_le_one_left (mul_nonneg (cp hb).le u0) ha.2
        exact add_le_add_right (h.trans ht) _)
      have w := transfer (p := x ^ (d + 1)) sd A0 (by positivity) hx j
      dsimp only [A] at w
      rw [min_eq_right (le_of_not_gt he)] at w
      rw [min_eq_right (by omega : M ≤ d + 1)]
      rw [pow_succ'] at w ⊢
      exact w.trans_eq (by ring)

end

/-! ### The kernel integral is a PPSZ constant at width `d + 1` -/

section

variable {d : ℕ} {x : ℝ}

private def J (d : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, Z d x
private def ζ₂ : ℝ := Real.pi ^ 2 / 6

private theorem Z_nonneg (hd : 1 ≤ d) (hx : 0 ≤ x) : 0 ≤ Z d x :=
  div_nonneg (pow_nonneg hx _) (geom_sum_pos hx (Nat.ne_of_gt hd)).le

private theorem Z_cont (hd : 1 ≤ d) : ContinuousOn (Z d) (Icc 0 1) :=
  (continuousOn_id.pow (d - 1)).div (g := G d) (by unfold G; fun_prop) fun _ hx =>
    (geom_sum_pos hx.1 (Nat.ne_of_gt hd)).ne'

private theorem Z_int (hd : 1 ≤ d) : IntervalIntegrable (Z d) volume 0 1 :=
  (show ContinuousOn (Z d) (Set.uIcc 0 1) by
    rw [Set.uIcc_of_le zero_le_one]
    exact Z_cont hd).intervalIntegrable

/-- Substitution `t = x ^ d` in the inverse fixed-point integral for width `d + 1`.
The geometric-sum identity cancels `1 - x ^ d` in the interior. -/
private theorem J_scaled_eq_mu (hd : 1 ≤ d) : (d : ℝ) ^ 2 * J d = mu (d + 1) := by
  have hd0 : d ≠ 0 := by omega
  have h := integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun x : ℝ => x ^ d) (f' := fun x => (d : ℝ) * x ^ (d - 1))
    (g := fun t => 1 - S (d + 1) t) (by fun_prop) (fun x _ => hasDerivAt_pow d x)
    (fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by simpa using hx.1.le) _))
  rw [zero_pow hd0, one_pow, integral_one_sub_S (by omega), Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right] at h
  rw [sq, mul_assoc, mul_comm (d : ℝ) (_ * _), ← eq_div_iff (by positivity : (d : ℝ) ≠ 0), ← h]
  rw [J, ← intervalIntegral.integral_const_mul]
  apply integral_congr_uIoo
  rw [Set.uIoo_of_lt zero_lt_one]
  intro x hx
  have hg : 0 < G d x := geom_sum_pos hx.1.le (Nat.ne_of_gt hd)
  have hp : 0 < 1 - x ^ d := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hd0)
  simp only [Z, Function.comp_apply, S, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    one_div, Real.pow_rpow_inv_natCast hx.1.le hd0]
  have e : G d x * (1 - x) = 1 - x ^ d := geom_sum_mul_neg ..
  field_simp
  linear_combination -x ^ (d - 1) * e

private theorem J_bounds (hd : 1 ≤ d) :
    (d : ℝ) / (d + 1) * ζ₂ ≤ d ^ 2 * J d ∧ (d : ℝ) ^ 2 * J d < ζ₂ := by
  rw [J_scaled_eq_mu hd]
  have hk : 2 ≤ d + 1 := by omega
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  constructor
  · have h := pi_sq_div_six_mul_le_mu_div hk
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, le_div_iff₀ hd'] at h
    unfold ζ₂
    convert h using 1
    field_simp
  · have hz : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) ζ₂ := by
      simpa [ζ₂] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    rw [← hz.tsum_eq]
    have cmp (j : ℕ) : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1 / ((↑(d + 1 : ℕ) : ℝ) - 1))) <
        1 / ((j : ℝ) + 1) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sq]
      exact one_div_lt_one_div_of_lt (by positivity)
        (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) (by positivity))
    exact (summable_mu hk).tsum_lt_tsum (fun j => (cmp j).le) (cmp 0) hz.summable

private theorem J_lim : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * J d) atTop (𝓝 ζ₂) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const ζ₂
  rw [one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun _ hd => (J_bounds hd).1)
    ((eventually_ge_atTop 1).mono fun _ hd => (J_bounds hd).2.le)

private theorem J_next_lim : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * J (d + 1)) atTop (𝓝 ζ₂) := by
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2).mul
    (J_lim.comp (tendsto_add_atTop_nat 1))
  simp only [one_pow, one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  field_simp

end

/-! ### An integrable lower bound via consecutive kernels -/

section

variable {b d M : ℕ} {x ρ : ℝ}

private def corr (b M d : ℕ) (x : ℝ) :=
  Z (d + 1) x - ((M : ℝ) + 5) / c b * (Z d x - Z (d + 1) x)

private theorem gap (hd : 1 ≤ d) (hx : 0 ≤ x) :
    Z d x - Z (d + 1) x = Z d x / G (d + 1) x := by
  have h : 0 < G d x := geom_sum_pos hx (Nat.ne_of_gt hd)
  have h' : 0 < G (d + 1) x := geom_sum_pos hx (Nat.succ_ne_zero d)
  have hpow : x ^ d = x * x ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  simp only [Z, Nat.add_sub_cancel]
  field_simp
  simp only [G, geom_sum_succ, hpow]
  ring

private theorem corr_le (hb : 2 ≤ b) (hm : 1 ≤ M) (hd : 1 ≤ d)
    (hx : x ∈ Icc (0 : ℝ) 1) (hr : 1 - ρ ≤ 4 * (1 - x)) :
    corr b M d x ≤ coeff b M * (ρ * surv b x d) := by
  have h : 0 < G (d + 1) x := geom_sum_pos hx.1 (Nat.succ_ne_zero d)
  have s := (surv_mem hb hx.1 hx.2 d).1
  have hc := coeff_bounds hb hm
  have e : (1 - x) * G (d + 1) x ≤ 1 := by
    rw [mul_comm, show G (d + 1) x * (1 - x) = 1 - x ^ (d + 1) from geom_sum_mul_neg ..]
    exact sub_le_self _ (pow_nonneg hx.1 _)
  have w : (coeff b M * (1 - ρ)) * G (d + 1) x ≤ 4 := by
    have f := mul_le_mul_of_nonneg_left hr hc.1.le
    have j := mul_le_of_le_one_left (show 0 ≤ 4 * (1 - x) by linarith [hx.2]) hc.2
    linarith only [mul_le_mul_of_nonneg_right (f.trans j) h.le, e]
  have t : (1 : ℝ) + (min d M:ℕ) + coeff b M * x * G d x ≤
      coeff b M * ρ * G (d + 1) x + ((M : ℝ) + 5) := by
    have f : ((min d M:ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right d M
    simp only [G, geom_sum_succ] at w ⊢
    linarith only [f, w, hc.1]
  have u := (surv_lower hb hx.1 hx.2 hm d).trans (mul_le_mul_of_nonneg_left t s)
  have v : ((M : ℝ) + 5) * surv b x d ≤ ((M : ℝ) + 5) / c b * Z d x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (cp hb)]
    linarith only [mul_le_mul_of_nonneg_left (cs_le hb hx.1 hx.2 hd)
      (show 0 ≤ (M : ℝ) + 5 by positivity)]
  rw [corr, gap hd hx.1, sub_le_iff_le_add, ← mul_div_assoc]
  unfold Z at *
  rw [Nat.add_sub_cancel, add_div' _ _ _ h.ne', div_le_div_iff_of_pos_right h]
  linarith only [u, v]

end

/-! ### The fixed point on both sides of the critical value -/

section

variable {b d : ℕ} {a : ℝ}
private def err (b d : ℕ) (a : ℝ) := R (b + 1) (1 - a / b) - Q (b + 1) d (1 - a / b)
private theorem r_mem (hb : 2 ≤ b) (ha : a ∈ Icc (0 : ℝ) b) :
    1 - a / b ∈ Icc (0 : ℝ) 1 := by
  have hp : (0 : ℝ) < b := by cast_linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr ha.2), sub_le_self _ (div_nonneg ha.1 hp.le)⟩

private theorem err_exact (hb : 2 ≤ b) (ha : a ∈ Icc (0 : ℝ) b) (d : ℕ) :
    let r := 1 - a / b
    let y := r + (1 - r) * R (b + 1) r
    err b d a = R (b + 1) r * surv b (a * y ^ (b - 1)) d := by
  let r := 1 - a / b
  let y := r + (1 - r) * R (b + 1) r
  have hpow : y ^ b = R (b + 1) r := R_eq (r_mem hb ha)
  have hyb : y * y ^ (b - 1) = R (b + 1) r := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b), hpow]
  change R (b + 1) r - Q (b + 1) d r = R (b + 1) r * surv b (a * y ^ (b - 1)) d
  induction d with
  | zero => simp [surv]
  | succ d ih =>
    have hy : y * (1 - a * y ^ (b - 1) * surv b (a * y ^ (b - 1)) d / b) =
        r + (1 - r) * Q (b + 1) d r := by
      calc
        _ = y - (1 - r) * (y * y ^ (b - 1) * surv b (a * y ^ (b - 1)) d) := by dsimp [r]; ring
        _ = _ := by rw [hyb, ← ih]; dsimp [y]; ring
    rw [Q_succ, ← hy, Nat.add_sub_cancel, mul_pow, hpow, surv, F]
    ring

private theorem err_small (hb : 2 ≤ b) (ha : a ∈ Icc (0 : ℝ) 1) (d : ℕ) :
    err b d a = surv b a d := by
  have hp : (0 : ℝ) < b := by cast_linarith
  have haa : a ∈ Icc (0 : ℝ) b := ⟨ha.1, by linarith [ha.2, show (2 : ℝ) ≤ b by exact_mod_cast hb]⟩
  have hr : R (b + 1) (1 - a / b) = 1 := by
    apply R_eq_one (by omega) _ (r_mem hb haa).2
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    linarith [ha.2]
  rw [err_exact hb haa]; simp [hr]

private theorem slope (hb : 2 ≤ b) (ha : a ∈ Icc (1 : ℝ) b) (d : ℕ) :
    ∃ z ρ : ℝ, err b d a = ρ * surv b z d ∧ 0 ≤ z ∧ 2 - a ≤ z ∧ z ≤ 1 / a ∧
      0 ≤ ρ ∧ 1 - ρ ≤ 4 * (a - 1) ∧ ρ ≤ 1 / a ^ 2 := by
  have hp : (0 : ℝ) < b := by cast_linarith
  have ap : 0 < a := by linarith [ha.1]
  have haa : a ∈ Icc (0 : ℝ) b := ⟨ap.le, ha.2⟩
  rcases ha.1.eq_or_lt with he|hh
  · subst a
    exact ⟨1, 1, by simpa using err_small hb ⟨zero_le_one, le_rfl⟩ d, by norm_num⟩
  let r := 1 - a / b
  let y := r + (1 - r) * R (b + 1) r
  have hr : r ∈ Icc (0 : ℝ) 1 := r_mem hb haa
  have hu : R (b + 1) r < 1 := by
    apply R_lt_one (by omega) hr.1
    push_cast
    rw [add_sub_cancel_right]
    dsimp [r]
    field_simp
    linarith
  have hy : 0 ≤ y := add_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr hr.2) (R_nonneg hr))
  have hy' : y < 1 := by
    have hh' : r < 1 := sub_lt_self _ (div_pos ap hp)
    dsimp [y]; nlinarith
  have hpow : y ^ b = R (b + 1) r := R_eq hr
  have hg : a * G b y = b := by
    apply mul_right_cancel₀ (sub_pos.mpr hy').ne'
    rw [mul_assoc, show G b y * (1 - y) = 1 - y ^ b from geom_sum_mul_neg .., hpow]
    dsimp [y, r]; field_simp; ring
  have hlo : 2 - a ≤ a * y ^ (b - 1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [congrArg (fun t : ℝ => 2 * t) hg,
      mul_le_mul_of_nonneg_left (G_chord (b := b) hy hy'.le) ap.le]
  have hhi : a ^ 2 * y ^ (b - 1) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    have ht : (b : ℝ) ^ 2 * y ^ (b - 1) ≤ G b y ^2 := sq_mul_pow_le_geom_sum_sq _ hy
    have hj := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
    rw [← mul_pow, hg] at hj
    linarith only [hj]
  refine ⟨a * y ^ (b - 1), R (b + 1) r, err_exact hb haa d, by positivity, hlo,
    (le_div_iff₀ ap).mpr (by linarith), R_nonneg hr, ?_, ?_⟩
  · have he : 3 - 2 * a ≤ y ^ (b - 1) := le_of_mul_le_mul_left (by nlinarith [sq_nonneg (a - 1)]) ap
    have hz : (y ^ (b - 1)) ^ 2 ≤ R (b + 1) r := by
      rw [← hpow, ← pow_mul]
      exact pow_le_pow_of_le_one hy hy'.le (by omega)
    nlinarith [sq_nonneg (y ^ (b - 1) - 1)]
  · rw [← hpow, le_div_iff₀ (sq_pos_of_pos ap), mul_comm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hy hy'.le (Nat.sub_le b 1)) (sq_nonneg a)).trans hhi

end

/-! ### Integrated comparison bounds -/

section

variable {b d M : ℕ}

private def D (b d : ℕ) := ∫ a in (0 : ℝ)..b, err b d a

private theorem D_eq (hb : 2 ≤ b) (d : ℕ) :
    D b d = b * (mu (b + 1) / ((↑(b + 1:ℕ) : ℝ) - 1) - qbar (b + 1) d) := by
  have hp : (0 : ℝ) < b := by cast_linarith
  let f := fun r => R (b + 1) r - Q (b + 1) d r
  have hR : IntervalIntegrable (R (b + 1)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_R (by omega)
  change (∫ a in (0 : ℝ)..b, (fun x => f (1 - x)) (a / b)) = _
  rw [integral_comp_div (fun x => f (1 - x)) hp.ne', zero_div, div_self hp.ne',
    integral_comp_sub_left f, sub_self, sub_zero, smul_eq_mul]
  dsimp [f]
  rw [integral_sub hR ((continuous_Q _ _).intervalIntegrable ..), integral_R (by omega), qbar]

private theorem err_int (hb : 2 ≤ b) (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    IntervalIntegrable (err b d) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  exact ((continuousOn_R (k := b + 1) (by omega)).sub (continuous_Q (b + 1) d).continuousOn).comp
    (f := fun a : ℝ => 1 - a / b) (by fun_prop)
    (fun a (h : a ∈ Icc x y) => r_mem hb ⟨hx.trans h.1, h.2.trans hy⟩)

private theorem D_le (hb : 2 ≤ b) (hd : 1 ≤ d) :
    c b * D b d ≤ 2 * J d := by
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1 : ℝ) ≤ b := by linarith
  have hsmall := err_int hb d le_rfl zero_le_one h1
  have hbig := err_int hb d zero_le_one h1 le_rfl
  have hleft : (∫ a in (0 : ℝ)..1, c b * err b d a) ≤ J d := by
    unfold J
    apply integral_mono_on zero_le_one (hsmall.const_mul _) (Z_int hd)
    intro a ha
    rw [err_small hb ha]
    exact cs_le hb ha.1 ha.2 hd
  have hp {a : ℝ} (h : a ∈ Set.uIcc (1 : ℝ) b) : 0 < a := by
    rw [Set.uIcc_of_le h1] at h; linarith [h.1]
  have hc : ContinuousOn (fun a : ℝ => a⁻¹) (Set.uIcc (1 : ℝ) b) :=
    continuousOn_id.inv₀ fun _ ha => (hp ha).ne'
  have hc' : ContinuousOn (fun a : ℝ => (a ^ 2)⁻¹) (Set.uIcc (1 : ℝ) b) :=
    (continuousOn_id.pow 2).inv₀ fun _ ha => (sq_pos_of_pos (hp ha)).ne'
  have hz : ContinuousOn (Z d) ((fun a : ℝ => a⁻¹) '' Set.uIcc (1 : ℝ) b) := by
    apply (Z_cont hd).mono
    rintro _ ⟨a, ha, rfl⟩
    have h := hp ha
    rw [Set.uIcc_of_le h1] at ha
    exact ⟨(inv_pos.mpr h).le, inv_le_one_of_one_le₀ ha.1⟩
  have hright : (∫ a in (1 : ℝ)..b, c b * err b d a) ≤ J d := by
    calc
      _ ≤ ∫ a in (1 : ℝ)..b, Z d a⁻¹ * (a ^ 2)⁻¹ := by
        apply integral_mono_on h1 (hbig.const_mul _)
          (((hz.comp hc (mapsTo_image _ _)).mul hc').intervalIntegrable)
        intro a ha
        obtain ⟨z, ρ, e, hz0, _, hzu, hr0, _, hru⟩ := slope hb ha d
        have hp' : 0 < a := by linarith [ha.1]
        rw [one_div] at hzu hru
        have hv := inv_le_one_of_one_le₀ ha.1
        have hm := surv_mono hb hz0 hzu hv d
        rw [e, mul_left_comm, mul_comm ρ]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left hm (cp hb).le).trans
          (cs_le hb (inv_pos.mpr hp').le hv hd)) hru hr0 (Z_nonneg hd (inv_pos.mpr hp').le)
      _ = ∫ x in (b : ℝ)⁻¹..1, Z d x := by
        have j := integral_comp_mul_deriv' (a := (1 : ℝ)) (b := (b : ℝ)) (f := fun x => x⁻¹)
          (f' := fun x => -(x ^ 2)⁻¹) (g := Z d) (fun _ ha => hasDerivAt_inv (hp ha).ne') hc'.neg hz
        simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, inv_one] at j
        rw [integral_symm (b := (b : ℝ)⁻¹) (a := 1), ← j, neg_neg]
      _ ≤ _ := by
        unfold J
        apply integral_mono_interval (by positivity) (inv_le_one_of_one_le₀ h1) le_rfl _ (Z_int hd)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha using
          Z_nonneg hd ha.1.le
  rw [intervalIntegral.integral_const_mul] at hleft hright
  rw [D, ← integral_add_adjacent_intervals hsmall hbig]
  linarith only [hleft, hright]

private def lower (b M d : ℕ) := J (d + 1) - ((M : ℝ) + 5) / c b * (J d - J (d + 1))

private theorem le_D (hb : 2 ≤ b) (hd : 1 ≤ d) (hm : 1 ≤ M) :
    2 * lower b M d ≤ coeff b M * D b d := by
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (1 : ℝ) ≤ b := by linarith
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hsmall := err_int hb d le_rfl zero_le_one h1
  have hbig := err_int hb d zero_le_one h12 h2
  have hc := Z_int (Nat.succ_pos d)
  have hi : IntervalIntegrable (corr b M d) volume 0 1 :=
    hc.sub (((Z_int hd).sub hc).const_mul _)
  have he : (∫ a in (0 : ℝ)..1, corr b M d a) = lower b M d := by
    unfold corr lower J
    rw [integral_sub hc (((Z_int hd).sub hc).const_mul _), intervalIntegral.integral_const_mul,
      integral_sub (Z_int hd) hc]
  have left : lower b M d ≤ ∫ a in (0 : ℝ)..1, coeff b M * err b d a := by
    rw [← he]
    apply integral_mono_on zero_le_one hi (hsmall.const_mul _)
    intro a ha
    rw [err_small hb ha]
    simpa using corr_le hb hm hd ha (ρ := 1) (by linarith [ha.2])
  have right : lower b M d ≤ ∫ a in (1 : ℝ)..2, coeff b M * err b d a := by
    have hs : IntervalIntegrable (fun a => corr b M d (2 - a)) volume 1 2 := by
      convert (hi.comp_sub_left 2).symm using 1 <;> norm_num
    have he' : (∫ a in (1 : ℝ)..2, corr b M d (2 - a)) = lower b M d := by
      rw [integral_comp_sub_left, sub_self, show (2 : ℝ) - 1 = 1 by norm_num, he]
    rw [← he']
    apply integral_mono_on h12 hs (hbig.const_mul _)
    intro a ha
    obtain ⟨z, ρ, e, _, hlo, hup, hr, hr', _⟩ := slope hb ⟨ha.1, ha.2.trans h2⟩ d
    have hx : 2 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [e]
    exact (corr_le hb hm hd hx (ρ := ρ) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (surv_mono hb hx.1 hlo
        (hup.trans ((one_div_le_one_div_of_le zero_lt_one ha.1).trans_eq (by norm_num))) d) hr)
        (coeff_bounds hb hm).1.le)
  have sub : (∫ a in (0 : ℝ)..2, err b d a) ≤ D b d := by
    apply integral_mono_interval le_rfl (by norm_num) h2 _
      (err_int hb d le_rfl (by linarith) le_rfl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha using
      sub_nonneg.mpr (Q_le_R (r_mem hb ⟨ha.1.le, ha.2⟩) d)
  rw [← integral_add_adjacent_intervals hsmall hbig] at sub
  rw [intervalIntegral.integral_const_mul] at left right
  linarith only [left, right, mul_le_mul_of_nonneg_left sub (coeff_bounds hb hm).1.le]

end

/-! ### Sharpness of the quadratic constant -/

section

variable {b k d : ℕ}

private theorem D_finite (hb : 2 ≤ b) (hd : 1 ≤ d) :
    (d : ℝ) ^ 2 * D b d ≤ 2 * ζ₂ / c b := by
  apply (le_div_iff₀ (cp hb)).mpr
  linarith only [mul_le_mul_of_nonneg_left (D_le hb hd) (sq_nonneg (d : ℝ)), (J_bounds hd).2]

private theorem D_rate (hb : 2 ≤ b) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * D b d) atTop (𝓝 (2 * ζ₂ / c b)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : Tendsto (coeff b) atTop (𝓝 (c b)) := by
      unfold coeff; simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (c b)
    have hu := (tendsto_const_nhds (x := 2 * ζ₂)).div hc (cp hb).ne'
    obtain ⟨M, hM, ham⟩ := ((eventually_ge_atTop 1).and (hu.eventually (lt_mem_nhds ha))).exists
    have L : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * lower b M d) atTop (𝓝 ζ₂) := by
      have h := J_next_lim.sub ((J_lim.sub J_next_lim).const_mul (((M : ℝ) + 5) / c b))
      rw [sub_self, mul_zero, sub_zero] at h
      exact h.congr' (Eventually.of_forall fun d => by unfold lower; ring)
    have H := (L.const_mul 2).div_const (coeff b M)
    filter_upwards [eventually_ge_atTop 1, H.eventually (lt_mem_nhds ham)] with d hd h
    refine h.trans_le ?_
    apply (div_le_iff₀ (coeff_bounds hb hM).1).mpr
    linarith only [mul_le_mul_of_nonneg_left (le_D hb hd hM) (sq_nonneg (d : ℝ))]
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with d hd using (D_finite hb hd).trans_lt ha

private theorem reparam (hb : 2 ≤ b) :
    2 * ζ₂ / c b / b = 2 * Real.pi ^ 2 / (3 * ((↑(b + 1:ℕ) : ℝ) - 2)) := by
  have hp : (0 : ℝ) < b := by cast_linarith
  have hp' : (0 : ℝ) < (b : ℝ) - 1 := by cast_linarith
  unfold ζ₂ c
  push_cast
  rw [show (b : ℝ) + 1 - 2 = b - 1 by ring]
  field_simp
  ring

/-- The constant is attained in the depth limit at every fixed k ≥ 3. -/
private theorem ppsz_limit (hk : 3 ≤ k) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * (mu k / ((k : ℝ) - 1) - qbar k d))
      atTop (𝓝 (2 * Real.pi ^ 2 / (3 * ((k : ℝ) - 2)))) := by
  obtain _|b := k
  · omega
  have hb : 2 ≤ b := by omega
  have hp : (0 : ℝ) < b := by cast_linarith
  rw [← reparam hb]
  refine ((D_rate hb).div_const (b : ℝ)).congr' (Eventually.of_forall fun d => ?_)
  rw [D_eq hb d]
  field_simp

end

/-! ### A strict upper bound at finite depth -/

section

variable {d k : ℕ}

private theorem ppsz_strict (hk : 3 ≤ k) (hd : 1 ≤ d) :
    mu k / ((k : ℝ) - 1) - qbar k d < 2 * Real.pi ^ 2 / (3 * ((k : ℝ) - 2)) / (d : ℝ) ^ 2 := by
  obtain _|b := k
  · omega
  have hb : 2 ≤ b := by omega
  have hp : (0 : ℝ) < b := by cast_linarith
  have hp' : (0 : ℝ) < (b : ℝ) - 1 := by cast_linarith
  have rep := reparam (b := b) hb
  have s := (J_bounds hd).2
  have ht := D_le hb hd
  rw [D_eq hb d] at ht
  rw [← rep, lt_div_iff₀ (sq_pos_of_pos (by cast_linarith : (0 : ℝ) < d)),
      lt_div_iff₀ hp, lt_div_iff₀ (cp hb)]
  linarith only [s, mul_le_mul_of_nonneg_left ht (sq_nonneg (d : ℝ))]

end

end ForcingRate

open scoped Topology

/-- The finite-depth forcing deficit is strictly below the inverse-square bound.
The constant is optimal for every fixed clause width, as witnessed by the scaled limit. -/
theorem mu_div_sub_qbar_quadratic (hk : 3 ≤ k) :
    (∀ d : ℕ, 1 ≤ d → mu k / ((k : ℝ) - 1) - qbar k d <
      2 * Real.pi ^ 2 / (3 * ((k : ℝ) - 2)) / (d : ℝ) ^ 2) ∧
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * (mu k / ((k : ℝ) - 1) - qbar k d))
      atTop (𝓝 (2 * Real.pi ^ 2 / (3 * ((k : ℝ) - 2)))) :=
  ⟨fun _ hd => ForcingRate.ppsz_strict hk hd, ForcingRate.ppsz_limit hk⟩

end

-- At width three and depth six the old error is 3/7. The new error is below 1/3.
private example : mu 3 / ((3 : ℝ) - 1) - qbar 3 6 < 1 / 3 ∧ (1 : ℝ) / 3 < 3 / 7 := by
  have hp := (ForcingRate.J_bounds (d := 1) le_rfl).1
  norm_num [ForcingRate.J, ForcingRate.Z, ForcingRate.G, ForcingRate.ζ₂] at hp
  refine ⟨((mu_div_sub_qbar_quadratic (k := 3) (by decide)).1 6 (by decide)).trans ?_, by norm_num⟩
  norm_num
  linarith

end Cslib.Complexity.PPSZ
