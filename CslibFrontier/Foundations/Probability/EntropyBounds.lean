/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dependence of entropy on alphabet size and error probability

[Guruswami, Rudra and Sudan, §3.3][GuruswamiRudraSudan2025] use logarithms to base
`q`. Mathlib's `Real.qaryEntropy` uses nats. We divide by `log q` where the base matters.
-/

public section

namespace Cslib.Probability

open Real Set

private theorem entropy_chord {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Icc 0 (1 - 1 / (q : ℝ))) :
    p * log q ≤ (1 - 1 / (q : ℝ)) * qaryEntropy q p := by
  let a := 1 - 1 / (q : ℝ)
  have h : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (by linarith : 0 < (q : ℝ))).mpr h)
  have ha' : a ≤ 1 := sub_le_self _ (by positivity)
  have hw := (div_le_one ha).mpr hp.2
  have hc := (strictConcaveOn_qaryEntropy (q := q)).concaveOn.2
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.le, ha'⟩) (left_mem_Icc.mpr zero_le_one)
    (div_nonneg hp.1 ha.le) (sub_nonneg.mpr hw) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ ha.ne', qaryEntropy_zero] at hc
  rw [show qaryEntropy q a = log q from qaryEntropy_one_sub_one_div hq,
    div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm _ a] at hc
  exact hc

/-- Exercise 3.6, also Lemma 3.3.5 and Corollary 3.3.6. The larger alphabet parameter
can be real (in particular `q ^ m` for real `m ≥ 1`). No further growth hypothesis is needed. -/
theorem normalizedEntropy_le_of_le {q : ℕ} (hq : 2 ≤ q) {Q p : ℝ} (hQ : q ≤ Q)
    (hp : p ∈ Icc 0 (1 - 1 / (q : ℝ))) :
    (p * log (Q - 1) + binEntropy p) / log Q ≤ qaryEntropy q p / log q := by
  have h : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hQ1 := h.trans_le hQ
  have hq1 := sub_pos.mpr h
  have hQ0 : 0 < Q := by linarith
  let a := 1 - 1 / (q : ℝ)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hq0).mpr h)
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (Q - 1) / (q - 1 : ℝ) ∈ Ioi 0 from div_pos (sub_pos.mpr hQ1) hq1)
    (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one) ha.le (one_div_pos.mpr hq0).le
    (show a + 1 / (q : ℝ) = 1 by unfold a; ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at hc
  rw [show a * ((Q - 1) / (q - 1 : ℝ)) + 1 / q = Q / q by
        unfold a
        field_simp
        ring,
    log_div (sub_pos.mpr hQ1).ne' hq1.ne', log_div hQ0.ne' hq0.ne'] at hc
  have hd := mul_le_mul_of_nonneg_right hc
    (qaryEntropy_nonneg (q := q) hp.1 (hp.2.trans (sub_le_self _ (by positivity))))
  have he := mul_le_mul_of_nonneg_left (entropy_chord hq hp)
    (sub_nonneg.mpr (log_le_log hq1 (sub_le_sub_right hQ 1)))
  change (1 - 1 / (q : ℝ)) * _ * _ ≤ _ at hd
  rw [div_le_div_iff₀ (log_pos hQ1) (log_pos h)]
  have hf := qaryEntropy_eq q hp.1 (hp.2.trans (sub_le_self _ (by positivity)))
  linarith only [hd, he, congrArg (fun z : ℝ => z * log q) hf]

/-- Proposition 3.3.4, sufficient direction. The explicit threshold is `q ≥ 2^(1/ε)`
after taking logs. -/
theorem normalizedEntropy_le_add {q : ℕ} (hq : 2 ≤ q) {ε p : ℝ}
    (hε : log 2 ≤ ε * log q) (hp : p ∈ Icc 0 1) :
    qaryEntropy q p / log q ≤ p + ε := by
  have h : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  rw [div_le_iff₀ (log_pos h), qaryEntropy_eq q hp.1 hp.2]
  linarith only [hε, binEntropy_le_log_two (p := p),
    mul_le_mul_of_nonneg_left (log_le_log (sub_pos.mpr h) (sub_le_self _ zero_le_one)) hp.1]

/-- Proposition 3.3.4, necessary direction. Evaluating at `1/2` forces
`q ≥ 2^(1/(2ε))` for positive ε. -/
theorem log_two_le_of_normalizedEntropy_le_add {q : ℕ} (hq : 2 ≤ q) {ε : ℝ}
    (h : ∀ p ∈ Ioc (0 : ℝ) (1 - 1 / q), qaryEntropy q p / log q ≤ p + ε) :
    log 2 ≤ 2 * ε * log q := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hi := h (2⁻¹) ⟨by norm_num, by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq']⟩
  rw [div_le_iff₀ (log_pos (by linarith : 1 < (q : ℝ))),
    qaryEntropy_eq q (by norm_num) (by norm_num),
    binEntropy_eq_log_two.mpr rfl] at hi
  have hl := log_le_log (div_pos hq0 (by norm_num : (0 : ℝ) < 2))
    (show (q : ℝ) / 2 ≤ q - 1 by linarith)
  rw [log_div hq0.ne' (by norm_num)] at hl
  linarith

/-- Proposition 3.3.8 and Exercise 3.7. Explicit two-sided estimates in nats for
`p ≤ 1/q`. Division throughout by `log q` gives the normalized form. -/
theorem qaryEntropy_small {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp : 0 < p)
    (hpq : p ≤ 1 / q) :
    p * log (1 / p) ≤ qaryEntropy q p ∧ qaryEntropy q p ≤ 4 * (p * log (1 / p)) := by
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have h1 : p ≤ 1 / 2 := hpq.trans (one_div_le_one_div_of_le (by norm_num) hq')
  have hp1 : p < 1 := by linarith
  rw [qaryEntropy_eq q hp.le hp1.le]
  constructor
  · have hx := mul_nonneg hp.le (log_nonneg (show 1 ≤ (q : ℝ) - 1 by linarith))
    have hy := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hp1).le
      (log_nonpos (sub_pos.mpr hp1).le (sub_le_self _ hp.le))
    rw [one_div, log_inv, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
    linarith
  · have hm := log_le_log (by linarith : 0 < (q : ℝ) - 1)
      (show (q : ℝ) - 1 ≤ 1 / p from (sub_le_self _ zero_le_one).trans
        ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact (le_div_iff₀ hq0).mp hpq)))
    have hl := log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_div_iff₀ hp).mpr (by linarith : 2 * p ≤ 1))
    have hb := binEntropy_le_mul_log_exp_one_div hp hp1
    rw [log_div (exp_pos _).ne' hp.ne', log_exp] at hb
    have hs : 1 ≤ 2 * log (1 / p) := by linarith [Real.log_two_gt_d9]
    rw [one_div, log_inv] at hs hm ⊢
    linarith only [hb, mul_le_mul_of_nonneg_left hm hp.le, mul_le_mul_of_nonneg_left hs hp.le]

end Cslib.Probability

open Filter Real
open scoped Topology

/-- The normalized log-volume of a Hamming ball of radius `⌊p n⌋` tends to the entropy in
nats [Guruswami, Rudra and Sudan, Proposition 3.3.3][GuruswamiRudraSudan2025]. This includes
the rounding error even when no positive block length makes `p n` integral. -/
theorem Cslib.tendsto_log_sum_choose_mul_pow_div {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (1 - 1 / (q : ℝ))) :
    Tendsto (fun n : ℕ =>
      log (∑ j ∈ Finset.range (⌊p * n⌋₊ + 1), n.choose j * (q - 1) ^ j : ℕ) / n)
      atTop (𝓝 (qaryEntropy q p)) := by
  have hl : Tendsto (fun n : ℕ => log (n + 1 : ℝ) / n) atTop (𝓝 0) := by
    have hinf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hinf
  have hc := (qaryEntropy_continuous (q := q)).continuousAt.tendsto.comp
    ((tendsto_nat_floor_mul_div_atTop hp.1).comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hc.sub hl)
    tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : 0 < (n : ℝ) := by positivity
    have hr := Nat.floor_le (mul_nonneg hp.1 hn0.le)
    have he : ⌊p * n⌋₊ ≤ n := by
      exact_mod_cast hr.trans (mul_le_of_le_one_left hn0.le
        (hp.2.trans (sub_le_self _ (by positivity))))
    have lo := exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow hq he
    have hv := pos_of_mul_pos_right ((exp_pos _).trans_le lo)
      (by positivity : 0 ≤ (n : ℝ) + 1)
  · have h := log_le_log (exp_pos _) lo
    rw [log_exp, log_mul (by positivity) hv.ne'] at h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
    simpa only [mul_comm, add_comm] using h
  · rw [div_le_iff₀ hn0, mul_comm (qaryEntropy q p)]
    exact (log_le_log hv (sum_choose_mul_pow_le_exp_mul_qaryEntropy hq hp.1 hp.2 hr)).trans_eq
      (log_exp _)
