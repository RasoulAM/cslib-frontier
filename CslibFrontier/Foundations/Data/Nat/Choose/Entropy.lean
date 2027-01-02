/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy bounds for partial binomial sums

For `q ≥ 2`, `0 ≤ α ≤ 1 - 1 / q` and `r ≤ α n`,
`∑_{j ≤ r} C(n, j) (q - 1) ^ j ≤ exp (n H_q(α))`, where `H_q = Real.qaryEntropy q` is the `q`-ary
entropy in nats. The left side is the number of words over `q` letters within Hamming distance `r`
of a fixed word of length `n`, so this is the entropy bound on the volume of a Hamming ball
[Guruswami, Rudra and Sudan, Proposition 3.3.3][GuruswamiRudraSudan2019]. The proof compares each
term with the binomial expansion of `(α + (1 - α)) ^ n = 1`: since `α ≤ (q - 1) (1 - α)`, every
term of weight `j ≤ α n` satisfies `(q - 1) ^ j exp (-n H_q(α)) ≤ α ^ j (1 - α) ^ (n - j)`. In base
`q` this reads `Vol_q(n, α n) ≤ q ^ (H_q(α) n)` with `H_q` measured in base `q`, the form in the
source. The binary case `q = 2` is `Cslib.sum_choose_le_exp_mul_binEntropy`.

Conversely, a single binomial coefficient is within a factor `n + 1` of the entropy bound:
`exp (n h(w / n)) ≤ (n + 1) C(n, w)` (`Cslib.exp_mul_binEntropy_le_succ_mul_choose`), because the
term `C(n, w) p ^ w (1 - p) ^ (n - w)` with `p = w / n` is the largest of the `n + 1` terms of the
binomial expansion of `(p + (1 - p)) ^ n = 1` (`Cslib.choose_mul_pow_le_mode`).

## Main results

* `Cslib.choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple`: bounding the factorials at
  sizes `n` and `3n` together improves the factor `√(24k)` in [HeckettCostaWaldchen2026, Lemma A.1,
  p. 32] to 4 for positive `k`.
* `Cslib.sum_choose_mul_pow_le_exp_mul_qaryEntropy`: the `q`-ary entropy bound.
* `Cslib.sum_choose_le_exp_mul_binEntropy`, `Cslib.sum_choose_lt_exp_mul_binEntropy`: the binary
  entropy bound `∑_{j ≤ r} C(n, j) ≤ exp (n h(α))` for `α ≤ 1 / 2` (and strict for `0 < n, 0 < α`).
* `Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy`: Gibbs' inequality in multiplicative form,
  `(1 - x) ^ (n - w) x ^ w ≤ exp (-n h(w / n))` for `w ≤ n` and `0 ≤ x ≤ 1`.
* `Cslib.exp_mul_binEntropy_le_succ_mul_choose`: the lower bound
  `exp (n h(w / n)) ≤ (n + 1) C(n, w)`.
* `Cslib.exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow`: the `q`-ary lower bound
  `exp (n H_q(e / n)) ≤ (n + 1) C(n, e) (q - 1) ^ e`.
* `Cslib.exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow`: the Hamming ball volume bound
  `exp (n H_q(e / n)) ≤ (n + 1) V_q(n, e)` of [Roth2006], Lemma 4.8.
* `Cslib.qaryEntropy_le_log`, `Cslib.qaryEntropy_one_sub_one_div`: `H_q(p) ≤ log q` for `q ≥ 2`
  and `0 ≤ p ≤ 1`, with equality at `1 - 1/q`.
* `Cslib.binEntropy_le_mul_log_exp_one_div`: `h(y) ≤ y log (e / y)`.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019], draft of
  26 August 2025
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Lemma 4.8
-/

public section

namespace Cslib

open Finset Real

/-- Gibbs building block: `a * (log u - log a) ≤ u - a` for positive `a, u`. -/
private theorem mul_log_sub_log_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    a * (log u - log a) ≤ u - a := by
  rw [← log_div hu.ne' ha.ne']
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu ha)) ha.le
  rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at this

/-- On `[0, 1]`, `qaryEntropy q p = p * log (q - 1) + binEntropy p`, recovered from Mathlib's
public value at `0`, continuity, and derivative identities. -/
theorem qaryEntropy_eq (q : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    qaryEntropy q p = p * log ((q : ℝ) - 1) + binEntropy p := by
  rcases hp₀.eq_or_lt with rfl | hp₀'
  · simp
  let g (x : ℝ) := qaryEntropy q x - (x * log ((q : ℝ) - 1) + binEntropy x)
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hp₀'
    (qaryEntropy_continuous.sub
      ((continuous_id.mul continuous_const).add binEntropy_continuous)).continuousOn
    fun x hx =>
      ((hasDerivAt_qaryEntropy (q := q) hx.1.ne' (hx.2.trans_le hp₁).ne).sub
        (((hasDerivAt_id x).mul_const (log ((q : ℝ) - 1))).add
          (hasDerivAt_binEntropy hx.1.ne' (hx.2.trans_le hp₁).ne))).congr_deriv (by ring)
  simpa [g, hp₀'.ne', eq_comm (a := (0 : ℝ)), sub_eq_zero] using hc

/-- Comparing a partial `q`-ary Hamming-ball sum against the corresponding `Bin(n, α)` weights. -/
private theorem sum_choose_div_exp_le {q n r : ℕ} {α : ℝ} (hq : 2 ≤ q)
    (hα₀ : 0 < α) (hα : α ≤ 1 - 1 / q) (hrn : r ≤ n) (hr : (r : ℝ) ≤ α * n) :
    ∑ j ∈ range (r + 1), (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j / exp (n * qaryEntropy q α) ≤
      ∑ j ∈ range (r + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j) := by
  have hq0 : (0 : ℝ) < q := by cast_linarith
  have hq1 : (0 : ℝ) < q - 1 := by cast_linarith
  have h1α : 0 < 1 - α := by linarith [div_pos zero_lt_one hq0]
  have hs : α ≤ (q - 1) * (1 - α) := by
    nlinarith [mul_le_mul_of_nonneg_right hα hq0.le, div_mul_cancel₀ (1 : ℝ) hq0.ne']
  have hle : log α ≤ log (q - 1) + log (1 - α) := by real_log [hs]
  refine sum_le_sum fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_div_assoc, mul_assoc]
  gcongr
  have _ := mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr hjr).trans hr)) (sub_nonneg.mpr hle)
  rw [qaryEntropy_eq q hα₀.le (by linarith), binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog, negMulLog, ← rpow_natCast (1 - α), Nat.cast_sub (hjr.trans hrn)]
  real_log

/-- **The entropy bound on the volume of a Hamming ball** [Guruswami, Rudra and Sudan,
Proposition 3.3.3][GuruswamiRudraSudan2019]: for `q ≥ 2`, `0 ≤ α ≤ 1 - 1 / q` and `r ≤ α n`,
`∑_{j ≤ r} C(n, j) (q - 1) ^ j ≤ exp (n H_q(α))`, where `H_q = Real.qaryEntropy q` is the `q`-ary
entropy in nats. -/
theorem sum_choose_mul_pow_le_exp_mul_qaryEntropy {q n r : ℕ} {α : ℝ} (hq : 2 ≤ q)
    (hα₀ : 0 ≤ α) (hα : α ≤ 1 - 1 / q) (hr : (r : ℝ) ≤ α * n) :
    ((∑ j ∈ range (r + 1), n.choose j * (q - 1) ^ j : ℕ) : ℝ) ≤ exp (n * qaryEntropy q α) := by
  rcases hα₀.eq_or_lt with rfl | hα₀
  · simp [show r = 0 by cast_linarith]
  have h1α : 0 < 1 - α := by linarith [div_pos zero_lt_one (by cast_linarith : (0 : ℝ) < q)]
  have hrn : r ≤ n := by cast_nlinarith
  rw [← div_le_one (exp_pos _), Nat.cast_sum, Finset.sum_div, ← sum_choose_mul_pow_eq_one n α]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  exact (sum_choose_div_exp_le hq hα₀ hα hrn hr).trans
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => by positivity)

/-- **The entropy bound on the volume of a binary Hamming ball**: for `0 ≤ α ≤ 1 / 2` and
`r ≤ α n`, `∑_{j ≤ r} C(n, j) ≤ exp (n h(α))`, where `h = Real.binEntropy` is the binary entropy in
nats. This is the case `q = 2` of `sum_choose_mul_pow_le_exp_mul_qaryEntropy`. -/
theorem sum_choose_le_exp_mul_binEntropy {n r : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hr : (r : ℝ) ≤ α * n) :
    (∑ j ∈ range (r + 1), (n.choose j : ℝ)) ≤ exp (n * binEntropy α) := by
  simpa using sum_choose_mul_pow_le_exp_mul_qaryEntropy (q := 2) le_rfl hα₀ (by norm_num [hα]) hr

/-- **Strict binary entropy bound on the volume of a Hamming ball**: for `0 < n`, `0 < α ≤ 1 / 2`,
and `r ≤ α n`, `∑_{j ≤ r} C(n, j) < exp (n h(α))`, because the omitted `j = n` term `α ^ n` of
`(α + (1 - α)) ^ n = 1` is strictly positive. -/
theorem sum_choose_lt_exp_mul_binEntropy {n r : ℕ} {α : ℝ} (hn0 : 0 < n) (hα₀ : 0 < α)
    (hα : α ≤ 1 / 2) (hr : (r : ℝ) ≤ α * n) :
    (∑ j ∈ range (r + 1), (n.choose j : ℝ)) < exp (n * binEntropy α) := by
  have h1α : 0 < 1 - α := by linarith
  have hrn : r < n := by cast_nlinarith
  rw [← div_lt_one (exp_pos _), Finset.sum_div, ← sum_choose_mul_pow_eq_one n α]
  refine lt_of_le_of_lt (b := ∑ j ∈ range (r + 1), (n.choose j : ℝ) * α ^ j * (1 - α) ^ (n - j))
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      sum_choose_div_exp_le (q := 2) le_rfl hα₀ (by norm_num [hα]) hrn.le hr) ?_
  refine sum_lt_sum_of_subset (range_subset_range.2 (by omega))
    (mem_range.2 (Nat.lt_succ_self n)) (by simp [hrn.not_ge]) ?_ fun _ _ _ => by positivity
  simpa using pow_pos hα₀ n

/-- **Gibbs' inequality in multiplicative form**: for `w ≤ n` and `0 ≤ x ≤ 1`,
`(1 - x) ^ (n - w) * x ^ w ≤ exp (-n * binEntropy (w / n))`. -/
theorem one_sub_pow_mul_pow_le_exp_neg_binEntropy {n w : ℕ} (hwn : w ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ (n - w) * x ^ w ≤ exp (-(n * binEntropy (w / n))) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simpa using pow_le_one₀ (by linarith) (by linarith)
  rcases hwn.eq_or_lt with rfl | hlt
  · simpa [Nat.cast_ne_zero.2 hw0.ne'] using pow_le_one₀ hx0 hx1
  rcases hx0.eq_or_lt with rfl | hx0
  · simp [zero_pow hw0.ne', (exp_pos _).le]
  rcases hx1.eq_or_lt with rfl | hx1
  · simp [zero_pow (Nat.sub_pos_of_lt hlt).ne', (exp_pos _).le]
  have h1x : 0 < 1 - x := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (hw0.trans hlt)
  have hρ0 : 0 < (w : ℝ) / n := by positivity
  have h1ρ : 0 < 1 - (w : ℝ) / n := sub_pos.2 ((div_lt_one hn0).2 (by exact_mod_cast hlt))
  rw [← rpow_natCast (1 - x), Nat.cast_sub hwn, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog, negMulLog]
  real_log [mul_log_sub_log_le h1ρ h1x, mul_log_sub_log_le hρ0 hx0]

/-- **The entropy lower bound on a binomial coefficient**: for `w ≤ n`,
`exp (n h(w / n)) ≤ (n + 1) C(n, w)`, where `h = Real.binEntropy` is the binary entropy in nats.
The weight `C(n, w) p ^ w (1 - p) ^ (n - w)` with `p = w / n` is the largest of the `n + 1` terms of
the binomial expansion of `(p + (1 - p)) ^ n = 1`, and `p ^ w (1 - p) ^ (n - w) = exp (-n h(p))`. -/
theorem exp_mul_binEntropy_le_succ_mul_choose {n w : ℕ} (hw : w ≤ n) :
    exp (n * binEntropy (w / n)) ≤ (n + 1) * n.choose w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [Nat.le_zero.mp hw]
  set p : ℝ := w / n
  have hnp : (n : ℝ) * p = w := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0.ne')
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.2 hn0)).2 (by exact_mod_cast hw)
  have hmode : 1 ≤ (n + 1 : ℝ) * ((n.choose w : ℝ) * p ^ w * (1 - p) ^ (n - w)) := by
    have h := sum_le_sum fun k hk =>
      choose_mul_pow_le_mode hw hnp (by positivity) hp1 (Nat.lt_succ_iff.mp (mem_range.mp hk))
    simpa [sum_choose_mul_pow_eq_one] using h
  have h1 : 1 ≤ (n + 1 : ℝ) * n.choose w * exp (-(n * binEntropy p)) := by
    have hg := one_sub_pow_mul_pow_le_exp_neg_binEntropy hw (by positivity) hp1
    nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (n + 1) * n.choose w)]
  rwa [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _)] at h1

/-- **A simple upper bound on the binary entropy**: `h(y) ≤ y log (e / y)` for `0 < y < 1`, because
`-(1 - y) log (1 - y) ≤ y`. -/
theorem binEntropy_le_mul_log_exp_one_div {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    binEntropy y ≤ y * log (exp 1 / y) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  real_log [mul_log_sub_log_le (by linarith : 0 < 1 - y) zero_lt_one]

/-- **The `q`-ary entropy lower bound on a single weighted binomial coefficient**: for `q ≥ 2` and
`e ≤ n`, `exp (n * H_q(e / n)) ≤ (n + 1) * (C(n, e) * (q - 1) ^ e)`, where
`H_q = Real.qaryEntropy q` is the `q`-ary entropy in nats. Combines
`Cslib.exp_mul_binEntropy_le_succ_mul_choose` with `H_q(p) = h(p) + p * log (q - 1)`. -/
theorem exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow {q n e : ℕ}
    (hq : 2 ≤ q) (hen : e ≤ n) :
    exp (n * qaryEntropy q ((e : ℝ) / n)) ≤
      (n + 1 : ℝ) * ((n.choose e : ℝ) * ((q : ℝ) - 1) ^ e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [Nat.le_zero.mp hen]
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by cast_linarith
  have hch : 0 < n.choose e := Nat.choose_pos hen
  rw [qaryEntropy_eq q (by positivity)
    ((div_le_one (Nat.cast_pos.2 hn0)).2 (by exact_mod_cast hen))]
  real_log [exp_mul_binEntropy_le_succ_mul_choose hen]

/-- **The volume of a Hamming ball is at least `exp (n H_q(e / n)) / (n + 1)`** [Roth2006],
Lemma 4.8 (p. 106): for `q ≥ 2` and `e ≤ n`,
`exp (n H_q(e / n)) ≤ (n + 1) ∑_{j ≤ e} C(n, j) (q - 1) ^ j`, with `H_q` in nats. -/
theorem exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow {q n e : ℕ}
    (hq : 2 ≤ q) (hen : e ≤ n) :
    exp (n * qaryEntropy q ((e : ℝ) / n)) ≤
      (n + 1 : ℝ) * (∑ j ∈ Finset.range (e + 1), n.choose j * (q - 1) ^ j : ℕ) := by
  refine (exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow hq hen).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Nat.cast_pred (by omega)]
  exact_mod_cast Finset.single_le_sum (f := fun j => n.choose j * (q - 1) ^ j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self e))

/-- For an alphabet of size `q ≥ 2`, entropy at the uniform distribution is `log q`. -/
theorem qaryEntropy_one_sub_one_div {q : ℕ} (hq : 2 ≤ q) :
    qaryEntropy q (1 - 1 / q) = log q := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hq₀ := zero_lt_one.trans hq'
  have hp : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one hq₀).mpr hq'.le)
  rw [qaryEntropy_eq q hp (sub_le_self _ (by positivity)),
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog, sub_sub_cancel,
    show 1 - 1 / (q : ℝ) = (q - 1) / q by field_simp]
  real_log

/-- For `q ≥ 2` and `0 ≤ p ≤ 1`, the `q`-ary entropy is at most `log q` nats. -/
theorem qaryEntropy_le_log {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    qaryEntropy q p ≤ log q := by
  rw [← qaryEntropy_one_sub_one_div hq]
  rcases le_total p (1 - 1 / (q : ℝ)) with h | h
  · exact (qaryEntropy_strictMonoOn hq).monotoneOn ⟨hp0, h⟩ ⟨hp0.trans h, le_rfl⟩ h
  · exact (qaryEntropy_strictAntiOn hq).antitoneOn ⟨le_rfl, h.trans hp1⟩ ⟨h, hp1⟩ h

noncomputable section

open Stirling
open scoped Nat

private def ratio (n : ℕ) := ((3 * n)! : ℝ) / n !

private def factor (n : ℕ) := (3 : ℝ) ^ (3 * n) * ((n / exp 1) ^ n) ^ 2

private theorem ratio_eq {n : ℕ} (hn : 0 < n) :
    ratio n = (√3 * stirlingSeq (3 * n) / stirlingSeq n) * factor n := by
  unfold ratio factor stirlingSeq
  rw [Nat.cast_mul, Nat.cast_ofNat, show 2 * (3 * (n : ℝ)) = 3 * (2 * n) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc (3 : ℝ) n, mul_pow]
  rw [pow_mul' (n / exp 1) 3 n]
  field_simp

private theorem stirling_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    stirlingSeq m ≤ stirlingSeq n := by
  obtain _ | n := n
  · omega
  obtain _ | m := m
  · omega
  exact stirlingSeq'_antitone (show n ≤ m by omega)

private theorem ratio_bounds {n : ℕ} (hn : 0 < n) :
    factor n ≤ ratio n ∧ ratio n ≤ 2 * factor n := by
  have hs : 0 < stirlingSeq n := lt_of_lt_of_le (by positivity) (sqrt_pi_le_stirlingSeq hn.ne')
  have hm : stirlingSeq n ≤ √3 * stirlingSeq (3 * n) := by
    calc
      _ ≤ stirlingSeq 1 := stirling_mono Nat.zero_lt_one hn
      _ ≤ 3 := by
        rw [stirlingSeq_one, div_le_iff₀ (by positivity)]
        have : 1 ≤ √2 := (le_sqrt' (by norm_num)).mpr (by norm_num)
        linarith [exp_one_lt_three]
      _ = √3 * √3 := (mul_self_sqrt (by norm_num)).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sqrt_le_sqrt pi_gt_three.le).trans (sqrt_pi_le_stirlingSeq (by omega))
  have hu : √3 * stirlingSeq (3 * n) ≤ 2 * stirlingSeq n :=
    mul_le_mul (sqrt_le_iff.mpr (by norm_num)) (stirling_mono hn (by omega))
      (le_trans (by positivity) (sqrt_pi_le_stirlingSeq (by omega))) (by norm_num)
  have hf : 0 < factor n := by unfold factor; positivity
  rw [ratio_eq hn]
  exact ⟨le_mul_of_one_le_left hf.le ((one_le_div hs).mpr hm),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hu) hf.le⟩

private theorem choose_ratio {n k : ℕ} (h : k < n) :
    (n.choose k : ℝ) / (3 * n).choose (3 * k) = ratio k * ratio (n - k) / ratio n := by
  rw [Nat.cast_choose ℝ h.le, Nat.cast_choose ℝ (by omega : 3 * k ≤ 3 * n), ← Nat.mul_sub]
  unfold ratio
  field_simp

private theorem entropy_factor {n k : ℕ} (hk : 0 < k) (h : k < n) :
    factor k * factor (n - k) / factor n =
      exp (-2 * n * binEntropy (k / (n : ℝ))) := by
  have hn : 0 < n := by omega
  have hl : 0 < n - k := by omega
  let t := k / (n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hu : 1 - t = ((n - k : ℕ) : ℝ) / n := by
    unfold t
    rw [Nat.cast_sub h.le]
    field_simp
  have hu' : 0 < 1 - t := hu.symm ▸ (by positivity : 0 < ((n - k : ℕ) : ℝ) / n)
  have he : -2 * n * binEntropy t =
      (k * log t + ((n - k : ℕ) : ℝ) * log (1 - t)) * 2 := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, Nat.cast_sub h.le]
    have ht' : n * t = (k : ℝ) := by unfold t; field_simp
    linear_combination 2 * (log t - log (1 - t)) * ht'
  rw [he, show ∀ x : ℝ, exp (x * 2) = exp x ^ (2 : ℕ) from fun x => by
      rw [mul_two, exp_add, sq], exp_add, exp_natCast_mul, exp_natCast_mul, exp_log ht,
    exp_log hu', hu]
  unfold factor t
  have hn' : k + (n - k) = n := by omega
  have hp : (3 : ℝ) ^ (3 * n) = 3 ^ (3 * k) * 3 ^ (3 * (n - k)) := by
    rw [← pow_add, ← mul_add, hn']
  rw [hp]
  have hp' (x : ℝ) : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, hn']
  simp only [div_pow]
  rw [hp' n, hp' (exp 1)]
  field_simp

private theorem interior {N k : ℕ} (hk : 1 ≤ k) (h : k < N) :
    (N.choose k : ℝ) / (3 * N).choose (3 * k) ≤
      4 * exp (-2 * N * binEntropy (k / (N : ℝ))) := by
  have h1 := ratio_bounds hk
  have h2 := ratio_bounds (show 0 < N - k by omega)
  have h3 := ratio_bounds (show 0 < N by omega)
  rw [choose_ratio h, ← entropy_factor hk h]
  calc
    _ ≤ 2 * factor k * (2 * factor (N - k)) / factor N := by
      have h0 : 0 < factor N := by
        have : 0 < N := by omega
        unfold factor
        positivity
      have h4 : 0 < factor k := by unfold factor; positivity
      have h5 : 0 < ratio (N - k) := by unfold ratio; positivity
      exact div_le_div₀ (by unfold factor; positivity)
        (mul_le_mul h1.2 h2.2 h5.le (by positivity)) h0 h3.1
    _ = _ := by ring

/-- The binomial coefficient at size `N` is bounded by the entropy factor times the
coefficient at triple size. If `k > N`, both counts vanish. If `N = 0`, the exponent
is zero independently of the value assigned to the quotient inside the entropy. -/
theorem choose_le_four_mul_exp_neg_binEntropy_mul_choose_triple (N k : ℕ) :
    (N.choose k : ℝ) ≤
      4 * exp (-2 * N * binEntropy (k / (N : ℝ))) * (3 * N).choose (3 * k) := by
  rcases lt_trichotomy k N with h | rfl | h
  · by_cases hk : k = 0
    · subst k
      norm_num
    exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : 3 * k ≤ 3 * N))).mp
      (interior (by omega) h)
  · by_cases hk : k = 0
    · subst k
      norm_num
    norm_num [div_self (Nat.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)]
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity

end

end Cslib
