/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Powers at logarithms versus real powers

For `b ≥ 2` and `a ≥ 1`, the integer powers `a ^ ⌈log_b n⌉` and `a ^ ⌊log_b n⌋` are within a
factor `a` of the real power `n ^ log_b a`:

* `a ^ ⌈log_b n⌉ ≤ a n ^ log_b a` for `n ≠ 0` (`Nat.pow_clog_le_mul_rpow_logb`);
* `n ^ log_b a ≤ a a ^ ⌊log_b n⌋` (`Nat.rpow_logb_le_mul_pow_log`).

The base-`2` cases are `Nat.pow_clog_two_le_mul_rpow_logb` and
`Nat.rpow_logb_le_mul_pow_log_two`. They turn the solutions of halving recurrences, such as
`Nat.add_mul_two_pow_clog_le_of_halving`, into `O(n ^ log₂ a)` and `Ω(n ^ log₂ a)` bounds. The
master theorem (`CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics`) uses the general
base,
together with `⌈log_b n⌉ ≤ 2 log_b n` for `n ≥ b` (`Nat.clog_le_two_mul_logb`).

## Main results

* `Real.pow_rpow_logb`: `(a ^ k) ^ Real.logb a b = b ^ k` for `0 < a`, `a ≠ 1`, and `0 < b`.
* `Cslib.ForMathlib.Real.half_mul_rpow_mul_le_rpow`: `1 / 2 * a ^ (ε * x) ≤ b ^ x` when
  `a ^ ε ≤ 2 * b`, `0 ≤ a` and `0 ≤ x ≤ 1`.
* `Nat.pow_clog_le_mul_rpow_logb`: `a ^ ⌈log_b n⌉ ≤ a n ^ log_b a` for `n ≠ 0`.
* `Nat.rpow_logb_le_mul_pow_log`: `n ^ log_b a ≤ a a ^ ⌊log_b n⌋`, including `n = 0`.
* `Nat.pow_clog_two_le_mul_rpow_logb`, `Nat.rpow_logb_le_mul_pow_log_two`: the base-`2` cases.
* `Nat.clog_le_two_mul_logb`: `⌈log_b n⌉ ≤ 2 log_b n` for `n ≥ b`.
* `Nat.two_pow_log_div_le_rpow`, `Nat.two_pow_log_div_le_rpow_of_le`:
  `2 ^ (⌊log₂ a⌋ / t) ≤ a ^ (1 / t)` and its monotone real-exponent generalization `≤ b ^ ε`.
* `Nat.one_le_ceil_inv_and`: `1 ≤ ⌈ε⁻¹⌉₊` and `1 / ⌈ε⁻¹⌉₊ ≤ ε` for every real `ε > 0`.
-/

public section

namespace Real

/-- Real base-change identity `(a ^ k) ^ (log_a b) = b ^ k` for `0 < a`, `a ≠ 1`, `0 < b`. -/
theorem pow_rpow_logb {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hb : 0 < b) (k : ℕ) :
    (a ^ k) ^ Real.logb a b = b ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, mul_comm, Real.rpow_mul ha.le,
    Real.rpow_logb ha ha1 hb, Real.rpow_natCast]

end Real

namespace Cslib.ForMathlib.Real

/-- **Rounding keeps a fractional power.** If `a ^ ε ≤ 2 * b` for `0 ≤ a`, then
`1 / 2 * a ^ (ε * x) ≤ b ^ x` for every `0 ≤ x ≤ 1`. -/
theorem half_mul_rpow_mul_le_rpow {a b ε x : ℝ} (ha : 0 ≤ a) (h : a ^ ε ≤ 2 * b)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 1 / 2 * a ^ (ε * x) ≤ b ^ x := by
  have hb : 0 ≤ b := by linarith only [h, Real.rpow_nonneg ha ε]
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg ha ε) h hx
  rw [← Real.rpow_mul ha, Real.mul_rpow zero_le_two hb] at h'
  linarith only [h', mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le one_le_two hx1)
    (Real.rpow_nonneg hb x)]

end Cslib.ForMathlib.Real

namespace Nat

private theorem pow_rpow_logb {a b : ℕ} (hb : 1 < b) (ha : 1 ≤ a) (j : ℕ) :
    ((b : ℝ) ^ j) ^ Real.logb b a = (a : ℝ) ^ j :=
  Real.pow_rpow_logb (by exact_mod_cast (by omega : 0 < b))
    (by exact_mod_cast (by omega : b ≠ 1)) (by exact_mod_cast (by omega : 0 < a)) j

private theorem logb_nonneg_of {a b : ℕ} (hb : 1 < b) (ha : 1 ≤ a) :
    0 ≤ Real.logb b (a : ℝ) :=
  Real.logb_nonneg (by exact_mod_cast hb) (by exact_mod_cast ha)

/-- `a ^ ⌈log_b n⌉ ≤ a n ^ log_b a` for `b ≥ 2`, `a ≥ 1` and `n ≠ 0`. -/
theorem pow_clog_le_mul_rpow_logb {a b n : ℕ} (hb : 1 < b) (ha : 1 ≤ a) (hn : n ≠ 0) :
    ((a ^ clog b n : ℕ) : ℝ) ≤ a * (n : ℝ) ^ Real.logb b a := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp only [clog_one_right, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    exact_mod_cast ha
  · set k := clog b n
    have hlt : b ^ (k - 1) < n := pow_pred_clog_lt_self b (by omega)
    have hk : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos (clog_pos hb h)).symm
    calc ((a ^ k : ℕ) : ℝ) = (a : ℝ) * ((b : ℝ) ^ (k - 1)) ^ Real.logb b a := by
          rw [pow_rpow_logb hb ha, Nat.cast_pow, hk, pow_succ, Nat.add_sub_cancel, mul_comm]
      _ ≤ a * (n : ℝ) ^ Real.logb b a := by
          have := logb_nonneg_of hb ha
          gcongr
          exact_mod_cast hlt.le

/-- `n ^ log_b a ≤ a a ^ ⌊log_b n⌋` for `b ≥ 2` and `a ≥ 1`, including `n = 0`. -/
theorem rpow_logb_le_mul_pow_log {a b : ℕ} (hb : 1 < b) (ha : 1 ≤ a) (n : ℕ) :
    (n : ℝ) ^ Real.logb b a ≤ a * (a : ℝ) ^ Nat.log b n := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.log_zero_right, pow_zero, mul_one, Nat.cast_zero]
    exact (Real.zero_rpow_le_one _).trans ha'
  · have hlt : n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self hb n
    calc (n : ℝ) ^ Real.logb b a ≤ ((b : ℝ) ^ (Nat.log b n + 1)) ^ Real.logb b a :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) (logb_nonneg_of hb ha)
      _ = a * (a : ℝ) ^ Nat.log b n := by rw [pow_rpow_logb hb ha, pow_succ, mul_comm]

/-- `a ^ ⌈log₂ n⌉ ≤ a n ^ log₂ a` for `n ≠ 0` and `a ≥ 1`. -/
theorem pow_clog_two_le_mul_rpow_logb {a n : ℕ} (ha : 1 ≤ a) (hn : n ≠ 0) :
    ((a ^ Nat.clog 2 n : ℕ) : ℝ) ≤ a * (n : ℝ) ^ Real.logb 2 a := by
  exact_mod_cast pow_clog_le_mul_rpow_logb one_lt_two ha hn

/-- `n ^ log₂ a ≤ a a ^ ⌊log₂ n⌋` for `a ≥ 1`, including `n = 0`. -/
theorem rpow_logb_le_mul_pow_log_two {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (n : ℝ) ^ Real.logb 2 a ≤ a * (a : ℝ) ^ Nat.log 2 n := by
  exact_mod_cast rpow_logb_le_mul_pow_log one_lt_two ha n

/-- `⌈log_b n⌉ ≤ 2 log_b n` for `b ≥ 2` and `n ≥ b`. -/
theorem clog_le_two_mul_logb {b n : ℕ} (hb : 1 < b) (hn : b ≤ n) :
    (clog b n : ℝ) ≤ 2 * Real.logb b n := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have h1 : 1 ≤ Real.logb b n := by
    rw [← Real.logb_self_eq_one hb']
    exact Real.logb_le_logb_of_le hb' (by positivity) (by exact_mod_cast hn)
  have h2 : (clog b n : ℝ) < Real.logb b n + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one (by linarith)
  linarith

/-- For `a ≠ 0` and any `t : ℕ`, `2 ^ (⌊log₂ a⌋ / t) ≤ a ^ (1 / t)` in `ℝ`. -/
theorem two_pow_log_div_le_rpow {a : ℕ} (ha : a ≠ 0) (t : ℕ) :
    ((2 ^ (Nat.log 2 a / t) : ℕ) : ℝ) ≤ (a : ℝ) ^ (1 / (t : ℝ)) := by
  have h2L : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ a := by
    exact_mod_cast Nat.pow_log_le_self 2 ha
  calc ((2 ^ (Nat.log 2 a / t) : ℕ) : ℝ) = (2 : ℝ) ^ ((Nat.log 2 a / t : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ ((Nat.log 2 a : ℝ) / t) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two Nat.cast_div_le
    _ = ((2 ^ Nat.log 2 a : ℕ) : ℝ) ^ (1 / (t : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_one_div]
    _ ≤ (a : ℝ) ^ (1 / (t : ℝ)) := Real.rpow_le_rpow (by positivity) h2L (by positivity)

/-- For `a ≠ 0`, `a ≤ b`, and `1 / t ≤ ε`, `2 ^ (⌊log₂ a⌋ / t) ≤ b ^ ε` in `ℝ`. -/
theorem two_pow_log_div_le_rpow_of_le {a b t : ℕ} {ε : ℝ} (ha : a ≠ 0) (hab : a ≤ b)
    (htε : 1 / (t : ℝ) ≤ ε) :
    ((2 ^ (Nat.log 2 a / t) : ℕ) : ℝ) ≤ (b : ℝ) ^ ε :=
  (two_pow_log_div_le_rpow ha t).trans <|
    (Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast hab) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (Nat.pos_of_ne_zero ha).trans_le hab) htε)

/-- For every positive real `ε`, `t = ⌈ε⁻¹⌉₊` satisfies `1 ≤ t` and `1 / t ≤ ε`. -/
theorem one_le_ceil_inv_and {ε : ℝ} (hε : 0 < ε) :
    1 ≤ ⌈ε⁻¹⌉₊ ∧ 1 / (⌈ε⁻¹⌉₊ : ℝ) ≤ ε := by
  have hpos : (0 : ℝ) < ⌈ε⁻¹⌉₊ := (inv_pos.2 hε).trans_le (Nat.le_ceil _)
  refine ⟨by exact_mod_cast hpos, ?_⟩
  rw [one_div, inv_le_comm₀ hpos hε]
  exact Nat.le_ceil _

end Nat
