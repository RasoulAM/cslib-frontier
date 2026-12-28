/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Dimension
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Rates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Restart thresholds for Odd Cycle Transversal

At a given index the threshold must cover the block data and a SAT allowance at the padded
arity. We bound a polynomial in this threshold for at least one of the scheduled indices.
This is a numerical bound. Applying it to a machine still requires a proof that a run
finishes by such a polynomial.

## Main results

* `Cslib.Complexity.OCT.Premises.restart_budget` gives a pointwise estimate with a degree
  independent of the parameter and an exponent independent of the input length.
* `Cslib.Complexity.OCT.Premises.joint_sublinear` transfers a little-o estimate to that exponent.

## References

Adapted from SiliconRaven's [Time][time], [Resources][resources] and [Premises][premises].

[time]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Time.lean
[resources]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Resources.lean
[premises]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Premises.lean
-/

public section

namespace Cslib.Complexity.OCT

open Filter Real Rates
open scoped Asymptotics

/-- Sum of input length, parameter, block subsets, coefficient rows and isolation-list size. -/
@[expose] def Resources.base (k I L i : ℕ) : ℕ :=
  let b := block (k + 1) i
  I + k + 2 ^ b + Dimension.d (k + 1) b + L + 2

/-- Coefficient of the block overhead after raising the size estimate to degree `c`. -/
@[expose] def Time.coefficient (A : ℝ) (c : ℕ) := (c : ℝ) * (max 0 A + 10)

namespace Premises

/-- A nonnegative base-two exponent valid also at all exceptional small k. -/
noncomputable def binary (g : ℕ → ℝ) (k : ℕ) := max 0 (g k) / log 2

/-- Binary exponents are nonnegative at every parameter. -/
theorem binary_nonneg (g : ℕ → ℝ) (k : ℕ) : 0 ≤ binary g k :=
  div_nonneg (le_max_left _ _) (log_nonneg (by norm_num))

/-- Conversion to base two preserves pointwise upper bounds. -/
theorem exp_le_binary (g : ℕ → ℝ) (k : ℕ) : exp (g k) ≤ (2 : ℝ) ^ binary g k := by
  rw [rpow_def_of_pos (by norm_num), binary, mul_div_cancel₀ _ (log_pos (by norm_num)).ne']
  exact exp_le_exp.mpr (le_max_right _ _)

/-- Transfer an eventual upper estimate to the nonnegative binary exponent. -/
theorem binary_bigO {g r : ℕ → ℝ} {A : ℝ}
    (h : ∀ᶠ k in atTop, g k ≤ A * r k) : binary g =O[atTop] r := by
  apply Asymptotics.IsBigO.of_bound (|A| / log 2)
  filter_upwards [h] with k hk
  rw [norm_of_nonneg (binary_nonneg _ _), norm_eq_abs, binary, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (max_le (by positivity)
    (hk.trans ((le_abs_self _).trans_eq (abs_mul _ _)))) (log_nonneg (by norm_num))

/-- Exponent for the schedule, defined for every k. -/
@[expose] noncomputable def joint (A : ℝ) (c C : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  binary (Rates.best (Time.coefficient A c) C f)

/-- The binary exponent stays sublinear even for a nonmonotone SAT exponent. -/
theorem joint_sublinear (A : ℝ) (c C : ℕ) {f : ℕ → ℝ}
    (hf : f =o[atTop] fun n : ℕ => (n : ℝ)) :
    joint A c C f =o[atTop] fun k : ℕ => (k : ℝ) := by
  have heq : joint A c C f = fun k => (log 2)⁻¹ * best (Time.coefficient A c) C f k := by
    funext k
    rw [joint, binary, max_eq_right (best_nonneg _ _ _ _), div_eq_inv_mul]
  rw [heq]
  exact (best_sublinear _ _ hf).const_mul_left _

private lemma resources {m b I L : ℕ} {A : ℝ} (hb : 0 < b) (hm : b ≤ m)
    (hA : 0 ≤ A) (hL : (L : ℝ) ≤ exp (A * log ((m : ℝ) + 2) ^ 2)) :
    (I : ℝ) + m + 2 ^ b + Dimension.d m b + L + 2 ≤
        (I + 2 : ℝ) ^ 3 * exp ((A + 10) * overhead m b) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hb.trans_le hm
  have hlog : 1 ≤ log ((m : ℝ) + 2) :=
    (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_three])
  have harg : (1 : ℝ) ≤ 2 * m / b :=
    (le_div_iff₀ (by positivity)).2 (by exact_mod_cast (by omega : 1 * b ≤ 2 * m))
  have hbase := log_nonneg harg
  have h0 : 0 ≤ (b : ℝ) * log (2 * (m : ℝ) / b) := by positivity
  have hsq : log ((m : ℝ) + 2) ^ 2 ≤ overhead m b := le_add_of_nonneg_right h0
  have hmexp : (m : ℝ) + 1 ≤ exp (overhead m b) := calc
    _ ≤ exp (log ((m : ℝ) + 2)) := by rw [exp_log (by positivity)]; linarith
    _ ≤ _ := exp_le_exp.2 (by nlinarith)
  let T := exp ((A + 10) * overhead m b)
  have hp : 0 ≤ overhead m b := (sq_nonneg _).trans hsq
  have hmT : (m : ℝ) + 1 ≤ T :=
    hmexp.trans (exp_le_exp.2 (le_mul_of_one_le_left hp (by linarith)))
  have hT : 1 ≤ T := by linarith
  have hLT : (L : ℝ) ≤ T := hL.trans (exp_le_exp.2 (by gcongr; linarith))
  have ht : ((2 : ℝ) ^ b) * Dimension.d m b ≤ T := calc
    _ ≤ (maxRegions m b : ℝ) := by
      unfold maxRegions
      exact_mod_cast (Nat.le_add_left (2 ^ b * Dimension.d m b) _)
    _ ≤ exp (10 * b * log (2 * (m : ℝ) / b)) := Dimension.count hb hm
    _ ≤ T := by
      apply exp_le_exp.2
      have : (b : ℝ) * log (2 * (m : ℝ) / b) ≤ overhead m b :=
        le_add_of_nonneg_left (sq_nonneg _)
      linarith [mul_nonneg hA hp]
  have hd : (1 : ℝ) ≤ Dimension.d m b := by
    have h := Dimension.mono (hb.trans_le hm) (Nat.zero_le b)
    simp only [Dimension.d, Nat.choose_zero_right, one_pow] at h
    exact_mod_cast h
  have hpow : 1 ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have h1 := (le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Dimension.d m b) hpow).trans ht
  have h2 := (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 ^ b) hd).trans ht
  calc
    _ ≤ ((I : ℝ) + 6) * T := by
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) I) hT]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [show (0 : ℝ) ≤ (I : ℝ)^3 by positivity]

/-- The degree absorbs the padding factor, two size headers and the SAT polynomial. -/
def thresholdDegree (C e : ℕ) := (Nat.log 2 C + 5) * (9 * e) + 1

/-- Sufficient fuel at one index, covering both the size guard and the SAT
allowance at the padded arity. The minimum of one matches the first fuel round.
The machine need not compute the real exponent. -/
@[expose] noncomputable def deadline (k I L C e : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℕ :=
  let n := padded C (k + 1) i
  max 1 (max (Resources.base k I L i) ((n + 2) ^ (9 * e) * ⌈exp (f n)⌉₊))

private lemma threshold {k I L C e i : ℕ} {f : ℕ → ℝ} (hi : i ≤ Nat.log 2 (k + 1)) :
    let n := padded C (k + 1) i
    let q := Resources.base k I L i
    deadline k I L C e f i ≤
      q ^ thresholdDegree C e * ⌈exp (f n)⌉₊ := by
  let n := padded C (k + 1) i
  let q := Resources.base k I L i
  let j := Nat.log 2 C + 3
  have hq : 2 ≤ q := Nat.le_add_left _ _
  have hm : k + 1 ≤ q := by
    dsimp [q, Resources.base]
    have : 0 < 2 ^ block (k + 1) i := by positivity
    omega
  have hn : n ≤ q ^ j := by
    have hc := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C).le.trans (Nat.pow_le_pow_left hq _)
    unfold j
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul hc hm)
      ((Nat.pow_le_of_le_log (Nat.succ_ne_zero k) hi).trans hm)
  have hn' : n + 2 ≤ q ^ (j + 2) := by
    rw [pow_add]
    have hp : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (q ^ j) (Nat.pow_le_pow_left hq 2)]
  have ht : 0 < ⌈exp (f n)⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  have hd : q ≤ q ^ thresholdDegree C e := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < q)
      (show 1 ≤ thresholdDegree C e by unfold thresholdDegree; omega)
  have hpow : (n + 2) ^ (9 * e) ≤ q ^ thresholdDegree C e := by
    refine (Nat.pow_le_pow_left hn' _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hl := hd.trans (Nat.le_mul_of_pos_right _ ht)
  exact max_le ((by omega : 1 ≤ q).trans hl) (max_le hl (Nat.mul_le_mul_right _ hpow))

private lemma component {A : ℝ} {k I L C c i : ℕ} {f : ℕ → ℝ}
    (hf : 0 ≤ f (padded C (k + 1) i))
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    let n := padded C (k + 1) i
    (↑(Resources.base k I L i ^ c * ⌈exp (f n)⌉₊ : ℕ) : ℝ) ≤
      (I + 2 : ℝ) ^ (3 * c + 3) * exp (cost (Time.coefficient A c) C f (k + 1) i) := by
  let m := k + 1
  let b := block m i
  let x := overhead m b
  let t := f (padded C m i)
  obtain ⟨hb, hm, _⟩ := block_bounds (i := i) (Nat.succ_pos k)
  have hL' : (L : ℝ) ≤ exp (max 0 A * log ((m : ℝ) + 2) ^ 2) := by
    rw [show (m : ℝ) + 2 = (k : ℝ) + 3 by unfold m; push_cast; ring]
    exact hL.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have hbase : (Resources.base k I L i : ℝ) ≤ (I + 2 : ℝ) ^ 3 * exp ((max 0 A + 10) * x) := by
    refine le_trans ?_ (resources (I := I) hb hm (le_max_left _ _) hL')
    unfold Resources.base
    push_cast
    gcongr
    exact Nat.le_succ k
  have hc : (⌈exp t⌉₊ : ℝ) ≤ (I + 2 : ℝ) ^ 3 * exp t := by
    have he : 1 ≤ exp t := one_le_exp_iff.mpr hf
    have hi : 2 ≤ (I + 2 : ℝ) ^ 3 :=
      le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 3) (by gcongr; linarith)
    linarith [Nat.ceil_lt_add_one (exp_nonneg t), mul_le_mul_of_nonneg_right hi (exp_nonneg t)]
  dsimp only
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase c) hc (by positivity)
    (by positivity)).trans_eq ?_
  change _ = (I + 2 : ℝ) ^ (3 * c + 3) * exp (Time.coefficient A c * x + t)
  rw [Time.coefficient, mul_assoc (c : ℝ), exp_add, exp_natCast_mul, mul_pow, pow_add, pow_mul]
  ring

/-- A polynomial in the successful fuel preserves a sublinear exponent. -/
private lemma slowdown {I T p a : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (ht : (T : ℝ) ≤ (I + 2 : ℝ) ^ p * (2 : ℝ) ^ z) :
    (↑((I + T + 2)^a : ℕ) : ℝ) ≤ (I + 2 : ℝ)^((p + 2)*a) * (2 : ℝ)^((a : ℝ)*z) := by
  let x := (I + 2 : ℝ)
  have hx : 2 ≤ x := by unfold x; linarith
  have hp : 1 ≤ x ^ p := one_le_pow₀ (by linarith)
  have hb : 1 ≤ (2 : ℝ)^z := one_le_rpow (by norm_num) hz
  have y : 1 ≤ x ^ p * (2 : ℝ)^z := one_le_mul_of_one_le_of_one_le hp hb
  have hbase : (I : ℝ) + T + 2 ≤ x ^ (p+2) * (2 : ℝ)^z := calc
    _ = x + T := by unfold x; ring
    _ ≤ (x + 1) * (x ^ p * (2 : ℝ)^z) := by
      change (T : ℝ) ≤ x ^ p * (2 : ℝ)^z at ht
      linarith [le_mul_of_one_le_right (by linarith : 0 ≤ x) y]
    _ ≤ x^2 * (x ^ p * (2 : ℝ)^z) := by gcongr; nlinarith
    _ = _ := by rw [pow_add]; ring
  push_cast
  calc
    _ ≤ (x ^ (p+2) * (2 : ℝ)^z)^a := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm (a : ℝ), rpow_mul (by norm_num), rpow_natCast]

/-- Some scheduled index admits this polynomial bound in the input length and threshold.
Here `L` bounds the isolation list, `C` scales the padded arity, `e` is the polynomial
degree in the SAT allowance and `a` is the degree of the polynomial in the restart threshold. -/
theorem restart_budget {A : ℝ} {k I L C e a : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i ≤ Nat.log 2 (k + 1), 0 ≤ f (padded C (k + 1) i))
    (hL : (L : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2)) :
    let d := thresholdDegree C e
    ∃ i ≤ Nat.log 2 (k + 1),
      let t := deadline k I L C e f i
      (↑((I + t + 2) ^ a : ℕ) : ℝ) ≤
        (I + 2 : ℝ) ^ ((3 * d + 5) * a) * (2 : ℝ) ^ ((a : ℝ) * joint A d C f k) := by
  let d := thresholdDegree C e
  obtain ⟨i, hi, hc⟩ := best_witness (Time.coefficient A d) C f k
  refine ⟨i, hi, slowdown (p := 3 * d + 3) (binary_nonneg _ _) ?_⟩
  have ht := threshold (I := I) (L := L) (C := C) (e := e) (f := f) hi
  refine (Nat.cast_le.mpr ht).trans ((component (c := d) (hf i hi) hL).trans ?_)
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hc).trans (exp_le_binary _ _)) (by positivity)

end Premises

end Cslib.Complexity.OCT
