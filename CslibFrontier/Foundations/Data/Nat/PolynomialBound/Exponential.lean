/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/Nat/PolynomialBound.lean`)

public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.AffineBound

/-!
# Polynomial bounds are eventually below exponentials

A polynomially bounded function is eventually smaller than `2 ^ n`
(`PolynomiallyBounded.eventually_lt_two_pow`): exponential lower bounds rule out polynomial upper
bounds. It is therefore bounded everywhere by a constant multiple of `2 ^ n`, the constant
absorbing the finitely many exceptions (`PolynomiallyBounded.exists_le_mul_two_pow`).

## Main results

* `Cslib.PolynomiallyBounded.eventually_lt_two_pow`.
* `Cslib.PolynomiallyBounded.eventually_lt_two_pow_div`.
* `Cslib.PolynomiallyBounded.exists_lt_two_pow_add_mul`.
* `Cslib.PolynomiallyBounded.exists_le_mul_two_pow`.
* `Cslib.PolynomiallyBounded.eventually_add_two_pow_half_mul_le_div_pow`.
-/

public section

namespace Cslib.PolynomiallyBounded

open Filter

/-- **A polynomially bounded function is eventually below `2 ^ n`.** -/
theorem eventually_lt_two_pow {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n in atTop, f n < 2 ^ n := by
  obtain ⟨d, hd⟩ := hf
  filter_upwards [hd, Nat.eventually_mul_pow_le_pow 2 d one_lt_two, eventually_ge_atTop 1]
    with n hn hpow hn1
  have := Nat.pow_pos (n := d) hn1
  omega

/-- A polynomially bounded function is eventually strictly below `2 ^ (n / m)` for every positive
integer `m`. -/
theorem eventually_lt_two_pow_div {f : ℕ → ℕ} (hf : PolynomiallyBounded f) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ n in atTop, f n < 2 ^ (n / m) := by
  obtain ⟨C, a, hC⟩ := polynomiallyBounded_iff_le.1 (hf.add (PolynomiallyBounded.const 1))
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow_div C a m one_lt_two hm] with n hn
  have := (hC n).trans hn
  omega

/-- A polynomially bounded function lies below `2 ^ m` at the point `d + p * m` for some `m`:
an exponential lower bound along an arithmetic progression rules out a polynomial upper bound. -/
theorem exists_lt_two_pow_add_mul {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (d p : ℕ) :
    ∃ m, f (d + p * m) < 2 ^ m :=
  (hf.comp (g := fun m => d + p * m) (by fun_prop)).eventually_lt_two_pow.exists

/-- A polynomially bounded function is bounded by a constant multiple of `2 ^ n`. -/
theorem exists_le_mul_two_pow {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    ∃ C, ∀ n, p n ≤ C * 2 ^ n := by
  obtain ⟨C, hC⟩ :=
    Nat.exists_le_add_of_eventually_le (hp.eventually_lt_two_pow.mono fun _ => le_of_lt)
  refine ⟨C + 1, fun n => ?_⟩
  have := hC n
  have := Nat.le_mul_of_pos_right C (Nat.two_pow_pos n)
  rw [Nat.add_one_mul]
  omega

/-- Polynomial additive and multiplicative overheads on `2 ^ (n / 2)` still save
any fixed polynomial factor over exhaustive search in time `2 ^ n`. -/
theorem eventually_add_two_pow_half_mul_le_div_pow {p q : ℕ → ℕ}
    (hp : PolynomiallyBounded p) (hq : PolynomiallyBounded q) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, p n + 2 ^ (n / 2) * q n ≤ 2 ^ n / (n + 1) ^ k := by
  have hpoly : PolynomiallyBounded fun n => (p n + q n) * (n + 1) ^ k := by fun_prop
  obtain ⟨C, a, hC⟩ := polynomiallyBounded_iff_le.1 hpoly
  filter_upwards [Nat.eventually_mul_add_one_pow_le_pow_div C a 2 one_lt_two (by decide)] with n hn
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))]
  have hpos := Nat.le_mul_of_pos_left (p n) (Nat.two_pow_pos (n / 2))
  calc
    _ ≤ 2 ^ (n / 2) * ((p n + q n) * (n + 1) ^ k) := by
      rw [← Nat.mul_assoc, Nat.mul_add]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hpos _)
    _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul_left _ ((hC n).trans hn)
    _ ≤ 2 ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end Cslib.PolynomiallyBounded
