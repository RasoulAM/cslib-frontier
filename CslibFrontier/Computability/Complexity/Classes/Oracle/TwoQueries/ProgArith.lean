/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# The arithmetic of the sizes of the checking program

[Fortnow2026, Section 5.3] takes the clock and the free part of the checking program as powers of
`h`, where `h ^ d ≤ 2 ^ ℓ ≤ h ^ (2 d)`. The lemmas here bound the sizes of the data of the
program by a polynomial in `h` and compare them with `2 ^ (ℓ / 16)`:

* `Cslib.Complexity.TwoQueries.exists_ell_lt`: `ℓ < h` for `h` large in terms of `d`.
* `Cslib.Complexity.TwoQueries.exists_clock`: a polynomially bounded function of `h` is at most
  `2 ^ (ℓ / 16)` when `d` and `h` are large.
* `Cslib.Complexity.TwoQueries.exists_fixed_point`: a polynomially bounded bound on the sizes of
  the requests is below a power of `h` that is itself the size of the free part.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

/-- **`ℓ < h`**: `2 ^ ℓ ≤ h ^ (2 d)` forces `ℓ < h` for `h` large in terms of `d`. -/
theorem exists_ell_lt (d : ℕ) : ∃ N, ∀ h, N ≤ h → ∀ ℓ, 2 ^ ℓ ≤ h ^ (2 * d) → ℓ < h := by
  have hf : PolynomiallyBounded (fun n : ℕ => n ^ (2 * d)) := by fun_prop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hf.eventually_lt_two_pow
  refine ⟨N, fun h hh ℓ hℓ => ?_⟩
  have := lt_of_le_of_lt hℓ (hN h hh)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this

/-- A power of `h` below `2 ^ (ℓ / 16)`: the clock of the checking program is as large as the
power of `h`, if `h ^ d ≤ 2 ^ ℓ` for `d` large. -/
private theorem pow_le_two_pow_div {h ℓ d κ : ℕ} (hh : 2 ≤ h) (hd : 16 * (κ + 1) ≤ d)
    (hℓ : h ^ d ≤ 2 ^ ℓ) : h ^ κ ≤ 2 ^ (ℓ / 16) := by
  by_contra hcon
  push Not at hcon
  have h1 : 2 ^ (ℓ / 16 + 1) < h ^ (κ + 1) := by
    calc 2 ^ (ℓ / 16 + 1) = 2 * 2 ^ (ℓ / 16) := by ring
      _ < 2 * h ^ κ := by omega
      _ ≤ h * h ^ κ := Nat.mul_le_mul_right _ hh
      _ = h ^ (κ + 1) := by ring
  have h2 : 2 ^ (16 * (ℓ / 16 + 1)) < h ^ (16 * (κ + 1)) := by
    rw [mul_comm 16 (ℓ / 16 + 1), mul_comm 16 (κ + 1), pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h1 (by norm_num : (16 : ℕ) ≠ 0)
  have h3 : h ^ (16 * (κ + 1)) ≤ h ^ d := Nat.pow_le_pow_right (by omega) hd
  have h4 : 2 ^ ℓ < 2 ^ (16 * (ℓ / 16 + 1)) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- **A polynomially bounded function of `h` is below the clock** `2 ^ (ℓ / 16)`, for `d` and `h`
large. -/
theorem exists_clock {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ d₁ N₁, ∀ d, d₁ ≤ d → ∀ h, N₁ ≤ h → ∀ ℓ, h ^ d ≤ 2 ^ ℓ → f h ≤ 2 ^ (ℓ / 16) := by
  obtain ⟨c, a, hca⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨16 * (2 * a + 1 + 1), max 2 c, fun d hd h hh ℓ hℓ => ?_⟩
  have h2 : 2 ≤ h := le_trans (le_max_left _ _) hh
  have hc : c ≤ h := le_trans (le_max_right _ _) hh
  have h1 : h + 1 ≤ h ^ 2 := by nlinarith
  calc f h ≤ c * (h + 1) ^ a := hca h
    _ ≤ h * (h ^ 2) ^ a := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 a)
    _ = h ^ (2 * a + 1) := by ring
    _ ≤ 2 ^ (ℓ / 16) := pow_le_two_pow_div h2 hd hℓ

/-- **The free part is a power of `h` that bounds everything that is computed from its size**: a
polynomially bounded function of `n`, at the number `(μ + 1) h` that bounds `h` and the number of
bits of `h ^ μ`, is below `h ^ μ`. -/
theorem exists_fixed_point {ρ : ℕ → ℕ} (hρ : PolynomiallyBounded ρ) :
    ∃ μ N, 1 ≤ μ ∧ ∀ h, N ≤ h → ρ ((μ + 1) * h) ≤ h ^ μ := by
  obtain ⟨c, a, hca⟩ := polynomiallyBounded_iff_le.1 hρ
  refine ⟨a + 1, max 1 (c * (a + 3) ^ a), by omega, fun h hh => ?_⟩
  have h1 : 1 ≤ h := le_trans (le_max_left _ _) hh
  have hc : c * (a + 3) ^ a ≤ h := le_trans (le_max_right _ _) hh
  have h2 : (a + 1 + 1) * h + 1 ≤ (a + 3) * h := by nlinarith
  calc ρ ((a + 1 + 1) * h) ≤ c * ((a + 1 + 1) * h + 1) ^ a := hca _
    _ ≤ c * ((a + 3) * h) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 a)
    _ = (c * (a + 3) ^ a) * h ^ a := by rw [mul_pow]; ring
    _ ≤ h * h ^ a := Nat.mul_le_mul_right _ hc
    _ = h ^ (a + 1) := by ring

end Cslib.Complexity.TwoQueries
