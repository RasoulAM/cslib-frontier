/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Polynomial-versus-size dominance bounds on `ℕ`

Elementary eventual dominance inequality on `ℕ` comparing polynomials in `s + Nat.size n` (an
additive parameter plus binary bit length) against `n`.

## Main results

* `Cslib.ForMathlib.Nat.exists_poly_add_size_le`: for every `C K : ℕ`, there is a constant
  `C₀ ≥ 1` such that `C * (s + n.size + 1) ^ K ≤ n` whenever `C₀ * (s + 1) ^ K ≤ n`.

## References

* Growth threshold shapes motivated by recursive compression bounds informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
-/

public section

namespace Cslib.ForMathlib.Nat

open Filter

private theorem exists_poly_size_le_self (C K : ℕ) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → C * (n.size + 1) ^ K ≤ n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Nat.eventually_mul_pow_clog_le (C * 3 ^ K) K Nat.one_lt_two)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hsz : n.size ≤ Nat.clog 2 n + 1 :=
    Nat.size_le.mpr ((Nat.le_pow_clog Nat.one_lt_two n).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)))
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos Nat.one_lt_two (by omega)
  have h3 : n.size + 1 ≤ 3 * Nat.clog 2 n := by omega
  exact ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left h3 K)).trans_eq
    (by rw [Nat.mul_pow, Nat.mul_assoc])).trans (hN n ((le_max_left N 2).trans hn))

/-- For every `C K : ℕ`, there is a polynomial threshold constant `C₀ ≥ 1` such that
`C * (s + n.size + 1) ^ K ≤ n` whenever `C₀ * (s + 1) ^ K ≤ n`. -/
theorem exists_poly_add_size_le (C K : ℕ) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ s n : ℕ, C₀ * (s + 1) ^ K ≤ n → C * (s + n.size + 1) ^ K ≤ n := by
  obtain ⟨N₀, hN₀⟩ := exists_poly_size_le_self (C * 2 ^ K) K
  let C₀ := max (max (C * 2 ^ K) N₀) 1
  refine ⟨C₀, le_max_right _ _, fun s n hn => ?_⟩
  have h1 : 1 ≤ (s + 1) ^ K := Nat.one_le_pow K (s + 1) (Nat.succ_pos s)
  have hNle : N₀ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((Nat.le_mul_of_pos_right C₀ h1).trans hn)
  rcases le_total (s + 1) n.size with hle | hle
  · calc C * (s + n.size + 1) ^ K
        ≤ C * (2 * (n.size + 1)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
      _ = C * 2 ^ K * (n.size + 1) ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ n := hN₀ n hNle
  · calc C * (s + n.size + 1) ^ K
        ≤ C * (2 * (s + 1)) ^ K :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) K)
      _ = C * 2 ^ K * (s + 1) ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ C₀ * (s + 1) ^ K :=
          Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _))
      _ ≤ n := hn

end Cslib.ForMathlib.Nat
