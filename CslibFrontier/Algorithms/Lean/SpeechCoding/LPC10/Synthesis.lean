/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LPC10.Parameters
public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.NormalizedLattice

/-!
# The synthesis filter of the speech codec LPC-10 over many frames

The receiver of LPC-10 changes the coefficients of its synthesis filter all the time. Each decoded
filter is stable, as `Cslib.LPC10.aeval_errorFilter_ne_zero_of_value_eq` says, but this is not
enough for a filter that changes. The standard does not say how to build the filter, and this file
shows that it matters.

With the normalized lattice, the output is bounded for each bounded excitation, with the same bound
for all sequences of decoded coefficients, also after transmission errors. With the direct form,
which computes each sample from the samples before it, there is a sequence of decoded coefficients
for which the output grows without bound after a single pulse. In this example the coefficients
change at each sample, which is faster than in a receiver that changes them once in a frame or
pitch period.

## Main definitions

* `Cslib.LPC10.IsReflection`: the numbers that a receiver can use as a reflection coefficient.
* `Cslib.LPC10.alternating`: the coefficients of the example for the direct form.

## Main results

* `Cslib.LPC10.exists_abs_lattice_response_le`: the output of the normalized lattice is bounded.
* `Cslib.LPC10.exists_filter_alternating_unbounded`: the output of the direct form can grow without
  bound.

## Implementation notes

* In both results the coefficients can change at each sample. The standard does not say when a
  receiver changes them. Coefficients interpolated between decoded values are not values of the
  table, so they are not included here, but they also have magnitude at most 0.9844, and
  `Cslib.LinearPrediction.Lattice.exists_abs_response_le` applies to them.
* A coefficient can be zero, so that the filter of order 4 for unvoiced speech is included.
* The coefficients of LPC-10 have the sign opposite to that of the lattice, as for
  `Cslib.LPC10.errorFilter`. So `Cslib.LinearPrediction.Lattice.filter_response` for the
  coefficients `-k` is about `Cslib.LPC10.errorFilter k`.

## References

* [General Services Administration, *Federal Standard 1015*][FEDSTD1015], Section 3.6 for the
  coefficients and Section 3.8 (p. 8) for the synthesis filter. The results are not in the
  standard.
-/

@[expose] public section

namespace Cslib.LPC10

open LinearPrediction Polynomial

/-- The number `x` is the decoded value of a code of `RC(j + 1)`, or zero. -/
def IsReflection (j : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ (h : j < 10) (i d : ℤ), (reflectionTable ⟨j, h⟩).value i = some d ∧ x = d / 10000

/-- The coefficients of a receiver have magnitude at most 0.9844. -/
theorem IsReflection.abs_le {j : ℕ} {x : ℝ} (h : IsReflection j x) : |x| ≤ 0.9844 := by
  rcases h with rfl | ⟨h, i, d, hd, rfl⟩
  · norm_num
  · have : |(d : ℝ)| ≤ 9844 := by exact_mod_cast abs_le_of_value_eq hd
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), div_le_iff₀ (by norm_num)]
    linarith

/-- **The output of an LPC-10 receiver with the normalized lattice is bounded** for each bounded
excitation. The bound is the same for all sequences of decoded coefficients. -/
theorem exists_abs_lattice_response_le (U : ℝ) : ∃ B, ∀ (k : ℕ → ℕ → ℝ) (u : ℕ → ℝ),
    (∀ n, ∀ j < 10, IsReflection j (k n j)) → (∀ n, |u n| ≤ U) →
      ∀ n, |Lattice.response (fun n j => -k n j) u 10 0 n| ≤ B := by
  obtain ⟨B, hB⟩ := Lattice.exists_abs_response_le (κ := 0.9844) (by norm_num) 10 0 U
  exact ⟨B, fun k u hk hu => hB _ u 0 (fun n j hj => by rw [abs_neg]; exact (hk n j hj).abs_le) hu
    fun _ _ => by simp⟩

/-- Reflection coefficients that change at each sample: `RC(1)` is in turn 0.5625 and -0.5625,
`RC(2)` is -0.5625, and all others are zero. -/
noncomputable def alternating (n : ℕ) : ℕ → ℝ
  | 0 => (-1) ^ n * 0.5625
  | 1 => -0.5625
  | _ => 0

/-- The coefficients of the example are decoded values, so the output of the normalized lattice is
bounded for them. -/
theorem isReflection_alternating (n j : ℕ) : IsReflection j (alternating n j) := by
  have h : ∀ j : Fin 2, (reflectionTable (j.castLE (by norm_num))).value 5 = some 5625 ∧
      (reflectionTable (j.castLE (by norm_num))).value (-5) = some (-5625) := by decide +kernel
  match j with
  | 0 =>
    rw [alternating]
    rcases neg_one_pow_eq_or ℝ n with hn | hn <;> rw [hn]
    · exact .inr ⟨by omega, 5, 5625, (h 0).1, by norm_num⟩
    · exact .inr ⟨by omega, -5, -5625, (h 0).2, by norm_num⟩
  | 1 => exact .inr ⟨by omega, -5, -5625, (h 1).2, by norm_num [alternating]⟩
  | _ + 2 => exact .inl rfl

private theorem filter_alternating (y : ℤ → ℝ) (n : ℕ) (t : ℤ) :
    filter y t (errorFilter (alternating n) 10) =
      y t - (-1) ^ n * 0.87890625 * y (t - 1) + 0.5625 * y (t - 2) := by
  have h1 : stepUp (fun i => -alternating n i) 1 = 1 + C (-alternating n 0) * X ^ 1 := by
    simp [stepUp, stepUpOnce, reflect_one]
  have h0 (j : ℕ) : stepUp (fun i => -alternating n i) (2 + j) =
      stepUp (fun i => -alternating n i) 2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, stepUp, stepUpOnce, ih, add_comm 2 j]
      simp [alternating]
  have h : errorFilter (alternating n) 10 = monomial 0 1 + monomial 1 (-alternating n 0) +
      (-alternating n 1) • (monomial 2 1 + monomial 1 (-alternating n 0)) := by
    rw [errorFilter, h0 8, stepUp, h1, stepUpOnce, reflect_add, reflect_one, reflect_C_mul_X_pow,
      revAt_le (by norm_num)]
    simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero, smul_eq_C_mul]
  rw [h, map_add, map_add, map_smul, map_add, filter_monomial, filter_monomial, filter_monomial]
  simp only [alternating, smul_eq_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero]
  ring

private theorem pow_le_abs_of_filter_eq_zero {y : ℤ → ℝ} (h0 : y 0 = 1) (h1 : y (-1) = 0)
    (h : ∀ n : ℕ, filter y (n + 1) (errorFilter (alternating n) 10) = 0) (n : ℕ) :
    (4 / 3) ^ n ≤ |y (2 * n)| := by
  suffices H : (4 / 3) ^ n ≤ |y (2 * n)| ∧ y (2 * n) * y (2 * n - 1) ≤ 0 from H.1
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    obtain ⟨h2, h3⟩ := ih
    have e1 := h (2 * n)
    have e2 := h (2 * n + 1)
    rw [filter_alternating] at e1 e2
    rw [pow_mul, neg_one_sq, one_pow] at e1
    rw [pow_succ, pow_mul, neg_one_sq, one_pow] at e2
    push_cast at e1 e2 ⊢
    rw [show (2 * n + 1 - 1 : ℤ) = 2 * n by ring,
      show (2 * n + 1 - 2 : ℤ) = 2 * n - 1 by ring] at e1
    rw [show (2 * n + 1 + 1 - 1 : ℤ) = 2 * n + 1 by ring,
      show (2 * n + 1 + 1 - 2 : ℤ) = 2 * n by ring,
      show (2 * n + 1 + 1 : ℤ) = 2 * (n + 1) by ring] at e2
    rw [show (2 * (n + 1) - 1 : ℤ) = 2 * n + 1 by ring]
    generalize y (2 * (n + 1)) = c at *
    generalize y (2 * n + 1) = b at *
    generalize y (2 * n) = p at *
    generalize y (2 * n - 1) = q at *
    obtain rfl : b = 0.87890625 * p - 0.5625 * q := by linarith
    obtain rfl : c = -(1.3349761962890625 * p) + 0.494384765625 * q := by linarith
    rw [pow_succ]
    have h4 : (0 : ℝ) < (4 / 3) ^ n := by positivity
    rcases le_total 0 p with hp | hp
    · rw [abs_of_nonneg hp] at h2
      have hq : q ≤ 0 := by nlinarith
      exact ⟨le_abs.2 (.inr (by linarith)), mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)⟩
    · rw [abs_of_nonpos hp] at h2
      have hq : 0 ≤ q := by nlinarith
      exact ⟨le_abs.2 (.inl (by linarith)), mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (by linarith)⟩

/-- **The direct form is not bounded.** The signal `y` is the output of the direct form of order 10
for a single pulse at the time 0 and the decoded coefficients `alternating`, which change at each
sample. Each later output sample is computed from the samples before it. The output grows at least
by the factor 4/3 in every two samples. -/
theorem exists_filter_alternating_unbounded : ∃ y : ℤ → ℝ, (∀ n < 0, y n = 0) ∧ y 0 = 1 ∧
    (∀ n : ℕ, filter y (n + 1) (errorFilter (alternating n) 10) = 0) ∧
      ∀ n : ℕ, (4 / 3) ^ n ≤ |y (2 * n)| := by
  let z : ℕ → ℝ × ℝ := fun n => n.rec (1, 0) fun n p =>
    ((-1) ^ n * 0.87890625 * p.1 - 0.5625 * p.2, p.1)
  let y : ℤ → ℝ := fun n => if 0 ≤ n then (z n.toNat).1 else 0
  have hy (n : ℕ) : y n = (z n).1 := by simp [y]
  have hy' (n : ℕ) : y (n - 1) = (z n).2 := by
    cases n with
    | zero => simp [y, z]
    | succ n => rw [Nat.cast_succ, add_sub_cancel_right, hy]
  have h (n : ℕ) : filter y (n + 1) (errorFilter (alternating n) 10) = 0 := by
    rw [filter_alternating, show (n + 1 - 2 : ℤ) = n - 1 by ring, add_sub_cancel_right, hy', hy,
      ← Nat.cast_succ, hy]
    simp only [z]
    ring
  have h0 : y 0 = 1 := by simp [y, z]
  refine ⟨y, fun n hn => ite_eq_right (by omega), h0, h, pow_le_abs_of_filter_eq_zero h0 ?_ h⟩
  simp [y]

end Cslib.LPC10
