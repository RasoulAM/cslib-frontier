/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Feed-forward register for polynomial multiplication

Figure 5.1 of [Roth2006], §5.3, p. 153 sends the message coefficients in
descending degree order through a delay line. A weighted sum of the current
input and the delay contents emits each product coefficient in the same order.
-/

public section

namespace Cslib.Code.CyclicMultiplicationRegister

open Finset Polynomial

variable {R : Type*} [CommSemiring R]

/-- Delay line with the newest symbol at index zero, initially all zero. -/
def delays (r : ℕ) (input : ℕ → R) : ℕ → Fin r → R
  | 0 => 0
  | t + 1 => fun i =>
      if h : i.val = 0 then input t
      else delays r input t ⟨i.val - 1, by omega⟩

private theorem delays_apply (r : ℕ) (input : ℕ → R) (t : ℕ) (i : Fin r) :
    delays r input t i = if i.val < t then input (t - i.val - 1) else 0 := by
  induction t generalizing i with
  | zero => simp only [delays, Pi.zero_apply, Nat.not_lt_zero, ite_false]
  | succ t ih =>
    simp only [delays]
    by_cases h : i.val = 0
    · rw [dite_eq_left h, h]
      simp only [Nat.zero_lt_succ, ite_true, Nat.sub_zero, Nat.add_sub_cancel]
    · rw [dite_eq_right h, ih]
      by_cases hi : i.val < t + 1
      · rw [ite_eq_left hi]
        simp only [ite_eq_left (show i.val - 1 < t by omega)]
        congr 1
        omega
      · rw [ite_eq_right hi]
        simp only [ite_eq_right (show ¬ i.val - 1 < t by omega)]

/-- The signal at each tick is the current input or a delayed input, multiplied
by its generator tap `gᵣ, …, g₀` and summed. -/
def output (g : R[X]) (r : ℕ) (input : ℕ → R) (t : ℕ) : R :=
  ∑ i : Fin (r + 1), Fin.cases (input t) (delays r input t) i * g.coeff (r - i.val)

private theorem signal_eq (r : ℕ) (input : ℕ → R) (t : ℕ) (i : Fin (r + 1)) :
    Fin.cases (input t) (delays r input t) i =
      if i.val < t + 1 then input (t + 1 - i.val - 1) else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero, Fin.val_zero, Nat.zero_lt_succ, ite_true, Nat.sub_zero,
      Nat.add_sub_cancel]
  · simp only [Fin.cases_succ, delays_apply, Fin.val_succ, Nat.succ_lt_succ_iff,
      Nat.add_sub_add_right]

/-- Hold the message coefficients in descending order, followed by zero inputs
while the final generator taps flush. -/
def messageInput (u : R[X]) (k t : ℕ) : R :=
  if t < k then u.coeff (k - 1 - t) else 0

/-- At each of the `k+r` ticks, Figure 5.1 emits the coefficient of `u*g` at
the corresponding descending degree. The hypotheses allow either polynomial
to have leading zero coefficients. -/
theorem output_messageInput_eq_coeff {u g : R[X]} {k r t : ℕ} (ht : t < k + r)
    (hu : u.degree < k) (hg : g.natDegree ≤ r) :
    output g r (messageInput u k) t = (u * g).coeff (k + r - 1 - t) := by
  let m := k + r - 1 - t
  let a (j : ℕ) : R := if j ≤ m then u.coeff (m - j) * g.coeff j else 0
  calc
    output g r (messageInput u k) t = ∑ j ∈ range (r + 1), a j := by
      rw [output, ← Fin.sum_univ_eq_sum_range (fun j => a j) (r + 1),
        ← Equiv.sum_comp (Fin.revPerm (n := r + 1))]
      refine sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      have hIdx : r - (r - i.val) = i.val := by omega
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right, a, signal_eq, hIdx]
      by_cases hLag : r - i.val < t + 1
      · rw [ite_eq_left hLag, messageInput]
        by_cases hInput : t + 1 - (r - i.val) - 1 < k
        · rw [ite_eq_left hInput, ite_eq_left (by dsimp [m]; omega)]
          congr 2
          dsimp [m]
          omega
        · rw [ite_eq_right hInput, ite_eq_right (by dsimp [m]; omega), zero_mul]
      · rw [ite_eq_right hLag, zero_mul, ite_eq_left (by dsimp [m]; omega)]
        have hz : u.coeff (m - i.val) = 0 := by
          apply coeff_eq_zero_of_degree_lt
          refine hu.trans_le (Nat.cast_le.mpr ?_)
          dsimp [m]
          omega
        rw [hz, zero_mul]
    _ = ∑ j ∈ range (max (r + 1) (m + 1)), a j := by
      refine sum_subset (range_mono (le_max_left _ _)) fun j _ hj => ?_
      have hz : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hj; omega)
      simp only [a, hz, mul_zero, ite_self]
    _ = ∑ j ∈ range (m + 1), u.coeff (m - j) * g.coeff j := by
      have h := sum_subset (f := a) (range_mono (le_max_right (r + 1) (m + 1)))
        (fun j _ hj => ite_eq_right (by rw [mem_range] at hj; omega))
      rw [← h]
      exact sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = (u * g).coeff m := by
      rw [mul_comm u g, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact sum_congr rfl fun j _ => mul_comm _ _

end Cslib.Code.CyclicMultiplicationRegister
