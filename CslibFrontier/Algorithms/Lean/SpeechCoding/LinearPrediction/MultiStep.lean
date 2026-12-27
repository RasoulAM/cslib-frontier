/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.SpeechCoding.LinearPrediction.Levinson
import CslibFrontier.Foundations.Analysis.InnerProductSpace.LeastSquares
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Linear prediction several steps ahead

The prediction of `x (n + s)` from the `m` values `x n, …, x (n - m + 1)` of a stationary sequence
is `filter x n P` for a polynomial `P` of degree less than `m`. It is optimal exactly if `P`
solves the normal equations `∑ k, P.coeff k * r (j - k) = r (s + j)` for `j < m`.

`multiStep r s m` finds such a `P` without solving a linear system. One more value is added to the
memory by combining the predictor from the older values, which looks one step further ahead, with
the one-step prediction error filter of the Levinson-Durbin recursion. The number `s` of steps can
be any integer; for `s ≤ 0` the predicted value may be in the memory.

## Main definitions

* `Cslib.LinearPrediction.multiStep`: the predictor of the recursion.

## Main results

* `Cslib.LinearPrediction.degree_multiStep_lt`: it only uses the memory.
* `Cslib.LinearPrediction.HasAutocorrelation.filter_multiStep`: it solves the normal equations.
* `Cslib.LinearPrediction.HasAutocorrelation.forall_norm_sub_filter_le_iff`: the normal equations.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_multiStep_le`: the recursion gives an
  optimal predictor for every number of steps and every memory, also if the autocorrelation matrix
  is singular.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_sq`: the mean squared error.
* `Cslib.LinearPrediction.HasAutocorrelation.norm_sub_filter_multiStep_one_sq`: one step ahead, it
  is the error of the Levinson-Durbin recursion.

## References

* [A. Gersho, R. M. Gray, *Vector Quantization and Signal Compression*][GershoGray1992], Problems
  4.5 and 4.14, pp. 126, 128-129.
-/

public section

open Polynomial
open scoped InnerProductSpace

namespace Cslib.LinearPrediction

/-- A predictor of the value `s` steps ahead from the `m` newest values. The step of the recursion
adds the newest value to the memory. It combines the predictor from the `m` older values, which
looks `s + 1` steps ahead, with the prediction error filter for the newest value. If the error of
that filter is zero, then the quotient is zero by convention, and the newest value is not used. -/
@[expose] noncomputable def multiStep {K : Type*} [Field K] (r : ℤ → K) : ℤ → ℕ → K[X]
  | _, 0 => 0
  | s, m + 1 => X * multiStep r (s + 1) m +
      C ((r s - filter r (-1) (multiStep r (s + 1) m)) / (levinson r m).error) * (levinson r m).poly

/-- The predictor uses only the `m` newest values. -/
theorem degree_multiStep_lt {K : Type*} [Field K] (r : ℤ → K) (s : ℤ) (m : ℕ) :
    (multiStep r s m).degree < m := by
  induction m generalizing s with
  | zero => simp [multiStep]
  | succ m ih =>
    rw [multiStep, degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [coeff_add, coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_degree_lt ((ih _).trans_le
      (by exact_mod_cast Nat.le_of_succ_le_succ hk)), coeff_eq_zero_of_natDegree_lt
      ((natDegree_levinson_le r m).trans_lt hk), mul_zero, add_zero]

/-- The predictor from the newest value alone. -/
private example (r : ℤ → ℝ) (s : ℤ) : multiStep r s 1 = C (r s / r 0) := by
  simp [multiStep, levinson]

namespace HasAutocorrelation

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℤ → E} {r : ℤ → ℝ}

private theorem inner_sub_filter (h : HasAutocorrelation x r) (n s j : ℤ) (P : ℝ[X]) :
    ⟪x (n + s) - filter x n P, x (n - j)⟫_ℝ = r (s + j) - filter r j P := by
  rw [inner_sub_left, h.inner_filter, h]; congr 2; ring

/-- **The normal equations for a prediction `s` steps ahead**: the predictor `P` with memory `m` is
optimal exactly if it solves them. -/
theorem forall_norm_sub_filter_le_iff (h : HasAutocorrelation x r) (n s : ℤ) {P : ℝ[X]} {m : ℕ}
    (hP : P.degree < m) :
    (∀ Q : ℝ[X], Q.degree < m → ‖x (n + s) - filter x n P‖ ≤ ‖x (n + s) - filter x n Q‖) ↔
      ∀ j < m, filter r j P = r (s + j) := by
  have hf := ForMathlib.Matrix.forall_norm_sub_sum_le_iff (𝕜 := ℝ) (y := x (n + s))
    (v := fun k : Fin m => x (n - (k : ℕ))) (a := fun k => P.coeff k)
  rw [ForMathlib.Matrix.gram_mulVec_eq_iff, ← filter_eq_sum_fin x n hP] at hf
  constructor
  · intro ho j hj
    have := hf.1 (fun b => ?_) ⟨j, hj⟩
    · rw [real_inner_comm, h.inner_sub_filter] at this
      exact (sub_eq_zero.1 this).symm
    · -- every choice of coefficients comes from a polynomial
      have := ho _ (ofFn_degree_lt b)
      rw [filter_eq_sum_fin x n (ofFn_degree_lt b)] at this
      simpa only [ofFn_coeff_eq_val_of_lt b (Fin.is_lt _)] using this
  · intro hn Q hQ
    rw [filter_eq_sum_fin x n hQ]
    refine hf.2 (fun j => ?_) _
    rw [real_inner_comm, h.inner_sub_filter, hn j j.isLt, sub_self]

/-- The recursion solves the normal equations. -/
theorem filter_multiStep (h : HasAutocorrelation x r) (s : ℤ) (m : ℕ) :
    ∀ j < m, filter r j (multiStep r s m) = r (s + j) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    obtain ⟨hn, ho⟩ := h.levinson_spec m
    intro j hj
    rw [multiStep, map_add, filter_X_mul, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    rcases j with - | j
    · rw [Nat.cast_zero, zero_sub, add_zero, filter_zero_levinson h.even]
      by_cases h0 : (levinson r m).error = 0
      · -- the newest value is a combination of the older ones, up to a vector of norm zero
        have hz : ‖filter x 0 (levinson r m).poly‖ = 0 := by rw [← sq_eq_zero_iff, hn, h0]
        have hi : ⟪x (-1 + (s + 1)) - filter x (-1) (multiStep r (s + 1) m),
            filter x 0 (levinson r m).poly⟫_ℝ = 0 := inner_eq_zero_of_right _ hz
        rw [filter_eq_sum_range x 0 (Nat.lt_succ_of_le (natDegree_levinson_le r m)), inner_sum,
          Finset.sum_range_succ', Finset.sum_eq_zero fun k hk => ?_, zero_add, coeff_zero_levinson,
          one_smul, show (0 : ℤ) - (0 : ℕ) = -1 - (-1) by simp, h.inner_sub_filter] at hi
        · rw [h0, mul_zero, add_zero]
          rw [show s + 1 + -1 = s by ring] at hi
          exact (sub_eq_zero.1 hi).symm
        · rw [real_inner_smul_right, show (0 : ℤ) - (k + 1 : ℕ) = -1 - (k : ℤ) by push_cast; ring,
            h.inner_sub_filter, ih _ k (Finset.mem_range.1 hk), sub_self, mul_zero]
      · field_simp; ring
    · rw [ho _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩), mul_zero, add_zero,
        show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, ih _ j (by omega)]
      congr 1; push_cast; ring

/-- **The recursion gives an optimal predictor** for every number `s` of steps and every memory
`m`. -/
theorem norm_sub_filter_multiStep_le (h : HasAutocorrelation x r) (n s : ℤ) {m : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree < m) :
    ‖x (n + s) - filter x n (multiStep r s m)‖ ≤ ‖x (n + s) - filter x n Q‖ :=
  (h.forall_norm_sub_filter_le_iff n s (degree_multiStep_lt r s m)).2 (h.filter_multiStep s m) Q hQ

/-- **The mean squared error** of every predictor that solves the normal equations. -/
theorem norm_sub_filter_sq (h : HasAutocorrelation x r) (n s : ℤ) {P : ℝ[X]} {m : ℕ}
    (hP : P.degree < m) (hn : ∀ j < m, filter r j P = r (s + j)) :
    ‖x (n + s) - filter x n P‖ ^ 2 = r 0 - filter r (-s) P := by
  have h0 : ⟪x (n + s) - filter x n P, filter x n P⟫_ℝ = 0 := by
    rw [filter_eq_sum_fin x n hP, inner_sum, ← filter_eq_sum_fin x n hP]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [real_inner_smul_right, h.inner_sub_filter, hn k k.isLt, sub_self, mul_zero]
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, h0, sub_zero]
  have := h.inner_sub_filter n s (-s) P
  rwa [sub_neg_eq_add, add_neg_cancel] at this

/-- **One step ahead, the recursion has the error of the Levinson-Durbin recursion.** -/
theorem norm_sub_filter_multiStep_one_sq (h : HasAutocorrelation x r) (n : ℤ) (m : ℕ) :
    ‖x (n + 1) - filter x n (multiStep r 1 m)‖ ^ 2 = (levinson r m).error := by
  -- a predictor `Q` belongs to the prediction error filter `1 - X * Q`
  have hf (Q : ℝ[X]) : filter x (n + 1) (1 - X * Q) = x (n + 1) - filter x n Q := by
    rw [map_sub, filter_X_mul, add_sub_cancel_right, ← monomial_zero_one, filter_monomial]; simp
  have hL : (levinson r m).poly = 1 - X * -(levinson r m).poly.divX := by
    conv_lhs => rw [← X_mul_divX_add (levinson r m).poly, coeff_zero_levinson]
    rw [C_1]; ring
  have hd : (-(levinson r m).poly.divX).degree < m := by
    rw [degree_neg, degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_divX, coeff_eq_zero_of_natDegree_lt
      ((natDegree_levinson_le r m).trans_lt (Nat.lt_succ_of_le hk))]
  have h₁ := h.norm_sub_filter_multiStep_le n 1 hd
  have h₂ := h.norm_filter_levinson_le (n + 1) (B := 1 - X * multiStep r 1 m) (m := m)
    (natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
      obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_one, ite_eq_right (by omega), coeff_eq_zero_of_degree_lt
        ((degree_multiStep_lt r 1 m).trans_le (by exact_mod_cast Nat.le_of_lt_succ hk)), sub_zero])
    (by simp)
  rw [← hf, ← hf, ← hL] at h₁
  rw [← hf, le_antisymm h₁ h₂, (h.levinson_spec m).1]

end HasAutocorrelation

end Cslib.LinearPrediction
