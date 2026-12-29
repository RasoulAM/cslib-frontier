/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Accuracy of incremental delta-sigma converters

An incremental delta-sigma converter digitizes one sample at a time. Its integrators are reset,
the modulator runs for `N` clocks on the inputs `u 0, …, u (N - 1)`, and the sample is decoded
from the bits `y 0, …, y (N - 1)`. This file bounds the error of the decoded value for the
modulators of first and second order. The input and the bits are in units of the reference, so a
bit is `1` or `-1`. The states are real numbers, unlike the digital modulators of
`CslibFrontier.Languages.Electrical.DeltaSigma`, which are integer state machines.

Each integrator step may miss its ideal value by a bounded disturbance, and each reset may leave a
bounded residue. A leak, a gain error or incomplete settling is such a disturbance once the states
are bounded.

## Main definitions

* `Decides`: a one-bit comparator with a band of uncertainty.
* `runningTotal`, `rampMean`, `estimate`: the two-counter decoder of the second order, and the
  weighted mean of the input that it measures.

## Main results

* `abs_integrator_le`: the integrator of the first-order modulator stays bounded for every input
  within a stated range, also when the comparator is uncertain in a band around zero.
* `abs_mean_sub_mean_le`: the mean of the bits is close to the mean of the input.
* `abs_estimate_sub_rampMean_le`: at second order, the estimate from two counters (the sum of the
  bits, and the running total of that sum) is close to a weighted mean of the input. For a constant
  input this is the input itself (`rampMean_const`).

## What is assumed

The two accuracy bounds take a bound on the **last value of the last integrator** as a
hypothesis, and they are only as good as that bound. At first order `abs_integrator_le` supplies
it. At second order this file does **not** prove it: that a second-order modulator does not
overload depends on its gains and on the range of its input, and has to come from elsewhere. The
accuracy bounds do not use the comparator, so they hold for any sequence `y`.

The arguments are elementary and are derived here: a modulator is a sum, so what the bits do not
account for is what is left in the integrators.
-/

public section

namespace Cslib.Electrical.IncrementalDeltaSigma

open Finset

/-- The bit `y` is a decision of a one-bit comparator on the level `s`, with an uncertainty `θ`:
the bit has the sign of `s` when `θ < |s|`, and may have either sign otherwise. -/
@[expose] def Decides (θ s y : ℝ) : Prop := y = 1 ∧ -θ ≤ s ∨ y = -1 ∧ s ≤ θ

/-- What an integrator holds after `N` clocks is its start value and the sum of what it added, up
to the disturbances. -/
private theorem abs_sub_sub_sum_le {s g : ℕ → ℝ} {e : ℝ} {N : ℕ}
    (h : ∀ n < N, |s (n + 1) - (s n + g n)| ≤ e) : |s N - s 0 - ∑ n ∈ range N, g n| ≤ N * e := by
  rw [← sum_range_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [sub_sub] using sum_le_sum fun n hn => h n (mem_range.1 hn)

/-! ### First order -/

section FirstOrder

variable {u v y : ℕ → ℝ} {e : ℝ} {N : ℕ}

/-- **The first-order modulator does not overload.** The integrator `v` adds the input `u` and
subtracts the bit `y`, up to a disturbance of at most `e` in each clock. If the input is within
`± U` with `U + e ≤ 1`, the integrator stays within `1 + U + θ + e` once it starts there. -/
theorem abs_integrator_le {U θ : ℝ} (hU : U + e ≤ 1) (h0 : |v 0| ≤ 1 + U + θ + e)
    (hu : ∀ n < N, |u n| ≤ U) (hy : ∀ n < N, Decides θ (v n) (y n))
    (hv : ∀ n < N, |v (n + 1) - (v n + u n - y n)| ≤ e) : |v N| ≤ 1 + U + θ + e := by
  induction N with
  | zero => exact h0
  | succ N ih =>
    have hN := N.lt_succ_self
    have h1 := abs_le.1 (ih (fun n h => hu n (h.trans hN)) (fun n h => hy n (h.trans hN))
      fun n h => hv n (h.trans hN))
    have h2 := abs_le.1 (hu N hN)
    have h3 := abs_le.1 (hv N hN)
    rw [abs_le]
    rcases hy N hN with ⟨h, h4⟩ | ⟨h, h4⟩ <;> rw [h] at h3 <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Accuracy at first order.** The mean of the bits differs from the mean of the input by at most
the last value of the integrator, its first value and the `N` disturbances, divided by `N`. -/
theorem abs_mean_sub_mean_le {V ρ : ℝ} (h0 : |v 0| ≤ ρ) (hV : |v N| ≤ V)
    (hv : ∀ n < N, |v (n + 1) - (v n + u n - y n)| ≤ e) :
    |(∑ n ∈ range N, y n) / N - (∑ n ∈ range N, u n) / N| ≤ (V + ρ + N * e) / N := by
  have key := abs_sub_sub_sum_le (g := fun n => u n - y n)
    fun n hn => by simpa only [add_sub_assoc] using hv n hn
  rw [← sub_div, abs_div, Nat.abs_cast]
  gcongr
  rw [sum_sub_distrib] at key
  have h1 := abs_le.1 key
  have h2 := abs_le.1 h0
  have h3 := abs_le.1 hV
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end FirstOrder

/-! ### Second order -/

section SecondOrder

/-- The running total of the partial sums of `s` over `N` clocks: what a counter of a counter
holds. The sample `s k` counts `N - 1 - k` times. -/
@[expose] noncomputable def runningTotal (s : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, ∑ k ∈ range n, s k

/-- The mean of the input that a second-order converter measures: `u k` has the weight `N - 1 - k`,
and the weights add up to `N.choose 2`. -/
@[expose] noncomputable def rampMean (u : ℕ → ℝ) (N : ℕ) : ℝ := runningTotal u N / N.choose 2

/-- The value that is decoded from the bits `y` of `N` clocks, by two counters. Here `g` is the gain
from the input through both integrators, and `a` the gain of the bit into the second one. -/
@[expose] noncomputable def estimate (g a : ℝ) (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  (g * runningTotal y N + a * ∑ n ∈ range N, y n) / (g * N.choose 2)

private theorem sum_range_cast (N : ℕ) : ∑ n ∈ range N, (n : ℝ) = N.choose 2 := by
  rw [← Nat.cast_sum, sum_range_id, Nat.choose_two_right]

/-- For a constant input the measured mean is the input. -/
theorem rampMean_const (c : ℝ) {N : ℕ} (hN : 2 ≤ N) : rampMean (fun _ => c) N = c := by
  have h : (N.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hN).ne'
  simp only [rampMean, runningTotal, sum_const, card_range, nsmul_eq_mul]
  rw [← sum_mul, sum_range_cast, mul_div_cancel_left₀ _ h]

variable {u y z w : ℕ → ℝ} {a b c ρ₁ ρ₂ e₁ e₂ W : ℝ} {N : ℕ}

/-- **Accuracy at second order.** The first integrator `z` adds `b * (u n - y n)`, the second one
`w` adds `c * z n - a * y n`, up to disturbances of at most `e₁` and `e₂` in each clock, from start
values of at most `ρ₁` and `ρ₂`. **If the second integrator ends within `± W`** (a hypothesis: the
modulator has not overloaded), the estimate differs from the weighted mean of the input by at most
the stated bound. The part from `W` falls like `1 / N ^ 2`; the part from `e₁` does not fall,
because an error of the first integrator cannot be told from an input. -/
theorem abs_estimate_sub_rampMean_le (hb : b * c ≠ 0) (hz0 : |z 0| ≤ ρ₁) (hw0 : |w 0| ≤ ρ₂)
    (hz : ∀ n < N, |z (n + 1) - (z n + b * (u n - y n))| ≤ e₁)
    (hw : ∀ n < N, |w (n + 1) - (w n + c * z n - a * y n)| ≤ e₂) (hW : |w N| ≤ W) :
    |estimate (b * c) a y N - rampMean u N| ≤
      (W + ρ₂ + |c| * (N * ρ₁ + N.choose 2 * e₁) + N * e₂) / (|b * c| * N.choose 2) := by
  have first : ∀ n ≤ N, |z n - b * (∑ k ∈ range n, u k - ∑ k ∈ range n, y k)| ≤ ρ₁ + n * e₁ := by
    intro n hn
    have h := abs_sub_sub_sum_le fun k (hk : k < n) => hz k (hk.trans_le hn)
    rw [← mul_sum, sum_sub_distrib] at h
    have h1 := abs_le.1 h
    have h2 := abs_le.1 hz0
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have second : |∑ n ∈ range N, z n - b * (runningTotal u N - runningTotal y N)| ≤
      N * ρ₁ + N.choose 2 * e₁ := by
    have h := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun n hn => first n (mem_range.1 hn).le)
    rwa [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, ← sum_mul, sum_range_cast] at h
  have third := abs_sub_sub_sum_le (g := fun n => c * z n - a * y n)
    fun n hn => by simpa only [add_sub_assoc] using hw n hn
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at third
  have hc : |c * (∑ n ∈ range N, z n - b * (runningTotal u N - runningTotal y N))| ≤
      |c| * (N * ρ₁ + N.choose 2 * e₁) := by
    rw [abs_mul]
    gcongr
  rw [estimate, rampMean, ← mul_div_mul_left (runningTotal u N) _ hb, ← sub_div, abs_div,
    abs_mul (b * c), Nat.abs_cast]
  gcongr
  have h1 := abs_le.1 hc
  have h2 := abs_le.1 third
  have h3 := abs_le.1 hw0
  have h4 := abs_le.1 hW
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end SecondOrder

end Cslib.Electrical.IncrementalDeltaSigma
