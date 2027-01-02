/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.RestartBudget
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Isolation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# A polynomial-time restart test for OCT

Compare the full threshold with the available fuel on a deterministic multitape machine.
Powers of two and the binomial coefficient stay in binary. For the block length, converting
the binary quotient back to unary is safe because the block has at most `k + 1` elements.

## Main results

* `Cslib.Complexity.OCT.Isolation.grid_le_budget` relates the cubic grid to the isolation budget.
* `Cslib.Complexity.OCT.Isolation.budget_le_exp_log_sq` gives a uniform bound for restarts.
* `Cslib.Complexity.OCT.computableInPolyTime_restartTest` certifies the exact comparison.

## References

Adapted from SiliconRaven's [OCT/TapeGuard.lean][original] and [OCT/Envelope.lean][envelope].

[envelope]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Envelope.lean

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeGuard.lean
-/

public section

namespace Cslib.Complexity.OCT

/-- A common budget for a cubic grid and the associated family of isolating weights. -/
@[expose] def Isolation.budget (c k : ℕ) :=
  2 + c * (k + 1) ^ 3 + 2 ^ (13 * Isolation.width c k * (Isolation.width c k + 1))

/-- A single budget covers both the grid length and the isolation bound. -/
theorem Isolation.grid_le_budget {c k L : ℕ} (h : L ≤ c * (k + 1) ^ 3) :
    L ≤ Isolation.budget c k ∧ Isolation.bound L ≤ Isolation.budget c k := by
  have hb := Isolation.bound_le (Isolation.width_spec h)
  unfold Isolation.budget
  omega

open Real in
/-- For a fixed cubic grid coefficient the isolation budget grows at most as the
exponential of a constant times the squared logarithm of the parameter. -/
theorem Isolation.budget_le_exp_log_sq (c : ℕ) :
    ∃ A : ℝ, ∀ k : ℕ, (Isolation.budget c k : ℝ) ≤ exp (A * log ((k : ℝ) + 3) ^ 2) := by
  let z := (Nat.clog 2 (c + 2) : ℝ) + 10
  refine ⟨13 * z ^ 2 + 1, fun k => ?_⟩
  let v := Isolation.width c k
  let n := 13 * v * (v + 1)
  let x := log ((k : ℝ) + 3)
  have hx : 1 ≤ x := (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_one_lt_three])
  have hv : v ≤ n := by
    unfold n
    nlinarith only [Nat.zero_le v]
  have hall : Isolation.budget c k ≤ 2 ^ (n + 1) := by
    have hw := Isolation.width_spec (c := c) (k := k) le_rfl
    rw [Nat.add_comm _ 2] at hw
    exact (Nat.add_le_add_right (hw.trans (Nat.pow_le_pow_right (by decide) hv)) (2 ^ n)).trans
      (by rw [pow_succ, Nat.mul_two])
  have hv' : (v : ℝ) + 1 ≤ z * x := by
    have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (c + 2))) hx
    have hclog : (Nat.clog 2 (k + 2) : ℝ) ≤ 3 * x := by
      have h := Nat.clog_le_two_mul_logb (by decide : 1 < 2) (by omega : 2 ≤ k + 2)
      rw [Real.logb] at h
      push_cast at h
      have hl : log ((k : ℝ) + 2) ≤ x := log_le_log (by positivity) (by linarith)
      rw [← mul_div_assoc, le_div_iff₀ (log_pos (by norm_num))] at h
      have h2 : 2 ≤ 3 * log 2 := by linarith only [Real.log_two_gt_d9]
      linarith only [h, hl, mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (k + 2)))]
    unfold v Isolation.width z
    cast_linarith only [hh, hclog, hx]
  have hn : (↑(n + 1) : ℝ) ≤ (13 * z ^ 2 + 1) * x ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hv' 2
    unfold n
    cast_nlinarith only [hx, hsq, Nat.cast_nonneg (α := ℝ) v]
  calc
    _ ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hall
    _ ≤ exp 1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = exp (↑(n + 1) : ℝ) := by rw [← exp_natCast_mul, mul_one]
    _ ≤ _ := exp_le_exp.mpr hn

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Operands of the restart test for a single schedule index. -/
structure RestartInput where
  /-- The deletion budget. -/
  k : ℕ
  /-- The encoded instance length. -/
  inputLength : ℕ
  /-- The coefficient in the cubic bound on the isolation grid. -/
  c : ℕ
  /-- The schedule index used to determine the block length. -/
  index : ℕ
  /-- The available fuel, compared inclusively with the threshold. -/
  fuel : ℕ

/-- The right-associated framed tuple `(k, inputLength, c, index, fuel)`, all five fields unary. -/
enc_structure encRestartInput : RestartInput where
  k : encUnary,
  inputLength : encUnary,
  c : encUnary,
  index : encUnary,
  fuel : encUnary

-- The four delimiters and the unary words agree with the original packed operands.
private example (x : RestartInput) :
    encRestartInput x =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (x.k, x.inputLength, x.c, x.index, x.fuel) := rfl

/-- Compute the unary block size without writing the exponential denominator in unary. -/
theorem computableInPolyTime_block :
    ComputableInPolyTime (fun x : RestartInput => Rates.block (x.k + 1) x.index)
      encRestartInput encUnary := by
  have hm : ComputableInPolyTime (fun x : RestartInput => x.k + 1)
      encRestartInput encUnary := by polytime
  have hq : ComputableInPolyTime (fun x : RestartInput => Rates.block (x.k + 1) x.index)
      encRestartInput encNat := by
    simp only [Rates.block, Nat.ceilDiv_eq_add_pred_div]
    polytime
  apply (binary_min_unary' hm hq).of_enc_eq
  intro x
  exact congrArg encUnary (min_eq_right (Rates.block_bounds (i := x.index)
    (Nat.succ_pos x.k)).2.1).symm

/-- A deterministic multitape machine decides whether the full restart threshold fits the fuel
in time polynomial in the length of the five encoded operands. -/
theorem computableInPolyTime_restartTest :
    ComputableInPolyTime (fun x : RestartInput => decide
      (Resources.base x.k x.inputLength (Isolation.budget x.c x.k) x.index ≤ x.fuel))
      encRestartInput encBool := by
  have hb := computableInPolyTime_block
  have hw : ComputableInPolyTime (fun x : RestartInput => Isolation.width x.c x.k)
      encRestartInput encUnary := by
    unfold Isolation.width
    polytime
  simp only [Resources.base, Dimension.d, Isolation.budget, pow_two]
  apply binary_le'
  · polytime
  · polytime

end Cslib.Complexity.OCT
