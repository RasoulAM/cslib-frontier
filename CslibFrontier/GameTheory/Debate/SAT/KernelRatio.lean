/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Successive kernel terms in the configuration model

For the even weights in Lemma A.3 we use recurrence (8) of
[HeckettCostaWaldchen2026, p. 36]. For the odd weights in the singleton boundary
estimate (E2), we derive a separate recurrence for an upper bound on each size's
contribution to the expectation. The paper treats three ranges separately on pp. 33 to 34.

## Main definitions

* `kernelTerm`
* `kernelNum`
* `kernelDen`
* `singletonMajorant`

## Main results

* `kernelTerm_succ`
* `singletonMajorant_succ`
* `kernelDen_pos`
* `kernelTerm_nonneg`
* `singletonMajorant_nonneg`
* `singletonMajorant_zero`

## References

* [HeckettCostaWaldchen2026, A.4 and A.6, (8), pp. 33 to 36]
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset

noncomputable section

variable {N t : ℕ}

/-- Expected number of kernel vectors of weight 2t on one side of the configuration. -/
@[expose] def kernelTerm (N t : ℕ) : ℚ :=
  (N.choose (2 * t) : ℚ) * N.choose (3 * t) * 27 ^ t / (3 * N).choose (6 * t)

/-- Integer numerator in equation (8) on p. 36. -/
@[expose] def kernelNum (N t : ℕ) : ℕ :=
  let b := N - 3 * t
  36 * (6 * t + 1) * (6 * t + 5) * b * (b - 1) * (b - 2)

/-- Integer denominator in equation (8) on p. 36. -/
@[expose] def kernelDen (N t : ℕ) : ℕ :=
  let a := 3 * (N - 2 * t)
  (t + 1) * (a - 1) * (a - 2) * (a - 4) * (a - 5)

/-- The recurrence denominator is positive when at least two slots remain after `2t`. -/
theorem kernelDen_pos (ht : 2 * t + 2 ≤ N) : 0 < kernelDen N t := by
  unfold kernelDen
  dsimp
  repeat' first | apply Nat.mul_pos | omega

/-- Every even-weight contribution is nonnegative. -/
theorem kernelTerm_nonneg (N t : ℕ) : 0 ≤ kernelTerm N t := by
  unfold kernelTerm
  positivity

private theorem next_choose {n k : ℕ} (hk : k ≤ n) :
    (n.choose (k + 1) : ℚ) = n.choose k * ((n : ℚ) - k) / (k + 1) := by
  apply (eq_div_iff (by positivity : (k : ℚ) + 1 ≠ 0)).2
  rw [← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k

private theorem three_choose {n k : ℕ} (hk : k + 3 ≤ n) :
    (n.choose (k + 3) : ℚ) = n.choose k *
      ((n : ℚ) - k) * (n - k - 1) * (n - k - 2) / ((k + 1) * (k + 2) * (k + 3)) := by
  rw [next_choose (show k + 2 ≤ n by omega), next_choose (show k + 1 ≤ n by omega),
    next_choose (show k ≤ n by omega)]
  push_cast
  field_simp
  ring

private theorem block {n k : ℕ} (hk : k + 1 ≤ n) :
    ((n.choose (k + 1) : ℚ) / (3 * n).choose (3 * (k + 1))) =
      (n.choose k : ℚ) / (3 * n).choose (3 * k) *
      ((3 * k + 1) * (3 * k + 2) / ((3 * (n - k : ℚ) - 1) * (3 * (n - k : ℚ) - 2))) := by
  rw [show 3 * (k + 1) = 3 * k + 3 by omega, three_choose (show 3 * k + 3 ≤ 3 * n by omega),
    next_choose (show k ≤ n by omega)]
  push_cast
  have hp : (k : ℚ) + 1 ≤ n := by exact_mod_cast hk
  have h1 : (0 : ℚ) < 3 * (n - k : ℚ) - 2 := by linarith
  have h2 : (0 : ℚ) < 3 * (n - k : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < (n - k : ℚ) := by linarith
  have hc : 0 < ((3 * n).choose (3 * k) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 * k ≤ 3 * n)
  rw [show 3 * (n : ℚ) - 3 * k = 3 * (n - k) by ring]
  field_simp

private theorem kernel_eq (N t : ℕ) :
    kernelTerm N t = ((N.choose (2 * t) : ℚ) / (3 * N).choose (3 * (2 * t))) *
      N.choose (3 * t) * 27 ^ t := by
  unfold kernelTerm
  rw [show 3 * (2 * t) = 6 * t by omega]
  ring

/-- The recurrence holds across the last nonzero term. After it, the next count
and the final falling factor of the numerator vanish. -/
theorem kernelTerm_succ (N t : ℕ) :
    kernelTerm N (t + 1) * kernelDen N t = kernelTerm N t * kernelNum N t := by
  by_cases ht : 3 * (t + 1) ≤ N
  case neg =>
    simp [kernelTerm, kernelNum, Nat.choose_eq_zero_of_lt (lt_of_not_ge ht),
      show N - 3 * t - 2 = 0 by omega]
  apply (eq_div_iff (by exact_mod_cast (kernelDen_pos (show 2 * t + 2 ≤ N by omega)).ne')).mp
  rw [kernel_eq, kernel_eq, show 2 * (t + 1) = 2 * t + 1 + 1 by omega,
    block (show 2 * t + 1 + 1 ≤ N by omega), block (show 2 * t + 1 ≤ N by omega),
    show 3 * (t + 1) = 3 * t + 3 by omega, three_choose (show 3 * t + 3 ≤ N by omega),
    pow_succ]
  unfold kernelNum kernelDen
  dsimp only
  push_cast [Nat.cast_sub (show 2 * t ≤ N by omega),
    Nat.cast_sub (show 3 * t ≤ N by omega),
    Nat.cast_sub (show 1 ≤ N - 3 * t by omega),
    Nat.cast_sub (show 2 ≤ N - 3 * t by omega),
    Nat.cast_sub (show 1 ≤ 3 * (N - 2 * t) by omega),
    Nat.cast_sub (show 2 ≤ 3 * (N - 2 * t) by omega),
    Nat.cast_sub (show 4 ≤ 3 * (N - 2 * t) by omega),
    Nat.cast_sub (show 5 ≤ 3 * (N - 2 * t) by omega)]
  generalize (N.choose (2 * t) : ℚ) / (3 * N).choose (3 * (2 * t)) = u
  generalize (N.choose (3 * t) : ℚ) = v
  generalize (27 : ℚ) ^ t = w
  rw [show 3 * ((N : ℚ) - (2 * t + 1)) - 1 = 3 * (N - 2 * (t : ℚ)) - 4 by ring,
    show 3 * ((N : ℚ) - (2 * t + 1)) - 2 = 3 * (N - 2 * (t : ℚ)) - 5 by ring]
  generalize 3 * ((N : ℚ) - 2 * t) = a
  generalize (N : ℚ) - 3 * t = b
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [show 3 * (2 * (t : ℚ) + 1) + 1 = 2 * (3 * t + 2) by ring,
    show 3 * (2 * (t : ℚ)) + 2 = 2 * (3 * t + 1) by ring,
    show 3 * (2 * (t : ℚ) + 1) + 2 = 6 * t + 5 by ring,
    show 3 * (2 * (t : ℚ)) + 1 = 6 * t + 1 by ring]
  field_simp
  ring

/-- Majorant for the singleton-boundary contribution of sets of size `2*t+1`.
Pascal's identity combines the two possible occupancies of the odd column. -/
@[expose] def singletonMajorant (N t : ℕ) : ℚ :=
  ((N.choose (2 * t + 1) : ℚ) / (3 * N).choose (3 * (2 * t + 1))) *
    N.choose (3 * t + 1) * 27 ^ t * (9 * N)

/-- The singleton majorant is nonnegative for every weight. -/
theorem singletonMajorant_nonneg (N t : ℕ) : 0 ≤ singletonMajorant N t := by
  unfold singletonMajorant
  positivity

private theorem singleton_cancel (u v w z a b t : ℚ) (ht : 0 ≤ t) :
    u * ((3 * (2 * t + 1) + 1) * (3 * (2 * t + 1) + 2) / ((a - 1) * (a - 2))) *
      ((3 * (2 * t + 2) + 1) * (3 * (2 * t + 2) + 2) / ((a - 4) * (a - 5))) *
      (v * b * (b - 1) * (b - 2) / ((3 * t + 1 + 1) * (3 * t + 1 + 2) * (3 * t + 1 + 3))) *
      (w * 27) * z =
    u * v * w * z * (36 * (6 * t + 5) * (6 * t + 7) * b * (b - 1) * (b - 2) /
      ((t + 1) * (a - 1) * (a - 2) * (a - 4) * (a - 5))) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [show 3 * (2 * t + 2) + 2 = 2 * (3 * t + 1 + 3) by ring,
    show 3 * (2 * t + 1) + 1 = 2 * (3 * t + 1 + 1) by ring,
    show 3 * (2 * t + 2) + 1 = 6 * t + 7 by ring,
    show 3 * (2 * t + 1) + 2 = 6 * t + 5 by ring,
    show 3 * t + 1 + 2 = 3 * (t + 1) by ring]
  field_simp
  ring

/-- Consecutive odd sizes, cancelling three factors in the binomial ratios. -/
theorem singletonMajorant_succ (N t : ℕ) :
    let a := 3 * ((N : ℚ) - (2 * t + 1))
    let b := (N : ℚ) - (3 * t + 1)
    singletonMajorant N (t + 1) = singletonMajorant N t *
      (36 * (6 * t + 5) * (6 * t + 7) * b * (b - 1) * (b - 2) /
        ((t + 1) * (a - 1) * (a - 2) * (a - 4) * (a - 5))) := by
  dsimp only [singletonMajorant]
  by_cases ht : N < 3 * t + 4
  · rw [Nat.choose_eq_zero_of_lt (show N < 3 * (t + 1) + 1 by omega)]
    by_cases h : N < 3 * t + 1
    · simp [Nat.choose_eq_zero_of_lt h]
    have he : N = 3 * t + 1 ∨ N = 3 * t + 2 ∨ N = 3 * t + 3 := by omega
    rcases he with rfl | rfl | rfl <;> push_cast <;> ring
  rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by omega,
    block (show 2 * t + 1 + 1 + 1 ≤ N by omega), block (show 2 * t + 1 + 1 ≤ N by omega),
    show 3 * (t + 1) + 1 = 3 * t + 1 + 3 by omega,
    three_choose (show 3 * t + 1 + 3 ≤ N by omega), pow_succ]
  push_cast
  rw [show 3 * ((N : ℚ) - (2 * t + 2)) - 1 = 3 * (N - (2 * (t : ℚ) + 1)) - 4 by ring,
    show 3 * ((N : ℚ) - (2 * t + 2)) - 2 = 3 * (N - (2 * (t : ℚ) + 1)) - 5 by ring]
  exact singleton_cancel _ _ _ _ _ _ _ (by positivity)

/-- The initial singleton majorant, including the empty case. -/
theorem singletonMajorant_zero (N : ℕ) :
    singletonMajorant N 0 = 18 * (N : ℚ)^2 / ((3 * N - 1) * (3 * N - 2)) := by
  obtain rfl | hn := Nat.eq_zero_or_pos N
  · norm_num [singletonMajorant]
  simp only [singletonMajorant, mul_zero, zero_add, pow_zero, mul_one]
  rw [show (3 * N).choose 3 = (3 * N).choose (0 + 3) by rfl,
    three_choose (show 0 + 3 ≤ 3 * N by omega), Nat.choose_zero_right, Nat.choose_one_right]
  push_cast
  have hp : (0 : ℚ) < N := by exact_mod_cast hn
  field_simp
  ring

end

end Cslib.GameTheory.Debate.SAT
