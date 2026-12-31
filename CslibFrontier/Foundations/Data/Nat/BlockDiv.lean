/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Block division, remainder, and low-bit mask arithmetic

This module collects arithmetic lemmas for decomposing natural numbers into `w`-sized blocks,
stepping quotient and remainder at `M + 1`, bounding masked integers `2 ^ T - 1 < 2 ^ w`, and
testing bits of `x &&& (2 ^ T - 1)`.

## Main results

* `Cslib.ForMathlib.Nat.mul_pred_add`, `Cslib.ForMathlib.Nat.div_mod_of_mul_le_lt`,
  `Cslib.ForMathlib.Nat.div_mod_lt_of_lt_mul`, `Cslib.ForMathlib.Nat.div_ne_of_mul_le`,
  `Cslib.ForMathlib.Nat.div_mod_add_one_of_lt`, `Cslib.ForMathlib.Nat.div_mod_add_one_of_eq`,
  `Cslib.ForMathlib.Nat.div_mod_add_tail`: block quotient and remainder identities.
* `Cslib.ForMathlib.Nat.two_pow_sub_one_lt_two_pow`,
  `Cslib.ForMathlib.Nat.testBit_and_two_pow_sub_one_lt`,
  `Cslib.ForMathlib.Nat.testBit_and_two_pow_sub_one_ge`: low-bit mask bounds and bit tests.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- Exact arithmetic identity `w * (L - 1) + w = w * L` when `1 ≤ L`. -/
theorem mul_pred_add (w L : ℕ) (h : 1 ≤ L) : w * (L - 1) + w = w * L := by
  rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]

/-- Exact quotient and remainder of `q` when `w * k ≤ q < w * k + w`. -/
theorem div_mod_of_mul_le_lt {w k q : ℕ} (hlo : w * k ≤ q) (hhi : q < w * k + w) :
    q / w = k ∧ q % w = q - w * k := by
  have hr : q - w * k < w := by omega
  have hw0 : 0 < w := by omega
  have hq : w * k + (q - w * k) = q := by omega
  refine ⟨?_, ?_⟩
  · rw [← hq, Nat.mul_add_div hw0, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [← hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.add_sub_cancel_left]

/-- Decompose `q < w * n` into quotient, remainder, and Euclidean product identity. -/
theorem div_mod_lt_of_lt_mul {w n q : ℕ} (hq : q < w * n) :
    q / w < n ∧ q % w < w ∧ q / w * w + q % w = q := by
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hq
    exact Nat.not_lt_zero _ hq
  exact ⟨(Nat.div_lt_iff_lt_mul hw0).mpr (Nat.mul_comm w n ▸ hq), Nat.mod_lt q hw0,
    by rw [Nat.mul_comm, Nat.div_add_mod]⟩

/-- If `w * n ≤ q` and `i < n` (`0 < w`), then `q / w ≠ i`. -/
theorem div_ne_of_mul_le {w n i q : ℕ} (hw : 0 < w) (hi : i < n) (hq : w * n ≤ q) :
    q / w ≠ i := by
  intro heq
  have hm := Nat.mul_le_mul_right w hi
  rw [Nat.add_one_mul, Nat.mul_comm i w, ← heq] at hm
  rw [Nat.mul_comm w n] at hq
  have := Nat.div_add_mod q w
  have := Nat.mod_lt q hw
  omega

/-- Exact quotient and remainder of `M + 1` when `M % w < w - 1`. -/
theorem div_mod_add_one_of_lt {w M : ℕ} (ht : M % w < w - 1) :
    (M + 1) / w = M / w ∧ (M + 1) % w = M % w + 1 := by
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h] at ht
    exact Nat.not_lt_zero _ ht
  have hdm : M + 1 = w * (M / w) + (M % w + 1) :=
    ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) (Nat.div_add_mod M w))).symm
  refine ⟨?_, ?_⟩
  · rw [hdm, Nat.mul_add_div hw0, Nat.div_eq_of_lt (by omega : M % w + 1 < w), Nat.add_zero]
  · rw [hdm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Exact quotient and remainder of `M + 1` when `M % w = w - 1` (`1 ≤ w`). -/
theorem div_mod_add_one_of_eq {w M : ℕ} (hw : 1 ≤ w) (ht : M % w = w - 1) :
    (M + 1) / w = M / w + 1 ∧ (M + 1) % w = 0 := by
  have hdm := Nat.div_add_mod M w
  have heq : M + 1 = (M / w + 1) * w := by
    rw [Nat.add_one_mul, Nat.mul_comm (M / w) w]
    omega
  rw [heq, Nat.mul_div_left _ hw, Nat.mul_mod_left]
  exact ⟨rfl, rfl⟩

/-- Exact quotient, shifted quotient, remainder identity, and remainder bound in the upper
`+ w` tail band. -/
theorem div_mod_add_tail {w M q : ℕ} (hw : 0 < w)
    (hle : w * (M / w) + w ≤ q) (hq : q < M + w) :
    q / w = M / w + 1 ∧ (q - w) / w = M / w ∧
      q % w = (q - w) % w ∧ q % w < M % w := by
  have hdm := Nat.div_add_mod M w
  have hMT := Nat.mod_lt M hw
  have hm1 : w * (M / w + 1) = w * (M / w) + w := Nat.mul_succ _ _
  have hm2 : w * (M / w + 1 + 1) = w * (M / w + 1) + w := Nat.mul_succ _ _
  obtain ⟨hqdiv, _⟩ := div_mod_of_mul_le_lt (hm1 ▸ hle) (hm2 ▸ by omega)
  obtain ⟨hqdiv', _⟩ := div_mod_of_mul_le_lt (by omega : w * (M / w) ≤ q - w)
    (by omega : q - w < w * (M / w) + w)
  have hq_dm : w * (M / w + 1) + q % w = q := hqdiv ▸ Nat.div_add_mod q w
  exact ⟨hqdiv, hqdiv', Nat.mod_eq_sub_mod (by omega), by omega⟩

/-- `2 ^ T - 1 < 2 ^ w` whenever `T ≤ w`. -/
theorem two_pow_sub_one_lt_two_pow {T w : ℕ} (h : T ≤ w) : 2 ^ T - 1 < 2 ^ w :=
  (Nat.sub_lt (Nat.two_pow_pos T) Nat.one_pos).trans_le (Nat.pow_le_pow_right Nat.two_pos h)

/-- Bit `r` of `x &&& (2 ^ T - 1)` when `r < T`. -/
theorem testBit_and_two_pow_sub_one_lt (x T r : ℕ) (hr : r < T) :
    (x &&& (2 ^ T - 1)).testBit r = x.testBit r := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hr, Bool.and_true]

/-- Bit `r` of `x &&& (2 ^ T - 1)` when `T ≤ r`. -/
theorem testBit_and_two_pow_sub_one_ge (x T r : ℕ) (hr : T ≤ r) :
    (x &&& (2 ^ T - 1)).testBit r = false := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.not_lt_of_ge hr),
    Bool.and_false]

end Cslib.ForMathlib.Nat

end
