/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.Radix
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith

/-!
# Bitwise and shift identities for radix-`2 ^ w` expansions

Reusable `Nat.ofDigits` identities for complementation, bit lookup, bitwise operations, and
limbwise constant shifts in base `2 ^ w`, built on
`CslibFrontier.Foundations.Data.Nat.Radix` without modifying the high-fan-in hub module.

## Main results

* `Cslib.ForMathlib.Nat.ofDigits_compl_add`: digitwise complement sum equals `B ^ k - 1`.
* `Cslib.ForMathlib.Nat.testBit_ofDigits_two_pow`: `Bool`-equality bit lookup in base `2 ^ w`.
* `Cslib.ForMathlib.Nat.testBit_sub_pow_two_sub_one`: bit flip for `2 ^ w - 1 - v`.
* `Cslib.ForMathlib.Nat.ofDigits_bitOp_eq`: lifting per-limb bitwise functions to `Nat.ofDigits`.
* `Cslib.ForMathlib.Nat.ofDigits_two_pow_shl`,
  `Cslib.ForMathlib.Nat.ofDigits_two_pow_shr`: limbwise shift formulas matching `(a * 2 ^ s) %
  2 ^ (w * k)` and `a / 2 ^ s`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- Adding a `k`-digit base-`B` number to its digitwise `(B - 1 - b i)` complement plus `1`
yields `B ^ k`. -/
theorem ofDigits_compl_add (B : ℕ) {k : ℕ} (b : Fin k → ℕ) (hb : ∀ i, b i < B) :
    Nat.ofDigits B (List.ofFn fun i => B - 1 - b i) + Nat.ofDigits B (List.ofFn b) + 1 =
      B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hB : 1 ≤ B :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hb (Fin.last k))
    have hlo := ih (fun i => b i.castSucc) fun i => hb i.castSucc
    rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum] at hlo
    have hlast : (B - 1 - b (Fin.last k)) * B ^ k + b (Fin.last k) * B ^ k =
        (B - 1) * B ^ k := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (hb (Fin.last k)))]
    have hstep : B ^ k + (B - 1) * B ^ k = B ^ (k + 1) := by
      rw [add_comm, ← Nat.add_one_mul (B - 1) (B ^ k), Nat.sub_add_cancel hB, ← pow_succ']
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- `Bool`-equality companion to `Nat.testBit_ofDigits_ofFn`: bit `j` of a radix-`2 ^ w` word
equals bit `j % w` of limb `j / w` when `j / w < k`, and `false` otherwise. -/
theorem testBit_ofDigits_two_pow {w k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (j : ℕ) :
    (Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j =
      if h : j / w < k then (a ⟨j / w, h⟩).testBit (j % w) else false := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_ofDigits_ofFn (by omega) a ha j]
  split_ifs with h
  · constructor
    · rintro ⟨r, b, hrb, hb⟩
      have hd : j / w = r.val := by
        rw [← hrb, mul_comm r.val w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
      have hm : j % w = b.val := by
        rw [← hrb, mul_comm r.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      simpa only [Fin.eta, hd, hm] using hb
    · intro hb
      exact ⟨⟨j / w, h⟩, ⟨j % w, Nat.mod_lt j (by omega)⟩, by
        rw [mul_comm]
        exact Nat.div_add_mod j w, hb⟩
  · simp only [iff_false, not_exists, not_and]
    intro r b hrb
    have hd : j / w = r.val := by
      rw [← hrb, mul_comm r.val w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
    exact (h (hd ▸ r.isLt)).elim

/-- Bitwise complement of `v < 2 ^ w` flips every bit `j < w` and clears every bit `j ≥ w`. -/
theorem testBit_sub_pow_two_sub_one {w v j : ℕ} (hv : v < 2 ^ w) :
    (2 ^ w - 1 - v).testBit j = if j < w then !v.testBit j else false := by
  induction w generalizing v j with
  | zero =>
    have hv0 : v = 0 := by omega
    simp [hv0]
  | succ m ih =>
    have hv_hi : v / 2 < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hv)
    have hpow : 2 ^ (m + 1) - 1 - v = (1 - v % 2) + 2 * (2 ^ m - 1 - v / 2) := by
      have := Nat.div_add_mod v 2
      have := Nat.one_le_pow m 2 two_pos
      rw [pow_succ']
      omega
    cases j with
    | zero =>
      rw [hpow]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      rcases (by omega : v % 2 = 0 ∨ v % 2 = 1) with h | h <;> simp [h]
    | succ j' =>
      rw [hpow, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : ((1 - v % 2) + 2 * (2 ^ m - 1 - v / 2)) / 2 = 2 ^ m - 1 - v / 2 := by
        rw [Nat.add_mul_div_left _ _ two_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hdiv, ih hv_hi]
      simp

/-- Any limbwise bitwise function preserving `false, false ↦ false` lifts to `Nat.ofDigits` in
base `2 ^ w`. -/
theorem ofDigits_bitOp_eq {w k : ℕ} (hw : 1 ≤ w)
    (a b res : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ w) (hb : ∀ i, b i < 2 ^ w)
    (hres : ∀ i, res i < 2 ^ w) (f : Bool → Bool → Bool) (hf0 : f false false = false)
    (hbit : ∀ (i : Fin k) (j : ℕ), j < w →
      (res i).testBit j = f ((a i).testBit j) ((b i).testBit j)) (j : ℕ) :
    (Nat.ofDigits (2 ^ w) (List.ofFn res)).testBit j =
      f ((Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j)
        ((Nat.ofDigits (2 ^ w) (List.ofFn b)).testBit j) := by
  rw [testBit_ofDigits_two_pow hw res hres, testBit_ofDigits_two_pow hw a ha,
    testBit_ofDigits_two_pow hw b hb]
  split_ifs with h
  · exact hbit ⟨j / w, h⟩ (j % w) (Nat.mod_lt j (by omega))
  · exact hf0.symm

private theorem mul_mod_mul_add_lt {x y p q : ℕ} (hp : 0 < p) (hy : y < q) :
    x % p * q + y < p * q := by
  have hx1 : x % p + 1 ≤ p := Nat.succ_le_of_lt (Nat.mod_lt x hp)
  calc x % p * q + y < x % p * q + q := Nat.add_lt_add_left hy _
    _ = (x % p + 1) * q := by rw [add_mul, one_mul]
    _ ≤ p * q := Nat.mul_le_mul_right q hx1

private theorem div_pow_lt_of_lt_pow {a w r : ℕ} (hr : r ≤ w) (ha : a < 2 ^ w) :
    a / 2 ^ (w - r) < 2 ^ r :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.sub_add_cancel hr])

private theorem mul_add_div_mod_eq {w q r x : ℕ} (hw : 0 < w) (hr : r < w) (hx : x = w * q + r) :
    x / w = q ∧ x % w = r :=
  ⟨by rw [hx, Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero],
   by rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem shl_limb_lt {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (i : Fin k) :
    let q_s := s / w
    let r_s := s % w
    (if q_s ≤ i.val then
      (a ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ * 2 ^ r_s) % 2 ^ w
     else 0) +
    (if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
      a ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩ /
        2 ^ (w - r_s)
     else 0) < 2 ^ w := by
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hpow_split : 2 ^ w = 2 ^ (w - r_s) * 2 ^ r_s := by
    rw [← pow_add, Nat.sub_add_cancel hqr.le]
  by_cases h1 : q_s ≤ i.val
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r_s ≠ 0 ∧ q_s + 1 ≤ i.val
    · simp only [h2.1, h2.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
      rw [hpow_split, Nat.mul_mod_mul_right]
      exact mul_mod_mul_add_lt (Nat.two_pow_pos _) (div_pow_lt_of_lt_pow hqr.le (ha _))
    · simp only [h2, ↓reduceIte, add_zero]
      exact Nat.mod_lt _ (Nat.two_pow_pos w)
  · simp only [h1, show ¬ (r_s ≠ 0 ∧ q_s + 1 ≤ i.val) by omega, ↓reduceIte, add_zero]
    exact Nat.two_pow_pos w

/-- Exact radix-`2 ^ w` limbwise left-shift formula matching `(a * 2 ^ s) % 2 ^ (w * k)`. -/
theorem ofDigits_two_pow_shl {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) :
    let q_s := s / w
    let r_s := s % w
    let res : Fin k → ℕ := fun i =>
      (if q_s ≤ i.val then
        (a ⟨i.val - q_s, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ * 2 ^ r_s) % 2 ^ w
       else 0) +
      (if r_s ≠ 0 ∧ q_s + 1 ≤ i.val then
        a ⟨i.val - q_s - 1, Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) i.isLt⟩ /
          2 ^ (w - r_s)
       else 0)
    (∀ i, res i < 2 ^ w) ∧
    Nat.ofDigits (2 ^ w) (List.ofFn res) =
      (Nat.ofDigits (2 ^ w) (List.ofFn a) * 2 ^ s) % 2 ^ (w * k) := by
  intro q_s r_s res
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  have hpow_split : 2 ^ w = 2 ^ (w - r_s) * 2 ^ r_s := by
    rw [← pow_add, Nat.sub_add_cancel hqr.le]
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => shl_limb_lt (s := s) hw a ha i
  refine ⟨hres_lt, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits_two_pow hw res hres_lt, Nat.testBit_mod_two_pow]
  by_cases hjk : j < w * k
  · have hdiv : j / w < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [mul_comm])
    have hj_eq : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
    have hjm_lt : j % w < w := Nat.mod_lt j (by omega)
    simp only [hjk, hdiv, ↓reduceDIte, Bool.true_and, decide_true]
    by_cases hjs : j < s
    · rw [Nat.testBit_mul_two_pow, decide_eq_false (not_le.mpr hjs), Bool.false_and]
      have h2 : ¬ (r_s ≠ 0 ∧ q_s + 1 ≤ j / w) := fun h => by
        have := Nat.mul_le_mul_left w h.2
        rw [mul_add, mul_one] at this
        omega
      simp only [res, h2, ↓reduceIte, add_zero]
      by_cases h1 : q_s ≤ j / w
      · have hrt : j % w < r_s := by nlinarith
        simp only [h1, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
          decide_eq_false (not_le.mpr hrt), Bool.false_and, Bool.and_false]
      · simp only [h1, ↓reduceIte, Nat.zero_testBit]
    · rw [Nat.testBit_mul_two_pow, decide_eq_true (not_lt.mp hjs), Bool.true_and,
        testBit_ofDigits_two_pow hw a ha]
      have hq_le : q_s ≤ j / w :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm]
          omega)
      simp only [res, hq_le, ↓reduceIte]
      have hhi_lt : ∀ h : j / w - q_s - 1 < k,
          a ⟨j / w - q_s - 1, h⟩ / 2 ^ (w - r_s) < 2 ^ r_s := fun _ =>
        div_pow_lt_of_lt_pow hqr.le (ha _)
      by_cases hrm : r_s ≤ j % w
      · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s) + (j % w - r_s) by
            have := Nat.mul_le_mul_left w hq_le
            rw [Nat.mul_sub_left_distrib]
            omega)
        by_cases h2 : r_s ≠ 0 ∧ q_s + 1 ≤ j / w
        · simp only [h2.1, h2.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
          rw [add_comm, hpow_split, Nat.mul_mod_mul_right, mul_comm (_ % _),
            Nat.testBit_add_two_pow_mul (hhi_lt _)]
          simp only [not_lt.mpr hrm, ↓reduceIte, Nat.testBit_mod_two_pow,
            show j % w - r_s < w - r_s by omega, decide_true, Bool.true_and, hd,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv, ↓reduceDIte, hm]
        · simp only [h2, ↓reduceIte, add_zero, Nat.testBit_mod_two_pow, hjm_lt, decide_true,
            Bool.true_and, Nat.testBit_mul_two_pow, decide_eq_true hrm, hd,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv, ↓reduceDIte, hm]
      · have hq1 : q_s + 1 ≤ j / w := by nlinarith
        obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s - 1) + (j % w + (w - r_s)) by
            have := Nat.mul_le_mul_left w hq1
            rw [mul_add, mul_one] at this
            rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
            omega)
        simp only [show r_s ≠ 0 by omega, hq1, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [add_comm, hpow_split, Nat.mul_mod_mul_right, mul_comm (_ % _),
          Nat.testBit_add_two_pow_mul (hhi_lt _)]
        simp only [not_le.mp hrm, ↓reduceIte, Nat.testBit_div_two_pow, hd,
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hdiv, ↓reduceDIte, hm]
  · have hnot : ¬ j / w < k := fun hlt => by
      have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      nlinarith
    simp only [hjk, hnot, ↓reduceDIte, decide_false, Bool.false_and]

private theorem shr_limb_lt {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) (i : Fin k) :
    let q_s := s / w
    let r_s := s % w
    (if h : i.val + q_s < k then a ⟨i.val + q_s, h⟩ / 2 ^ r_s else 0) +
    (if h : r_s ≠ 0 ∧ i.val + q_s + 1 < k then
      (a ⟨i.val + q_s + 1, h.2⟩ * 2 ^ (w - r_s)) % 2 ^ w else 0) < 2 ^ w := by
  set q_s := s / w
  set r_s := s % w
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hpow_split : 2 ^ w = 2 ^ r_s * 2 ^ (w - r_s) := by
    rw [← pow_add, Nat.add_sub_cancel' hqr.le]
  by_cases h1 : i.val + q_s < k
  · simp only [h1, ↓reduceDIte]
    have hlo_lt : a ⟨i.val + q_s, h1⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
      simpa only [Nat.sub_sub_self hqr.le] using
        div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha _)
    by_cases h2 : r_s ≠ 0 ∧ i.val + q_s + 1 < k
    · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
      rw [hpow_split, Nat.mul_mod_mul_right, add_comm]
      exact mul_mod_mul_add_lt (Nat.two_pow_pos _) hlo_lt
    · simp only [h2, ↓reduceDIte, add_zero]
      exact hlo_lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le w r_s))
  · simp only [h1, show ¬ (r_s ≠ 0 ∧ i.val + q_s + 1 < k) by omega, ↓reduceDIte, add_zero]
    exact Nat.two_pow_pos w

/-- Exact radix-`2 ^ w` limbwise right-shift formula matching `a / 2 ^ s`. -/
theorem ofDigits_two_pow_shr {w s k : ℕ} (hw : 1 ≤ w) (a : Fin k → ℕ)
    (ha : ∀ i, a i < 2 ^ w) :
    let q_s := s / w
    let r_s := s % w
    let res : Fin k → ℕ := fun i =>
      (if h : i.val + q_s < k then a ⟨i.val + q_s, h⟩ / 2 ^ r_s else 0) +
      (if h : r_s ≠ 0 ∧ i.val + q_s + 1 < k then
        (a ⟨i.val + q_s + 1, h.2⟩ * 2 ^ (w - r_s)) % 2 ^ w else 0)
    (∀ i, res i < 2 ^ w) ∧
    Nat.ofDigits (2 ^ w) (List.ofFn res) = Nat.ofDigits (2 ^ w) (List.ofFn a) / 2 ^ s := by
  intro q_s r_s res
  have hqr : r_s < w := Nat.mod_lt s (by omega)
  have hs_eq : s = w * q_s + r_s := (Nat.div_add_mod s w).symm
  have hpow_split : 2 ^ w = 2 ^ r_s * 2 ^ (w - r_s) := by
    rw [← pow_add, Nat.add_sub_cancel' hqr.le]
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => shr_limb_lt (s := s) hw a ha i
  refine ⟨hres_lt, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits_two_pow hw res hres_lt, Nat.testBit_div_two_pow,
    testBit_ofDigits_two_pow hw a ha, add_comm j s]
  have hj_eq : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
  have hjm_lt : j % w < w := Nat.mod_lt j (by omega)
  by_cases h1 : j / w + q_s < k
  · have hdiv_lt : j / w < k := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
    dsimp only [res]
    simp only [hdiv_lt, h1, ↓reduceDIte]
    have hlo_lt : a ⟨j / w + q_s, h1⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
      simpa only [Nat.sub_sub_self hqr.le] using
        div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha _)
    by_cases hrm : j % w < w - r_s
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s) + (j % w + r_s) by
          rw [Nat.mul_add]
          omega)
      by_cases h2 : r_s ≠ 0 ∧ j / w + q_s + 1 < k
      · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [hpow_split, Nat.mul_mod_mul_right, mul_comm (_ % _),
          Nat.testBit_add_two_pow_mul hlo_lt]
        simp only [hrm, ↓reduceIte, Nat.testBit_div_two_pow, hd, h1, ↓reduceDIte, hm]
      · simp only [h2, ↓reduceDIte, add_zero, Nat.testBit_div_two_pow, hd, h1, hm]
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s + 1) + (j % w - (w - r_s)) by
          rw [Nat.mul_add, Nat.mul_add, mul_one]
          omega)
      by_cases h2 : j / w + q_s + 1 < k
      · simp only [show r_s ≠ 0 by omega, h2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [hpow_split, Nat.mul_mod_mul_right, mul_comm (_ % _),
          Nat.testBit_add_two_pow_mul hlo_lt]
        simp only [hrm, ↓reduceIte, Nat.testBit_mod_two_pow,
          show j % w - (w - r_s) < r_s by omega, decide_true, Bool.true_and, hd, h2,
          ↓reduceDIte, hm]
      · have hnot_hd : ¬ (s + j) / w < k := by
          rw [hd]
          exact h2
        simp only [show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) from fun h => h2 h.2,
          hnot_hd, ↓reduceDIte, add_zero]
        exact Nat.testBit_lt_two_pow
          (hlo_lt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hrm)))
  · have hge : ¬ (s + j) / w < k := fun hlt => by
      have hmul := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      rw [mul_comm] at hmul
      have hmk := Nat.mul_le_mul_left w (not_lt.mp h1)
      rw [Nat.mul_add] at hmk
      omega
    simp only [hge, ↓reduceDIte]
    by_cases hdiv_lt : j / w < k
    · dsimp only [res]
      simp only [hdiv_lt, h1, show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) by omega,
        ↓reduceDIte, add_zero]
      exact Nat.zero_testBit (j % w)
    · simp only [hdiv_lt, ↓reduceDIte]

end Cslib.ForMathlib.Nat
