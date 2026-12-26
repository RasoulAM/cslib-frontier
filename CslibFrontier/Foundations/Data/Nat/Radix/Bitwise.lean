/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Digits.Defs

import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.Radix
import Mathlib.Tactic.Linarith

/-!
# Bitwise and shift identities for radix-`2 ^ w` expansions

Reusable `Nat.ofDigits` identities for complementation, bit lookup, bitwise operations, and
limbwise constant shifts in base `2 ^ w`, built on
`CslibFrontier.Foundations.Data.Nat.Radix`.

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
    rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum] at hlo
    rw [Nat.ofDigits_ofFn_eq_sum, Nat.ofDigits_ofFn_eq_sum, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (B - 1 - b (Fin.last k)) * B ^ k + b (Fin.last k) * B ^ k =
        (B - 1) * B ^ k := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_sub_one_of_lt (hb (Fin.last k)))]
    have hstep : B ^ k + (B - 1) * B ^ k = B ^ (k + 1) := by
      rw [add_comm, ← Nat.add_one_mul (B - 1) (B ^ k), Nat.sub_add_cancel hB, ← pow_succ']
    linarith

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
theorem ofDigits_bitOp_eq {w k : ℕ}
    (a b res : Fin k → ℕ) (ha : ∀ i, a i < 2 ^ w) (hb : ∀ i, b i < 2 ^ w)
    (hres : ∀ i, res i < 2 ^ w) (f : Bool → Bool → Bool) (hf0 : f false false = false)
    (hbit : ∀ (i : Fin k) (j : ℕ), j < w →
      (res i).testBit j = f ((a i).testBit j) ((b i).testBit j)) (j : ℕ) :
    (Nat.ofDigits (2 ^ w) (List.ofFn res)).testBit j =
      f ((Nat.ofDigits (2 ^ w) (List.ofFn a)).testBit j)
        ((Nat.ofDigits (2 ^ w) (List.ofFn b)).testBit j) := by
  by_cases hw : 1 ≤ w
  · rw [testBit_ofDigits_two_pow hw res hres, testBit_ofDigits_two_pow hw a ha,
      testBit_ofDigits_two_pow hw b hb]
    split_ifs with h
    · exact hbit ⟨j / w, h⟩ (j % w) (Nat.mod_lt j (by omega))
    · exact hf0.symm
  · have hw0 : w = 0 := by omega
    subst hw0
    have h0 (g : Fin k → ℕ) (hg : ∀ i, g i < 2 ^ 0) : Nat.ofDigits (2 ^ 0) (List.ofFn g) = 0 :=
      Nat.lt_one_iff.mp (by simpa using Nat.ofDigits_ofFn_lt g hg)
    simpa only [h0 res hres, h0 a ha, h0 b hb, Nat.zero_testBit] using hf0.symm

private theorem mul_mod_mul_add_lt {x y p q : ℕ} (hp : 0 < p) (hy : y < q) :
    x % p * q + y < p * q := by
  nlinarith [Nat.mod_lt x hp]

private theorem div_pow_lt_of_lt_pow {a w r : ℕ} (hr : r ≤ w) (ha : a < 2 ^ w) :
    a / 2 ^ (w - r) < 2 ^ r :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_add, Nat.sub_add_cancel hr])

private theorem mul_add_div_mod_eq {w q r x : ℕ} (hw : 0 < w) (hr : r < w) (hx : x = w * q + r) :
    x / w = q ∧ x % w = r :=
  ⟨by rw [hx, Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero],
   by rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩

private theorem shift_pair_lt {x y w p : ℕ} (hp : p ≤ w) (hx : x < 2 ^ w) :
    x / 2 ^ p + (y * 2 ^ (w - p)) % 2 ^ w < 2 ^ w := by
  have hlo : x / 2 ^ p < 2 ^ (w - p) := by
    simpa only [Nat.sub_sub_self hp] using div_pow_lt_of_lt_pow (Nat.sub_le w p) hx
  have hsplit : 2 ^ w = 2 ^ p * 2 ^ (w - p) := by
    rw [← pow_add, Nat.add_sub_cancel' hp]
  rw [hsplit, Nat.mul_mod_mul_right, add_comm]
  exact mul_mod_mul_add_lt (Nat.two_pow_pos _) hlo

private theorem testBit_shift_pair {x y w p t : ℕ} (hp : p ≤ w) (hx : x < 2 ^ w) (ht : t < w) :
    (x / 2 ^ p + (y * 2 ^ (w - p)) % 2 ^ w).testBit t =
      if t < w - p then x.testBit (p + t) else y.testBit (t - (w - p)) := by
  have hlo : x / 2 ^ p < 2 ^ (w - p) := by
    simpa only [Nat.sub_sub_self hp] using div_pow_lt_of_lt_pow (Nat.sub_le w p) hx
  have hsplit : 2 ^ w = 2 ^ p * 2 ^ (w - p) := by
    rw [← pow_add, Nat.add_sub_cancel' hp]
  rw [hsplit, Nat.mul_mod_mul_right, mul_comm (_ % _), Nat.testBit_add_two_pow_mul hlo]
  split_ifs with h
  · rw [Nat.testBit_div_two_pow, add_comm]
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]

private theorem testBit_shl_pair {lo hi w r t : ℕ} (hr : r ≤ w) (hlo : lo < 2 ^ w) (ht : t < w) :
    ((hi * 2 ^ r) % 2 ^ w + lo / 2 ^ (w - r)).testBit t =
      if t < r then lo.testBit (w - r + t) else hi.testBit (t - r) := by
  rw [add_comm]
  simpa only [Nat.sub_sub_self hr] using testBit_shift_pair (p := w - r) (Nat.sub_le w r) hlo ht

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
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => by
    dsimp only [res]
    split_ifs with h1 h2
    · rw [add_comm]
      simpa only [Nat.sub_sub_self hqr.le] using
        shift_pair_lt (p := w - r_s) (Nat.sub_le w r_s) (ha _)
    · simpa only [add_zero] using Nat.mod_lt _ (Nat.two_pow_pos w)
    · omega
    · simpa only [add_zero] using Nat.two_pow_pos w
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
        have := (Nat.mul_succ w q_s).symm.trans_le (Nat.mul_le_mul_left w h.2)
        omega
      simp only [res, h2, ↓reduceIte, add_zero]
      by_cases h1 : q_s ≤ j / w
      · simp only [h1, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
          decide_eq_false (show ¬ r_s ≤ j % w by nlinarith), Bool.false_and, Bool.and_false]
      · simp only [h1, ↓reduceIte, Nat.zero_testBit]
    · rw [Nat.testBit_mul_two_pow, decide_eq_true (not_lt.mp hjs), Bool.true_and,
        testBit_ofDigits_two_pow hw a ha]
      have hq_le : q_s ≤ j / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      have h₀ : j / w - q_s < k := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdiv
      have h₁ : j / w - q_s - 1 < k :=
        Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hdiv
      simp only [res, hq_le, ↓reduceIte]
      by_cases hrm : r_s ≤ j % w
      · have := show w * (j / w - q_s) + w * q_s = w * (j / w) by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq_le]
        obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s) + (j % w - r_s) by omega)
        by_cases h2 : r_s ≠ 0 ∧ q_s + 1 ≤ j / w
        · simp only [h2.1, h2.2, and_self, ↓reduceIte, ne_eq, not_false_eq_true,
            testBit_shl_pair hqr.le (ha _) hjm_lt, ite_eq_right (not_lt.mpr hrm), hd, hm,
            dite_eq_left h₀]
        · simp only [h2, ↓reduceIte, add_zero, Nat.testBit_mod_two_pow, hjm_lt, decide_true,
            Bool.true_and, Nat.testBit_mul_two_pow, decide_eq_true hrm, hd, h₀, ↓reduceDIte, hm]
      · have hq1 : q_s + 1 ≤ j / w := by nlinarith
        have : w * (j / w - q_s - 1) + w * q_s + w = w * (j / w) := by
          rw [add_assoc, ← Nat.mul_succ, ← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hq1]
        obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
          (show j - s = w * (j / w - q_s - 1) + (j % w + (w - r_s)) by omega)
        simp only [show r_s ≠ 0 by omega, hq1, and_self, ↓reduceIte, ne_eq, not_false_eq_true,
          testBit_shl_pair hqr.le (ha _) hjm_lt, ite_eq_left (not_le.mp hrm), hd, hm,
          dite_eq_left h₁]
        exact congrArg (Nat.testBit _) (by omega)
  · have hnot : ¬ j / w < k := fun hlt => by
      nlinarith [(Nat.div_lt_iff_lt_mul (by omega)).mp hlt]
    simp only [hjk, hnot, ↓reduceDIte, decide_false, Bool.false_and]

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
  have hres_lt : ∀ i, res i < 2 ^ w := fun i => by
    dsimp only [res]
    split_ifs with h1 h2
    · exact shift_pair_lt (p := r_s) hqr.le (ha _)
    · simpa only [add_zero] using (Nat.div_le_self _ _).trans_lt (ha _)
    · omega
    · simpa only [add_zero] using Nat.two_pow_pos w
  refine ⟨hres_lt, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [testBit_ofDigits_two_pow hw res hres_lt, Nat.testBit_div_two_pow,
    testBit_ofDigits_two_pow hw a ha, add_comm j s]
  have hj_eq : j = w * (j / w) + j % w := (Nat.div_add_mod j w).symm
  have hjm_lt : j % w < w := Nat.mod_lt j (by omega)
  by_cases h1 : j / w + q_s < k
  · have hdiv_lt : j / w < k := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1
    dsimp only [res]
    simp only [hdiv_lt, h1, ↓reduceDIte]
    by_cases hrm : j % w < w - r_s
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s) + (j % w + r_s) by nlinarith)
      by_cases h2 : r_s ≠ 0 ∧ j / w + q_s + 1 < k
      · simp only [h2.1, h2.2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [testBit_shift_pair hqr.le (ha _) hjm_lt, ite_eq_left hrm, hd, hm, dite_eq_left h1]
        exact congrArg (Nat.testBit _) (by omega)
      · simp only [h2, ↓reduceDIte, add_zero, Nat.testBit_div_two_pow, hd, h1, hm]
    · obtain ⟨hd, hm⟩ := mul_add_div_mod_eq (by omega) (by omega)
        (show s + j = w * (j / w + q_s + 1) + (j % w - (w - r_s)) by
          rw [Nat.mul_succ, Nat.mul_add]
          omega)
      by_cases h2 : j / w + q_s + 1 < k
      · simp only [show r_s ≠ 0 by omega, h2, and_self, ↓reduceDIte, ne_eq, not_false_eq_true]
        rw [testBit_shift_pair hqr.le (ha _) hjm_lt, ite_eq_right hrm, hd, hm, dite_eq_left h2]
      · simp only [show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) from fun h => h2 h.2,
          show ¬ (s + j) / w < k from hd ▸ h2, ↓reduceDIte, add_zero]
        have hlo : a ⟨j / w + q_s, h1⟩ / 2 ^ r_s < 2 ^ (w - r_s) := by
          simpa only [Nat.sub_sub_self hqr.le] using
            div_pow_lt_of_lt_pow (Nat.sub_le w r_s) (ha _)
        exact Nat.testBit_lt_two_pow
          (hlo.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hrm)))
  · have hge : ¬ (s + j) / w < k := fun hlt => by
      have hlt' := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      have hmk := Nat.mul_le_mul_left w (not_lt.mp h1)
      rw [Nat.mul_add] at hmk
      rw [mul_comm k w] at hlt'
      omega
    simp only [hge, ↓reduceDIte]
    by_cases hdiv_lt : j / w < k
    · simpa only [res, hdiv_lt, h1, show ¬ (r_s ≠ 0 ∧ j / w + q_s + 1 < k) by omega,
        ↓reduceDIte, add_zero] using Nat.zero_testBit (j % w)
    · simp only [hdiv_lt, ↓reduceDIte]

end Cslib.ForMathlib.Nat
