/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.Radix
public import Mathlib.Data.Nat.Size

/-!
# Digit sums and fixed-length digit expansions

Lemmas about the fixed-position, zero-padded digits `Cslib.Radix.digit` of
`CslibFrontier/Foundations/Data/Nat/Radix.lean`: a digit is below a positive radix, the first `k`
digits recover `x` modulo `B ^ k` (yielding uniqueness `Nat.eq_of_div_pow_mod_eq`), the base-`2`
digits are the bits of `Nat.testBit`, and `Cslib.Radix.baseDigits B L idx` computes the
little-endian length-`L` base-`B` digit list of `idx`.

## Main definitions

* `Cslib.Radix.baseDigits`: little-endian length-`L` base-`B` digit list.

## Main results

* `Cslib.Radix.digit_lt`: a digit is below a positive radix.
* `Cslib.Radix.digit_mod_min_size`: masking a right-shifted natural by `min v.size b` bits agrees
  with masking by `b` bits.
* `Cslib.Radix.sum_digit_mul_pow`: `∑ i < k, B ^ i * digit B x i = x % B ^ k`.
* `Nat.eq_of_div_pow_mod_eq`: two naturals below `B ^ k` with equal base-`B` digits coincide.
* `Cslib.Radix.toNat_testBit_eq_digit`: bit `j` of `x` is its base-`2` digit `j`.
* `Nat.sum_two_pow_mul_testBit`: summing the binary place values recovers a bounded natural.
* `Nat.testBit_eq_decide_le`: bit `w` of a natural below `2 ^ (w + 1)` decides `2 ^ w ≤ n`.
* `Cslib.Radix.baseDigits_succ`, `Cslib.Radix.length_baseDigits`, `Cslib.Radix.getD_baseDigits`,
  `Cslib.Radix.mem_baseDigits_lt`, `Cslib.Radix.getD_baseDigits_lt`,
  `Cslib.Radix.baseDigits_zero_val`, `Cslib.Radix.exists_baseDigits_eq`: length, coordinates,
  bounds, and surjectivity of `baseDigits`.
-/

public section

namespace Cslib.Radix

/-- A digit is below a positive radix. -/
theorem digit_lt {B : ℕ} (hB : 0 < B) (x i : ℕ) : digit B x i < B := by
  rw [digit_eq_div_pow_mod]
  exact Nat.mod_lt _ hB

/-- Masking a right-shifted natural `v >>> s` by `min v.size b` bits agrees with masking
`v / 2 ^ s` by `b` bits. -/
theorem digit_mod_min_size (v b s : ℕ) :
    (v >>> s) % 2 ^ min v.size b = (v / 2 ^ s) % 2 ^ b := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases le_or_gt v.size b with hle | hgt
  · rw [Nat.min_eq_left hle]
    have hv : v / 2 ^ s < 2 ^ v.size := (Nat.div_le_self v _).trans_lt (Nat.lt_size_self v)
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (hv.trans_le (Nat.pow_le_pow_right (by omega) hle))]
  · rw [Nat.min_eq_right hgt.le]

/-- The first `k` base-`B` digits of `x` recover `x` modulo `B ^ k`. -/
theorem sum_digit_mul_pow (B x k : ℕ) :
    ∑ i ∈ Finset.range k, B ^ i * digit B x i = x % B ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [Finset.sum_range_succ, ih, digit_eq_div_pow_mod, Nat.mod_pow_succ]

/-- Two naturals below `B ^ k` with equal base-`B` digits in positions `0, …, k - 1` are equal. -/
theorem _root_.Nat.eq_of_div_pow_mod_eq {B k a b : ℕ} (ha : a < B ^ k) (hb : b < B ^ k)
    (h : ∀ i < k, a / B ^ i % B = b / B ^ i % B) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb, ← sum_digit_mul_pow, ← sum_digit_mul_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [digit_eq_div_pow_mod, digit_eq_div_pow_mod, h i (Finset.mem_range.1 hi)]

/-- The bit `j` of `x` is its base-`2` digit `j`. -/
theorem toNat_testBit_eq_digit (x j : ℕ) : (x.testBit j).toNat = digit 2 x j := by
  rw [digit_eq_div_pow_mod, Nat.toNat_testBit]

/-- A natural below `2 ^ w` is the sum of the place values of its first `w` binary digits. -/
theorem _root_.Nat.sum_two_pow_mul_testBit {n w : ℕ} (hn : n < 2 ^ w) :
    (∑ i : Fin w, 2 ^ i.val * (n.testBit i.val).toNat) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i * (n.testBit i).toNat)]
  simp only [toNat_testBit_eq_digit]
  rw [sum_digit_mul_pow, Nat.mod_eq_of_lt hn]

/-- Bit `w` of a number below `2 ^ (w + 1)` is set exactly when the number is at least
`2 ^ w`. -/
theorem _root_.Nat.testBit_eq_decide_le {w n : ℕ} (hn : n < 2 ^ (w + 1)) :
    n.testBit w = decide (2 ^ w ≤ n) := by
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlt : n / 2 ^ w < 2 :=
    (Nat.div_lt_iff_lt_mul hpow).mpr (by rwa [pow_succ, mul_comm] at hn)
  have hle : 1 ≤ n / 2 ^ w ↔ 2 ^ w ≤ n := by
    simpa using Nat.le_div_iff_mul_le hpow (x := 1) (y := n)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide, ← hle, Nat.mod_eq_of_lt hlt]
  exact ⟨fun h => by omega, fun h => by omega⟩

/-! ### Fixed-length little-endian base-`B` digit expansion -/

/-- Little-endian base-`B` digit expansion of `idx` of exact length `L`: entry `r < L` is
`(idx / B ^ r) % B`. -/
@[expose] def baseDigits (B L idx : ℕ) : List ℕ :=
  ((List.range L).foldl (fun (p : ℕ × List ℕ) _ => (p.1 / B, p.2 ++ [p.1 % B])) (idx, [])).2

private theorem baseDigits_foldl (B L : ℕ) :
    ∀ (idx : ℕ) (acc : List ℕ),
      (List.range L).foldl (fun (p : ℕ × List ℕ) _ => (p.1 / B, p.2 ++ [p.1 % B])) (idx, acc) =
        (idx / B ^ L, acc ++ baseDigits B L idx) := by
  induction L with
  | zero =>
    intro idx acc
    simp [baseDigits]
  | succ L ih =>
    intro idx acc
    have hstep (a : List ℕ) : (List.range (L + 1)).foldl
        (fun (p : ℕ × List ℕ) _ => (p.1 / B, p.2 ++ [p.1 % B])) (idx, a) =
        (idx / B ^ (L + 1), (a ++ [idx % B]) ++ baseDigits B L (idx / B)) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      change (List.range L).foldl _ (idx / B, a ++ [idx % B]) = _
      rw [ih (idx / B) (a ++ [idx % B]), Nat.div_div_eq_div_mul, ← pow_succ']
    have hbase : baseDigits B (L + 1) idx = (idx % B) :: baseDigits B L (idx / B) := by
      change ((List.range (L + 1)).foldl
        (fun (p : ℕ × List ℕ) _ => (p.1 / B, p.2 ++ [p.1 % B])) (idx, [])).2 = _
      rw [hstep []]
      rfl
    rw [hstep acc, hbase]
    simp [List.append_assoc]

/-- Zero-length digit expansion is empty. -/
@[simp] theorem baseDigits_zero (B idx : ℕ) : baseDigits B 0 idx = [] := rfl

/-- Step recurrence for `baseDigits`: least significant digit `idx % B` followed by `idx / B`. -/
theorem baseDigits_succ (B L idx : ℕ) :
    baseDigits B (L + 1) idx = (idx % B) :: baseDigits B L (idx / B) := by
  have h := baseDigits_foldl B (L + 1) idx []
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, baseDigits_foldl] at h
  simpa only [List.nil_append, List.singleton_append] using (congrArg Prod.snd h).symm

/-- `baseDigits B L idx` has length `L`. -/
@[simp] theorem length_baseDigits (B L idx : ℕ) : (baseDigits B L idx).length = L := by
  induction L generalizing idx with
  | zero => rfl
  | succ L ih => simp [baseDigits_succ, ih]

/-- Entry `r < L` of `baseDigits B L idx` is `(idx / B ^ r) % B`. -/
theorem getD_baseDigits {B L idx r : ℕ} (hr : r < L) :
    (baseDigits B L idx).getD r 0 = (idx / B ^ r) % B := by
  induction L generalizing idx r with
  | zero => omega
  | succ L ih =>
    rw [baseDigits_succ]
    cases r with
    | zero => simp
    | succ r =>
      simp only [List.getD_cons_succ, ih (Nat.lt_of_succ_lt_succ hr),
        Nat.div_div_eq_div_mul, ← pow_succ']

/-- Every entry of `baseDigits B L idx` is strictly less than `B` when `0 < B`. -/
theorem mem_baseDigits_lt {B : ℕ} (hB : 0 < B) (L idx : ℕ) :
    ∀ a ∈ baseDigits B L idx, a < B := by
  induction L generalizing idx with
  | zero => simp
  | succ L ih =>
    intro a ha
    rw [baseDigits_succ, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.mod_lt idx hB
    · exact ih (idx / B) a ha

/-- Every `getD` entry of `baseDigits B L idx` is strictly less than `B` when `0 < B`. -/
theorem getD_baseDigits_lt {B L idx r : ℕ} (hB : 0 < B) :
    (baseDigits B L idx).getD r 0 < B := by
  by_cases hr : r < L
  · rw [getD_baseDigits hr]
    exact Nat.mod_lt _ hB
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [length_baseDigits] using Nat.le_of_not_lt hr)]
    exact hB

/-- Expanding `0` produces `L` zeros. -/
theorem baseDigits_zero_val (B L : ℕ) : baseDigits B L 0 = List.replicate L 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [baseDigits_succ, Nat.zero_mod, Nat.zero_div, ih, List.replicate_succ]

/-- Every tuple `z : Fin L → ℕ` with entries `< B` arises from `baseDigits B L idx` for some
`idx < B ^ L`. -/
theorem exists_baseDigits_eq {B L : ℕ} (z : Fin L → ℕ) (hz : ∀ r, z r < B) :
    ∃ idx < B ^ L, ∀ r : Fin L, (baseDigits B L idx).getD r.val 0 = z r :=
  ⟨Nat.ofDigits B (List.ofFn z), Nat.ofDigits_ofFn_lt z hz, fun r =>
    (getD_baseDigits r.isLt).trans (Nat.ofDigits_ofFn_div_mod z hz r)⟩

private example : baseDigits 3 4 19 = [1, 0, 2, 0] := by decide

end Cslib.Radix
