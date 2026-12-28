/-
Copyright (c) 2026 Renfei Zhou, Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Ceiling-logarithm comparison between tuples and subsets

Encoding `n` elements from a universe of size `U` separately in base `b > 1` uses `n * ⌈log_b U⌉`
digits, whereas encoding an `n`-subset of a `U`-element set uses `⌈log_b C(U, n)⌉` digits. Because
`b ^ ⌈log_b U⌉ ≤ b * U` (`Nat.pow_clog_le_mul`) and `U ^ n ≤ n ^ n * C(U, n)`
(`Nat.choose_mul_pow_le`), any power bound `n ≤ b ^ E` yields
`n * ⌈log_b U⌉ ≤ n + n * E + ⌈log_b C(U, n)⌉` (`Nat.mul_clog_le_add_clog_choose`).

## Main results

* `Nat.mul_clog_le_add_clog_choose`: `n * ⌈log_b U⌉ ≤ n + n * E + ⌈log_b C(U, n)⌉` whenever
  `1 < b`, `n ≤ U`, and `n ≤ b ^ E`.
* `Cslib.ForMathlib.Nat.le_log_two_of_choose_le`: `s ≤ Nat.log 2 m` whenever `C(m', s) ≤ m` and
  `2 * s ≤ m'`.
* `Cslib.ForMathlib.Nat.two_mul_log_two_le_add_two`: `2 * Nat.log 2 m' ≤ Nat.log 2 m + 2` whenever
  `C(m', s) ≤ m`, `2 ≤ s`, and `s + 2 ≤ m'`.
* `Cslib.ForMathlib.Nat.three_mul_log_two_mul_lt`: `3 * (Nat.log 2 m' * s) <
  (Nat.log 2 m' + 1) * s + 3 * (Nat.log 2 m + 1)` whenever `C(m', s) ≤ m` and `s ^ 3 ≤ m'`.

## References

* `Cslib.ForMathlib.Nat.le_log_two_of_choose_le`,
  `Cslib.ForMathlib.Nat.two_mul_log_two_le_add_two`, and
  `Cslib.ForMathlib.Nat.three_mul_log_two_mul_lt` are adapted from Troy Lee's Apache-2.0 Lean 4
  formalization [Lee2026GraphIso] (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`, [Potential.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Recursion/Potential.lean) and
  [Frame.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/Main/Frame.lean)), reusing `CslibFrontier.Foundations.Data.Nat.Choose` and
  `CslibFrontier.Foundations.Combinatorics.CentralBinomial`.
-/

public section

namespace Nat

/-- Encoding `n` elements of a `U`-element universe separately in base `b > 1` exceeds the subset
cost `⌈log_b C(U, n)⌉` by at most `n + n * E` digits whenever `n ≤ U` and `n ≤ b ^ E`. -/
theorem mul_clog_le_add_clog_choose {b U n E : ℕ} (hb : 1 < b) (hnU : n ≤ U) (hpow : n ≤ b ^ E) :
    n * clog b U ≤ n + n * E + clog b (U.choose n) := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · have hpow_U : b ^ clog b U ≤ b * U := pow_clog_le_mul hb (hn.trans_le hnU).ne'
    have hchoose : U ^ n ≤ n ^ n * U.choose n := by
      simpa [choose_self, Nat.mul_comm] using choose_mul_pow_le hnU n
    have hclog_choose : U.choose n ≤ b ^ clog b (U.choose n) := le_pow_clog hb (U.choose n)
    refine (Nat.pow_le_pow_iff_right hb).mp ?_
    calc b ^ (n * clog b U)
        = (b ^ clog b U) ^ n := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (b * U) ^ n := Nat.pow_le_pow_left hpow_U n
      _ = b ^ n * U ^ n := Nat.mul_pow b U n
      _ ≤ b ^ n * (n ^ n * U.choose n) := Nat.mul_le_mul_left _ hchoose
      _ ≤ b ^ n * ((b ^ E) ^ n * b ^ clog b (U.choose n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hpow n) hclog_choose)
      _ = b ^ (n + n * E + clog b (U.choose n)) := by
          rw [← Nat.pow_mul, Nat.mul_comm E n, ← Nat.pow_add, ← Nat.pow_add, ← Nat.add_assoc]

end Nat

namespace Cslib.ForMathlib.Nat

/-- The subset size `s` satisfies `s ≤ Nat.log 2 m` whenever `C(m', s) ≤ m` and `2 * s ≤ m'`. -/
theorem le_log_two_of_choose_le {m m' s : ℕ} (hC : m'.choose s ≤ m) (hs : 2 * s ≤ m') :
    s ≤ Nat.log 2 m := by
  have h2 : 2 ^ s ≤ (2 * s).choose s := by
    simpa only [Nat.choose_self, Nat.mul_one] using
      Nat.pow_mul_choose_le_choose_mul (q := 2) (by decide) s s
  exact Nat.le_log_of_pow_le Nat.one_lt_two (h2.trans ((Nat.choose_le_choose s hs).trans hC))

/-- A binomial bound `C(m', s) ≤ m` with `2 ≤ s` and `s + 2 ≤ m'` halves `Nat.log 2` up to an
additive constant: `2 * Nat.log 2 m' ≤ Nat.log 2 m + 2`. -/
theorem two_mul_log_two_le_add_two {m m' s : ℕ} (hC : m'.choose s ≤ m) (hs : 2 ≤ s)
    (hs' : s + 2 ≤ m') :
    2 * Nat.log 2 m' ≤ Nat.log 2 m + 2 := by
  set L := Nat.log 2 m
  set L' := Nat.log 2 m'
  have hc2 : m'.choose 2 ≤ m := by
    refine le_trans ?_ hC
    rcases le_or_gt (2 * s) m' with hle | hgt
    · exact Cslib.choose_le_choose_of_le_of_le_half hs (by omega)
    · rw [← Nat.choose_symm (by omega : s ≤ m')]
      exact Cslib.choose_le_choose_of_le_of_le_half (by omega) (by omega)
  have hL' : 2 ≤ L' := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 2 ≤ m')
  have hlow : 2 ^ L' ≤ m' := Nat.pow_log_le_self 2 (by omega)
  have hmhigh : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  obtain ⟨p, rfl⟩ : ∃ p, m' = p + 1 := ⟨m' - 1, by omega⟩
  have he : (p + 1) * p = (p + 1).choose 2 * 2 := by
    simpa only [Nat.choose_one_right] using Nat.add_one_mul_choose_eq p 1
  have hlow' : 2 ^ (L' - 1) ≤ p := by
    have hpow : 2 ^ L' = 2 * 2 ^ (L' - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  have h2 : 2 ^ (L' + (L' - 1)) < 2 ^ (L + 2) := calc
    2 ^ (L' + (L' - 1)) = 2 ^ L' * 2 ^ (L' - 1) := Nat.pow_add 2 L' (L' - 1)
    _ ≤ (p + 1) * p := Nat.mul_le_mul hlow hlow'
    _ = (p + 1).choose 2 * 2 := he
    _ ≤ m * 2 := Nat.mul_le_mul_right 2 hc2
    _ < 2 ^ (L + 1) * 2 := Nat.mul_lt_mul_of_pos_right hmhigh Nat.two_pos
    _ = 2 ^ (L + 2) := by ring
  have hlt := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 h2
  omega

/-- Logarithmic trade-off for a binomial bound `C(m', s) ≤ m` with `s ^ 3 ≤ m'`:
`3 * (Nat.log 2 m' * s) < (Nat.log 2 m' + 1) * s + 3 * (Nat.log 2 m + 1)`. -/
theorem three_mul_log_two_mul_lt {m m' s : ℕ} (hC : m'.choose s ≤ m) (hs3 : s ^ 3 ≤ m') :
    3 * (Nat.log 2 m' * s) < (Nat.log 2 m' + 1) * s + 3 * (Nat.log 2 m + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · omega
  set L := Nat.log 2 m
  set L' := Nat.log 2 m'
  have hs' : s ≤ m' := (Nat.le_self_pow (by decide) s).trans hs3
  have hlow : 2 ^ L' ≤ m' := Nat.pow_log_le_self 2 (by omega)
  have hhigh : m' < 2 ^ (L' + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m'
  have hmhigh : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hpowC : m' ^ s ≤ s ^ s * m'.choose s := by
    simpa only [Nat.choose_self, Nat.one_mul, Nat.mul_comm (m'.choose s)] using
      Nat.choose_mul_pow_le hs' s
  have hA : 2 ^ (L' * s) < s ^ s * 2 ^ (L + 1) := calc
    2 ^ (L' * s) = (2 ^ L') ^ s := Nat.pow_mul 2 L' s
    _ ≤ m' ^ s := Nat.pow_le_pow_left hlow s
    _ ≤ s ^ s * m'.choose s := hpowC
    _ ≤ s ^ s * m := Nat.mul_le_mul_left _ hC
    _ < s ^ s * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hmhigh (Nat.pow_pos hs)
  have hpow3 : (2 ^ (L' * s)) ^ 3 < (s ^ s * 2 ^ (L + 1)) ^ 3 :=
    Nat.pow_lt_pow_left hA (by decide)
  have hcube : (s ^ s * 2 ^ (L + 1)) ^ 3 = (s ^ 3) ^ s * 2 ^ (3 * (L + 1)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 3,
      Nat.mul_comm (L + 1) 3]
  have h4 : 2 ^ (3 * (L' * s)) < 2 ^ ((L' + 1) * s + 3 * (L + 1)) := calc
    2 ^ (3 * (L' * s)) = (2 ^ (L' * s)) ^ 3 := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ < (s ^ 3) ^ s * 2 ^ (3 * (L + 1)) := by rwa [← hcube]
    _ ≤ (2 ^ (L' + 1)) ^ s * 2 ^ (3 * (L + 1)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) s)
    _ = 2 ^ ((L' + 1) * s + 3 * (L + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 h4

end Cslib.ForMathlib.Nat

end
