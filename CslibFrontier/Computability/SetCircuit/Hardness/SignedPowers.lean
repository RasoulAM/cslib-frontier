/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed powers of two

Elementary facts about powers of two used in the hardness proof of
[Anonymous][Anonymous2026SetCircuits]: reduction of `2 ^ x` modulo `2 ^ m + 1` and `2 ^ m - 1`,
and when a signed sum of at most three powers of two is itself plus or minus a power of two.

## Main results

* `Cslib.SetCircuit.Hardness.two_pow_modEq_neg_one_pow`: `2 ^ x ≡ ± 2 ^ (x % m)` modulo
  `2 ^ m + 1`, with sign `(-1) ^ (x / m)`.
* `Cslib.SetCircuit.Hardness.two_pow_modEq_two_pow_iff`: `2 ^ x ≡ 2 ^ y` modulo `2 ^ R - 1` if
  and only if `x ≡ y` modulo `R`.
* `Cslib.SetCircuit.Hardness.two_pow_add_one_dvd_two_pow_add_one_iff`: `2 ^ M + 1 ∣ 2 ^ m + 1`
  if and only if `m` is an odd multiple of `M`.
* `Cslib.SetCircuit.Hardness.signed_three_spread`: if three signed powers of two with distinct
  exponents sum to plus or minus a power of two, the exponents lie within distance `2`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

/-! ### Reduction modulo `2 ^ m + 1` and `2 ^ m - 1` -/

/-- `2 ^ m ≡ -1` modulo `2 ^ m + 1`. -/
theorem two_pow_modEq_neg_one (m : ℕ) : (2 : ℤ) ^ m ≡ -1 [ZMOD 2 ^ m + 1] :=
  Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

/-- Modulo `2 ^ m + 1`, the power `2 ^ x` is `± 2 ^ (x % m)`, with sign `(-1) ^ (x / m)`. -/
theorem two_pow_modEq_neg_one_pow (m x : ℕ) :
    (2 : ℤ) ^ x ≡ (-1) ^ (x / m) * 2 ^ (x % m) [ZMOD 2 ^ m + 1] := by
  calc (2 : ℤ) ^ x = (2 ^ m) ^ (x / m) * 2 ^ (x % m) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ (-1) ^ (x / m) * 2 ^ (x % m) [ZMOD 2 ^ m + 1] :=
        ((two_pow_modEq_neg_one m).pow _).mul_right _

/-- Modulo `2 ^ R + 1`, the power `2 ^ x` only depends on `x` modulo `2 R`. -/
theorem two_pow_modEq_two_pow_of_dvd {R c x : ℕ} (hc : c ≤ x) (h : 2 * R ∣ x - c) :
    (2 : ℤ) ^ x ≡ 2 ^ c [ZMOD 2 ^ R + 1] := by
  obtain ⟨w, hw⟩ := h
  have hx : x = c + R * 2 * w := by rw [mul_comm R 2]; omega
  calc (2 : ℤ) ^ x = 2 ^ c * ((2 ^ R) ^ 2) ^ w := by
        rw [hx, pow_add, ← pow_mul, ← pow_mul, mul_assoc]
    _ ≡ 2 ^ c * ((-1) ^ 2) ^ w [ZMOD 2 ^ R + 1] :=
        (((two_pow_modEq_neg_one R).pow 2).pow w).mul_left _
    _ = 2 ^ c := by norm_num

/-- `2 ^ x ≡ 2 ^ (x % R)` modulo `2 ^ R - 1`. -/
theorem two_pow_modEq_two_pow_mod (R x : ℕ) : 2 ^ x ≡ 2 ^ (x % R) [MOD 2 ^ R - 1] := by
  have h : 2 ^ R ≡ 1 [MOD 2 ^ R - 1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr dvd_rfl |>.symm
  calc 2 ^ x = (2 ^ R) ^ (x / R) * 2 ^ (x % R) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 1 ^ (x / R) * 2 ^ (x % R) [MOD 2 ^ R - 1] := (h.pow _).mul_right _
    _ = 2 ^ (x % R) := by rw [one_pow, one_mul]

/-- `2 ^ x ≡ 2 ^ y` modulo `2 ^ R - 1` exactly when `x ≡ y` modulo `R`. -/
theorem two_pow_modEq_two_pow_iff {R x y : ℕ} :
    2 ^ x ≡ 2 ^ y [MOD 2 ^ R - 1] ↔ x ≡ y [MOD R] := by
  constructor
  · intro h
    rcases Nat.lt_or_ge R 2 with hR | hR
    · obtain rfl | rfl : R = 0 ∨ R = 1 := by omega
      · rw [pow_zero, Nat.sub_self, Nat.modEq_zero_iff] at h
        exact Nat.modEq_zero_iff.2 (Nat.pow_right_injective le_rfl h)
      · exact Nat.modEq_one
    have hlt : ∀ i < R, 2 ^ i < 2 ^ R - 1 := fun i hi => by
      have h1 : 2 ^ i ≤ 2 ^ (R - 1) := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega)
      have h2 : 2 ^ R = 2 * 2 ^ (R - 1) := by rw [← pow_succ']; congr 1; omega
      have h3 : 2 ≤ 2 ^ (R - 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (R - 1) := Nat.pow_le_pow_right (by norm_num : 2 > 0) (by omega)
      omega
    have hR0 : 0 < R := by omega
    have h' :=
      ((two_pow_modEq_two_pow_mod R x).symm.trans h).trans (two_pow_modEq_two_pow_mod R y)
    have := Nat.ModEq.eq_of_lt_of_lt h' (hlt _ (Nat.mod_lt _ hR0)) (hlt _ (Nat.mod_lt _ hR0))
    exact Nat.pow_right_injective le_rfl this
  · intro h
    have h' : 2 ^ (x % R) = 2 ^ (y % R) := by rw [h]
    calc 2 ^ x ≡ 2 ^ (x % R) [MOD 2 ^ R - 1] := two_pow_modEq_two_pow_mod R x
      _ = 2 ^ (y % R) := h'
      _ ≡ 2 ^ y [MOD 2 ^ R - 1] := (two_pow_modEq_two_pow_mod R y).symm

/-! ### Signed sums of powers of two -/

/-- A signed number `σ x` with `σ = ± 1` and `x ≥ 0` lies in `[-x, x]`. -/
theorem sign_mul_bounds {σ x : ℤ} (h : σ = 1 ∨ σ = -1) (hx : 0 ≤ x) : -x ≤ σ * x ∧ σ * x ≤ x := by
  rcases h with rfl | rfl <;> constructor <;> linarith

/-- If `2 ^ x * m = ± 2 ^ k` with `m` odd, then `m = ± 1`. -/
theorem eq_one_or_neg_one_of_two_pow_mul_eq {x k : ℕ} {m ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hm : Odd m) (h : 2 ^ x * m = ε * 2 ^ k) : m = 1 ∨ m = -1 := by
  have hdvd : m ∣ 2 ^ k := by
    refine ⟨ε * 2 ^ x, ?_⟩
    rcases hε with rfl | rfl
    · linear_combination -h
    · linear_combination h
  have habs : m.natAbs ∣ 2 ^ k := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 habs
  have hodd : Odd m.natAbs := Int.natAbs_odd.mpr hm
  rcases l with _ | l
  · simpa using Int.natAbs_eq_iff.mp hl
  · rw [hl, pow_succ, Nat.odd_mul] at hodd
    exact absurd hodd.2 (by decide)

/-- Three signed powers of two with exponents `x < y < z` sum to `± 2 ^ k` only if `z = x + 2`. -/
private theorem signed_three_sorted {x y z k : ℕ} {σ₁ σ₂ σ₃ ε : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) (hε : ε = 1 ∨ ε = -1) (hxy : x < y)
    (hyz : y < z) (h : σ₁ * 2 ^ x + σ₂ * 2 ^ y + σ₃ * 2 ^ z = ε * 2 ^ k) : z = x + 2 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hyz
  set n : ℤ := σ₂ * 2 ^ p + σ₃ * 2 ^ (p + q + 1) with hn
  have hm : 2 ^ x * (σ₁ + 2 * n) = ε * 2 ^ k := by rw [← h, hn]; ring
  have hodd : Odd (σ₁ + 2 * n) := by
    rcases h₁ with rfl | rfl
    · exact ⟨n, by ring⟩
    · exact ⟨n - 1, by ring⟩
  have hn1 : n = 0 ∨ n = 1 ∨ n = -1 := by
    rcases eq_one_or_neg_one_of_two_pow_mul_eq hε hodd hm with h | h <;>
      rcases h₁ with rfl | rfl <;> omega
  have hp : p = 0 := by
    rcases p with _ | p
    · rfl
    · exfalso
      have hn0 : n = 0 := by
        have : n = 2 * (σ₂ * 2 ^ p + σ₃ * 2 ^ (p + q + 1)) := by rw [hn]; ring
        omega
      have h0 : (2 : ℤ) ^ (p + 1) * (σ₂ + 2 * σ₃ * 2 ^ q) = 0 := by rw [← hn0, hn]; ring
      have h2 : σ₂ + 2 * σ₃ * 2 ^ q = 0 :=
        (mul_eq_zero.1 h0).resolve_left (by positivity)
      have hq : (0 : ℤ) < 2 ^ q := by positivity
      rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> omega
  subst hp
  have hq : ((2 ^ q : ℕ) : ℤ) = 1 := by
    have : n = σ₂ + 2 * σ₃ * 2 ^ q := by rw [hn]; ring
    have hpos : (0 : ℤ) < 2 ^ q := by positivity
    push_cast
    rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> omega
  have : q = 0 := (Nat.pow_eq_one.1 (by exact_mod_cast hq)).resolve_left (by norm_num)
  omega

/-- Three signed powers of two with distinct exponents sum to `± 2 ^ k` only if all exponents
lie within distance `2` of each other. -/
theorem signed_three_spread {x y z k : ℕ} {σ₁ σ₂ σ₃ ε : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) (hε : ε = 1 ∨ ε = -1) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) (h : σ₁ * 2 ^ x + σ₂ * 2 ^ y + σ₃ * 2 ^ z = ε * 2 ^ k) :
    max x (max y z) ≤ min x (min y z) + 2 := by
  rcases Nat.lt_or_gt_of_ne hxy with hxy | hxy <;> rcases Nat.lt_or_gt_of_ne hyz with hyz | hyz <;>
    rcases Nat.lt_or_gt_of_ne hxz with hxz | hxz
  · have := signed_three_sorted h₁ h₂ h₃ hε hxy hyz h; omega
  · omega
  · have := signed_three_sorted h₁ h₃ h₂ hε hxz hyz.lt (by linarith); omega
  · have := signed_three_sorted h₃ h₁ h₂ hε hxz hxy (by linarith); omega
  · have := signed_three_sorted h₂ h₁ h₃ hε hxy hxz (by linarith); omega
  · have := signed_three_sorted h₂ h₃ h₁ hε hyz hxz (by linarith); omega
  · omega
  · have := signed_three_sorted h₃ h₂ h₁ hε hyz hxy (by linarith); omega

/-- `2 ^ M + 1 ∣ 2 ^ m + 1` if and only if `m` is an odd multiple of `M`. -/
theorem two_pow_add_one_dvd_two_pow_add_one_iff {M m : ℕ} (hM : 1 ≤ M) :
    2 ^ M + 1 ∣ 2 ^ m + 1 ↔ M ∣ m ∧ Odd (m / M) := by
  have hk : m % M < M := Nat.mod_lt _ (by omega)
  have hkM : (2 : ℤ) ^ (m % M) < 2 ^ M := pow_lt_pow_right₀ (by norm_num) hk
  have hk1 : (1 : ℤ) ≤ 2 ^ (m % M) := one_le_pow₀ (by norm_num)
  have hcast : 2 ^ M + 1 ∣ 2 ^ m + 1 ↔ (2 ^ M + 1 : ℤ) ∣ (-1) ^ (m / M) * 2 ^ (m % M) + 1 := by
    rw [← ((two_pow_modEq_neg_one_pow M m).add_right 1).dvd_iff]
    exact_mod_cast Int.natCast_dvd_natCast.symm
  rw [hcast, Nat.dvd_iff_mod_eq_zero]
  rcases neg_one_pow_eq_or ℤ (m / M) with hq | hq
  · have hev : ¬Odd (m / M) := fun ho => by rw [ho.neg_one_pow] at hq; norm_num at hq
    simp only [hq, one_mul, hev, and_false, iff_false]
    intro hd
    have := Int.le_of_dvd (by positivity) hd
    omega
  · have hod : Odd (m / M) := by
      by_contra he
      rw [(Nat.not_odd_iff_even.1 he).neg_one_pow] at hq
      norm_num at hq
    simp only [hq, hod, and_true]
    constructor
    · intro hd
      have h0 : -1 * 2 ^ (m % M) + 1 = (0 : ℤ) :=
        Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      have : ((2 ^ (m % M) : ℕ) : ℤ) = 1 := by push_cast; omega
      exact (Nat.pow_eq_one.1 (by exact_mod_cast this)).resolve_left (by norm_num)
    · intro h0
      rw [h0]
      simp

end Cslib.SetCircuit.Hardness
