/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
public import CslibFrontier.Computability.SetCircuit.Hardness.SignedPowers
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading out divisors of a shaped number from the summand of a split

Lemmas 5.3 ("Readout") and 5.4 ("Divisor tests on a summand") of
[Anonymous][Anonymous2026SetCircuits]. Write `R_r = 2 ^ r - 1` and `D_r = 2 ^ R_r + 1`. Modulo
`D_r`, the double power `dpow n` (for `n ≥ 1`) is `dpow (n % r)` if `r ∤ n` and `-2` if `r ∣ n`.
For `N = 2 ^ z + 2 * dpow u` and `y = N - dpow t`, this lets a divisibility test `D_r ∣ y + dpow a`
detect both `D_r ∣ N` and `r ∣ t - a`.

## Main results

* `Cslib.SetCircuit.Hardness.dpow_modEq_signed`: the reduction of `dpow n` modulo `D_r`.
* `Cslib.SetCircuit.Hardness.readout_dvd_iff` (Lemma 5.3).
* `Cslib.SetCircuit.Hardness.split_tests` (Lemma 5.4).

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise

/-- `2 (2 ^ r - 1)` divides `2 ^ n - 2 ^ c` when `1 ≤ c ≤ n` and `r ∣ n - c`. -/
theorem two_mul_two_pow_sub_one_dvd {r c n : ℕ} (hc : 1 ≤ c) (hcn : c ≤ n) (hd : r ∣ n - c) :
    2 * (2 ^ r - 1) ∣ 2 ^ n - 2 ^ c := by
  obtain ⟨k, hk⟩ := hd
  have hn : 2 ^ n = 2 ^ c * (2 ^ r) ^ k := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hn, ← Nat.mul_sub_one]
  exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (by simpa using Nat.sub_dvd_pow_sub_pow (2 ^ r) 1 k)

/-- Modulo `D_r = 2 ^ (2 ^ r - 1) + 1`, for `n ≥ 1` the double power `dpow n` is congruent to
`dpow (n % r)` if `r ∤ n`, and to `-2 = -dpow 0` if `r ∣ n`. -/
theorem dpow_modEq_signed {r n : ℕ} (hn : 1 ≤ n) :
    ((dpow n : ℕ) : ℤ) ≡ (if n % r = 0 then -1 else 1) * 2 ^ 2 ^ (n % r)
      [ZMOD 2 ^ (2 ^ r - 1) + 1] := by
  simp only [dpow]
  push_cast
  split_ifs with h0
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr => by rw [hr, Nat.mod_zero] at h0; omega
    have hrn : r ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h0)
    have key := two_pow_modEq_two_pow_of_dvd (R := 2 ^ r - 1)
      (Nat.pow_le_pow_right (by norm_num) hrn)
      (two_mul_two_pow_sub_one_dvd (by omega) hrn
        (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h0) dvd_rfl))
    refine key.trans ?_
    have : (2 : ℤ) ^ 2 ^ r = 2 * 2 ^ (2 ^ r - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := r); omega
    rw [this, h0]
    calc (2 : ℤ) * 2 ^ (2 ^ r - 1) ≡ 2 * -1 [ZMOD 2 ^ (2 ^ r - 1) + 1] :=
          (two_pow_modEq_neg_one _).mul_left 2
      _ = -1 * 2 ^ 2 ^ 0 := by norm_num
  · rw [one_mul]
    have hle : n % r ≤ n := Nat.mod_le n r
    exact two_pow_modEq_two_pow_of_dvd (Nat.pow_le_pow_right (by norm_num) hle)
      (two_mul_two_pow_sub_one_dvd (by omega) hle (Nat.dvd_sub_mod n))

/-- `σ = 1 ∨ σ = -1` for the sign `if p then -1 else 1`. -/
private theorem ite_neg_one_one_eq (p : Prop) [Decidable p] :
    ((if p then -1 else 1 : ℤ) = 1 ∨ (if p then -1 else 1 : ℤ) = -1) := by
  split_ifs <;> simp

/-- The key step of Lemma 5.3: for `j ≠ a`, `a ≥ 20` and any `i`, the number
`±dpow j - 2 (±dpow i) - dpow a` (signs as in `dpow_modEq_signed`) is not `± 2 ^ k`. -/
theorem signed_dpow_ne {i j a k : ℕ} {st su ε : ℤ} (hst : st = 1 ∨ st = -1)
    (hsu : su = 1 ∨ su = -1) (hε : ε = 1 ∨ ε = -1) (hst0 : j ≠ 0 → st = 1)
    (hsu0 : i = 0 → su = -1) (hja : j ≠ a) (ha : 20 ≤ a)
    (h : st * 2 ^ 2 ^ j + -su * 2 ^ (2 ^ i + 1) + -1 * 2 ^ 2 ^ a = ε * 2 ^ k) : False := by
  have hA : 2 ^ 20 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  by_cases h10 : j = 1 ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := h10
    rw [hst0 one_ne_zero, hsu0 rfl] at h
    have e : (2 : ℤ) ^ 2 ^ a = 2 ^ 3 * (2 * 2 ^ (2 ^ a - 4)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have h' : (2 : ℤ) ^ 3 * (1 - 2 * 2 ^ (2 ^ a - 4)) = ε * 2 ^ k := by
      rw [e] at h
      linear_combination h
    have hodd : Odd (1 - 2 * (2 : ℤ) ^ (2 ^ a - 4)) := ⟨-(2 ^ (2 ^ a - 4)), by ring⟩
    have h2 : (2 : ℤ) ≤ 2 ^ (2 ^ a - 4) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ a - 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    rcases eq_one_or_neg_one_of_two_pow_mul_eq hε hodd h' with h1 | h1 <;> omega
  · have hne13 : 2 ^ j ≠ 2 ^ a := fun h => hja (Nat.pow_right_injective le_rfl h)
    have hne12 : 2 ^ j ≠ 2 ^ i + 1 := by
      intro h
      rcases i with _ | i
      · exact h10 ⟨Nat.pow_right_injective le_rfl (by simpa using h), rfl⟩
      · rcases j with _ | j
        · have : 0 < 2 ^ i := by positivity
          rw [pow_succ] at h
          omega
        · rw [pow_succ, pow_succ] at h
          omega
    have hne23 : 2 ^ i + 1 ≠ 2 ^ a := by
      intro h
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rcases i with _ | i
      · omega
      · rw [pow_succ, pow_succ] at h
        omega
    have hs := signed_three_spread hst (by rcases hsu with rfl | rfl <;> simp) (by simp) hε
      hne12 hne23.symm.symm hne13 h
    have h1 : 2 ^ j ≤ 2 ^ a + 2 := by omega
    have h2 : 2 ^ a ≤ 2 ^ j + 2 := by omega
    rcases Nat.lt_or_gt_of_ne hja with hlt | hlt
    · have : 2 ^ (j + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this
      omega
    · have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      rw [pow_succ] at this
      omega

/-- Lemma 5.3 (Readout). Let `N = 2 ^ z + 2 * dpow u` and `y = N - dpow t > 0` with `u, t ≥ 1`
and `20 ≤ a < r`. Then `D_r = 2 ^ (2 ^ r - 1) + 1` divides `y + dpow a` if and only if
`D_r ∣ N` and `r ∣ t - a`. -/
theorem readout_dvd_iff {z u t a r y N : ℕ} (hN : N = 2 ^ z + 2 * dpow u)
    (hy : y = N - dpow t) (hy0 : 0 < y) (hu : 1 ≤ u) (ht : 1 ≤ t) (ha : 20 ≤ a) (har : a < r) :
    2 ^ (2 ^ r - 1) + 1 ∣ y + dpow a ↔ 2 ^ (2 ^ r - 1) + 1 ∣ N ∧ (r : ℤ) ∣ t - a := by
  have hcast : ∀ m : ℕ, 2 ^ (2 ^ r - 1) + 1 ∣ m ↔ (2 ^ (2 ^ r - 1) + 1 : ℤ) ∣ m := fun m => by
    exact_mod_cast Int.natCast_dvd_natCast.symm
  rw [hcast, hcast]
  have hyz : ((y + dpow a : ℕ) : ℤ) = 2 ^ z + 2 * (dpow u : ℤ) - dpow t + dpow a := by
    have : dpow t ≤ N := by omega
    rw [hy, Nat.cast_add, Nat.cast_sub this, hN]
    push_cast
    ring
  have hNz : ((N : ℕ) : ℤ) = 2 ^ z + 2 * (dpow u : ℤ) := by
    rw [hN]
    push_cast
    ring
  have hamod : a % r = a := Nat.mod_eq_of_lt (by omega)
  have hρa := dpow_modEq_signed (r := r) (n := a) (by omega)
  rw [hamod, ite_eq_right (by omega), one_mul] at hρa
  have hρt := dpow_modEq_signed (r := r) ht
  have hρu := dpow_modEq_signed (r := r) hu
  by_cases hj : t % r = a
  · have hdvd : (r : ℤ) ∣ t - a := by
      refine ⟨(t / r : ℕ), ?_⟩
      have := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod t r)
      rw [hj, Nat.cast_add, Nat.cast_mul] at this
      linarith
    simp only [hdvd, and_true]
    rw [hj, ite_eq_right (by omega), one_mul] at hρt
    apply Int.ModEq.dvd_iff
    rw [hyz, hNz]
    have h1 := ((Int.ModEq.refl (2 ^ z + 2 * (dpow u : ℤ))).sub (hρt.trans hρa.symm)).add_right
      (dpow a : ℤ)
    rwa [sub_add_cancel] at h1
  · have hndvd : ¬(r : ℤ) ∣ t - a := by
      intro h
      have h' := Int.natCast_modEq_iff.1 (Int.modEq_iff_dvd.2 h)
      unfold Nat.ModEq at h'
      omega
    simp only [hndvd, and_false, iff_false]
    intro hdiv
    have hjr : t % r < r := Nat.mod_lt _ (by omega)
    have hir : u % r < r := Nat.mod_lt _ (by omega)
    generalize hjd : t % r = j at hρt hj hjr
    generalize hid : u % r = i at hρu hir
    set st : ℤ := if j = 0 then -1 else 1 with hst
    set su : ℤ := if i = 0 then -1 else 1 with hsu
    set ε : ℤ := (-1) ^ (z / (2 ^ r - 1)) with hε
    set k := z % (2 ^ r - 1) with hk
    have hz := two_pow_modEq_neg_one_pow (2 ^ r - 1) z
    have hcong : ((y + dpow a : ℕ) : ℤ) ≡ ε * 2 ^ k + 2 * (su * 2 ^ 2 ^ i) - st * 2 ^ 2 ^ j +
        2 ^ 2 ^ a [ZMOD 2 ^ (2 ^ r - 1) + 1] := by
      rw [hyz]
      exact ((hz.add (hρu.mul_left 2)).sub hρt).add hρa
    have hdiv' := hcong.dvd_iff.1 hdiv
    -- Size bounds.
    set B : ℤ := 2 ^ 2 ^ (r - 1) with hB
    set H : ℤ := 2 ^ (2 ^ r - 3) with hH
    have hpowr : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hr8 : 8 ≤ 2 ^ (r - 1) := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : ∀ m < r, (2 : ℤ) ^ 2 ^ m ≤ B := fun m hm =>
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4B : 4 * B ≤ H := by
      calc 4 * B = 2 ^ (2 ^ (r - 1) + 2) := by
            rw [hB, pow_add]
            ring
        _ ≤ H := pow_le_pow_right₀ (by norm_num) (by omega)
    have hkr : k < 2 ^ r - 1 := Nat.mod_lt z (by omega)
    have hkH : (2 : ℤ) ^ k ≤ 2 * H := by
      calc (2 : ℤ) ^ k ≤ 2 ^ (2 ^ r - 3 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * H := by
          rw [pow_succ]
          ring
    have hDH : (2 : ℤ) ^ (2 ^ r - 1) + 1 = 4 * H + 1 := by
      have : 2 ^ r - 1 = 2 ^ r - 3 + 2 := by omega
      rw [hH, this, pow_add]
      ring
    have hεb : ε = 1 ∨ ε = -1 := neg_one_pow_eq_or ℤ _
    have hstb : st = 1 ∨ st = -1 := ite_neg_one_one_eq (j = 0)
    have hsub : su = 1 ∨ su = -1 := ite_neg_one_one_eq (i = 0)
    have b1 := sign_mul_bounds hεb (x := 2 ^ k) (by positivity)
    have b2 := sign_mul_bounds hstb (x := 2 ^ 2 ^ j) (by positivity)
    have b3 := sign_mul_bounds hsub (x := 2 ^ 2 ^ i) (by positivity)
    have hBj := hle j hjr
    have hBi := hle i hir
    have hBa := hle a (by omega)
    have hapos : (0 : ℤ) < 2 ^ 2 ^ a := by positivity
    have hX := Int.eq_zero_of_abs_lt_dvd hdiv' (by
      rw [hDH, abs_lt]
      constructor <;> linarith)
    refine signed_dpow_ne (i := i) (j := j) (a := a) (k := k) (st := st) (su := su) (ε := ε)
      hstb hsub hεb (fun h => by rw [hst, ite_eq_right h]) (fun h => by rw [hsu, ite_eq_left h])
      (by omega) ha ?_
    rw [pow_succ]
    linear_combination -hX

/-! ### Lemma 5.4 -/

/-- For even `n`, `dpow n ≡ 2` modulo `7`. -/
theorem dpow_mod_seven {n : ℕ} (hn : Even n) : dpow n % 7 = 2 := by
  have h3 : 2 ^ n % 3 = 1 := by
    have h := two_pow_modEq_two_pow_mod 2 n
    rw [Nat.even_iff.1 hn] at h
    exact h
  have h := two_pow_modEq_two_pow_mod 3 (2 ^ n)
  rw [h3] at h
  exact h

/-- `2 ^ z ≡ 1` modulo `7` for `3 ∣ z`. -/
theorem two_pow_mod_seven {z : ℕ} (hz : 3 ∣ z) : 2 ^ z % 7 = 1 := by
  have h := two_pow_modEq_two_pow_mod 3 z
  rw [Nat.dvd_iff_mod_eq_zero.1 hz] at h
  exact h

/-- `dpow r + 2 = 2 (2 ^ (2 ^ r - 1) + 1)`. -/
theorem dpow_add_two_eq (r : ℕ) : dpow r + 2 = 2 * (2 ^ (2 ^ r - 1) + 1) := by
  have : dpow r = 2 * 2 ^ (2 ^ r - 1) := by
    rw [dpow, ← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := r); omega
  omega

/-- Lemma 5.4 (Divisor tests on a summand). Let `T ≥ 200` be even, `R` a set of numbers
`r > T + 5` coprime to `10`, and `10 b ≤ T - 200`. For a shaped `N` and a split `(t, y)` of `N`
with address `v = (t - T) / 10`, the number `2 (y + dpow (T - 10 b))` lies in `V`, and it lies in
`dplus R * V` if and only if some `r ∈ R` with `r ∣ v + b` satisfies `2 ^ (2 ^ r - 1) + 1 ∣ N`. -/
theorem split_tests {T b N t y : ℕ} {R : Set ℕ} (hTe : Even T) (hT : 200 ≤ T)
    (hR : ∀ r ∈ R, T + 5 < r ∧ Nat.Coprime r 10) (hb : 10 * b ≤ T - 200)
    (hN : IsShaped T N) (hs : IsSplit T N t y) :
    2 * (y + dpow (T - 10 * b)) ∈ V ∧
      (2 * (y + dpow (T - 10 * b)) ∈ dplus R * V ↔
        ∃ r ∈ R, r ∣ (t - T) / 10 + b ∧ 2 ^ (2 ^ r - 1) + 1 ∣ N) := by
  obtain ⟨z, u, hz6, hTu, hu30, rfl⟩ := hN
  obtain ⟨hNt, hy0, hTt, ht30⟩ := hs
  obtain ⟨T', rfl⟩ := hTe
  have hy' : y = 2 ^ z + 2 * dpow u - dpow t := by omega
  have hu1 : 1 ≤ u := by omega
  have ht1 : 1 ≤ t := by omega
  have ha20 : 20 ≤ T' + T' - 10 * b := by omega
  have hz := two_pow_mod_seven (dvd_trans (by norm_num) hz6)
  have hu := dpow_mod_seven (n := u) (Nat.even_iff.2 (by omega))
  have ht := dpow_mod_seven (n := t) (Nat.even_iff.2 (by omega))
  have ha := dpow_mod_seven (n := T' + T' - 10 * b) (Nat.even_iff.2 (by omega))
  have h7 : (y + dpow (T' + T' - 10 * b)) % 7 = 5 := by omega
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hmem : 2 * (y + dpow (T' + T' - 10 * b)) ∈ dplus R * V ↔
      ∃ r ∈ R, 2 ^ (2 ^ r - 1) + 1 ∣ y + dpow (T' + T' - 10 * b) := by
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, w, -, hw⟩
      refine ⟨r, hr, w, ?_⟩
      simp only at hw
      rw [dpow_add_two_eq] at hw
      linarith
    · rintro ⟨r, hr, w, hw⟩
      refine ⟨dpow r + 2, ⟨r, hr, rfl⟩, w, ⟨?_, fun h => ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos w with h0 | h0
        · rw [h0, mul_zero] at hw; omega
        · exact h0
      · have : 7 ∣ y + dpow (T' + T' - 10 * b) := hw ▸ h.mul_left _
        omega
      · simp only
        rw [dpow_add_two_eq, hw]; ring
  rw [hmem]
  clear hmem
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [readout_dvd_iff rfl hy' hy0 hu1 ht1 ha20 (by have := (hR r hr).1; omega)]
  have h10 : (t : ℤ) - ((T' + T' - 10 * b : ℕ) : ℤ) =
      ((10 * ((t - (T' + T')) / 10 + b) : ℕ) : ℤ) := by
    rw [← Nat.cast_sub (by omega)]
    congr 1
    omega
  rw [h10, Int.natCast_dvd_natCast, (hR r hr).2.dvd_mul_left, and_comm]

end Cslib.SetCircuit.Hardness
