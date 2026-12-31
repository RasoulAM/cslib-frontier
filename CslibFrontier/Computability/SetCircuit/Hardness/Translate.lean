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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility of a translate

Lemma 5.5 ("Divisibility of a translate") of [Anonymous][Anonymous2026SetCircuits], and the
coprimality of `h = 2 ^ d + 1` with every admissible scale used in Proposition 5.6.

For even `λ ≥ 4`, `d = 2 ^ 2 ^ (e + 1) + 1 > λ + 3` and `h = 2 ^ d + 1`, the number
`N = 2 ^ z + 2 * dpow u` (with `z` even and `u > T`) satisfies `h ∣ J T * N + 2 ^ λ - 1` exactly
when `2 ^ (e + 1)` exactly divides `u - T` and `z ≡ 2 ^ u + 1 + λ (mod d)`. The proof reduces
`J T * N = 2 ^ α + 2 ^ β` modulo `h` to a sum of two signed powers `± 2 ^ (α % d) ± 2 ^ (β % d)`
and determines when such a sum is `1 - 2 ^ λ` modulo `h`.

## Main results

* `Cslib.SetCircuit.Hardness.dvd_J_mul_add_iff` (Lemma 5.5).
* `Cslib.SetCircuit.Hardness.coprime_two_pow_add_one_of_admissible`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

/-! ### Two signed powers of two -/

/-- `σ₁ + σ₂ 2 ^ y = 1 - 2 ^ l` with `y ≥ 1` and `l ≥ 3` forces `σ₁ = 1`, `σ₂ = -1`, `y = l`. -/
private theorem signed_two_eq_one_sub_aux {y l : ℕ} {σ₁ σ₂ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (hy : 1 ≤ y) (hl : 3 ≤ l) (h : σ₁ + σ₂ * 2 ^ y = 1 - 2 ^ l) :
    σ₁ = 1 ∧ y = l ∧ σ₂ = -1 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hy
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  have hL : (2 : ℤ) ≤ 2 ^ l :=
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY : (0 : ℤ) < 2 ^ y := by positivity
  rw [pow_succ, pow_succ, pow_succ] at h
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · linarith
  · refine ⟨rfl, ?_, rfl⟩
    have : (2 : ℤ) ^ y = 2 ^ (l + 1) := by rw [pow_succ]; linarith
    have := Nat.pow_right_injective le_rfl (by exact_mod_cast this : 2 ^ y = 2 ^ (l + 1))
    omega
  · linarith
  · exfalso
    rcases y with _ | y
    · simp only [pow_zero] at h; linarith
    · rw [pow_succ] at h; omega

/-- Two signed powers of two sum to `1 - 2 ^ l` (`l ≥ 3`) only as `2 ^ 0 - 2 ^ l`. -/
theorem signed_two_eq_one_sub {x y l : ℕ} {σ₁ σ₂ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (hl : 3 ≤ l) (h : σ₁ * 2 ^ x + σ₂ * 2 ^ y = 1 - 2 ^ l) :
    (x = 0 ∧ σ₁ = 1 ∧ y = l ∧ σ₂ = -1) ∨ (y = 0 ∧ σ₂ = 1 ∧ x = l ∧ σ₁ = -1) := by
  have hl' : (2 : ℤ) ^ l = 2 * 2 ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
  rcases x with _ | x <;> rcases y with _ | y
  · exfalso
    simp only [pow_zero, mul_one] at h
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega
  · left
    obtain ⟨a, b, c⟩ :=
      signed_two_eq_one_sub_aux (y := y + 1) h₁ h₂ (by omega) hl (by simpa using h)
    exact ⟨rfl, a, b, c⟩
  · right
    obtain ⟨a, b, c⟩ := signed_two_eq_one_sub_aux (y := x + 1) h₂ h₁ (by omega) hl
      (by rw [pow_zero, mul_one] at h; linarith)
    exact ⟨rfl, a, b, c⟩
  · exfalso
    rw [pow_succ, pow_succ] at h
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> omega

/-- `2 * 2 ^ x ≤ 2 ^ m` for `x < m`. -/
private theorem two_mul_two_pow_le {x m : ℕ} (h : x < m) : 2 * (2 : ℤ) ^ x ≤ 2 ^ m := by
  rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) h

/-- The sorted case of `signed_two_ne`. -/
private theorem two_pow_add_two_pow_ne_aux {x y l d : ℕ} (hyx : y ≤ x) (hx : x < d)
    (hl : 2 ≤ l) (hld : l + 3 < d) : (2 : ℤ) ^ x + 2 ^ y ≠ 2 ^ d + 2 - 2 ^ l := by
  intro h
  have hG : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hL : 8 * (2 : ℤ) ^ l ≤ 2 ^ (d - 1) := by
    calc 8 * (2 : ℤ) ^ l = 2 ^ (l + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL4 : (4 : ℤ) ≤ 2 ^ l :=
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have hYX : (2 : ℤ) ^ y ≤ 2 ^ x := pow_le_pow_right₀ (by norm_num) hyx
  have hXG : (2 : ℤ) ^ x ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hxd : x = d - 1 := by
    by_contra hne
    have := two_mul_two_pow_le (show x < d - 1 by omega)
    linarith
  subst hxd
  have hyd : y < d - 1 := by
    by_contra hne
    have : (2 : ℤ) ^ (d - 1) ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have := two_mul_two_pow_le hyd
  linarith

/-- Two signed powers of two with exponents below `d` never sum to `2 ^ d + 2 - 2 ^ l` for
`2 ≤ l` and `l + 3 < d`. -/
theorem signed_two_ne {x y l d : ℕ} {σ₁ σ₂ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (hx : x < d) (hy : y < d) (hl : 2 ≤ l) (hld : l + 3 < d) :
    σ₁ * 2 ^ x + σ₂ * 2 ^ y ≠ 2 ^ d + 2 - 2 ^ l := by
  intro h
  have hG : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hL : (2 : ℤ) ^ l ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hXG : (2 : ℤ) ^ x ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hYG : (2 : ℤ) ^ y ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hX : (0 : ℤ) < 2 ^ x := by positivity
  have hY : (0 : ℤ) < 2 ^ y := by positivity
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rcases le_total y x with hyx | hxy
    · exact two_pow_add_two_pow_ne_aux hyx hx hl hld (by linarith)
    · exact two_pow_add_two_pow_ne_aux hxy hy hl hld (by linarith)
  all_goals linarith

/-! ### Lemma 5.5 -/

/-- `(-1) ^ q = 1` exactly for even `q`, and `(-1) ^ q = -1` exactly for odd `q`. -/
private theorem neg_one_pow_eq_iff (q : ℕ) :
    ((-1 : ℤ) ^ q = 1 ↔ Even q) ∧ ((-1 : ℤ) ^ q = -1 ↔ Odd q) :=
  ⟨neg_one_pow_eq_one_iff_even (by norm_num), neg_one_pow_eq_neg_one_iff_odd (by norm_num)⟩

/-- The reduction of `h ∣ 2 ^ α + 2 ^ β + 2 ^ l - 1` for odd `α`, with `h = 2 ^ d + 1`. -/
theorem two_pow_add_one_dvd_iff {α β l d : ℕ} (hα : Odd α) (hl : 3 ≤ l) (hld : l + 3 < d) :
    (2 ^ d + 1 : ℤ) ∣ 2 ^ α + 2 ^ β + 2 ^ l - 1 ↔
      α % d = l ∧ Odd (α / d) ∧ β % d = 0 ∧ Even (β / d) := by
  have hd0 : 0 < d := by omega
  have hcong := (((two_pow_modEq_neg_one_pow d α).add (two_pow_modEq_neg_one_pow d β)).add_right
    ((2 : ℤ) ^ l)).sub_right 1
  rw [hcong.dvd_iff]
  have hsα := neg_one_pow_eq_or ℤ (α / d)
  have hsβ := neg_one_pow_eq_or ℤ (β / d)
  have hαd : α % d < d := Nat.mod_lt _ hd0
  have hβd : β % d < d := Nat.mod_lt _ hd0
  constructor
  · rintro ⟨c, hc⟩
    have hXα := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show α % d ≤ d - 1 by omega)
    have hXβ := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show β % d ≤ d - 1 by omega)
    have hLd := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) (show l ≤ d - 1 by omega)
    have hG : (2 : ℤ) ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have hl1 : (1 : ℤ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    have b1 := sign_mul_bounds hsα (x := 2 ^ (α % d)) (by positivity)
    have b2 := sign_mul_bounds hsβ (x := 2 ^ (β % d)) (by positivity)
    have hc0 : 0 ≤ c := by
      by_contra hneg
      have : (2 ^ d + 1 : ℤ) * c ≤ -(2 ^ d + 1) := by nlinarith
      linarith
    have hc1 : c ≤ 1 := by
      by_contra hbig
      have : (2 ^ d + 1 : ℤ) * 2 ≤ (2 ^ d + 1) * c := by nlinarith
      linarith
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rcases signed_two_eq_one_sub (x := α % d) (y := β % d) hsα hsβ hl (by linarith) with
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exfalso
        have hev := (neg_one_pow_eq_iff (α / d)).1.1 h2
        have : Even α := by rw [← Nat.div_add_mod α d, h1, add_zero]; exact hev.mul_left d
        exact Nat.not_even_iff_odd.2 hα this
      · exact ⟨h3, (neg_one_pow_eq_iff (α / d)).2.1 h4, h1, (neg_one_pow_eq_iff (β / d)).1.1 h2⟩
    · exact (signed_two_ne (l := l) hsα hsβ hαd hβd (by omega) hld (by linarith)).elim
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h3, (neg_one_pow_eq_iff (α / d)).2.2 h2, (neg_one_pow_eq_iff (β / d)).1.2 h4]
    simp

/-- For `d = 2 ^ 2 ^ (e + 1) + 1`, `d ∣ 2 ^ m + 1` exactly when `2 ^ (e + 1)` exactly divides
`m`. -/
theorem fermat_dvd_two_pow_add_one_iff {e m : ℕ} :
    2 ^ 2 ^ (e + 1) + 1 ∣ 2 ^ m + 1 ↔ 2 ^ (e + 1) ∣ m ∧ ¬2 ^ (e + 2) ∣ m := by
  rw [two_pow_add_one_dvd_two_pow_add_one_iff Nat.one_le_two_pow]
  refine and_congr_right fun ⟨q, hq⟩ => ?_
  have hM : 0 < 2 ^ (e + 1) := by positivity
  rw [hq, Nat.mul_div_cancel_left _ hM, pow_succ 2 (e + 1), Nat.mul_dvd_mul_iff_left hM,
    Nat.odd_iff]
  omega

/-- For odd `d` and `T ≥ 1`, `d ∣ 2 ^ T (2 ^ m + 1)` with even quotient exactly when
`d ∣ 2 ^ m + 1`. -/
theorem mod_eq_zero_even_div_iff {d T W : ℕ} (hd : Odd d) (hT : 1 ≤ T) :
    (2 ^ T * W) % d = 0 ∧ Even (2 ^ T * W / d) ↔ d ∣ W := by
  have hd0 : 0 < d := hd.pos
  constructor
  · rintro ⟨h, -⟩
    exact ((Nat.coprime_two_right.2 hd).pow_right T).dvd_of_dvd_mul_left
      (Nat.dvd_of_mod_eq_zero h)
  · rintro ⟨w, rfl⟩
    have h2 : 2 ^ T * (d * w) = d * (2 ^ T * w) := by ring
    rw [h2, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hd0]
    refine ⟨rfl, ?_⟩
    obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
    exact ⟨2 ^ T * w, by ring⟩

/-- If `d ∣ 2 ^ (u - T) + 1` then `2 ^ T - 1 + z ≡ l` and `z ≡ 2 ^ u + 1 + l` modulo `d` are
equivalent. -/
theorem modEq_iff_of_dvd {d T u z l : ℕ} (hu : T ≤ u)
    (h : d ∣ 2 ^ (u - T) + 1) : 2 ^ T - 1 + z ≡ l [MOD d] ↔ z ≡ 2 ^ u + 1 + l [MOD d] := by
  have h2T : (2 : ℤ) ^ T ≡ -2 ^ u [ZMOD d] := by
    rw [Int.modEq_iff_dvd]
    have : (d : ℤ) ∣ 2 ^ T * (2 ^ (u - T) + 1) :=
      (by exact_mod_cast h : (d : ℤ) ∣ 2 ^ (u - T) + 1).mul_left _
    have hu' : (2 : ℤ) ^ T * (2 ^ (u - T) + 1) = 2 ^ u + 2 ^ T := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hu]
    rw [hu'] at this
    have := this.neg_right
    convert this using 1; ring
  have hα : ((2 ^ T - 1 + z : ℕ) : ℤ) ≡ z - 2 ^ u - 1 [ZMOD d] := by
    rw [Nat.cast_add, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    have := (h2T.sub_right 1).add_right (z : ℤ)
    convert this using 1; ring
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
  push_cast
  constructor
  · intro h1
    have := hα.symm.trans h1
    rw [Int.modEq_iff_dvd] at this ⊢
    convert this using 1; ring
  · intro h1
    refine hα.trans ?_
    rw [Int.modEq_iff_dvd] at h1 ⊢
    convert h1 using 1; ring

/-- Lemma 5.5 (Divisibility of a translate). Let `λ ≥ 4` be even, `d = 2 ^ 2 ^ (e + 1) + 1` with
`d > λ + 3`, and `h = 2 ^ d + 1`. For even `z`, `u > T` and `T ≥ 1`, the number
`N = 2 ^ z + 2 * dpow u` satisfies `h ∣ J T * N + 2 ^ λ - 1` if and only if `2 ^ (e + 1)` exactly
divides `u - T` and `z ≡ 2 ^ u + 1 + λ (mod d)`. (The source fixes an even `T ≥ 200`; only
`T ≥ 1` is used.) -/
theorem dvd_J_mul_add_iff {T l e d z u : ℕ} (hT : 1 ≤ T) (hl : 4 ≤ l) (hle : Even l)
    (hd : d = 2 ^ 2 ^ (e + 1) + 1) (hld : l + 3 < d) (hz : Even z) (hu : T < u) :
    2 ^ d + 1 ∣ J T * (2 ^ z + 2 * dpow u) + 2 ^ l - 1 ↔
      (2 ^ (e + 1) ∣ u - T ∧ ¬2 ^ (e + 2) ∣ u - T) ∧ z ≡ 2 ^ u + 1 + l [MOD d] := by
  have hT1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hdodd : Odd d := by
    rw [hd]; exact (Nat.even_pow.2 ⟨even_two, by positivity⟩).add_one
  have hd0 : 0 < d := hdodd.pos
  -- `J T * N = 2 ^ α + 2 ^ β`.
  have hJN : J T * (2 ^ z + 2 * dpow u) =
      2 ^ (2 ^ T - 1 + z) + 2 ^ (2 ^ T * (2 ^ (u - T) + 1)) := by
    have h2T : 2 ^ (2 ^ T - 1) * 2 = 2 ^ 2 ^ T := by rw [← pow_succ]; congr 1; omega
    have hβ : 2 ^ T * (2 ^ (u - T) + 1) = 2 ^ T + 2 ^ u := by
      rw [mul_add, mul_one, ← pow_add, add_comm (2 ^ T), Nat.add_sub_cancel' hu.le]
    rw [J, dpow, hβ, mul_add, ← mul_assoc, h2T, ← pow_add, ← pow_add]
  have hαodd : Odd (2 ^ T - 1 + z) := by
    have : Odd (2 ^ T - 1) := by
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
      rw [Nat.odd_iff, pow_succ]; omega
    exact this.add_even hz
  have hcast : 2 ^ d + 1 ∣ J T * (2 ^ z + 2 * dpow u) + 2 ^ l - 1 ↔
      (2 ^ d + 1 : ℤ) ∣ 2 ^ (2 ^ T - 1 + z) + 2 ^ (2 ^ T * (2 ^ (u - T) + 1)) + 2 ^ l - 1 := by
    have hl1 := Nat.one_le_two_pow (n := l)
    rw [hJN, ← Int.natCast_dvd_natCast, Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [hcast, two_pow_add_one_dvd_iff hαodd (by omega) hld,
    mod_eq_zero_even_div_iff hdodd hT]
  have hfer : d ∣ 2 ^ (u - T) + 1 ↔ 2 ^ (e + 1) ∣ u - T ∧ ¬2 ^ (e + 2) ∣ u - T := by
    rw [hd]; exact fermat_dvd_two_pow_add_one_iff
  rw [← hfer]
  constructor
  · rintro ⟨h1, -, h3⟩
    refine ⟨h3, ?_⟩
    exact (modEq_iff_of_dvd hu.le h3).1 (by rw [Nat.ModEq, h1, Nat.mod_eq_of_lt (by omega)])
  · rintro ⟨h3, h4⟩
    have h1 : (2 ^ T - 1 + z) % d = l := by
      have := (modEq_iff_of_dvd hu.le h3).2 h4
      rw [Nat.ModEq, Nat.mod_eq_of_lt (show l < d by omega)] at this
      exact this
    refine ⟨h1, ?_, h3⟩
    by_contra hq
    rw [Nat.not_odd_iff_even] at hq
    have : Even (2 ^ T - 1 + z) := by
      rw [← Nat.div_add_mod (2 ^ T - 1 + z) d, h1]; exact (hq.mul_left d).add hle
    exact Nat.not_even_iff_odd.2 hαodd this

/-- `h = 2 ^ d + 1` (with `d ≥ 1`) is coprime to every admissible scale `2 ^ a * 7 ^ b`. -/
theorem coprime_two_pow_add_one_of_admissible {d D : ℕ} (hd : 1 ≤ d) (hD : Admissible D) :
    Nat.Coprime (2 ^ d + 1) D := by
  obtain ⟨a, b, rfl⟩ := hD
  have h2 : Nat.Coprime (2 ^ d + 1) 2 :=
    Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  have h7 : Nat.Coprime (2 ^ d + 1) 7 := by
    refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 fun h7 => ?_)
    have h := two_pow_modEq_two_pow_mod 3 d
    have hlt : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
    unfold Nat.ModEq at h
    norm_num at h
    interval_cases hk : d % 3 <;> norm_num at h <;> omega
  exact (h2.pow_right a).mul_right (h7.pow_right b)

end Cslib.SetCircuit.Hardness
