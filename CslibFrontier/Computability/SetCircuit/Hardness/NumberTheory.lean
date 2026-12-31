/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import CslibFrontier.Computability.SetCircuit.Hardness.SignedPowers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Number theory of double powers

The number-theoretic part of Lemma 4.7 ("Double powers") of
[Anonymous][Anonymous2026SetCircuits].

## Main results

* `Cslib.SetCircuit.Hardness.notMem_Q3_mul_V_iff` (Lemma 4.7(a)): an element of `V` lies outside
  `Q3 * V` if and only if all its odd prime factors are `1` modulo `4`.
* `Cslib.SetCircuit.Hardness.exists_up_dpow_mod` (Lemma 4.7(b)): the double powers with index
  in a residue class form the intersection of `PP` with an ultimately periodic set.
* `Cslib.SetCircuit.Hardness.PP_eq` (the core of Lemma 4.7(c)):
  `PP = Pow ∩ (3 (V \ Q3 * V) + 1) ∩ [2 ^ 16, ∞)`.
* `Cslib.SetCircuit.Hardness.dpow_add_two_mem_V`: `dpow r + 2 ∈ V`, used in Lemma 4.7(d).

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise

/-! ### Lemma 4.7(a) -/

/-- An odd number whose odd prime factors are all `1` modulo `4` is itself `1` modulo `4`. -/
theorem mod_four_eq_one_of_forall_prime_dvd {q : ℕ}
    (h : ∀ p, p.Prime → p ∣ q → p ≠ 2 → p % 4 = 1) (hq : q % 2 = 1) : q % 4 = 1 := by
  induction q using Nat.recOnMul with
  | zero => simp at hq
  | one => rfl
  | prime p hp => exact h p hp dvd_rfl (by rintro rfl; simp at hq)
  | mul a b iha ihb =>
    have ha : a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · rw [Nat.mul_mod, h0, zero_mul] at hq; simp at hq
      · exact h1
    have hb : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · rw [Nat.mul_mod, h0, mul_zero] at hq; simp at hq
      · exact h1
    have ha' := iha (fun p hp hpa => h p hp (hpa.mul_right b)) ha
    have hb' := ihb (fun p hp hpb => h p hp (hpb.mul_left a)) hb
    rw [Nat.mul_mod, ha', hb']

/-- Lemma 4.7(a): an element of `V` lies outside `Q3 * V` if and only if all its odd prime
factors are `1` modulo `4`. -/
theorem notMem_Q3_mul_V_iff {n : ℕ} (hn : n ∈ V) :
    n ∉ Q3 * V ↔ ∀ p, p.Prime → p ∣ n → p ≠ 2 → p % 4 = 1 := by
  constructor
  · intro h p hp hpn hp2
    by_contra h4
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    apply h
    have h7 : ¬7 ∣ p := fun h7 => hn.2 (h7.trans hpn)
    refine Set.mem_mul.2 ⟨p, ⟨⟨hp.pos, h7⟩, by omega⟩, n / p,
      ⟨Nat.div_pos (Nat.le_of_dvd hn.1 hpn) hp.pos,
        fun h7 => hn.2 (h7.trans (Nat.div_dvd_of_dvd hpn))⟩,
      Nat.mul_div_cancel' hpn⟩
  · rintro hall hmem
    obtain ⟨q, ⟨-, hq3⟩, w, -, rfl⟩ := Set.mem_mul.1 hmem
    have := mod_four_eq_one_of_forall_prime_dvd
      (fun p hp hpq hp2 => hall p hp (hpq.mul_right w) hp2) (by omega)
    omega

/-! ### Lemma 4.7(b) -/

/-- Lemma 4.7(b): for `π ≥ 1`, the double powers `dpow j` with `j ≥ 4` and `j ≡ c (mod π)` are
the elements of `PP` in an ultimately periodic set. -/
theorem exists_up_dpow_mod {π c : ℕ} (hπ : 1 ≤ π) :
    ∃ U, UltimatelyPeriodic U ∧ dpow '' {j | 4 ≤ j ∧ j % π = c % π} = PP ∩ U := by
  set M := 2 ^ (2 ^ π - 1) - 1 with hM
  have hM0 : 0 < M := by
    have : 2 ≤ 2 ^ (2 ^ π - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (2 ^ π - 1) := Nat.pow_le_pow_right (by norm_num) (by
          have := Nat.one_lt_two_pow (n := π) (by omega); omega)
    omega
  refine ⟨{n | ∃ j, j % π = c % π ∧ n ≡ dpow j [MOD M]}, ⟨0, M, hM0, fun n _ => ?_⟩, ?_⟩
  · simp only [Set.mem_ofPred_eq, Nat.ModEq, Nat.add_mod_right]
  · ext n
    constructor
    · rintro ⟨j, ⟨hj4, hj⟩, rfl⟩
      exact ⟨⟨j, hj4, rfl⟩, j, hj, rfl⟩
    · rintro ⟨⟨i, hi4, rfl⟩, j, hj, hmod⟩
      exact ⟨i, ⟨hi4, (two_pow_modEq_two_pow_iff.1 (two_pow_modEq_two_pow_iff.1 hmod)).trans hj⟩,
        rfl⟩

/-! ### Lemma 4.7(c) -/

/-- A prime other than `3` dividing `2 ^ 2 ^ j - 1` is `1` modulo `4`. -/
theorem prime_mod_four_of_dvd_two_pow_two_pow_sub_one {p j : ℕ} (hp : p.Prime)
    (h : p ∣ 2 ^ 2 ^ j - 1) (hp3 : p ≠ 3) : p % 4 = 1 := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    have : 2 ∣ 2 ^ 2 ^ j := dvd_pow_self 2 (pow_pos two_pos j).ne'
    have := Nat.one_le_two_pow (n := 2 ^ j)
    omega
  have hpow : (2 : ZMod p) ^ 2 ^ j = 1 := by
    have : ((2 ^ 2 ^ j - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub Nat.one_le_two_pow] at this
    push_cast at this
    exact sub_eq_zero.1 this
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hpow)
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · exfalso
    have hdvd : orderOf (2 : ZMod p) ∣ 2 := by
      rw [hl]; interval_cases l <;> norm_num
    have h4 : (2 : ZMod p) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 hdvd
    have : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h4
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 this)
  · have h4 : 4 ∣ p - 1 := by
      have : 4 ∣ orderOf (2 : ZMod p) := by
        rw [hl]
        exact (pow_dvd_pow 2 hl2 : 2 ^ 2 ∣ 2 ^ l)
      exact this.trans (ZMod.orderOf_dvd_card_sub_one h2)
    have := hp.two_le
    omega

/-- `2 ^ 2 ^ j ≡ 1` modulo `3`. -/
theorem three_dvd_two_pow_two_pow_sub_one {j : ℕ} (hj : 1 ≤ j) : 3 ∣ 2 ^ 2 ^ j - 1 := by
  have h := two_pow_modEq_two_pow_mod 2 (2 ^ j)
  have he : 2 ^ j % 2 = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [pow_succ]; simp
  rw [he] at h
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm

/-- `9` does not divide `2 ^ 2 ^ j - 1`. -/
theorem not_nine_dvd_two_pow_two_pow_sub_one (j : ℕ) : ¬9 ∣ 2 ^ 2 ^ j - 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · decide
  have h3 : ¬3 ∣ 2 ^ j := fun h => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
  have h2 : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  have h6 : 2 ^ j % 6 = 2 ∨ 2 ^ j % 6 = 4 := by omega
  have hmod : 2 ^ 2 ^ j ≡ 2 ^ (2 ^ j % 6) [MOD 9] := by
    calc 2 ^ 2 ^ j = (2 ^ 6) ^ (2 ^ j / 6) * 2 ^ (2 ^ j % 6) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1 ^ (2 ^ j / 6) * 2 ^ (2 ^ j % 6) [MOD 9] :=
          (Nat.ModEq.pow _ (by decide : 2 ^ 6 ≡ 1 [MOD 9])).mul_right _
      _ = 2 ^ (2 ^ j % 6) := by rw [one_pow, one_mul]
  have hpos : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  unfold Nat.ModEq at hmod
  rcases h6 with h | h <;> rw [h] at hmod <;> norm_num at hmod <;> omega

/-- The core of Lemma 4.7(c): `PP = Pow ∩ (3 (V \ Q3 * V) + 1) ∩ [2 ^ 16, ∞)`. -/
theorem PP_eq :
    PP = Pow ∩ ((fun y => 3 * y + 1) '' (V \ (Q3 * V))) ∩ {n | 2 ^ 16 ≤ n} := by
  ext n
  constructor
  · rintro ⟨j, hj4, rfl⟩
    have hj4 : 4 ≤ j := hj4
    have hj1 : 1 ≤ j := by omega
    have h3 := three_dvd_two_pow_two_pow_sub_one hj1
    have h9 := not_nine_dvd_two_pow_two_pow_sub_one j
    have hbig : 2 ^ 16 ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj4)
    set y := (2 ^ 2 ^ j - 1) / 3 with hy
    have hy3 : 3 * y = 2 ^ 2 ^ j - 1 := Nat.mul_div_cancel' h3
    have hall : ∀ p, p.Prime → p ∣ y → p ≠ 2 → p % 4 = 1 := by
      intro p hp hpy _
      refine prime_mod_four_of_dvd_two_pow_two_pow_sub_one (j := j) hp ?_ ?_
      · rw [← hy3]
        exact hpy.mul_left 3
      · rintro rfl
        exact h9 (hy3 ▸ Nat.mul_dvd_mul_left 3 hpy)
    have hyV : y ∈ V := by
      refine ⟨by omega, fun h7 => ?_⟩
      have := hall 7 (by norm_num) h7 (by norm_num)
      omega
    refine ⟨⟨⟨2 ^ j, rfl⟩, y, ⟨hyV, (notMem_Q3_mul_V_iff hyV).2 hall⟩, ?_⟩, hbig⟩
    simp only [dpow]
    omega
  · rintro ⟨⟨⟨m, rfl⟩, y, ⟨hyV, hyQ⟩, hy⟩, h16⟩
    have h16 : 2 ^ 16 ≤ 2 ^ m := h16
    have hy : 3 * y + 1 = 2 ^ m := hy
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at h16
    obtain ⟨ν, s, hs, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    rcases Nat.lt_or_ge s 3 with hs3 | hs3
    · obtain rfl : s = 1 := by
        obtain ⟨k, rfl⟩ := hs
        omega
      refine ⟨ν, show 4 ≤ ν from ?_, by simp [dpow]⟩
      by_contra hν
      have : 2 ^ ν ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (2 ^ ν * 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by simpa using this)
      omega
    · exfalso
      apply hyQ
      set q := 2 ^ s - 1 with hq
      have hqdvd : q ∣ 3 * y := by
        have := Nat.sub_dvd_pow_sub_pow (2 ^ s) 1 (2 ^ ν)
        rw [one_pow, ← pow_mul, mul_comm s] at this
        rw [hq]
        convert this using 1
        omega
      have hq3 : q % 3 = 1 := by
        have h := two_pow_modEq_two_pow_mod 2 s
        have hs2 : s % 2 = 1 := Nat.odd_iff.1 hs
        rw [hs2] at h
        unfold Nat.ModEq at h
        norm_num at h
        have := Nat.one_le_two_pow (n := s)
        omega
      have hq4 : q % 4 = 3 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs3
        have : 2 ^ s = 4 * 2 ^ (k + 1) := by
          rw [hk, pow_add]
          ring
        omega
      have hcop : Nat.Coprime q 3 :=
        (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
      have hqy : q ∣ y := hcop.dvd_of_dvd_mul_left hqdvd
      refine Set.mem_mul.2 ⟨q, ⟨⟨by omega, fun h7 => hyV.2 (h7.trans hqy)⟩, hq4⟩, y / q,
        ⟨Nat.div_pos (Nat.le_of_dvd hyV.1 hqy) (by omega),
          fun h7 => hyV.2 (h7.trans (Nat.div_dvd_of_dvd hqy))⟩, Nat.mul_div_cancel' hqy⟩

/-! ### Lemma 4.7(d) -/

/-- `dpow r + 2` is not divisible by `7`, so it lies in `V`. -/
theorem dpow_add_two_mem_V (r : ℕ) : dpow r + 2 ∈ V := by
  refine ⟨by omega, fun h7 => ?_⟩
  have h := two_pow_modEq_two_pow_mod 3 (2 ^ r)
  have h3 : ¬3 ∣ 2 ^ r := fun h => by
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega
  have h' : (2 ^ 2 ^ r + 2) % 7 = (2 ^ (2 ^ r % 3) + 2) % 7 := (h.add_right 2)
  have hlt : 2 ^ r % 3 < 3 := Nat.mod_lt _ (by norm_num)
  simp only [dpow] at h7
  interval_cases hk : 2 ^ r % 3
  · omega
  · norm_num at h'; omega
  · norm_num at h'; omega

end Cslib.SetCircuit.Hardness
