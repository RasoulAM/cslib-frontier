/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing an integer quadratic sum

For a fixed total, the sum of squared distances from a common center
is minimized by integer entries that differ by at most one.
-/

public section

namespace Cslib.ForMathlib

open Finset

/-- The squared distances from `v` attainable by `m` integers whose total is `s`. -/
@[expose] def integerSquareCosts (m : ℕ) (s : ℤ) (v : ℝ) : Set ℝ :=
  {b | ∃ z : Fin m → ℤ, ∑ i, z i = s ∧ b = ∑ i, ((z i : ℝ) - v) ^ 2}

/-- Assigning `c-1` on `J` and `c` elsewhere gives total `mc-|J|` and
the balanced quadratic cost in Roth's Problem 4.26(1). -/
theorem sum_and_cost_balanced_integer_tuple {m : ℕ} (J : Finset (Fin m)) (c : ℤ) (v : ℝ) :
    let z (i : Fin m) : ℤ := c - if i ∈ J then 1 else 0
    (∑ i, z i) = (m : ℤ) * c - J.card ∧
      (∑ i, ((z i : ℝ) - v) ^ 2) =
        (m : ℝ) * ((c : ℝ) - v) ^ 2 + 2 * (v - c) * (J.card : ℝ) + J.card := by
  dsimp only
  constructor
  · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  · have hcard : J.card ≤ m := by simpa using card_le_univ J
    calc
      _ = ∑ i : Fin m, if i ∈ J then ((c : ℝ) - 1 - v) ^ 2 else ((c : ℝ) - v) ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ J <;> simp [hi]
      _ = _ := by
        rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul, ← sdiff_eq_filter, card_univ_sdiff, Fintype.card_fin, Nat.cast_sub hcard]
        ring

/-- An integer lies outside the open interval between zero and one. -/
theorem int_mul_sub_one_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  rcases le_or_gt z 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

/-- The square of an integer lies above the chord of the parabola through `c - 1` and `c`. -/
theorem affine_le_int_sq (z c : ℤ) :
    (2 * (c : ℝ) - 1) * z - c * (c - 1) ≤ (z : ℝ) ^ 2 := by
  have h : (0 : ℝ) ≤ ((z - c + 1 : ℤ) : ℝ) * ((z - c + 1 : ℤ) - 1) := by
    exact_mod_cast int_mul_sub_one_nonneg (z - c + 1)
  push_cast at h
  linarith only [h]

/-- A finite collection of integers with a given sum minimizes the quadratic cost
at a balanced vector. For total `m * c - t` and `t ≤ m`, exactly `t` entries can
be chosen to be `c - 1` and the others `c`, as in [Roth2006], Problem 4.26(1). -/
theorem isLeast_sum_sq_sub_of_sum_eq {m t : ℕ} (ht : t ≤ m) (c : ℤ) (v : ℝ) :
    IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v)
      ((m : ℝ) * ((c : ℝ) - v) ^ 2 + 2 * (v - c) * (t : ℝ) + t) := by
  classical
  let target := (m : ℝ) * ((c : ℝ) - v) ^ 2 + 2 * (v - c) * (t : ℝ) + t
  have hsum (z : Fin m → ℤ) (hz : ∑ i, z i = (m : ℤ) * c - t) :
      ∑ i, ((c : ℝ) - (z i : ℝ)) = t := by
    have hcast : (∑ i, (z i : ℝ)) = (m : ℝ) * c - t := by
      have h := congrArg (fun a : ℤ => (a : ℝ)) hz
      push_cast at h
      exact h
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
    ring
  have hcost (z : Fin m → ℤ) (hz : ∑ i, z i = (m : ℤ) * c - t) :
      (∑ i, ((z i : ℝ) - v) ^ 2) - target =
        ∑ i, (((c : ℝ) - z i) ^ 2 - ((c : ℝ) - z i)) := by
    rw [sum_sub_distrib, hsum z hz]
    have h := hsum z hz
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    dsimp only [target]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← sum_mul, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination 2 * (v - (c : ℝ)) * h
  constructor
  · obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using ht)
    have hz := sum_and_cost_balanced_integer_tuple J c v
    rw [hJ] at hz
    exact ⟨_, hz.1, hz.2.symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply sub_nonneg.mp
    rw [hcost z hz]
    refine sum_nonneg fun i _ => ?_
    have hδ := int_mul_sub_one_nonneg (c - z i)
    have hδ' : ((c : ℝ) - z i) * ((c : ℝ) - z i - 1) ≥ 0 := by exact_mod_cast hδ
    nlinarith

/-- The alternative expression for the minimum in Roth's integer quadratic
problem, writing `s=mc-t` and expanding the quadratic in `v`. -/
theorem isLeast_sum_sq_sub_of_sum_eq_alternative {m t : ℕ} (ht : t ≤ m) (c : ℤ) (v : ℝ) :
    IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v)
      ((m : ℝ) * v ^ 2 - (m : ℝ) * c * (c - 1) -
        2 * ((m : ℝ) * c - t) * (v - c + 1 / 2)) := by
  convert isLeast_sum_sq_sub_of_sum_eq ht c v using 1
  ring

/-- Rounding up before dividing by a natural number does not change the
result after a second round up, [Roth2006], Problem 4.27(1), pp. 129–130. -/
theorem ceil_ceil_div_natCast (x : ℝ) (d : ℕ) :
    ⌈(⌈x⌉ : ℝ) / d⌉ = ⌈x / d⌉ := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply eq_of_forall_ge_iff
  intro j
  simp only [Int.ceil_le, div_le_iff₀ hd']
  rw [← Int.cast_natCast (R := ℝ) d, ← Int.cast_mul, Int.cast_le, Int.ceil_le]

/-- The two adjacent minima in Roth's integer balancing problem differ by
`2(c-v)-1`, where `s=m*c-t` and `0≤t<m`. -/
private theorem sub_isLeast_integerSquareCosts {m t : ℕ} (ht : t < m) (c : ℤ) (v : ℝ)
    {b b' : ℝ} (hb : IsLeast (integerSquareCosts m ((m : ℤ) * c - t) v) b)
    (hb' : IsLeast (integerSquareCosts m ((m : ℤ) * c - t - 1) v) b') :
    b - b' = 2 * ((c : ℝ) - v) - 1 := by
  have h' := isLeast_sum_sq_sub_of_sum_eq (Nat.succ_le_of_lt ht) c v
  simp only [Nat.cast_succ, sub_add_eq_sub_sub] at h'
  rw [hb.unique (isLeast_sum_sq_sub_of_sum_eq ht.le c v), hb'.unique h']
  ring

/-- The minimum quadratic cost is nonincreasing at the step from `s-1` to `s`
exactly when `s≤m*⌊v+1/2⌋`, [Roth2006], Problem 4.26(2), p. 129. -/
theorem isLeast_integerSquareCosts_le_pred_iff {m : ℕ} {s : ℤ} {v b b' : ℝ}
    (hb : IsLeast (integerSquareCosts m s v) b)
    (hb' : IsLeast (integerSquareCosts m (s - 1) v) b') :
    b ≤ b' ↔ s ≤ (m : ℤ) * ⌊v + 1 / 2⌋ := by
  rcases m.eq_zero_or_pos with rfl | hm₀
  · obtain ⟨z, hz, -⟩ := hb.1
    obtain ⟨z', hz', -⟩ := hb'.1
    simp only [univ_eq_empty, sum_empty] at hz hz'
    omega
  obtain ⟨c, t, ht, rfl⟩ : ∃ (c : ℤ) (t : ℕ), t < m ∧ s = (m : ℤ) * c - t := by
    have hm : (0 : ℤ) < m := by exact_mod_cast hm₀
    have h₀ := Int.emod_nonneg (-s) hm.ne'
    have h₁ := Int.emod_lt_of_pos (-s) hm
    have h₂ := Int.mul_ediv_add_emod (-s) m
    refine ⟨-((-s) / m), ((-s) % m).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h₀]
    linarith
  have hdiff := sub_isLeast_integerSquareCosts ht c v hb hb'
  have hc : b ≤ b' ↔ (c : ℝ) ≤ v + 1 / 2 := by constructor <;> intro h <;> linarith
  rw [hc, ← Int.le_floor]
  constructor
  · intro h
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
  · intro h
    by_contra! hlt
    have hm : (0 : ℤ) ≤ m := by positivity
    have hmul := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hlt) hm
    have ht' : (t : ℤ) < m := by exact_mod_cast ht
    rw [mul_add, mul_one] at hmul
    omega

/-- Among all possible prescribed totals the largest one attaining the global
minimum is `m*⌊v+1/2⌋`. The cost shown is a lower bound at every total. -/
theorem greatest_sum_attaining_least_integerSquareCost (m : ℕ) (v : ℝ) :
    let c := ⌊v + 1 / 2⌋
    let b := (m : ℝ) * ((c : ℝ) - v) ^ 2
    (∀ s, ∀ a ∈ integerSquareCosts m s v, b ≤ a) ∧
      IsGreatest {s | b ∈ integerSquareCosts m s v} ((m : ℤ) * c) := by
  dsimp only
  let c := ⌊v + 1 / 2⌋
  have hc1 : (c : ℝ) ≤ v + 1 / 2 := Int.floor_le _
  have hc2 : v + 1 / 2 < (c : ℝ) + 1 := Int.lt_floor_add_one _
  have hgt {z : ℤ} (hz : c < z) : ((c : ℝ) - v) ^ 2 < ((z : ℝ) - v) ^ 2 := by
    have hcz : (c : ℝ) + 1 ≤ z := by exact_mod_cast Int.add_one_le_iff.mpr hz
    have hprod : 0 < ((z : ℝ) - c) * ((z : ℝ) + c - 2 * v) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hle (z : ℤ) : ((c : ℝ) - v) ^ 2 ≤ ((z : ℝ) - v) ^ 2 := by
    rcases lt_trichotomy z c with hz | rfl | hz
    · have hzc : (z : ℝ) + 1 ≤ c := by exact_mod_cast Int.add_one_le_iff.mpr hz
      have hprod : 0 ≤ ((c : ℝ) - z) * (2 * v - (z : ℝ) - c) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · rfl
    · exact (hgt hz).le
  constructor
  · rintro s _ ⟨z, _, rfl⟩
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hle (z i))
  · constructor
    · change (m : ℝ) * ((c : ℝ) - v) ^ 2 ∈ integerSquareCosts m ((m : ℤ) * c) v
      exact ⟨fun _ => c, by simp, by simp [nsmul_eq_mul]⟩
    · rintro s ⟨z, hsum, hcost⟩
      rw [← hsum]
      have hweights : ∀ i, z i ≤ c := by
        intro i
        by_contra! hi
        have hstrict := sum_lt_sum (fun j (_ : j ∈ (univ : Finset (Fin m))) => hle (z j))
          ⟨i, mem_univ i, hgt hi⟩
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hstrict
        exact (ne_of_lt hstrict) hcost
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hweights i)

end Cslib.ForMathlib
