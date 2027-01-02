/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary symmetric polynomial bound over `powersetCard`

Proves the elementary symmetric inequality `(r! : R) * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤
(∑ x ∈ S, v x) ^ r` for nonnegative weights `v` in any ordered commutative semiring.

## Main results

* `Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le`:
  `r! * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r` for nonnegative `v`.
* `Cslib.ForMathlib.Finset.sum_powersetCard_prod_ite`:
  `∑ T ∈ s.powersetCard r, ∏ j ∈ T, (if P j then 1 else 0) = C(#(s.filter P), r)`.
* `Cslib.ForMathlib.Finset.prod_one_sub_ite_eq`:
  `∏ j ∈ s, (1 - if P j then 1 else 0) = if #(s.filter P) = 0 then 1 else 0`.
* `Cslib.ForMathlib.Finset.sum_powersetCard_alternating_sub_prod_one_sub`,
  `Cslib.ForMathlib.Finset.abs_prod_one_sub_sub_sum_powersetCard_alternating_le`:
  exact and absolute truncated Bonferroni bounds for finite `{0, 1}` indicator products.
* `Cslib.ForMathlib.Finset.abs_one_sub_pow_sub_sum_choose_mul_pow_le`,
  `Cslib.ForMathlib.Finset.sum_range_choose_mul_pow_le_one_add_pow`:
  alternating binomial truncation for `(1 - θ) ^ u` and partial binomial sum bound `(1 + θ) ^ u`.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset
open scoped BigOperators

section OrderedSemiring

variable {X R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Elementary symmetric polynomial bound: for nonnegative weights `v` on a finite set `S`,
`r! * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r`. -/
theorem factorial_mul_sum_powersetCard_prod_le (S : Finset X) (v : X → R)
    (hv : ∀ x ∈ S, 0 ≤ v x) (r : ℕ) :
    (r.factorial : R) * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => simp [powersetCard_eq_filter, filter_singleton]
  | insert a s has ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hva : 0 ≤ v a := hv a (mem_insert_self a s)
      have hvs : ∀ x ∈ s, 0 ≤ v x := fun x hx => hv x (mem_insert_of_mem hx)
      have hna : ∀ {T}, T ∈ s.powersetCard r → a ∉ T := fun hT h =>
        has ((mem_powersetCard.1 hT).1 h)
      have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert a)) :=
        disjoint_left.2 fun T hT₁ hT₂ => by
          obtain ⟨U, -, rfl⟩ := mem_image.1 hT₂
          exact has ((mem_powersetCard.1 hT₁).1 (mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (s.powersetCard r : Set (Finset X)) :=
        fun T₁ hT₁ T₂ hT₂ heq => by
          rw [← erase_insert (hna hT₁), heq, erase_insert (hna hT₂)]
      rw [powersetCard_succ_insert has, sum_union hdisj, sum_image hinj,
        sum_congr rfl (fun T hT => prod_insert (hna hT)), ← mul_sum, sum_insert has,
        add_comm (v a), mul_add]
      have hrew : ((r + 1).factorial : R) * (v a * ∑ T ∈ s.powersetCard r, ∏ x ∈ T, v x) =
          (r + 1 : ℕ) * v a * ((r.factorial : R) * ∑ T ∈ s.powersetCard r, ∏ x ∈ T, v x) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [hrew]
      have hsum : 0 ≤ ∑ x ∈ s, v x := sum_nonneg hvs
      have hbern := pow_add_mul_le_add_pow_of_sq_nonneg (a := ∑ x ∈ s, v x) (b := v a)
        hsum (by positivity) (by positivity) (add_nonneg (mul_nonneg zero_le_two hsum) hva) (r + 1)
      rw [Nat.add_sub_cancel, mul_right_comm] at hbern
      exact (add_le_add (ih hvs (r + 1))
        (mul_le_mul_of_nonneg_left (ih hvs r) (by positivity))).trans hbern

end OrderedSemiring

section IndicatorBonferroni

/-- Counting `r`-element subsets of `s` on which a predicate `P` holds throughout:
`∑ T ∈ s.powersetCard r, ∏ j ∈ T, (if P j then (1 : R) else 0) = ((#(s.filter P)).choose r : R)`.
-/
theorem sum_powersetCard_prod_ite {β R : Type*} [CommSemiring R]
    (s : Finset β) (P : β → Prop) [DecidablePred P] (r : ℕ) :
    ∑ T ∈ s.powersetCard r, (∏ j ∈ T, if P j then (1 : R) else 0) =
      ((#(s.filter P)).choose r : R) := by
  classical
  have hpt (T : Finset β) (hT : T ∈ s.powersetCard r) :
      (∏ j ∈ T, if P j then (1 : R) else 0) = if T ⊆ s.filter P then 1 else 0 := by
    by_cases h : T ⊆ s.filter P
    · exact (prod_eq_one fun j hj => ite_eq_left (mem_filter.mp (h hj)).2).trans
        (ite_eq_left h).symm
    · obtain ⟨j, hjT, hjA⟩ := not_subset.mp h
      have hnotP : ¬ P j := fun hp => hjA (mem_filter.mpr ⟨(mem_powersetCard.mp hT).1 hjT, hp⟩)
      exact (prod_eq_zero hjT (ite_eq_right hnotP)).trans (ite_eq_right h).symm
  rw [sum_congr rfl hpt, sum_boole,
    show (s.powersetCard r).filter (· ⊆ s.filter P) = (s.filter P).powersetCard r from
      ext fun T => by
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hcard⟩, hsub⟩ => ⟨hsub, hcard⟩,
          fun ⟨hsub, hcard⟩ => ⟨⟨hsub.trans (filter_subset P s), hcard⟩, hsub⟩⟩,
    card_powersetCard]

/-- Product of complemented `{0, 1}` indicators on a finite set `s`:
`∏ j ∈ s, (1 - if P j then (1 : R) else 0) = if #(s.filter P) = 0 then 1 else 0`. -/
theorem prod_one_sub_ite_eq {β R : Type*} [CommRing R]
    (s : Finset β) (P : β → Prop) [DecidablePred P] :
    ∏ j ∈ s, (1 - if P j then (1 : R) else 0) = if #(s.filter P) = 0 then 1 else 0 := by
  classical
  have hterm (j : β) : (1 : R) - (if P j then 1 else 0) = if ¬ P j then 1 else 0 := by
    rw [apply_ite (1 - ·), sub_self, sub_zero, ite_not]
  simp only [hterm, prod_boole, card_eq_zero, filter_eq_empty_iff]

/-- Exact truncated Bonferroni remainder for a finite product of `{0, 1}`-valued factors
`∏ j ∈ s, (1 - if P j then (1 : R) else 0)`. -/
theorem sum_powersetCard_alternating_sub_prod_one_sub {β R : Type*} [CommRing R]
    (s : Finset β) (P : β → Prop) [DecidablePred P] (d : ℕ) :
    (∑ a ∈ range (d + 1), (-1 : R) ^ a *
        ∑ T ∈ s.powersetCard a, ∏ j ∈ T, (if P j then (1 : R) else 0)) -
      ∏ j ∈ s, (1 - if P j then (1 : R) else 0) =
      if #(s.filter P) = 0 then 0 else (-1 : R) ^ d * ((#(s.filter P) - 1).choose d : R) := by
  simp_rw [sum_powersetCard_prod_ite, prod_one_sub_ite_eq]
  rcases hA : #(s.filter P) with _ | m
  · rw [sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, ↓reduceIte, sub_self]
  · rw [show ∑ a ∈ range (d + 1), (-1 : R) ^ a * ((m + 1).choose a : R) =
        (-1 : R) ^ d * (m.choose d : R) by
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast] using congrArg (Int.cast (R := R))
          (Int.alternating_sum_range_choose_eq_choose (n := m) (m := d))]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.add_sub_cancel]

/-- Pointwise truncated Bonferroni error bound for a finite product of `{0, 1}`-valued factors. -/
theorem abs_prod_one_sub_sub_sum_powersetCard_alternating_le {β R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset β) (P : β → Prop) [DecidablePred P] (d : ℕ) :
    |(∏ j ∈ s, (1 - if P j then (1 : R) else 0)) -
        ∑ a ∈ range d, (-1 : R) ^ a *
          ∑ T ∈ s.powersetCard a, ∏ j ∈ T, (if P j then (1 : R) else 0)| ≤
      ∑ T ∈ s.powersetCard d, ∏ j ∈ T, (if P j then (1 : R) else 0) := by
  cases d with
  | zero =>
    rw [range_zero, sum_empty, sub_zero, powersetCard_zero, sum_singleton, prod_empty,
      prod_one_sub_ite_eq]
    split_ifs <;> simp [zero_le_one]
  | succ d' =>
    rw [abs_sub_comm, sum_powersetCard_alternating_sub_prod_one_sub s P d',
      sum_powersetCard_prod_ite]
    split_ifs with h
    · simp [Nat.cast_nonneg]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), hm, Nat.succ_sub_one]
      exact Nat.cast_le.mpr (Nat.choose_succ_succ m d' ▸ Nat.le_add_right _ _)

/-- Alternating binomial truncation bound for `(1 - θ) ^ u` when `0 ≤ θ ≤ 1`. -/
theorem abs_one_sub_pow_sub_sum_choose_mul_pow_le {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (u d : ℕ) {θ : R} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |(1 - θ) ^ u - ∑ a ∈ range d, (-1 : R) ^ a * (u.choose a : R) * θ ^ a| ≤
      (u.choose d : R) * θ ^ d := by
  let B (k : ℕ) : R := (u.choose k : R) * θ ^ k * (1 - θ) ^ (u - k)
  have hB0 (k : ℕ) : 0 ≤ B k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
      (pow_nonneg (sub_nonneg.mpr hθ1) _)
  have hL : ∑ k ∈ range (u + 1), B k * (if k = 0 then (1 : R) else 0) = (1 - θ) ^ u := by
    rw [sum_eq_single 0 (fun k _ hk => by rw [ite_eq_right hk, mul_zero])
      (fun h => absurd (mem_range.mpr (Nat.succ_pos u)) h)]
    simp [B]
  have hS (a : ℕ) : ∑ k ∈ range (u + 1), B k * (k.choose a : R) = (u.choose a : R) * θ ^ a := by
    by_cases hau : a ≤ u
    · rw [← Nat.Ico_zero_eq_range, ← sum_subset (Ico_subset_Ico_left (Nat.zero_le a))
          (fun k hk hna => by
            simp only [mem_Ico, not_and] at hk hna
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]),
        sum_Ico_eq_sum_range, show u + 1 - a = (u - a) + 1 by omega]
      have hterm (j : ℕ) (hj : j ∈ range ((u - a) + 1)) :
          B (a + j) * ((a + j).choose a : R) =
            (u.choose a : R) * θ ^ a *
              (θ ^ j * (1 - θ) ^ ((u - a) - j) * ((u - a).choose j : R)) := by
        have hch : (u.choose (a + j) : R) * ((a + j).choose a : R) =
            (u.choose a : R) * ((u - a).choose j : R) := by
          exact_mod_cast (Nat.choose_mul (n := u) (Nat.le_add_right a j)).trans
            (by rw [Nat.add_sub_cancel_left])
        dsimp only [B]
        rw [pow_add, Nat.sub_add_eq]
        calc (u.choose (a + j) : R) * (θ ^ a * θ ^ j) * (1 - θ) ^ ((u - a) - j) *
              ((a + j).choose a : R)
            = ((u.choose (a + j) : R) * ((a + j).choose a : R)) *
                (θ ^ a * θ ^ j * (1 - θ) ^ ((u - a) - j)) := by ring
          _ = (u.choose a : R) * θ ^ a *
                (θ ^ j * (1 - θ) ^ ((u - a) - j) * ((u - a).choose j : R)) := by
              rw [hch]
              ring
      rw [sum_congr rfl hterm, ← mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hau), Nat.cast_zero, zero_mul]
      exact sum_eq_zero fun k hk => by
        have hku := mem_range.mp hk
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have hpt (k : ℕ) :
      |(if k = 0 then (1 : R) else 0) - ∑ a ∈ range d, (-1 : R) ^ a * (k.choose a : R)| ≤
        (k.choose d : R) := by
    simpa only [prod_one_sub_ite_eq, sum_powersetCard_prod_ite,
      filter_true_of_mem (fun _ _ => trivial), card_range] using
      abs_prod_one_sub_sub_sum_powersetCard_alternating_le (R := R) (range k) (fun _ => True) d
  rw [← hL, ← hS d, show (∑ k ∈ range (u + 1), B k * (if k = 0 then (1 : R) else 0)) -
      ∑ a ∈ range d, (-1 : R) ^ a * (u.choose a : R) * θ ^ a =
      ∑ k ∈ range (u + 1), B k * ((if k = 0 then (1 : R) else 0) -
        ∑ a ∈ range d, (-1 : R) ^ a * (k.choose a : R)) by
    simp_rw [mul_assoc ((-1 : R) ^ _), ← hS, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => (abs_mul ..).trans_le
    ((abs_of_nonneg (hB0 k)).symm ▸ mul_le_mul_of_nonneg_left (hpt k) (hB0 k)))

/-- Partial binomial sum bound `∑_{a < d} C(u, a) * θ ^ a ≤ (1 + θ) ^ u` for `0 ≤ θ`. -/
theorem sum_range_choose_mul_pow_le_one_add_pow {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (u d : ℕ) {θ : R} (hθ0 : 0 ≤ θ) :
    ∑ a ∈ range d, (u.choose a : R) * θ ^ a ≤ (1 + θ) ^ u := by
  rw [add_comm, add_pow, ← sum_subset (range_mono (min_le_left d (u + 1))) fun a ha ha' => by
    simp only [mem_range, not_lt, min_le_iff] at ha ha'
    simp [Nat.choose_eq_zero_of_lt (by omega : u < a)]]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right d (u + 1)))
    fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _)).trans_eq
    (sum_congr rfl fun _ _ => by simp only [one_pow, mul_one, mul_comm])

end IndicatorBonferroni

end Cslib.ForMathlib.Finset
