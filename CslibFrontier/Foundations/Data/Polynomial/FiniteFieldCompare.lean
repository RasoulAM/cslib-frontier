/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Finite-Field Comparison Polynomials

Scheme-agnostic exact polynomials over `ZMod t` for equality testing, odd-degree sign evaluation,
and half-range strict less-than, usable across homomorphic encryption schemes (e.g., BFV and BGV)
and standalone finite-field algebra:

1. **Equality (`eqPoly`)**: `1 - X ^ (t - 1)` evaluates on `a - b` over a prime field `ZMod t` to
   `1` when `a = b` and `0` otherwise (`eval_eqPoly_sub`).
2. **Sign (`signPoly`, `signPolyCoeff`)**: for odd `t`, `signPoly t` is purely odd
   (`coeff_signPoly_even`), has degree at most `t - 2` (`natDegree_signPoly_le`), has computable odd
   coefficients `signPolyCoeff t k` (`coeff_signPoly_odd`), decomposes as an explicit odd-power sum
   (`signPoly_eq_sum`), vanishes at `0` (`eval_signPoly_zero`), and for odd prime `t` evaluates to
   `1` on `[1, (t - 1) / 2]` (`eval_signPoly_pos`) and `-1` on `[(t + 1) / 2, t - 1]`
   (`eval_signPoly_neg`).
3. **Half-range less-than (`ltPoly`)**: `2⁻¹ * (signPoly t + X ^ (t - 1))` evaluates on `x` over a
   prime field `ZMod t` to `1` if `x ≠ 0 ∧ x.val ≤ (t - 1) / 2` and `0` otherwise
   (`eval_ltPoly_eq_ite`), and hence on `b - a` to `1` if `a.val < b.val` and `0` otherwise whenever
   `a.val, b.val ≤ (t - 1) / 2` (`eval_ltPoly_sub_eq_ite`).

## Scope

Pure polynomial identities over `ZMod t`; homomorphic evaluation and noise bounds live in scheme
modules. Full-range comparison beyond `(t - 1) / 2` is out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eqPoly`: equality indicator polynomial
  `1 - X ^ (t - 1)`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.signPoly`: odd sign polynomial over `ZMod t`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.signPolyCoeff`: explicit computable odd-degree
  coefficient (equals `(signPoly t).coeff (2 * k + 1)` for odd `t`).
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.ltPoly`: half-range strict less-than polynomial
  `2⁻¹ * (signPoly t + X ^ (t - 1))`.

## Main results

* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_eqPoly_sub`: exact equality indicator
  evaluation on `a - b`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_signPoly_zero`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_signPoly_pos`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_signPoly_neg`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_signPoly_eq_ite`: exact sign evaluations.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.coeff_signPoly_even`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.coeff_signPoly_odd`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.natDegree_signPoly_le`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.signPoly_eq_sum`,
  `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.aeval_signPoly_eq_sum`: parity, coefficients,
  degree bound, explicit odd-power decomposition, and `ZMod t`-algebra evaluation of `signPoly`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.map_aeval_zmod`: ring homomorphisms into `ZMod t`
  commute with `Polynomial.aeval`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_ltPoly_eq_ite`: exact evaluation of
  `ltPoly t` on `x : ZMod t`.
* `Cslib.ForMathlib.Polynomial.FiniteFieldCompare.eval_ltPoly_sub_eq_ite`: exact half-range
  strict less-than evaluation on `b - a`.
-/

public section

namespace Cslib.ForMathlib.Polynomial.FiniteFieldCompare

open _root_.Polynomial

/-- Equality indicator polynomial `1 - X ^ (t - 1)` over `ZMod t`. -/
@[expose] noncomputable def eqPoly (t : ℕ) : Polynomial (ZMod t) :=
  1 - X ^ (t - 1)

/-- Odd sign polynomial
`∑ c ∈ Icc 1 ((t - 1) / 2), ((X + C c) ^ (t - 1) - (X - C c) ^ (t - 1))` over `ZMod t`. -/
@[expose] noncomputable def signPoly (t : ℕ) : Polynomial (ZMod t) :=
  ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
    ((X + C (c : ZMod t)) ^ (t - 1) - (X - C (c : ZMod t)) ^ (t - 1))

/-- Explicit computable odd-degree coefficient over `ZMod t` (equals `(signPoly t).coeff
(2 * k + 1)` for odd `t`). -/
@[expose] def signPolyCoeff (t k : ℕ) : ZMod t :=
  ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
    2 * (c : ZMod t) ^ (t - 2 - 2 * k) * ((t - 1).choose (2 * k + 1) : ZMod t)

/-- Half-range strict less-than polynomial `2⁻¹ * (signPoly t + X ^ (t - 1))` over `ZMod t`. -/
@[expose] noncomputable def ltPoly (t : ℕ) : Polynomial (ZMod t) :=
  C ((2 : ZMod t)⁻¹) * (signPoly t + X ^ (t - 1))

/-- Over a prime field `ZMod t`, `(eqPoly t).eval (a - b)` equals `1` if `a = b` and `0`
otherwise. -/
theorem eval_eqPoly_sub {t : ℕ} [Fact t.Prime] (a b : ZMod t) :
    (eqPoly t).eval (a - b) = if a = b then 1 else 0 := by
  simp only [eqPoly, eval_sub, eval_one, eval_pow, eval_X, ZMod.pow_card_sub_one, ne_eq,
    sub_eq_zero]
  split_ifs <;> norm_num

private theorem eval_signPoly {t : ℕ} (x : ZMod t) :
    (signPoly t).eval x =
      ∑ c ∈ Finset.Icc 1 ((t - 1) / 2),
        ((x + (c : ZMod t)) ^ (t - 1) - (x - (c : ZMod t)) ^ (t - 1)) := by
  change evalRingHom x (signPoly t) = _
  simp only [signPoly, map_sum, map_sub, map_pow, map_add, coe_evalRingHom, eval_X, eval_C]

private theorem eval_signPoly_neg_arg {t : ℕ} (ht : Odd t) (x : ZMod t) :
    (signPoly t).eval (-x) = -(signPoly t).eval x := by
  have hev : Even (t - 1) := ht.tsub_odd odd_one
  simp only [eval_signPoly, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (-x + (c : ZMod t)) ^ (t - 1) = (x - (c : ZMod t)) ^ (t - 1) := by
    rw [show -x + (c : ZMod t) = -(x - (c : ZMod t)) by ring, hev.neg_pow]
  have h2 : (-x - (c : ZMod t)) ^ (t - 1) = (x + (c : ZMod t)) ^ (t - 1) := by
    rw [show -x - (c : ZMod t) = -(x + (c : ZMod t)) by ring, hev.neg_pow]
  rw [h1, h2]
  ring

/-- For odd `t`, `signPoly t` vanishes at `0`. -/
theorem eval_signPoly_zero {t : ℕ} (ht : Odd t) : (signPoly t).eval 0 = 0 := by
  have hev : Even (t - 1) := ht.tsub_odd odd_one
  simp only [eval_signPoly, zero_add, zero_sub]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hev.neg_pow, sub_self]

/-- For a prime `t` and `1 ≤ x.val ≤ (t - 1) / 2`, `(signPoly t).eval x = 1`. -/
theorem eval_signPoly_pos {t : ℕ} [Fact t.Prime] {x : ZMod t}
    (hx1 : 1 ≤ x.val) (hxh : x.val ≤ (t - 1) / 2) : (signPoly t).eval x = 1 := by
  have ht2 : t ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (Fact.out : t.Prime).odd_of_ne_two ht2
  have ht2h : 2 * ((t - 1) / 2) = t - 1 := by omega
  simp only [eval_signPoly, ZMod.pow_card_sub_one]
  have hterm : ∀ c ∈ Finset.Icc 1 ((t - 1) / 2),
      ((if x + (c : ZMod t) ≠ 0 then (1 : ZMod t) else 0) -
        if x - (c : ZMod t) ≠ 0 then 1 else 0) =
      if c = x.val then 1 else 0 := fun c hc => by
    obtain ⟨hc1, hch⟩ := Finset.mem_Icc.mp hc
    have hadd : x + (c : ZMod t) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_add, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hsub : x - (c : ZMod t) = 0 ↔ c = x.val := by
      rw [sub_eq_zero]
      constructor
      · intro heq
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (by omega), eq_comm] at hv
      · rintro rfl
        simp
    simp only [hadd, ne_eq, not_false_eq_true, ↓reduceIte, hsub]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hx1, hxh]

/-- For an odd prime `t` and `(t + 1) / 2 ≤ x.val`, `(signPoly t).eval x = -1`. -/
theorem eval_signPoly_neg {t : ℕ} [Fact t.Prime] (ht2 : t ≠ 2) {x : ZMod t}
    (hxh : (t + 1) / 2 ≤ x.val) : (signPoly t).eval x = -1 := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  obtain ⟨r, hr⟩ := hodd
  have hxlt : x.val < t := ZMod.val_lt x
  have hneg_val : (-x).val = t - x.val := by
    rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega)]
  have h1 := eval_signPoly_pos (x := -x) (by omega) (by omega)
  rw [eval_signPoly_neg_arg ⟨r, hr⟩] at h1
  exact neg_eq_iff_eq_neg.mp h1

/-- For an odd prime `t`, `(signPoly t).eval x` equals `0` at `0`, `1` on
`1 ≤ x.val ≤ (t - 1) / 2`, and `-1` on `(t + 1) / 2 ≤ x.val`. -/
theorem eval_signPoly_eq_ite {t : ℕ} [Fact t.Prime] (ht2 : t ≠ 2) (x : ZMod t) :
    (signPoly t).eval x =
      if x = 0 then 0 else if x.val ≤ (t - 1) / 2 then 1 else -1 := by
  have hodd : Odd t := (Fact.out : t.Prime).odd_of_ne_two ht2
  by_cases h0 : x = 0
  · rw [ite_eq_left h0, h0, eval_signPoly_zero hodd]
  · rw [ite_eq_right h0]
    have hpos : 1 ≤ x.val := by
      have hne : x.val ≠ 0 := fun hv0 =>
        h0 (by simpa using congrArg (Nat.cast (R := ZMod t)) hv0)
      omega
    by_cases hle : x.val ≤ (t - 1) / 2
    · rw [ite_eq_left hle, eval_signPoly_pos hpos hle]
    · rw [ite_eq_right hle, eval_signPoly_neg ht2 (by omega)]

private theorem X_sub_C_eq_add_neg {R : Type*} [Ring R] (a : R) : X - C a = X + C (-a) := by
  rw [map_neg, sub_eq_add_neg]

/-- For odd `t`, every even-degree coefficient of `signPoly t` is `0`. -/
theorem coeff_signPoly_even {t : ℕ} (ht : Odd t) (k : ℕ) :
    (signPoly t).coeff (2 * k) = 0 := by
  have hev : Even (t - 1) := ht.tsub_odd odd_one
  simp only [signPoly, finsetSum_coeff, coeff_sub]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases le_or_gt (2 * k) (t - 1) with hle | hgt
  · have hev' : Even (t - 1 - 2 * k) := by
      obtain ⟨j, hj⟩ := hev
      exact ⟨j - k, by omega⟩
    rw [hev'.neg_pow, sub_self]
  · simp [Nat.choose_eq_zero_of_lt hgt]

/-- For odd `t` and any `k : ℕ`, `(signPoly t).coeff (2 * k + 1) = signPolyCoeff t k`. -/
theorem coeff_signPoly_odd {t : ℕ} (ht : Odd t) (k : ℕ) :
    (signPoly t).coeff (2 * k + 1) = signPolyCoeff t k := by
  have hev : Even (t - 1) := ht.tsub_odd odd_one
  simp only [signPoly, signPolyCoeff, finsetSum_coeff, coeff_sub]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases lt_or_ge k ((t - 1) / 2) with hk | hk
  · have hodd' : Odd (t - 1 - (2 * k + 1)) := by
      obtain ⟨j, hj⟩ := hev
      exact ⟨j - k - 1, by omega⟩
    rw [hodd'.neg_pow, show t - 1 - (2 * k + 1) = t - 2 - 2 * k by omega]
    ring
  · have hgt : t - 1 < 2 * k + 1 := by
      obtain ⟨j, hj⟩ := hev
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]

/-- `signPoly t` has degree at most `t - 2`. -/
theorem natDegree_signPoly_le (t : ℕ) : (signPoly t).natDegree ≤ t - 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
  obtain ⟨hc1, hch⟩ := Finset.mem_Icc.mp hc
  have ht3 : 3 ≤ t := by omega
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_sub, X_sub_C_eq_add_neg, coeff_X_add_C_pow, coeff_X_add_C_pow]
  rcases eq_or_lt_of_le (show t - 1 ≤ m by omega) with rfl | hgt
  · simp
  · simp [Nat.choose_eq_zero_of_lt hgt]

/-- For odd `t`, `signPoly t` decomposes explicitly as its sum of odd-degree monomials. -/
theorem signPoly_eq_sum {t : ℕ} (ht : Odd t) :
    signPoly t =
      ∑ k ∈ Finset.range ((t - 1) / 2), C (signPolyCoeff t k) * X ^ (2 * k + 1) := by
  ext n
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_signPoly_even ht k]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)).symm
  · rcases lt_or_ge k ((t - 1) / 2) with hk | hk
    · rw [coeff_signPoly_odd ht k]
      have hcond : ∀ j ∈ Finset.range ((t - 1) / 2),
          (if 2 * k + 1 = 2 * j + 1 then signPolyCoeff t j else 0) =
          if j = k then signPolyCoeff t j else 0 := fun j _ => by
        split_ifs with h1 h2 h2 <;> first | rfl | omega
      rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq' _ k]
      simp [Finset.mem_range, hk]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_signPoly_le t).trans_lt (by omega))]
      exact (Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_range] at hj
        exact ite_eq_right (by omega)).symm

/-- For odd `t`, evaluating `signPoly t` in any `ZMod t`-algebra expands as its odd-power sum. -/
theorem aeval_signPoly_eq_sum {t : ℕ} {A : Type*} [Semiring A] [Algebra (ZMod t) A]
    (ht : Odd t) (x : A) :
    aeval x (signPoly t) =
      ∑ k ∈ Finset.range ((t - 1) / 2), signPolyCoeff t k • x ^ (2 * k + 1) := by
  rw [signPoly_eq_sum ht, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

/-- Applying a ring homomorphism `φ : A →+* ZMod t` to `Polynomial.aeval x f` evaluates `f`
at `φ x`. -/
theorem map_aeval_zmod {t : ℕ} {A : Type*} [Semiring A] [Algebra (ZMod t) A]
    (φ : A →+* ZMod t) (x : A) (f : Polynomial (ZMod t)) :
    φ (aeval x f) = f.eval (φ x) := by
  rw [aeval_def, hom_eval₂,
    show φ.comp (algebraMap (ZMod t) A) = RingHom.id (ZMod t) from Subsingleton.elim _ _]
  rfl

/-- Over a prime field `ZMod t`, `(ltPoly t).eval x` equals `1` if `x ≠ 0` and
`x.val ≤ (t - 1) / 2`, and `0` otherwise (at `t = 2`, both sides are `0`). -/
theorem eval_ltPoly_eq_ite {t : ℕ} [Fact t.Prime] (x : ZMod t) :
    (ltPoly t).eval x = if x ≠ 0 ∧ x.val ≤ (t - 1) / 2 then 1 else 0 := by
  by_cases ht2 : t = 2
  · subst ht2
    have h2 : (2 : ZMod 2) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2) 2
    have hrhs : ¬ (x ≠ 0 ∧ x.val ≤ (2 - 1) / 2) := fun ⟨h0, hv⟩ =>
      h0 ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_le_zero hv))
    rw [ite_eq_right hrhs]
    simp only [ltPoly, signPoly, show (2 - 1) / 2 = 0 by decide,
      Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty, zero_add,
      h2, inv_zero, map_zero, zero_mul, eval_zero]
  have hp : t.Prime := Fact.out
  have h2ne : (2 : ZMod t) ≠ 0 := by
    intro h0
    have hdvd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h0)
    exact ht2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hinv : (2 : ZMod t)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
  simp only [ltPoly, eval_mul, eval_C, eval_add, eval_pow, eval_X, ZMod.pow_card_sub_one,
    eval_signPoly_eq_ite ht2]
  by_cases h0 : x = 0
  · simp [h0]
  by_cases hle : x.val ≤ (t - 1) / 2
  · rw [ite_eq_right h0, ite_eq_left hle, ite_eq_left h0, ite_eq_left ⟨h0, hle⟩,
      one_add_one_eq_two, hinv]
  · rw [ite_eq_right h0, ite_eq_right hle, ite_eq_left h0,
      ite_eq_right (fun h : x ≠ 0 ∧ x.val ≤ (t - 1) / 2 => hle h.2), neg_add_cancel, mul_zero]

/-- For a prime `t` and half-range inputs `a.val, b.val ≤ (t - 1) / 2`,
`(ltPoly t).eval (b - a)` equals `1` if `a.val < b.val` and `0` otherwise. -/
theorem eval_ltPoly_sub_eq_ite {t : ℕ} [Fact t.Prime] {a b : ZMod t}
    (ha : a.val ≤ (t - 1) / 2) (hb : b.val ≤ (t - 1) / 2) :
    (ltPoly t).eval (b - a) = if a.val < b.val then 1 else 0 := by
  rw [eval_ltPoly_eq_ite]
  refine if_congr ⟨fun ⟨hne, hle⟩ => ?_, fun hlt => ?_⟩ rfl rfl
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hne (sub_eq_zero.mpr (ZMod.val_injective t heq))
    · have h1 : (-(b - a)).val = a.val - b.val := by
        rw [neg_sub]
        exact ZMod.val_sub (le_of_lt hgt)
      have h2 := ZMod.neg_val (-(b - a))
      have hne' : -(b - a) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr fun h =>
        (ne_of_gt hgt) (congrArg ZMod.val h.symm))
      rw [neg_neg, ite_eq_right hne', h1] at h2
      omega
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr fun h =>
      (ne_of_lt hlt) (congrArg ZMod.val h.symm)
    have hval : (b - a).val = b.val - a.val := ZMod.val_sub (le_of_lt hlt)
    exact ⟨hne, by omega⟩

end Cslib.ForMathlib.Polynomial.FiniteFieldCompare
