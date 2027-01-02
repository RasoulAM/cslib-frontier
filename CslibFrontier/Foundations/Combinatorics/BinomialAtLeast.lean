/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial upper-tail polynomials and scalar tail probabilities

For a ring element `X`, `binomialTail k d X` is the sum of binomial terms with strictly more than
`d` successes in `k` trials, and `binomialAtLeast k r X` is the binomial upper tail for at least
`r` successes (`Pr[Bin(k, X) >= r]` when `X : ℝ` lies in `[0, 1]`).

## Main definitions

* `Cslib.binomialTail`: binomial upper-tail polynomial for strictly more than `d` successes.
* `Cslib.binomialAtLeast`: binomial upper-tail polynomial for at least `r` successes.

## Main results

* `Cslib.binomialTail_eq_sum_powerset`: subset-sum expansion of `binomialTail`.
* `Cslib.binomialAtLeast_succ`, `Cslib.binomialAtLeast_succ_succ`: Pascal recurrences.
* `Cslib.commute_binomialAtLeast`: elements commuting with `X` commute with `binomialAtLeast k r X`.
* `Cslib.binomialAtLeast_nonneg`, `Cslib.binomialAtLeast_le_one`: `[0, 1]` range on `ℝ`.
* `Cslib.binomialAtLeast_antitone_right`, `Cslib.binomialAtLeast_mono_left`: monotonicity in the
  threshold and trial count on `ℝ`.
* `Cslib.pow_le_binomialAtLeast`, `Cslib.binomialAtLeast_le_choose_mul_pow`: lower and upper
  union bounds `p ^ r <= binomialAtLeast k r p <= (k.choose r) * p ^ r`.
* `Cslib.binomialAtLeast_one`, `Cslib.binomialAtLeast_two`: closed forms for `r = 1` and `r = 2`.
-/

public section

namespace Cslib

open Finset

/-- The upper binomial tail polynomial at `X`, keeping the terms for more than `d` successes. -/
@[expose] def binomialTail {A : Type*} [Ring A] (k d : ℕ) (X : A) : A :=
  ∑ i ∈ range (k + 1) with d < i, (k.choose i : A) * X ^ i * (1 - X) ^ (k - i)

/-- Each subset of the trials contributes the product of the corresponding success and
failure powers. Grouping by its cardinality gives the binomial coefficients. -/
theorem binomialTail_eq_sum_powerset {A ι : Type*} [Ring A]
    (s : Finset ι) (d : ℕ) (X : A) :
    binomialTail s.card d X =
      ∑ t ∈ s.powerset with d < t.card, X ^ t.card * (1 - X) ^ (s.card - t.card) := by
  classical
  rw [binomialTail, sum_filter, sum_filter, sum_powerset_apply_card (fun i =>
    if d < i then X ^ i * (1 - X) ^ (s.card - i) else 0)]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [nsmul_eq_mul, mul_assoc]

/-- The binomial polynomial for at least `r` successes. A zero threshold accepts every outcome. -/
@[expose] def binomialAtLeast {A : Type*} [Ring A] (k r : ℕ) (X : A) : A :=
  if r = 0 then 1 else binomialTail k (r - 1) X

@[simp] theorem binomialAtLeast_zero {A : Type*} [Ring A] (r : ℕ) (X : A) :
    binomialAtLeast 0 r X = if r = 0 then 1 else 0 := by
  cases r <;> simp [binomialAtLeast, binomialTail, filter_singleton]

@[simp] theorem binomialAtLeast_zero_right {A : Type*} [Ring A] (k : ℕ) (X : A) :
    binomialAtLeast k 0 X = 1 := by
  simp [binomialAtLeast]

private theorem binomialAtLeast_eq_sum_powerset {A ι : Type*} [Ring A]
    (s : Finset ι) (r : ℕ) (X : A) :
    binomialAtLeast s.card r X =
      ∑ t ∈ s.powerset, if r ≤ t.card then X ^ t.card * (1 - X) ^ (s.card - t.card) else 0 := by
  classical
  cases r with
  | zero =>
    simp only [binomialAtLeast, Nat.zero_le, ite_true]
    rw [sum_powerset_apply_card (fun i => X ^ i * (1 - X) ^ (s.card - i))]
    have hp := ((Commute.one_right X).sub_right (Commute.refl X)).add_pow s.card
    rw [add_sub_cancel, one_pow] at hp
    exact hp.trans (sum_congr rfl fun i _ => by rw [nsmul_eq_mul, Nat.cast_commute])
  | succ r =>
    simp only [binomialAtLeast, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.succ_le_iff,
      binomialTail_eq_sum_powerset, sum_filter]

/-- Splitting off one trial updates the success threshold on the success branch. -/
theorem binomialAtLeast_succ {A : Type*} [Ring A] (k r : ℕ) (X : A) :
    binomialAtLeast (k + 1) r X =
      binomialAtLeast k r X * (1 - X) + binomialAtLeast k (r - 1) X * X := by
  have hz : k ∉ range k := notMem_range_self
  have hc := binomialAtLeast_eq_sum_powerset (insert k (range k)) r X
  have h (l : ℕ) := binomialAtLeast_eq_sum_powerset (range k) l X
  simp only [card_insert_of_notMem hz, card_range, sum_powerset_insert hz] at hc h
  rw [hc, h r, h (r - 1), sum_mul, sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) (sum_congr rfl fun t ht => ?_)
  · rw [Nat.succ_sub ((card_le_card (mem_powerset.mp ht)).trans_eq (card_range k)), pow_succ]
    split_ifs <;> simp [mul_assoc]
  · simp only [card_insert_of_notMem fun hx => hz (mem_powerset.mp ht hx), Nat.add_sub_add_right,
      ← Nat.sub_le_iff_le_add]
    have hcomm : Commute ((1 - X) ^ (k - t.card)) X :=
      (((Commute.one_right X).sub_right (Commute.refl X)).symm).pow_left _
    split_ifs <;> simp [pow_succ, mul_assoc, ← hcomm.eq]

/-- Commutative Pascal recurrence for `binomialAtLeast` at positive trial and threshold counts. -/
theorem binomialAtLeast_succ_succ {A : Type*} [CommRing A] (k r : ℕ) (p : A) :
    binomialAtLeast (k + 1) (r + 1) p =
      p * binomialAtLeast k r p + (1 - p) * binomialAtLeast k (r + 1) p := by
  rw [binomialAtLeast_succ, Nat.add_sub_cancel, mul_comm _ (1 - p), mul_comm _ p, add_comm]

/-- An element commuting with `X` commutes with `binomialAtLeast k r X`. -/
theorem commute_binomialAtLeast {A : Type*} [Ring A] (k r : ℕ) {X Y : A}
    (h : Commute Y X) : Commute Y (binomialAtLeast k r X) := by
  unfold binomialAtLeast binomialTail
  split_ifs
  · exact Commute.one_right Y
  · exact (Commute.sum_left _ _ _ fun i _ =>
      (((Nat.cast_commute (k.choose i) Y).mul_left (h.symm.pow_left i)).mul_left
        (((Commute.one_right Y).sub_right h).symm.pow_left _))).symm

/-- For `p` in `[0, 1]`, the real binomial upper tail is nonnegative. -/
theorem binomialAtLeast_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k r : ℕ) :
    0 ≤ binomialAtLeast k r p := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  unfold binomialAtLeast binomialTail
  split_ifs
  · exact zero_le_one
  · exact sum_nonneg fun _ _ => by positivity

/-- For `p` in `[0, 1]`, the real binomial upper tail is at most `1`. -/
theorem binomialAtLeast_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k r : ℕ) :
    binomialAtLeast k r p ≤ 1 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hsum : ∑ i ∈ range (k + 1), (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) = 1 :=
    (sum_congr rfl fun _ _ => show _ = p ^ _ * (1 - p) ^ (k - _) * (k.choose _ : ℝ) by ring).trans
      (by simpa only [add_sub_cancel, one_pow, nsmul_eq_mul] using (add_pow p (1 - p) k).symm)
  unfold binomialAtLeast binomialTail
  split_ifs
  · exact le_rfl
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (f := fun i => (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i))
      fun _ _ _ => by positivity).trans_eq hsum

/-- For `p` in `[0, 1]`, `binomialAtLeast k r p` is antitone in the success threshold `r`. -/
theorem binomialAtLeast_antitone_right {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    binomialAtLeast k r₂ p ≤ binomialAtLeast k r₁ p := by
  rcases r₁ with _ | r₁
  · simpa only [binomialAtLeast_zero_right] using binomialAtLeast_le_one hp₀ hp₁ k r₂
  · have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    rw [binomialAtLeast, ite_eq_right (by omega), binomialAtLeast,
      ite_eq_right (Nat.succ_ne_zero r₁), Nat.add_sub_cancel]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => by
        obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi1, by omega⟩)
      (f := fun i => (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i))
      fun _ _ _ => by positivity

/-- For `p` in `[0, 1]`, `binomialAtLeast k r p` is monotone in the trial count `k`. -/
theorem binomialAtLeast_mono_left {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {k₁ k₂ : ℕ} (r : ℕ) (h : k₁ ≤ k₂) :
    binomialAtLeast k₁ r p ≤ binomialAtLeast k₂ r p := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    cases r with
    | zero => simp
    | succ r' =>
      rw [binomialAtLeast_succ_succ]
      nlinarith [binomialAtLeast_antitone_right hp₀ hp₁ k (Nat.le_succ r')]

/-- For `r <= k` and `p` in `[0, 1]`, getting at least `r` successes has probability at least
`p ^ r`. -/
theorem pow_le_binomialAtLeast {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ {k r : ℕ}, r ≤ k → p ^ r ≤ binomialAtLeast k r p
  | _, 0, _ => by simp
  | 0, _ + 1, h => by omega
  | k + 1, r + 1, h => by
    rw [pow_succ', binomialAtLeast_succ_succ]
    have h1 := pow_le_binomialAtLeast hp₀ hp₁ (Nat.le_of_succ_le_succ h)
    have h2 := binomialAtLeast_nonneg hp₀ hp₁ k (r + 1)
    nlinarith

/-- Union-bound upper estimate for the real binomial upper tail:
`binomialAtLeast k r p <= (k.choose r) * p ^ r`. -/
theorem binomialAtLeast_le_choose_mul_pow {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ k r : ℕ, binomialAtLeast k r p ≤ (k.choose r : ℝ) * p ^ r
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | k + 1, r + 1 => by
    rw [binomialAtLeast_succ_succ, Nat.choose_succ_succ, Nat.cast_add, add_mul, pow_succ']
    calc p * binomialAtLeast k r p + (1 - p) * binomialAtLeast k (r + 1) p
        ≤ p * ((k.choose r : ℝ) * p ^ r) + 1 * ((k.choose (r + 1) : ℝ) * p ^ (r + 1)) := by
          nlinarith [binomialAtLeast_le_choose_mul_pow hp₀ hp₁ k r,
            binomialAtLeast_le_choose_mul_pow hp₀ hp₁ k (r + 1),
            binomialAtLeast_nonneg hp₀ hp₁ k (r + 1)]
      _ = (k.choose r : ℝ) * (p * p ^ r) + (k.choose (r + 1) : ℝ) * (p * p ^ r) := by
          rw [pow_succ']
          ring

/-- Closed form for at least `1` success in `k` trials: `1 - (1 - p) ^ k`. -/
theorem binomialAtLeast_one {A : Type*} [CommRing A] :
    ∀ k : ℕ, ∀ p : A, binomialAtLeast k 1 p = 1 - (1 - p) ^ k
  | 0, _ => by simp
  | k + 1, p => by
    rw [binomialAtLeast_succ_succ, binomialAtLeast_zero_right, binomialAtLeast_one k p, pow_succ']
    ring

/-- Closed form for at least `2` successes in `k` trials:
`1 - (1 - p) ^ k - k * p * (1 - p) ^ (k - 1)`. -/
theorem binomialAtLeast_two {A : Type*} [CommRing A] :
    ∀ k : ℕ, ∀ p : A,
      binomialAtLeast k 2 p = 1 - (1 - p) ^ k - (k : A) * p * (1 - p) ^ (k - 1)
  | 0, _ => by simp
  | 1, p => by simp [binomialAtLeast_succ_succ]
  | k + 2, p => by
    rw [binomialAtLeast_succ_succ, binomialAtLeast_one, binomialAtLeast_two (k + 1) p,
      Nat.add_sub_cancel]
    push_cast
    rw [pow_succ']
    ring

end Cslib
