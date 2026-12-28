/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.AffineForm
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.Dual
import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThresholdWeight
import CslibFrontier.Foundations.Data.BitString.FlipExpect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean and influences of linear threshold functions

We compare the signs of an affine form at antipodal points to study its mean. Conversely,
Chow's theorem implies that an unbiased linear threshold function is odd, so taking the odd
part of a strict representative removes the constant term. Strictness matters for the forward
implication since the zero form rounds to the constant +1.

The influence comparison takes place on each two-dimensional face. The lower bound for the
largest influence follows from the Fourier weight on level one.

## Main results

* `expect_eq_zero_of_linear_threshold` and `IsPTF.exists_linear_threshold_of_expect_eq_zero`
  relate balance to strict representations with zero constant term.
* `expect_nonneg_of_affine_threshold` and `exists_negative_constant_balanced_threshold`
  give the one-sided implication for nonnegative constant terms and a counterexample
  to its converse.
* `influence_le_of_abs_weight_le` orders influences by absolute weight.
* `IsPTF.exists_le_influence_of_expect_eq_zero` bounds the largest influence from below.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercises 5.2, 5.3 and 5.6][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}
  {a : ι → ℝ} {b : ℝ}

/-- A strict linear threshold with zero constant term has mean zero
[O'Donnell, Exercise 5.2(a)][ODonnell2014]. -/
theorem expect_eq_zero_of_linear_threshold (h : ∀ x, 0 < signVal (f x) * affineForm 0 a x) :
    𝔼 x, signVal (f x) = 0 := by
  have hodd (x : ι → Bool) : signVal (f fun i => !x i) = -signVal (f x) := by
    have hp := h x
    have hn := h fun i => !x i
    simp only [affineForm, zero_add, signVal_not, mul_neg, sum_neg_distrib] at hp hn
    cases h₁ : f x <;> cases h₂ : f (fun i => !x i) <;>
      simp [h₁, h₂] at hp hn ⊢ <;> linarith
  have he := Fintype.expect_comp_not (fun x => signVal (f x))
  simp only [hodd, expect_neg_distrib] at he
  linarith

/-- A nonnegative constant term forces a nonnegative mean, allowing ties to round to +1
[O'Donnell, Exercise 5.2(b)][ODonnell2014]. -/
theorem expect_nonneg_of_affine_threshold (hb : 0 ≤ b)
    (h : ∀ x, f x = true ↔ affineForm b a x < 0) :
    0 ≤ 𝔼 x, signVal (f x) := by
  have hp : 0 ≤ 𝔼 x, (signVal (f x) + signVal (f fun i => !x i)) := by
    refine expect_nonneg fun x _ => ?_
    cases h₁ : f x <;> cases h₂ : f (fun i => !x i) <;> simp
    have hpos := (h x).mp h₁
    have hneg := (h _).mp h₂
    simp only [affineForm, signVal_not, mul_neg, sum_neg_distrib] at hpos hneg
    linarith
  rw [expect_add_distrib, Fintype.expect_comp_not (fun x => signVal (f x))] at hp
  linarith

/-- A dictator is balanced even with constant term −1/2, disproving the converse
[O'Donnell, Exercise 5.2(b)][ODonnell2014]. -/
theorem exists_negative_constant_balanced_threshold (i : ι) :
    ∃ (b : ℝ) (a : ι → ℝ), b < 0 ∧ (∀ x, 0 < signVal (x i) * affineForm b a x) ∧
      𝔼 x : ι → Bool, signVal (x i) = 0 := by
  let a : ι → ℝ := fun j => if j = i then 1 else 0
  have ha (b : ℝ) (x : ι → Bool) : affineForm b a x = b + signVal (x i) := by
    simp [affineForm, a, ite_mul]
  refine ⟨-1/2, a, by norm_num, fun x => ?_, expect_eq_zero_of_linear_threshold
    (f := fun x => x i) (a := a) fun x => ?_⟩
  all_goals rw [ha]; cases x i <;> norm_num

/-- Every unbiased linear threshold function admits a strict representation without a constant
term [O'Donnell, Exercise 5.2(c)][ODonnell2014]. -/
theorem IsPTF.exists_linear_threshold_of_expect_eq_zero (hf : IsPTF 1 f)
    (hμ : 𝔼 x, signVal (f x) = 0) :
    ∃ a : ι → ℝ, ∀ x, 0 < signVal (f x) * affineForm 0 a x := by
  have hodd : (fun x : ι → Bool => !f (fun i => !x i)) = f := by
    apply hf.eq_of_fourierCoeff_eq
    intro S hS
    simp only [signVal_not]
    rw [← show dual (fun x => signVal (f x)) = (fun x => -signVal (f fun i => !x i))
      from funext (dual_apply _), fourierCoeff_dual]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h | h
    · simp [card_eq_zero.mp h, hμ]
    · simp [h]
  obtain ⟨p, hdeg, hp⟩ := isPTF_iff.mp hf
  refine ⟨fun i => fourierCoeff p {i}, fun x => ?_⟩
  have hlin : oddPart p x = affineForm 0 (fun i => fourierCoeff p {i}) x := by
    rw [oddPart_eq_sum_fourierCoeff, affineForm, zero_add,
      ← sum_subset (s₁ := univ.image fun i : ι => ({i} : Finset ι)) ?_ ?_,
      sum_image fun _ _ _ _ h => singleton_injective h]
    · simp only [chi_singleton]
    · intro S hS
      obtain ⟨i, _, rfl⟩ := mem_image.mp hS
      simp
    · intro S hS hn
      have hne : #S ≠ 1 := fun h => hn (by simpa [card_eq_one, eq_comm] using h)
      have hpos := (mem_filter.mp hS).2.pos
      rw [hdeg S (by omega), zero_mul]
  rw [← hlin, oddPart_apply, ← mul_div_assoc, mul_sub]
  have hn := hp (fun i => !x i)
  have he := congrArg signVal (congrFun hodd x)
  simp only [signVal_not] at he
  have he' := congrArg (fun t => t * p (fun i => !x i)) he
  linarith [hp x]

-- On a square, more vertical than horizontal crossings are possible only if each row
-- is constant and the rows differ.
private theorem face_crossings (u v w z : Bool) (h : ¬(u = v ∧ w = z ∧ u ≠ w)) :
    (if w = u then 0 else 1 : ℝ) + (if z = v then 0 else 1) ≤
      (if v = u then 0 else 1) + (if z = w then 0 else 1) := by
  have ht : ∀ u v w z : Bool, ¬(u = v ∧ w = z ∧ u ≠ w) →
      (if w = u then 0 else 1 : ℕ) + (if z = v then 0 else 1) ≤
        (if v = u then 0 else 1) + (if z = w then 0 else 1) := by decide
  exact_mod_cast ht u v w z h

private theorem no_separated_rows {A B C D : ℝ} {u v w z : Bool}
    (hu : u = true ↔ A < 0) (hv : v = true ↔ B < 0)
    (hw : w = true ↔ C < 0) (hz : z = true ↔ D < 0)
    (he : A - C = B - D) (hle : |A - C| ≤ |A - B|) : ¬(u = v ∧ w = z ∧ u ≠ w) := by
  rintro ⟨rfl, rfl, hne⟩
  cases u <;> cases w <;> simp at hu hv hw hz hne
  · exact (not_lt.mpr (le_abs_self _ |>.trans hle))
      (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · exact (not_lt.mpr (neg_le_abs _ |>.trans hle))
      (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- For an affine threshold, a larger absolute weight gives at least as much influence.
This pairwise comparison allows ties to round to +1 [O'Donnell, Exercise 5.3][ODonnell2014]. -/
theorem influence_le_of_abs_weight_le (h : ∀ x, f x = true ↔ affineForm b a x < 0)
    {i j : ι} (hle : |a j| ≤ |a i|) :
    influence j (fun x => signVal (f x)) ≤ influence i (fun x => signVal (f x)) := by
  by_cases hij : i = j
  · subst j
    exact le_rfl
  let d (k : ι) (x : ι → Bool) : ℝ := if f (update x k (!x k)) = f x then 0 else 1
  have hface (x : ι → Bool) :
      d j x + d j (update x i (!x i)) ≤ d i x + d i (update x j (!x j)) := by
    simp only [d, update_of_ne hij, update_of_ne (Ne.symm hij), update_comm hij]
    apply face_crossings
    refine no_separated_rows (h _) (h _) (h _) (h _) ?_ ?_
    · have hboth := affineForm_update_not b a i (update x j (!x j))
      rw [update_of_ne hij] at hboth
      rw [hboth, affineForm_update_not, affineForm_update_not]
      ring
    · simp only [affineForm_update_not, sub_sub_cancel, abs_mul, abs_signVal, mul_one]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hh := expect_le_expect (s := univ) fun x _ => hface x
  rw [expect_add_distrib, expect_add_distrib, expect_update_not i (d j),
    expect_update_not j (d i)] at hh
  rw [influence_signVal, influence_signVal]
  change 𝔼 x, d j x ≤ 𝔼 x, d i x
  linarith

/-- An unbiased linear threshold function has a coordinate of influence at least
`1 / √(2n)` [O'Donnell, Exercise 5.6][ODonnell2014]. -/
theorem IsPTF.exists_le_influence_of_expect_eq_zero (hf : IsPTF 1 f)
    (hμ : 𝔼 x, signVal (f x) = 0) :
    ∃ i, 1 / √(2 * (Fintype.card ι : ℝ)) ≤ influence i (fun x => signVal (f x)) := by
  have h := hf.one_half_le_sum_fourierCoeff_sq
  have hs : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
      insert ∅ (univ.filter fun S : Finset ι => #S = 1) := by
    ext S
    simp [Nat.le_one_iff_eq_zero_or_eq_one]
  rw [hs, sum_insert (by simp), fourierCoeff_empty, hμ, zero_pow two_ne_zero, zero_add] at h
  change 1 / 2 ≤ levelWeight 1 (fun x => signVal (f x)) at h
  rw [levelWeight_one] at h
  have hn : (univ : Finset ι).Nonempty := nonempty_of_ne_empty fun he => by
    rw [he, sum_empty] at h
    norm_num at h
  obtain ⟨i, _, hi⟩ := univ.exists_max_image
    (fun j => fourierCoeff (fun x => signVal (f x)) {j} ^ 2) hn
  have hh := h.trans (sum_le_sum hi)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  have hc : 0 < Fintype.card ι := by simpa using card_pos.mpr hn
  refine ⟨i, le_trans ?_ (abs_fourierCoeff_singleton_le_influence f i)⟩
  rw [div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [one_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  linarith

end Cslib.BitString
