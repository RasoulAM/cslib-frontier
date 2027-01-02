/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.BitString.Support
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# May's Theorem and Hamming balls as linear threshold functions

This module characterizes two structured subclasses of linear threshold functions
(`BitString.IsPTF 1`, using the linear-weight form `BitString.isPTF_one_iff_exists_linear` in
`BooleanAnalysis.PolynomialThreshold`) on the Boolean cube
[O'Donnell, Exercises 2.3 and 2.4][ODonnell2014]:

* **May's Theorem** [O'Donnell, Exercise 2.3][ODonnell2014]:
  * **(a)** A Boolean function `f : BooleanFunction n` is symmetric and monotone iff it is a
    threshold function `threshold n j` (`BitString.isSymmetric_and_monotone_iff_exists_threshold`),
    equivalently iff it is an equal-weight weighted majority
    `0 < signVal (f x) * (a₀ + ∑ i, signVal (x i))`
    (`BitString.isSymmetric_and_monotone_iff_exists_equalWeightLTF`, implying
    `BitString.isPTF_one_of_isSymmetric_and_monotone`).
  * **(b)** If `f : BooleanFunction n` is symmetric, monotone, and odd (`∀ x, f (!x) = !f x`),
    then `n` is odd and `f = majority n`
    (`BitString.odd_and_eq_majority_of_isSymmetric_monotone_odd`).
* **Hamming balls as equal-magnitude linear threshold functions**
  [O'Donnell, Exercise 2.4][ODonnell2014]: over any finite coordinate type `ι`, a Boolean function
  `f : (ι → Bool) → Bool` is the indicator of a Hamming ball `{x : Δ(x, z) < r}` (under either
  `f x = false` or `f x = true`, which are equivalent by complementing `z`,
  `BitString.exists_hammingBall_true_iff_exists_hammingBall_false`) iff it is expressible as a
  linear threshold function `0 < signVal (f x) * (a₀ + ∑ i, a i * signVal (x i))` with equal
  weight magnitudes `∀ i j, |a i| = |a j|` (`BitString.exists_hammingBall_iff_exists_equalAbsLTF`,
  `BitString.exists_hammingBall_true_iff_exists_equalAbsLTF`, implying
  `BitString.isPTF_one_of_exists_hammingBall`).

## Main results

* `Cslib.BitString.isSymmetric_and_monotone_iff_exists_threshold`,
  `Cslib.BitString.isSymmetric_and_monotone_iff_exists_equalWeightLTF`,
  `Cslib.BitString.isPTF_one_of_isSymmetric_and_monotone`: May's Theorem part (a) (Exercise 2.3(a)).
* `Cslib.BitString.odd_and_eq_majority_of_isSymmetric_monotone_odd`: May's Theorem part (b)
  (Exercise 2.3(b)).
* `Cslib.BitString.exists_hammingBall_true_iff_exists_hammingBall_false`,
  `Cslib.BitString.exists_hammingBall_iff_exists_equalAbsLTF`,
  `Cslib.BitString.exists_hammingBall_true_iff_exists_equalAbsLTF`,
  `Cslib.BitString.isPTF_one_of_exists_hammingBall`: Hamming balls are exactly equal-magnitude
  linear threshold functions (Exercise 2.4).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 2.6, Exercises 2.3–2.4.
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

section MaysTheorem

/-- **May's Theorem, part (a) (threshold form)** [O'Donnell, Exercise 2.3(a)][ODonnell2014]: a
Boolean function `f : BooleanFunction n` is symmetric and monotone iff it is a threshold function
`threshold n j` for some `j : ℕ`. -/
theorem isSymmetric_and_monotone_iff_exists_threshold {n : ℕ} {f : BooleanFunction n} :
    f.IsSymmetric ∧ Monotone f ↔ ∃ j : ℕ, f = threshold n j := by
  constructor
  · rintro ⟨hsym, hmono⟩
    by_cases hex : ∃ x : BitString n, f x = true
    · classical
      let W : Finset ℕ := (univ.filter fun x : BitString n => f x = true).image weight
      have hWne : W.Nonempty := by
        obtain ⟨x, hx⟩ := hex
        exact ⟨weight x, mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩, rfl⟩⟩
      let j : ℕ := W.min' hWne
      refine ⟨j, funext fun x => Bool.eq_iff_iff.2 ?_⟩
      rw [threshold_eq_true_iff]
      constructor
      · intro hfx
        exact min'_le W (weight x) (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ x, hfx⟩, rfl⟩)
      · intro hjx
        obtain ⟨y, hy, hyw⟩ := mem_image.1 (min'_mem W hWne)
        have hfy : f y = true := (mem_filter.1 hy).2
        have hjle : j ≤ n := by
          rw [show j = weight y from hyw.symm]
          exact weight_le_length y
        have hwxle : weight x ≤ n := weight_le_length x
        have hle : indicatorVector n (range j) ≤ indicatorVector n (range (weight x)) :=
          fun i => by
            simp only [indicatorVector, Bool.le_iff_imp, decide_eq_true_eq, mem_range]
            omega
        have hwj : weight (indicatorVector n (range j)) = j :=
          (weight_indicatorVector (range_mono hjle)).trans (card_range j)
        have hwx : weight (indicatorVector n (range (weight x))) = weight x :=
          (weight_indicatorVector (range_mono hwxle)).trans (card_range (weight x))
        have hfj : f (indicatorVector n (range j)) = true := by
          rw [hsym (indicatorVector n (range j)) y (hwj.trans hyw.symm)]
          exact hfy
        have hfxp : f (indicatorVector n (range (weight x))) = true := by
          have hm := hmono hle
          rw [hfj] at hm
          exact Bool.eq_true_of_true_le hm
        rwa [hsym x (indicatorVector n (range (weight x))) hwx.symm]
    · push Not at hex
      refine ⟨n + 1, funext fun x => ?_⟩
      rw [threshold_eq_false_of_lt (Nat.lt_succ_self n)]
      exact Bool.eq_false_iff.2 (hex x)
  · rintro ⟨j, rfl⟩
    exact ⟨isSymmetric_threshold j, monotone_threshold j⟩

/-- **May's Theorem, part (a) (weighted majority form)** [O'Donnell, Exercise 2.3(a)][ODonnell2014]:
a Boolean function `f : BooleanFunction n` is symmetric and monotone iff it is expressible as an
equal-weight weighted majority `0 < signVal (f x) * (a₀ + ∑ i, signVal (x i))` (with weights
`a₁ = ⋯ = aₙ = 1`). -/
theorem isSymmetric_and_monotone_iff_exists_equalWeightLTF {n : ℕ} {f : BooleanFunction n} :
    f.IsSymmetric ∧ Monotone f ↔
      ∃ a₀ : ℝ, ∀ x : BitString n, 0 < signVal (f x) * (a₀ + ∑ i, signVal (x i)) := by
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := isSymmetric_and_monotone_iff_exists_threshold.1 h
    refine ⟨2 * (j : ℝ) - 1 - n, fun x => ?_⟩
    rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, threshold_apply]
    by_cases hj : j ≤ weight x
    · simp only [hj, decide_true, signVal_true]
      cast_linarith
    · simp only [hj, decide_false, signVal_false]
      cast_linarith [show weight x + 1 ≤ j by omega]
  · rintro ⟨a₀, ha₀⟩
    have hsign (x : BitString n) :
        f x = true ↔ a₀ + ((n : ℝ) - 2 * (weight x : ℝ)) < 0 := by
      have hpos := ha₀ x
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin] at hpos
      cases hfx : f x <;> simp only [hfx, signVal_false, signVal_true, one_mul, neg_one_mul,
        Left.neg_pos_iff] at hpos ⊢
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun hlt => absurd hlt (not_lt.2 hpos.le)⟩
      · exact ⟨fun _ => hpos, fun _ => trivial⟩
    refine ⟨fun x y hxy => Bool.eq_iff_iff.2 ?_, fun x y hxy => Bool.le_iff_imp.2 fun hfx => ?_⟩
    · rw [hsign x, hsign y, hxy]
    · rw [hsign] at hfx ⊢
      cast_linarith [monotone_weight hxy]

/-- Symmetric monotone Boolean functions are linear threshold functions (`IsPTF 1`). -/
theorem isPTF_one_of_isSymmetric_and_monotone {n : ℕ} {f : BooleanFunction n}
    (hsym : f.IsSymmetric) (hmono : Monotone f) : IsPTF 1 f := by
  obtain ⟨a₀, ha₀⟩ := isSymmetric_and_monotone_iff_exists_equalWeightLTF.1 ⟨hsym, hmono⟩
  exact isPTF_one_iff_exists_linear.2 ⟨a₀, fun _ => 1, fun x => by simpa using ha₀ x⟩

/-- **May's Theorem, part (b)** [O'Donnell, Exercise 2.3(b)][ODonnell2014]: if
`f : BooleanFunction n` is symmetric, monotone, and odd (`∀ x, f (!x) = !f x`), then `n` is odd
and `f = majority n`. -/
theorem odd_and_eq_majority_of_isSymmetric_monotone_odd {n : ℕ} {f : BooleanFunction n}
    (hsym : f.IsSymmetric) (hmono : Monotone f)
    (hodd : ∀ x : BitString n, f (fun i => !x i) = !f x) :
    Odd n ∧ f = majority n := by
  have hOdd : Odd n := by
    by_contra hnot
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 hnot
    obtain ⟨x, hx⟩ := weightLayer_nonempty (n := n) (k := k) (by omega)
    have hwx : weight x = k := (mem_weightLayer.1 hx)
    have hwnot : weight (fun i => !x i) = weight x := by
      rw [weight_not, Fintype.card_fin, hwx]
      omega
    have heq := hsym (fun i => !x i) x hwnot
    rw [hodd x] at heq
    exact Bool.not_ne_self (f x) heq
  refine ⟨hOdd, ?_⟩
  obtain ⟨j, rfl⟩ := isSymmetric_and_monotone_iff_exists_threshold.1 ⟨hsym, hmono⟩
  obtain ⟨k, rfl⟩ := hOdd
  have hj : j = k + 1 := by
    obtain ⟨x, hx⟩ := weightLayer_nonempty (n := 2 * k + 1) (k := k) (by omega)
    have hwk : weight x = k := mem_weightLayer.1 hx
    have hwk1 : weight (fun i => !x i) = k + 1 := by
      rw [weight_not, Fintype.card_fin, hwk]
      omega
    have h := hodd x
    simp only [threshold, hwk, hwk1] at h
    by_cases h1 : j ≤ k <;> by_cases h2 : j ≤ k + 1 <;> simp_all <;> omega
  subst hj
  unfold majority
  congr 1
  omega

end MaysTheorem

section HammingBalls

variable {ι : Type*} [Fintype ι]

private theorem exists_hammingBall_of_const_sign {f : (ι → Bool) → Bool} {a₀ : ℝ}
    (hpos : ∀ x : ι → Bool, 0 < signVal (f x) * a₀) :
    ∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = false ↔ (hammingDist x z : ℝ) < r := by
  by_cases ha₀pos : 0 < a₀
  · refine ⟨fun _ => false, (Fintype.card ι : ℝ) + 1, fun x => ?_⟩
    have hfx : f x = false := by
      have := hpos x
      cases h : f x
      · rfl
      · simp only [h, signVal_true, neg_one_mul, Left.neg_pos_iff] at this
        linarith
    have hdist : (hammingDist x (fun _ => false) : ℝ) < (Fintype.card ι : ℝ) + 1 := by
      have : (hammingDist x (fun _ => false) : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast hammingDist_le_card_fintype (x := x) (y := fun _ => false)
      linarith
    exact ⟨fun _ => hdist, fun _ => hfx⟩
  · refine ⟨fun _ => false, 0, fun x => ?_⟩
    have hfx : f x = true := by
      have := hpos x
      cases h : f x
      · simp only [h, signVal_false, one_mul] at this
        exact absurd this ha₀pos
      · rfl
    have hnd : ¬((hammingDist x (fun _ => false) : ℝ) < 0) := not_lt.2 (Nat.cast_nonneg _)
    exact ⟨fun h => absurd (h.symm.trans hfx) Bool.false_ne_true, fun h => absurd h hnd⟩

/-- **Exercise 2.4 (`+1`/`false`-indicator form)** [O'Donnell, Exercise 2.4][ODonnell2014]:
a Boolean function `f : (ι → Bool) → Bool` indicates a Hamming ball (`f x = false ↔ Δ(x, z) < r`,
corresponding to `signVal (f x) = +1 ↔ Δ(x, z) < r`) iff it is expressible as a linear threshold
function `0 < signVal (f x) * (a₀ + ∑ i, a i * signVal (x i))` with equal weight magnitudes
`|a_i| = |a_j|` for all `i, j : ι`. -/
theorem exists_hammingBall_iff_exists_equalAbsLTF {f : (ι → Bool) → Bool} :
    (∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = false ↔ (hammingDist x z : ℝ) < r) ↔
      ∃ (a₀ : ℝ) (a : ι → ℝ), (∀ i j, |a i| = |a j|) ∧
        ∀ x : ι → Bool, 0 < signVal (f x) * (a₀ + ∑ i, a i * signVal (x i)) := by
  constructor
  · rintro ⟨z, r, hzr⟩
    refine ⟨2 * (⌈r⌉ : ℝ) - 1 - Fintype.card ι, fun i => signVal (z i),
      fun i j => by rw [abs_signVal, abs_signVal], fun x => ?_⟩
    rw [sum_signVal_mul_signVal_eq_card_sub, hammingDist_comm]
    by_cases hlt : (hammingDist x z : ℝ) < r
    · rw [(hzr x).2 hlt, signVal_false, one_mul]
      have hler : (hammingDist x z : ℝ) + 1 ≤ (⌈r⌉ : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 (Int.lt_ceil.2 hlt)
      linarith
    · have htrue : f x = true := Bool.eq_true_of_not_eq_false fun h => hlt ((hzr x).1 h)
      rw [htrue, signVal_true, neg_one_mul]
      have hger : (⌈r⌉ : ℝ) ≤ (hammingDist x z : ℝ) := by
        exact_mod_cast Int.ceil_le.2 (not_lt.1 hlt)
      linarith
  · rintro ⟨a₀, a, heq, hpos⟩
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      set c : ℝ := |a i₀|
      by_cases hc : c = 0
      · have ha0 (i : ι) : a i = 0 := abs_eq_zero.1 ((heq i i₀).trans hc)
        exact exists_hammingBall_of_const_sign fun x => by simpa [ha0] using hpos x
      · have hcpos : 0 < c := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hc)
        let z : ι → Bool := fun i => decide (a i < 0)
        have ha_eq (i : ι) : a i = c * signVal (z i) := by
          have habs : |a i| = c := heq i i₀
          by_cases hneg : a i < 0
          · simp [z, hneg, ← habs, abs_of_neg hneg]
          · simp [z, hneg, ← habs, abs_of_nonneg (not_lt.1 hneg)]
        refine ⟨z, (a₀ / c + Fintype.card ι) / 2, fun x => ?_⟩
        have hlin :
            a₀ + ∑ i, a i * signVal (x i) =
              c * (a₀ / c + Fintype.card ι - 2 * (hammingDist x z : ℝ)) := by
          have hsum : ∑ i, a i * signVal (x i) =
              c * ((Fintype.card ι : ℝ) - 2 * (hammingDist x z : ℝ)) := by
            rw [hammingDist_comm, ← sum_signVal_mul_signVal_eq_card_sub, mul_sum]
            exact sum_congr rfl fun i _ => by rw [ha_eq i, mul_assoc]
          rw [hsum]; field_simp [hc]; ring
        have hpx := hpos x
        rw [hlin] at hpx
        cases hfx : f x <;>
          simp only [hfx, signVal_false, signVal_true, one_mul, neg_one_mul] at hpx ⊢
        · have := (mul_pos_iff_of_pos_left hcpos).1 hpx
          exact ⟨fun _ => by linarith, fun _ => trivial⟩
        · exact ⟨fun h => absurd h Bool.false_ne_true.symm, fun hlt => by nlinarith⟩
    · rw [not_nonempty_iff] at hne
      exact exists_hammingBall_of_const_sign fun x => by
        simpa [univ_eq_empty] using hpos x

/-- **Exercise 2.4 (`true`-indicator form)** [O'Donnell, Exercise 2.4][ODonnell2014]: a Boolean
function `f : (ι → Bool) → Bool` satisfies `f x = true ↔ Δ(x, z) < r` for some Hamming ball iff it
is an equal-magnitude linear threshold function. -/
theorem exists_hammingBall_true_iff_exists_equalAbsLTF {f : (ι → Bool) → Bool} :
    (∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = true ↔ (hammingDist x z : ℝ) < r) ↔
      ∃ (a₀ : ℝ) (a : ι → ℝ), (∀ i j, |a i| = |a j|) ∧
        ∀ x : ι → Bool, 0 < signVal (f x) * (a₀ + ∑ i, a i * signVal (x i)) := by
  have hnot : (∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = true ↔ (hammingDist x z : ℝ) < r) ↔
      (∃ (z : ι → Bool) (r : ℝ), ∀ x, (!f x) = false ↔ (hammingDist x z : ℝ) < r) := by
    simp
  rw [hnot, exists_hammingBall_iff_exists_equalAbsLTF (f := fun x => !f x)]
  constructor
  · rintro ⟨a₀, a, heq, hpos⟩
    refine ⟨-a₀, fun i => -a i, fun i j => by simpa [abs_neg] using heq i j, fun x => ?_⟩
    have hx := hpos x
    simp only [signVal_not, neg_mul, sum_neg_distrib] at hx ⊢
    linarith
  · rintro ⟨a₀, a, heq, hpos⟩
    refine ⟨-a₀, fun i => -a i, fun i j => by simpa [abs_neg] using heq i j, fun x => ?_⟩
    have hx := hpos x
    simp only [signVal_not, neg_mul, sum_neg_distrib] at hx ⊢
    linarith

/-- **Complements of Hamming balls are Hamming balls**: `f` indicates a Hamming ball via
`f x = true ↔ Δ(x, z) < r` iff it indicates a Hamming ball via `f x = false ↔ Δ(x, z') < r'`. -/
theorem exists_hammingBall_true_iff_exists_hammingBall_false {f : (ι → Bool) → Bool} :
    (∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = true ↔ (hammingDist x z : ℝ) < r) ↔
      (∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = false ↔ (hammingDist x z : ℝ) < r) :=
  exists_hammingBall_true_iff_exists_equalAbsLTF.trans
    exists_hammingBall_iff_exists_equalAbsLTF.symm

/-- Indicators of Hamming balls are linear threshold functions (`IsPTF 1`). -/
theorem isPTF_one_of_exists_hammingBall [DecidableEq ι] {f : (ι → Bool) → Bool}
    (h : ∃ (z : ι → Bool) (r : ℝ), ∀ x, f x = false ↔ (hammingDist x z : ℝ) < r) :
    IsPTF 1 f := by
  obtain ⟨a₀, a, _, hpos⟩ := exists_hammingBall_iff_exists_equalAbsLTF.1 h
  exact isPTF_one_iff_exists_linear.2 ⟨a₀, a, hpos⟩

end HammingBalls

end Cslib.BitString
