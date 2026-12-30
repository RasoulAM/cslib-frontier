/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Robust Le Cam–Birgé and Scheffé pairwise tests

This module constructs robust pairwise hypothesis tests between finite discrete distributions:

1. **Hellinger Le Cam–Birgé test (`leCamBirgeTest`):** compares the product of clipped
   midpoint likelihood-ratio square roots `birgeWeight q₀ q₁ (x i) = √((q₀ + 2 q₁) / (2 q₀ + q₁))`
   against threshold `1`. Unlike the bare likelihood ratio `q₀^n ≤ q₁^n`, `birgeWeight` takes
   values in `[1 / √2, √2]` everywhere, making it robust under arbitrary Hellinger perturbations:
   under any unknown distribution `p` with `10 * h(p, q₀) ≤ h(q₀, q₁)` (in particular `h(p, q₀) ≤ r`
   when `10 * r ≤ h(q₀, q₁)`), the probability of rejecting `q₀` is at most
   `Real.exp (-n * h²(q₀, q₁) / 25)` (this `1/3`–`2/3` clipped `birgeWeight` formulation and its
   explicit constants are proved in this library; see [LeCam1973] and [Birge1983] as background).
2. **Total-variation Scheffé test (`scheffeTest`):** compares the empirical mass of the Scheffé
   set `scheffeSet q₀ q₁ = {a | q₁(a) < q₀(a)}` against the midpoint `(q₀(A) + q₁(A)) / 2`.
   Under any distribution `p` with `dist p q₀ + γ ≤ dist q₀ q₁ / 2` (in particular `dist p q₀ ≤ r`
   and `3 * r + 2 * γ ≤ dist p q₁`), the error probability is at most `Real.exp (-2 * n * γ ^ 2)`
   (this Hoeffding-based formulation and proof are this library's formulation; see
   [DevroyeLugosi2001] as background).

## Main definitions

* `Cslib.Probability.HypothesisSelection.birgeWeight`,
  `Cslib.Probability.HypothesisSelection.leCamBirgeTest`: Birgé's bounded likelihood-ratio
  statistic and pairwise Hellinger test.
* `Cslib.Probability.HypothesisSelection.scheffeSet`,
  `Cslib.Probability.HypothesisSelection.empiricalMass`,
  `Cslib.Probability.HypothesisSelection.scheffeTest`: Scheffé witness set, empirical frequency,
  and pairwise TV test.

## Main results

* `Cslib.Probability.HypothesisSelection.sum_mul_birgeWeight_le_of_mul`: Hellinger-ball drift
  bound `∑ a, p(a) * birgeWeight q₀ q₁ a ≤ 1 - h²(q₀, q₁) / 25` when `10 * h(p, q₀) ≤ h(q₀, q₁)`.
* `Cslib.Probability.HypothesisSelection.leCamBirgeTest_false_le`,
  `Cslib.Probability.HypothesisSelection.leCamBirgeTest_true_le`: two-sided exponential error
  bounds for `leCamBirgeTest`.
* `Cslib.Probability.HypothesisSelection.abs_empiricalMass_sub_ge_le`: Hoeffding concentration for
  `empiricalMass`.
* `Cslib.Probability.HypothesisSelection.scheffeTest_false_le`,
  `Cslib.Probability.HypothesisSelection.scheffeTest_true_le`: one-sided exponential error bounds
  for `scheffeTest`.

## References

* [L. Le Cam, *Convergence of estimates under dimensionality restrictions*, Ann. Statist. 1(1),
  38–53, 1973][LeCam1973] (bibliographic metadata only; article text not inspected).
* [L. Birgé, *Approximation dans les espaces métriques et théorie de l'estimation*, Z. Wahrsch.
  Verw. Gebiete 65, 181–237, 1983][Birge1983] (bibliographic metadata only; article text not
  inspected).
* [L. Devroye, G. Lugosi, *Combinatorial Methods in Density Estimation*][DevroyeLugosi2001]
  (bibliographic metadata only; book text not inspected, no chapter/theorem numbers claimed).
-/

public section

namespace Cslib.Probability.HypothesisSelection

open Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {α : Type*}

section HellingerTest

private noncomputable def birgeScalar (a b : ℝ) : ℝ :=
  if 2 * a ^ 2 + b ^ 2 = 0 then 1
  else Real.sqrt ((a ^ 2 + 2 * b ^ 2) / (2 * a ^ 2 + b ^ 2))

private lemma birgeDen_eq_zero_iff {a b : ℝ} : 2 * a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg_left (mul_nonneg zero_le_two (sq_nonneg a)) (sq_nonneg b),
    mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff, or_iff_right two_ne_zero]

private lemma birgeDen_pos {a b : ℝ} (h0 : 2 * a ^ 2 + b ^ 2 ≠ 0) :
    0 < 2 * a ^ 2 + b ^ 2 :=
  (add_nonneg (mul_nonneg zero_le_two (sq_nonneg a)) (sq_nonneg b)).lt_of_ne' h0

private theorem birgeScalar_pos {a b : ℝ} : 0 < birgeScalar a b := by
  dsimp only [birgeScalar]
  split_ifs with h0
  · exact zero_lt_one
  · have hnum : 0 < a ^ 2 + 2 * b ^ 2 := add_comm (2 * b ^ 2) (a ^ 2) ▸
      birgeDen_pos fun h => h0 (birgeDen_eq_zero_iff.mpr (birgeDen_eq_zero_iff.mp h).symm)
    exact Real.sqrt_pos.mpr (div_pos hnum (birgeDen_pos h0))

private theorem birgeScalar_le_sqrt_two {a b : ℝ} : birgeScalar a b ≤ Real.sqrt 2 := by
  dsimp only [birgeScalar]
  split_ifs with h0
  · exact Real.one_le_sqrt.mpr one_le_two
  · refine Real.sqrt_le_sqrt ((div_le_iff₀ (birgeDen_pos h0)).mpr ?_)
    rw [mul_add]
    exact add_le_add_left ((le_mul_of_one_le_left (sq_nonneg a) one_le_two).trans
      (le_mul_of_one_le_left (mul_nonneg zero_le_two (sq_nonneg a)) one_le_two)) _

private theorem birgeScalar_symm (a b : ℝ) :
    birgeScalar b a = (birgeScalar a b)⁻¹ := by
  dsimp only [birgeScalar]
  by_cases h0 : 2 * a ^ 2 + b ^ 2 = 0
  · obtain ⟨rfl, rfl⟩ := birgeDen_eq_zero_iff.mp h0
    simp only [zero_pow two_ne_zero, mul_zero, add_zero, ↓reduceIte, inv_one]
  · have h0' : 2 * b ^ 2 + a ^ 2 ≠ 0 := fun h =>
      h0 (birgeDen_eq_zero_iff.mpr (birgeDen_eq_zero_iff.mp h).symm)
    rw [ite_eq_right h0', ite_eq_right h0, ← Real.sqrt_inv, inv_div, add_comm (b ^ 2),
      add_comm (2 * b ^ 2)]

private theorem sq_mul_birgeScalar_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 * birgeScalar a b + (b ^ 2 - a ^ 2) / 3 ≤
      (a ^ 2 + b ^ 2) / 2 - (a - b) ^ 2 / 8 := by
  dsimp only [birgeScalar]
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := birgeDen_eq_zero_iff.mp h0
    simp only [zero_pow two_ne_zero, mul_one, sub_self, zero_div, add_zero, le_refl]
  · have hden := birgeDen_pos h0
    have hnum : 0 ≤ a ^ 2 + 2 * b ^ 2 :=
      add_nonneg (sq_nonneg a) (mul_nonneg zero_le_two (sq_nonneg b))
    rw [← le_sub_iff_add_le]
    refine le_of_sq_le_sq ?_ ((div_nonneg
      (add_nonneg (mul_nonneg (Nat.ofNat_nonneg 8) (sq_nonneg a)) (sq_nonneg (3 * a + b)))
      (Nat.ofNat_nonneg 24)).trans_eq (by ring))
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum hden.le), ← pow_mul, mul_div_assoc',
      div_le_iff₀ hden, ← sub_nonneg]
    have h1 : 0 ≤ (a ^ 2 + 7 * a * b + b ^ 2) ^ 2 + (a ^ 2 + 6 * a * b) ^ 2 +
        a ^ 2 * b * (386 * a + 12 * b) :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg a) hb)
          (add_nonneg (mul_nonneg (Nat.ofNat_nonneg 386) ha)
            (mul_nonneg (Nat.ofNat_nonneg 12) hb)))
    exact (div_nonneg (mul_nonneg (sq_nonneg (a - b)) h1) (Nat.ofNat_nonneg 576)).trans_eq (by ring)

private theorem mul_abs_birgeScalar_sub_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * |birgeScalar a b - 1| ≤ |a - b| / 2 := by
  dsimp only [birgeScalar]
  split_ifs with h0
  · rw [sub_self, abs_zero, mul_zero]
    exact div_nonneg (abs_nonneg _) zero_le_two
  · have hden := birgeDen_pos h0
    have hnum : 0 ≤ a ^ 2 + 2 * b ^ 2 :=
      add_nonneg (sq_nonneg a) (mul_nonneg zero_le_two (sq_nonneg b))
    set w := Real.sqrt ((a ^ 2 + 2 * b ^ 2) / (2 * a ^ 2 + b ^ 2))
    have hw : (1 / 2 : ℝ) ≤ w := Real.le_sqrt_of_sq_le ((le_div_iff₀ hden).mpr <|
      sub_nonneg.mp ((div_nonneg (add_nonneg (mul_nonneg zero_le_two (sq_nonneg a))
        (mul_nonneg (Nat.ofNat_nonneg 7) (sq_nonneg b))) (Nat.ofNat_nonneg 4)).trans_eq (by ring)))
    have hw1 : 0 < w + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
    have hkey : 2 * (a * (a + b)) ≤ (2 * a ^ 2 + b ^ 2) * (w + 1) :=
      (sub_nonneg.mp ((div_nonneg (add_nonneg (mul_nonneg zero_le_two (sq_nonneg (a - b)))
        (sq_nonneg b)) zero_le_two).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hw 1) hden.le)
    have hw_sq : (w ^ 2 - 1) * (2 * a ^ 2 + b ^ 2) = (b - a) * (a + b) := by
      rw [Real.sq_sqrt (div_nonneg hnum hden.le), sub_mul, div_mul_cancel₀ _ hden.ne', one_mul]
      ring
    have hprod : |w - 1| * (w + 1) * (2 * a ^ 2 + b ^ 2) = |a - b| * (a + b) := by
      rw [← abs_of_pos hw1, ← abs_of_pos hden, ← abs_mul, ← abs_mul, mul_comm (w - 1),
        ← sq_sub_sq, one_pow, hw_sq, abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg ha hb)]
    refine le_of_mul_le_mul_right ?_ (mul_pos (mul_pos hw1 hden) zero_lt_two)
    calc a * |w - 1| * ((w + 1) * (2 * a ^ 2 + b ^ 2) * 2)
        = 2 * a * (|w - 1| * (w + 1) * (2 * a ^ 2 + b ^ 2)) := by ring
      _ = |a - b| * (2 * (a * (a + b))) := by
            rw [hprod]
            ring
      _ ≤ |a - b| * ((2 * a ^ 2 + b ^ 2) * (w + 1)) := mul_le_mul_of_nonneg_left hkey (abs_nonneg _)
      _ = |a - b| / 2 * ((w + 1) * (2 * a ^ 2 + b ^ 2) * 2) := by ring

/-- Clipped midpoint likelihood-ratio square root used by Le Cam and Birgé's pairwise Hellinger
test: `√((q₀(a) + 2 q₁(a)) / (2 q₀(a) + q₁(a)))`, defaulting to `1` when both distributions vanish
at `a`. It always lies in `[1 / √2, √2]`. -/
noncomputable def birgeWeight (q₀ q₁ : _root_.PMF α) (a : α) : ℝ :=
  birgeScalar (Real.sqrt (q₀ a).toReal) (Real.sqrt (q₁ a).toReal)

/-- Explicit formula for `birgeWeight q₀ q₁ a` in terms of `q₀ a` and `q₁ a`. -/
theorem birgeWeight_eq (q₀ q₁ : _root_.PMF α) (a : α) :
    birgeWeight q₀ q₁ a =
      if 2 * (q₀ a).toReal + (q₁ a).toReal = 0 then 1
      else Real.sqrt (((q₀ a).toReal + 2 * (q₁ a).toReal) /
        (2 * (q₀ a).toReal + (q₁ a).toReal)) := by
  simp only [birgeWeight, birgeScalar, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Positivity of `birgeWeight q₀ q₁ a`. -/
theorem birgeWeight_pos (q₀ q₁ : _root_.PMF α) (a : α) : 0 < birgeWeight q₀ q₁ a :=
  birgeScalar_pos

/-- Upper bound `birgeWeight q₀ q₁ a ≤ √2`. -/
theorem birgeWeight_le_sqrt_two (q₀ q₁ : _root_.PMF α) (a : α) :
    birgeWeight q₀ q₁ a ≤ Real.sqrt 2 :=
  birgeScalar_le_sqrt_two

/-- Swapping `q₀` and `q₁` inverts `birgeWeight q₀ q₁ a`. -/
theorem birgeWeight_symm (q₀ q₁ : _root_.PMF α) (a : α) :
    birgeWeight q₁ q₀ a = (birgeWeight q₀ q₁ a)⁻¹ :=
  birgeScalar_symm _ _

/-- Lower bound `1 / √2 ≤ birgeWeight q₀ q₁ a`. -/
theorem inv_sqrt_two_le_birgeWeight (q₀ q₁ : _root_.PMF α) (a : α) :
    (Real.sqrt 2)⁻¹ ≤ birgeWeight q₀ q₁ a := by
  rw [← inv_inv (birgeWeight q₀ q₁ a), ← birgeWeight_symm]
  exact inv_anti₀ birgeScalar_pos birgeScalar_le_sqrt_two

/-- General Hellinger drift bound for `birgeWeight` under an arbitrary distribution `p`:
`∑ a, p(a) * birgeWeight q₀ q₁ a ≤
  1 - h²(q₀, q₁) / 4 + 2 (√2 - 1) h²(p, q₀) + 2 h(p, q₀) h(q₀, q₁)`. -/
theorem sum_mul_birgeWeight_le [Fintype α] (p q₀ q₁ : _root_.PMF α) :
    ∑ a, (p a).toReal * birgeWeight q₀ q₁ a ≤
      1 - hellingerSq q₀ q₁ / 4 + 2 * (Real.sqrt 2 - 1) * hellingerSq p q₀ +
        2 * hellingerDist p q₀ * hellingerDist q₀ q₁ := by
  let u : α → ℝ := fun x => Real.sqrt (p x).toReal
  let a : α → ℝ := fun x => Real.sqrt (q₀ x).toReal
  let b : α → ℝ := fun x => Real.sqrt (q₁ x).toReal
  let w : α → ℝ := fun x => birgeWeight q₀ q₁ x
  have hH (r s : _root_.PMF α) :
      ∑ x, (Real.sqrt (r x).toReal - Real.sqrt (s x).toReal) ^ 2 = 2 * hellingerSq r s := by
    rw [hellingerSq_eq_sum]
    ring
  have hsum_q0 : ∑ x, (q₀ x).toReal * w x ≤ 1 - hellingerSq q₀ q₁ / 4 := by
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      sq_mul_birgeScalar_le (Real.sqrt_nonneg (q₀ x).toReal) (Real.sqrt_nonneg (q₁ x).toReal)
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    simp_rw [← Finset.sum_div] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal, sum_toReal, hH q₀ q₁,
      sub_self, zero_div, add_zero] at hsum
    exact hsum.trans_eq (by ring)
  have hterm1 :
      ∑ x : α, (u x - a x) ^ 2 * (w x - 1) ≤ 2 * (Real.sqrt 2 - 1) * hellingerSq p q₀ := by
    refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (birgeWeight_le_sqrt_two q₀ q₁ x) 1) (sq_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul, hH p q₀]
    ring
  have hterm2 :
      ∑ x : α, 2 * a x * (u x - a x) * (w x - 1) ≤
        2 * hellingerDist p q₀ * hellingerDist q₀ q₁ := by
    have hpt (x : α) : 2 * a x * (u x - a x) * (w x - 1) ≤ |u x - a x| * |a x - b x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_right_comm 2 (a x), mul_assoc (2 * |u x - a x|)]
      refine (mul_le_mul_of_nonneg_left (mul_abs_birgeScalar_sub_one_le
        (Real.sqrt_nonneg (q₀ x).toReal) (Real.sqrt_nonneg (q₁ x).toReal))
        (mul_nonneg zero_le_two (abs_nonneg (u x - a x)))).trans_eq ?_
      rw [mul_comm 2, mul_assoc, mul_div_cancel₀ _ two_ne_zero]
    refine (Finset.sum_le_sum fun x _ => hpt x).trans
      ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_)
    simp_rw [sq_abs]
    rw [hH p q₀, hH q₀ q₁, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
      hellingerDist_eq_sqrt_hellingerSq, hellingerDist_eq_sqrt_hellingerSq,
      mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two, mul_assoc]
  have hpt_eq (x : α) :
      (p x).toReal * birgeWeight q₀ q₁ x = (q₀ x).toReal * w x + (u x - a x) ^ 2 * (w x - 1) +
        2 * a x * (u x - a x) * (w x - 1) + ((p x).toReal - (q₀ x).toReal) := by
    rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := p x)),
      ← Real.sq_sqrt (ENNReal.toReal_nonneg (a := q₀ x))]
    ring
  simp_rw [hpt_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_toReal, sub_self, add_zero]
  exact add_le_add (add_le_add hsum_q0 hterm1) hterm2

/-- Robust Hellinger-ball drift bound: whenever `10 * hellingerDist p q₀ ≤ hellingerDist q₀ q₁`,
`∑ a, (p a).toReal * birgeWeight q₀ q₁ a ≤ 1 - hellingerSq q₀ q₁ / 25`. -/
theorem sum_mul_birgeWeight_le_of_mul [Fintype α] {p q₀ q₁ : _root_.PMF α}
    (hsep : 10 * hellingerDist p q₀ ≤ hellingerDist q₀ q₁) :
    ∑ a, (p a).toReal * birgeWeight q₀ q₁ a ≤ 1 - hellingerSq q₀ q₁ / 25 := by
  have hsq : hellingerSq p q₀ ≤ hellingerSq q₀ q₁ / 100 := by
    rw [le_div_iff₀ (Nat.ofNat_pos (n := 100)), ← hellingerDist_sq, ← hellingerDist_sq]
    exact (by ring : hellingerDist p q₀ ^ 2 * 100 = (10 * hellingerDist p q₀) ^ 2) ▸
      pow_le_pow_left₀ (mul_nonneg (Nat.ofNat_nonneg 10) (hellingerDist_nonneg _ _)) hsep 2
  have hprod : 2 * hellingerDist p q₀ * hellingerDist q₀ q₁ ≤ hellingerSq q₀ q₁ / 5 := by
    rw [le_div_iff₀ (Nat.ofNat_pos (n := 5)), ← hellingerDist_sq, sq]
    exact (by ring : 2 * hellingerDist p q₀ * hellingerDist q₀ q₁ * 5 =
      10 * hellingerDist p q₀ * hellingerDist q₀ q₁) ▸
      mul_le_mul_of_nonneg_right hsep (hellingerDist_nonneg _ _)
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr
    ⟨div_nonneg (Nat.ofNat_nonneg 3) zero_le_two,
      sub_nonneg.mp ((sq_nonneg (1 / 2 : ℝ)).trans_eq (by ring))⟩
  have ht1 : 2 * (Real.sqrt 2 - 1) * hellingerSq p q₀ ≤ hellingerSq q₀ q₁ / 100 :=
    (mul_le_mul_of_nonneg_right
      (sub_nonneg.mp ((mul_nonneg zero_le_two (sub_nonneg.mpr hsqrt2)).trans_eq (by ring)))
      (hellingerSq_nonneg _ _)).trans ((one_mul (hellingerSq p q₀)).symm ▸ hsq)
  exact (sum_mul_birgeWeight_le p q₀ q₁).trans <|
    (add_le_add (add_le_add_right ht1 _) hprod).trans_eq (by ring)

private theorem sum_iid_mul_prod [Fintype α] (p : _root_.PMF α) (f : α → ℝ) (n : ℕ) :
    ∑ x : Fin n → α, (iid p n x).toReal * ∏ i, f (x i) = (∑ a, (p a).toReal * f a) ^ n := by
  simp_rw [iid_eq_pi, pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ a => (p a).toReal * f a), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Markov bound for the product of Birgé weights over `n` i.i.d. draws from `p`. -/
theorem toOuterMeasure_iid_birgeWeight_ge_one_le [Fintype α]
    (p q₀ q₁ : _root_.PMF α) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | 1 ≤ ∏ i, birgeWeight q₀ q₁ (x i)}).toReal ≤
      (∑ a, (p a).toReal * birgeWeight q₀ q₁ a) ^ n := by
  rw [toOuterMeasure_apply_toReal, ← sum_iid_mul_prod p (birgeWeight q₀ q₁) n]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact le_mul_of_one_le_right ENNReal.toReal_nonneg hx
  · exact mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ => (birgeWeight_pos _ _ _).le)

private theorem toOuterMeasure_iid_birgeWeight_ge_one_le_exp [Finite α]
    {p q₀ q₁ : _root_.PMF α} (hsep : 10 * hellingerDist p q₀ ≤ hellingerDist q₀ q₁) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | 1 ≤ ∏ i, birgeWeight q₀ q₁ (x i)}).toReal ≤
      Real.exp (-(n : ℝ) * hellingerSq q₀ q₁ / 25) := by
  let := Fintype.ofFinite α
  have hexp_base :
      ∑ a, (p a).toReal * birgeWeight q₀ q₁ a ≤ Real.exp (-hellingerSq q₀ q₁ / 25) :=
    (sum_mul_birgeWeight_le_of_mul hsep).trans <| by
      simpa only [sub_eq_add_neg, add_comm (1 : ℝ), neg_div] using
        Real.add_one_le_exp (-hellingerSq q₀ q₁ / 25)
  refine (toOuterMeasure_iid_birgeWeight_ge_one_le p q₀ q₁ n).trans ?_
  refine (pow_le_pow_left₀
    (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (birgeWeight_pos _ _ a).le)
    hexp_base n).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_div_assoc', mul_neg, neg_mul]

open Classical in
/-- Le Cam–Birgé pairwise Hellinger test: outputs `true` (favoring `q₀`) iff
`∏ i, birgeWeight q₀ q₁ (x i) < 1`, and `false` (favoring `q₁`) otherwise. -/
@[expose] noncomputable def leCamBirgeTest {n : ℕ} (q₀ q₁ : _root_.PMF α)
    (x : Fin n → α) : Bool :=
  decide (∏ i, birgeWeight q₀ q₁ (x i) < 1)

/-- Type-I robustness of `leCamBirgeTest`: if `p` is close to `q₀` relative to the separation
`h(q₀, q₁)` (`10 * h(p, q₀) ≤ h(q₀, q₁)`), then `leCamBirgeTest q₀ q₁` rejects `q₀` with
probability at most `Real.exp (-n * h²(q₀, q₁) / 25)`. -/
theorem leCamBirgeTest_false_le [Finite α] {p q₀ q₁ : _root_.PMF α}
    (hsep : 10 * hellingerDist p q₀ ≤ hellingerDist q₀ q₁) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | leCamBirgeTest q₀ q₁ x = false}).toReal ≤
      Real.exp (-(n : ℝ) * hellingerSq q₀ q₁ / 25) := by
  rw [show {x : Fin n → α | leCamBirgeTest q₀ q₁ x = false} =
      {x : Fin n → α | 1 ≤ ∏ i, birgeWeight q₀ q₁ (x i)} from Set.ext fun x => by
    simp only [Set.mem_ofPred_eq, leCamBirgeTest, decide_eq_false_iff_not, not_lt]]
  exact toOuterMeasure_iid_birgeWeight_ge_one_le_exp hsep n

/-- Type-II robustness of `leCamBirgeTest`: if `10 * h(p, q₁) ≤ h(q₀, q₁)`, then
`leCamBirgeTest q₀ q₁` accepts `q₀` (`= true`) with probability at most
`Real.exp (-n * h²(q₀, q₁) / 25)`. -/
theorem leCamBirgeTest_true_le [Finite α] {p q₀ q₁ : _root_.PMF α}
    (hsep : 10 * hellingerDist p q₁ ≤ hellingerDist q₀ q₁) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | leCamBirgeTest q₀ q₁ x = true}).toReal ≤
      Real.exp (-(n : ℝ) * hellingerSq q₀ q₁ / 25) := by
  refine (toOuterMeasure_toReal_mono (t := {x | 1 ≤ ∏ i, birgeWeight q₁ q₀ (x i)}) _
      fun x hx => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, leCamBirgeTest, decide_eq_true_eq] at hx
    rw [Set.mem_ofPred_eq, Finset.prod_congr rfl fun i _ => birgeWeight_symm q₀ q₁ (x i),
      Finset.prod_inv_distrib]
    exact (one_le_inv₀ (Finset.prod_pos fun _ _ => birgeWeight_pos _ _ _)).mpr hx.le
  · rw [hellingerSq_comm q₀ q₁]
    exact toOuterMeasure_iid_birgeWeight_ge_one_le_exp (hellingerDist_comm q₀ q₁ ▸ hsep) n

private theorem leCamBirgeTest_radius_helper {p q q₀ q₁ : _root_.PMF α} {r : ℝ}
    (hr : 0 ≤ r) (hp : hellingerDist p q ≤ r) (hsep : 10 * r ≤ hellingerDist q₀ q₁) (n : ℕ) :
    10 * hellingerDist p q ≤ hellingerDist q₀ q₁ ∧
      Real.exp (-(n : ℝ) * hellingerSq q₀ q₁ / 25) ≤ Real.exp (-4 * (n : ℝ) * r ^ 2) := by
  refine ⟨(mul_le_mul_of_nonneg_left hp (Nat.ofNat_nonneg 10)).trans hsep,
    Real.exp_le_exp.mpr ?_⟩
  have hsq : 4 * r ^ 2 ≤ hellingerSq q₀ q₁ / 25 := by
    rw [le_div_iff₀ (Nat.ofNat_pos (n := 25)), ← hellingerDist_sq]
    exact (by ring : 4 * r ^ 2 * 25 = (10 * r) ^ 2) ▸
      pow_le_pow_left₀ (mul_nonneg (Nat.ofNat_nonneg 10) hr) hsep 2
  have hmul := neg_le_neg (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n))
  exact (by ring : -(n : ℝ) * hellingerSq q₀ q₁ / 25 = -((n : ℝ) * (hellingerSq q₀ q₁ / 25))) ▸
    hmul.trans_eq (by ring)

/-- Radius specialization of `leCamBirgeTest_false_le`: if `h(p, q₀) ≤ r` and
`10 * r ≤ h(q₀, q₁)`, the rejection probability is at most `Real.exp (-4 * n * r ^ 2)`. -/
theorem leCamBirgeTest_false_le_of_radius [Finite α] {p q₀ q₁ : _root_.PMF α} {r : ℝ}
    (hr : 0 ≤ r) (hp : hellingerDist p q₀ ≤ r) (hsep : 10 * r ≤ hellingerDist q₀ q₁) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | leCamBirgeTest q₀ q₁ x = false}).toReal ≤
      Real.exp (-4 * (n : ℝ) * r ^ 2) := by
  obtain ⟨hmul, hexp⟩ := leCamBirgeTest_radius_helper hr hp hsep n
  exact (leCamBirgeTest_false_le hmul n).trans hexp

/-- Radius specialization of `leCamBirgeTest_true_le`: if `h(p, q₁) ≤ r` and
`10 * r ≤ h(q₀, q₁)`, the false-acceptance probability is at most `Real.exp (-4 * n * r ^ 2)`. -/
theorem leCamBirgeTest_true_le_of_radius [Finite α] {p q₀ q₁ : _root_.PMF α} {r : ℝ}
    (hr : 0 ≤ r) (hp : hellingerDist p q₁ ≤ r) (hsep : 10 * r ≤ hellingerDist q₀ q₁) (n : ℕ) :
    ((iid p n).toOuterMeasure {x | leCamBirgeTest q₀ q₁ x = true}).toReal ≤
      Real.exp (-4 * (n : ℝ) * r ^ 2) := by
  obtain ⟨hmul, hexp⟩ := leCamBirgeTest_radius_helper hr hp hsep n
  exact (leCamBirgeTest_true_le hmul n).trans hexp

end HellingerTest

section ScheffeTest

section ScheffeBasic

variable [Fintype α]

/-- The Scheffé witness set `{a | q₁ a < q₀ a}` separating two distributions `q₀` and `q₁`. -/
@[expose] noncomputable def scheffeSet (q₀ q₁ : _root_.PMF α) : Finset α :=
  Finset.univ.filter fun a => (q₁ a).toReal < (q₀ a).toReal

/-- A distribution's Scheffé set against itself is empty. -/
theorem scheffeSet_self (q : _root_.PMF α) : scheffeSet q q = ∅ :=
  Finset.filter_false_of_mem fun _ _ => lt_irrefl _

/-- Scheffé's identity: the probability gap on `scheffeSet q₀ q₁` equals `dist q₀ q₁`. -/
theorem scheffeSet_sub_eq_dist (q₀ q₁ : _root_.PMF α) :
    (q₀.toOuterMeasure (scheffeSet q₀ q₁ : Set α)).toReal -
        (q₁.toOuterMeasure (scheffeSet q₀ q₁ : Set α)).toReal =
      dist q₀ q₁ := by
  simpa only [scheffeSet, coe_filter, mem_univ, true_and] using
    (dist_eq_toOuterMeasure_toReal_sub q₀ q₁).symm

end ScheffeBasic

/-- Empirical mass assigned to `A : Finset α` by a sample tuple `x : Fin n → α`. -/
@[expose] noncomputable def empiricalMass [DecidableEq α] (A : Finset α) {n : ℕ}
    (x : Fin n → α) : ℝ :=
  (∑ j : Fin n, if x j ∈ A then (1 : ℝ) else 0) / n

private theorem empiricalMass_hoeffding_prep [DecidableEq α] (p : _root_.PMF α)
    (A : Finset α) (n : ℕ) :
    ∀ (_ : Fin n) (a : α), a ∈ p.support → (if a ∈ A then (1 : ℝ) else 0) ∈ Set.Icc 0 1 :=
  fun _ a _ => by by_cases ha : a ∈ A <;> simp only [ha, ↓reduceIte, Set.mem_Icc, zero_le_one,
    le_rfl, and_self]

private theorem sum_indicator_mean [Fintype α] [DecidableEq α] (p : _root_.PMF α) (A : Finset α)
    (n : ℕ) :
    ∑ _i : Fin n, ∑ a : α, (p a).toReal * (if a ∈ A then (1 : ℝ) else 0) =
      n * (p.toOuterMeasure (A : Set α)).toReal := by
  classical
  rw [toOuterMeasure_apply_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp only [mul_ite, mul_one, mul_zero, SetLike.mem_coe]

section ScheffeHoeffding

variable [Finite α] [DecidableEq α]

/-- Lower-tail Hoeffding concentration for `empiricalMass A x` with positive sample size `0 < n`.
-/
theorem toOuterMeasure_empiricalMass_le_sub_le (p : _root_.PMF α) (A : Finset α) {n : ℕ}
    (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((iid p n).toOuterMeasure
      {x | empiricalMass A x ≤ (p.toOuterMeasure (A : Set α)).toReal - γ}).toReal ≤
        Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  let := Fintype.ofFinite α
  have h := pi_sum_le_mean_sub_card_mul (fun _ : Fin n => p)
    (fun _ a => if a ∈ A then (1 : ℝ) else 0) (empiricalMass_hoeffding_prep p A n) hγ
  rw [Fintype.card_fin, sum_indicator_mean, ← iid_eq_pi] at h
  rwa [show {x : Fin n → α | empiricalMass A x ≤ (p.toOuterMeasure (A : Set α)).toReal - γ} =
      {x | ∑ j : Fin n, (if x j ∈ A then (1 : ℝ) else 0) ≤
        n * (p.toOuterMeasure (A : Set α)).toReal - n * γ} from Set.ext fun x => by
    simp only [Set.mem_ofPred_eq, empiricalMass, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n),
      mul_comm _ (n : ℝ), mul_sub]]

/-- Upper-tail Hoeffding concentration for `empiricalMass A x` with positive sample size `0 < n`.
-/
theorem toOuterMeasure_add_le_empiricalMass_le (p : _root_.PMF α) (A : Finset α) {n : ℕ}
    (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((iid p n).toOuterMeasure
      {x | (p.toOuterMeasure (A : Set α)).toReal + γ ≤ empiricalMass A x}).toReal ≤
        Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  let := Fintype.ofFinite α
  have h := pi_sum_ge_mean_add_card_mul (fun _ : Fin n => p)
    (fun _ a => if a ∈ A then (1 : ℝ) else 0) (empiricalMass_hoeffding_prep p A n) hγ
  rw [Fintype.card_fin, sum_indicator_mean, ← iid_eq_pi] at h
  rwa [show {x : Fin n → α | (p.toOuterMeasure (A : Set α)).toReal + γ ≤ empiricalMass A x} =
      {x | n * (p.toOuterMeasure (A : Set α)).toReal + n * γ ≤
        ∑ j : Fin n, (if x j ∈ A then (1 : ℝ) else 0)} from Set.ext fun x => by
    simp only [Set.mem_ofPred_eq, empiricalMass, le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n),
      mul_comm _ (n : ℝ), mul_add]]

/-- Two-sided Hoeffding concentration for `empiricalMass A x` with positive sample size `0 < n`:
`P^{\otimes n}(γ ≤ |empiricalMass A x - p(A)|) ≤ 2 * Real.exp (-2 * n * γ ^ 2)`. -/
theorem abs_empiricalMass_sub_ge_le (p : _root_.PMF α) (A : Finset α) {n : ℕ} (hn : 0 < n)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((iid p n).toOuterMeasure
      {x | γ ≤ |empiricalMass A x - (p.toOuterMeasure (A : Set α)).toReal|}).toReal ≤
        2 * Real.exp (-2 * (n : ℝ) * γ ^ 2) :=
  (toOuterMeasure_abs_sub_ge_toReal_le (iid p n) (empiricalMass A)
    (p.toOuterMeasure (A : Set α)).toReal γ).trans <|
    two_mul (Real.exp (-2 * (n : ℝ) * γ ^ 2)) ▸
      add_le_add (toOuterMeasure_add_le_empiricalMass_le p A hn hγ)
        (toOuterMeasure_empiricalMass_le_sub_le p A hn hγ)

end ScheffeHoeffding

section ScheffePairwise

variable [Fintype α] [DecidableEq α]

open Classical in
/-- Pairwise Scheffé TV test between `q₀` and `q₁`: outputs `true` (favoring `q₀`) iff the
empirical frequency of `scheffeSet q₀ q₁` is at least `(q₀(A) + q₁(A)) / 2`. -/
@[expose] noncomputable def scheffeTest (q₀ q₁ : _root_.PMF α) {n : ℕ}
    (x : Fin n → α) : Bool :=
  let A := scheffeSet q₀ q₁
  decide
    (((q₀.toOuterMeasure (A : Set α)).toReal + (q₁.toOuterMeasure (A : Set α)).toReal) / 2 ≤
      empiricalMass A x)

/-- Robust Type-I bound for `scheffeTest` with positive sample size `0 < n`: under any `p` with
`dist p q₀ + γ ≤ dist q₀ q₁ / 2`, the probability of outputting `false` is at most
`Real.exp (-2 * n * γ ^ 2)`. -/
theorem scheffeTest_false_le {p q₀ q₁ : _root_.PMF α} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsep : dist p q₀ + γ ≤ dist q₀ q₁ / 2) {n : ℕ} (hn : 0 < n) :
    ((iid p n).toOuterMeasure {x | scheffeTest q₀ q₁ x = false}).toReal ≤
      Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  refine (toOuterMeasure_toReal_mono _ fun x hx => ?_).trans
    (toOuterMeasure_empiricalMass_le_sub_le p (scheffeSet q₀ q₁) hn hγ)
  simp only [Set.mem_ofPred_eq, scheffeTest, decide_eq_false_iff_not, not_le] at hx
  have hnn := add_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp
    (abs_toOuterMeasure_toReal_sub_le_dist p q₀ (scheffeSet q₀ q₁ : Set α))).1)
    (sub_nonneg.mpr hsep)
  rw [← scheffeSet_sub_eq_dist q₀ q₁] at hnn
  exact hx.le.trans (sub_nonneg.mp (hnn.trans_eq (by ring)))

/-- Robust Type-II bound for `scheffeTest` with positive sample size `0 < n`: under any `p` with
`dist p q₁ + γ ≤ dist q₀ q₁ / 2`, the probability of outputting `true` is at most
`Real.exp (-2 * n * γ ^ 2)`. -/
theorem scheffeTest_true_le {p q₀ q₁ : _root_.PMF α} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsep : dist p q₁ + γ ≤ dist q₀ q₁ / 2) {n : ℕ} (hn : 0 < n) :
    ((iid p n).toOuterMeasure {x | scheffeTest q₀ q₁ x = true}).toReal ≤
      Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  refine (toOuterMeasure_toReal_mono _ fun x hx => ?_).trans
    (toOuterMeasure_add_le_empiricalMass_le p (scheffeSet q₀ q₁) hn hγ)
  simp only [Set.mem_ofPred_eq, scheffeTest, decide_eq_true_eq] at hx
  have hnn := add_nonneg (sub_nonneg.mpr (abs_le.mp
    (abs_toOuterMeasure_toReal_sub_le_dist p q₁ (scheffeSet q₀ q₁ : Set α))).2)
    (sub_nonneg.mpr hsep)
  rw [← scheffeSet_sub_eq_dist q₀ q₁] at hnn
  exact (sub_nonneg.mp (hnn.trans_eq (by ring))).trans hx

end ScheffePairwise

end ScheffeTest

end Cslib.Probability.HypothesisSelection
