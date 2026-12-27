/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.BazziRazborovDNF
import CslibFrontier.Computability.DecisionTree.RestrictionSpectrum
import CslibFrontier.Computability.DecisionTree.ProductSwitching
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration

/-!
# Low-degree spectral norm and sparse concentration of a DNF

At free probability `1/(20w)`, Håstad's switching lemma bounds the probability
of decision tree complexity at least `s` by `4^(-s)`. Summing the tails controls
the exponential moment needed for [O'Donnell, Theorem 4.24][ODonnell2014].

## Main results

* `Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_le_of_width` bounds the spectral norm through
  degree `k` by `(3/2) (20 w)^k` for positive width bounds `w`.
* `Cslib.Logic.PL.DNF.exists_card_le_sum_fourierCoeff_sq_le_of_width` gives sparse concentration.

Every width-zero DNF is constant, so the absolute value of its constant coefficient is one.
At positive degrees the printed bound would give zero.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.4, pp. 100–102.
-/

public section

namespace Cslib.Logic.PL.DNF

open Cslib.BitString Cslib.DecisionTree Finset

variable {n w : ℕ} {p : ℝ} {F : DNF (Fin n)}

private theorem exp_tail_le (X : PartialAssignment (Fin n) → ℕ)
    (h : ∀ s : ℕ, rpProb p {ρ | s + 1 ≤ X ρ} ≤ 1 / 4 * (1 / 4) ^ s) (k : ℕ) :
    ∑ ρ, rpWeight p ρ * 2 ^ min (X ρ) k ≤ 1 + 1 / 2 * (1 - (1 / 2) ^ k) := by
  induction k with
  | zero => simp [sum_rpWeight]
  | succ k ih =>
    have step (ρ : PartialAssignment (Fin n)) :
        rpWeight p ρ * 2 ^ min (X ρ) (k + 1) =
          rpWeight p ρ * 2 ^ min (X ρ) k +
            2 ^ k * (if k + 1 ≤ X ρ then rpWeight p ρ else 0) := by
      split_ifs with hk
      · rw [min_eq_right hk, min_eq_right (by omega : k ≤ X ρ), pow_succ]
        ring
      · rw [min_eq_left (by omega : X ρ ≤ k + 1), min_eq_left (by omega : X ρ ≤ k)]
        ring
    simp_rw [step]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left (h k) (by positivity))).trans ?_
    rw [mul_left_comm ((2 : ℝ) ^ k), ← mul_pow, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      pow_succ]
    exact le_of_eq (by ring)

/-- **Theorem 4.24** [O'Donnell][ODonnell2014]. For every positive upper bound `w`
on the lengths of the terms, the sum of absolute Fourier coefficients through
degree `k` is at most `(3/2) (20 w)^k`. Summing increments of the exponential
moment improves the printed factor `2` to `3/2`. -/
theorem sum_abs_fourierCoeff_le_of_width (hw : ∀ t ∈ F, t.length ≤ w) (hw' : 0 < w) (k : ℕ) :
    ∑ S : Finset (Fin n) with #S ≤ k, |fourierCoeff (fun x => signVal (F.eval x)) S| ≤
      3 / 2 * (20 * (w : ℝ)) ^ k := by
  let p := 1 / (20 * (w : ℝ))
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw'
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_iff₀ (by positivity : 0 < 20 * (w : ℝ))).mpr (by linarith)
  have hr : 5 * p * w = 1 / 4 := by
    unfold p
    field_simp
    ring
  let X := fun ρ : PartialAssignment (Fin n) => complexity (fun x => F.eval (ρ.fill x))
  have hX (s : ℕ) : rpProb p {ρ | s + 1 ≤ X ρ} ≤ 1 / 4 * (1 / 4) ^ s := by
    simpa only [hr, pow_succ', X] using rpProb_complexity_ge_le hw hp.le hp'.le (s + 1)
  have hm (ρ) : min (X ρ) n = X ρ :=
    min_eq_left ((complexity_le_card _).trans_eq (Fintype.card_fin n))
  have h := exp_tail_le X hX n
  simp_rw [hm] at h
  let g := fun x => signVal (F.eval x)
  have hnorm : ∑ S, p ^ #S * |fourierCoeff g S| ≤ 3 / 2 := by
    refine (sum_pow_mul_abs_fourierCoeff_le hp.le hp'.le (fun x => F.eval x)).trans (h.trans ?_)
    linarith [show 0 ≤ ((1 : ℝ) / 2) ^ n by positivity]
  rw [show 3 / 2 * (20 * (w : ℝ)) ^ k = 3 / 2 / p ^ k by
    unfold p
    rw [one_div (20 * (w : ℝ)), inv_pow, div_inv_eq_mul]]
  refine (le_div_iff₀' (pow_pos hp k)).mpr ?_
  rw [mul_sum]
  exact (sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le hp'.le (mem_filter.mp hS).2) (abs_nonneg _)).trans
      ((sum_le_univ_sum_of_nonneg fun S =>
        mul_nonneg (pow_nonneg hp.le _) (abs_nonneg _)).trans hnorm)

/-- Theorem 4.24 fails at width zero and every positive degree, for both constant values.
The empty DNF on one bit witnesses the failure of the printed bound at degree one. -/
theorem empty_dnf_low_degree_sum_gt :
    2 * (20 * (0 : ℝ)) ^ 1 <
      ∑ S : Finset (Fin 1) with #S ≤ 1,
        |fourierCoeff (fun x => signVal (eval x ([] : DNF (Fin 1)))) S| := by
  simp [fourierCoeff_const, abs_ite]

/-- **Theorem 4.25** [O'Donnell][ODonnell2014]. At width `w ≥ 2` and error
`0 < ε ≤ 1/2`, the explicit cardinality bound is `w ^ O(w log(1/ε))`.
We give half the error to the degree tail and half to the discarded small
coefficients of the low-degree part. -/
theorem exists_card_le_sum_fourierCoeff_sq_le_of_width (hw : ∀ t ∈ F, t.length ≤ w)
    {ε : ℝ} (hε : 0 < ε) :
    let k := 68 * w * max 4 (Nat.clog 2 ⌈2 / (ε / 2)⌉₊) - 1
    ∃ T : Finset (Finset (Fin n)), (#T : ℝ) ≤ (3 / 2 * (20 * (w : ℝ)) ^ k) ^ 2 / (ε / 2) ∧
      ∑ S ∈ Tᶜ, fourierCoeff (fun x => signVal (F.eval x)) S ^ 2 ≤ ε := by
  intro k
  let f := fun x => signVal (F.eval x)
  have he := half_pos hε
  have ht : ∑ S with k < #S, fourierCoeff f S ^ 2 ≤ ε / 2 :=
    Circuits.Boolean.Unbounded.sum_fourierCoeff_sq_dnf_le_of_error F hw he
  obtain ⟨T, hcard, hsmall⟩ := exists_card_le_sum_fourierCoeff_sq_le (lowDegreePart k f) he
  refine ⟨T, hcard.trans (div_le_div_of_nonneg_right ?_ he.le), ?_⟩
  · apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) _ 2
    simp only [fourierCoeff_lowDegreePart, apply_ite abs, abs_zero, ← sum_filter]
    by_cases hw' : 0 < w
    · exact sum_abs_fourierCoeff_le_of_width hw hw' k
    · have hz : w = 0 := by omega
      have hk : k = 0 := by simp [k, hz]
      simpa only [hk, pow_zero] using
        sum_abs_fourierCoeff_le_of_width (F := F) (w := 1)
          (fun t ht => (hw t ht).trans (by omega)) (by decide) 0
  · rw [sum_filter] at ht
    calc
      _ ≤ ∑ S ∈ Tᶜ, (fourierCoeff (lowDegreePart k f) S ^ 2 +
          if k < #S then fourierCoeff f S ^ 2 else 0) := by
        apply sum_le_sum
        intro S _
        rw [fourierCoeff_lowDegreePart]
        by_cases hS : #S ≤ k <;> simp [hS, f, ← not_le]
      _ ≤ ε / 2 + ε / 2 := by
        rw [sum_add_distrib]
        exact add_le_add hsmall ((sum_le_univ_sum_of_nonneg fun S =>
          ite_nonneg (sq_nonneg _) le_rfl).trans ht)
      _ = ε := add_halves ε

end Cslib.Logic.PL.DNF
