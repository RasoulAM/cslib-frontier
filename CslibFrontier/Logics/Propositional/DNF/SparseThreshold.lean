/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Probability.BitString.SparseApproximation
import Mathlib.Tactic.Linarith

/-!
# Sparse polynomial threshold representations of DNFs

A DNF with `s` terms is the sign of one minus twice the number of satisfied terms.
The Fourier one-norm of this real function is at most `2s + 1`. Applying uniform
approximation once to the whole function gives sparsity quadratic in the number
of terms.

## Main results

* `exists_isPTFOn_dnf_card_le` gives a strict polynomial threshold representation
  on at most `4n(2s + 1)²` characters when `n ≥ 1`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Exercise 5.13, p. 135][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Logic.PL

variable {n : ℕ}

/-- A conjunction of literals is the indicator of an affine system of singleton
parity constraints. Its Fourier one-norm is at most one, even for inconsistent terms. -/
private theorem sum_abs_fourierCoeff_bitVal_term_le_one (t : Term (Fin n)) :
    ∑ S, |fourierCoeff (fun x => bitVal ℝ (t.eval x)) S| ≤ 1 := by
  let A (i : Fin t.length) : Finset (Fin n) := {t[i].1}
  let b (i : Fin t.length) := t[i].2
  have he (x : Fin n → Bool) : t.eval x = inAffineSubspace A b x := by
    rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, inAffineSubspace_eq_true_iff]
    simp only [A, b, parityOn_singleton]
    refine ⟨fun h i => h _ (List.getElem_mem i.isLt), ?_⟩
    intro h l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact h ⟨i, hi⟩
  simp_rw [he]
  exact sum_abs_fourierCoeff_inAffineSubspace_le_one A b

private theorem dnf_margin (φ : DNF (Fin n)) (x : Fin n → Bool) :
    1 ≤ signVal (φ.eval x) *
      (1 - ∑ i : Fin φ.length, 2 * bitVal ℝ (φ[i].eval x)) := by
  cases he : φ.eval x with
  | false =>
    have hf (i : Fin φ.length) : φ[i].eval x = false :=
      Bool.eq_false_iff.mpr fun hi => Bool.false_ne_true
        (he.symm.trans ((DNF.eval_eq_true_iff x φ).mpr ⟨_, List.getElem_mem i.isLt, hi⟩))
    simp only [hf, bitVal_false, mul_zero, sum_const_zero, sub_zero, signVal_false, mul_one,
      le_refl]
  | true =>
    obtain ⟨t, ht, hx⟩ := (DNF.eval_eq_true_iff x φ).mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have h := single_le_sum (f := fun i : Fin φ.length => 2 * bitVal ℝ (φ[i].eval x))
      (fun i _ => by cases φ[i].eval x <;> simp) (mem_univ ⟨j, hj⟩)
    simp only [Fin.getElem_fin, hx, bitVal_true, mul_one] at h
    simp only [signVal_true, Fin.getElem_fin]
    linarith

private theorem dnf_norm_le (φ : DNF (Fin n)) :
    ∑ S, |fourierCoeff (fun x => 1 - ∑ i : Fin φ.length, 2 * bitVal ℝ (φ[i].eval x)) S| ≤
      2 * φ.length + 1 := by
  let g (i : Fin φ.length) (x : Fin n → Bool) := bitVal ℝ (φ[i].eval x)
  have hg := sum_abs_fourierCoeff_sum_mul_le (fun _ => 2) g
  have hsum : ∑ i, |(2 : ℝ)| * ∑ S, |fourierCoeff (g i) S| ≤ 2 * φ.length := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_abs_fourierCoeff_bitVal_term_le_one φ[i]) (abs_nonneg (2 : ℝ))).trans ?_
    simp [mul_comm]
  simp_rw [fourierCoeff_sub]
  refine (sum_le_sum fun S _ => abs_sub _ _).trans ?_
  rw [sum_add_distrib]
  have hc : ∑ S, |fourierCoeff (fun _ : Fin n → Bool => 1) S| = 1 := by
    simp [fourierCoeff_const, apply_ite abs]
  rw [hc, add_comm]
  exact add_le_add_left (hg.trans hsum) _

/-- **Sparse PTFs for DNFs** [O'Donnell, Exercise 5.13][ODonnell2014].
On `n ≥ 1` variables, an `s`-term DNF has a strict PTF supported on at most
`4n(2s + 1)²` characters. For `s ≥ 1` this is at most `36ns²`. -/
theorem exists_isPTFOn_dnf_card_le (hn : 0 < n) (φ : DNF (Fin n)) :
    ∃ T : Finset (Finset (Fin n)), #T ≤ 4 * n * (2 * φ.length + 1) ^ 2 ∧
      IsPTFOn T (fun x => φ.eval x) := by
  let g := fun x => 1 - ∑ i : Fin φ.length, 2 * bitVal ℝ (φ[i].eval x)
  have hmargin (x) : 1 ≤ signVal (φ.eval x) * g x := dnf_margin φ x
  have hs : 4 * n * (∑ S, |fourierCoeff g S|) ^ 2 / 1 ^ 2 ≤
      ((4 * n * (2 * φ.length + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [one_pow, div_one]
    gcongr
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · exact dnf_norm_le φ
  obtain ⟨q, hq, ha⟩ := exists_sparse_approx_of_sum_abs_fourierCoeff hn one_pos hs
  refine ⟨_, hq, q, fun S hS => ?_, fun x => ?_⟩
  · exact by_contra fun h => hS (mem_filter.mpr ⟨mem_univ _, h⟩)
  · have h := hmargin x
    have he := abs_lt.mp (ha x)
    cases hx : φ.eval x <;> simp only [hx, signVal_false, signVal_true] at h ⊢ <;> linarith

end Cslib.BitString
