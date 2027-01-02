/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BinomialAtLeast
public import CslibFrontier.Foundations.Quantum.Algebra.AlgState
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.Combinatorics.BinomialTail

/-!
# Binomial success tails for effects

The binomial tail polynomial evaluated at a positive contraction gives an
operator version of the probability of more than `d` successes in `k` trials.
A scalar lower-tail bound on the unit interval gives an operator inequality
by continuous functional calculus.

## Main results

* `Cslib.Quantum.one_sub_binomialTail_le` bounds the failure effect by an affine
  function of the original effect.
* `Cslib.Quantum.AlgState.one_sub_le_re_binomialTail` gives the corresponding
  state bound from Lemma 12.22 of [Ji, Natarajan, Vidick, Wright and Yuen]
  [JNVWY2020LowIndividualDegree].
-/

public section

namespace Cslib.Quantum

open Finset

export Cslib (binomialTail binomialTail_eq_sum_powerset binomialAtLeast
  binomialAtLeast_zero binomialAtLeast_succ commute_binomialAtLeast)

private theorem one_sub_binomialTail_real_le {k d : ℕ} (hk : 0 < k) {θ p : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hsize : 2 * (d : ℝ) ≤ θ * k)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 - binomialTail k d p ≤ (1 - p) / (1 - θ) + Real.exp (-(θ ^ 2 * k) / 2) := by
  have hθ : 0 < 1 - θ := sub_pos.mpr hθ₁
  by_cases hp : p ≤ θ
  · have h : 1 ≤ (1 - p) / (1 - θ) := (le_div_iff₀ hθ).2 (by linarith)
    have htail : 0 ≤ binomialTail k d p := sum_nonneg fun _ _ => by positivity
    linarith [Real.exp_pos (-(θ ^ 2 * k) / 2)]
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hgap : θ * k / 2 ≤ (k : ℝ) * p - d := by
      linarith [mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hp)) hk'.le]
    have hcomplement : 1 - binomialTail k d p =
        ∑ i ∈ (range (k + 1)).filter (fun i : ℕ => k * p - d ≤ k * p - (i : ℝ)),
          (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) := by
      rw [show (range (k + 1)).filter (fun i : ℕ => k * p - d ≤ k * p - (i : ℝ)) =
          (range (k + 1)).filter (· ≤ d) from
        Finset.filter_congr fun _ _ => by simp only [sub_le_sub_iff_left, Nat.cast_le]]
      exact sub_eq_iff_eq_add.mpr (by
        simpa only [binomialTail, not_lt] using (Cslib.sum_choose_mul_pow_eq_one k p).symm.trans
          (sum_filter_not_add_sum_filter (s := range (k + 1)) (fun i => d < i) _).symm)
    rw [hcomplement]
    refine (Cslib.sum_filter_le_mul_sub_choose_mul_pow_le k hk hp₀ hp₁
      (by linarith [show 0 ≤ θ * k / 2 by positivity, hgap])).trans ?_
    have hexp : -2 * ((k : ℝ) * p - d) ^ 2 / k ≤ -(θ ^ 2 * k) / 2 := (div_le_iff₀ hk').2 (by
      linarith [pow_le_pow_left₀ (by positivity : 0 ≤ θ * k / 2) hgap 2,
        show -(θ ^ 2 * k) / 2 * k = -2 * (θ * k / 2) ^ 2 by ring])
    exact (Real.exp_le_exp.mpr hexp).trans
      (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hp₁) hθ.le))

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private theorem cfc_binomialTail (k d : ℕ) (X : A) (hX : IsSelfAdjoint X) :
    cfc (binomialTail k d : ℝ → ℝ) X = binomialTail k d X := by
  let q := binomialTail k d (Polynomial.X : Polynomial ℝ)
  have heval : q.eval = binomialTail k d := funext fun p => by
    simp [q, binomialTail, Polynomial.eval_finsetSum]
  rw [← heval, cfc_polynomial q X hX]
  simp [q, binomialTail]

/-- A binomial tail of a positive contraction is again a positive contraction. -/
theorem binomialTail_mem_Icc (k d : ℕ) {X : A} (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) :
    binomialTail k d X ∈ Set.Icc (0 : A) 1 := by
  have hX := hX₀.isSelfAdjoint
  have hf : ContinuousOn (binomialTail k d : ℝ → ℝ) (spectrum ℝ X) := by
    unfold binomialTail
    fun_prop
  have hs₁ : ∀ p ∈ spectrum ℝ X, p ≤ 1 :=
    (le_algebraMap_iff_spectrum_le hX).mp (by simpa using hX₁)
  rw [← cfc_binomialTail k d X hX]
  refine ⟨(cfc_nonneg_iff _ X hf hX).2 fun p hp =>
      have := spectrum_nonneg_of_nonneg hX₀ hp
      have := sub_nonneg.mpr (hs₁ p hp)
      sum_nonneg fun _ _ => by positivity,
    cfc_const_one ℝ X hX ▸ cfc_mono (fun p hp => by
      have := spectrum_nonneg_of_nonneg hX₀ hp
      have := sub_nonneg.mpr (hs₁ p hp)
      rw [← Cslib.sum_choose_mul_pow_eq_one k p]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      hf continuousOn_const⟩

theorem binomialAtLeast_mem_Icc (k r : ℕ) {X : A} (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) :
    binomialAtLeast k r X ∈ Set.Icc (0 : A) 1 := by
  unfold binomialAtLeast
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact binomialTail_mem_Icc _ _ hX₀ hX₁

/-- If the success effect is a positive contraction, the failure effect of the binomial
tail is bounded by an affine function of the original failure effect. -/
theorem one_sub_binomialTail_le {k d : ℕ} (hk : 0 < k) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hsize : 2 * (d : ℝ) ≤ θ * k)
    {X : A} (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) :
    1 - binomialTail k d X ≤
      (1 - θ)⁻¹ • (1 - X) + algebraMap ℝ A (Real.exp (-(θ ^ 2 * k) / 2)) := by
  have hX := hX₀.isSelfAdjoint
  have hs₁ : ∀ p ∈ spectrum ℝ X, p ≤ 1 :=
    (le_algebraMap_iff_spectrum_le hX).mp (by simpa using hX₁)
  have hf : ContinuousOn (binomialTail k d : ℝ → ℝ) (spectrum ℝ X) := by
    unfold binomialTail
    fun_prop
  have h := cfc_mono (a := X)
    (f := fun p : ℝ => 1 - binomialTail k d p)
    (g := fun p => (1 - θ)⁻¹ * (1 - p) + Real.exp (-(θ ^ 2 * k) / 2))
    (fun p hp => by
      rw [← div_eq_inv_mul]
      exact one_sub_binomialTail_real_le hk hθ₀ hθ₁ hsize (spectrum_nonneg_of_nonneg hX₀ hp)
        (hs₁ p hp))
    (continuousOn_const.sub hf) (by fun_prop)
  rwa [cfc_sub (fun _ : ℝ => 1) (binomialTail k d) X continuousOn_const hf,
    cfc_const_one ℝ X hX, cfc_binomialTail k d X hX,
    cfc_add_const (Real.exp (-(θ ^ 2 * k) / 2)) (fun p : ℝ => (1 - θ)⁻¹ * (1 - p)) X
      (by fun_prop) hX,
    cfc_const_mul (1 - θ)⁻¹ (fun p : ℝ => 1 - p) X (by fun_prop),
    cfc_sub (fun _ : ℝ => 1) (fun p => p) X, cfc_const_one ℝ X hX, cfc_id' ℝ X hX] at h

/-- Binomial-tail amplification in any algebraic state. The number of trials must
put the threshold at most halfway below the mean at parameter `θ`. -/
theorem AlgState.one_sub_le_re_binomialTail (φ : AlgState A) {k d : ℕ} (hk : 0 < k)
    {θ κ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hsize : 2 * (d : ℝ) ≤ θ * k)
    {X : A} (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) (hstate : 1 - κ ≤ (φ X).re) :
    1 - κ / (1 - θ) - Real.exp (-(θ ^ 2 * k) / 2) ≤ (φ (binomialTail k d X)).re := by
  have h := φ.re_apply_mono (one_sub_binomialTail_le hk hθ₀ hθ₁ hsize hX₀ hX₁)
  rw [map_sub, φ.map_one, Complex.sub_re, Complex.one_re, map_add, Complex.add_re,
    IsScalarTower.algebraMap_apply ℝ ℂ A, φ.apply_algebraMap, Complex.coe_algebraMap,
    Complex.ofReal_re, ← IsScalarTower.algebraMap_smul ℂ, map_smul, Complex.coe_algebraMap,
    smul_eq_mul, Complex.re_ofReal_mul, map_sub, φ.map_one, Complex.sub_re, Complex.one_re] at h
  have hmul := mul_le_mul_of_nonneg_left (show 1 - (φ X).re ≤ κ by linarith)
    (inv_nonneg.mpr (sub_nonneg.mpr hθ₁.le))
  simp only [← div_eq_inv_mul] at hmul h
  linarith

end CStar

end Cslib.Quantum
