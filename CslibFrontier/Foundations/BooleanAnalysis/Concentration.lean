/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity

/-!
# Low-degree spectral concentration

The Fourier weight of a function above degree `t` controls how well the low-degree algorithm
learns it (`UniformLearning.lowDegreeLearner_learns`). Two simple quantities bound that weight
[O'Donnell, Section 3.1][ODonnell2014].

**Total influence.** Since `I[f] = ∑_S |S| f̂(S) ^ 2`
(`BitString.totalInfluence_eq_sum_card_mul_fourierCoeff_sq`), the weight above degree `t` is at
most `I[f] / (t + 1)`
(`BitString.add_one_mul_sum_fourierCoeff_sq_le_totalInfluence`), so a function is
`ε`-concentrated up to degree `I[f] / ε` (`BitString.sum_fourierCoeff_sq_le_of_totalInfluence_le`)
[O'Donnell, Proposition 3.2][ODonnell2014].

**Noise sensitivity.** For a Boolean function read as signs `F` and a noise rate `0 < δ ≤ 1/2`,
`NS_δ[f] = ∑_S (1 - (1 - 2 δ) ^ |S|) / 2 F̂(S) ^ 2` (`BitString.noiseSensitivity_eq_sum`), and
above degree `1 / δ` each factor is at least `(1 - e⁻²) / 2 ≥ 1 / 3`.
Parity on `n + 1` bits at rate `1 / n` approaches this lower bound.

`CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration` bounds the weight on an
arbitrary collection of sets by approximation and by the spectral `1`-norm instead
[O'Donnell, Exercises 3.16 and 3.17][ODonnell2014].

## Main results

* `Cslib.BitString.add_one_mul_sum_fourierCoeff_sq_le_totalInfluence`,
  `Cslib.BitString.sum_fourierCoeff_sq_le_of_totalInfluence_le`: concentration from total
  influence.
* `Cslib.BitString.sum_fourierCoeff_sq_le_sub_noiseStability_div`: concentration of a real
  function from the drop in noise stability.
* `Cslib.BitString.sum_fourierCoeff_sq_le_mul_noiseSensitivity`,
  `Cslib.BitString.le_of_sum_fourierCoeff_sq_le_mul_noiseSensitivity`: sharp concentration
  from noise sensitivity and optimality of the constant.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The weight above degree `t` is at most `I[f] / (t + 1)`**: `t + 1` times the Fourier weight
of `f` on the sets of more than `t` coordinates is at most its total influence. -/
theorem add_one_mul_sum_fourierCoeff_sq_le_totalInfluence (f : (ι → Bool) → ℝ) (t : ℕ) :
    (t + 1) * ∑ S with t < #S, fourierCoeff f S ^ 2 ≤ totalInfluence f := by
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, mul_sum]
  calc ∑ S with t < #S, (t + 1 : ℝ) * fourierCoeff f S ^ 2
      ≤ ∑ S with t < #S, (#S : ℝ) * fourierCoeff f S ^ 2 :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt (mem_filter.1 hS).2) (sq_nonneg _)
    _ ≤ ∑ S, (#S : ℝ) * fourierCoeff f S ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- **Concentration from total influence**: if `I[f] ≤ K ≤ ε (t + 1)`, then the Fourier weight of
`f` above degree `t` is at most `ε`; that is, `f` is `ε`-concentrated up to degree `I[f] / ε`
[O'Donnell, Proposition 3.2][ODonnell2014]. -/
theorem sum_fourierCoeff_sq_le_of_totalInfluence_le {f : (ι → Bool) → ℝ} {K ε : ℝ} {t : ℕ}
    (hK : totalInfluence f ≤ K) (ht : K ≤ ε * (t + 1)) :
    ∑ S with t < #S, fourierCoeff f S ^ 2 ≤ ε := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < t + 1)
  rw [mul_comm _ ε]
  exact (add_one_mul_sum_fourierCoeff_sq_le_totalInfluence f t).trans (hK.trans ht)

/-- The drop in stability from correlation one to `1 - δ` bounds the Fourier tail.
Taking `c = 1` gives [O'Donnell, Exercise 3.3][ODonnell2014] with denominator `1 - 1/e`.
For Boolean functions we will instead take `c = 2` and double the noise parameter. -/
theorem sum_fourierCoeff_sq_le_sub_noiseStability_div {δ c : ℝ} (hδ : δ ≤ 1) (hc : 0 < c)
    {t : ℕ} (ht : c ≤ δ * (t + 1)) (f : (ι → Bool) → ℝ) :
    ∑ S with t < #S, fourierCoeff f S ^ 2 ≤
      ((𝔼 x, f x ^ 2) - noiseStability (1 - δ) f) / (1 - Real.exp (-c)) := by
  have hδ0 : 0 ≤ δ := by cast_nlinarith
  have h0 := sub_nonneg.mpr hδ
  have h1 := sub_le_self (1 : ℝ) hδ0
  rw [le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))),
    expect_sq_eq_sum_fourierCoeff_sq, noiseStability_eq_sum, ← sum_sub_distrib, sum_mul]
  simp_rw [← one_sub_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun S _ _ => mul_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (sq_nonneg _))
  intro S hS
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_left
  apply Real.one_sub_pow_le_exp hδ
  rw [mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.succ_le_of_lt (mem_filter.mp hS).2) hδ0)

/-- **Concentration from noise sensitivity** [O'Donnell, Proposition 3.3][ODonnell2014].
The condition on `t` includes `t = ⌊1 / δ⌋` and also counts degree `1 / δ` if integral
when one takes `t = 1 / δ - 1`. -/
theorem sum_fourierCoeff_sq_le_mul_noiseSensitivity {δ : ℝ} (hδ : δ ≤ 1 / 2) {t : ℕ}
    (ht : 1 ≤ δ * (t + 1)) (f : (ι → Bool) → Bool) :
    ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
      2 / (1 - Real.exp (-2)) * noiseSensitivity δ f := by
  refine (sum_fourierCoeff_sq_le_sub_noiseStability_div (δ := 2 * δ) (c := 2)
    (by linarith) (by norm_num) (by linarith) (fun x => signVal (f x))).trans_eq ?_
  rw [expect_sq_eq_sum_fourierCoeff_sq, sum_fourierCoeff_sq_signVal,
    noiseSensitivity_eq_noiseStability]
  ring

/-- The convenient `3 NS_δ[f]` bound in [O'Donnell, Proposition 3.3][ODonnell2014]. -/
theorem sum_fourierCoeff_sq_le_three_mul_noiseSensitivity {δ : ℝ} (hδ : δ ≤ 1 / 2) {t : ℕ}
    (ht : 1 ≤ δ * (t + 1)) (f : (ι → Bool) → Bool) :
    ∑ S with t < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 3 * noiseSensitivity δ f := by
  have hb := Real.exp_neg_two_le_one_third
  refine (sum_fourierCoeff_sq_le_mul_noiseSensitivity hδ ht f).trans ?_
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
    (noiseSensitivity_mem_Icc (by cast_nlinarith) (by linarith) f).1

open Filter in
/-- **Optimality** [O'Donnell, Exercise 3.2][ODonnell2014]. Even if the bound is required
only at noise rates `1 / n` for functions on `n + 1` bits, its constant cannot be improved.
The parity of all bits has its entire spectrum strictly above degree `n`. -/
theorem le_of_sum_fourierCoeff_sq_le_mul_noiseSensitivity {C : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin (n + 1) → Bool) → Bool,
      ∑ S with n < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
        C * noiseSensitivity (1 / n) f) :
    2 / (1 - Real.exp (-2)) ≤ C := by
  have ha := (Real.tendsto_one_add_div_pow_exp (-2)).mul
    ((tendsto_const_div_atTop_nhds_zero_nat (-2 : ℝ)).const_add 1)
  rw [add_zero, mul_one] at ha
  suffices 1 ≤ C * ((1 - Real.exp (-2)) / 2) by
    rw [div_le_iff₀ (by linarith [Real.exp_neg_two_le_one_third])]
    linarith
  refine ge_of_tendsto (((ha.const_sub 1).div_const 2).const_mul C) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp := h n hn (parityOn univ)
  rw [noiseSensitivity_eq_sum] at hp
  simpa [fourierCoeff_signVal_parityOn, ite_pow, mul_ite, pow_succ, div_eq_mul_inv,
    sub_eq_add_neg] using hp

end Cslib.BitString
