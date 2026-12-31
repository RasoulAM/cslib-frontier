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
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average influence, tail-weight noise sensitivity bounds, and composition

This file proves two groups of noise-sensitivity inequalities on the Boolean cube
[O'Donnell, Exercises 2.43 and 2.44][ODonnell2014]:

* **Average influence and first-`k` tail-weight average** (Exercise 2.43):
  - The *average influence* `ℰ[f] = I[f] / n` (`BitString.averageInfluence`) of a Boolean function
    equals the probability that flipping a uniformly random coordinate changes `f(x)`
    (`BitString.averageInfluence_signVal_eq_expect`,
    `BitString.averageInfluence_signVal_eq_expect_prod`).
  - The *average of the first `k` tail weights*
    `A_k[f] = (1 / k) ∑_{j = 1}^k W^{≥j}[f]` (`BitString.avgTailWeight`) has spectral expansion
    `∑_S (min |S| k / k) f̂(S)²` (`BitString.avgTailWeight_eq_sum`), specializing to `ℰ[f]` at
    `k = n` (`BitString.avgTailWeight_card`).
  - For every Boolean function `f`, `NS_{1/k}[f] ≤ A_k[f]` for all `k : ℕ`
    (`BitString.noiseSensitivity_le_avgTailWeight`), and for `k ≥ 2`,
    `(1 - e⁻²) / 2 · A_k[f] ≤ NS_{1/k}[f]` (`BitString.mul_avgTailWeight_le_noiseSensitivity`).
  - Specializing to `k = n` (and handling `n ≤ 1` directly) yields
    `(1 - e⁻²) / 2 · ℰ[f] ≤ NS_{1/n}[f] ≤ ℰ[f]` for every finite coordinate type
    (`BitString.mul_averageInfluence_le_noiseSensitivity`,
    `BitString.noiseSensitivity_le_averageInfluence`). The probabilistic readings (`Pr_{x,i}`,
    `NS_{1/n}`, `NS_{1/k}`) apply when `ι` is nonempty and `k ≥ 1`; the `IsEmpty ι` and `k = 0`
    boundary cases hold algebraically via Lean's `x / 0 = 0` convention.
* **Subadditivity under composition** (Exercise 2.44): for `0 ≤ δ ≤ 1` and any outer Boolean
  function `g : (κ → Bool) → Bool` composed with `f : κ → (ι → Bool) → Bool`,
  `NS_δ[fun x => g (fun j => f j x)] ≤ ∑ j, NS_δ[f j]` (`BitString.noiseSensitivity_comp_le_sum`),
  so if `NS_δ[f j] ≤ ε j` then `NS_δ[g ∘ f] ≤ ∑ j, ε j`.

## Main definitions

* `Cslib.BitString.averageInfluence`: average influence `ℰ[f] = I[f] / |ι|`.
* `Cslib.BitString.avgTailWeight`: average of the first `k` tail weights `A_k[f]`.

## Main results

* `Cslib.BitString.averageInfluence_signVal_eq_expect`,
  `Cslib.BitString.averageInfluence_signVal_eq_expect_prod`: probabilistic characterization of
  average influence [O'Donnell, Exercise 2.43(a)][ODonnell2014].
* `Cslib.BitString.avgTailWeight_eq_sum`, `Cslib.BitString.avgTailWeight_card`: spectral formula
  for `A_k[f]` and specialization `A_n[f] = ℰ[f]`.
* `Cslib.BitString.mul_avgTailWeight_le_noiseSensitivity`,
  `Cslib.BitString.noiseSensitivity_le_avgTailWeight`: two-sided comparison of `NS_{1/k}[f]` with
  `A_k[f]` [O'Donnell, Exercise 2.43(b)][ODonnell2014].
* `Cslib.BitString.mul_averageInfluence_le_noiseSensitivity`,
  `Cslib.BitString.noiseSensitivity_le_averageInfluence`: two-sided comparison of `NS_{1/n}[f]`
  with `ℰ[f]` [O'Donnell, Exercise 2.43(a)][ODonnell2014].
* `Cslib.BitString.noiseSensitivity_comp_le_sum`: subadditivity of noise sensitivity under
  composition [O'Donnell, Exercise 2.44][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Average influence and tail-weight bounds (Exercise 2.43) -/

/-- The **average influence** `ℰ[f] = I[f] / |ι|` of a real function on the cube
[O'Donnell, Exercise 2.43(a)][ODonnell2014]. -/
noncomputable def averageInfluence (f : (ι → Bool) → ℝ) : ℝ :=
  totalInfluence f / Fintype.card ι

/-- Defining formula for `averageInfluence`. -/
theorem averageInfluence_apply (f : (ι → Bool) → ℝ) :
    averageInfluence f = totalInfluence f / Fintype.card ι := by
  rfl

/-- **Exercise 2.43(a) (probabilistic form)**: for a Boolean function `f`, the average influence
equals `𝔼_{i, x}[1_{f(x) ≠ f(x^{⊕i})}]` [O'Donnell, Exercise 2.43(a)][ODonnell2014]. -/
theorem averageInfluence_signVal_eq_expect (f : (ι → Bool) → Bool) :
    averageInfluence (fun x => signVal (f x)) =
      𝔼 i : ι, 𝔼 x, if f x ≠ f (update x i (!x i)) then (1 : ℝ) else 0 := by
  rw [averageInfluence, totalInfluence, Fintype.expect_eq_sum_div_card]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [influence_signVal]
  refine expect_congr rfl fun x _ => ?_
  by_cases h : f x = f (update x i (!x i))
  · simp [h]
  · simp [h, Ne.symm h]

/-- Joint-pair form of `averageInfluence_signVal_eq_expect`:
`ℰ[f] = Pr_{(x, i) ∼ ({−1, 1}ⁿ × [n])}[f(x) ≠ f(x^{⊕i})]`
[O'Donnell, Exercise 2.43(a)][ODonnell2014]. -/
theorem averageInfluence_signVal_eq_expect_prod (f : (ι → Bool) → Bool) :
    averageInfluence (fun x => signVal (f x)) =
      𝔼 p : (ι → Bool) × ι, if f p.1 ≠ f (update p.1 p.2 (!p.1 p.2)) then (1 : ℝ) else 0 := by
  rw [averageInfluence_signVal_eq_expect, Fintype.expect_prod_type, expect_comm]

/-- The **average of the first `k` tail weights**,
`A_k[f] = (1 / k) ∑_{j = 1}^k W^{≥j}[f]` [O'Donnell, Exercise 2.43(b)][ODonnell2014]. -/
noncomputable def avgTailWeight (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  (∑ j ∈ Icc 1 k, ∑ S with j ≤ #S, fourierCoeff f S ^ 2) / k

/-- Defining formula for `avgTailWeight`. -/
theorem avgTailWeight_apply (k : ℕ) (f : (ι → Bool) → ℝ) :
    avgTailWeight k f = (∑ j ∈ Icc 1 k, ∑ S with j ≤ #S, fourierCoeff f S ^ 2) / k := by
  rfl

/-- Spectral formula for the average of the first `k` tail weights:
`A_k[f] = ∑_S (min |S| k / k) f̂(S)²`. -/
theorem avgTailWeight_eq_sum (k : ℕ) (f : (ι → Bool) → ℝ) :
    avgTailWeight k f = ∑ S, (min #S k : ℝ) / k * fourierCoeff f S ^ 2 := by
  rw [avgTailWeight]
  have hswap :
      (∑ j ∈ Icc 1 k, ∑ S with j ≤ #S, fourierCoeff f S ^ 2) =
        ∑ S : Finset ι, (#{j ∈ Icc 1 k | j ≤ #S} : ℝ) * fourierCoeff f S ^ 2 := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hswap, sum_div]
  refine sum_congr rfl fun S _ => ?_
  have hfilt : {j ∈ Icc 1 k | j ≤ #S} = Icc 1 (min #S k) := by
    ext j
    simp only [mem_filter, mem_Icc, le_min_iff]
    omega
  rw [hfilt, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_min, mul_div_right_comm]

/-- At `k = |ι|`, the average of the first `|ι|` tail weights equals the average influence:
`A_n[f] = ℰ[f]`. -/
theorem avgTailWeight_card (f : (ι → Bool) → ℝ) :
    avgTailWeight (Fintype.card ι) f = averageInfluence f := by
  rw [avgTailWeight_eq_sum, averageInfluence, totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    sum_div]
  refine sum_congr rfl fun S _ => ?_
  have hle : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  rw [min_eq_left hle, div_mul_eq_mul_div]

private theorem one_sub_exp_neg_two_mul_le (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (1 - Real.exp (-2)) * (min m k : ℝ) / k ≤ 1 - (1 - 2 / (k : ℝ)) ^ m := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set r : ℕ := min m k
  set t : ℝ := (r : ℝ) / k
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hkpos]
    exact_mod_cast Nat.min_le_right m k
  have hbase0 : 0 ≤ 1 - 2 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]
    exact hk2
  have hbase1 : 1 - 2 / (k : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hpow : (1 - 2 / (k : ℝ)) ^ m ≤ (1 - 2 / (k : ℝ)) ^ r :=
    pow_le_pow_of_le_one hbase0 hbase1 (Nat.min_le_left m k)
  have hexp : (1 - 2 / (k : ℝ)) ^ r ≤ Real.exp (-(2 * t)) :=
    Real.one_sub_pow_le_exp (by rw [div_le_one hkpos]; exact hk2) (by simp only [t]; ring_nf; rfl)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 : ℝ))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlin : Real.exp (-(2 * t)) ≤ 1 - (1 - Real.exp (-2)) * t := by
    rw [show -(2 * t) = t * -2 by ring]
    linarith
  have hr : (r : ℝ) = min (m : ℝ) k := by exact_mod_cast rfl
  have hgoal : (1 - Real.exp (-2)) * (min (m : ℝ) k) / k = (1 - Real.exp (-2)) * t := by
    simp only [t, ← hr]
    ring
  rw [hgoal]
  linarith [hpow.trans (hexp.trans hlin)]

/-- **Exercise 2.43(b) (lower bound)**: for `k ≥ 2` and every Boolean function `f`,
`(1 - e⁻²) / 2 · A_k[f] ≤ NS_{1/k}[f]` [O'Donnell, Exercise 2.43(b)][ODonnell2014]. -/
theorem mul_avgTailWeight_le_noiseSensitivity {k : ℕ} (hk : 2 ≤ k) (f : (ι → Bool) → Bool) :
    (1 - Real.exp (-2)) / 2 * avgTailWeight k (fun x => signVal (f x)) ≤
      noiseSensitivity (1 / k) f := by
  rw [avgTailWeight_eq_sum, noiseSensitivity_eq_sum, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hscalar := one_sub_exp_neg_two_mul_le #S hk
  have hcoeff :
      (1 - Real.exp (-2)) / 2 * ((min #S k : ℝ) / k) ≤ (1 - (1 - 2 * (1 / (k : ℝ))) ^ #S) / 2 := by
    rw [show 2 * (1 / (k : ℝ)) = 2 / k by ring,
      show (1 - Real.exp (-2)) / 2 * ((min (#S : ℝ) k) / k) =
        ((1 - Real.exp (-2)) * min (#S : ℝ) k / k) / 2 by ring]
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- **Exercise 2.43(b) (upper bound)**: for every `k : ℕ` and every Boolean function `f`,
`NS_{1/k}[f] ≤ A_k[f]` [O'Donnell, Exercise 2.43(b)][ODonnell2014]. -/
theorem noiseSensitivity_le_avgTailWeight (k : ℕ) (f : (ι → Bool) → Bool) :
    noiseSensitivity (1 / k) f ≤ avgTailWeight k (fun x => signVal (f x)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [avgTailWeight]
  rw [noiseSensitivity_eq_sum, avgTailWeight_eq_sum]
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hkpos : (0 : ℝ) < k := by positivity
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, div_one, mul_one, show (1 : ℝ) - 2 = -1 by norm_num]
    rcases Nat.eq_zero_or_pos #S with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ #S := by exact_mod_cast hpos
      have hneg : (-1 : ℝ) ≤ (-1 : ℝ) ^ #S := by
        rcases Nat.even_or_odd #S with he | ho
        · rw [he.neg_one_pow]; norm_num
        · rw [ho.neg_one_pow]
      rw [min_eq_right h1]
      linarith
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hbase0 : 0 ≤ 1 - 2 * (1 / (k : ℝ)) := by
      rw [show 2 * (1 / (k : ℝ)) = 2 / k by ring, sub_nonneg, div_le_one hkpos]
      exact hk2
    rcases le_or_gt (#S : ℝ) k with hle | hgt
    · rw [min_eq_left hle]
      have hbern := one_add_mul_sub_le_pow (show -1 ≤ 1 - 2 * (1 / (k : ℝ)) by linarith) #S
      have hring : (#S : ℝ) * (1 - 2 * (1 / (k : ℝ)) - 1) = -2 * ((#S : ℝ) / k) := by ring
      linarith
    · rw [min_eq_right hgt.le, div_self hkpos.ne']
      have hpow0 : 0 ≤ (1 - 2 * (1 / (k : ℝ))) ^ #S := pow_nonneg hbase0 _
      linarith

/-- **Exercise 2.43(a) (lower bound)**: for every finite coordinate type `ι` and every Boolean
function `f`, `(1 - e⁻²) / 2 · ℰ[f] ≤ NS_{1/n}[f]` [O'Donnell, Exercise 2.43(a)][ODonnell2014]. -/
theorem mul_averageInfluence_le_noiseSensitivity (f : (ι → Bool) → Bool) :
    (1 - Real.exp (-2)) / 2 * averageInfluence (fun x => signVal (f x)) ≤
      noiseSensitivity (1 / Fintype.card ι) f := by
  by_cases h2 : 2 ≤ Fintype.card ι
  · rw [← avgTailWeight_card]
    exact mul_avgTailWeight_le_noiseSensitivity h2 f
  · have hlt : Fintype.card ι = 0 ∨ Fintype.card ι = 1 := by omega
    rcases hlt with h0 | h1
    · simp [averageInfluence, h0]
    · rw [averageInfluence, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, noiseSensitivity_eq_sum,
        h1, Nat.cast_one, div_one, div_one, mul_sum]
      refine sum_le_sum fun S _ => ?_
      have hSle : #S ≤ 1 := h1 ▸ card_le_univ S
      have hcases : #S = 0 ∨ #S = 1 := by omega
      rcases hcases with hS0 | hS1
      · simp [hS0]
      · simp only [hS1, Nat.cast_one, one_mul, pow_one]
        have hexp : 0 < Real.exp (-2) := Real.exp_pos (-2)
        have hcoef : (1 - Real.exp (-2)) / 2 ≤ (1 - (1 - 2 * 1)) / 2 := by linarith
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef
          (sq_nonneg (fourierCoeff (fun x => signVal (f x)) S))

/-- **Exercise 2.43(a) (upper bound)**: for every finite coordinate type `ι` and every Boolean
function `f`, `NS_{1/n}[f] ≤ ℰ[f]` [O'Donnell, Exercise 2.43(a)][ODonnell2014]. -/
theorem noiseSensitivity_le_averageInfluence (f : (ι → Bool) → Bool) :
    noiseSensitivity (1 / Fintype.card ι) f ≤ averageInfluence (fun x => signVal (f x)) := by
  rw [← avgTailWeight_card]
  exact noiseSensitivity_le_avgTailWeight (Fintype.card ι) f

/-! ### Subadditivity under composition (Exercise 2.44) -/

/-- **Exercise 2.44 (subadditivity of noise sensitivity under composition)**: for `0 ≤ δ ≤ 1`,
`NS_δ[g(f₁, …, fₛ)] ≤ ∑_j NS_δ[f_j]` [O'Donnell, Exercise 2.44][ODonnell2014]. In particular,
if `NS_δ[f_j] ≤ ε_j` for each `j`, then `NS_δ[g(f₁, …, fₛ)] ≤ ∑_j ε_j`. -/
theorem noiseSensitivity_comp_le_sum {κ : Type*} [Fintype κ] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (g : (κ → Bool) → Bool) (f : κ → (ι → Bool) → Bool) :
    noiseSensitivity δ (fun x => g fun j => f j x) ≤ ∑ j, noiseSensitivity δ (f j) := by
  simp only [noiseSensitivity]
  rw [← expect_sum_comm]
  refine expect_le_expect fun x _ => ?_
  rw [← bernoulliAverage_sum]
  refine bernoulliAverage_mono hδ0 hδ1 fun P => ?_
  split_ifs with hne
  · have hex : ∃ j : κ, f j x ≠ f j (x + P) := by
      by_contra hall
      push Not at hall
      exact hne (congrArg g (funext hall))
    obtain ⟨j, hj⟩ := hex
    have h1 : (if f j x ≠ f j (x + P) then (1 : ℝ) else 0) = 1 := ite_eq_left hj
    exact h1.symm.trans_le <|
      single_le_sum (f := fun a => if f a x ≠ f a (x + P) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ j)
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

end Cslib.BitString
